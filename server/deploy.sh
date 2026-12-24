#!/bin/bash
# Lean of the live decks (```live, static/live.js) on polya: the service leancourse-bridge (port 8094,
# behind https://lean.mathematik.uni-freiburg.de/leancourse/lean/ in the probability game's
# server/nginx.conf). It runs the probability game's server/bridge.py, so after a change there:
# `git pull` in ~/lean/probability-game on polya, then `server/deploy.sh restart`.
#   server/deploy.sh            the service file, the warm-up file, and the course project's lakefile with
#                               Leancourse/DoDraw.lean, built there (restart when one of them changed)
#   server/deploy.sh restart    also restart the service
set -e
cd "$(dirname "$0")"
H=polya
rsync -a --delete warm/ $H:lean/leancourse-warm/
# (the project the REPLs run in: Mathlib, and Leancourse/DoDraw.lean, which the bridge's BASE imports)
changed=$(rsync -ai course/lakefile.lean $H:lean/course-v4.34/lakefile.lean; ssh $H mkdir -p lean/course-v4.34/Leancourse; rsync -ai ../Leancourse/DoDraw.lean $H:lean/course-v4.34/Leancourse/DoDraw.lean)
if [ -n "$changed" ]; then
  echo "$changed"
  ssh $H 'cd ~/lean/course-v4.34 && PATH=$HOME/.elan/bin:$PATH lake build Leancourse.DoDraw 2>&1 | tail -1'
fi
if [ -n "$changed" ] || ! ssh $H 'cmp -s ~/.config/systemd/user/leancourse-bridge.service -' < leancourse-bridge.service || [ "$1" = restart ]; then
  scp -q leancourse-bridge.service $H:.config/systemd/user/leancourse-bridge.service
  ssh $H 'systemctl --user daemon-reload && systemctl --user enable -q leancourse-bridge && systemctl --user restart leancourse-bridge'
  echo "waiting for Lean …"
  for i in $(seq 120); do ssh $H 'curl -sf -m 2 127.0.0.1:8094/health' && break; sleep 3; done
  echo
fi

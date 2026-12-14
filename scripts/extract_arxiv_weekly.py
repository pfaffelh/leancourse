#!/usr/bin/env python3
"""Weekly extract for scripts/data/arxiv_math_weekly.csv from ~/arxiv_fulltext_2026.

Reads scan.jsonl, lean_final.jsonl and lean_classification.jsonl of the
full-text scan (scripts in ~/bwSyncShare/AI/arxiv, see
ANLEITUNG_arxiv_fulltext.md).  A week counts as complete once seven days
of arXiv back-filling have passed after its end.

  python3 scripts/extract_arxiv_weekly.py > scripts/data/arxiv_math_weekly.csv
  python3 scripts/make_arxiv_figure.py      # set DATA_DATE there first

lean_formalized = hand verdict yes (lean_final.jsonl); lean_unchecked = Lean papers
without hand verdict; lean_estimated = expected yes among them, using the hit rate
of each rule verdict (lean_classification.jsonl) on the hand-checked papers.
"""
import json, collections, csv, sys
from datetime import date, timedelta
from pathlib import Path
D = Path.home() / "arxiv_fulltext_2026"
fin = {}
for l in open(D / "lean_final.jsonl"):
    v = json.loads(l); fin[v["id"]] = v["final"] == "yes"
cal = collections.Counter()
for l in open(D / "lean_final.jsonl"):
    v = json.loads(l); cal[(v["verdict"], v["final"])] += 1
rate = {k: cal[(k, "yes")] / (cal[(k, "yes")] + cal[(k, "no")]) for k in ("yes", "check", "no")}
cls = {json.loads(l)["id"]: json.loads(l)["verdict"] for l in open(D / "lean_classification.jsonl")}
W = collections.defaultdict(lambda: [0, 0, 0, 0.0])
last = date(2000, 1, 1)
for l in open(D / "scan.jsonl"):
    r = json.loads(l)
    if r.get("status") != "ok" or not r.get("submitted"):
        continue
    d = date.fromisoformat(r["submitted"]); last = max(last, d)
    c = W[d - timedelta(days=d.weekday())]; c[0] += 1
    if not r.get("lean_used"):
        continue
    if r["id"] in fin:
        c[1] += fin[r["id"]]
    else:
        c[2] += 1; c[3] += rate[cls[r["id"]]]
first = min(W)
w = csv.writer(sys.stdout, lineterminator="\n")
w.writerow(["week_start", "papers", "lean_formalized", "lean_unchecked", "lean_estimated", "complete"])
for ws in sorted(W):
    n, h, u, e = W[ws]
    comp = ws > first and ws + timedelta(days=13) <= last
    w.writerow([ws, n, h, u, f"{e:.1f}", int(comp)])
print("rates", {k: round(v, 3) for k, v in rate.items()}, "last", last, file=sys.stderr)

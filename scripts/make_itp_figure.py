#!/usr/bin/env python3
"""New GitHub repositories for the three interactive theorem provers,
per month, per million new repositories overall.

Per million, because GitHub itself grew steeply in 2026 (about 8 million
new repositories a month in mid-2026, about 9.8 million in November).

Single sources of a spike were checked by listing a month's
repositories and counting owners.  February/March 2020: 272 of the 357
Lean repositories belong to one GitHub Classroom organization
(UVM-M52), i.e. one course; it is annotated.  Autumn 2026 is broad:
the November repositories (5 410 listed) come from 3 258 accounts, the
largest with 114.  GitHub's counts for September 2026 have since
dropped (fetched 2026-10-01: 3 099 Lean repositories, 12.5 million
overall; fetched 2026-12-14: 2 858 and 9.3 million), so many repositories
of that month, among them Justin Sun Prize bursts noted in an earlier
version, were deleted.

Data: github_language_monthly.csv, harvested with
~/bwSyncShare/AI/github/github_language_quarterly.py
  --monthly --from 2018 Lean Coq Isabelle ALL
(GitHub search `language:X`, primary language, forks excluded; only
complete months).  Counts of past months drift slightly as repositories
are deleted or made public, so the whole range is refetched each time.

  python3 scripts/make_itp_figure.py [--from 2018] [--out PATH]
"""
import argparse
import csv
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = Path(__file__).resolve().parent
BLUE, SAND, INK, MUTED, GRID = "#2a78d6", "#c3c2b7", "#0b0b0b", "#52514e", "#e1e0d9"
RETRIEVED = "2026-12-14"   # date the counts in the CSV were fetched
LANGS = ["Lean", "Coq", "Isabelle"]
COLOR = {"Lean": BLUE, "Coq": "#eb6834", "Isabelle": "#1baf7a"}
LABEL = {"Coq": "Coq / Rocq"}
# single sources of a spike, checked by listing the month's repositories
NOTES = {(2020, 2): "Feb/Mar 2020: one course\n(UVM-M52), 272 repositories"}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--from", dest="y0", type=int, default=2018)
    ap.add_argument("--out", default=str(
        HERE.parent / "static" / "figures" / "itp_github_repos_per_million"))
    ap.add_argument("--size", nargs=2, type=float, default=[10, 4.2])
    a = ap.parse_args()

    months, series = [], {l: [] for l in LANGS}
    for r in csv.DictReader((HERE / "data" / "github_language_monthly.csv").open()):
        y, m = int(r["month"][:4]), int(r["month"][5:7])
        if y < a.y0 or not r["ALL"]:
            continue
        months.append((y, m))
        for l in LANGS:
            series[l].append(int(r[l]) / int(r["ALL"]) * 1e6)
    x = [y + (m - 1) / 12 for y, m in months]

    fig, ax = plt.subplots(figsize=tuple(a.size))
    ax.yaxis.grid(True, color=GRID, linewidth=0.8, zorder=0)
    for side in ("top", "right", "left"):
        ax.spines[side].set_visible(False)
    ax.spines["bottom"].set_color(SAND)
    ax.tick_params(colors=MUTED, labelsize=9, length=0)
    for l in reversed(LANGS):
        ax.plot(x, series[l], color=COLOR[l], linewidth=2.2 if l == "Lean" else 1.6,
                label=LABEL.get(l, l), zorder=4 if l == "Lean" else 3)

    ymax = max(max(v) for v in series.values())
    ax.set_ylim(0, ymax * 1.22)
    ax.set_xlim(min(x) - 0.1, max(x) + 1.25)
    # end labels, pushed apart where the lines end close together
    gap = ymax * 1.22 * 0.05
    ys = sorted((series[l][-1], l) for l in LANGS)
    pos = {}
    for y, l in ys:
        prev = max(pos.values()) if pos else None
        pos[l] = y if prev is None or y - prev >= gap else prev + gap
    for l in LANGS:
        ax.text(max(x) + 0.12, pos[l], f"  {LABEL.get(l, l)}  {series[l][-1]:.0f}",
                va="center", fontsize=10.5, color=INK,
                fontweight="bold" if l == "Lean" else "normal")
    for (y, m), text in NOTES.items():
        if (y, m) in months:
            i = months.index((y, m))
            ax.annotate(text, (x[i], series["Lean"][i]), xytext=(8, -2),
                        textcoords="offset points", fontsize=8.5, color=MUTED,
                        va="top")
    handles, labels = ax.get_legend_handles_labels()
    ax.legend(handles[::-1], labels[::-1], frameon=False, loc="upper left",
              fontsize=11, labelcolor=INK)
    ax.set_xticks(range(a.y0, months[-1][0] + 1))
    ax.set_ylabel("new repositories per million", color=MUTED, fontsize=9)

    fig.text(0.99, 0.005,
             "GitHub search language:X (primary language, forks excluded), by creation "
             f"month, per million new repositories overall · retrieved {RETRIEVED}",
             ha="right", fontsize=7.5, color="#898781")
    fig.tight_layout()
    out = Path(a.out)
    fig.savefig(f"{out}.png", dpi=200, bbox_inches="tight", facecolor="white")
    fig.savefig(f"{out}.pdf", bbox_inches="tight", facecolor="white")
    print("wrote", out, "/ months:", months[0], "..", months[-1],
          "/ last:", {l: round(series[l][-1]) for l in LANGS})


if __name__ == "__main__":
    main()

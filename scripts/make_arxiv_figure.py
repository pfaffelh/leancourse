#!/usr/bin/env python3
"""Share of arXiv math papers whose results are checked in Lean.

Plotted per 100 papers rather than as a weekly count, because the
denominator moved: arXiv math went from about a thousand submissions a
week in January 2026 to about twenty-five hundred in early October.  A
rising count would partly be that growth; the share shows the level,
which is about two per 100 since September.

Data: scripts/data/arxiv_math_weekly.csv, written by
scripts/extract_arxiv_weekly.py -- a full-text scan of every
arXiv math submission of the period for uses of Lean and Mathlib,
harvested with arxiv_fulltext_harvest.py / _scan.py in
~/bwSyncShare/AI/arxiv (see ANLEITUNG_arxiv_fulltext.md), data in
~/arxiv_fulltext_2026.  `complete` marks the weeks that were fully
covered (seven days of arXiv back-filling after the week's end); the
partial weeks at either end are dropped.

Two shades.  `lean_formalized` counts papers whose Lean check was
confirmed by hand (lean_final.jsonl, criterion KRITERIUM_formalisiert.md).
`lean_unchecked` papers use Lean but have no hand verdict yet; for them
`lean_estimated` is the expected number of formalizing papers, from the
automatic rule verdict (lean_classification.jsonl: yes / check / no) and
the rate at which each rule verdict was confirmed on the hand-checked
papers (as of 2026-12-08: 97 %, 80 %, 28 %).  The estimate is drawn in a
lighter shade on top of the confirmed part.

  python3 scripts/make_arxiv_figure.py [--out PATH]
"""
import argparse
import csv
from datetime import datetime
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.dates as mdates

HERE = Path(__file__).resolve().parent
DATA_DATE = "2026-12-08"   # date of the scan the CSV was extracted from
BLUE, SAND, INK, MUTED, GRID = "#2a78d6", "#c3c2b7", "#0b0b0b", "#52514e", "#e1e0d9"
LIGHT = "#a9c9ef"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=str(
        HERE.parent / "static" / "figures" / "arxiv_lean_formalized_share"))
    ap.add_argument("--size", nargs=2, type=float, default=[10, 4.2])
    a = ap.parse_args()

    weeks, share, est = [], [], []
    for r in csv.DictReader((HERE / "data" / "arxiv_math_weekly.csv").open()):
        if r["complete"] != "1":
            continue
        n = int(r["papers"])
        weeks.append(datetime.strptime(r["week_start"], "%Y-%m-%d").date())
        share.append(int(r["lean_formalized"]) / n * 100)
        est.append(float(r["lean_estimated"]) / n * 100)

    fig, ax = plt.subplots(figsize=tuple(a.size))
    ax.yaxis.grid(True, color=GRID, linewidth=0.8, zorder=0)
    for side in ("top", "right", "left"):
        ax.spines[side].set_visible(False)
    ax.spines["bottom"].set_color(SAND)
    ax.tick_params(colors=MUTED, labelsize=9, length=0)

    ax.bar(weeks, share, width=5.4, color=BLUE, zorder=3,
           label="checked by hand")
    if any(est):
        ax.bar(weeks, est, bottom=share, width=5.4, color=LIGHT, zorder=3,
               label="estimated, not yet checked by hand")
        ax.legend(frameon=False, loc="upper left", fontsize=9, labelcolor=INK)
    top = [a + b for a, b in zip(share, est)]
    ax.set_ylim(0, max(top) * 1.25)
    ax.set_ylabel("papers per 100 with a Lean proof", color=MUTED, fontsize=9)
    ax.xaxis.set_major_locator(mdates.MonthLocator())
    ax.xaxis.set_major_formatter(mdates.DateFormatter("%b"))

    fig.text(0.99, 0.005,
             "full-text scan of all arXiv math submissions, by submission week "
             f"· data as of {DATA_DATE}",
             ha="right", fontsize=7.5, color="#898781")
    fig.tight_layout()
    out = Path(a.out)
    fig.savefig(f"{out}.png", dpi=200, bbox_inches="tight", facecolor="white")
    fig.savefig(f"{out}.pdf", bbox_inches="tight", facecolor="white")
    print("wrote", out, "/ weeks:", weeks[0], "..", weeks[-1],
          "/ share:", f"{share[0]:.2f}", "..", f"{top[-1]:.2f}",
          f"(of which estimated {est[-1]:.2f})")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Three orders as Hasse diagrams, for the slide "Drawing an order" of deck 2-3: smaller elements
below, an edge for each covering pair a ⋖ b. Only the diagrams; the class names, the arrows with what
each class adds and the captions are text on the slide, so that the names have their hovers.

    hasse_preorder  a ≼ b iff |a| ≤ |b| on {-2, ..., 2}; equivalent elements share a box
    hasse_partial   ⊆ on Set {0, 1, 2}, a cube; in blue a cycle of the undirected graph (not a tree)
    hasse_linear    ≤ on ℕ, a chain

All three have the same vertical scale, so they line up at the same height on the slide.
"""
from pathlib import Path
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch
BLUE, SAND, INK, MUTED = "#2a78d6", "#c3c2b7", "#0b0b0b", "#52514e"
Y0, Y1, K = -0.35, 3.35, 1.0  # vertical range of every panel; inches per unit
OUT = Path(__file__).resolve().parents[2] / "static" / "figures"


def panel(name, x0, x1, draw):
    fig = plt.figure(figsize=((x1 - x0) * K, (Y1 - Y0) * K))
    ax = fig.add_axes([0, 0, 1, 1])
    draw(ax)
    ax.set_xlim(x0, x1); ax.set_ylim(Y0, Y1); ax.set_aspect("equal"); ax.axis("off")
    for ext in ("png", "pdf"):
        fig.savefig(OUT / f"{name}.{ext}", dpi=200, facecolor="white")
    plt.close(fig); print("wrote", OUT / name)


def edge(ax, p, q, color=SAND, lw=2.6):
    ax.plot([p[0], q[0]], [p[1], q[1]], color=color, lw=lw, zorder=1, solid_capstyle="round")


def label(ax, p, s, fs=20):
    ax.text(*p, s, ha="center", va="center", fontsize=fs, color=INK, zorder=3,
            bbox=dict(boxstyle="round,pad=0.2", fc="white", ec=INK, lw=1.4))


def preorder(ax):
    for y, cls in enumerate([["0"], ["-1", "1"], ["-2", "2"]]):
        w = 0.62 * len(cls)
        ax.add_patch(FancyBboxPatch((-w / 2, 1.3 * y - 0.22), w, 0.44, boxstyle="round,pad=0.05",
                                    fc="#eef3fb", ec=INK, lw=1.4, zorder=2))
        for i, s in enumerate(cls):
            ax.text((i - (len(cls) - 1) / 2) * 0.62, 1.3 * y, s, ha="center", va="center",
                    fontsize=20, color=INK, zorder=3)
        if y:
            edge(ax, (0, 1.3 * (y - 1) + 0.27), (0, 1.3 * y - 0.27))


def partial(ax):
    P = {"∅": (0, 0), "{0}": (-1.3, 1), "{1}": (0, 1), "{2}": (1.3, 1),
         "{0,1}": (-1.3, 2), "{0,2}": (0, 2), "{1,2}": (1.3, 2), "{0,1,2}": (0, 3)}
    P = {k: (x, 0.87 * y) for k, (x, y) in P.items()}
    E = [("∅", "{0}"), ("∅", "{1}"), ("∅", "{2}"), ("{0}", "{0,1}"), ("{0}", "{0,2}"),
         ("{1}", "{0,1}"), ("{1}", "{1,2}"), ("{2}", "{0,2}"), ("{2}", "{1,2}"),
         ("{0,1}", "{0,1,2}"), ("{0,2}", "{0,1,2}"), ("{1,2}", "{0,1,2}")]
    cycle = {("∅", "{0}"), ("{0}", "{0,1}"), ("∅", "{1}"), ("{1}", "{0,1}")}
    for a, b in E:
        edge(ax, P[a], P[b], *((BLUE, 4.5) if (a, b) in cycle else (SAND, 2.6)))
    for s, p in P.items():
        label(ax, p, s, 16)


def linear(ax):
    for k in range(4):
        if k:
            edge(ax, (0, 0.87 * (k - 1)), (0, 0.87 * k))
        label(ax, (0, 0.87 * k), str(k))
    ax.text(0, 3.15, "⋮", ha="center", va="center", fontsize=24, color=MUTED)


panel("hasse_preorder", -0.85, 0.85, preorder)
panel("hasse_partial", -1.95, 1.95, partial)
panel("hasse_linear", -0.45, 0.45, linear)

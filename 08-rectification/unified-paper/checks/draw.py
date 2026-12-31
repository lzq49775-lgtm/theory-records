"""Generate vector artwork. Run from the package root in a writable copy."""
from pathlib import Path
import os
root = Path(__file__).resolve().parents[1]
os.environ["MPLCONFIGDIR"] = str(root / "build" / "fontcache")
import matplotlib as mpl
mpl.use("Agg")
from matplotlib import pyplot as plt
from matplotlib.patches import FancyArrowPatch
from matplotlib.ticker import MultipleLocator
from exact import rods, budgets
mpl.rcParams.update({"font.size": 10, "font.family": "DejaVu Sans", "pdf.fonttype": 42,
                     "axes.spines.right": False, "axes.spines.top": False})
ink, sea, rust, pale = "#152F45", "#007269", "#AE471F", "#D6DFE3"


def finish(fig, name):
    fig.savefig(root/"paper"/(name+".pdf"), metadata={"CreationDate": None, "Author": None,
                "Creator": "draw.py", "Title": name}, facecolor="white")
    plt.close(fig)


def axes_style(ax):
    ax.spines["bottom"].set_color(ink)
    ax.spines["left"].set_color(ink)
    ax.tick_params(axis="both", colors=ink, labelsize=9, length=3)
    ax.set_axisbelow(True)


def bridge():
    fig = plt.figure(figsize=(7.55, 2.43))
    ax = fig.add_axes((.005, .04, .585, .93))
    ax.set(xlim=(-.45, 6.2), ylim=(-.63, 2.46))
    ax.axis("off")
    xy = [(0, .87), (1.32, 1.67), (1.32, .10), (2.52, 1.67),
          (3.72, 1.67), (4.92, 1.67), (5.74, .87)]
    shift = [(0, .24), (-.03, -.26), (.22, 0), (0, .2), (0, .2),
             (0, .2), (.19, .10), (0, -.23)]
    for (i, j, label, _), (dx, dy) in zip(rods, shift):
        x, y = xy[i]
        X, Y = xy[j]
        col = sea if label == "A" else rust
        ax.plot([x, X], [y, Y], lw=2.1, color=col, ls="-" if label=="A" else "--")
        ax.text((x+X)/2+dx, (y+Y)/2+dy, label, color=col, fontsize=10,
                va="center", ha="center", weight="bold")
    for j, (x, y) in enumerate(xy):
        term = j in (0, 6)
        ax.scatter(x, y, s=240, marker="o", color=ink if term else "white",
                   edgecolor=ink, lw=1.3, zorder=4)
        ax.text(x, y, str(j), ha="center", va="center", color="white" if term else ink,
                fontsize=10, zorder=5)
    ax.text(-.33, 2.32, "a   Eight rods", color=ink, fontsize=11, weight="bold", va="center")
    ax.text(2.87, -.51, "Both biases use the same rods", color=ink, ha="center", fontsize=9)
    ax = fig.add_axes((.705, .185, .27, .635))
    axes_style(ax)
    fig.text(.643, .914, "b   Optimal series path", fontsize=11, color=ink, weight="bold")
    for t in [3, 11]:
        ax.axvline(t, color=pale, lw=.8)
        ax.axhline(t, color=pale, lw=.8)
    ax.plot([0, 11], [12, 25/3], color=sea, lw=2.3)
    ax.plot([11, 11.1, 12], [25/3, 3, 0], color=rust, lw=2.3, ls="--")
    ax.scatter([11], [25/3], color=ink, s=22, zorder=4)
    ax.annotate("(11, 25/3)", (11, 25/3), xytext=(1.5, 5.3), color=ink, fontsize=9,
                arrowprops={"arrowstyle": "-", "lw": .9, "color": ink})
    ax.set(xticks=[0, 3, 11], yticks=[0, 3, 11], xlim=(0, 12.2), ylim=(0, 12.4))
    ax.set_xlabel("Forward temperature", fontsize=9, labelpad=1, color=ink)
    ax.set_ylabel("Reverse temperature", fontsize=9, labelpad=2, color=ink)
    finish(fig, "bridge")


def stage():
    fig, ax = plt.subplots(figsize=(7.5, 2.26))
    fig.subplots_adjust(0, 0, 1, 1)
    ax.set(xlim=(-.6, 10.4), ylim=(-.22, 3.16))
    ax.axis("off")
    vals = {"$M_{j-1}$": (.2, 1.54), "split": (2.48, 1.54),
            "$Z$": (4.55, 2.5), "$W$": (4.55, .63), "$J_j$": (6.96, 2.5),
            "$M_j$": (6.96, .63), "$H$": (9.69, 2.5), "$O$": (4.55, -.05),
            "out": (9.69, .63)}
    def edge(i, j, col, msg, dx=0, dy=.27, bend=0):
        P, R = vals[i], vals[j]
        ax.add_patch(FancyArrowPatch(P, R, arrowstyle="-|>", color=col,
                       mutation_scale=11, lw=1.45, shrinkA=16, shrinkB=16,
                       connectionstyle=f"arc3,rad={bend}"))
        ax.text((P[0]+R[0])/2+dx, (P[1]+R[1])/2+dy, msg, color=col,
                ha="center", va="center", fontsize=10)
    edge("$M_{j-1}$", "split", ink, "$(1,1)$")
    edge("split", "$Z$", rust, "$f\\geq r$", -.14, .40)
    edge("split", "$W$", sea, "$f<r$", -.17, -.42)
    edge("$Z$", "$J_j$", rust, "$(1-F,E)$")
    edge("$W$", "$M_j$", sea, "$(F,1-E)$")
    edge("$J_j$", "$H$", rust, "$(1-F,E)$")
    edge("$M_j$", "out", sea, "$(g_j,1)$")
    edge("$O$", "$M_j$", ink, "$(g_j-F,E)$", .27, -.36, .14)
    for s, (x, y) in vals.items():
        label = "next" if s == "out" else s
        ax.text(x, y, label, ha="center", va="center", color=ink, fontsize=11,
                bbox=dict(boxstyle="round,pad=0.19", fc="white", ec=pale, lw=1.1))
    ax.text(.2, 2.69, "One stage", weight="bold", color=ink, fontsize=11, ha="left")
    ax.text(6.9, 1.6, "Totals over each leaf class", fontsize=9, color=ink, ha="center")
    finish(fig, "stage")


def sequence():
    fig, axes = plt.subplots(1, 2, figsize=(7.54, 2.83))
    fig.subplots_adjust(left=.06, bottom=.205, right=.98, top=.82, wspace=.30)
    ks = list(range(3, 11))
    for i, ax in enumerate(axes):
        axes_style(ax)
        ax.set_xticks(ks)
        ax.set_xlim(2.75, 10.25)
        ax.grid(axis="y", lw=.7, color=pale)
        ax.set_xlabel(r"Refinement $k$   ($\eta=2^{-k}$)", fontsize=10, color=ink)
        ax.set_title(["a   Lower bound on $\\mathcal{R}/S$", "b   Upper bound on rod count"][i],
                     fontsize=11, color=ink, weight="bold", loc="left", pad=11)
        for n, col, marker in [(1, sea, "o"), (2, rust, "s")]:
            ax.plot(ks, [float(budgets(k, n)[i]) for k in ks], color=col, lw=1.55,
                    marker=marker, markersize=4.3, label=f"$m={2*n+1}$")
            if not i:
                ax.axhline(2*n+1, ls=(0, (3, 3)), color=col, lw=1.)
        if i:
            ax.set_yscale("log")
            ax.set_yticks([10**k for k in (7, 9, 11, 13, 15)])
            ax.set_ylim(6e6, 1.4e15)
        else:
            ax.yaxis.set_major_locator(MultipleLocator(1))
            ax.set_ylim(1.5, 5.25)
            ax.legend(loc="lower right", ncol=2, labelcolor=ink, frameon=False,
                      handletextpad=.5, columnspacing=1, fontsize=9)
    finish(fig, "sequence")


if __name__ == "__main__":
    bridge()
    stage()
    sequence()

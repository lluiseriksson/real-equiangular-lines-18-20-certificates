"""Generate the 3 publication-grade figures for paper80-real-equiangular-lines-18-20-certificates from live exact outputs."""

from __future__ import annotations

import math
import pathlib
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from src.equiangular_18_20_verifier import SCHEMA_VERSION, _exact_floor_LkQ, verify_certificate, verify_file

CERTS_DIR = ROOT / "certificates"
FIG_DIR = ROOT / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.0,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "figure.dpi": 240,
})


def fig1_dim18_20_maxima_and_leech_chain() -> None:
    """Figure 1: (a) Resolved N(d) maxima across d=15..23 vs old upper bounds; (b) Sharp nested Leech sections & GHW."""
    r01 = verify_file(CERTS_DIR / "C01_dim18_57_lines_gram.json")
    r04 = verify_file(CERTS_DIR / "C04_leech_section_dim22_176.json")
    r05 = verify_file(CERTS_DIR / "C05_leech_section_dim21_126.json")
    r06 = verify_file(CERTS_DIR / "C06_leech_section_dim20_90.json")

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.6, 3.55))

    # Panel (a): N(d) for d=17..23 showing exact resolution of d=18,19,20 vs prior Greaves-Syatriadi bounds
    dims = [17, 18, 19, 20, 21, 22, 23]
    exact_n = [48, r01["num_lines"], 72, r06["num_axes"], r05["num_axes"], r04["num_axes"], 276]
    prior_ub = [48, 59, 74, 94, 126, 176, 276]
    gram_b = [24 * d // (25 - d) for d in dims]

    ax1.plot(dims, exact_n, marker="o", lw=2.2, color="#1b5e9c", label=r"Exact $N(d)$ (Thm. 1.1 closes $d=18,19,20$)")
    ax1.scatter([18, 19, 20], [59, 74, 94], marker="x", s=70, lw=2.0, color="#cb181d", zorder=5,
                label="Prior upper bounds (59, 74, 94)")
    ax1.plot(dims[:4], gram_b[:4], ls="--", color="#7570b3", lw=1.4, label=r"Gram trace bound $\lfloor 24d/(25-d)\rfloor$")
    for d, v in zip([18, 19, 20], [57, 72, 90]):
        ax1.annotate(f"N({d})={v}", xy=(d, v), xytext=(d - 0.55, v - 26), fontsize=7.8, color="#1b5e9c", fontweight="bold")
    ax1.set_xticks(dims)
    ax1.set_ylim(20, 300)
    ax1.set_xlabel("Ambient dimension $d$")
    ax1.set_ylabel("Maximum equiangular lines $N(d)$")
    ax1.set_title("(a) Closing the Final Gap in $N(d)$ for $d \\leq 41$")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.6)
    ax1.grid(alpha=0.25)

    # Panel (b): Nested Leech sections 276 -> 176 -> 126 -> 90 and exact GHW d_1=100, d_2=150, d_3=186
    s_dims = ["$V_{23}$\n(all)", "$V_{22}$\n(C04)", "$V_{21}$\n(C05)", "$V_{20}$\n(C06)"]
    axes_cnt = [276, r04["num_axes"], r05["num_axes"], r06["num_axes"]]
    ghw_cnt = [0, 100, 150, 186]
    x = list(range(4))
    b1 = ax2.bar(x, axes_cnt, width=0.52, color="#2b8cbe", label=r"Certified Leech axes $|V_{23-j}|$")
    b2 = ax2.bar(x, ghw_cnt, width=0.52, bottom=axes_cnt, color="#fdae6b", label=r"Generalized Hamming weight $d_j(C)$")
    for i, (a, g) in enumerate(zip(axes_cnt, ghw_cnt)):
        ax2.text(i, a / 2.0, str(a), ha="center", va="center", color="white", fontweight="bold", fontsize=8.5)
        if g > 0:
            ax2.text(i, a + g / 2.0, f"$d_{i}={g}$", ha="center", va="center", color="#333333", fontsize=7.8)
    ax2.set_xticks(x)
    ax2.set_xticklabels(s_dims)
    ax2.set_ylim(0, 365)
    ax2.set_ylabel("Count (exact partition of 276 axes)")
    ax2.set_title("(b) Sharp Leech Sections: $|V_{23-j}| + d_j(C) = 276$")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=7.6)
    ax2.grid(axis="y", alpha=0.25)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_dim18_20_and_leech_sections.png")
    plt.close(fig)


def fig2_fixed_angle_intervals() -> None:
    """Figure 2: Theorem 5.1 exact interval lengths d_+ - d_- + 1 vs odd denominator q for k=7 and k=23."""
    r07 = verify_file(CERTS_DIR / "C07_thm51_interval_q19_k7.json")
    r08 = verify_file(CERTS_DIR / "C08_thm51_interval_q111_k23.json")
    r09 = verify_file(CERTS_DIR / "C09_thm51_interval_q321_k7.json")
    r10 = verify_file(CERTS_DIR / "C10_thm51_interval_q5601_k23.json")

    def interval_len(q: int, k: int) -> int:
        M, b = (28, 10) if k == 7 else (276, 56)
        Q = q + 1
        t = 2 * ((Q + 2 * b - 1) // (2 * b))
        r = (b * t - Q) // 2
        dm = M * t - k
        dp = _exact_floor_LkQ(k, Q) - k - 1
        return max(0, dp - dm + 1) if (r < t and dm <= dp) else 0

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.6, 3.55))

    qs7 = list(range(319, 801, 2))
    lens7 = [interval_len(q, 7) for q in qs7]
    slope7 = 72.0 / (7.0 * math.sqrt(10.0) + 2.0) - 2.8
    ax1.plot(qs7, lens7, color="#1b9e77", lw=1.4, label=r"Exact $k=7$ interval length $d_+ - d_- + 1$")
    ax1.plot(qs7, [slope7 * (q + 1) - 56 for q in qs7], ls="--", color="#666666", lw=1.2,
             label=r"Asymptotic lower slope $0.1831\,Q - 56$")
    ax1.scatter([r09["q"]], [r09["interval_length"]], color="#d95f02", s=55, zorder=5,
                label=f"C09 ($q=321$: len={r09['interval_length']})")
    ax1.set_xlabel("Odd reciprocal cosine denominator $q$")
    ax1.set_ylabel("Consecutive sharp dimensions")
    ax1.set_title(r"(a) Theorem 5.1 Intervals for $N_{1/q}(d)=d+7$ ($q\geq 319$)")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.5)
    ax1.grid(alpha=0.25)

    qs23 = list(range(5599, 6401, 2))
    lens23 = [interval_len(q, 23) for q in qs23]
    slope23 = 600.0 / (23.0 * math.sqrt(26.0) + 2.0) - 276.0 / 56.0
    ax2.plot(qs23, lens23, color="#7570b3", lw=1.9, label=r"Exact $k=23$ interval length $d_+ - d_- + 1$")
    ax2.plot(qs23, [slope23 * (q + 1) - 552 for q in qs23], ls="--", color="#666666", lw=1.2,
             label=r"Asymptotic lower slope $0.1017\,Q - 552$")
    ax2.scatter([r10["q"]], [r10["interval_length"]], color="#e7298a", s=55, zorder=5,
                label=f"C10 ($q=5601$: len={r10['interval_length']})")
    ax2.set_ylim(0, 860)
    ax2.set_xlabel("Odd reciprocal cosine denominator $q$")
    ax2.set_ylabel("Consecutive sharp dimensions")
    ax2.set_title(r"(b) Theorem 5.1 Intervals for $N_{1/q}(d)=d+23$ ($q\geq 5599$)")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.5)
    ax2.grid(alpha=0.25)

    assert r07["interval_length"] == 3 and r08["interval_length"] == 11
    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_fixed_angle_intervals.png")
    plt.close(fig)


def fig3_certified_gram_and_conference() -> None:
    """Figure 3: Exact certified Gram ranks & line counts across Modes 1, 2, 3, 4 (all verified via exact-Q LDL^T)."""
    r01 = verify_file(CERTS_DIR / "C01_dim18_57_lines_gram.json")
    r06 = verify_file(CERTS_DIR / "C06_leech_section_dim20_90.json")
    r11 = verify_file(CERTS_DIR / "C11_thm51_q19_56_lines_dim49.json")
    r12 = verify_file(CERTS_DIR / "C12_thm51_q19_58_lines_dim51.json")
    r13 = verify_file(CERTS_DIR / "C13_thm52_paley_p5_dim9_12.json")
    r14 = verify_file(CERTS_DIR / "C14_thm52_paley_p13_dim21_28.json")
    r15 = verify_file(CERTS_DIR / "C15_prop53_q7_dim10_12.json")
    r16 = verify_file(CERTS_DIR / "C16_prop53_q7_dim11_13.json")

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.6, 3.55))

    # Panel (a): Certified exact Gram matrices (rank d vs lines n)
    cats = ["C15\n($1/7$)", "C16\n($1/7$)", "C01\n($1/5$)", "C06\n($1/5$)", "C11\n($1/19$)", "C12\n($1/19$)"]
    ranks = [r15["rank"], r16["rank"], r01["rank"], r06["rank"], r11["rank"], r12["rank"]]
    lines = [r15["num_lines"], r16["num_lines"], r01["num_lines"], r06["num_axes"], r11["num_lines"], r12["num_lines"]]
    x = list(range(len(cats)))
    w = 0.35
    b1 = ax1.bar([i - w / 2 for i in x], ranks, width=w, color="#4292c6", label="Exact Gram rank $d$")
    b2 = ax1.bar([i + w / 2 for i in x], lines, width=w, color="#fd8d3c", label="Certified lines $n$")
    for bars in (b1, b2):
        for bar in bars:
            h = int(bar.get_height())
            ax1.text(bar.get_x() + bar.get_width() / 2.0, h + 1.8, str(h), ha="center", va="bottom", fontsize=7.4)
    ax1.set_xticks(x)
    ax1.set_xticklabels(cats, fontsize=7.8)
    ax1.set_ylim(0, 106)
    ax1.set_ylabel("Exact integer count")
    ax1.set_title("(a) Live Exact-$\\mathbb{Q}$ $LDL^T$ Certified Gram Systems")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92)
    ax1.grid(axis="y", alpha=0.25)

    # Panel (b): Theorem 5.2 Paley conference trace contradiction gap (h+1)(4ht^2) - (mt+1)^2 across p=5,13,17,29 (t=2)
    r17 = verify_certificate({
        "schema_version": SCHEMA_VERSION,
        "cert_id": "FIG-PALEY-P17",
        "mode": "conference_irrational_and_one_seventh",
        "payload": {"submode": "thm52_paley_conference", "prime_p": 17, "t_copies": 2},
    })
    r29 = verify_certificate({
        "schema_version": SCHEMA_VERSION,
        "cert_id": "FIG-PALEY-P29",
        "mode": "conference_irrational_and_one_seventh",
        "payload": {"submode": "thm52_paley_conference", "prime_p": 29, "t_copies": 2},
    })
    paley_res = [r13, r14, r17, r29]
    ps = [r["prime_p"] for r in paley_res]
    dims_p = [r["dim"] for r in paley_res]
    lines_p = [r["num_lines"] for r in paley_res]
    gaps_p = [r["trace_contradiction_gap"] for r in paley_res]
    xp = list(range(len(ps)))
    bp = ax2.bar(xp, gaps_p, width=0.52, color="#238b45", label=r"Trace contradiction gap $4(p+1)-1 > 0$")
    for i, (bar, g, d, l) in enumerate(zip(bp, gaps_p, dims_p, lines_p)):
        ax2.text(bar.get_x() + bar.get_width() / 2.0, g + 3.0, f"+{g}\n({d},{l})", ha="center", va="bottom", fontsize=7.4)
    ax2.set_xticks(xp)
    ax2.set_xticklabels([f"$p={p}$\n($m={p+1}$)" for p in ps])
    ax2.set_ylim(0, 152)
    ax2.set_ylabel(r"Exact trace surplus $(h+1)(4ht^2) - (mt+1)^2$")
    ax2.set_title("(b) Thm. 5.2 Quadratic-Irrational Optimality Gaps ($t=2$)")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.6)
    ax2.grid(axis="y", alpha=0.25)

    assert r13["trace_contradiction_gap"] == 23 and r14["trace_contradiction_gap"] == 55
    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig3_certified_gram_and_conference.png")
    plt.close(fig)


def main() -> int:
    fig1_dim18_20_maxima_and_leech_chain()
    fig2_fixed_angle_intervals()
    fig3_certified_gram_and_conference()
    print(f"Generated 3 figures in {FIG_DIR}.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

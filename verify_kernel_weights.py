#!/usr/bin/env python3
"""Standalone zero-dependency exact verifier for the 63 kernel-stationarity weights CUSTOM_W.

Parses CUSTOM_W[0..62] and CUSTOM_LOOK[0..1023] directly from independent_exact_oracle.cpp,
independently enumerates all 63 one-rooted and 23 unrooted 5-vertex K_4^(3)-free 3-graphs,
and verifies in exact Python integer arithmetic that:
1. CUSTOM_LOOK matches independent canonicalization on all 1,024 5-vertex 3-graph masks.
2. For EVERY ONE of the 23 unrooted 5-vertex K_4^(3)-free 3-graphs u:
       sum_{g in rootings(u)} CUSTOM_W[g] * orbit_size(g) == 0,
   proving [[h_tilde]]_1 == 0 identically in A^0, hence phi([[h_tilde * d]]_1) == 0
   for every degree-stationary extremal K_4^(3)-free 3-graphon phi.
"""
import itertools
import re
from collections import defaultdict
from pathlib import Path

TRI5 = [(i, j, k) for i in range(5) for j in range(i + 1, 5) for k in range(j + 1, 5)]
TRI5_IDX = {t: idx for idx, t in enumerate(TRI5)}
K4_MASKS5 = []
for quad in itertools.combinations(range(5), 4):
    m = 0
    for tri in itertools.combinations(quad, 3):
        m |= 1 << TRI5_IDX[tri]
    K4_MASKS5.append(m)


def is_k4_free_5(mask: int) -> bool:
    return all((mask & km) != km for km in K4_MASKS5)


def permute_mask5(mask: int, perm: tuple[int, ...]) -> int:
    out = 0
    for idx, (i, j, k) in enumerate(TRI5):
        if (mask >> idx) & 1:
            t = tuple(sorted((perm[i], perm[j], perm[k])))
            out |= 1 << TRI5_IDX[t]
    return out


def canon_rooted5(mask: int) -> int:
    # Fix vertex 0 as the root; permute vertices 1..4
    best = mask
    for p in itertools.permutations((1, 2, 3, 4)):
        pm = permute_mask5(mask, (0,) + p)
        if pm < best:
            best = pm
    return best


def canon_unrooted5(mask: int) -> int:
    best = mask
    for p in itertools.permutations(range(5)):
        pm = permute_mask5(mask, p)
        if pm < best:
            best = pm
    return best


def parse_cpp_array(src: str, name: str) -> list[int]:
    m = re.search(rf"\b{re.escape(name)}\s*\[[^\]]*\]\s*=\s*\{{([^}}]+)\}}", src, re.S)
    assert m, f"Could not find array {name} in independent_exact_oracle.cpp"
    vals = []
    for tok in m.group(1).replace("\n", " ").split(","):
        tok = tok.strip()
        if not tok:
            continue
        tok = re.sub(r"[uUlL]+$", "", tok)
        vals.append(int(tok))
    return vals


def main() -> None:
    here = Path(__file__).resolve().parent
    src = (here / "independent_exact_oracle.cpp").read_text(encoding="utf-8")
    custom_w = parse_cpp_array(src, "CUSTOM_W")
    custom_look = parse_cpp_array(src, "CUSTOM_LOOK")
    assert len(custom_w) == 63, f"Expected 63 weights, got {len(custom_w)}"
    assert len(custom_look) == 1024, f"Expected 1024 lookup entries, got {len(custom_look)}"

    # 1. Independently enumerate all 63 rooted and 23 unrooted K4-free 5-vertex 3-graphs
    rooted_reps = sorted({canon_rooted5(m) for m in range(1024) if is_k4_free_5(m)})
    unrooted_reps = sorted({canon_unrooted5(m) for m in range(1024) if is_k4_free_5(m)})
    assert len(rooted_reps) == 63
    assert len(unrooted_reps) == 23

    # Verify CUSTOM_LOOK is a valid bijection on rooted isomorphism classes and -1 iff contains K_4^(3)
    rep_to_cpp_idx: dict[int, int] = {}
    for m in range(1024):
        if not is_k4_free_5(m):
            assert custom_look[m] == -1, f"Non-K4-free mask {m} has look={custom_look[m]}"
        else:
            idx = custom_look[m]
            assert 0 <= idx < 63, f"K4-free mask {m} has invalid look={idx}"
            r = canon_rooted5(m)
            if r in rep_to_cpp_idx:
                assert rep_to_cpp_idx[r] == idx, f"Inconsistent canonical index for {m}"
            else:
                rep_to_cpp_idx[r] = idx
    assert len(set(rep_to_cpp_idx.values())) == 63

    # 2. Verify exact kernel identity: for EVERY unrooted 5-vertex K_4^(3)-free 3-graph u,
    #    sum_{v in {0..4}} CUSTOM_W[rooted(u, v)] == 0 (equivalently sum_g CUSTOM_W[g]*orbit(g) == 0).
    for u in unrooted_reps:
        root_sum = 0
        for root_v in range(5):
            # Swap root_v to vertex 0
            perm = list(range(5))
            perm[0], perm[root_v] = perm[root_v], perm[0]
            rm = permute_mask5(u, tuple(perm))
            g_idx = custom_look[rm]
            assert 0 <= g_idx < 63
            root_sum += custom_w[g_idx]
        assert root_sum == 0, f"Kernel condition FAILED on unrooted 5-graph mask {u}: sum={root_sum}"

    max_abs = max(abs(w) for w in custom_w)
    assert 105 * max_abs < (1 << 62), "int64 overflow risk"
    print(
        f"KERNEL_WEIGHTS_VERIFIED_OK: all 1024 masks, all 63 rooted flags, and all 23 unrooted "
        f"5-vertex K_4^(3)-free kernel sums == 0 exactly (max|CUSTOM_W|={max_abs})."
    )


if __name__ == "__main__":
    main()

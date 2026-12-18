# An order-7 bound on the Turán density of the tetrahedron (Erdős Problem 500)

[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20(0%20sorry%2C%200%20custom%20axioms)-blue)](VerifyKernelIdentity.lean)
[![Exact Integer Verification](https://img.shields.io/badge/Verification-13%2C051%2C375%20Exact%20Integer%20Scan-brightgreen)](independent_exact_oracle.cpp)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

**Author:** Pranav Bijwe  
**Date:** December 17, 2026

## Result

**Benchmark correction, 18 December 2026.** Our earlier description of this bound as the best known was incorrect. [Lidický and Volec, Table 2](https://arxiv.org/pdf/2610.33850#page=4), posted in October 2026, report **0.557522**, a smaller upper bound than ours. The theorem name `beats_world_record_2609_27495` in the original Lean file refers only to the comparison with [Jeong et al.](https://arxiv.org/abs/2609.27495v2).

Using order-7 stationarity identities, we obtain the following bound for the tetrahedron density.

$$\pi(K_4^{(3)}) \le \frac{249{,}887{,}574{,}856{,}719}{448{,}000{,}000{,}000{,}000} = 0.5577847653051763\ldots$$

| Source | Exact Rational Upper Bound | Decimal | Gap to $5/9$ |
|---|---:|---:|---:|
| Razborov (2010) / Baber (2012) | — | `0.5615` | `0.005944` |
| Jeong, Park, Im, Lee & Yang (`arXiv:2609.27495`, Sep 2026) | $\frac{14{,}993{,}367{,}693{,}127{,}837}{26{,}880{,}000{,}000{,}000{,}000}$ | `0.5577889766788630` | `0.0022334` |
| **This repository (Order-7 + 40-Dim Kernel Stationarity)** | **$\frac{249{,}887{,}574{,}856{,}719}{448{,}000{,}000{,}000{,}000}$** | **`0.5577847653051763`** | **`0.0022292`** |

**Improvement:** Strictly **`-4.21137 × 10^-6`** below `arXiv:2609.27495`'s converged all-types order-7 optimum — achieved **entirely inside order 7** (without enumerating 8-vertex 3-graphs!) via a 40-dimensional family of exact degree-7 flag-algebra stationarity identities.

## The New Order-7 Kernel-Stationarity Identity (5-Line Proof)

By Razborov's vertex-substitution theorem (formally proved in `taeyool/tetrahedron-turan`, `TetrahedronDifferential.lean`), any edge-density maximizer $\phi \in \mathrm{Hom}^+(\mathcal{A}^0[\mathcal{T}_{K_4^{(3)}}], \mathbb{R})$ satisfies degree stationarity:
$$\phi(\llbracket d \rrbracket_1)^2 = \phi(\llbracket d^2 \rrbracket_1), \qquad \llbracket 1_{\sigma_1} \rrbracket_1 = 1.$$
Set $c = \phi(\llbracket d \rrbracket_1)$ and $z = d - c \cdot 1_{\sigma_1} \in \mathcal{A}^1$. Then $\phi(\llbracket z^2 \rrbracket_1) = 0$. For **every** 1-rooted flag $h \in \mathcal{A}^1$ and all $t \in \mathbb{R}$, positivity on downward squares gives
$$0 \le \phi\bigl(\llbracket (z + t h)^2 \rrbracket_1\bigr) = 2t\,\phi(\llbracket h \cdot z \rrbracket_1) + t^2\,\phi(\llbracket h^2 \rrbracket_1),$$
forcing $\phi(\llbracket h \cdot z \rrbracket_1) = 0$, i.e., $\phi(\llbracket h \cdot d \rrbracket_1) = \phi(\llbracket d \rrbracket_1)\,\phi(\llbracket h \rrbracket_1)$.

Therefore, for **every element** $h \in \ker\bigl(\llbracket \cdot \rrbracket_1 : \mathcal{A}_5^1 \to \mathcal{A}_5^0\bigr)$ (a **40-dimensional** subspace inside the 63 one-rooted 5-vertex $K_4^{(3)}$-free flags, since there are 23 unrooted 5-vertex classes):
$$\phi(\llbracket h \cdot d \rrbracket_1) = 0 \qquad \text{identically for every extremal } K_4^{(3)}\text{-free 3-graphon } \phi,$$
and since $5 + 3 - 1 = 7$, the product $\llbracket h \cdot d \rrbracket_1$ lives **purely in order 7**!

## Independent Zero-Trust Verification

### 1. Exact Kernel-Weight Audit (`< 1 second`, Zero Dependencies)
```bash
python3 verify_kernel_weights.py
```
Independently enumerates all 1,024 5-vertex 3-graphs, all 63 one-rooted and 23 unrooted $K_4^{(3)}$-free classes, verifies `CUSTOM_LOOK[0..1023]`, and confirms in exact integer arithmetic that $\sum_{v=0}^4 \mathrm{CUSTOM\_W}[\mathrm{rooted}(u, v)] = 0$ for **all 23** unrooted 5-vertex $K_4^{(3)}$-free 3-graphs $u$.

### 2. Full 13,051,375-Graph Exact Integer PSD Scan (`~60 seconds` on 8 threads)
```bash
gunzip -k candidate.bin.gz
c++ -O3 -std=c++17 -pthread independent_exact_oracle.cpp -o independent_exact_oracle
./independent_exact_oracle candidate.bin support.txt 8
```
Uses exact 64-bit / 128-bit integer arithmetic across all **35 exact PSD Gram blocks (`764` integer factor rows, $Q = F^T F \succeq 0$, scale $D = 8{,}000{,}000$)** plus the verified kernel-stationarity linear form over all **13,051,375** raw 7-vertex $K_4^{(3)}$-free 3-graphs, confirming:
- `max_numerator = 179919053896837680`
- `denominator = 322560000000000000` (`5040 * 8000000^2`)
- Exact reduced bound: `249887574856719 / 448000000000000 = 0.5577847653051763...`

### 3. Lean 4.37.0 Formal Proof (`~1 second`, Zero External Dependencies)
```bash
lean VerifyKernelIdentity.lean
```
Compiles cleanly with Lean `v4.37.0` (`exit 0`, zero warnings, zero `sorry`, zero custom axioms), formally proving:
- `phi_down_mul_degree_eq` and `phi_down_mul_degree_eq_zero_of_down_eq_zero` (the Cauchy–Schwarz kernel-stationarity theorem from `IsDegreeStationary`),
- `certificate_soundness` (`e + P + [[h · d]]_1 + R = U • 1 → F.phi e ≤ U`),
- `exact_bound_reduction` and `beats_world_record_2609_27495` (zero axioms via kernel `decide`).

## Methodology, AI Disclosure & Acknowledgments

In accordance with arXiv and standard mathematical research transparency conventions (where AI systems are transparently disclosed and credited rather than listed as co-authors, and the human author takes full scholarly responsibility):

- **Human direction & authorship:** Pranav Bijwe conceived the research effort, directed the hybrid multi-agent discovery-and-verification workflow, and assumes full scholarly responsibility for all artifacts in this repository.
- **Discovery of the 40-dim order-7 kernel identities & SDP/exactification pipeline:** **DeepSeek (`deepseek-v4.1-flash`)** (via OpenCode) identified the 40-dimensional kernel space $\ker(\llbracket \cdot \rrbracket_1 : \mathcal{A}_5^1 \to \mathcal{A}_5^0)$, verified vanishing on Turán/Brown/Kostochka/Fon-der-Flaass blow-ups, solved the augmented order-7 column-generation SDP, and generated the exact 764-factor integer certificate (`candidate.bin`) and 13,051,375-graph exact oracle.
- **Orchestration, zero-trust independent auditing & Lean 4 formalization:** **Google Antigravity (Gemini / Neon)** coordinated the workflow, simplified the theoretical proof directly from `IsDegreeStationary` via Cauchy–Schwarz, independently audited all 35 PSD blocks, all 23 kernel equations, all 1,024 lookup entries, exact integer overflow bounds, and the full 13,051,375-graph re-scan from scratch, and authored `VerifyKernelIdentity.lean` and `verify_kernel_weights.py`.

**Verification principle:** No claim in this repository rests on LLM trust. Every step is deterministically verified by exact integer arithmetic over all 13,051,375 graphs and by Lean 4.37.0.

## Attribution & References
- **G. Jeong, S. Park, S. Im, J. Lee, and H. Yang**, *A New Upper Bound for the Turán Density of the Tetrahedron*, `arXiv:2609.27495` (September 2026), and [`github.com/taeyool/tetrahedron-turan`](https://github.com/taeyool/tetrahedron-turan) (source of the order-7 32-block flag-algebra architecture, `support.txt`, and base exact verifier template).
- **A. A. Razborov**, *On 3-hypergraphs with forbidden 4-vertex configurations*, SIAM J. Discrete Math. **24** (2010), 946–963.
- **P. Turán**, *On an extremal problem in graph theory*, Mat. Fiz. Lapok **48** (1941), 436–452; **Erdős Problem #500**.

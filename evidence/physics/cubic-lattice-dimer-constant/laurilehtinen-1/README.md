# Rigorous Enclosure for the Simple Cubic Lattice Dimer Constant $\ell_3$

## Result

$$0.440075842629 \le \ell_3 \le 0.451847411252$$

(`["0.440075842629", "0.451847411252"]`, width `0.011771568623`).

This strictly improves the rigorous upper bound from `0.452010` (Ciucu 1998; problem progress target) and from the strongest open upper-bound PR `#373489` (`walterreade`, `0.45198305913`, using the cyclic quotient $\langle(27,0,-27),(-5,1,4)\rangle$ with shortest squared length $42$ and graph distance $5$) down to **`0.451847411252`** — a **`-0.000135648`** gain over `#373489` (`5.04x` larger step than `#373489`'s `-0.00002694` step below `0.452010`) and **`-0.000162589`** below `0.452010`.

| Source | Lower bound | Upper bound | Gain vs `#373489` upper |
| --- | --- | --- | --- |
| Ciucu (1998) / progress target | `0.441075` (Csikvári 2016) | `0.452010` | — |
| `#373489` (`walterreade`, `N=27, s=5`) | `0.440075842629` | `0.45198305913` | — |
| **This submission (`N=27`, `(9,3,6)`)** | **`0.440075842629`** | **`0.451847411252`** | **`-0.000135648`** (`-0.000162589` vs `0.452010`) |

(Separate lower-bound PRs such as `#378165` advance the lower bound near `0.4498355`; this contribution strictly advances the upper bound using a self-contained Minc–Schrijver lower endpoint.)

## Method and Complete Proof

### 1. Lower bound ($\ell_3 \ge 0.440075842629$)

Every finite even torus $\Lambda_n = (\mathbb{Z}/n\mathbb{Z})^3$ is a $6$-regular bipartite graph on $n^3$ vertices ($n^3/2$ per bipartition class). By the Minc–Schrijver permanent lower bound for $d$-regular bipartite graphs,

$$M(\Lambda_n) \ge \left(\frac{(d-1)^{d-1}}{d^{d-2}}\right)^{n^3/2} = \left(\frac{5^5}{6^4}\right)^{n^3/2} = \left(\frac{3125}{1296}\right)^{n^3/2},$$

so taking $\frac{1}{n^3}\ln$ gives $\ell_3 \ge \frac{1}{2}\ln(3125/1296) \approx 0.44007584262943\dots$, rounded outward to `0.440075842629` using 50-digit `mpmath.iv`.

### 2. Upper bound: isotropic index-27 hexagonal quotient ($\ell_3 \le 0.451847411252$)

Slice $\mathbb{Z}^3$ along $(1,1,1)$-diagonal layers $H_t = \{(x,y,z) \in \mathbb{Z}^3 : x+y+z = t\}$. Every edge connects $H_t$ to $H_{t+1}$ via $+e_1, +e_2, +e_3$. Using basis $a = e_1 - e_3 = (1,0,-1)$ and $b = e_2 - e_3 = (0,1,-1)$ of $H_0$, quotient $H_0$ by the isotropic hexagonal sublattice

$$L = \langle (9, 0, -9),\; (-6, 3, 3) \rangle = \langle 9a,\; -6a + 3b \rangle, \qquad [H_0 : L] = \det\!\begin{pmatrix}9 & -6 \\ 0 & 3\end{pmatrix} = 27.$$

All six shortest nonzero vectors of $L$ in $\mathbb{Z}^3$ are $\{(\pm 6, \mp 3, \mp 3), (\pm 3, \mp 6, \pm 3), (\pm 3, \pm 3, \mp 6)\}$, each with squared Euclidean length **$54$** and graph distance **$6$** (vs. length $42$ and distance $5$ for $\langle(27,0,-27),(-5,1,4)\rangle$ in `#373489`).

Vertices of $H_t / L$ are labeled $u = i + 9j$ ($i \in \mathbb{Z}/9\mathbb{Z}$, $j \in \mathbb{Z}/3\mathbb{Z}$), with directed edges $(i,j) \to (i,j)$, $((i+1)\bmod 9, j)$, and $(i, j+1)$ (wrapping $j=2$ to $((i+6)\bmod 9, 0)$ because $3b \equiv 6a \pmod L$). Quotienting $\mathbb{Z}^3$ by $L + 2T(1,1,1)\mathbb{Z}$ yields a finite $6$-regular bipartite graph whose number of perfect matchings is $\sum_{k=0}^{27} \operatorname{tr}(A_k^T)$, where $A_k = T_k J T_{27-k} J$, $T_k$ is the layer-to-layer transfer matrix on $k$-vertex subsets, and $J$ is bit complement ($S \mapsto \{0,\dots,26\}\setminus S$).

Iterating Csikvári's 2-lift inequality ($\operatorname{pm}(H) \le \operatorname{pm}(G)^2$ for regular bipartite graphs, `arXiv:1406.0766`) by doubling each lattice generator and $T$ yields arbitrarily large cubic tori $\mathbb{Z}^3 / (2^r L + 2^r(1,1,1)\mathbb{Z})$, giving

$$\ell_3 \le \frac{1}{2N} \max_{0 \le k \le 13} \ln \rho(A_k), \qquad N = 27,$$

since $\rho(A_k) = \rho(A_{27-k})$ by $\rho(XY) = \rho(YX)$.

### 3. Exact sector-by-sector certification ($k = 0,\dots,13$)

- **Sectors $k = 0, 1, 2$ (analytic Bregman–Minc bound):** Each row sum of $T_k$ is $\le 3^k$, and each entry of $T_{27-k}$ is the permanent of a $(27-k)\times(27-k)$ $(0,1)$-matrix with row sums $\le 3$, hence $\le (3!)^{(27-k)/3} = 6^{(27-k)/3}$ by Bregman–Minc. Summing over $\binom{27}{k}$ subsets gives $\rho(A_k) \le \binom{27}{k} 6^{(27-k)/3} 3^k$, yielding $\frac{1}{54}\ln\rho(A_k) \le 0.29863, 0.36895, 0.42573$ for $k = 0, 1, 2$.
- **Symmetry reduction (`|G| = 162`):** The lattice $L$ is invariant under all $27$ translations $\mathbb{Z}/9\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$ and all $6$ coordinate permutations $S_3$ (each verified to preserve directed edges up to a constant shift of $H_{t+1}$). The swap $(p,q) \mapsto (-p-q, q)$ fixes row $0$ ($q = 0$) and sends $i \mapsto (9-i)\bmod 9$, generating $D_9$ on row $0$. Canonicalizing subsets to minimize `(pop(row0), row0, mask)` restricts row $0$ to $23$ $D_9$-orbits of weight $\le 4$ for $k \le 13$ (`45` orbits of weight $\le 8$ for complements of weight $\le 24$), reducing $k=13$ from $\binom{27}{13} = 20{,}058{,}300$ states to `124,434` orbits.
- **Exact block-antidiagonal Collatz–Wielandt in `uint32`:** For any strictly positive $G$-invariant integer vector $v$ on $k$-subsets and any positive integer scale $K_k$, let $w_1 = T_{27-k} J v$ and $w_{\mathrm{ceil}} = \lceil w_1 / K_k \rceil \ge w_1 / K_k$. By nonnegativity of $T_k J$, $K_k (T_k J w_{\mathrm{ceil}}) \ge A_k v$, so by the Collatz–Wielandt theorem,
  $$\rho(A_k) \le \max_{S} \frac{K_k \cdot (T_k J w_{\mathrm{ceil}})_S}{v_S}.$$
  The untrusted proposal vector $v$ (62-feature $S_3$-invariant motif linear model plus quantized 8-bit `k=13` and 3-bit `k=12` residuals embedded as `zlib`+`base85`; `w13` reused for `k=11`; `exp(-0.22*adj)` for `k=3..10`) is used solely as a positive integer guess $v \ge 1$. **Every matrix-vector product is evaluated in exact `uint32` integer arithmetic** with explicit pre-addition overflow guards (`max(D) < 2^31` before every `V5` add, `< 2^32 // 3` before the 3-way row-2 match), and the final ratio maximum is verified in exact arbitrary-precision Python integer cross-multiplication.
- **Row-2 halving transfer DP:** After branching on row $0$ (prefix $p$) and sweeping row $1$ (2-buffer `D0`/`D1` handling the wrap edge `(8,1)->(0,1)`), each site $(i, 2)$ in row $2$ hits a unique site $((i+6)\bmod 9, 0)$ in row $0$. Because row $0$ must finish identically zero, that bit is sliced out immediately after step $i$, halving array size nine times ($2^{27} \to 2^{18}$). All sectors $k = 3,\dots,13$ share the same disjoint-weight `2^27` buffer simultaneously (`45` prefixes in Pass 1, `23` prefixes in Pass 2; `w_by_q` is `45 MB`, `v2_by_q` is `23 MB`).
- **Outward interval rounding:** `lb = log(3125/1296)/2` and `ub = log(R_max)/54` are evaluated in 50-digit `mpmath.iv` and rounded outward to 12 decimal places.

## Verification

- **Replay command:** `/usr/bin/time -l env OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python -I run.py`
- **Local results (Apple M5, 1 core):** Exit `0` in **`262.77 s` wall** (`234.28 s` user, `2.14 s` sys, `3.20T` instructions); exact stdout `{"interval": ["0.440075842629", "0.451847411252"]}`.
  - `k = 0..2`: Bregman–Minc `<= 0.42573`
  - `k = 3..11`: `<= 0.448871970` (`k=10`: `2388690112123/71`, `k=11`: `2956984005402/91`)
  - `k = 12`: `0.450040489` (`2687612943564/75`)
  - `k = 13`: **`0.451847411252`** (`6874331420220/174`, `max_w1 = 1,746,136,172 < 2^31`, `max_v2 = 1,686,718,703 < 2^31`)
- **Live memory budget:** `m13+m12+m_rest` (`256 MiB`) + `v`/`w_ceil` `uint16` (`128 MiB`) + `w_by_q` (`45 MiB`) + `D0+D1` (`1,024 MiB`) = **`1.42 GiB`** live NumPy peak (`~1.52–1.55 GiB` Linux Docker total, well under `2.0 GiB`).
- **Bundle & static checks:** `run.py` is **`184,376 B`** (`< 200 KB`), zero forbidden imports (`base64`, `gc`, `json`, `math`, `mpmath`, `numpy`, `os`, `sys`, `time`, `zlib`), passes `python -W error -m py_compile`, `tools/physics_claim.py`, and `tools/physics_evidence_check.py`.

## Credits, references, and disclosure

- **References:** Csikvári, P. (2016), *Israel J. Math.* (2-lift inequality, `arXiv:1406.0766`); Bregman (1973) & Minc (1963) / Schrijver (1998) permanent inequalities; Ciucu (1998); Lundow (2001); Left to Solve PR `#373489` (`walterreade`, `N=27, s=5` cyclic quotient idea & `uint32` Collatz–Wielandt).
- **Tools and model:** Generated and verified using Antigravity with model `Gemini Helium (XHigh)`, Python (`numpy`, `mpmath`, standard library), and Left to Solve's local format/claim checkers.

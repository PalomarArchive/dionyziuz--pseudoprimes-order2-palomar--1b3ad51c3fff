# Reciprocal Orders of $2$, Base-$2$ Pseudoprimes, and Carmichael Numbers: Transfer Laws, Relativization Barriers, and Conditional Closure

Machine-checked Lean 4 (`v4.35.0-rc2`) and Mathlib formalization packaged for the [Palomar Registry](https://palomar-registry.org), accompanying the joint manuscript *"Reciprocal Orders of $2$, Base-$2$ Pseudoprimes, and Carmichael Numbers: Transfer Laws, Relativization Barriers, and Conditional Closure"* by **Joris Perrenet & Edwin Jongsma** (`marvin@dionyziuz.com`).

## Mathematical Scope, Provenance, and Honest Limitations

For an odd positive integer $n$, let $l_2(n) := \operatorname{ord}_n(2)$ denote the multiplicative order of $2$ modulo $n$ (with $l_2(1) = 1$), and define the odd-integer and prime reciprocal order sums
$$S_2(x) := \sum_{\substack{1 \le n \le x \\ n\ \mathrm{odd}}} \frac{1}{l_2(n)}, \qquad F_2(x) := \sum_{\substack{3 \le p \le x \\ p\ \mathrm{prime}}} \frac{1}{l_2(p)}.$$
Let $P_2(x)$ count base-$2$ pseudoprimes (odd composite $n \le x$ with $2^{n-1} \equiv 1 \pmod n$), let $C(x)$ count Carmichael numbers (composite $n \le x$ with $a^{n-1} \equiv 1 \pmod n$ for all $\gcd(a, n) = 1$), and write
$$L(x) := \exp\!\left(\frac{\log x \cdot \log_3 x}{\log_2 x}\right).$$
For each integer $d \ge 1$, let $\omega_2^*(d) := \#\{p \ge 3 : p\text{ prime},\, l_2(p) = d\}$ be the order-$d$ prime fiber count, and for $m \ge 2$ let $P^+(m)$ denote the largest prime factor of $m$ (with $P^+(1) := 1$).

**Classical foundations and theorem-by-theorem attribution:**
- **Pomerance (1981)** proved $P_2(x) \le x\,L(x)^{-1/2}$ for large $x$, conjectured $P_2(x) = x\,L(x)^{-1+o(1)}$, and observed (p. 590) that an improved estimate for prime order fibers would strengthen the exponent; **Kim (2016)** proved $S_2(x) \le x\,L(x)^{-1/2+o(1)}$; **Li & Pomerance (2026)** recently refined pseudoprime distribution estimates; **Pollack (2026)** studied small values of Carmichael's $\lambda$-function and Erdős's 1976 conjecture.
- **Murty & Srinivasan (1987, Thm. 4(ii))** proved that $F_2(x) = O(x^{1/4})$ implies Artin's primitive root conjecture for base $2$ (cf. Hooley 1967 under GRH, Erdős & Pomerance 1985, Pappalardi 1995, Moree 2012, Kurlberg & Pomerance 2013), yet improving the elementary $O(\sqrt{x}/\log x)$ scale for $F_2(x)$ remains open even under GRH.
- **Alford, Granville & Pomerance (1994)** proved $C(x) \ge x^{2/7}$ and, more generally, **Theorem 4.1** ($C(x) > x^{EB - \varepsilon}$ for every positive-density smooth-shifted-prime exponent $E \in \mathcal{E}$ and level of distribution $B \in \mathcal{B}$), via Proposition 1.2, their Prachar prime-divisor theorem (Theorem 3.1, with strict $\sum_{q \mid M} 1/q < (1 - B)/32$), and $B < 5/12$ (Theorem 2.1; $B < 1/2$ under Dirichlet GRH). Without unproved hypotheses, **Harman (2008)** improved the exponent to $0.333367$ and **Lichtman (2022, `arXiv:2211.09641`)** improved it to $0.3389$.
- **J. Perrenet (`Per26`, Sept. 2026, unpublished companion manuscript)** established an explicit half-exponent bound $S_a(x) \le x\,L(x)^{-1/2}$, proved the sharpened exponent-lossless (preserving the subexponential $L(x)$ exponent up to logarithmic factors) $S_2 \to P_2$ transfer inequality formalized here as **Theorem 1.1**, and diagnosed the $\omega_2^*(d) < d$ bottleneck behind the $1/2$ exponent wall. That transfer law and bottleneck diagnosis serve as the organizing catalyst from which **Theorems 1.2–1.7** cascade in this joint work (driving the subexponential upper/lower sandwich on $S_2(x)$ and $P_2(x)$, the $\mathrm{SP}$-conditional Carmichael lower bound, and the prime-fiber bounds, relativization barrier, and conditional closures for $F_2(x)$).
- **OpenAI (Sept. 24, 2026 preprint, Manuscript No. 011, [`github.com/openai/math`](https://github.com/openai/math))** announced a proof of the smooth-shifted-prime estimate stated explicitly here as **Hypothesis $\mathrm{SP}$** (their Theorem 1.2). Because that preprint has not undergone independent human peer review and is not formalized inside this repository, $\mathrm{SP}$ is passed strictly as an explicit Lean theorem parameter in Theorems 1.5 and 1.6 (zero custom axioms).

**This project does NOT resolve Artin's conjecture for base $2$, Pomerance's $P_2(x)$ conjecture, or Erdős's 1976 order-fiber conjecture without unproved hypotheses.** It formalizes **seven pure-Mathlib theorems** (zero custom definitions in the public theorem statements, zero custom axioms), cleanly separating **three hypothesis-free theorems** from **four conditional implications**:

### Group I — Hypothesis-Free Core Bounds and Relativization Barrier (Theorems 1.1–1.3)
1. **Theorem 1.1** (`PseudoprimesOrder2.pseudoprime_transfer_from_reciprocal_order`): *Hypothesis-free exponent-lossless transfer inequality* (J. Perrenet, `Per26`, sharpening Pomerance 1981; formalized here). For all real $x > 1$ and $Y > 1$ with $Y^3 \le x$,
   $$P_2(x) \le (3 + \log x)\,\frac{x}{Y} + (1 + 2\log Y)\,x \sup_{x/Y^3 \le t \le x/Y} \frac{S_2(t)}{t}.$$
2. **Theorem 1.2** (`PseudoprimesOrder2.prime_reciprocal_order_sum_lt_five_sqrt_div_log`): *Hypothesis-free explicit global prime reciprocal order bound* (explicit global constant on the classical $O(\sqrt{x}/\log x)$ scale). For every real $x \ge 2$,
   $$F_2(x) < \frac{5\sqrt{x}}{\log x}.$$
3. **Theorem 1.3** (`PseudoprimesOrder2.balanced_corridor_semiprime_barrier`): *Hypothesis-free balanced-corridor shifted-semiprime relativization barrier.* For every real $x \ge e^{16}$, there exist nonempty finite prime sets $R_0 \subset (\frac{1}{2}x^{1/2}, \frac{7}{10}x^{1/2}]$ and $S_0 \subset (\frac{7}{10}x^{1/2}, x^{1/2}]$ whose pairwise disjoint shifted-semiprime integer fibers $F_r = \{rs + 1 : s \in S_0\}$ (even integers in $\mathbb{N}$, with union $U = \bigsqcup_{r \in R_0} F_r$) simultaneously satisfy the corridor bounds $x^{1/2} < q \le x$, the cyclotomic log-sum inequality $\sum_{q \in F_r} \log q < r\log 2$ for every $r \in R_0$, Montgomery–Vaughan Brun–Titchmarsh bounds on $F_r$ for every $r \in R_0$ and $z > r$ and on $U$ in $1 \pmod s$ for every $s \in S_0$ and $z > s$, and global count $\#U < x/\log x$, yet force $\sum_{r \in R_0} \#F_r / r > x^{1/2} / (120 (\log x)^2)$. (Note that $q = rs + 1$ are even integers and Brun–Titchmarsh is verified specifically for moduli in $R_0 \cup S_0$, leaving small-modulus sieve constraints and parity outside the model.)

### Group II — Conditional Upper and Lower Bounds for $S_2(x)$, $P_2(x)$, and $C(x)$ (Theorems 1.4–1.6)
4. **Theorem 1.4** (`PseudoprimesOrder2.reciprocal_order_and_pseudoprime_upper_of_KS`): *Conditional Kummer-sparsity upper bounds.* For $0 < \varepsilon < 1/2$, assuming Hypothesis $\mathrm{KS}(\varepsilon)$ ($\exists d_{\mathrm{KS}}$ such that $\pi_2^*(d; I) := \#\{3 \le q \le Id + 1 : q\text{ prime},\ l_2(q) = d\} \le I^{1-\varepsilon}$ for all $d \ge d_{\mathrm{KS}}$ and $I \ge d^\varepsilon$), both $S_2(x) \le x\,L(x)^{-(1-\varepsilon)}$ and $P_2(x) \le x\,L(x)^{-(1-\varepsilon)}$ hold for all sufficiently large $x$ (internally invoking Theorem 1.1).
5. **Theorem 1.5** (`PseudoprimesOrder2.reciprocal_order_sum_lower_of_SP`): *Conditional smooth-shifted-primes lower bound for $S_2(x)$.* Assuming Hypothesis $\mathrm{SP}$ (for every $0 < \delta < 1/4$ and $\eta > 0$, there exists $X_0$ such that $\#\{p \in (\lfloor 2X \rfloor, \lfloor 5X \rfloor] : p\text{ prime},\, P^+(p - 1) \le \lfloor X^\delta \rfloor\} \ge X^{1-\eta}$ for all $X \ge X_0$), for every $\varepsilon > 0$ we have $S_2(x) \ge x^{1-\varepsilon}$ for all sufficiently large $x$.
6. **Theorem 1.6** (`PseudoprimesOrder2.carmichael_lower_of_SP_and_AGP`): *Conditional Carmichael number lower bound adapting AGP (1994, Theorem 4.1).* Formalizes and adapts the AGP (1994, Theorem 4.1) combinatorial construction — via Korselt's criterion, **Olson's (1969) $p$-group Davenport theorem** formalized from scratch in `AddMonoidAlgebra (ZMod r) G` and multiplied over smooth primes $r \le y^\delta$, and AGP Proposition 1.2 — relaxing AGP's positive-density shifted-prime hypothesis $\gamma_1(E)\pi(y)$ to Hypothesis $\mathrm{SP}$'s weaker $X^{1-\eta}$ count on $(\lfloor 2X \rfloor, \lfloor 5X \rfloor]$. For any $0 < B_0 \le 1/2$, assuming Hypothesis $\mathrm{SP}$ and the AGP (1994, Thm. 3.1) Prachar prime-divisor bound (with strict $\sum_{q \mid M} 1/q < (1 - B)/32$) for every $0 < B < B_0$, for every $\varepsilon > 0$ we have $C(x) \ge x^{B_0 - \varepsilon}$ for all sufficiently large $x$. (By AGP 1994 Thm. 2.1, $B_0 = 5/12$ holds without GRH; under Dirichlet GRH, $B_0 = 1/2$ holds.)

### Group III — Conditional Closure of the Murty–Srinivasan $O(x^{1/4})$ Criterion (Theorem 1.7)
7. **Theorem 1.7** (`PseudoprimesOrder2.prime_reciprocal_order_closure_of_fiber_sparsity`): Conjunction of two conditional closures for $F_2(x)$:
   - **(a)** Under averaged polynomial fiber sparsity $\mathrm{FS}(\theta)$ (for $0 < \theta \le 1/3$ and $C_\theta > 0$, $\sum_{1 \le d \le \lfloor Y \rfloor} \omega_2^*(d) \le C_\theta Y^{1+\theta}$ for all $Y \ge 2$), there exists $C > 0$ such that $F_2(x) \le C x^{1/4}$ for all $x \ge 2$ (yielding Artin's conjecture for base $2$ via Murty & Srinivasan 1987, Thm. 4(ii)).
   - **(b)** Under Erdős's 1976 order-fiber conjecture (for every $\varepsilon' > 0$ there exists $C_{\varepsilon'} > 0$ such that $\omega_2^*(d) \le C_{\varepsilon'} d^{\varepsilon'}$ for all $d \ge 1$), for every $\varepsilon > 0$ there exists $B > 0$ such that $F_2(x) \le B x^\varepsilon$ for all $x \ge 2$.

**Novelty scope:** Novelty of the formalized results is scoped strictly relative to the cited literature (Rankin 1938; Hooley 1967; Olson 1969; Erdős 1976; Pomerance 1981; Erdős & Pomerance 1985; Murty & Srinivasan 1987; Alford, Granville & Pomerance 1994; Pappalardi 1995; Harman 2008; Moree 2012; Kurlberg & Pomerance 2013; Kim 2016; Lichtman 2022; Li & Pomerance 2026; Pollack 2026; Perrenet `Per26` 2026; OpenAI Sept. 24, 2026); wider literature priority outside those cited references is unknown.

## Repository Structure & Verification

- `Challenge.lean`: Pure-Mathlib statement surface (7 public theorems, zero custom definitions in the public theorem statements, Lean 4 `module` system).
- `Solution.lean`: Self-contained, `sorry`-free Lean 4 `module` (`203` private helpers + `7` public theorems, `8,243` lines, verified under `lake env lean -DwarningAsError=true`, axioms strictly `[propext, Quot.sound, Classical.choice]`).
- `comparator.json` & `formalization.yaml`: Palomar `v0.4` metadata and Comparator configuration (`enable_nanoda: true`, `definition_names: []`).
- `paper/main.tex`, `paper/main.pdf`, `paper/pseudoprimes_order2_arxiv.tar.gz`, `paper/anc/`: Complete accompanying manuscript, pinned Lean ancillary bundle (`anc/PseudoprimesOrder2Core.lean`), and arXiv source tarball.

```bash
lake exe cache get
lake build Challenge Solution
```

## License

MIT License — see [LICENSE](LICENSE).

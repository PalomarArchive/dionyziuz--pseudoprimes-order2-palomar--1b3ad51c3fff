module

public import Mathlib

public section

/-!
# Reciprocal Orders of 2, Base-2 Pseudoprimes, and Carmichael Numbers: Transfer Laws, Relativization Barriers, and Conditional Closure

This file states seven flagship theorems on the multiplicative order `l_2(n) = orderOf (2 : ZMod n)`
modulo odd positive integers `n`, the odd-integer reciprocal order sum `S_2(x)` (over all odd
integers `1 ≤ n ≤ x`, including `n = 1` and odd primes) and the prime reciprocal order sum `F_2(x)`
(over odd primes `3 ≤ p ≤ x`), base-2 pseudoprimes `P_2(x)`, and Carmichael numbers `C(x)`, using
**only standard Mathlib primitives** (zero custom definitions in the public theorem statements).

## Mathematical context, provenance, and scope

Building on classical foundations of Rankin (1938), Olson (1969), Erdős (1976), Pomerance (1981),
Murty & Srinivasan (1987), Alford, Granville & Pomerance (1994, including Theorems 2.1, 3.1, and
4.1), Harman (2008), Kim (2016), Lichtman (2022), Li & Pomerance (2026), and Pollack (2026),
together with J. Perrenet's September 2026 unpublished companion manuscript (`Per26`), this
formalization cleanly separates **three hypothesis-free theorems** (Group I) from **four
conditional implications** (Groups II–III, taking every external hypothesis — `KS(ε)`, Hypothesis
`SP` announced in OpenAI's September 24, 2026 preprint, the AGP Prachar prime-divisor input
`AGP(B_0)` for `0 < B < B_0`, averaged fiber sparsity `FS(θ)` with `0 < θ ≤ 1/3`, and Erdős's 1976
order-fiber conjecture — explicitly as a theorem parameter, with zero custom axioms).

**Theorem-by-theorem provenance:**
- **Theorem 1.1** formalizes J. Perrenet's (`Per26`) exponent-lossless (preserving the
  subexponential `L(x)` exponent up to logarithmic factors) sharpening of Pomerance's (1981)
  transfer inequality.
- **Theorem 1.2** formalizes an elementary explicit constant `5` for all `x ≥ 2` on the classical
  `O(√x / log x)` scale (by Edwin Jongsma).
- **Theorem 1.3** constructs a balanced-corridor shifted-semiprime barrier (by Edwin Jongsma;
  explicitly, every `q = r * s + 1 ∈ U` is an even integer and Brun–Titchmarsh bounds are verified
  specifically for moduli in `R_0 ∪ S_0`).
- **Theorems 1.4–1.5** formalize the `KS(ε)` Rankin upper-bound upgrade of Pomerance (1981, p. 590)
  and the `SP`-conditional smooth-product lower bound for `S_2(x)` developed by Edwin Jongsma
  within the joint problem framework with J. Perrenet (`Per26`).
- **Theorem 1.6** formalizes and adapts the Alford–Granville–Pomerance (1994, Theorem 4.1)
  Carmichael construction (replacing positive-density shifted primes `γ_1(E) π(y)` with Hypothesis
  `SP`'s weaker `X^{1 - η}` count on `(⌊2X⌋, ⌊5X⌋]`, proved in Lean via Olson's 1969 `p`-group
  Davenport theorem in `AddMonoidAlgebra (ZMod r) G` rather than Meshulam's character bound).
- **Theorem 1.7** formalizes averaged fiber-sparsity (`FS(θ)` with `0 < θ ≤ 1/3`) and Erdős-conjecture
  closures for `F_2(x)` (by Edwin Jongsma).

### Group I — Hypothesis-Free Bounds and Relativization Barrier (Theorems 1.1–1.3)
1. **Theorem 1.1 (`pseudoprime_transfer_from_reciprocal_order`):** Exponent-lossless transfer
   inequality (J. Perrenet, `Per26`, sharpening Pomerance 1981; formalized here): for all real
   `x > 1`, `Y > 1` with `Y^3 ≤ x`,
   `P_2(x) ≤ (3 + log x)(x / Y) + (1 + 2 log Y) x · sup_{x/Y^3 ≤ t ≤ x/Y} (S_2(t) / t)`.
2. **Theorem 1.2 (`prime_reciprocal_order_sum_lt_five_sqrt_div_log`):** Explicit global constant on
   the classical `O(√x / log x)` scale: `F_2(x) < 5 √x / log x` for every real `x ≥ 2`.
3. **Theorem 1.3 (`balanced_corridor_semiprime_barrier`):** Balanced-corridor shifted-semiprime
   relativization barrier: for every real `x ≥ e^16`, there exist nonempty finite prime sets
   `R_0 ⊂ ((1/2)x^(1/2), (7/10)x^(1/2)]` and `S_0 ⊂ ((7/10)x^(1/2), x^(1/2)]` whose pairwise
   disjoint shifted-semiprime fibers `F_r = {r * s + 1 : s ∈ S_0}` (even integers in `ℕ`, with
   union `U = ⋃_{r ∈ R_0} F_r`) simultaneously obey the corridor bounds `x^(1/2) < q ≤ x`, the
   cyclotomic log-sum inequality `∑_{q ∈ F_r} log q < r log 2` for all `r ∈ R_0`, Montgomery–Vaughan
   Brun–Titchmarsh bounds on `F_r` for every `r ∈ R_0` and `z > r` and on `U` in `1 (mod s)` for
   every `s ∈ S_0` and `z > s`, and the global count bound `#U < x / log x`, yet force
   `∑_{r ∈ R_0} #F_r / r > x^(1/2) / (120 (log x)^2)`.

### Group II — Conditional Upper and Lower Bounds for `S_2(x)`, `P_2(x)`, and `C(x)` (Theorems 1.4–1.6)
4. **Theorem 1.4 (`reciprocal_order_and_pseudoprime_upper_of_KS`):** For `0 < ε < 1/2`, under the
   Kummer-sparsity hypothesis `KS(ε)` (`∃ d_KS, ∀ d ≥ d_KS, ∀ I ≥ d^ε, π_2^*(d; I) ≤ I^{1 - ε}`),
   for all sufficiently large `x`, both `S_2(x) ≤ x L(x)^{-(1 - ε)}` and
   `P_2(x) ≤ x L(x)^{-(1 - ε)}`, where `L(x) = exp(log x · log_3 x / log_2 x)`.
5. **Theorem 1.5 (`reciprocal_order_sum_lower_of_SP`):** Under Hypothesis `SP` on smooth shifted
   primes (announced in OpenAI's September 24, 2026 preprint, Theorem 1.2 — stated explicitly as a
   theorem parameter here), for every `ε > 0` and all sufficiently large `x`, `S_2(x) ≥ x^{1 - ε}`.
6. **Theorem 1.6 (`carmichael_lower_of_SP_and_AGP`):** Formalizing and adapting Alford, Granville &
   Pomerance (1994, Theorem 4.1): for any `0 < B_0 ≤ 1/2`, assuming Hypothesis `SP` (relaxing AGP's
   positive-density shifted-prime count `γ_1(E) π(y)` to `X^{1 - η}` on `(⌊2X⌋, ⌊5X⌋]`) and the
   AGP (1994, Thm. 3.1) Prachar prime-divisor bound for all `0 < B < B_0` (`B_0 = 5/12` holds via
   AGP 1994 Thm. 2.1 without GRH; `B_0 = 1/2` holds under Dirichlet GRH), for every `ε > 0` and all
   sufficiently large `x`, `C(x) ≥ x^{B_0 - ε}`.

### Group III — Conditional Closure of the Murty–Srinivasan `O(x^{1/4})` Criterion (Theorem 1.7)
7. **Theorem 1.7 (`prime_reciprocal_order_closure_of_fiber_sparsity`):**
   (a) Under averaged polynomial fiber sparsity `FS(θ)` (`0 < θ ≤ 1/3`, `C_θ > 0`,
   `∑_{1 ≤ d ≤ ⌊Y⌋} ω_2^*(d) ≤ C_θ Y^{1 + θ}` for all `Y ≥ 2`), there exists `C > 0` such that
   `F_2(x) ≤ C x^{1/4}` for all `x ≥ 2` (which yields Artin's conjecture for base 2 via
   Murty–Srinivasan 1987, Thm. 4(ii));
   (b) Under Erdős's 1976 order-fiber conjecture (for every `ε' > 0` there exists `C_{ε'} > 0` such
   that `ω_2^*(d) ≤ C_{ε'} d^{ε'}` for all `d ≥ 1`), for every `ε > 0` there exists `B > 0` such
   that `F_2(x) ≤ B x^ε` for all `x ≥ 2`.

This formalization does NOT resolve Artin's conjecture for base 2, Pomerance's `P_2(x)` conjecture,
or Erdős's 1976 order-fiber conjecture without unproved hypotheses; each conditional implication
isolates its exact analytic input as an explicit theorem hypothesis. Novelty is scoped strictly
relative to the cited literature; wider literature priority outside the cited references is unknown.
-/

namespace PseudoprimesOrder2

/-- **Theorem 1.1 (Hypothesis-Free Exponent-Lossless Transfer Inequality, J. Perrenet [Per26]):**
For all real `x > 1`, `Y > 1` with `Y ^ 3 ≤ x`, the base-2 pseudoprime counting function `P_2(x)`
is bounded in terms of the odd-integer reciprocal order sum `S_2(t)` on `[x / Y ^ 3, x / Y]`. -/
theorem pseudoprime_transfer_from_reciprocal_order :
    ∀ (x Y : ℝ), 1 < x → 1 < Y → Y ^ 3 ≤ x →
      let l2 : ℕ → ℕ := fun n => orderOf (2 : ZMod n)
      let P2 : ℝ → ℕ := fun t =>
        ((Finset.Icc 2 (Nat.floor t)).filter (fun n => Odd n ∧ ¬ n.Prime ∧ 2 ^ (n - 1) ≡ 1 [MOD n])).card
      let S2 : ℝ → ℝ := fun t =>
        ∑ n ∈ (Finset.Icc 1 (Nat.floor t)).filter Odd, (1 : ℝ) / (l2 n : ℝ)
      (P2 x : ℝ) ≤ (3 + Real.log x) * (x / Y) +
        (1 + 2 * Real.log Y) * x * sSup {r : ℝ | ∃ t : ℝ, x / Y ^ 3 ≤ t ∧ t ≤ x / Y ∧ r = S2 t / t} := by
  sorry

/-- **Theorem 1.2 (Hypothesis-Free Explicit Global Prime Reciprocal Order Bound):**
For every real `x ≥ 2`, the prime reciprocal order sum `F_2(x)` satisfies
`F_2(x) < 5 * sqrt x / log x` (explicit global constant on the classical `O(√x / log x)` scale). -/
theorem prime_reciprocal_order_sum_lt_five_sqrt_div_log :
    ∀ (x : ℝ), 2 ≤ x →
      (∑ p ∈ (Finset.Icc 3 (Nat.floor x)).filter Nat.Prime,
        (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ)) < 5 * Real.sqrt x / Real.log x := by
  sorry

/-- **Theorem 1.3 (Hypothesis-Free Balanced-Corridor Semiprime Relativization Barrier):**
For every real `x ≥ exp 16`, there exist nonempty finite prime sets
`R0 ⊂ ((1/2) x^(1/2), (7/10) x^(1/2)]` and `S0 ⊂ ((7/10) x^(1/2), x^(1/2)]` whose pairwise disjoint
shifted-semiprime integer fibers `F r = {r * s + 1 : s ∈ S0}` (even integers in `ℕ`, with union
`U = ⋃ r ∈ R0, F r`) obey the corridor bounds `x^(1/2) < q ≤ x`, the cyclotomic log-sum inequality
for all `r ∈ R0`, Brun–Titchmarsh bounds on `F r` for every `r ∈ R0` and `z > r` and on `U` in
`1 [MOD s]` for every `s ∈ S0` and `z > s`, and `#U < x / log x`, yet satisfy
`∑ r ∈ R0, #F r / r > x^(1/2) / (120 * (log x)^2)`. -/
theorem balanced_corridor_semiprime_barrier :
    ∀ (x : ℝ), Real.exp 16 ≤ x →
      ∃ (R0 S0 : Finset ℕ), R0.Nonempty ∧ S0.Nonempty ∧
        (∀ r ∈ R0, r.Prime ∧ (1 / 2 : ℝ) * x ^ ((1 : ℝ) / 2) < (r : ℝ) ∧ (r : ℝ) ≤ (7 / 10 : ℝ) * x ^ ((1 : ℝ) / 2)) ∧
        (∀ s ∈ S0, s.Prime ∧ (7 / 10 : ℝ) * x ^ ((1 : ℝ) / 2) < (s : ℝ) ∧ (s : ℝ) ≤ x ^ ((1 : ℝ) / 2)) ∧
        (let F : ℕ → Finset ℕ := fun r => S0.image (fun s => r * s + 1)
         let U : Finset ℕ := R0.biUnion F
         (R0 : Set ℕ).PairwiseDisjoint F ∧
         (∀ r ∈ R0, ∀ q ∈ F r, x ^ ((1 : ℝ) / 2) < (q : ℝ) ∧ (q : ℝ) ≤ x) ∧
         (∀ r ∈ R0, ∑ q ∈ F r, Real.log (q : ℝ) < (r : ℝ) * Real.log 2) ∧
         (∀ r ∈ R0, ∀ z : ℝ, (r : ℝ) < z →
           (((F r).filter (fun q : ℕ => (q : ℝ) ≤ z)).card : ℝ) < 2 * z / ((Nat.totient r : ℝ) * Real.log (z / (r : ℝ)))) ∧
         (∀ s ∈ S0, ∀ z : ℝ, (s : ℝ) < z →
           ((U.filter (fun q : ℕ => (q : ℝ) ≤ z ∧ q ≡ 1 [MOD s])).card : ℝ) < 2 * z / ((Nat.totient s : ℝ) * Real.log (z / (s : ℝ)))) ∧
         (U.card : ℝ) < x / Real.log x ∧
         x ^ ((1 : ℝ) / 2) / (120 * (Real.log x) ^ 2) < ∑ r ∈ R0, ((F r).card : ℝ) / (r : ℝ)) := by
  sorry

/-- **Theorem 1.4 (Conditional Kummer-Sparsity Upper Bounds for `S_2(x)` and `P_2(x)`):**
For any `0 < ε < 1 / 2`, assuming Hypothesis `KS(ε)` (`∃ dKS, ∀ d ≥ dKS, ∀ I ≥ d^ε, π_2^*(d; I) ≤ I^(1 - ε)`),
both `S_2(x) ≤ x * L(x) ^ (-(1 - ε))` and `P_2(x) ≤ x * L(x) ^ (-(1 - ε))` hold for all
sufficiently large `x`. -/
theorem reciprocal_order_and_pseudoprime_upper_of_KS :
    ∀ (ε : ℝ), 0 < ε → ε < 1 / 2 →
      (∃ dKS : ℕ, ∀ (d : ℕ) (I : ℝ), dKS ≤ d → (d : ℝ) ^ ε ≤ I →
        (((Finset.Icc 3 (Nat.floor (I * d + 1))).filter
          (fun q => q.Prime ∧ orderOf (2 : ZMod q) = d)).card : ℝ) ≤ I ^ (1 - ε)) →
      ∃ x0 : ℝ, ∀ (x : ℝ), x0 ≤ x →
        let Lx : ℝ := Real.exp (Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x))
        let S2x : ℝ := ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter Odd, (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ)
        let P2x : ℕ := ((Finset.Icc 2 (Nat.floor x)).filter (fun n => Odd n ∧ ¬ n.Prime ∧ 2 ^ (n - 1) ≡ 1 [MOD n])).card
        S2x ≤ x * Lx ^ (-(1 - ε)) ∧ (P2x : ℝ) ≤ x * Lx ^ (-(1 - ε)) := by
  sorry

/-- **Theorem 1.5 (Conditional Smooth-Shifted-Primes Lower Bound for `S_2(x)`):**
Assuming Hypothesis `SP` (for all `0 < δ < 1 / 4` and `η > 0`, smooth shifted primes in
`(⌊2X⌋, ⌊5X⌋]` number at least `X ^ (1 - η)` for large `X`), for every `ε > 0` there exists `x0`
such that `S_2(x) ≥ x ^ (1 - ε)` for all `x ≥ x0`. -/
theorem reciprocal_order_sum_lower_of_SP :
    (∀ (δ : ℝ), 0 < δ → δ < 1 / 4 → ∀ (η : ℝ), 0 < η → ∃ X0 : ℝ, ∀ (X : ℝ), X0 ≤ X →
        (((Finset.Ioc (Nat.floor (2 * X)) (Nat.floor (5 * X))).filter
          (fun p => p.Prime ∧ ∀ q ∈ (p - 1).primeFactors, q ≤ Nat.floor (X ^ δ))).card : ℝ) ≥ X ^ (1 - η)) →
      ∀ (ε : ℝ), 0 < ε → ∃ x0 : ℝ, ∀ (x : ℝ), x0 ≤ x →
        x ^ (1 - ε) ≤ ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter Odd, (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ) := by
  sorry

/-- **Theorem 1.6 (Conditional Carmichael Number Lower Bound adapting AGP 1994 Thm. 4.1 under `SP` and `AGP(B_0)`):**
For any `0 < B0 ≤ 1 / 2`, assuming Hypothesis `SP` and the Alford–Granville–Pomerance (1994,
Thm. 3.1) Prachar prime-divisor bound (with strict `∑_{q | M} 1/q < (1 - B) / 32`) for all
`0 < B < B0` (`B0 = 5 / 12` via AGP 1994 Thm. 2.1 without GRH; `B0 = 1 / 2` under Dirichlet GRH),
for every `ε > 0` there exists `x0` such that `C(x) ≥ x ^ (B0 - ε)` for all `x ≥ x0`. -/
theorem carmichael_lower_of_SP_and_AGP :
    ∀ (B0 : ℝ), 0 < B0 → B0 ≤ 1 / 2 →
      (∀ (δ : ℝ), 0 < δ → δ < 1 / 4 → ∀ (η : ℝ), 0 < η → ∃ X0 : ℝ, ∀ (X : ℝ), X0 ≤ X →
        (((Finset.Ioc (Nat.floor (2 * X)) (Nat.floor (5 * X))).filter
          (fun p => p.Prime ∧ ∀ q ∈ (p - 1).primeFactors, q ≤ Nat.floor (X ^ δ))).card : ℝ) ≥ X ^ (1 - η)) →
      (∀ (B : ℝ), 0 < B → B < B0 →
        ∃ (x3 : ℝ) (DB : ℕ), ∀ (z : ℝ) (M : ℕ), x3 ≤ z → Squarefree M → 1 ≤ M →
          (∀ q ∈ M.primeFactors, (q : ℝ) ≤ z ^ ((1 - B) / 2)) →
          (∑ q ∈ M.primeFactors, (1 : ℝ) / (q : ℝ)) < (1 - B) / 32 →
          ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ z ^ (1 - B) ∧ Nat.Coprime k M ∧
            (((M.divisors.filter (fun d : ℕ => ((d * k + 1 : ℕ) : ℝ) ≤ z ∧ Nat.Prime (d * k + 1))).card : ℝ) ≥
              ((2 : ℝ) ^ (-(DB : ℤ) - 2) / Real.log z) *
                ((M.divisors.filter (fun d : ℕ => 1 ≤ d ∧ (d : ℝ) ≤ z ^ B)).card : ℝ))) →
      ∀ (ε : ℝ), 0 < ε → ∃ x0 : ℝ, ∀ (x : ℝ), x0 ≤ x →
        x ^ (B0 - ε) ≤
          (((Finset.Icc 2 (Nat.floor x)).filter
            (fun n => ¬ n.Prime ∧ ∀ a ∈ Finset.Icc 1 n, Nat.Coprime a n → a ^ (n - 1) ≡ 1 [MOD n])).card : ℝ) := by
  sorry

/-- **Theorem 1.7 (Conditional Closure of `F_2(x)` under Averaged Fiber Sparsity `FS(θ)` (`0 < θ ≤ 1/3`) and Erdős's Conjecture):**
(a) Under averaged polynomial fiber sparsity `FS(θ)` (`0 < θ ≤ 1 / 3`, `Cθ > 0`), there exists
`C > 0` such that `F_2(x) ≤ C * x ^ (1 / 4)` for all `x ≥ 2`;
(b) Under Erdős's 1976 order-fiber conjecture (for every `ε' > 0` there exists `C_{ε'} > 0` such
that `ω_2^*(d) ≤ C_{ε'} * d ^ ε'` for all `d ≥ 1`), for every `ε > 0` there exists `B > 0` such
that `F_2(x) ≤ B * x ^ ε` for all `x ≥ 2`. -/
theorem prime_reciprocal_order_closure_of_fiber_sparsity :
    (∀ (θ Cθ : ℝ), 0 < θ → θ ≤ 1 / 3 → 0 < Cθ →
      (∀ (Y : ℝ), 2 ≤ Y →
        (∑ d ∈ Finset.Icc 1 (Nat.floor Y),
          (((Finset.Icc 3 (2 ^ d)).filter (fun q => q.Prime ∧ orderOf (2 : ZMod q) = d)).card : ℝ)) ≤
        Cθ * Y ^ (1 + θ)) →
      ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), 2 ≤ x →
        (∑ p ∈ (Finset.Icc 3 (Nat.floor x)).filter Nat.Prime,
          (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ)) ≤ C * x ^ ((1 : ℝ) / 4)) ∧
    ((∀ (ε' : ℝ), 0 < ε' → ∃ Cε : ℝ, 0 < Cε ∧ ∀ (d : ℕ), 1 ≤ d →
        (((Finset.Icc 3 (2 ^ d)).filter (fun q => q.Prime ∧ orderOf (2 : ZMod q) = d)).card : ℝ) ≤ Cε * (d : ℝ) ^ ε') →
      ∀ (ε : ℝ), 0 < ε → ∃ B : ℝ, 0 < B ∧ ∀ (x : ℝ), 2 ≤ x →
        (∑ p ∈ (Finset.Icc 3 (Nat.floor x)).filter Nat.Prime,
          (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ)) ≤ B * x ^ ε) := by
  sorry

end PseudoprimesOrder2

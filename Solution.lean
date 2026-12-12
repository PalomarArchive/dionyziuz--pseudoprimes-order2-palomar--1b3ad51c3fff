module

public import Mathlib

public section

/-!
# Self-Contained Solution: Reciprocal Orders of 2, Base-2 Pseudoprimes, and Carmichael Numbers

Proves all seven public theorems under `namespace PseudoprimesOrder2` with zero `sorry`, zero
`admit`, zero `native_decide`, zero warnings under `-DwarningAsError=true`, and only Lean's three
standard axioms (`[propext, Quot.sound, Classical.choice]`). All internal proof helpers are marked
`private`, and every public theorem statement uses only standard Mathlib primitives (zero custom
definitions in the public theorem statements).
-/

namespace PseudoprimesOrder2

private lemma c1_orderOf_two_prime_dvd_mersenne {q : ℕ} (_hq : q.Prime) (_hq3 : 3 ≤ q) :
    q ∣ 2 ^ orderOf (2 : ZMod q) - 1 := by
  set d := orderOf (2 : ZMod q)
  have hpow : (2 : ZMod q) ^ d = 1 := pow_orderOf_eq_one (2 : ZMod q)
  have hcast : ((2 ^ d : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by simpa using hpow
  have hmod : 2 ^ d ≡ 1 [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  have h1le : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  exact (Nat.modEq_iff_dvd' h1le).mp hmod.symm

private lemma c1_orderOf_two_dvd_totient (n : ℕ) (hodd : Odd n) :
    orderOf (2 : ZMod n) ∣ n.totient := by
  have hcop : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hodd
  have hmod : 2 ^ n.totient ≡ 1 [MOD n] := Nat.ModEq.pow_totient hcop
  have hcast : ((2 ^ n.totient : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  push_cast at hcast
  exact orderOf_dvd_of_pow_eq_one hcast

private lemma c1_orderOf_two_pos (n : ℕ) (hn : 3 ≤ n) (hodd : Odd n) :
    0 < orderOf (2 : ZMod n) :=
  Nat.pos_of_dvd_of_pos (c1_orderOf_two_dvd_totient n hodd) (Nat.totient_pos.mpr (by omega))

private lemma c1_orderOf_two_dvd_of_dvd {d n : ℕ} (hd : d ∣ n) :
    orderOf (2 : ZMod d) ∣ orderOf (2 : ZMod n) := by
  have h1 : (2 : ZMod n) ^ orderOf (2 : ZMod n) = 1 := pow_orderOf_eq_one (2 : ZMod n)
  have h2 := congrArg (ZMod.castHom hd (ZMod d)) h1
  simp only [map_pow, map_ofNat, map_one] at h2
  exact orderOf_dvd_of_pow_eq_one h2

private lemma c1_orderOf_two_ge_two (n : ℕ) (hn : 3 ≤ n) (hodd : Odd n) :
    2 ≤ orderOf (2 : ZMod n) := by
  have hpos := c1_orderOf_two_pos n hn hodd
  by_contra hlt
  have h1 : orderOf (2 : ZMod n) = 1 := by omega
  have hpow : (2 : ZMod n) ^ orderOf (2 : ZMod n) = 1 := pow_orderOf_eq_one (2 : ZMod n)
  rw [h1, pow_one] at hpow
  have hcast : ((2 : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by simpa using hpow
  have hmod : 2 ≡ 1 [MOD n] := (ZMod.natCast_eq_natCast_iff 2 1 n).mp hcast
  have hdvd : n ∣ 2 - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
  have hle : n ≤ 1 := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma c1_dvd_mersenne_orderOf_two (q : ℕ) :
    q ∣ 2 ^ orderOf (2 : ZMod q) - 1 := by
  set d := orderOf (2 : ZMod q)
  have hpow : (2 : ZMod q) ^ d = 1 := pow_orderOf_eq_one (2 : ZMod q)
  have hcast : ((2 ^ d : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by simpa using hpow
  have hmod : 2 ^ d ≡ 1 [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  exact (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp hmod.symm

private lemma c1_prime_le_mersenne_of_orderOf {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) :
    q ≤ 2 ^ orderOf (2 : ZMod q) - 1 := by
  have hodd : Odd q := hq.odd_of_ne_two (by omega)
  have hd2 : 2 ≤ orderOf (2 : ZMod q) := c1_orderOf_two_ge_two q hq3 hodd
  have hpos : 0 < 2 ^ orderOf (2 : ZMod q) - 1 := by
    have h4 : 4 ≤ 2 ^ orderOf (2 : ZMod q) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ orderOf (2 : ZMod q) := Nat.pow_le_pow_right (by omega) hd2
    omega
  exact Nat.le_of_dvd hpos (c1_dvd_mersenne_orderOf_two q)

private lemma c1_prod_primes_dvd {s : Finset ℕ} {m : ℕ}
    (hp : ∀ q ∈ s, q.Prime) (hdvd : ∀ q ∈ s, q ∣ m) :
    (∏ q ∈ s, q) ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_p : a.Prime := hp a (Finset.mem_insert_self a s)
    have ha_d : a ∣ m := hdvd a (Finset.mem_insert_self a s)
    have hs_d : (∏ q ∈ s, q) ∣ m :=
      ih (fun q hq => hp q (Finset.mem_insert_of_mem hq))
         (fun q hq => hdvd q (Finset.mem_insert_of_mem hq))
    have hcop : Nat.Coprime a (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_p : q.Prime := hp q (Finset.mem_insert_of_mem hq)
      have hne : a ≠ q := fun h => ha (h ▸ hq)
      exact (Nat.coprime_primes ha_p hq_p).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd ha_d hs_d

private noncomputable def c1_order_fiber (d : ℕ) : Finset ℕ :=
  (Finset.Icc 3 (2 ^ d)).filter (fun q => q.Prime ∧ orderOf (2 : ZMod q) = d)

private noncomputable def c1_omega2_star (d : ℕ) : ℕ :=
  (c1_order_fiber d).card

private lemma c1_prod_order_fiber_dvd_mersenne (d : ℕ) :
    (∏ q ∈ c1_order_fiber d, q) ∣ 2 ^ d - 1 := by
  refine c1_prod_primes_dvd ?_ ?_
  · intro q hq
    simp only [c1_order_fiber, Finset.mem_filter] at hq
    exact hq.2.1
  · intro q hq
    simp only [c1_order_fiber, Finset.mem_filter] at hq
    rw [← hq.2.2]
    exact c1_dvd_mersenne_orderOf_two q

private lemma c1_three_pow_omega2_star_le (d : ℕ) (hd : 2 ≤ d) :
    3 ^ c1_omega2_star d ≤ 2 ^ d - 1 := by
  have h1 : 3 ^ c1_omega2_star d = ∏ _q ∈ c1_order_fiber d, (3 : ℕ) := by
    simp only [c1_omega2_star, Finset.prod_const]
  have h2 : ∏ _q ∈ c1_order_fiber d, (3 : ℕ) ≤ ∏ q ∈ c1_order_fiber d, q := by
    refine Finset.prod_le_prod fun q hq => ?_
    simp only [c1_order_fiber, Finset.mem_filter, Finset.mem_Icc] at hq
    exact hq.1.1
  have hpos : 0 < 2 ^ d - 1 := by
    have h4 : 4 ≤ 2 ^ d := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
    omega
  have h3 : ∏ q ∈ c1_order_fiber d, q ≤ 2 ^ d - 1 :=
    Nat.le_of_dvd hpos (c1_prod_order_fiber_dvd_mersenne d)
  omega

private lemma c1_omega2_star_lt (d : ℕ) (hd : 2 ≤ d) :
    c1_omega2_star d < d := by
  by_contra hlt
  have hge : d ≤ c1_omega2_star d := Nat.le_of_not_lt hlt
  have h1 : 3 ^ d ≤ 3 ^ c1_omega2_star d := Nat.pow_le_pow_right (by omega) hge
  have h2 : 3 ^ c1_omega2_star d ≤ 2 ^ d - 1 := c1_three_pow_omega2_star_le d hd
  have h3 : 2 ^ d < 3 ^ d := Nat.pow_lt_pow_left (by omega) (by omega)
  have hsub : 2 ^ d - 1 ≤ 2 ^ d := Nat.sub_le _ _
  omega

private lemma c1_sum_log_order_fiber_lt (d : ℕ) (hd : 2 ≤ d) :
    ∑ q ∈ c1_order_fiber d, Real.log (q : ℝ) < (d : ℝ) * Real.log 2 := by
  have hne : ∀ q ∈ c1_order_fiber d, (q : ℝ) ≠ 0 := by
    intro q hq
    simp only [c1_order_fiber, Finset.mem_filter, Finset.mem_Icc] at hq
    exact Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.log_prod hne]
  have hprod_pos : (0 : ℝ) < ∏ q ∈ c1_order_fiber d, (q : ℝ) := by
    refine Finset.prod_pos fun q hq => ?_
    simp only [c1_order_fiber, Finset.mem_filter, Finset.mem_Icc] at hq
    exact Nat.cast_pos.mpr (by omega)
  have hpos_m : 0 < 2 ^ d - 1 := by
    have h4 : 4 ≤ 2 ^ d := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
    omega
  have hle : ∏ q ∈ c1_order_fiber d, q ≤ 2 ^ d - 1 :=
    Nat.le_of_dvd hpos_m (c1_prod_order_fiber_dvd_mersenne d)
  have hlt_nat : ∏ q ∈ c1_order_fiber d, q < 2 ^ d := by
    have hsub : 2 ^ d - 1 < 2 ^ d := Nat.sub_lt (Nat.two_pow_pos d) (by omega)
    omega
  have hlt_real : (∏ q ∈ c1_order_fiber d, (q : ℝ)) < (2 : ℝ) ^ d := by
    have hcast : (∏ q ∈ c1_order_fiber d, (q : ℝ)) = ((∏ q ∈ c1_order_fiber d, q : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hcast]
    exact_mod_cast hlt_nat
  calc Real.log (∏ q ∈ c1_order_fiber d, (q : ℝ))
      < Real.log ((2 : ℝ) ^ d) := Real.log_lt_log hprod_pos hlt_real
    _ = (d : ℝ) * Real.log 2 := Real.log_pow 2 d

private lemma c2_orderOf_two_one : orderOf (2 : ZMod 1) = 1 := by
  have h : (2 : ZMod 1) = 1 := Subsingleton.elim _ _
  rw [h, orderOf_one]

private lemma c2_orderOf_two_pos_odd {n : ℕ} (hodd : Odd n) :
    0 < orderOf (2 : ZMod n) := by
  by_cases hn : n = 1
  · subst hn; rw [c2_orderOf_two_one]; omega
  · have h3 : 3 ≤ n := by
      rcases hodd with ⟨k, rfl⟩
      omega
    exact c1_orderOf_two_pos n h3 hodd

private lemma c2_coprime_dvd_orderOf_of_psp {d n : ℕ} (hn : 1 ≤ n)
    (hpsp : 2 ^ (n - 1) ≡ 1 [MOD n]) (hd : d ∣ n) :
    Nat.Coprime d (orderOf (2 : ZMod d)) := by
  have hcast : ((2 ^ (n - 1) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hpsp
  push_cast at hcast
  have h1 : orderOf (2 : ZMod d) ∣ orderOf (2 : ZMod n) := c1_orderOf_two_dvd_of_dvd hd
  have h2 : orderOf (2 : ZMod d) ∣ n - 1 := dvd_trans h1 (orderOf_dvd_of_pow_eq_one hcast)
  have hcop_n : Nat.Coprime n (n - 1) := by
    have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
    rw [← hsub]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  exact (hcop_n.coprime_dvd_left hd).coprime_dvd_right h2

private lemma c2_orderOf_dvd_pred_of_psp {d n : ℕ} (hpsp : 2 ^ (n - 1) ≡ 1 [MOD n]) (hd : d ∣ n) :
    orderOf (2 : ZMod d) ∣ n - 1 := by
  have hcast : ((2 ^ (n - 1) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hpsp
  push_cast at hcast
  exact dvd_trans (c1_orderOf_two_dvd_of_dvd hd) (orderOf_dvd_of_pow_eq_one hcast)

private lemma c2_modEq_mul_orderOf_of_psp {d m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hdm : d ∣ m) (hdn : d ∣ n)
    (hpm : orderOf (2 : ZMod d) ∣ m - 1) (hpn : orderOf (2 : ZMod d) ∣ n - 1)
    (hcop : Nat.Coprime d (orderOf (2 : ZMod d))) :
    m ≡ n [MOD d * orderOf (2 : ZMod d)] := by
  rw [Nat.modEq_iff_dvd]
  have h1 : (d : ℤ) ∣ (n : ℤ) - (m : ℤ) :=
    dvd_sub (Int.natCast_dvd_natCast.mpr hdn) (Int.natCast_dvd_natCast.mpr hdm)
  have h2 : (orderOf (2 : ZMod d) : ℤ) ∣ (n : ℤ) - (m : ℤ) := by
    have hsub : (n : ℤ) - (m : ℤ) = ((n - 1 : ℕ) : ℤ) - ((m - 1 : ℕ) : ℤ) := by omega
    rw [hsub]
    exact dvd_sub (Int.natCast_dvd_natCast.mpr hpn) (Int.natCast_dvd_natCast.mpr hpm)
  have hcopZ : IsCoprime (d : ℤ) (orderOf (2 : ZMod d) : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr hcop
  simpa [Nat.cast_mul] using hcopZ.mul_dvd h1 h2

private lemma c2_card_modEq_Icc_le (N M r : ℕ) :
    ((Finset.Icc 1 N).filter (fun n => n ≡ r [MOD M])).card ≤ N / M + 1 := by
  let f : ℕ → ℕ := fun n => n / M
  have hinj : Set.InjOn f ↑((Finset.Icc 1 N).filter (fun n => n ≡ r [MOD M])) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
    have hmod : a % M = b % M := ha.2.trans hb.2.symm
    have ha_eq := (Nat.div_add_mod a M).symm
    have hb_eq := (Nat.div_add_mod b M).symm
    dsimp [f] at hab
    rw [hab] at ha_eq
    omega
  have hmaps : Set.MapsTo f ↑((Finset.Icc 1 N).filter (fun n => n ≡ r [MOD M]))
      ↑(Finset.Icc 0 (N / M)) := by
    intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha ⊢
    exact ⟨Nat.zero_le _, Nat.div_le_div_right ha.1.2⟩
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  simpa [Nat.card_Icc] using hcard

private lemma c2_card_prime_psp_le (N p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    ((Finset.Icc 1 N).filter (fun n => p < n ∧ p ∣ n ∧ orderOf (2 : ZMod p) ∣ n - 1)).card ≤
      N / (p * orderOf (2 : ZMod p)) := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hl_dvd : orderOf (2 : ZMod p) ∣ p - 1 := by
    rw [← Nat.totient_prime hp]
    exact c1_orderOf_two_dvd_totient p hodd
  have hl_pos : 0 < orderOf (2 : ZMod p) := Nat.pos_of_dvd_of_pos hl_dvd (by omega)
  have hcop : Nat.Coprime p (orderOf (2 : ZMod p)) := by
    have hcp : Nat.Coprime p (p - 1) := by
      have hsub : p - 1 + 1 = p := by omega
      rw [← hsub]
      exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
    exact hcp.coprime_dvd_right hl_dvd
  set M := p * orderOf (2 : ZMod p)
  have hM_pos : 0 < M := Nat.mul_pos (by omega) hl_pos
  let S := (Finset.Icc 1 N).filter (fun n => p < n ∧ p ∣ n ∧ orderOf (2 : ZMod p) ∣ n - 1)
  let f : ℕ → ℕ := fun n => (n - p) / M
  have hstep : ∀ n ∈ S, M ∣ n - p ∧ 1 ≤ (n - p) / M ∧ (n - p) / M ≤ N / M := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    have h1 : p ∣ n - p := Nat.dvd_sub hn.2.2.1 (dvd_refl p)
    have h2 : orderOf (2 : ZMod p) ∣ n - p := by
      have hsub : n - p = (n - 1) - (p - 1) := by omega
      rw [hsub]
      exact Nat.dvd_sub hn.2.2.2 hl_dvd
    have hdvdM : M ∣ n - p := hcop.mul_dvd_of_dvd_of_dvd h1 h2
    have hpos : 0 < n - p := by omega
    have hgeM : M ≤ n - p := Nat.le_of_dvd hpos hdvdM
    refine ⟨hdvdM, Nat.div_pos hgeM hM_pos, Nat.div_le_div_right (by omega)⟩
  have hinj : Set.InjOn f ↑S := by
    intro a ha b hb hab
    have ha' := hstep a ha
    have hb' := hstep b hb
    simp only [Finset.mem_coe, S, Finset.mem_filter] at ha hb
    have ha_eq : M * ((a - p) / M) = a - p := Nat.mul_div_cancel' ha'.1
    have hb_eq : M * ((b - p) / M) = b - p := Nat.mul_div_cancel' hb'.1
    dsimp [f] at hab
    rw [hab] at ha_eq
    omega
  have hmaps : Set.MapsTo f ↑S ↑(Finset.Icc 1 (N / M)) := by
    intro a ha
    have ha' := hstep a ha
    simp only [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨ha'.2.1, ha'.2.2⟩
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  simpa [Nat.card_Icc] using hcard

private lemma c2_inv_succ_le_log_sub {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv_pos : (0 : ℝ) < (k : ℝ) / ((k + 1 : ℕ) : ℝ) := div_pos hk_pos hk1_pos
  have hlog := Real.log_le_sub_one_of_pos hdiv_pos
  rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    rw [hcast]
    field_simp
    ring
  linarith

private lemma c2_sum_inv_Ico_succ_le_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ d ∈ Finset.Ico a b, (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ≤ Real.log (b : ℝ) - Real.log (a : ℝ) := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      rw [Finset.sum_Ico_succ_top hab']
      have h1 := ih hab'
      have h2 := c2_inv_succ_le_log_sub (show 1 ≤ b by omega)
      linarith

private lemma c2_abel_summation (A : ℕ → ℝ) {D1 D2 : ℕ} (h1 : 1 ≤ D1) (h12 : D1 < D2) :
    ∑ d ∈ Finset.Icc (D1 + 1) D2, (A d - A (d - 1)) / (d : ℝ) =
      A D2 / (D2 : ℝ) - A D1 / ((D1 + 1 : ℕ) : ℝ) +
      ∑ d ∈ Finset.Ico (D1 + 1) D2, A d * (1 / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ)) := by
  induction D2 with
  | zero => omega
  | succ D2 ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp h12) with rfl | hlt
    · simp only [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero]
      have : D1 + 1 - 1 = D1 := by omega
      rw [this, sub_div]
    · have hle : D1 + 1 ≤ D2 := by omega
      have hIcc : Finset.Icc (D1 + 1) (D2 + 1) = insert (D2 + 1) (Finset.Icc (D1 + 1) D2) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih hlt, Finset.sum_Ico_succ_top hle]
      have hsub : D2 + 1 - 1 = D2 := by omega
      rw [hsub]
      ring

private lemma c2_list_prefix_window (L : List ℕ) (a : ℕ) (B1 B2 : ℝ)
    (hB1 : 0 < B1) (ha : (a : ℝ) ≤ B1) (hprod : B1 < ((a * L.prod : ℕ) : ℝ))
    (hB : ∀ p ∈ L, (p : ℝ) ≤ B2 / B1) :
    ∃ d : ℕ, d ∣ a * L.prod ∧ B1 < (d : ℝ) ∧ (d : ℝ) ≤ B2 := by
  induction L generalizing a with
  | nil =>
    simp at hprod
    linarith
  | cons p L' ih =>
    by_cases hp : B1 < ((a * p : ℕ) : ℝ)
    · refine ⟨a * p, ?_, hp, ?_⟩
      · simp only [List.prod_cons]
        exact ⟨L'.prod, by ring⟩
      · have hp_le : (p : ℝ) ≤ B2 / B1 := hB p (List.mem_cons_self ..)
        have hmul : (a : ℝ) * (p : ℝ) ≤ B1 * (B2 / B1) := by
          exact mul_le_mul ha hp_le (Nat.cast_nonneg p) hB1.le
        have hB1_ne : B1 ≠ 0 := hB1.ne'
        have hsimp : B1 * (B2 / B1) = B2 := mul_div_cancel₀ B2 hB1_ne
        push_cast
        linarith
    · push Not at hp
      have hprod' : B1 < (((a * p) * L'.prod : ℕ) : ℝ) := by
        simpa [List.prod_cons, mul_assoc] using hprod
      rcases ih (a * p) hp hprod' (fun q hq => hB q (List.mem_cons_of_mem p hq)) with ⟨d, hd, h1, h2⟩
      exact ⟨d, by simpa [List.prod_cons, mul_assoc] using hd, h1, h2⟩

private lemma c3_card_psp_dvd_le {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd3 : 3 ≤ d) (hodd : Odd d) :
    (((Finset.Icc 2 (Nat.floor x)).filter
      (fun n => Odd n ∧ ¬ n.Prime ∧ 2 ^ (n - 1) ≡ 1 [MOD n] ∧ d ∣ n)).card : ℝ) ≤
      1 + x / ((d : ℝ) * (orderOf (2 : ZMod d) : ℝ)) := by
  set S := (Finset.Icc 2 (Nat.floor x)).filter
    (fun n => Odd n ∧ ¬ n.Prime ∧ 2 ^ (n - 1) ≡ 1 [MOD n] ∧ d ∣ n)
  have hl_pos : 0 < orderOf (2 : ZMod d) := c1_orderOf_two_pos d hd3 hodd
  have hM_pos : (0 : ℝ) < (d : ℝ) * (orderOf (2 : ZMod d) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hl_pos)
  by_cases hemp : S = ∅
  · rw [hemp, Finset.card_empty, Nat.cast_zero]
    have hdiv : 0 ≤ x / ((d : ℝ) * (orderOf (2 : ZMod d) : ℝ)) := div_nonneg hx hM_pos.le
    linarith
  · obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have hr' := hr
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hr'
    have hcop : Nat.Coprime d (orderOf (2 : ZMod d)) :=
      c2_coprime_dvd_orderOf_of_psp (by omega) hr'.2.2.2.1 hr'.2.2.2.2
    have hsub : S ⊆ (Finset.Icc 1 (Nat.floor x)).filter
        (fun n => n ≡ r [MOD d * orderOf (2 : ZMod d)]) := by
      intro n hn
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      refine ⟨⟨by omega, hn.1.2⟩, ?_⟩
      exact c2_modEq_mul_orderOf_of_psp (by omega) (by omega) hn.2.2.2.2 hr'.2.2.2.2
        (c2_orderOf_dvd_pred_of_psp hn.2.2.2.1 hn.2.2.2.2)
        (c2_orderOf_dvd_pred_of_psp hr'.2.2.2.1 hr'.2.2.2.2) hcop
    have hcard_nat : S.card ≤ Nat.floor x / (d * orderOf (2 : ZMod d)) + 1 :=
      le_trans (Finset.card_le_card hsub) (c2_card_modEq_Icc_le (Nat.floor x) _ r)
    have hcard_real : (S.card : ℝ) ≤ ((Nat.floor x / (d * orderOf (2 : ZMod d)) : ℕ) : ℝ) + 1 := by
      exact_mod_cast hcard_nat
    have hdiv_le : ((Nat.floor x / (d * orderOf (2 : ZMod d)) : ℕ) : ℝ) ≤
        x / ((d : ℝ) * (orderOf (2 : ZMod d) : ℝ)) := by
      rw [le_div_iff₀ hM_pos]
      have h1 : (Nat.floor x / (d * orderOf (2 : ZMod d))) * (d * orderOf (2 : ZMod d)) ≤
          Nat.floor x := Nat.div_mul_le_self _ _
      have h2 : ((Nat.floor x / (d * orderOf (2 : ZMod d)) : ℕ) : ℝ) *
          ((d : ℝ) * (orderOf (2 : ZMod d) : ℝ)) ≤ (Nat.floor x : ℝ) := by
        exact_mod_cast h1
      exact le_trans h2 (Nat.floor_le hx)
    linarith

private lemma c3_card_psp_prime_le {x : ℝ} (hx : 0 ≤ x) {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (((Finset.Icc 2 (Nat.floor x)).filter
      (fun n => Odd n ∧ ¬ n.Prime ∧ 2 ^ (n - 1) ≡ 1 [MOD n] ∧ p ∣ n)).card : ℝ) ≤
      x / ((p : ℝ) * (orderOf (2 : ZMod p) : ℝ)) := by
  set S := (Finset.Icc 2 (Nat.floor x)).filter
    (fun n => Odd n ∧ ¬ n.Prime ∧ 2 ^ (n - 1) ≡ 1 [MOD n] ∧ p ∣ n)
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hl_pos : 0 < orderOf (2 : ZMod p) := c1_orderOf_two_pos p hp3 hodd
  have hM_pos : (0 : ℝ) < (p : ℝ) * (orderOf (2 : ZMod p) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hl_pos)
  have hsub : S ⊆ (Finset.Icc 1 (Nat.floor x)).filter
      (fun n => p < n ∧ p ∣ n ∧ orderOf (2 : ZMod p) ∣ n - 1) := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    have hle : p ≤ n := Nat.le_of_dvd (by omega) hn.2.2.2.2
    have hne : p ≠ n := fun h => hn.2.2.1 (h ▸ hp)
    exact ⟨⟨by omega, hn.1.2⟩, by omega, hn.2.2.2.2,
      c2_orderOf_dvd_pred_of_psp hn.2.2.2.1 hn.2.2.2.2⟩
  have hcard_nat : S.card ≤ Nat.floor x / (p * orderOf (2 : ZMod p)) :=
    le_trans (Finset.card_le_card hsub) (c2_card_prime_psp_le (Nat.floor x) p hp hp3)
  have hcard_real : (S.card : ℝ) ≤ ((Nat.floor x / (p * orderOf (2 : ZMod p)) : ℕ) : ℝ) := by
    exact_mod_cast hcard_nat
  have hdiv_le : ((Nat.floor x / (p * orderOf (2 : ZMod p)) : ℕ) : ℝ) ≤
      x / ((p : ℝ) * (orderOf (2 : ZMod p) : ℝ)) := by
    rw [le_div_iff₀ hM_pos]
    have h1 : (Nat.floor x / (p * orderOf (2 : ZMod p))) * (p * orderOf (2 : ZMod p)) ≤
        Nat.floor x := Nat.div_mul_le_self _ _
    have h2 : ((Nat.floor x / (p * orderOf (2 : ZMod p)) : ℕ) : ℝ) *
        ((p : ℝ) * (orderOf (2 : ZMod p) : ℝ)) ≤ (Nat.floor x : ℝ) := by
      exact_mod_cast h1
    exact le_trans h2 (Nat.floor_le hx)
  exact le_trans hcard_real hdiv_le

private lemma c3_S2_div_bddAbove (x Y : ℝ) (hx : 1 < x) (hY : 1 < Y) (_hY3 : Y ^ 3 ≤ x) :
    let S2 : ℝ → ℝ := fun t =>
      ∑ n ∈ (Finset.Icc 1 (Nat.floor t)).filter Odd, (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ)
    BddAbove {r : ℝ | ∃ t : ℝ, x / Y ^ 3 ≤ t ∧ t ≤ x / Y ∧ r = S2 t / t} := by
  intro S2
  refine ⟨1, ?_⟩
  rintro r ⟨t, ht1, _, rfl⟩
  have ht_pos : 0 < t := lt_of_lt_of_le (div_pos (by linarith) (pow_pos (by linarith) 3)) ht1
  rw [div_le_one ht_pos]
  have hsum : S2 t ≤ ((Finset.Icc 1 (Nat.floor t)).filter Odd).card := by
    calc S2 t ≤ ∑ _n ∈ (Finset.Icc 1 (Nat.floor t)).filter Odd, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          simp only [Finset.mem_filter] at hn
          have hpos : 1 ≤ orderOf (2 : ZMod n) := c2_orderOf_two_pos_odd hn.2
          have h1 : (1 : ℝ) ≤ (orderOf (2 : ZMod n) : ℝ) := by exact_mod_cast hpos
          exact div_le_one_of_le₀ h1 (by linarith)
      _ = ((Finset.Icc 1 (Nat.floor t)).filter Odd).card := by simp
  have hcard : (((Finset.Icc 1 (Nat.floor t)).filter Odd).card : ℝ) ≤ (Nat.floor t : ℝ) := by
    have hle : ((Finset.Icc 1 (Nat.floor t)).filter Odd).card ≤ (Finset.Icc 1 (Nat.floor t)).card :=
      Finset.card_filter_le _ _
    have hIcc : (Finset.Icc 1 (Nat.floor t)).card = Nat.floor t := by simp [Nat.card_Icc]
    rw [hIcc] at hle
    exact_mod_cast hle
  exact le_trans hsum (le_trans hcard (Nat.floor_le ht_pos.le))

private lemma c4_card_fiber_gt_le (d : ℕ) (hd : 2 ≤ d) (y : ℝ) (hy : 1 < y) :
    (((c1_order_fiber d).filter (fun q => Nat.floor y < q)).card : ℝ) ≤
      (d : ℝ) * Real.log 2 / Real.log y := by
  have hlogy_pos : 0 < Real.log y := Real.log_pos hy
  rw [le_div_iff₀ hlogy_pos]
  set S := (c1_order_fiber d).filter (fun q => Nat.floor y < q)
  have h1 : (S.card : ℝ) * Real.log y ≤ ∑ q ∈ S, Real.log (q : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun q hq => ?_
    simp only [S, Finset.mem_filter] at hq
    have hq_gt : y < (q : ℝ) := by
      have hlt : y < (Nat.floor y : ℝ) + 1 := Nat.lt_floor_add_one y
      have hle : (Nat.floor y : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hq.2
      linarith
    exact Real.log_le_log (by linarith) hq_gt.le
  have h2 : ∑ q ∈ S, Real.log (q : ℝ) ≤ ∑ q ∈ c1_order_fiber d, Real.log (q : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
    intro q hq _
    simp only [c1_order_fiber, Finset.mem_filter, Finset.mem_Icc] at hq
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  have h3 : ∑ q ∈ c1_order_fiber d, Real.log (q : ℝ) < (d : ℝ) * Real.log 2 :=
    c1_sum_log_order_fiber_lt d hd
  linarith

private lemma c2_sum_inv_Icc_three_le_log {x : ℝ} (hx : 1 < x) :
    ∑ k ∈ Finset.Icc 3 (Nat.floor x), (1 : ℝ) / (k : ℝ) ≤ Real.log x := by
  by_cases h3 : Nat.floor x < 3
  · have hemp : Finset.Icc 3 (Nat.floor x) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    exact Real.log_nonneg (le_of_lt hx)
  · push Not at h3
    have hshift :
        ∑ k ∈ Finset.Icc 3 (Nat.floor x), (1 : ℝ) / (k : ℝ) =
        ∑ d ∈ Finset.Ico 2 (Nat.floor x), (1 : ℝ) / ((d + 1 : ℕ) : ℝ) := by
      refine Finset.sum_nbij (fun k => k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc, Finset.mem_Ico] at hk ⊢
        omega
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
        dsimp only at hab
        omega
      · intro d hd
        simp only [Finset.mem_coe, Finset.mem_Ico] at hd
        refine ⟨d + 1, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_coe, Finset.mem_Icc]
        omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        have : k - 1 + 1 = k := by omega
        rw [this]
    rw [hshift]
    have h1 := c2_sum_inv_Ico_succ_le_log (show 1 ≤ 2 by omega) (show 2 ≤ Nat.floor x by omega)
    have hlog2 : (0 : ℝ) ≤ Real.log ((2 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
    have hfl_pos : (0 : ℝ) < (Nat.floor x : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfl_le : (Nat.floor x : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hlog_le : Real.log (Nat.floor x : ℝ) ≤ Real.log x := Real.log_le_log hfl_pos hfl_le
    calc ∑ d ∈ Finset.Ico 2 (Nat.floor x), (1 : ℝ) / ((d + 1 : ℕ) : ℝ)
        ≤ Real.log (Nat.floor x : ℝ) - Real.log ((2 : ℕ) : ℝ) := h1
      _ ≤ Real.log (Nat.floor x : ℝ) := sub_le_self _ hlog2
      _ ≤ Real.log x := hlog_le

private lemma c2_exists_divisor_in_window {n : ℕ} {x Y : ℝ}
    (hx : 1 < x) (hY : 1 < Y) (hY3 : Y ^ 3 ≤ x)
    (hn : x / Y < (n : ℝ)) (hpf : ∀ p ∈ n.primeFactors, (p : ℝ) ≤ Y ^ 2) :
    ∃ d : ℕ, d ∣ n ∧ x / Y ^ 3 < (d : ℝ) ∧ (d : ℝ) ≤ x / Y := by
  have hY_pos : 0 < Y := by linarith
  have hY3_pos : 0 < Y ^ 3 := pow_pos hY_pos 3
  have hB1_pos : 0 < x / Y ^ 3 := div_pos (by linarith) hY3_pos
  have h1_le_B1 : (1 : ℝ) ≤ x / Y ^ 3 := (one_le_div hY3_pos).mpr hY3
  have hn_pos : 0 < n := by
    have : (0 : ℝ) < (n : ℝ) := lt_trans (div_pos (by linarith) hY_pos) hn
    exact Nat.cast_pos.mp this
  have hprod_eq : 1 * n.primeFactorsList.prod = n := by
    rw [one_mul, Nat.prod_primeFactorsList (by omega)]
  have hB1_lt_n : x / Y ^ 3 < ((1 * n.primeFactorsList.prod : ℕ) : ℝ) := by
    rw [hprod_eq]
    have hlt : x / Y ^ 3 < x / Y := by
      have hY2 : 1 < Y ^ 2 := by nlinarith
      have hYlt : Y < Y ^ 3 := by nlinarith
      exact div_lt_div_of_pos_left (by linarith) hY_pos hYlt
    linarith
  have hB : ∀ p ∈ n.primeFactorsList, (p : ℝ) ≤ (x / Y) / (x / Y ^ 3) := by
    intro p hp
    have hdiv : (x / Y) / (x / Y ^ 3) = Y ^ 2 := by
      have hx0 : x ≠ 0 := by linarith
      have hY0 : Y ≠ 0 := by linarith
      field_simp
    rw [hdiv]
    exact hpf p (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactorsList hp,
       Nat.dvd_of_mem_primeFactorsList hp, by omega⟩)
  rcases c2_list_prefix_window n.primeFactorsList 1 (x / Y ^ 3) (x / Y)
      hB1_pos (by simpa using h1_le_B1) hB1_lt_n hB with ⟨d, hd, h1, h2⟩
  rw [hprod_eq] at hd
  exact ⟨d, hd, h1, h2⟩

private lemma c3_S2_sSup_nonneg (x Y : ℝ) (hx : 1 < x) (hY : 1 < Y) (hY3 : Y ^ 3 ≤ x) :
    let S2 : ℝ → ℝ := fun t =>
      ∑ n ∈ (Finset.Icc 1 (Nat.floor t)).filter Odd, (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ)
    0 ≤ sSup {r : ℝ | ∃ t : ℝ, x / Y ^ 3 ≤ t ∧ t ≤ x / Y ∧ r = S2 t / t} := by
  intro S2
  have hY_pos : 0 < Y := by linarith
  have hle : x / Y ^ 3 ≤ x / Y := by
    have hY2 : 1 ≤ Y ^ 2 := by nlinarith
    have hYlt : Y ≤ Y ^ 3 := by nlinarith
    exact div_le_div_of_nonneg_left (by linarith) hY_pos hYlt
  have hmem : S2 (x / Y) / (x / Y) ∈
      {r : ℝ | ∃ t : ℝ, x / Y ^ 3 ≤ t ∧ t ≤ x / Y ∧ r = S2 t / t} :=
    ⟨x / Y, hle, le_refl _, rfl⟩
  have hnonneg : 0 ≤ S2 (x / Y) / (x / Y) := by
    refine div_nonneg ?_ (div_nonneg (by linarith) hY_pos.le)
    refine Finset.sum_nonneg fun n _ => ?_
    exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  exact le_trans hnonneg (le_csSup (c3_S2_div_bddAbove x Y hx hY hY3) hmem)

private lemma c3_class4_sum_bound (x Y : ℝ) (hx : 1 < x) (hY : 1 < Y) (hY3 : Y ^ 3 ≤ x) :
    let S2 : ℝ → ℝ := fun t =>
      ∑ n ∈ (Finset.Icc 1 (Nat.floor t)).filter Odd, (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ)
    let M : ℝ := sSup {r : ℝ | ∃ t : ℝ, x / Y ^ 3 ≤ t ∧ t ≤ x / Y ∧ r = S2 t / t}
    ∑ d ∈ (Finset.Ioc (Nat.floor (x / Y ^ 3)) (Nat.floor (x / Y))).filter Odd,
      (1 : ℝ) / ((d : ℝ) * (orderOf (2 : ZMod d) : ℝ)) ≤ (1 + 2 * Real.log Y) * M := by
  intro S2 M
  set D1 := Nat.floor (x / Y ^ 3)
  set D2 := Nat.floor (x / Y)
  have hY_pos : 0 < Y := by linarith
  have hY3_pos : 0 < Y ^ 3 := pow_pos hY_pos 3
  have hM_nonneg : 0 ≤ M := c3_S2_sSup_nonneg x Y hx hY hY3
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg hY.le
  by_cases h12 : D2 ≤ D1
  · have hemp : Finset.Ioc D1 D2 = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.filter_empty, Finset.sum_empty]
    exact mul_nonneg (by linarith) hM_nonneg
  · push Not at h12
    have hD1_ge : 1 ≤ D1 := Nat.le_floor (by simpa using (one_le_div hY3_pos).mpr hY3)
    let A : ℕ → ℝ := fun k =>
      ∑ n ∈ (Finset.Icc 1 k).filter Odd, (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ)
    have hA_diff : ∀ d : ℕ, 1 ≤ d →
        A d - A (d - 1) = if Odd d then (1 : ℝ) / (orderOf (2 : ZMod d) : ℝ) else 0 := by
      intro d hd
      have hIcc : Finset.Icc 1 d = insert d (Finset.Icc 1 (d - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : d ∉ Finset.Icc 1 (d - 1) := by simp only [Finset.mem_Icc]; omega
      dsimp only [A]
      rw [hIcc, Finset.filter_insert]
      split_ifs with hodd
      · rw [Finset.sum_insert (fun h => hnot (Finset.mem_filter.mp h).1)]
        ring
      · ring
    have hsum_eq :
        ∑ d ∈ (Finset.Ioc D1 D2).filter Odd, (1 : ℝ) / ((d : ℝ) * (orderOf (2 : ZMod d) : ℝ)) =
        ∑ d ∈ Finset.Icc (D1 + 1) D2, (A d - A (d - 1)) / (d : ℝ) := by
      have hIoc : Finset.Ioc D1 D2 = Finset.Icc (D1 + 1) D2 := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
      rw [hIoc, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d hd => ?_
      simp only [Finset.mem_Icc] at hd
      rw [hA_diff d (by omega)]
      split_ifs <;> ring
    rw [hsum_eq, c2_abel_summation A hD1_ge h12]
    have hA_bound : ∀ d : ℕ, D1 + 1 ≤ d → d ≤ D2 → A d ≤ (d : ℝ) * M := by
      intro d hd1 hd2
      have hd_gt : x / Y ^ 3 < (d : ℝ) := by
        have hlt : x / Y ^ 3 < (D1 : ℝ) + 1 := Nat.lt_floor_add_one (x / Y ^ 3)
        have hle : (D1 : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hd1
        linarith
      have hd_le : (d : ℝ) ≤ x / Y := by
        have hle : (d : ℝ) ≤ (D2 : ℝ) := by exact_mod_cast hd2
        exact le_trans hle (Nat.floor_le (div_nonneg (by linarith) hY_pos.le))
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hS2_eq : S2 (d : ℝ) = A d := by
        simp only [S2, A, Nat.floor_natCast]
      have hmem : A d / (d : ℝ) ∈
          {r : ℝ | ∃ t : ℝ, x / Y ^ 3 ≤ t ∧ t ≤ x / Y ∧ r = S2 t / t} :=
        ⟨(d : ℝ), hd_gt.le, hd_le, by rw [hS2_eq]⟩
      have hleM : A d / (d : ℝ) ≤ M := le_csSup (c3_S2_div_bddAbove x Y hx hY hY3) hmem
      simpa [mul_comm] using (div_le_iff₀ hd_pos).mp hleM
    have hterm1 : A D2 / (D2 : ℝ) ≤ M := by
      have hD2_pos : (0 : ℝ) < (D2 : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_iff₀ hD2_pos]
      simpa [mul_comm] using hA_bound D2 (by omega) (le_refl D2)
    have hterm2 : 0 ≤ A D1 / ((D1 + 1 : ℕ) : ℝ) := by
      refine div_nonneg ?_ (Nat.cast_nonneg _)
      exact Finset.sum_nonneg fun n _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
    have hterm3 :
        ∑ d ∈ Finset.Ico (D1 + 1) D2, A d * (1 / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ)) ≤
          M * ∑ d ∈ Finset.Ico (D1 + 1) D2, (1 : ℝ) / ((d + 1 : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      simp only [Finset.mem_Ico] at hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiff : 1 / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ) =
          1 / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) := by
        have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
        rw [hcast]; field_simp; ring
      rw [hdiff]
      have hAd := hA_bound d hd.1 (le_of_lt hd.2)
      calc A d * (1 / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)))
          ≤ ((d : ℝ) * M) * (1 / ((d : ℝ) * ((d + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right hAd (by positivity)
        _ = M * (1 / ((d + 1 : ℕ) : ℝ)) := by field_simp
    have hlog_step :
        ∑ d ∈ Finset.Ico (D1 + 1) D2, (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ≤ 2 * Real.log Y := by
      have h1 := c2_sum_inv_Ico_succ_le_log (show 1 ≤ D1 + 1 by omega) (show D1 + 1 ≤ D2 by omega)
      have hD1_gt : x / Y ^ 3 < ((D1 + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one (x / Y ^ 3)
      have hD2_le : (D2 : ℝ) ≤ x / Y := Nat.floor_le (div_nonneg (by linarith) hY_pos.le)
      have hD2_pos : (0 : ℝ) < (D2 : ℝ) := Nat.cast_pos.mpr (by omega)
      have hB1_pos : (0 : ℝ) < x / Y ^ 3 := div_pos (by linarith) hY3_pos
      have hlog_D2 : Real.log (D2 : ℝ) ≤ Real.log (x / Y) := Real.log_le_log hD2_pos hD2_le
      have hlog_D1 : Real.log (x / Y ^ 3) ≤ Real.log ((D1 + 1 : ℕ) : ℝ) :=
        Real.log_le_log hB1_pos hD1_gt.le
      have hlog_eq : Real.log (x / Y) - Real.log (x / Y ^ 3) = 2 * Real.log Y := by
        rw [Real.log_div (by linarith) hY_pos.ne', Real.log_div (by linarith) hY3_pos.ne',
            Real.log_pow]
        push_cast
        ring
      linarith
    have hmul : M * ∑ d ∈ Finset.Ico (D1 + 1) D2, (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ≤
        2 * Real.log Y * M := by
      calc M * ∑ d ∈ Finset.Ico (D1 + 1) D2, (1 : ℝ) / ((d + 1 : ℕ) : ℝ)
          ≤ M * (2 * Real.log Y) := mul_le_mul_of_nonneg_left hlog_step hM_nonneg
        _ = 2 * Real.log Y * M := by ring
    have hring : (1 + 2 * Real.log Y) * M = M + 2 * Real.log Y * M := by ring
    linarith

theorem pseudoprime_transfer_from_reciprocal_order :
    ∀ (x Y : ℝ), 1 < x → 1 < Y → Y ^ 3 ≤ x →
      let l2 : ℕ → ℕ := fun n => orderOf (2 : ZMod n)
      let P2 : ℝ → ℕ := fun t =>
        ((Finset.Icc 2 (Nat.floor t)).filter (fun n => Odd n ∧ ¬ n.Prime ∧ 2 ^ (n - 1) ≡ 1 [MOD n])).card
      let S2 : ℝ → ℝ := fun t =>
        ∑ n ∈ (Finset.Icc 1 (Nat.floor t)).filter Odd, (1 : ℝ) / (l2 n : ℝ)
      (P2 x : ℝ) ≤ (3 + Real.log x) * (x / Y) +
        (1 + 2 * Real.log Y) * x * sSup {r : ℝ | ∃ t : ℝ, x / Y ^ 3 ≤ t ∧ t ≤ x / Y ∧ r = S2 t / t} := by
  classical
  intro x Y hx hY hY3 l2 P2 S2
  set P : Finset ℕ := (Finset.Icc 2 (Nat.floor x)).filter (fun n => Odd n ∧ ¬ n.Prime ∧ 2 ^ (n - 1) ≡ 1 [MOD n])
  set P1 : Finset ℕ := P.filter (fun (n : ℕ) => (n : ℝ) ≤ x / Y)
  set P2s : Finset ℕ := P.filter (fun (n : ℕ) => ∃ p ∈ n.primeFactors, Y ^ 2 < ((p : ℕ) : ℝ) ∧ (l2 p : ℝ) ≤ Y)
  set P3 : Finset ℕ := P.filter (fun (n : ℕ) => ∃ p ∈ n.primeFactors, Y < (l2 p : ℝ))
  set P4 : Finset ℕ := P.filter (fun (n : ℕ) => x / Y < (n : ℝ) ∧ ∀ p ∈ n.primeFactors, ((p : ℕ) : ℝ) ≤ Y ^ 2)
  have hY_pos : 0 < Y := by linarith
  have hY2_pos : 0 < Y ^ 2 := pow_pos hY_pos 2
  have hY3_pos : 0 < Y ^ 3 := pow_pos hY_pos 3
  have hcov : P ⊆ ((P1 ∪ P2s) ∪ P3) ∪ P4 := by
    intro n hn
    by_cases h1 : (n : ℝ) ≤ x / Y
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hn, h1⟩)))
    · push Not at h1
      by_cases h4 : ∀ p ∈ n.primeFactors, ((p : ℕ) : ℝ) ≤ Y ^ 2
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, h1, h4⟩)
      · push Not at h4
        rcases h4 with ⟨p, hp, hpY2⟩
        by_cases hl : (l2 p : ℝ) ≤ Y
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hn, p, hp, hpY2, hl⟩)))
        · push Not at hl
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hn, p, hp, hl⟩))
  have hcard_split : (P.card : ℝ) ≤ (P1.card : ℝ) + (P2s.card : ℝ) + (P3.card : ℝ) + (P4.card : ℝ) := by
    have hnat : P.card ≤ P1.card + P2s.card + P3.card + P4.card :=
      le_trans (Finset.card_le_card hcov)
        (le_trans (Finset.card_union_le _ _)
          (Nat.add_le_add_right
            (le_trans (Finset.card_union_le _ _)
              (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
    exact_mod_cast hnat
  have hP1 : (P1.card : ℝ) ≤ x / Y := by
    have hsub : P1 ⊆ Finset.Icc 1 (Nat.floor (x / Y)) := by
      intro n hn
      simp only [P1, P, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨by omega, Nat.le_floor hn.2⟩
    have hle : P1.card ≤ Nat.floor (x / Y) := by
      have := Finset.card_le_card hsub
      simpa [Nat.card_Icc] using this
    exact le_trans (by exact_mod_cast hle) (Nat.floor_le (div_nonneg (by linarith) hY_pos.le))
  have hP2 : (P2s.card : ℝ) ≤ x / Y := by
    let F : ℕ → Finset ℕ := fun m => (c1_order_fiber m).filter (fun (p : ℕ) => Y ^ 2 < (p : ℝ))
    have hsub : P2s ⊆ (Finset.Icc 2 (Nat.floor Y)).biUnion
        (fun m => (F m).biUnion (fun p => P.filter (fun n => p ∣ n))) := by
      intro n hn
      simp only [P2s, Finset.mem_filter] at hn
      rcases hn.2 with ⟨p, hp, hpY2, hlY⟩
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have hn_odd : Odd n := (Finset.mem_filter.mp hn.1).2.1
      have hp_odd : Odd p := hn_odd.of_dvd_nat hp_dvd
      have hp3 : 3 ≤ p := by
        have := hp_prime.two_le
        rcases hp_odd with ⟨k, rfl⟩; omega
      have hm2 : 2 ≤ l2 p := c1_orderOf_two_ge_two p hp3 hp_odd
      have hmY : l2 p ≤ Nat.floor Y := Nat.le_floor hlY
      have hp_le_pow : p ≤ 2 ^ l2 p := le_trans (c1_prime_le_mersenne_of_orderOf hp_prime hp3) (Nat.sub_le _ _)
      refine Finset.mem_biUnion.mpr ⟨l2 p, Finset.mem_Icc.mpr ⟨hm2, hmY⟩, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨p, ?_, Finset.mem_filter.mpr ⟨hn.1, hp_dvd⟩⟩
      simp only [F, c1_order_fiber, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨⟨hp3, hp_le_pow⟩, hp_prime, rfl⟩, hpY2⟩
    have hnat : P2s.card ≤ ∑ m ∈ Finset.Icc 2 (Nat.floor Y),
        ∑ p ∈ F m, (P.filter (fun n => p ∣ n)).card :=
      le_trans (Finset.card_le_card hsub)
        (le_trans Finset.card_biUnion_le
          (Finset.sum_le_sum fun m _ => Finset.card_biUnion_le))
    have hreal : (P2s.card : ℝ) ≤ ∑ m ∈ Finset.Icc 2 (Nat.floor Y),
        ∑ p ∈ F m, ((P.filter (fun n => p ∣ n)).card : ℝ) := by exact_mod_cast hnat
    have hinner : ∀ m ∈ Finset.Icc 2 (Nat.floor Y),
        ∑ p ∈ F m, ((P.filter (fun n => p ∣ n)).card : ℝ) ≤ x / Y ^ 2 := by
      intro m hm
      simp only [Finset.mem_Icc] at hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hterm : ∀ p ∈ F m, ((P.filter (fun n => p ∣ n)).card : ℝ) ≤ x / (Y ^ 2 * (m : ℝ)) := by
        intro p hp
        simp only [F, c1_order_fiber, Finset.mem_filter, Finset.mem_Icc] at hp
        have hstep := c3_card_psp_prime_le (x := x) (by linarith) hp.1.2.1 hp.1.1.1
        have heq : P.filter (fun n => p ∣ n) =
            (Finset.Icc 2 (Nat.floor x)).filter
              (fun n => Odd n ∧ ¬ n.Prime ∧ 2 ^ (n - 1) ≡ 1 [MOD n] ∧ p ∣ n) := by
          ext n; simp only [P, Finset.mem_filter]; tauto
        rw [heq]
        refine le_trans hstep ?_
        rw [hp.1.2.2]
        exact div_le_div_of_nonneg_left (by linarith) (mul_pos hY2_pos hm_pos)
          (mul_le_mul_of_nonneg_right hp.2.le hm_pos.le)
      have hsum1 := Finset.sum_le_sum hterm
      rw [Finset.sum_const, nsmul_eq_mul] at hsum1
      have hcard_F : ((F m).card : ℝ) ≤ (m : ℝ) := by
        have h1 : (F m).card ≤ c1_omega2_star m := Finset.card_filter_le _ _
        have h2 : c1_omega2_star m < m := c1_omega2_star_lt m hm.1
        exact_mod_cast le_of_lt (lt_of_le_of_lt h1 h2)
      refine le_trans hsum1 ?_
      calc ((F m).card : ℝ) * (x / (Y ^ 2 * (m : ℝ)))
          ≤ (m : ℝ) * (x / (Y ^ 2 * (m : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_F (div_nonneg (by linarith) (mul_pos hY2_pos hm_pos).le)
        _ = x / Y ^ 2 := by field_simp
    refine le_trans hreal (le_trans (Finset.sum_le_sum hinner) ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_Icc : ((Finset.Icc 2 (Nat.floor Y)).card : ℝ) ≤ Y := by
      have h1 : (Finset.Icc 2 (Nat.floor Y)).card ≤ Nat.floor Y := by
        simp only [Nat.card_Icc]; omega
      exact le_trans (by exact_mod_cast h1) (Nat.floor_le hY_pos.le)
    calc ((Finset.Icc 2 (Nat.floor Y)).card : ℝ) * (x / Y ^ 2)
        ≤ Y * (x / Y ^ 2) := mul_le_mul_of_nonneg_right hcard_Icc (div_nonneg (by linarith) hY2_pos.le)
      _ = x / Y := by field_simp
  have hP3 : (P3.card : ℝ) ≤ Real.log x * (x / Y) := by
    let Q : Finset ℕ := (Finset.Icc 3 (Nat.floor x)).filter (fun (p : ℕ) => p.Prime ∧ Y < (l2 p : ℝ))
    have hsub : P3 ⊆ Q.biUnion (fun p => P.filter (fun n => p ∣ n)) := by
      intro n hn
      simp only [P3, Finset.mem_filter] at hn
      rcases hn.2 with ⟨p, hp, hlY⟩
      have hn' := Finset.mem_filter.mp hn.1
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have hp_odd : Odd p := hn'.2.1.of_dvd_nat hp_dvd
      have hp3 : 3 ≤ p := by
        have := hp_prime.two_le
        rcases hp_odd with ⟨k, rfl⟩; omega
      have hp_le : p ≤ Nat.floor x :=
        le_trans (Nat.le_of_dvd (by have := (Finset.mem_Icc.mp hn'.1).1; omega) hp_dvd)
          (Finset.mem_Icc.mp hn'.1).2
      refine Finset.mem_biUnion.mpr ⟨p, ?_, Finset.mem_filter.mpr ⟨hn.1, hp_dvd⟩⟩
      simp only [Q, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp3, hp_le⟩, hp_prime, hlY⟩
    have hnat : P3.card ≤ ∑ p ∈ Q, (P.filter (fun n => p ∣ n)).card :=
      le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have hreal : (P3.card : ℝ) ≤ ∑ p ∈ Q, ((P.filter (fun n => p ∣ n)).card : ℝ) := by
      exact_mod_cast hnat
    have hterm : ∀ p ∈ Q, ((P.filter (fun n => p ∣ n)).card : ℝ) ≤ (x / Y) * ((1 : ℝ) / (p : ℝ)) := by
      intro p hp
      simp only [Q, Finset.mem_filter, Finset.mem_Icc] at hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
      have hstep := c3_card_psp_prime_le (x := x) (by linarith) hp.2.1 hp.1.1
      have heq : P.filter (fun n => p ∣ n) =
          (Finset.Icc 2 (Nat.floor x)).filter
            (fun n => Odd n ∧ ¬ n.Prime ∧ 2 ^ (n - 1) ≡ 1 [MOD n] ∧ p ∣ n) := by
        ext n; simp only [P, Finset.mem_filter]; tauto
      rw [heq]
      refine le_trans hstep ?_
      have hle : x / ((p : ℝ) * (orderOf (2 : ZMod p) : ℝ)) ≤ x / ((p : ℝ) * Y) :=
        div_le_div_of_nonneg_left (by linarith) (mul_pos hp_pos hY_pos)
          (mul_le_mul_of_nonneg_left hp.2.2.le hp_pos.le)
      calc x / ((p : ℝ) * (orderOf (2 : ZMod p) : ℝ))
          ≤ x / ((p : ℝ) * Y) := hle
        _ = (x / Y) * (1 / (p : ℝ)) := by ring
    have hsumQ : ∑ p ∈ Q, ((1 : ℝ) / (p : ℝ)) ≤ ∑ k ∈ Finset.Icc 3 (Nat.floor x), (1 : ℝ) / (k : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
      intro k _ _
      exact div_nonneg zero_le_one (Nat.cast_nonneg k)
    calc (P3.card : ℝ)
        ≤ ∑ p ∈ Q, (x / Y) * ((1 : ℝ) / (p : ℝ)) := le_trans hreal (Finset.sum_le_sum hterm)
      _ = (x / Y) * ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (x / Y) * ∑ k ∈ Finset.Icc 3 (Nat.floor x), (1 : ℝ) / (k : ℝ) :=
          mul_le_mul_of_nonneg_left hsumQ (div_nonneg (by linarith) hY_pos.le)
      _ ≤ (x / Y) * Real.log x :=
          mul_le_mul_of_nonneg_left (c2_sum_inv_Icc_three_le_log hx) (div_nonneg (by linarith) hY_pos.le)
      _ = Real.log x * (x / Y) := mul_comm _ _
  have hP4 : (P4.card : ℝ) ≤ x / Y + (1 + 2 * Real.log Y) * x *
      sSup {r : ℝ | ∃ t : ℝ, x / Y ^ 3 ≤ t ∧ t ≤ x / Y ∧ r = S2 t / t} := by
    let Dset : Finset ℕ := (Finset.Ioc (Nat.floor (x / Y ^ 3)) (Nat.floor (x / Y))).filter Odd
    have hsub : P4 ⊆ Dset.biUnion (fun d => P.filter (fun n => d ∣ n)) := by
      intro n hn
      simp only [P4, Finset.mem_filter] at hn
      rcases c2_exists_divisor_in_window hx hY hY3 hn.2.1 hn.2.2 with ⟨d, hd_dvd, hd_gt, hd_le⟩
      have hd_odd : Odd d := (Finset.mem_filter.mp hn.1).2.1.of_dvd_nat hd_dvd
      have hd_gt_fl : Nat.floor (x / Y ^ 3) < d := by
        by_contra hle
        push Not at hle
        have : (d : ℝ) ≤ x / Y ^ 3 := le_trans (by exact_mod_cast hle)
          (Nat.floor_le (div_nonneg (by linarith) hY3_pos.le))
        linarith
      have hd_le_fl : d ≤ Nat.floor (x / Y) := Nat.le_floor hd_le
      refine Finset.mem_biUnion.mpr ⟨d, ?_, Finset.mem_filter.mpr ⟨hn.1, hd_dvd⟩⟩
      simp only [Dset, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨hd_gt_fl, hd_le_fl⟩, hd_odd⟩
    have hnat : P4.card ≤ ∑ d ∈ Dset, (P.filter (fun n => d ∣ n)).card :=
      le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have hreal : (P4.card : ℝ) ≤ ∑ d ∈ Dset, ((P.filter (fun n => d ∣ n)).card : ℝ) := by
      exact_mod_cast hnat
    have hterm : ∀ d ∈ Dset, ((P.filter (fun n => d ∣ n)).card : ℝ) ≤
        1 + x * ((1 : ℝ) / ((d : ℝ) * (orderOf (2 : ZMod d) : ℝ))) := by
      intro d hd
      simp only [Dset, Finset.mem_filter, Finset.mem_Ioc] at hd
      have hD1_ge : 1 ≤ Nat.floor (x / Y ^ 3) := Nat.le_floor (by simpa using (one_le_div hY3_pos).mpr hY3)
      have hd3 : 3 ≤ d := by
        rcases hd.2 with ⟨k, rfl⟩; omega
      have hstep := c3_card_psp_dvd_le (x := x) (by linarith) hd3 hd.2
      have heq : P.filter (fun n => d ∣ n) =
          (Finset.Icc 2 (Nat.floor x)).filter
            (fun n => Odd n ∧ ¬ n.Prime ∧ 2 ^ (n - 1) ≡ 1 [MOD n] ∧ d ∣ n) := by
        ext n; simp only [P, Finset.mem_filter]; tauto
      rw [heq]
      convert hstep using 2
      ring
    have hsum_le : (P4.card : ℝ) ≤ (Dset.card : ℝ) +
        x * ∑ d ∈ Dset, (1 : ℝ) / ((d : ℝ) * (orderOf (2 : ZMod d) : ℝ)) := by
      calc (P4.card : ℝ)
          ≤ ∑ d ∈ Dset, (1 + x * ((1 : ℝ) / ((d : ℝ) * (orderOf (2 : ZMod d) : ℝ)))) :=
            le_trans hreal (Finset.sum_le_sum hterm)
        _ = (Dset.card : ℝ) + x * ∑ d ∈ Dset, (1 : ℝ) / ((d : ℝ) * (orderOf (2 : ZMod d) : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    have hDcard : (Dset.card : ℝ) ≤ x / Y := by
      have h1 : Dset.card ≤ (Finset.Ioc (Nat.floor (x / Y ^ 3)) (Nat.floor (x / Y))).card :=
        Finset.card_filter_le _ _
      have h2 : (Finset.Ioc (Nat.floor (x / Y ^ 3)) (Nat.floor (x / Y))).card ≤ Nat.floor (x / Y) := by
        simp [Nat.card_Ioc]
      exact le_trans (by exact_mod_cast le_trans h1 h2)
        (Nat.floor_le (div_nonneg (by linarith) hY_pos.le))
    have hDsum := c3_class4_sum_bound x Y hx hY hY3
    have hx_mul := mul_le_mul_of_nonneg_left hDsum (show (0 : ℝ) ≤ x by linarith)
    have hring : x * ((1 + 2 * Real.log Y) *
        sSup {r : ℝ | ∃ t : ℝ, x / Y ^ 3 ≤ t ∧ t ≤ x / Y ∧ r = S2 t / t}) =
        (1 + 2 * Real.log Y) * x *
        sSup {r : ℝ | ∃ t : ℝ, x / Y ^ 3 ≤ t ∧ t ≤ x / Y ∧ r = S2 t / t} := by ring
    linarith
  have hP2_eq : (P2 x : ℝ) = (P.card : ℝ) := rfl
  have hring : (3 + Real.log x) * (x / Y) = 3 * (x / Y) + Real.log x * (x / Y) := by ring
  rw [hP2_eq]
  linarith

private lemma c4_primorial_le_four_pow (N : ℕ) :
    ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, p ≤ 4 ^ N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    rcases N with _ | _ | _ | N
    · simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.filter_empty,
        Finset.prod_empty, pow_zero, le_refl]
    · have h1 : (Finset.Icc 1 1).filter Nat.Prime = ∅ := by decide
      rw [h1, Finset.prod_empty]; omega
    · have h2 : (Finset.Icc 1 2).filter Nat.Prime = {2} := by decide
      rw [h2, Finset.prod_singleton]; omega
    · set n := N + 3
      by_cases heven : Even n
      · rcases heven with ⟨k, hk⟩
        have hnp : ¬ n.Prime := by
          intro hp
          have h2 : 2 ∣ n := ⟨k, by omega⟩
          have := (Nat.dvd_prime hp).1 h2
          omega
        have hsub : (Finset.Icc 1 n).filter Nat.Prime = (Finset.Icc 1 (n - 1)).filter Nat.Prime := by
          ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            refine ⟨⟨h1, ?_⟩, hp⟩
            by_contra hlt
            have : p = n := by omega
            exact hnp (this ▸ hp)
          · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨h1, by omega⟩, hp⟩
        rw [hsub]
        calc ∏ p ∈ (Finset.Icc 1 (n - 1)).filter Nat.Prime, p
            ≤ 4 ^ (n - 1) := ih (n - 1) (by omega)
          _ ≤ 4 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
      · have hodd : Odd n := Nat.not_even_iff_odd.1 heven
        rcases hodd with ⟨m, hm⟩
        set S1 := (Finset.Icc 1 (m + 1)).filter Nat.Prime
        set S2 := (Finset.Icc (m + 2) (2 * m + 1)).filter Nat.Prime
        have hunion : (Finset.Icc 1 n).filter Nat.Prime = S1 ∪ S2 := by
          ext p; simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            by_cases hle : p ≤ m + 1
            · left; exact ⟨⟨h1, hle⟩, hp⟩
            · right; exact ⟨⟨by omega, by omega⟩, hp⟩
          · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
        have hdisj : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [S1, S2, Finset.mem_filter, Finset.mem_Icc] at hp1 hp2
          omega
        have h1 : ∏ p ∈ S1, p ≤ 4 ^ (m + 1) := ih (m + 1) (by omega)
        have hdvd_each : ∀ p ∈ S2, p ∣ Nat.choose (2 * m + 1) m := by
          intro p hp
          simp only [S2, Finset.mem_filter, Finset.mem_Icc] at hp
          have hfac : Nat.choose (2 * m + 1) m * m.factorial * (m + 1).factorial = (2 * m + 1).factorial := by
            have := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m + 1 by omega)
            have hsub' : 2 * m + 1 - m = m + 1 := by omega
            rwa [hsub'] at this
          have hpf : p ∣ (2 * m + 1).factorial := hp.2.dvd_factorial.2 hp.1.2
          rw [← hfac] at hpf
          have h1' : ¬ p ∣ m.factorial := by rw [hp.2.dvd_factorial]; omega
          have h2' : ¬ p ∣ (m + 1).factorial := by rw [hp.2.dvd_factorial]; omega
          rcases hp.2.dvd_mul.1 hpf with hpm | hp2
          · rcases hp.2.dvd_mul.1 hpm with hpc | hp1
            · exact hpc
            · exact absurd hp1 h1'
          · exact absurd hp2 h2'
        have hprod_dvd_aux : ∀ T : Finset ℕ, T ⊆ S2 → ∏ p ∈ T, p ∣ Nat.choose (2 * m + 1) m := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro _; simp only [Finset.prod_empty, one_dvd]
          | insert a s ha ihs =>
            intro hsub
            rw [Finset.prod_insert ha]
            have haS2 : a ∈ S2 := hsub (Finset.mem_insert_self a s)
            have hsS2 : s ⊆ S2 := Finset.Subset.trans (Finset.subset_insert a s) hsub
            have hap : a.Prime := (Finset.mem_filter.1 haS2).2
            have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
              refine Nat.Coprime.prod_right fun p hp => ?_
              have hpp : p.Prime := (Finset.mem_filter.1 (hsS2 hp)).2
              exact (Nat.coprime_primes hap hpp).2 (fun h => ha (h ▸ hp))
            exact hcop.mul_dvd_of_dvd_of_dvd (hdvd_each a haS2) (ihs hsS2)
        have h2 : ∏ p ∈ S2, p ≤ Nat.choose (2 * m + 1) m :=
          Nat.le_of_dvd (Nat.choose_pos (by omega)) (hprod_dvd_aux S2 (Finset.Subset.refl S2))
        have hsymm : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
          have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
          have hsub' : 2 * m + 1 - m = m + 1 := by omega
          rw [hsub'] at this
          exact this.symm
        have hchoose_le : Nat.choose (2 * m + 1) m ≤ 4 ^ m := by
          have hsum := Nat.sum_range_choose (2 * m + 1)
          have hpair : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
            intro k hk
            simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hk ⊢
            omega
          have hle_sum : ∑ k ∈ ({m, m + 1} : Finset ℕ), Nat.choose (2 * m + 1) k ≤
              ∑ k ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) k :=
            Finset.sum_le_sum_of_subset hpair
          rw [Finset.sum_pair (by omega : m ≠ m + 1), ← hsymm, hsum] at hle_sum
          have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
            rw [pow_succ, pow_mul]; ring
          omega
        rw [hunion, Finset.prod_union hdisj, hm]
        calc (∏ p ∈ S1, p) * (∏ p ∈ S2, p)
            ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul h1 (le_trans h2 hchoose_le)
          _ = 4 ^ (2 * m + 1) := by rw [← pow_add]; ring

private lemma c4_card_odd_Icc_three_le (N : ℕ) :
    ((Finset.Icc 3 N).filter Odd).card ≤ N / 2 := by
  have hcard := Finset.card_le_card_of_injOn (fun n => (n - 1) / 2)
    (s := (Finset.Icc 3 N).filter Odd) (t := Finset.Icc 1 (N / 2))
    (fun n hn => by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      rcases hn.2 with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by omega
      have hkn : k ≤ N / 2 := by omega
      have hdiv : (n - 1) / 2 = k := by omega
      rw [hdiv]
      exact ⟨hk1, hkn⟩)
    (fun a ha b hb hab => by
      dsimp only at hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
      rcases ha.2 with ⟨ka, hka⟩
      rcases hb.2 with ⟨kb, hkb⟩
      omega)
  rw [Nat.card_Icc] at hcard
  omega

private lemma c4_card_odd_primes_le (x : ℝ) (hx : 1 < x) :
    (((Finset.Icc 3 (Nat.floor x)).filter Nat.Prime).card : ℝ) ≤
      x ^ (3 / 4 : ℝ) / 2 + (8 * Real.log 2 / 3) * (x / Real.log x) := by
  set N := Nat.floor x
  set M := Nat.floor (x ^ (3 / 4 : ℝ))
  set S := (Finset.Icc 3 N).filter Nat.Prime
  set S_lo := S.filter (fun p => p ≤ M)
  set S_hi := S.filter (fun p => ¬ p ≤ M)
  have hcard : S.card = S_lo.card + S_hi.card := (Finset.card_filter_add_card_filter_not _).symm
  have hlo_sub : S_lo ⊆ (Finset.Icc 3 M).filter Odd := by
    intro p hp
    simp only [S_lo, S, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1.1, hp.2⟩, hp.1.2.odd_of_ne_two (by omega)⟩
  have hlo_nat : S_lo.card ≤ M / 2 := le_trans (Finset.card_le_card hlo_sub) (c4_card_odd_Icc_three_le M)
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hM_le : (M : ℝ) ≤ x ^ (3 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hlo_real : (S_lo.card : ℝ) ≤ x ^ (3 / 4 : ℝ) / 2 := by
    have h1 : (S_lo.card : ℝ) ≤ ((M / 2 : ℕ) : ℝ) := by exact_mod_cast hlo_nat
    have h2 : ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) / 2 := by
      have : 2 * (M / 2) ≤ M := Nat.mul_div_le M 2
      have h' : (2 : ℝ) * ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast this
      linarith
    linarith
  have hhi_sub : S_hi ⊆ (Finset.Icc 1 N).filter Nat.Prime := by
    intro p hp
    simp only [S_hi, S, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨by omega, hp.1.1.2⟩, hp.1.2⟩
  have hprod_le : (∏ p ∈ S_hi, p) ≤ 4 ^ N := by
    refine le_trans ?_ (c4_primorial_le_four_pow N)
    exact Finset.prod_le_prod_of_subset_of_one_le hhi_sub (fun p hp _ => by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp; omega)
  have hhi_real : (S_hi.card : ℝ) ≤ (8 * Real.log 2 / 3) * (x / Real.log x) := by
    have hlog_prod : ∑ p ∈ S_hi, Real.log (p : ℝ) ≤ (N : ℝ) * (2 * Real.log 2) := by
      have hpos : (0 : ℝ) < ((∏ p ∈ S_hi, p : ℕ) : ℝ) := by
        exact_mod_cast Finset.prod_pos (fun p hp => by
          have hp' := Finset.mem_Icc.1 (Finset.mem_filter.1 (hhi_sub hp)).1
          omega)
      have hleR : ((∏ p ∈ S_hi, p : ℕ) : ℝ) ≤ (4 : ℝ) ^ N := by exact_mod_cast hprod_le
      have hlog1 : Real.log ((∏ p ∈ S_hi, p : ℕ) : ℝ) ≤ Real.log ((4 : ℝ) ^ N) :=
        Real.log_le_log hpos hleR
      have hcast : ((∏ p ∈ S_hi, p : ℕ) : ℝ) = ∏ p ∈ S_hi, (p : ℝ) := by push_cast; rfl
      rw [hcast, Real.log_prod (fun p hp => by
        have hp' := Finset.mem_Icc.1 (Finset.mem_filter.1 (hhi_sub hp)).1
        exact Nat.cast_ne_zero.2 (by omega))] at hlog1
      have h4 : Real.log ((4 : ℝ) ^ N) = (N : ℝ) * (2 * Real.log 2) := by
        rw [Real.log_pow]
        have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [this, Real.log_pow]; push_cast; ring
      linarith
    have hterm : ∀ p ∈ S_hi, (3 / 4 : ℝ) * Real.log x ≤ Real.log (p : ℝ) := by
      intro p hp
      have hpM : M < p := by simp only [S_hi, Finset.mem_filter] at hp; omega
      have hx34 : x ^ (3 / 4 : ℝ) < (p : ℝ) := (Nat.floor_lt (by positivity)).1 hpM
      have hlog_eq : Real.log (x ^ (3 / 4 : ℝ)) = (3 / 4 : ℝ) * Real.log x := Real.log_rpow hx0 _
      rw [← hlog_eq]
      exact Real.log_le_log (by positivity) (le_of_lt hx34)
    have hsum_ge : (S_hi.card : ℝ) * ((3 / 4 : ℝ) * Real.log x) ≤ ∑ p ∈ S_hi, Real.log (p : ℝ) := by
      calc (S_hi.card : ℝ) * ((3 / 4 : ℝ) * Real.log x)
          = ∑ _p ∈ S_hi, ((3 / 4 : ℝ) * Real.log x) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ S_hi, Real.log (p : ℝ) := Finset.sum_le_sum hterm
    have hN_le : (N : ℝ) ≤ x := Nat.floor_le (le_of_lt hx0)
    have hcomb : (S_hi.card : ℝ) * ((3 / 4 : ℝ) * Real.log x) ≤ x * (2 * Real.log 2) := by
      have h2l : 0 ≤ 2 * Real.log 2 := by positivity
      nlinarith
    rw [show (8 * Real.log 2 / 3) * (x / Real.log x) = (x * (2 * Real.log 2)) / ((3 / 4 : ℝ) * Real.log x) by
      field_simp; ring]
    exact (le_div_iff₀ (by positivity)).2 hcomb
  have hcardR : (S.card : ℝ) = (S_lo.card : ℝ) + (S_hi.card : ℝ) := by exact_mod_cast hcard
  linarith

private lemma c5_five_sqrt_div_log_ge (x : ℝ) (hx : 1 < x) :
    5 * Real.exp 1 / 2 ≤ 5 * Real.sqrt x / Real.log x := by
  have hx0 : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos hx
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have h1 : Real.log (Real.sqrt x / Real.exp 1) ≤ Real.sqrt x / Real.exp 1 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hsqrt_pos he_pos)
  rw [Real.log_div hsqrt_pos.ne' he_pos.ne', Real.log_exp, Real.log_sqrt hx0.le] at h1
  have h2 : Real.log x ≤ 2 * (Real.sqrt x / Real.exp 1) := by linarith
  have h3 : Real.log x * Real.exp 1 ≤ 2 * Real.sqrt x := by
    have := mul_le_mul_of_nonneg_right h2 he_pos.le
    have hr : 2 * (Real.sqrt x / Real.exp 1) * Real.exp 1 = 2 * Real.sqrt x := by
      field_simp [he_pos.ne']
    linarith
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2) hlog_pos]
  nlinarith

private lemma c5_F2_large_scale (x : ℝ) (hx : 4096 ≤ x) :
    x ^ (3 / 8 : ℝ) / 4 + x ^ (1 / 4 : ℝ) / 2 +
      (16 * Real.log 2 / 3) * (Real.sqrt x / Real.log x) < 5 * Real.sqrt x / Real.log x := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos hx1
  set w : ℝ := x ^ (1 / 16 : ℝ) with hw_def
  have hw_pos : 0 < w := Real.rpow_pos_of_pos hx0 _
  have hw4_eq : w ^ (4 : ℕ) = x ^ (1 / 4 : ℝ) := by
    rw [hw_def, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hw6_eq : w ^ (6 : ℕ) = x ^ (3 / 8 : ℝ) := by
    rw [hw_def, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hw8_eq : w ^ (8 : ℕ) = Real.sqrt x := by
    rw [hw_def, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, Real.sqrt_eq_rpow]; norm_num
  have hw16_eq : w ^ (16 : ℕ) = x := by
    rw [hw_def, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hw_ge : (1.6817 : ℝ) ≤ w := by
    by_contra hlt
    push Not at hlt
    have h1 : w ^ (16 : ℕ) < (1.6817 : ℝ) ^ (16 : ℕ) := by gcongr
    rw [hw16_eq] at h1
    norm_num at h1
    linarith
  have hlogw : Real.log (w / 2) ≤ w / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hw_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hlogw
  have hlogx_eq : Real.log x = 16 * Real.log w := by
    rw [← hw16_eq, Real.log_pow]; ring
  have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlogx_ub : Real.log x ≤ 8 * w - 4.909 := by linarith
  have hmain : (w ^ (6 : ℕ) / 4 + w ^ (4 : ℕ) / 2) * Real.log x <
      (5 - 16 * Real.log 2 / 3) * w ^ (8 : ℕ) := by
    have h1 : (w ^ (6 : ℕ) / 4 + w ^ (4 : ℕ) / 2) * Real.log x ≤
        (w ^ (6 : ℕ) / 4 + w ^ (4 : ℕ) / 2) * (8 * w - 4.909) := by
      have hnn : 0 ≤ w ^ (6 : ℕ) / 4 + w ^ (4 : ℕ) / 2 := by positivity
      exact mul_le_mul_of_nonneg_left hlogx_ub hnn
    have hpoly : (w ^ (2 : ℕ) / 4 + 1 / 2) * (8 * w - 4.909) <
        (5 - 16 * 0.6931471808 / 3) * w ^ (4 : ℕ) := by
      have hsq : (1.6817 : ℝ) ^ 2 ≤ w ^ 2 := by nlinarith
      nlinarith [sq_nonneg (w - 1.6817), sq_nonneg (w ^ 2 - 2.8281)]
    have hw4_pos : 0 < w ^ (4 : ℕ) := pow_pos hw_pos 4
    have h2 : (w ^ (6 : ℕ) / 4 + w ^ (4 : ℕ) / 2) * (8 * w - 4.909) <
        (5 - 16 * 0.6931471808 / 3) * w ^ (8 : ℕ) := by
      have := mul_lt_mul_of_pos_right hpoly hw4_pos
      linarith [show (w ^ (2 : ℕ) / 4 + 1 / 2) * (8 * w - 4.909) * w ^ (4 : ℕ) =
          (w ^ (6 : ℕ) / 4 + w ^ (4 : ℕ) / 2) * (8 * w - 4.909) by ring,
        show (5 - 16 * 0.6931471808 / 3) * w ^ (4 : ℕ) * w ^ (4 : ℕ) =
          (5 - 16 * 0.6931471808 / 3) * w ^ (8 : ℕ) by ring]
    have h3 : (5 - 16 * 0.6931471808 / 3) * w ^ (8 : ℕ) <
        (5 - 16 * Real.log 2 / 3) * w ^ (8 : ℕ) := by
      have hw8_pos : 0 < w ^ (8 : ℕ) := pow_pos hw_pos 8
      nlinarith
    linarith
  rw [← hw6_eq, ← hw4_eq, ← hw8_eq]
  have hmul : (w ^ (6 : ℕ) / 4 + w ^ (4 : ℕ) / 2 +
      (16 * Real.log 2 / 3) * (w ^ (8 : ℕ) / Real.log x)) * Real.log x <
      (5 * w ^ (8 : ℕ) / Real.log x) * Real.log x := by
    have hr1 : ((16 * Real.log 2 / 3) * (w ^ (8 : ℕ) / Real.log x)) * Real.log x =
        (16 * Real.log 2 / 3) * w ^ (8 : ℕ) := by field_simp [hlog_pos.ne']
    have hr2 : (5 * w ^ (8 : ℕ) / Real.log x) * Real.log x = 5 * w ^ (8 : ℕ) := by
      field_simp [hlog_pos.ne']
    linarith
  exact lt_of_mul_lt_mul_right hmul hlog_pos.le

private lemma c5_F2_S1_le (x : ℝ) (hx : 4096 ≤ x) :
    let P := (Finset.Icc 3 (Nat.floor x)).filter Nat.Prime
    let y := x ^ (3 / 8 : ℝ)
    ∑ p ∈ P.filter (fun p => p ≤ Nat.floor y), (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ) ≤
      x ^ (3 / 8 : ℝ) / 4 := by
  intro P y
  have hx0 : 0 < x := by linarith
  have hy0 : 0 ≤ y := Real.rpow_nonneg hx0.le _
  have hsub : P.filter (fun p => p ≤ Nat.floor y) ⊆ (Finset.Icc 3 (Nat.floor y)).filter Odd := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1.1, hp.2⟩, hp.1.2.odd_of_ne_two (by omega)⟩
  have hterm : ∀ p ∈ P.filter (fun p => p ≤ Nat.floor y),
      (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ) ≤ 1 / 2 := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp
    have hge : 2 ≤ orderOf (2 : ZMod p) :=
      c1_orderOf_two_ge_two p hp.1.1.1 (hp.1.2.odd_of_ne_two (by omega))
    have hgeR : (2 : ℝ) ≤ (orderOf (2 : ZMod p) : ℝ) := by exact_mod_cast hge
    exact one_div_le_one_div_of_le (by norm_num) hgeR
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : (P.filter (fun p => p ≤ Nat.floor y)).card ≤ Nat.floor y / 2 :=
    (Finset.card_le_card hsub).trans (c4_card_odd_Icc_three_le (Nat.floor y))
  have hcardR : ((P.filter (fun p => p ≤ Nat.floor y)).card : ℝ) ≤ y / 2 := by
    have h1 : ((P.filter (fun p => p ≤ Nat.floor y)).card : ℝ) ≤ (Nat.floor y / 2 : ℕ) := by
      exact_mod_cast hcard
    have h2 : ((Nat.floor y / 2 : ℕ) : ℝ) ≤ (Nat.floor y : ℝ) / 2 := by
      have hdiv : 2 * (Nat.floor y / 2) ≤ Nat.floor y := Nat.mul_div_le _ 2
      have hdivR : (2 : ℝ) * ((Nat.floor y / 2 : ℕ) : ℝ) ≤ (Nat.floor y : ℝ) := by exact_mod_cast hdiv
      linarith
    have h3 : (Nat.floor y : ℝ) ≤ y := Nat.floor_le hy0
    linarith
  linarith

private lemma c6_F2_S2_le (x : ℝ) (hx : 4096 ≤ x) :
    ∑ p ∈ ((Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime).filter
      (fun p => ⌊x ^ (3 / 8 : ℝ)⌋₊ < p ∧ orderOf (2 : ZMod p) ≤ ⌊Real.sqrt x⌋₊),
      (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ)
    ≤ (8 * Real.log 2 / 3) * (Real.sqrt x / Real.log x) := by
  set y : ℝ := x ^ (3 / 8 : ℝ)
  set M : ℕ := ⌊Real.sqrt x⌋₊
  set S2 := ((Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime).filter
    (fun p => ⌊y⌋₊ < p ∧ orderOf (2 : ZMod p) ≤ M)
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hy1 : 1 < y := Real.one_lt_rpow hx1 (by norm_num)
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hlogy_eq : Real.log y = (3 / 8 : ℝ) * Real.log x := Real.log_rpow hx0 (3 / 8 : ℝ)
  have hlogy : 0 < Real.log y := Real.log_pos hy1
  have hmaps : ∀ p ∈ S2, orderOf (2 : ZMod p) ∈ Finset.Icc 2 M := by
    intro p hp
    simp only [S2, Finset.mem_filter, Finset.mem_Icc] at hp
    have hp3 : 3 ≤ p := hp.1.1.1
    have hprime : p.Prime := hp.1.2
    have hodd : Odd p := hprime.odd_of_ne_two (by omega)
    exact Finset.mem_Icc.mpr ⟨c1_orderOf_two_ge_two p hp3 hodd, hp.2.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hterm : ∀ d ∈ Finset.Icc 2 M,
      ∑ p ∈ S2.filter (fun p => orderOf (2 : ZMod p) = d), (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ)
      ≤ Real.log 2 / Real.log y := by
    intro d hd
    have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hrew : ∑ p ∈ S2.filter (fun p => orderOf (2 : ZMod p) = d),
        (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ) =
        ((S2.filter (fun p => orderOf (2 : ZMod p) = d)).card : ℝ) * ((1 : ℝ) / (d : ℝ)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hrew]
    have hsub : S2.filter (fun p => orderOf (2 : ZMod p) = d) ⊆
        (c1_order_fiber d).filter (fun q => ⌊y⌋₊ < q) := by
      intro p hp
      simp only [S2, Finset.mem_filter, Finset.mem_Icc] at hp
      have hp3 : 3 ≤ p := hp.1.1.1.1
      have hprime : p.Prime := hp.1.1.2
      have hord : orderOf (2 : ZMod p) = d := hp.2
      have hle : p ≤ 2 ^ d := by
        have h1 := c1_prime_le_mersenne_of_orderOf hprime hp3
        rw [hord] at h1
        exact le_trans h1 (Nat.sub_le _ _)
      refine Finset.mem_filter.mpr ⟨?_, hp.1.2.1⟩
      unfold c1_order_fiber
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, hle⟩, hprime, hord⟩
    have hcard : ((S2.filter (fun p => orderOf (2 : ZMod p) = d)).card : ℝ) ≤
        (d : ℝ) * Real.log 2 / Real.log y := by
      calc ((S2.filter (fun p => orderOf (2 : ZMod p) = d)).card : ℝ)
          ≤ (((c1_order_fiber d).filter (fun q => ⌊y⌋₊ < q)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ (d : ℝ) * Real.log 2 / Real.log y := c4_card_fiber_gt_le d hd2 y hy1
    calc ((S2.filter (fun p => orderOf (2 : ZMod p) = d)).card : ℝ) * ((1 : ℝ) / (d : ℝ))
        ≤ ((d : ℝ) * Real.log 2 / Real.log y) * ((1 : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = Real.log 2 / Real.log y := by
          field_simp [hd_pos.ne', hlogy.ne']
  calc ∑ d ∈ Finset.Icc 2 M,
        ∑ p ∈ S2.filter (fun p => orderOf (2 : ZMod p) = d), (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ)
      ≤ ∑ _d ∈ Finset.Icc 2 M, (Real.log 2 / Real.log y) := Finset.sum_le_sum hterm
    _ = ((Finset.Icc 2 M).card : ℝ) * (Real.log 2 / Real.log y) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.sqrt x * (Real.log 2 / Real.log y) := by
        have hcard_le : ((Finset.Icc 2 M).card : ℝ) ≤ Real.sqrt x := by
          have h1 : (Finset.Icc 2 M).card ≤ M := by
            rw [Nat.card_Icc]; omega
          exact le_trans (by exact_mod_cast h1) (Nat.floor_le (Real.sqrt_nonneg x))
        exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = (8 * Real.log 2 / 3) * (Real.sqrt x / Real.log x) := by
        rw [hlogy_eq]
        field_simp [hlogx.ne']

private lemma c6_F2_S3_le (x : ℝ) (hx : 4096 ≤ x) :
    ∑ p ∈ ((Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime).filter
      (fun p => ⌊x ^ (3 / 8 : ℝ)⌋₊ < p ∧ ⌊Real.sqrt x⌋₊ < orderOf (2 : ZMod p)),
      (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ)
    ≤ x ^ (1 / 4 : ℝ) / 2 + (8 * Real.log 2 / 3) * (Real.sqrt x / Real.log x) := by
  set S3 := ((Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime).filter
    (fun p => ⌊x ^ (3 / 8 : ℝ)⌋₊ < p ∧ ⌊Real.sqrt x⌋₊ < orderOf (2 : ZMod p))
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hterm : ∀ p ∈ S3, (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ) ≤ 1 / Real.sqrt x := by
    intro p hp
    have hgt : ⌊Real.sqrt x⌋₊ < orderOf (2 : ZMod p) := (Finset.mem_filter.mp hp).2.2
    have hge : Real.sqrt x ≤ (orderOf (2 : ZMod p) : ℝ) := by
      have h1 : Real.sqrt x < (⌊Real.sqrt x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt x)
      have h2 : (⌊Real.sqrt x⌋₊ : ℝ) + 1 ≤ (orderOf (2 : ZMod p) : ℝ) := by
        exact_mod_cast hgt
      linarith
    exact one_div_le_one_div_of_le hsq_pos hge
  have hsub : S3 ⊆ (Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime := Finset.filter_subset _ _
  calc ∑ p ∈ S3, (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ)
      ≤ ∑ _p ∈ S3, (1 / Real.sqrt x) := Finset.sum_le_sum hterm
    _ = (S3.card : ℝ) * (1 / Real.sqrt x) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime).card : ℝ) * (1 / Real.sqrt x) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
    _ ≤ (x ^ (3 / 4 : ℝ) / 2 + (8 * Real.log 2 / 3) * (x / Real.log x)) * (1 / Real.sqrt x) := by
        exact mul_le_mul_of_nonneg_right (c4_card_odd_primes_le x hx1) (by positivity)
    _ = x ^ (1 / 4 : ℝ) / 2 + (8 * Real.log 2 / 3) * (Real.sqrt x / Real.log x) := by
        have h1 : x ^ (3 / 4 : ℝ) / Real.sqrt x = x ^ (1 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx0]
          norm_num
        have h2 : x / Real.sqrt x = Real.sqrt x := by
          rw [div_eq_iff hsq_pos.ne', Real.mul_self_sqrt hx0.le]
        calc (x ^ (3 / 4 : ℝ) / 2 + (8 * Real.log 2 / 3) * (x / Real.log x)) * (1 / Real.sqrt x)
            = (x ^ (3 / 4 : ℝ) / Real.sqrt x) / 2 +
              (8 * Real.log 2 / 3) * ((x / Real.sqrt x) / Real.log x) := by ring
          _ = x ^ (1 / 4 : ℝ) / 2 + (8 * Real.log 2 / 3) * (Real.sqrt x / Real.log x) := by
              rw [h1, h2]

private lemma c6_F2_large (x : ℝ) (hx : 4096 ≤ x) :
    ∑ p ∈ (Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ)
    < 5 * Real.sqrt x / Real.log x := by
  set P := (Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime
  set y : ℝ := x ^ (3 / 8 : ℝ)
  set M : ℕ := ⌊Real.sqrt x⌋₊
  have hsplit1 : ∑ p ∈ P, (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ) =
      ∑ p ∈ P.filter (fun p => p ≤ ⌊y⌋₊), (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ) +
      ∑ p ∈ P.filter (fun p => ⌊y⌋₊ < p), (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ ⌊y⌋₊)]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p; simp only [Finset.mem_filter, not_le]
  have hsplit2 : ∑ p ∈ P.filter (fun p => ⌊y⌋₊ < p), (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ) =
      ∑ p ∈ P.filter (fun p => ⌊y⌋₊ < p ∧ orderOf (2 : ZMod p) ≤ M),
        (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ) +
      ∑ p ∈ P.filter (fun p => ⌊y⌋₊ < p ∧ M < orderOf (2 : ZMod p)),
        (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (P.filter (fun p => ⌊y⌋₊ < p))
        (fun p => orderOf (2 : ZMod p) ≤ M)]
    congr 1 <;> refine Finset.sum_congr ?_ (fun _ _ => rfl) <;> ext p <;>
      simp only [Finset.mem_filter, not_le, and_assoc]
  have hS1 := c5_F2_S1_le x hx
  have hS2 := c6_F2_S2_le x hx
  have hS3 := c6_F2_S3_le x hx
  have hscale := c5_F2_large_scale x hx
  have hsum : ∑ p ∈ P, (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ) ≤
      x ^ (3 / 8 : ℝ) / 4 + x ^ (1 / 4 : ℝ) / 2 +
      (16 * Real.log 2 / 3) * (Real.sqrt x / Real.log x) := by
    rw [hsplit1, hsplit2]
    linarith
  exact lt_of_le_of_lt hsum hscale

private lemma c8_card_primes_Ioc_64_le (N : ℕ) :
    ((Finset.Icc 65 N).filter Nat.Prime).card ≤ N / 3 := by
  have hsub : (Finset.Icc 65 N).filter Nat.Prime ⊆
      (Finset.Icc 5 N).filter (fun n => n % 6 = 1 ∨ n % 6 = 5) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    refine ⟨⟨by omega, hp.1.2⟩, ?_⟩
    have h2 : p % 2 ≠ 0 := by
      intro h0
      have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
      rcases hp.2.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
    have h3 : p % 3 ≠ 0 := by
      intro h0
      have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      rcases hp.2.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
    omega
  have hinj : Set.InjOn (fun n : ℕ => n / 3)
      (((Finset.Icc 5 N).filter (fun n => n % 6 = 1 ∨ n % 6 = 5) : Finset ℕ) : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
    omega
  have hmaps : Set.MapsTo (fun n : ℕ => n / 3)
      (((Finset.Icc 5 N).filter (fun n => n % 6 = 1 ∨ n % 6 = 5) : Finset ℕ) : Set ℕ)
      ((Finset.Icc 1 (N / 3) : Finset ℕ) : Set ℕ) := by
    intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha ⊢
    omega
  calc ((Finset.Icc 65 N).filter Nat.Prime).card
      ≤ ((Finset.Icc 5 N).filter (fun n => n % 6 = 1 ∨ n % 6 = 5)).card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 (N / 3)).card := Finset.card_le_card_of_injOn (fun n => n / 3) hmaps hinj
    _ = N / 3 := by simp only [Nat.card_Icc]; omega

private lemma c8_orderOf_ge_of_pow_le {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 2 ^ k ≤ p) :
    k + 1 ≤ orderOf (2 : ZMod p) := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hd_pos : 0 < orderOf (2 : ZMod p) := c1_orderOf_two_pos p hp3 hodd
  have hdvd : p ∣ 2 ^ orderOf (2 : ZMod p) - 1 := c1_orderOf_two_prime_dvd_mersenne hp hp3
  have hsub_pos : 0 < 2 ^ orderOf (2 : ZMod p) - 1 := by
    have : 2 ^ 1 ≤ 2 ^ orderOf (2 : ZMod p) := Nat.pow_le_pow_right (by omega) hd_pos
    omega
  have hplt : p < 2 ^ orderOf (2 : ZMod p) := by
    have hle := Nat.le_of_dvd hsub_pos hdvd
    omega
  have hlt : 2 ^ k < 2 ^ orderOf (2 : ZMod p) := lt_of_le_of_lt hk hplt
  have hkl : k < orderOf (2 : ZMod p) := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
  omega

private lemma c8_F2_le_64 :
    ∑ p ∈ (Finset.Icc 3 63).filter Nat.Prime,
      (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ) ≤ 23 / 6 := by
  let g : ℕ → ℝ := fun p =>
    if p < 4 then 1 / 2 else if p < 8 then 1 / 3 else
      if p < 16 then 1 / 4 else if p < 32 then 1 / 5 else 1 / 6
  have hle : ∑ p ∈ (Finset.Icc 3 63).filter Nat.Prime, (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ) ≤
      ∑ p ∈ (Finset.Icc 3 63).filter Nat.Prime, g p := by
    apply Finset.sum_le_sum
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    have hb : ∀ k : ℕ, 2 ^ k ≤ p →
        (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ) ≤ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := fun k hk =>
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast c8_orderOf_ge_of_pow_le hp.2 hp.1.1 hk)
    dsimp only [g]
    split_ifs with h4 h8 h16 h32
    · simpa using hb 1 (by omega)
    · simpa using hb 2 (by omega)
    · simpa using hb 3 (by omega)
    · simpa using hb 4 (by omega)
    · simpa using hb 5 (by omega)
  have hset : (Finset.Icc 3 63).filter Nat.Prime =
      ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61} : Finset ℕ) := by decide
  refine hle.trans ?_
  rw [hset]
  norm_num [g]

private lemma c8_F2_small_order_tail (x : ℝ) (hx : 64 ≤ x) :
    ∑ p ∈ (((Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime).filter (fun p => ¬(p ≤ 63))).filter
        (fun p => orderOf (2 : ZMod p) ≤ ⌊Real.sqrt (2 * x)⌋₊),
      (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ) ≤ Real.sqrt (2 * x) / 6 - 1 := by
  set D := ⌊Real.sqrt (2 * x)⌋₊
  set S := (((Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime).filter (fun p => ¬(p ≤ 63))).filter
      (fun p => orderOf (2 : ZMod p) ≤ D)
  have hmaps : ∀ p ∈ S, orderOf (2 : ZMod p) ∈ Finset.Icc 7 D := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨c8_orderOf_ge_of_pow_le hp.1.1.2 hp.1.1.1.1 (by norm_num; omega), hp.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hterm : ∀ d ∈ Finset.Icc 7 D,
      ∑ p ∈ S.filter (fun p => orderOf (2 : ZMod p) = d),
        (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ) ≤ 1 / 6 := by
    intro d hd
    simp only [Finset.mem_Icc] at hd
    have hsum : ∑ p ∈ S.filter (fun p => orderOf (2 : ZMod p) = d),
        (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ) =
        ((S.filter (fun p => orderOf (2 : ZMod p) = d)).card : ℝ) / (d : ℝ) := by
      rw [Finset.sum_congr rfl (fun p hp => by
        simp only [Finset.mem_filter] at hp; rw [hp.2])]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hsum]
    have hsub : S.filter (fun p => orderOf (2 : ZMod p) = d) ⊆
        (c1_order_fiber d).filter (fun q => Nat.floor (64 : ℝ) < q) := by
      intro p hp
      simp only [S, c1_order_fiber, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      have hdvd := c1_orderOf_two_prime_dvd_mersenne hp.1.1.1.2 hp.1.1.1.1.1
      rw [hp.2] at hdvd
      have hpos : 0 < 2 ^ d - 1 := by
        have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hple : p ≤ 2 ^ d := by have := Nat.le_of_dvd hpos hdvd; omega
      have hfl : Nat.floor (64 : ℝ) = 64 := by norm_num
      have hne64 : p ≠ 64 := fun h => by subst h; exact absurd hp.1.1.1.2 (by decide)
      exact ⟨⟨⟨hp.1.1.1.1.1, hple⟩, hp.1.1.1.2, hp.2⟩, by omega⟩
    have hcard : ((S.filter (fun p => orderOf (2 : ZMod p) = d)).card : ℝ) ≤
        (d : ℝ) * Real.log 2 / Real.log 64 :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
        (c4_card_fiber_gt_le d (by omega) (64 : ℝ) (by norm_num))
    have hlog64 : Real.log (64 : ℝ) = 6 * Real.log 2 := by
      have : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hlog64] at hcard
    have hcard' : ((S.filter (fun p => orderOf (2 : ZMod p) = d)).card : ℝ) ≤ (d : ℝ) / 6 := by
      calc ((S.filter (fun p => orderOf (2 : ZMod p) = d)).card : ℝ)
          ≤ (d : ℝ) * Real.log 2 / (6 * Real.log 2) := hcard
        _ = (d : ℝ) / 6 := by field_simp
    exact (div_le_iff₀ hd_pos).mpr (by linarith)
  have h1 : ∑ d ∈ Finset.Icc 7 D,
      ∑ p ∈ S.filter (fun p => orderOf (2 : ZMod p) = d),
        (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ) ≤
      ∑ _d ∈ Finset.Icc 7 D, (1 / 6 : ℝ) := Finset.sum_le_sum hterm
  have hDge : 6 ≤ D := by
    have h6 : (6 : ℝ) ≤ Real.sqrt (2 * x) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
      exact Real.sqrt_le_sqrt (by linarith)
    exact Nat.le_floor h6
  have hDle : (D : ℝ) ≤ Real.sqrt (2 * x) := Nat.floor_le (Real.sqrt_nonneg _)
  have hcardIcc : ((Finset.Icc 7 D).card : ℝ) = (D : ℝ) - 6 := by
    rw [Nat.card_Icc]
    have hnat : D + 1 - 7 = D - 6 := by omega
    rw [hnat, Nat.cast_sub hDge]
    norm_num
  refine h1.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, hcardIcc]
  linarith

private lemma c8_F2_large_order_tail (x : ℝ) (hx : 64 ≤ x) :
    ∑ p ∈ (((Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime).filter (fun p => ¬(p ≤ 63))).filter
        (fun p => ¬(orderOf (2 : ZMod p) ≤ ⌊Real.sqrt (2 * x)⌋₊)),
      (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ) ≤ Real.sqrt (2 * x) / 6 := by
  set D := ⌊Real.sqrt (2 * x)⌋₊
  set L := (((Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime).filter (fun p => ¬(p ≤ 63))).filter
      (fun p => ¬(orderOf (2 : ZMod p) ≤ D))
  have hsq_pos : 0 < Real.sqrt (2 * x) := Real.sqrt_pos.mpr (by linarith)
  have hterm : ∀ p ∈ L, (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ) ≤ 1 / Real.sqrt (2 * x) := by
    intro p hp
    simp only [L, Finset.mem_filter] at hp
    have hlt : Real.sqrt (2 * x) < (D : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle : (D : ℝ) + 1 ≤ (orderOf (2 : ZMod p) : ℝ) := by
      exact_mod_cast (show D + 1 ≤ orderOf (2 : ZMod p) by omega)
    exact one_div_le_one_div_of_le hsq_pos (le_of_lt (lt_of_lt_of_le hlt hle))
  have hsub : L ⊆ (Finset.Icc 65 ⌊x⌋₊).filter Nat.Prime := by
    intro p hp
    simp only [L, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    have hne64 : p ≠ 64 := fun h => by subst h; exact absurd hp.1.1.2 (by decide)
    exact ⟨⟨by omega, hp.1.1.1.2⟩, hp.1.1.2⟩
  have hcard_nat : L.card ≤ ⌊x⌋₊ / 3 :=
    (Finset.card_le_card hsub).trans (c8_card_primes_Ioc_64_le ⌊x⌋₊)
  have hcard : (L.card : ℝ) ≤ x / 3 := by
    have h1 : (L.card : ℝ) ≤ ((⌊x⌋₊ / 3 : ℕ) : ℝ) := Nat.cast_le.mpr hcard_nat
    have h2 : ((⌊x⌋₊ / 3 : ℕ) : ℝ) * 3 ≤ (⌊x⌋₊ : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ 3
    have h3 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    linarith
  have hsum : ∑ p ∈ L, (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ) ≤ (L.card : ℝ) / Real.sqrt (2 * x) := by
    calc ∑ p ∈ L, (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ)
        ≤ ∑ _p ∈ L, (1 / Real.sqrt (2 * x)) := Finset.sum_le_sum hterm
      _ = (L.card : ℝ) / Real.sqrt (2 * x) := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hident : (x / 3) / Real.sqrt (2 * x) = Real.sqrt (2 * x) / 6 := by
    have hsq : Real.sqrt (2 * x) * Real.sqrt (2 * x) = 2 * x :=
      Real.mul_self_sqrt (by linarith)
    rw [div_eq_div_iff (ne_of_gt hsq_pos) (by norm_num)]
    linarith
  calc ∑ p ∈ L, (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ)
      ≤ (L.card : ℝ) / Real.sqrt (2 * x) := hsum
    _ ≤ (x / 3) / Real.sqrt (2 * x) := div_le_div_of_nonneg_right hcard (le_of_lt hsq_pos)
    _ = Real.sqrt (2 * x) / 6 := hident

private lemma c8_F2_mid_bound (x : ℝ) (hx : 64 ≤ x) :
    ∑ p ∈ (Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime,
      (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ) ≤ 17 / 6 + (Real.sqrt 2 / 3) * Real.sqrt x := by
  set P := (Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime
  rw [← Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ 63)]
  have hP1 : P.filter (fun p => p ≤ 63) = (Finset.Icc 3 63).filter Nat.Prime := by
    ext p
    simp only [P, Finset.mem_filter, Finset.mem_Icc]
    have h64 : 64 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
    constructor
    · rintro ⟨⟨⟨h1, _⟩, hp⟩, h3⟩
      exact ⟨⟨h1, h3⟩, hp⟩
    · rintro ⟨⟨h1, h3⟩, hp⟩
      exact ⟨⟨⟨h1, by omega⟩, hp⟩, h3⟩
  rw [hP1, ← Finset.sum_filter_add_sum_filter_not (P.filter (fun p => ¬(p ≤ 63)))
      (fun p => orderOf (2 : ZMod p) ≤ ⌊Real.sqrt (2 * x)⌋₊)]
  dsimp only [P]
  have h1 := c8_F2_le_64
  have h2 := c8_F2_small_order_tail x hx
  have h3 := c8_F2_large_order_tail x hx
  have hsq : Real.sqrt (2 * x) = Real.sqrt 2 * Real.sqrt x := Real.sqrt_mul (by norm_num) x
  linarith

private lemma c8_F2_small_lt (x : ℝ) (hx2 : 2 ≤ x) (hx4 : x < 4096) :
    ∑ p ∈ (Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime,
      (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ) < 5 * Real.sqrt x / Real.log x := by
  by_cases h64 : x < 64
  · have hsub : (Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime ⊆ (Finset.Icc 3 63).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      have hfl : ⌊x⌋₊ ≤ 63 := by
        have : ⌊x⌋₊ < 64 := (Nat.floor_lt (by linarith)).mpr (by norm_num; linarith)
        omega
      exact ⟨⟨hp.1.1, hp.1.2.trans hfl⟩, hp.2⟩
    have hle : ∑ p ∈ (Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ) ≤
        23 / 6 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans c8_F2_le_64
    have hge := c5_five_sqrt_div_log_ge x (by linarith)
    have he := Real.exp_one_gt_d9
    linarith
  · have h64' : 64 ≤ x := not_lt.mp h64
    have hmid := c8_F2_mid_bound x h64'
    have hsq2 : Real.sqrt 2 < 1.4143 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hlog2 : Real.log 2 < 0.6932 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hstep : ∀ (b : ℝ) (k : ℕ), x ≤ b → b = (2 : ℝ) ^ k →
        (17 / 6 + (1.4143 / 3) * Real.sqrt x) * ((k : ℝ) * 0.6932) < 5 * Real.sqrt x →
        ∑ p ∈ (Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime,
          (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ) < 5 * Real.sqrt x / Real.log x := by
      intro b k hxb hb hkey
      have hlogx : Real.log x ≤ (k : ℝ) * Real.log 2 := by
        calc Real.log x ≤ Real.log b := Real.log_le_log (by linarith) hxb
          _ = Real.log ((2 : ℝ) ^ k) := by rw [hb]
          _ = (k : ℝ) * Real.log 2 := Real.log_pow 2 k
      have hlogx' : Real.log x ≤ (k : ℝ) * 0.6932 := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith
      have hsqx0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
      have hmid' : ∑ p ∈ (Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime,
          (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ) ≤ 17 / 6 + (1.4143 / 3) * Real.sqrt x := by
        nlinarith
      rw [lt_div_iff₀ hlog_pos]
      have hposL : 0 ≤ 17 / 6 + (1.4143 / 3) * Real.sqrt x := by positivity
      have h1 : (∑ p ∈ (Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime,
          (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ)) * Real.log x ≤
          (17 / 6 + (1.4143 / 3) * Real.sqrt x) * ((k : ℝ) * 0.6932) :=
        mul_le_mul hmid' hlogx' (le_of_lt hlog_pos) hposL
      linarith
    by_cases h256 : x ≤ 256
    · have hs8 : (8 : ℝ) ≤ Real.sqrt x := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
        exact Real.sqrt_le_sqrt (by linarith)
      exact hstep 256 8 h256 (by norm_num) (by norm_num; linarith)
    · have h256' : 256 < x := not_le.mp h256
      by_cases h1024 : x ≤ 1024
      · have hs16 : (16 : ℝ) ≤ Real.sqrt x := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)]
          exact Real.sqrt_le_sqrt (by linarith)
        exact hstep 1024 10 h1024 (by norm_num) (by norm_num; linarith)
      · have h1024' : 1024 < x := not_le.mp h1024
        have hs32 : (32 : ℝ) ≤ Real.sqrt x := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 32)]
          exact Real.sqrt_le_sqrt (by linarith)
        exact hstep 4096 12 (le_of_lt hx4) (by norm_num) (by norm_num; linarith)

private lemma c8_neg_log_one_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    -Real.log (1 - u) ≤ 2 * u := by
  have hpos : 0 < 1 - u := by linarith
  have h1 : Real.log ((1 - u)⁻¹) ≤ (1 - u)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h1
  have h2 : (1 - u)⁻¹ - 1 ≤ 2 * u := by
    have hmul : (1 - u) * ((1 - u)⁻¹ - 1) = u := by
      rw [mul_sub, mul_inv_cancel₀ (ne_of_gt hpos), mul_one]
      ring
    nlinarith
  linarith

private lemma c8_rankin_card_le (S : Finset ℕ) (x β : ℝ) (_hx : 1 ≤ x) (_hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ (n : ℝ) ≤ x) :
    (S.card : ℝ) ≤ x ^ (1 - β) * ∑ n ∈ S, (n : ℝ) ^ (-(1 - β)) := by
  have hterm : ∀ n ∈ S, (1 : ℝ) ≤ x ^ (1 - β) * (n : ℝ) ^ (-(1 - β)) := by
    intro n hn
    rcases hS n hn with ⟨hn1, hnx⟩
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow : (n : ℝ) ^ (1 - β) ≤ x ^ (1 - β) :=
      Real.rpow_le_rpow (le_of_lt hn0) hnx (by linarith)
    rw [Real.rpow_neg (le_of_lt hn0)]
    have hnp : 0 < (n : ℝ) ^ (1 - β) := Real.rpow_pos_of_pos hn0 _
    calc (1 : ℝ) = (n : ℝ) ^ (1 - β) * ((n : ℝ) ^ (1 - β))⁻¹ := (mul_inv_cancel₀ (ne_of_gt hnp)).symm
      _ ≤ x ^ (1 - β) * ((n : ℝ) ^ (1 - β))⁻¹ :=
        mul_le_mul_of_nonneg_right hpow (le_of_lt (inv_pos.mpr hnp))
  calc (S.card : ℝ) = ∑ _n ∈ S, (1 : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ n ∈ S, (x ^ (1 - β) * (n : ℝ) ^ (-(1 - β))) := Finset.sum_le_sum hterm
    _ = x ^ (1 - β) * ∑ n ∈ S, (n : ℝ) ^ (-(1 - β)) := (Finset.mul_sum _ _ _).symm

private lemma c9_sum_Icc_rpow_le_div (N : ℕ) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-(1 - β)) ≤ (N : ℝ) ^ β / β := by
  induction N with
  | zero =>
    simp [Real.zero_rpow (ne_of_gt hβ0)]
  | succ n ih =>
    cases n with
    | zero =>
      simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.one_rpow]
      rw [le_div_iff₀ hβ0]
      linarith
    | succ m =>
      have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 2 ∉ Finset.Icc 1 (m + 1) := by simp
      rw [hsplit, Finset.sum_insert hnot]
      have ha : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hab : ((m + 1 : ℕ) : ℝ) < ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : m + 1 < m + 2)
      let f : ℝ → ℝ := fun t => t ^ β / β
      have hcont : ContinuousOn f (Set.Icc ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ)) := by
        intro t ht
        exact ((Real.continuousAt_rpow_const t β (Or.inl (ne_of_gt (lt_of_lt_of_le ha ht.1)))).div_const β).continuousWithinAt
      have hderiv : ∀ t ∈ Set.Ioo ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ),
          HasDerivAt f (t ^ (β - 1)) t := by
        intro t ht
        have ht0 : t ≠ 0 := ne_of_gt (lt_trans ha ht.1)
        have h1 := (Real.hasDerivAt_rpow_const (p := β) (x := t) (Or.inl ht0)).div_const β
        have h2 : β * t ^ (β - 1) / β = t ^ (β - 1) := by
          field_simp [ne_of_gt hβ0]
        rwa [h2] at h1
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t => t ^ (β - 1)) hab hcont hderiv
      have hdenom : ((m + 2 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
      rw [hdenom, div_one] at hslope
      have hc_le : ((m + 2 : ℕ) : ℝ) ^ (-(1 - β)) ≤ c ^ (β - 1) := by
        have hexp : -(1 - β) = β - 1 := by ring
        rw [hexp]
        exact Real.rpow_le_rpow_of_nonpos (lt_trans ha hc.1) (le_of_lt hc.2) (by linarith)
      dsimp only [f] at hslope
      linarith

private lemma c9_geom_sum_le_inv_one_sub (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ k ≤ (1 - r)⁻¹ := by
  rw [geom_sum_eq (ne_of_lt hr1)]
  have h1r : 0 < 1 - r := by linarith
  have hrN : 0 ≤ r ^ N := pow_nonneg hr0 N
  have h_eq : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
    rw [← neg_div_neg_eq]; ring_nf
  rw [h_eq, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h1r)

private lemma c9_dyadic_prime_block_sum_le (k : ℕ) (hk : 1 ≤ k) :
    ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      4 / (k : ℝ) := by
  let Pk := (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime
  have hsub : Pk ⊆ (Finset.Icc 1 (2 ^ (k + 1))).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hIoc, hpr⟩
    rcases Finset.mem_Ioc.mp hIoc with ⟨hlo, hhi⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, hhi⟩, hpr⟩
  have hprod : (2 ^ k) ^ Pk.card ≤ 4 ^ (2 ^ (k + 1)) := calc
    (2 ^ k) ^ Pk.card = ∏ _p ∈ Pk, 2 ^ k := (Finset.prod_const _).symm
    _ ≤ ∏ p ∈ Pk, p := Finset.prod_le_prod fun p hp =>
        le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    _ ≤ ∏ p ∈ (Finset.Icc 1 (2 ^ (k + 1))).filter Nat.Prime, p :=
        Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ =>
          (Finset.mem_filter.mp hp).2.one_le
    _ ≤ 4 ^ (2 ^ (k + 1)) := c4_primorial_le_four_pow (2 ^ (k + 1))
  have hpow : 2 ^ (k * Pk.card) ≤ 2 ^ (4 * 2 ^ k) := by
    have h4 : 4 ^ (2 ^ (k + 1)) = 2 ^ (4 * 2 ^ k) := by
      have : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [this, ← pow_mul]
      congr 1; ring
    rw [pow_mul, ← h4]
    exact hprod
  have hnat : k * Pk.card ≤ 4 * 2 ^ k :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow
  have hreal : (k : ℝ) * (Pk.card : ℝ) ≤ 4 * (2 : ℝ) ^ k := by exact_mod_cast hnat
  have hsum : ∑ p ∈ Pk, (1 : ℝ) / (p : ℝ) ≤ (Pk.card : ℝ) / (2 : ℝ) ^ k := by
    calc ∑ p ∈ Pk, (1 : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ Pk, (1 : ℝ) / (2 : ℝ) ^ k := Finset.sum_le_sum fun p hp => by
          have hgt : (2 : ℝ) ^ k < (p : ℝ) := by
            exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
          exact one_div_le_one_div_of_le (by positivity) (le_of_lt hgt)
      _ = (Pk.card : ℝ) / (2 : ℝ) ^ k := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  refine le_trans hsum ?_
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [div_le_div_iff₀ (by positivity) hkpos]
  linarith

private lemma c9_harmonic_le_one_add_log (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (K : ℝ) := by
  induction K, hK using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
    rw [Real.log_div (ne_of_gt hk_pos) (ne_of_gt hk1_pos)] at hlog
    have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
      push_cast
      field_simp
      ring
    rw [hsub] at hlog
    linarith

private lemma c9_sum_rpow_le_euler_prod (S P : Finset ℕ) (σ : ℝ) (hσ : 0 < σ)
    (hP : ∀ p ∈ P, p.Prime)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ ∀ q, q.Prime → q ∣ n → q ∈ P) :
    ∑ n ∈ S, (n : ℝ) ^ (-σ) ≤ ∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  classical
  induction P using Finset.induction generalizing S with
  | empty =>
    have hsub : S ⊆ {1} := by
      intro n hn
      rw [Finset.mem_singleton]
      by_contra h1
      exact Finset.notMem_empty _ ((hS n hn).2 _ (Nat.minFac_prime h1) (Nat.minFac_dvd n))
    calc ∑ n ∈ S, (n : ℝ) ^ (-σ)
        ≤ ∑ n ∈ ({1} : Finset ℕ), (n : ℝ) ^ (-σ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => Real.rpow_nonneg (Nat.cast_nonneg x) _)
      _ = 1 := by simp
      _ = ∏ p ∈ (∅ : Finset ℕ), (1 - (p : ℝ) ^ (-σ))⁻¹ := by simp
  | @insert p P hpP ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p P)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    let f : ℕ → ℕ × ℕ := fun n => (n.factorization p, n / p ^ (n.factorization p))
    let K : ℕ := S.sup (fun n => n.factorization p)
    let S' : Finset ℕ := S.image (fun n => n / p ^ (n.factorization p))
    have hdecomp : ∀ n ∈ S, p ^ (f n).1 * (f n).2 = n := fun n _ =>
      Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
    have hf_inj : Set.InjOn f S := by
      intro a ha b hb hab
      have ha' := hdecomp a ha
      have hb' := hdecomp b hb
      rw [hab] at ha'
      omega
    have hS' : ∀ m ∈ S', 1 ≤ m ∧ ∀ q, q.Prime → q ∣ m → q ∈ P := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
      have hn1 : 1 ≤ n := (hS n hn).1
      have hmul : p ^ (n.factorization p) * (n / p ^ (n.factorization p)) = n := hdecomp n hn
      have hm1 : 1 ≤ n / p ^ (n.factorization p) :=
        Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega
      refine ⟨hm1, fun q hq hqm => ?_⟩
      have hqn : q ∣ n := dvd_trans hqm ⟨p ^ (n.factorization p), by rw [mul_comm, hmul]⟩
      rcases Finset.mem_insert.mp ((hS n hn).2 q hq hqn) with hqp | hqP
      · exfalso
        rw [hqp] at hqm
        have hpdvd : p ^ (n.factorization p + 1) ∣ n := by
          rcases hqm with ⟨t, ht⟩
          exact ⟨t, by rw [pow_succ, mul_assoc, ← ht, hmul]⟩
        have hle := (hp.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp hpdvd
        omega
      · exact hqP
    have hterm : ∀ n ∈ S, (n : ℝ) ^ (-σ) = ((p : ℝ) ^ (-σ)) ^ (f n).1 * ((f n).2 : ℝ) ^ (-σ) := by
      intro n hn
      have hmul : (n : ℝ) = ((p : ℝ) ^ (f n).1) * ((f n).2 : ℝ) := by
        exact_mod_cast (hdecomp n hn).symm
      rw [hmul, Real.mul_rpow (pow_nonneg (Nat.cast_nonneg p) _) (Nat.cast_nonneg _)]
      congr 1
      rw [← Real.rpow_natCast (p : ℝ) (f n).1, ← Real.rpow_mul (Nat.cast_nonneg p),
          mul_comm, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
    have hsub : S.image f ⊆ Finset.range (K + 1) ×ˢ S' := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_image_of_mem _ hn⟩
      have hle : n.factorization p ≤ K := Finset.le_sup (f := fun n => n.factorization p) hn
      dsimp only [f]; omega
    let g : ℕ × ℕ → ℝ := fun x => ((p : ℝ) ^ (-σ)) ^ x.1 * (x.2 : ℝ) ^ (-σ)
    have hsum1 : ∑ n ∈ S, (n : ℝ) ^ (-σ) ≤
        (∑ k ∈ Finset.range (K + 1), ((p : ℝ) ^ (-σ)) ^ k) * (∑ m ∈ S', (m : ℝ) ^ (-σ)) := by
      calc ∑ n ∈ S, (n : ℝ) ^ (-σ)
          = ∑ n ∈ S, g (f n) := Finset.sum_congr rfl hterm
        _ = ∑ x ∈ S.image f, g x := (Finset.sum_image (f := g) hf_inj).symm
        _ ≤ ∑ x ∈ Finset.range (K + 1) ×ˢ S', g x :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ =>
              mul_nonneg (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _) _)
                (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        _ = (∑ k ∈ Finset.range (K + 1), ((p : ℝ) ^ (-σ)) ^ k) * (∑ m ∈ S', (m : ℝ) ^ (-σ)) := by
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hr0 : 0 ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg (by linarith) _
    have hr1 : (p : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
    rw [Finset.prod_insert hpP]
    exact le_trans hsum1 (mul_le_mul
      (c9_geom_sum_le_inv_one_sub ((p : ℝ) ^ (-σ)) hr0 hr1 (K + 1))
      (ih S' hP' hS')
      (Finset.sum_nonneg (fun m _ => Real.rpow_nonneg (Nat.cast_nonneg m) _))
      (inv_nonneg.mpr (by linarith)))

private lemma c10_sum_union_le {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

private lemma c10_sum_biUnion_le {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.biUnion_empty, Finset.sum_empty, le_refl]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg (fun x _ => hf x)
    linarith

private lemma c10_F2_lt_five_sqrt_div_log (x : ℝ) (hx : 2 ≤ x) :
    ∑ p ∈ (Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ) <
      5 * Real.sqrt x / Real.log x := by
  by_cases h : x < 4096
  · exact c8_F2_small_lt x hx h
  · exact c6_F2_large x (not_lt.mp h)

private lemma c10_antitone_sum_le_Icc (A : Finset ℕ) (hA : ∀ a ∈ A, 1 ≤ a)
    (s : ℝ) (hs : 0 ≤ s) :
    ∑ a ∈ A, (a : ℝ) ^ (-s) ≤ ∑ k ∈ Finset.Icc 1 A.card, (k : ℝ) ^ (-s) := by
  let e := A.orderEmbOfFin rfl
  have hge : ∀ (n : ℕ) (hn : n < A.card), n + 1 ≤ e ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero =>
      intro hn
      exact hA _ (Finset.orderEmbOfFin_mem A rfl ⟨0, hn⟩)
    | succ m ih =>
      intro hn
      have hm : m < A.card := Nat.lt_of_succ_lt hn
      have h1 : m + 1 ≤ e ⟨m, hm⟩ := ih hm
      have h2 : e ⟨m, hm⟩ < e ⟨m + 1, hn⟩ := e.strictMono (Nat.lt_succ_self m)
      omega
  have hL : ∑ a ∈ A, (a : ℝ) ^ (-s) = ∑ i : Fin A.card, ((e i : ℕ) : ℝ) ^ (-s) := by
    symm
    refine Finset.sum_bij (fun (i : Fin A.card) _ => e i) ?_ ?_ ?_ ?_
    · intro i _
      exact Finset.orderEmbOfFin_mem A rfl i
    · intro i _ j _ hij
      exact e.injective hij
    · intro a ha
      have hmem : a ∈ Set.range (⇑e) := by
        rw [Finset.range_orderEmbOfFin A rfl]
        exact ha
      rcases hmem with ⟨i, rfl⟩
      exact ⟨i, Finset.mem_univ i, rfl⟩
    · intro _ _
      rfl
  have hR : ∑ k ∈ Finset.Icc 1 A.card, (k : ℝ) ^ (-s) =
      ∑ i : Fin A.card, (((i.1 + 1 : ℕ) : ℝ)) ^ (-s) := by
    symm
    refine Finset.sum_bij (fun (i : Fin A.card) _ => i.1 + 1) ?_ ?_ ?_ ?_
    · intro i _
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i _ j _ hij
      exact Fin.ext (by omega)
    · intro k hk
      rw [Finset.mem_Icc] at hk
      refine ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only
      omega
    · intro _ _
      rfl
  rw [hL, hR]
  refine Finset.sum_le_sum (fun i _ => ?_)
  refine Real.rpow_le_rpow_of_nonpos ?_ ?_ (by linarith)
  · positivity
  · exact_mod_cast hge i.1 i.2

private lemma c10_euler_prod_le_exp (P : Finset ℕ) (σ : ℝ)
    (hP : ∀ p ∈ P, 1 ≤ p ∧ (p : ℝ) ^ (-σ) ≤ 1 / 2) :
    ∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ Real.exp (2 * ∑ p ∈ P, (p : ℝ) ^ (-σ)) := by
  have hterm : ∀ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ Real.exp (2 * (p : ℝ) ^ (-σ)) := by
    intro p hp
    have hu0 : 0 ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg (by positivity) _
    have hu1 : (p : ℝ) ^ (-σ) ≤ 1 / 2 := (hP p hp).2
    have hlog : -Real.log (1 - (p : ℝ) ^ (-σ)) ≤ 2 * (p : ℝ) ^ (-σ) :=
      c8_neg_log_one_sub_le hu0 hu1
    have hpos : 0 < 1 - (p : ℝ) ^ (-σ) := by linarith
    have heq : (1 - (p : ℝ) ^ (-σ))⁻¹ = Real.exp (-Real.log (1 - (p : ℝ) ^ (-σ))) := by
      rw [Real.exp_neg, Real.exp_log hpos]
    rw [heq]
    exact Real.exp_le_exp.mpr hlog
  induction P using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, mul_zero, Real.exp_zero, le_refl]
  | insert p P hp ih =>
    rw [Finset.prod_insert hp, Finset.sum_insert hp, mul_add, Real.exp_add]
    have h1 := hterm p (Finset.mem_insert_self p P)
    have h2 := ih (fun q hq => hP q (Finset.mem_insert_of_mem hq))
      (fun q hq => hterm q (Finset.mem_insert_of_mem hq))
    have hprod_nn : 0 ≤ ∏ q ∈ P, (1 - (q : ℝ) ^ (-σ))⁻¹ := by
      refine Finset.prod_nonneg (fun q hq => ?_)
      have hu1 := (hP q (Finset.mem_insert_of_mem hq)).2
      have hpos : 0 < 1 - (q : ℝ) ^ (-σ) := by linarith
      positivity
    exact mul_le_mul h1 h2 hprod_nn (Real.exp_nonneg _)

private lemma c10_fiber_rpow_sum_le (d : ℕ) (hd : 2 ≤ d) (F : Finset ℕ) (β : ℝ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hF : ∀ p ∈ F, p.Prime ∧ d ∣ p - 1) :
    ∑ p ∈ F, (p : ℝ) ^ (-(1 - β)) ≤
      (d : ℝ) ^ (-(1 - β)) * ((F.card : ℝ) ^ β / β) := by
  let g : ℕ → ℕ := fun p => (p - 1) / d
  have hmul : ∀ p ∈ F, d * g p = p - 1 := fun p hp =>
    Nat.mul_div_cancel' (hF p hp).2
  have hg_pos : ∀ p ∈ F, 1 ≤ g p := by
    intro p hp
    have hp2 : 2 ≤ p := (hF p hp).1.two_le
    have hdle : d ≤ p - 1 := Nat.le_of_dvd (by omega) (hF p hp).2
    exact Nat.div_pos hdle (by omega)
  have hg_inj : Set.InjOn g F := by
    intro p1 hp1 p2 hp2 heq
    have hm1 := hmul p1 hp1
    have hm2 := hmul p2 hp2
    have hp1_2 : 2 ≤ p1 := (hF p1 hp1).1.two_le
    have hp2_2 : 2 ≤ p2 := (hF p2 hp2).1.two_le
    rw [heq] at hm1
    omega
  have hterm : ∀ p ∈ F, (p : ℝ) ^ (-(1 - β)) ≤ (d : ℝ) ^ (-(1 - β)) * (g p : ℝ) ^ (-(1 - β)) := by
    intro p hp
    have hgp : 1 ≤ g p := hg_pos p hp
    have hdp : d * g p ≤ p := by
      have hm := hmul p hp
      omega
    have hmul_rpow : ((d * g p : ℕ) : ℝ) ^ (-(1 - β)) =
        (d : ℝ) ^ (-(1 - β)) * (g p : ℝ) ^ (-(1 - β)) := by
      rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
    rw [← hmul_rpow]
    refine Real.rpow_le_rpow_of_nonpos ?_ ?_ (by linarith)
    · have : 0 < d * g p := Nat.mul_pos (by omega) (by omega)
      positivity
    · exact_mod_cast hdp
  have hsum_img : ∑ p ∈ F, (g p : ℝ) ^ (-(1 - β)) = ∑ a ∈ F.image g, (a : ℝ) ^ (-(1 - β)) := by
    rw [Finset.sum_image (f := fun a : ℕ => (a : ℝ) ^ (-(1 - β)))
      (fun p1 hp1 p2 hp2 heq => hg_inj hp1 hp2 heq)]
  have hcard : (F.image g).card = F.card := Finset.card_image_of_injOn hg_inj
  have hA : ∀ a ∈ F.image g, 1 ≤ a := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
    exact hg_pos p hp
  have hdnn : 0 ≤ (d : ℝ) ^ (-(1 - β)) := Real.rpow_nonneg (by positivity) _
  calc ∑ p ∈ F, (p : ℝ) ^ (-(1 - β))
      ≤ ∑ p ∈ F, (d : ℝ) ^ (-(1 - β)) * (g p : ℝ) ^ (-(1 - β)) := Finset.sum_le_sum hterm
    _ = (d : ℝ) ^ (-(1 - β)) * ∑ p ∈ F, (g p : ℝ) ^ (-(1 - β)) := (Finset.mul_sum _ _ _).symm
    _ = (d : ℝ) ^ (-(1 - β)) * ∑ a ∈ F.image g, (a : ℝ) ^ (-(1 - β)) := by rw [hsum_img]
    _ ≤ (d : ℝ) ^ (-(1 - β)) * ∑ k ∈ Finset.Icc 1 (F.image g).card, (k : ℝ) ^ (-(1 - β)) :=
        mul_le_mul_of_nonneg_left (c10_antitone_sum_le_Icc (F.image g) hA (1 - β) (by linarith)) hdnn
    _ = (d : ℝ) ^ (-(1 - β)) * ∑ k ∈ Finset.Icc 1 F.card, (k : ℝ) ^ (-(1 - β)) := by rw [hcard]
    _ ≤ (d : ℝ) ^ (-(1 - β)) * ((F.card : ℝ) ^ β / β) :=
        mul_le_mul_of_nonneg_left (c9_sum_Icc_rpow_le_div F.card β hβ0 hβ1) hdnn

private lemma c10_sum_inv_primes_le_log_log (K : ℕ) (hK : 1 ≤ K) :
    ∑ p ∈ (Finset.Icc 2 (2 ^ (K + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      1 / 2 + 4 * (1 + Real.log (K : ℝ)) := by
  have hsub : (Finset.Icc 2 (2 ^ (K + 1))).filter Nat.Prime ⊆
      ({2} : Finset ℕ) ∪ (Finset.Icc 1 K).biUnion (fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hp2, hp_le⟩, hp_prime⟩
    rw [Finset.mem_union]
    by_cases h2 : p = 2
    · left
      exact Finset.mem_singleton.mpr h2
    · right
      rw [Finset.mem_biUnion]
      have hp3 : 3 ≤ p := by omega
      let k := Nat.log 2 (p - 1)
      have hk1 : 1 ≤ k := by
        have h2le : 2 ^ 1 ≤ p - 1 := by omega
        exact Nat.le_log_of_pow_le (by omega) h2le
      have hpow_le : 2 ^ k ≤ p - 1 := Nat.pow_log_le_self 2 (by omega)
      have hlt_pow : p - 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) (p - 1)
      have hkK : k ≤ K := by
        by_contra hgt
        have hkgt : K + 1 ≤ k := by omega
        have h1 : 2 ^ (K + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hkgt
        omega
      refine ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkK⟩, ?_⟩
      rw [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨by omega, by omega⟩, hp_prime⟩
  have hnn : ∀ p : ℕ, 0 ≤ (1 : ℝ) / (p : ℝ) := fun p => by positivity
  calc ∑ p ∈ (Finset.Icc 2 (2 ^ (K + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ ({2} : Finset ℕ) ∪ (Finset.Icc 1 K).biUnion
            (fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime), (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hnn p)
    _ ≤ ∑ p ∈ ({2} : Finset ℕ), (1 : ℝ) / (p : ℝ) +
        ∑ p ∈ (Finset.Icc 1 K).biUnion
            (fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime), (1 : ℝ) / (p : ℝ) :=
        c10_sum_union_le _ _ _ hnn
    _ ≤ (1 : ℝ) / 2 +
        ∑ k ∈ Finset.Icc 1 K, ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
          (1 : ℝ) / (p : ℝ) := by
        rw [Finset.sum_singleton, Nat.cast_ofNat]
        linarith [c10_sum_biUnion_le (Finset.Icc 1 K)
          (fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime) (fun p => (1 : ℝ) / (p : ℝ)) hnn]
    _ ≤ 1 / 2 + ∑ k ∈ Finset.Icc 1 K, (4 / (k : ℝ)) := by
        have hsum : ∑ k ∈ Finset.Icc 1 K,
            ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
            ∑ k ∈ Finset.Icc 1 K, (4 / (k : ℝ)) :=
          Finset.sum_le_sum (fun k hk =>
            c9_dyadic_prime_block_sum_le k (Finset.mem_Icc.mp hk).1)
        linarith
    _ = 1 / 2 + 4 * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) := by
        rw [Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun k _ => ?_)
        ring
    _ ≤ 1 / 2 + 4 * (1 + Real.log (K : ℝ)) := by
        linarith [c9_harmonic_le_one_add_log K hK]

private lemma c10_rankin_fiber_euler_bound
    (S P P₀ D : Finset ℕ) (F : ℕ → Finset ℕ) (x β : ℝ)
    (hx : 1 ≤ x) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hP_prime : ∀ p ∈ P, p.Prime)
    (hP_half : ∀ p ∈ P, (p : ℝ) ^ (-(1 - β)) ≤ 1 / 2)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ (n : ℝ) ≤ x ∧ ∀ q, q.Prime → q ∣ n → q ∈ P)
    (hP_cov : P ⊆ P₀ ∪ D.biUnion F)
    (hD : ∀ d ∈ D, 2 ≤ d)
    (hF : ∀ d ∈ D, ∀ p ∈ F d, p.Prime ∧ d ∣ p - 1) :
    (S.card : ℝ) ≤
      x ^ (1 - β) * Real.exp
        (2 * ∑ p ∈ P₀, (p : ℝ) ^ (-(1 - β)) +
         (2 / β) * ∑ d ∈ D, (d : ℝ) ^ (-(1 - β)) * ((F d).card : ℝ) ^ β) := by
  have hnn : ∀ p : ℕ, 0 ≤ (p : ℝ) ^ (-(1 - β)) := fun p => Real.rpow_nonneg (by positivity) _
  have hsumP : ∑ p ∈ P, (p : ℝ) ^ (-(1 - β)) ≤
      ∑ p ∈ P₀, (p : ℝ) ^ (-(1 - β)) +
      (1 / β) * ∑ d ∈ D, (d : ℝ) ^ (-(1 - β)) * ((F d).card : ℝ) ^ β := by
    calc ∑ p ∈ P, (p : ℝ) ^ (-(1 - β))
        ≤ ∑ p ∈ P₀ ∪ D.biUnion F, (p : ℝ) ^ (-(1 - β)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hP_cov (fun p _ _ => hnn p)
      _ ≤ ∑ p ∈ P₀, (p : ℝ) ^ (-(1 - β)) + ∑ p ∈ D.biUnion F, (p : ℝ) ^ (-(1 - β)) :=
          c10_sum_union_le P₀ (D.biUnion F) _ hnn
      _ ≤ ∑ p ∈ P₀, (p : ℝ) ^ (-(1 - β)) + ∑ d ∈ D, ∑ p ∈ F d, (p : ℝ) ^ (-(1 - β)) := by
          linarith [c10_sum_biUnion_le D F _ hnn]
      _ ≤ ∑ p ∈ P₀, (p : ℝ) ^ (-(1 - β)) +
          ∑ d ∈ D, (d : ℝ) ^ (-(1 - β)) * (((F d).card : ℝ) ^ β / β) := by
          have hfib : ∑ d ∈ D, ∑ p ∈ F d, (p : ℝ) ^ (-(1 - β)) ≤
              ∑ d ∈ D, (d : ℝ) ^ (-(1 - β)) * (((F d).card : ℝ) ^ β / β) :=
            Finset.sum_le_sum (fun d hd =>
              c10_fiber_rpow_sum_le d (hD d hd) (F d) β hβ0 hβ1 (hF d hd))
          linarith
      _ = ∑ p ∈ P₀, (p : ℝ) ^ (-(1 - β)) +
          (1 / β) * ∑ d ∈ D, (d : ℝ) ^ (-(1 - β)) * ((F d).card : ℝ) ^ β := by
          rw [Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl (fun d _ => ?_)
          ring
  have hexp_le : 2 * ∑ p ∈ P, (p : ℝ) ^ (-(1 - β)) ≤
      2 * ∑ p ∈ P₀, (p : ℝ) ^ (-(1 - β)) +
      (2 / β) * ∑ d ∈ D, (d : ℝ) ^ (-(1 - β)) * ((F d).card : ℝ) ^ β := by
    have hmul2 : 2 * ((1 / β) * ∑ d ∈ D, (d : ℝ) ^ (-(1 - β)) * ((F d).card : ℝ) ^ β) =
        (2 / β) * ∑ d ∈ D, (d : ℝ) ^ (-(1 - β)) * ((F d).card : ℝ) ^ β := by ring
    linarith
  have hx0 : 0 ≤ x ^ (1 - β) := Real.rpow_nonneg (by linarith) _
  calc (S.card : ℝ)
      ≤ x ^ (1 - β) * ∑ n ∈ S, (n : ℝ) ^ (-(1 - β)) :=
        c8_rankin_card_le S x β hx (le_of_lt hβ0) (le_of_lt hβ1)
          (fun n hn => ⟨(hS n hn).1, (hS n hn).2.1⟩)
    _ ≤ x ^ (1 - β) * ∏ p ∈ P, (1 - (p : ℝ) ^ (-(1 - β)))⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ hx0
        exact c9_sum_rpow_le_euler_prod S P (1 - β) (by linarith) hP_prime
          (fun n hn => ⟨(hS n hn).1, (hS n hn).2.2⟩)
    _ ≤ x ^ (1 - β) * Real.exp (2 * ∑ p ∈ P, (p : ℝ) ^ (-(1 - β))) := by
        refine mul_le_mul_of_nonneg_left ?_ hx0
        exact c10_euler_prod_le_exp P (1 - β) (fun p hp => ⟨(hP_prime p hp).one_le, hP_half p hp⟩)
    _ ≤ x ^ (1 - β) * Real.exp
          (2 * ∑ p ∈ P₀, (p : ℝ) ^ (-(1 - β)) +
           (2 / β) * ∑ d ∈ D, (d : ℝ) ^ (-(1 - β)) * ((F d).card : ℝ) ^ β) := by
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hx0

private lemma c11_prime_set_rpow_sum_le
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (K : ℕ) (hK : 1 ≤ K) :
    ∑ p ∈ Q, (p : ℝ) ^ (-σ) ≤
      ((2 ^ (K + 1) : ℕ) : ℝ) ^ (1 - σ) * (1 / 2 + 4 * (1 + Real.log (K : ℝ))) +
      (Q.card : ℝ) * ((2 ^ (K + 1) : ℕ) : ℝ) ^ (-σ) := by
  set T : ℕ := 2 ^ (K + 1)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  rw [← Finset.sum_filter_add_sum_filter_not Q (fun p => p ≤ T)]
  refine add_le_add ?_ ?_
  · have hsub : Q.filter (fun p => p ≤ T) ⊆ (Finset.Icc 2 T).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨(hQ p hp.1).two_le, hp.2⟩, hQ p hp.1⟩
    calc ∑ p ∈ Q.filter (fun p => p ≤ T), (p : ℝ) ^ (-σ)
        ≤ ∑ p ∈ Q.filter (fun p => p ≤ T), (T : ℝ) ^ (1 - σ) * ((1 : ℝ) / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [Finset.mem_filter] at hp
          have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hQ p hp.1).pos
          have heq : (p : ℝ) ^ (-σ) = (p : ℝ) ^ (1 - σ) * ((1 : ℝ) / (p : ℝ)) := by
            rw [one_div, ← Real.rpow_neg_one (p : ℝ), ← Real.rpow_add hp_pos]
            congr 1; ring
          rw [heq]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (le_of_lt hp_pos) (by exact_mod_cast hp.2) (by linarith))
            (by positivity)
      _ = (T : ℝ) ^ (1 - σ) * ∑ p ∈ Q.filter (fun p => p ≤ T), (1 : ℝ) / (p : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ (T : ℝ) ^ (1 - σ) * ∑ p ∈ (Finset.Icc 2 T).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (le_of_lt hT_pos) _)
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ (T : ℝ) ^ (1 - σ) * (1 / 2 + 4 * (1 + Real.log (K : ℝ))) :=
          mul_le_mul_of_nonneg_left (c10_sum_inv_primes_le_log_log K hK)
            (Real.rpow_nonneg (le_of_lt hT_pos) _)
  · calc ∑ p ∈ Q.filter (fun p => ¬ p ≤ T), (p : ℝ) ^ (-σ)
        ≤ ∑ _p ∈ Q.filter (fun p => ¬ p ≤ T), (T : ℝ) ^ (-σ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [Finset.mem_filter, not_le] at hp
          exact Real.rpow_le_rpow_of_nonpos hT_pos (by exact_mod_cast le_of_lt hp.2) (by linarith)
      _ = ((Q.filter (fun p => ¬ p ≤ T)).card : ℝ) * (T : ℝ) ^ (-σ) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Q.card : ℝ) * (T : ℝ) ^ (-σ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (le_of_lt hT_pos) _)
          exact_mod_cast Finset.card_filter_le Q _

private lemma c11_divisor_sum_rpow_le
    (m : ℕ) (hm : 1 ≤ m) (σ : ℝ) (hσ_lo : 2 / 3 ≤ σ) (hσ_hi : σ < 1)
    (K : ℕ) (hK : 1 ≤ K) :
    ∑ d ∈ m.divisors, (d : ℝ) ^ (-σ) ≤
      4 * Real.exp (2 * (((2 ^ (K + 1) : ℕ) : ℝ) ^ (1 - σ) * (1 / 2 + 4 * (1 + Real.log (K : ℝ))) +
        (m.primeFactors.card : ℝ) * ((2 ^ (K + 1) : ℕ) : ℝ) ^ (-σ))) := by
  have hm0 : m ≠ 0 := by omega
  have hS : ∀ d ∈ m.divisors, 1 ≤ d ∧ ∀ q, q.Prime → q ∣ d → q ∈ m.primeFactors := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    refine ⟨Nat.pos_of_ne_zero (fun h0 => hm0 (by simpa [h0] using hd.1)), ?_⟩
    intro q hq hqd
    exact Nat.mem_primeFactors.mpr ⟨hq, dvd_trans hqd hd.1, hm0⟩
  have heuler := c9_sum_rpow_le_euler_prod m.divisors m.primeFactors σ (by linarith)
    (fun p hp => Nat.prime_of_mem_primeFactors hp) hS
  set Q := m.primeFactors.erase 2
  have hQ_prime : ∀ p ∈ Q, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  have hQ_half : ∀ p ∈ Q, 1 ≤ p ∧ (p : ℝ) ^ (-σ) ≤ 1 / 2 := by
    intro p hp
    have hpp := hQ_prime p hp
    have hpne : p ≠ 2 := Finset.ne_of_mem_erase hp
    have hp3 : 3 ≤ p := by have := hpp.two_le; omega
    refine ⟨hpp.one_le, ?_⟩
    have h1 : (p : ℝ) ^ (-σ) ≤ (3 : ℝ) ^ (-(2 / 3 : ℝ)) := by
      calc (p : ℝ) ^ (-σ) ≤ (3 : ℝ) ^ (-σ) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp3) (by linarith)
        _ ≤ (3 : ℝ) ^ (-(2 / 3 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (3 : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 1 / 2 := by
      have hpow : ((3 : ℝ) ^ (-(2 / 3 : ℝ))) ^ (3 : ℕ) ≤ (1 / 2 : ℝ) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have : (-(2 / 3 : ℝ)) * (3 : ℕ) = (-2 : ℤ) := by norm_num
        rw [this, Real.rpow_intCast]; norm_num
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (-(2 / 3 : ℝ)),
                 sq_nonneg ((3 : ℝ) ^ (-(2 / 3 : ℝ)) - 1 / 2)]
    linarith
  have hQ_prod_nonneg : 0 ≤ ∏ p ∈ Q, (1 - (p : ℝ) ^ (-σ))⁻¹ :=
    Finset.prod_nonneg fun p hp => inv_nonneg.mpr (by linarith [(hQ_half p hp).2])
  have h2_le : (1 - (2 : ℝ) ^ (-σ))⁻¹ ≤ 4 := by
    have h2a : (2 : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-(2 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2b : (2 : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 3 / 4 := by
      have hpow : ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ (3 : ℕ) ≤ (3 / 4 : ℝ) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have : (-(2 / 3 : ℝ)) * (3 : ℕ) = (-2 : ℤ) := by norm_num
        rw [this, Real.rpow_intCast]; norm_num
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(2 / 3 : ℝ)),
                 sq_nonneg ((2 : ℝ) ^ (-(2 / 3 : ℝ)) - 3 / 4)]
    have hden : (1 / 4 : ℝ) ≤ 1 - (2 : ℝ) ^ (-σ) := by linarith
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hpeel : ∏ p ∈ m.primeFactors, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤
      4 * ∏ p ∈ Q, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
    by_cases h2 : 2 ∈ m.primeFactors
    · rw [← Finset.mul_prod_erase m.primeFactors _ h2]
      exact mul_le_mul_of_nonneg_right h2_le hQ_prod_nonneg
    · have hQeq : Q = m.primeFactors := Finset.erase_eq_of_notMem h2
      rw [hQeq] at hQ_prod_nonneg ⊢
      linarith
  have hexp_arg : ∑ p ∈ Q, (p : ℝ) ^ (-σ) ≤
      ((2 ^ (K + 1) : ℕ) : ℝ) ^ (1 - σ) * (1 / 2 + 4 * (1 + Real.log (K : ℝ))) +
      (m.primeFactors.card : ℝ) * ((2 ^ (K + 1) : ℕ) : ℝ) ^ (-σ) := by
    have h1 := c11_prime_set_rpow_sum_le Q hQ_prime σ (by linarith) hσ_hi K hK
    have hcard : (Q.card : ℝ) ≤ (m.primeFactors.card : ℝ) := by
      exact_mod_cast Finset.card_erase_le
    have hTpos : 0 ≤ ((2 ^ (K + 1) : ℕ) : ℝ) ^ (-σ) := Real.rpow_nonneg (by positivity) _
    nlinarith
  calc ∑ d ∈ m.divisors, (d : ℝ) ^ (-σ)
      ≤ ∏ p ∈ m.primeFactors, (1 - (p : ℝ) ^ (-σ))⁻¹ := heuler
    _ ≤ 4 * ∏ p ∈ Q, (1 - (p : ℝ) ^ (-σ))⁻¹ := hpeel
    _ ≤ 4 * Real.exp (2 * ∑ p ∈ Q, (p : ℝ) ^ (-σ)) :=
        mul_le_mul_of_nonneg_left (c10_euler_prod_le_exp Q σ hQ_half) (by norm_num)
    _ ≤ 4 * Real.exp (2 * (((2 ^ (K + 1) : ℕ) : ℝ) ^ (1 - σ) * (1 / 2 + 4 * (1 + Real.log (K : ℝ))) +
          (m.primeFactors.card : ℝ) * ((2 ^ (K + 1) : ℕ) : ℝ) ^ (-σ))) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        linarith

private lemma c12_log_le_rpow_div {u a : ℝ} (hu : 0 < u) (ha : 0 < a) :
    Real.log u ≤ u ^ a / a := by
  have h1 : Real.log (u ^ a) ≤ u ^ a - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu a)
  rw [Real.log_rpow hu] at h1
  rw [le_div_iff₀ ha]
  linarith

private lemma c12_log_div_le_one_third {u : ℝ} (hu : 36 ≤ u) :
    Real.log u / u ≤ 1 / 3 := by
  have hu0 : 0 < u := by linarith
  have h1 : Real.log u ≤ u ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) :=
    c12_log_le_rpow_div hu0 (by norm_num)
  rw [← Real.sqrt_eq_rpow] at h1
  have hs6 : 6 ≤ Real.sqrt u := by
    have h := Real.sqrt_le_sqrt hu
    have h36 : Real.sqrt 36 = 6 := by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hsq : 6 * Real.sqrt u ≤ u := by
    have hmul := Real.mul_self_sqrt hu0.le
    nlinarith
  rw [div_le_div_iff₀ hu0 (by norm_num : (0 : ℝ) < 3)]
  linarith

private lemma c13_omega_le_two_mul_log (m : ℕ) (hm : 1 ≤ m) :
    (m.primeFactors.card : ℝ) ≤ 2 * Real.log (m : ℝ) := by
  have hpow : 2 ^ m.primeFactors.card ≤ m := by
    have h1 : 2 ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, (2 : ℕ) :=
      (Finset.prod_const (2 : ℕ)).symm
    have h2 : ∏ _p ∈ m.primeFactors, (2 : ℕ) ≤ ∏ p ∈ m.primeFactors, p :=
      Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    have h3 : ∏ p ∈ m.primeFactors, p ≤ m :=
      Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)
    omega
  have hpowR : (2 : ℝ) ^ m.primeFactors.card ≤ (m : ℝ) := by
    exact_mod_cast hpow
  have hlog : Real.log ((2 : ℝ) ^ m.primeFactors.card) ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow] at hlog
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  nlinarith

private lemma c14_divsum_exponent_le (x σ θ : ℝ) (K : ℕ)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hu_ge : 36 ≤ Real.log (Real.log x))
    (hη_pow : 100 + 32 / ((1 - θ) / 2) ≤ (Real.log (Real.log x)) ^ ((1 - θ) / 2))
    (hσ : 1 - σ = θ * Real.log (Real.log (Real.log x)) / Real.log (Real.log x))
    (hK_lo : Real.log x ≤ ((2 ^ (K + 1) : ℕ) : ℝ))
    (hK_hi : ((2 ^ (K + 1) : ℕ) : ℝ) ≤ 2 * Real.log x)
    (hK_le : (K : ℝ) ≤ 2 * Real.log (Real.log x)) :
    2 * (((2 ^ (K + 1) : ℕ) : ℝ) ^ (1 - σ) * (1 / 2 + 4 * (1 + Real.log (K : ℝ)))
         + (2 * Real.log x) * ((2 ^ (K + 1) : ℕ) : ℝ) ^ (-σ))
      ≤ (1 / 2) * Real.log (Real.log x) := by
  set u := Real.log (Real.log x)
  set η := (1 - θ) / 2
  set B := ((2 ^ (K + 1) : ℕ) : ℝ)
  have hu_pos : 0 < u := by linarith
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have hB_ge : (2 : ℝ) ≤ B := by
    dsimp [B]
    have h1 : 2 ≤ 2 ^ (K + 1) := by
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := K)
      omega
    exact_mod_cast h1
  have hlogx_pos : 0 < Real.log x := by linarith
  have hB_pos : 0 < B := by linarith
  have h1σ_pos : 0 < 1 - σ := by
    rw [hσ]
    have hlu : 0 < Real.log u := Real.log_pos (by linarith)
    positivity
  have h1σ_le : 1 - σ ≤ 1 / 3 := by
    rw [hσ, mul_div_assoc]
    have h1 := c12_log_div_le_one_third hu_ge
    have h2 : 0 ≤ Real.log u / u := div_nonneg (Real.log_nonneg (by linarith)) hu_pos.le
    nlinarith
  have hlogx_rpow : (Real.log x) ^ (1 - σ) = u ^ θ := by
    rw [Real.rpow_def_of_pos hlogx_pos, Real.rpow_def_of_pos hu_pos]
    congr 1
    change u * (1 - σ) = Real.log u * θ
    rw [hσ, ← mul_div_assoc, mul_comm u, mul_div_assoc, div_self hu_pos.ne', mul_one, mul_comm]
  have hB_rpow : B ^ (1 - σ) ≤ 2 * u ^ θ := by
    have h1 : B ^ (1 - σ) ≤ (2 * Real.log x) ^ (1 - σ) :=
      Real.rpow_le_rpow hB_pos.le hK_hi h1σ_pos.le
    rw [Real.mul_rpow (by norm_num) hlogx_pos.le, hlogx_rpow] at h1
    have h2 : (2 : ℝ) ^ (1 - σ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_one] at h2
    have huθ : 0 ≤ u ^ θ := Real.rpow_nonneg hu_pos.le _
    nlinarith
  have hB_neg : (2 * Real.log x) * B ^ (-σ) ≤ 4 * u ^ θ := by
    have hsplit : B ^ (-σ) = B ^ (1 - σ) / B := by
      have : -σ = (1 - σ) + (-1 : ℝ) := by ring
      rw [this, Real.rpow_add hB_pos, Real.rpow_neg_one, div_eq_mul_inv]
    rw [hsplit]
    have hdiv : 2 * Real.log x * (B ^ (1 - σ) / B) = 2 * (Real.log x / B) * B ^ (1 - σ) := by ring
    rw [hdiv]
    have hrat : Real.log x / B ≤ 1 := (div_le_one hB_pos).2 hK_lo
    have hBr : 0 ≤ B ^ (1 - σ) := Real.rpow_nonneg hB_pos.le _
    nlinarith
  have hlogK : Real.log (K : ℝ) ≤ 1 + u ^ η / η := by
    by_cases hK0 : K = 0
    · subst hK0
      simp only [Nat.cast_zero, Real.log_zero]
      have : 0 ≤ u ^ η / η := div_nonneg (Real.rpow_nonneg hu_pos.le _) hη_pos.le
      linarith
    · have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hK0)
      have h1 : Real.log (K : ℝ) ≤ Real.log (2 * u) := Real.log_le_log hK_pos hK_le
      rw [Real.log_mul (by norm_num) hu_pos.ne'] at h1
      have h2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      have h3 : Real.log u ≤ u ^ η / η := c12_log_le_rpow_div hu_pos hη_pos
      linarith
  have huη_ge1 : 1 ≤ u ^ η := Real.one_le_rpow (by linarith) hη_pos.le
  have huθ_nn : 0 ≤ u ^ θ := Real.rpow_nonneg hu_pos.le _
  have huη_nn : 0 ≤ u ^ η := Real.rpow_nonneg hu_pos.le _
  have hterm1 : B ^ (1 - σ) * (1 / 2 + 4 * (1 + Real.log (K : ℝ)))
      ≤ (17 + 8 / η) * (u ^ θ * u ^ η) := by
    have hfac : 1 / 2 + 4 * (1 + Real.log (K : ℝ)) ≤ (17 / 2 + 4 / η) * u ^ η := by
      have : (17 / 2 + 4 / η) * u ^ η = (17 / 2) * u ^ η + 4 * (u ^ η / η) := by ring
      rw [this]
      linarith
    have hfac_nn : 0 ≤ 1 / 2 + 4 * (1 + Real.log (K : ℝ)) := by
      have : 0 ≤ Real.log (K : ℝ) := by
        by_cases hK0 : K = 0
        · subst hK0; simp only [Nat.cast_zero, Real.log_zero, le_refl]
        · exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hK0)
      linarith
    calc B ^ (1 - σ) * (1 / 2 + 4 * (1 + Real.log (K : ℝ)))
        ≤ (2 * u ^ θ) * ((17 / 2 + 4 / η) * u ^ η) :=
          mul_le_mul hB_rpow hfac hfac_nn (by positivity)
      _ = (17 + 8 / η) * (u ^ θ * u ^ η) := by ring
  have hcomb : 2 * (B ^ (1 - σ) * (1 / 2 + 4 * (1 + Real.log (K : ℝ)))
      + (2 * Real.log x) * B ^ (-σ)) ≤ (42 + 16 / η) * (u ^ θ * u ^ η) := by
    have h4 : 4 * u ^ θ ≤ 4 * (u ^ θ * u ^ η) := by nlinarith
    have hring : 2 * ((17 + 8 / η) * (u ^ θ * u ^ η) + 4 * (u ^ θ * u ^ η))
        = (42 + 16 / η) * (u ^ θ * u ^ η) := by ring
    linarith
  have hhalf : 42 + 16 / η ≤ (1 / 2) * u ^ η := by
    have hring : (1 / 2 : ℝ) * (100 + 32 / η) = 50 + 16 / η := by ring
    linarith
  have hprod : (u ^ θ * u ^ η) * u ^ η = u := by
    rw [← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos]
    have : θ + η + η = 1 := by dsimp [η]; ring
    rw [this, Real.rpow_one]
  calc 2 * (B ^ (1 - σ) * (1 / 2 + 4 * (1 + Real.log (K : ℝ)))
        + (2 * Real.log x) * B ^ (-σ))
      ≤ (42 + 16 / η) * (u ^ θ * u ^ η) := hcomb
    _ ≤ ((1 / 2) * u ^ η) * (u ^ θ * u ^ η) :=
        mul_le_mul_of_nonneg_right hhalf (mul_nonneg huθ_nn huη_nn)
    _ = (1 / 2) * ((u ^ θ * u ^ η) * u ^ η) := by ring
    _ = (1 / 2) * u := by rw [hprod]

private lemma c14_divisor_sum_le_four_sqrt_log (m : ℕ) (x σ θ : ℝ)
    (hm1 : 1 ≤ m) (hmx : (m : ℝ) ≤ x)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hu_ge : 36 ≤ Real.log (Real.log x))
    (hη_pow : 100 + 32 / ((1 - θ) / 2) ≤ (Real.log (Real.log x)) ^ ((1 - θ) / 2))
    (hσ : 1 - σ = θ * Real.log (Real.log (Real.log x)) / Real.log (Real.log x)) :
    ∑ d ∈ m.divisors, (d : ℝ) ^ (-σ) ≤ 4 * Real.sqrt (Real.log x) := by
  have hx1 : 1 ≤ x := le_trans (by exact_mod_cast hm1) hmx
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlogx_pos : 0 < Real.log x := lt_of_le_of_ne hlogx_nn (fun h => by
    rw [← h, Real.log_zero] at hu_ge; linarith)
  have h37 : (37 : ℝ) ≤ Real.log x := by
    have h1 : Real.exp 36 ≤ Real.log x := by
      rw [← Real.exp_log hlogx_pos]; exact Real.exp_le_exp.2 hu_ge
    have h2 : (36 : ℝ) + 1 ≤ Real.exp 36 := Real.add_one_le_exp 36
    linarith
  have hu_pos : 0 < Real.log (Real.log x) := by linarith
  have hσ_hi : σ < 1 := by
    have hlu : 0 < Real.log (Real.log (Real.log x)) := Real.log_pos (by linarith)
    have : 0 < 1 - σ := by rw [hσ]; positivity
    linarith
  have hσ_lo : 2 / 3 ≤ σ := by
    have h1 := c12_log_div_le_one_third hu_ge
    have h2 : 0 ≤ Real.log (Real.log (Real.log x)) / Real.log (Real.log x) :=
      div_nonneg (Real.log_nonneg (by linarith)) hu_pos.le
    have h3 : 1 - σ ≤ 1 / 3 := by rw [hσ, mul_div_assoc]; nlinarith
    linarith
  set n := ⌊Real.log x⌋₊
  set K := Nat.log 2 n
  have hn2 : 2 ≤ n := Nat.le_floor (by push_cast; linarith)
  have hK1 : 1 ≤ K := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hK_lo : Real.log x ≤ ((2 ^ (K + 1) : ℕ) : ℝ) := by
    have hlt : n < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hfl : Real.log x < (n : ℝ) + 1 := Nat.lt_floor_add_one (Real.log x)
    have hcast : (n : ℝ) + 1 ≤ ((2 ^ (K + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
    linarith
  have hK_hi : ((2 ^ (K + 1) : ℕ) : ℝ) ≤ 2 * Real.log x := by
    have hle : 2 ^ K ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hle2 : 2 ^ (K + 1) ≤ 2 * n := by rw [pow_succ]; omega
    have hfl : (n : ℝ) ≤ Real.log x := Nat.floor_le hlogx_pos.le
    have hcast : ((2 ^ (K + 1) : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hle2
    linarith
  have hK_le : (K : ℝ) ≤ 2 * Real.log (Real.log x) := by
    have h2K : (2 : ℝ) ^ K ≤ Real.log x := by
      have hle : 2 ^ K ≤ n := Nat.pow_log_le_self 2 (by omega)
      have hfl : (n : ℝ) ≤ Real.log x := Nat.floor_le hlogx_pos.le
      have hc : ((2 ^ K : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
      push_cast at hc
      linarith
    have hlog2K : (K : ℝ) * Real.log 2 ≤ Real.log (Real.log x) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) h2K
    have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    nlinarith
  have hom : (m.primeFactors.card : ℝ) ≤ 2 * Real.log x := by
    have h1 := c13_omega_le_two_mul_log m hm1
    have h2 : Real.log (m : ℝ) ≤ Real.log x := Real.log_le_log (by exact_mod_cast hm1) hmx
    linarith
  have hB_nn : 0 ≤ ((2 ^ (K + 1) : ℕ) : ℝ) ^ (-σ) := Real.rpow_nonneg (by positivity) _
  have hbase := c11_divisor_sum_rpow_le m hm1 σ hσ_lo hσ_hi K hK1
  have hexp := c14_divsum_exponent_le x σ θ K hθ0 hθ1 hu_ge hη_pow hσ hK_lo hK_hi hK_le
  have hstep : 2 * (((2 ^ (K + 1) : ℕ) : ℝ) ^ (1 - σ) * (1 / 2 + 4 * (1 + Real.log (K : ℝ)))
      + (m.primeFactors.card : ℝ) * ((2 ^ (K + 1) : ℕ) : ℝ) ^ (-σ))
      ≤ (1 / 2) * Real.log (Real.log x) := by
    have hm_le : (m.primeFactors.card : ℝ) * ((2 ^ (K + 1) : ℕ) : ℝ) ^ (-σ)
        ≤ (2 * Real.log x) * ((2 ^ (K + 1) : ℕ) : ℝ) ^ (-σ) :=
      mul_le_mul_of_nonneg_right hom hB_nn
    linarith
  have hsqrt : Real.exp ((1 / 2 : ℝ) * Real.log (Real.log x)) = Real.sqrt (Real.log x) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hlogx_pos, mul_comm]
  calc ∑ d ∈ m.divisors, (d : ℝ) ^ (-σ)
      ≤ 4 * Real.exp (2 * (((2 ^ (K + 1) : ℕ) : ℝ) ^ (1 - σ) * (1 / 2 + 4 * (1 + Real.log (K : ℝ)))
          + (m.primeFactors.card : ℝ) * ((2 ^ (K + 1) : ℕ) : ℝ) ^ (-σ))) := hbase
    _ ≤ 4 * Real.exp ((1 / 2) * Real.log (Real.log x)) := by
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hstep) (by norm_num)
    _ = 4 * Real.sqrt (Real.log x) := by rw [hsqrt]

private lemma c14_exp_le_L_rpow_neg (x β γ E : ℝ)
    (hx : 1 < x) (_hu_pos : 0 < Real.log (Real.log x))
    (hE : E ≤ (β - γ * Real.log (Real.log (Real.log x)) / Real.log (Real.log x)) * Real.log x) :
    x * Real.exp (-(β * Real.log x) + E)
      ≤ x * (Real.exp (Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x))) ^ (-γ) := by
  have hx_pos : 0 < x := by linarith
  have hL_pos : 0 < Real.exp (Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x)) :=
    Real.exp_pos _
  rw [Real.rpow_def_of_pos hL_pos, Real.log_exp]
  apply mul_le_mul_of_nonneg_left _ hx_pos.le
  apply Real.exp_le_exp.2
  have hring : (Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x)) * (-γ)
      = -(γ * Real.log (Real.log (Real.log x)) / Real.log (Real.log x) * Real.log x) := by ring
  rw [hring]
  linarith

private lemma c15_rankin_error_budget (x C κ γ E₀ : ℝ)
    (hx : 1 < x) (hu_ge : 36 ≤ Real.log (Real.log x))
    (hC : 1 ≤ C) (hγ : 0 < γ) (hκ : γ < κ)
    (hE₀ : E₀ ≤ ((κ - γ) / 2) * (Real.log (Real.log (Real.log x)) / Real.log (Real.log x)) * Real.log x)
    (hlogx : (1024 * C / (κ * (κ - γ))) ^ 4 ≤ Real.log x) :
    E₀ + (8 * C / (κ * Real.log (Real.log (Real.log x)) / Real.log (Real.log x))) * Real.sqrt (Real.log x)
      ≤ (κ * Real.log (Real.log (Real.log x)) / Real.log (Real.log x)
          - γ * Real.log (Real.log (Real.log x)) / Real.log (Real.log x)) * Real.log x := by
  set L : ℝ := Real.log x
  set u : ℝ := Real.log L
  set w : ℝ := Real.log u
  have hL_pos : 0 < L := Real.log_pos hx
  have hu_pos : 0 < u := by linarith
  have hw_ge1 : 1 ≤ w := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) hu_ge)
  have hw_pos : 0 < w := by linarith
  have hκ_pos : 0 < κ := by linarith
  have hκγ_pos : 0 < κ - γ := by linarith
  have hu_le : u ≤ 8 * L ^ ((1 : ℝ) / 8) := by
    have h := c12_log_le_rpow_div hL_pos (by norm_num : (0 : ℝ) < 1 / 8)
    linarith
  have hu2_le : u ^ 2 ≤ 64 * L ^ ((1 : ℝ) / 4) := by
    have h1 : u ^ 2 ≤ (8 * L ^ ((1 : ℝ) / 8)) ^ 2 := by nlinarith
    have h2 : (L ^ ((1 : ℝ) / 8)) ^ 2 = L ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
    nlinarith
  have hA_nonneg : 0 ≤ 1024 * C / (κ * (κ - γ)) := by positivity
  have hA_le : 1024 * C / (κ * (κ - γ)) ≤ L ^ ((1 : ℝ) / 4) := by
    have h1 := Real.rpow_le_rpow (by positivity) hlogx (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h2 : ((1024 * C / (κ * (κ - γ))) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = 1024 * C / (κ * (κ - γ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA_nonneg]; norm_num
    linarith
  have hL_half : L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) = Real.sqrt L := by
    rw [← Real.rpow_add hL_pos, Real.sqrt_eq_rpow]; norm_num
  have hprod : (16 * C / (κ * (κ - γ))) * u ^ 2 ≤ Real.sqrt L := by
    have hmul : (1024 * C / (κ * (κ - γ))) * u ^ 2 ≤ L ^ ((1 : ℝ) / 4) * (64 * L ^ ((1 : ℝ) / 4)) :=
      mul_le_mul hA_le hu2_le (sq_nonneg u) (by positivity)
    have hL64 : (1024 * C / (κ * (κ - γ))) * u ^ 2 = 64 * ((16 * C / (κ * (κ - γ))) * u ^ 2) := by ring
    have hR64 : L ^ ((1 : ℝ) / 4) * (64 * L ^ ((1 : ℝ) / 4)) = 64 * Real.sqrt L := by linarith [hL_half]
    linarith
  have herr_le : (8 * C / (κ * w / u)) * Real.sqrt L ≤ ((κ - γ) / 2) * (w / u) * L := by
    have h1 : (16 * C / (κ * (κ - γ))) * u ^ 2 ≤ Real.sqrt L * w ^ 2 := by
      have hw2 : 1 ≤ w ^ 2 := by nlinarith
      nlinarith [Real.sqrt_nonneg L]
    have hratio : 8 * C * u / (κ * w) ≤ ((κ - γ) / 2) * (w / u) * Real.sqrt L := by
      rw [div_le_iff₀ (by positivity : 0 < κ * w)]
      have hmul' := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (κ * (κ - γ)) / (2 * u))
      have hL_eq : (16 * C / (κ * (κ - γ))) * u ^ 2 * ((κ * (κ - γ)) / (2 * u)) = 8 * C * u := by
        field_simp; ring
      have hR_eq : Real.sqrt L * w ^ 2 * ((κ * (κ - γ)) / (2 * u)) = ((κ - γ) / 2) * (w / u) * Real.sqrt L * (κ * w) := by
        field_simp
      linarith
    have h2 := mul_le_mul_of_nonneg_right hratio (Real.sqrt_nonneg L)
    rw [show ((κ - γ) / 2) * (w / u) * Real.sqrt L * Real.sqrt L = ((κ - γ) / 2) * (w / u) * (Real.sqrt L * Real.sqrt L) by ring,
        Real.mul_self_sqrt hL_pos.le] at h2
    have heq : 8 * C / (κ * w / u) = 8 * C * u / (κ * w) := by field_simp
    rw [heq]; exact h2
  have hrhs : (κ * w / u - γ * w / u) * L = ((κ - γ) / 2) * (w / u) * L + ((κ - γ) / 2) * (w / u) * L := by ring
  linarith

private lemma c21_factorial_eq_prod_range_sub (k : ℕ) :
    Nat.factorial k = ∏ i ∈ Finset.range k, (k - i) := by
  induction k with
  | zero => rfl
  | succ j ih =>
    rw [Finset.prod_range_succ']
    have hcong : (∏ i ∈ Finset.range j, (j + 1 - (i + 1)))
               = (∏ i ∈ Finset.range j, (j - i)) := by
      apply Finset.prod_congr rfl
      intro i _
      omega
    rw [hcong, ← ih, Nat.factorial_succ, Nat.sub_zero,
      Nat.mul_comm (Nat.factorial j) (j + 1)]

private lemma c21_choose_mul_factorial (M k : ℕ) :
    M.choose k * Nat.factorial k = ∏ i ∈ Finset.range k, (M - i) := by
  rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.mul_comm]

private lemma c25_mul_le_mul_right_cancel {a b c : ℕ} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  rcases Nat.lt_or_ge a b with hab | hab
  · exact Nat.le_of_lt hab
  · have hadd : b + (a - b) = a := by omega
    have h2 : b * c + (a - b) * c = a * c := by rw [← Nat.add_mul, hadd]
    have h3 : (a - b) * c ≤ 0 := by omega
    have h4 : (a - b) * c = 0 := Nat.le_zero.mp h3
    rcases Nat.mul_eq_zero.mp h4 with hz | hz
    · omega
    · omega

private lemma c27_factorwise_mul_le {M k : ℕ} (hk : k ≤ M) :
    ∀ i ∈ Finset.range k, M * (k - i) ≤ k * (M - i) := by
  intro i hi
  have hi' : i < k := Finset.mem_range.mp hi
  have hik : i ≤ k := Nat.le_of_lt hi'
  have him : i ≤ M := Nat.le_trans hik hk
  have h1 : M * (k - i) = M * k - M * i := Nat.mul_sub M k i
  have h2 : k * (M - i) = k * M - k * i := Nat.mul_sub k M i
  have h3 : k * i ≤ M * i := Nat.mul_le_mul_right i hk
  rw [h1, h2]
  have h5 : M * k = k * M := Nat.mul_comm M k
  rw [h5]
  exact Nat.sub_le_sub_left h3 (k * M)

private lemma c28_prod_range_le_prod_range {f g : ℕ → ℕ} :
    ∀ n : ℕ, (∀ i ∈ Finset.range n, f i ≤ g i) →
      ∏ i ∈ Finset.range n, f i ≤ ∏ i ∈ Finset.range n, g i := by
  intro n
  induction n with
  | zero => intro _; exact Nat.le_refl _
  | succ n ih =>
    intro h
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    refine Nat.mul_le_mul ?_ ?_
    · exact ih (fun i hi => h i (Finset.mem_range.mpr (by
        have h1 : i < n := Finset.mem_range.mp hi
        omega)))
    · exact h _ (Finset.mem_range.mpr (by
        have h1 : n < n + 1 := by omega
        exact h1))

private lemma c28_pow_le_choose_mul_pow {M k : ℕ} (hk : k ≤ M) : M ^ k ≤ M.choose k * k ^ k := by
  have h1 : M.choose k * Nat.factorial k = ∏ i ∈ Finset.range k, (M - i) := c21_choose_mul_factorial M k
  have h2 : Nat.factorial k = ∏ i ∈ Finset.range k, (k - i) := c21_factorial_eq_prod_range_sub k
  have h3 : ∏ i ∈ Finset.range k, (M * (k - i)) ≤ ∏ i ∈ Finset.range k, (k * (M - i)) :=
    c28_prod_range_le_prod_range k (fun i hi => c27_factorwise_mul_le hk i hi)
  have h4 : ∏ i ∈ Finset.range k, (M * (k - i)) = M ^ k * Nat.factorial k := by
    rw [Finset.prod_mul_distrib, h2]
    have hconst : ∏ i ∈ Finset.range k, M = M ^ k := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hconst]
  have h5 : ∏ i ∈ Finset.range k, (k * (M - i)) = k ^ k * (M.choose k * Nat.factorial k) := by
    rw [Finset.prod_mul_distrib]
    have hconst : ∏ i ∈ Finset.range k, k = k ^ k := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hconst, h1]
  have h6 : M ^ k * Nat.factorial k ≤ k ^ k * (M.choose k * Nat.factorial k) := by
    rw [← h4, ← h5]
    exact h3
  have h7 : M ^ k * Nat.factorial k ≤ (k ^ k * M.choose k) * Nat.factorial k := by
    have h_assoc : k ^ k * (M.choose k * Nat.factorial k) = (k ^ k * M.choose k) * Nat.factorial k := by
      rw [Nat.mul_assoc]
    rw [h_assoc] at h6
    exact h6
  have h8 : M ^ k ≤ k ^ k * M.choose k := c25_mul_le_mul_right_cancel h7 (Nat.factorial_pos k)
  have h9 : M.choose k * k ^ k = k ^ k * M.choose k := Nat.mul_comm _ _
  rw [h9]
  exact h8

private lemma c28_prime_dvd_prod_of_dvd {p : ℕ} (hp : p.Prime) {B : Finset ℕ}
    (hB : p ∣ ∏ q ∈ B, q) : ∃ q ∈ B, p ∣ q := by
  induction B using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hB
    rw [Nat.dvd_one] at hB
    exact absurd hB hp.ne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hB
    rcases hp.dvd_mul.mp hB with h | h
    · exact ⟨a, Finset.mem_insert_self a s, h⟩
    · obtain ⟨q, hq, hq'⟩ := ih h
      exact ⟨q, Finset.mem_insert_of_mem hq, hq'⟩

private lemma c28_prod_primes_injOn {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (k : ℕ) :
    Set.InjOn (fun A : Finset ℕ => ∏ p ∈ A, p) (P.powersetCard k : Set (Finset ℕ)) := by
  intro A hA B hB hAB
  simp only [Finset.mem_coe, Finset.mem_powersetCard] at hA hB
  have hA_sub : A ⊆ P := hA.1
  have hB_sub : B ⊆ P := hB.1
  have hAB' : ∏ p ∈ A, p = ∏ p ∈ B, p := hAB
  have hA_dvd_B : A ⊆ B := by
    intro p hp
    have h_prime : p.Prime := hP p (hA_sub hp)
    have h_dvd : p ∣ ∏ q ∈ B, q := by
      rw [← hAB']
      apply Finset.dvd_prod_of_mem
      exact hp
    obtain ⟨q, hq, hpdvd⟩ := c28_prime_dvd_prod_of_dvd h_prime h_dvd
    have h_eq : p = q := by
      rcases (hP q (hB_sub hq)).eq_one_or_self_of_dvd p hpdvd with h1 | h2
      · exact absurd h1 h_prime.ne_one
      · exact h2
    rw [h_eq]
    exact hq
  have hB_dvd_A : B ⊆ A := by
    intro p hp
    have h_prime : p.Prime := hP p (hB_sub hp)
    have h_dvd : p ∣ ∏ q ∈ A, q := by
      rw [hAB']
      apply Finset.dvd_prod_of_mem
      exact hp
    obtain ⟨q, hq, hpdvd⟩ := c28_prime_dvd_prod_of_dvd h_prime h_dvd
    have h_eq : p = q := by
      rcases (hP q (hA_sub hq)).eq_one_or_self_of_dvd p hpdvd with h1 | h2
      · exact absurd h1 h_prime.ne_one
      · exact h2
    rw [h_eq]
    exact hq
  exact Finset.Subset.antisymm hA_dvd_B hB_dvd_A

private lemma c28_smooth_lcm_le_pow {B Y : ℕ} (hB : 1 ≤ B) :
    ∏ q ∈ (Finset.Icc 2 Y).filter Nat.Prime, q ^ (Nat.log q B) ≤ B ^ Y := by
  have h1 : ∀ q ∈ (Finset.Icc 2 Y).filter Nat.Prime, q ^ (Nat.log q B) ≤ B := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq
    have hq_one_lt : 1 < q := by omega
    exact Nat.pow_log_le_self q (by omega)
  have h2 : ((Finset.Icc 2 Y).filter Nat.Prime).card ≤ Y := by
    have h3 : ((Finset.Icc 2 Y).filter Nat.Prime) ⊆ Finset.Icc 2 Y := Finset.filter_subset _ _
    have h4 : (Finset.Icc 2 Y).card ≤ Y := by
      rw [Nat.card_Icc]
      omega
    exact (Finset.card_le_card h3).trans h4
  have h3 : ∏ q ∈ (Finset.Icc 2 Y).filter Nat.Prime, q ^ (Nat.log q B) ≤
      B ^ ((Finset.Icc 2 Y).filter Nat.Prime).card := by
    apply Finset.prod_le_pow_card
    intro q hq
    exact h1 q hq
  have h4 : B ^ ((Finset.Icc 2 Y).filter Nat.Prime).card ≤ B ^ Y := by
    apply Nat.pow_le_pow_right hB
    exact h2
  exact h3.trans h4

private lemma c31_prod_le_pow_card (A : Finset ℕ) (R : ℕ) (hA : ∀ p ∈ A, p ≤ R) :
    ∏ p ∈ A, p ≤ R ^ A.card := by
  have h : ∏ p ∈ A, p ≤ ∏ p ∈ A, R := Finset.prod_le_prod (fun p hp => hA p hp)
  rw [Finset.prod_const] at h
  exact h

private lemma c31_smooth_lcm_le (B Y : ℕ) (hB : 1 ≤ B) :
    ∏ q ∈ (Finset.Icc 2 Y).filter Nat.Prime, q ^ (Nat.log q B) ≤ B ^ Y :=
  c28_smooth_lcm_le_pow hB

private lemma c33_dvd_smooth_lcm_prod {m B Y : ℕ} (hm1 : 1 ≤ m) (hmB : m ≤ B)
    (hsmooth : ∀ q ∈ m.primeFactors, q ≤ Y) :
    m ∣ ∏ q ∈ (Finset.Icc 2 Y).filter Nat.Prime, q ^ (Nat.log q B) := by
  have hm0 : m ≠ 0 := by omega
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
  rw [Finsupp.prod]
  have hsub : m.factorization.support ⊆ (Finset.Icc 2 Y).filter Nat.Prime := by
    intro q hq
    rw [Nat.support_factorization] at hq
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    exact ⟨⟨hqp.two_le, hsmooth q hq⟩, hqp⟩
  calc ∏ q ∈ m.factorization.support, q ^ m.factorization q
      ∣ ∏ q ∈ m.factorization.support, q ^ Nat.log q B := by
        apply Finset.prod_dvd_prod_of_dvd
        intro q hq
        rw [Nat.support_factorization] at hq
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
        apply pow_dvd_pow
        exact Nat.le_log_of_pow_le hqp.one_lt
          (le_trans (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m q)) hmB)
    _ ∣ ∏ q ∈ (Finset.Icc 2 Y).filter Nat.Prime, q ^ Nat.log q B :=
        Finset.prod_dvd_prod_of_subset _ _ _ hsub

private lemma c33_orderOf_two_prod_dvd {A : Finset ℕ} {L : ℕ}
    (hA : ∀ p ∈ A, p.Prime ∧ 3 ≤ p) (hL : ∀ p ∈ A, p - 1 ∣ L) :
    orderOf (2 : ZMod (∏ p ∈ A, p)) ∣ L := by
  have hdvd : (∏ p ∈ A, p) ∣ 2 ^ L - 1 := by
    induction A using Finset.induction_on with
    | empty => simp
    | insert p s hp ih =>
      rw [Finset.prod_insert hp]
      have hps : ∀ q ∈ s, q.Prime ∧ 3 ≤ q := fun q hq => hA q (Finset.mem_insert_of_mem hq)
      have hp' := hA p (Finset.mem_insert_self p s)
      have hL_p := hL p (Finset.mem_insert_self p s)
      have hL_s : ∀ q ∈ s, q - 1 ∣ L := fun q hq => hL q (Finset.mem_insert_of_mem hq)
      have hp_dvd : p ∣ 2 ^ L - 1 := by
        have : Fact p.Prime := ⟨hp'.1⟩
        have h2 : (2 : ZMod p) ≠ 0 := by
          intro h0
          have hpd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
          have : p ≤ 2 := Nat.le_of_dvd (by decide) hpd2
          omega
        rcases hL_p with ⟨t, rfl⟩
        have hpow : (2 : ZMod p) ^ ((p - 1) * t) = 1 := by
          rw [pow_mul, ZMod.pow_card_sub_one_eq_one h2, one_pow]
        have hsub : ((2 ^ ((p - 1) * t) - 1 : ℕ) : ZMod p) = 0 := by
          rw [Nat.cast_sub (Nat.one_le_pow _ 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat,
            Nat.cast_one, hpow, sub_self]
        exact (ZMod.natCast_eq_zero_iff _ p).mp hsub
      have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
        rw [hp'.1.coprime_iff_not_dvd]
        intro hd
        rcases c28_prime_dvd_prod_of_dvd hp'.1 hd with ⟨q, hqs, hpq⟩
        have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp'.1 (hps q hqs).1).mp hpq
        exact hp (hpeq ▸ hqs)
      exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd (ih hps hL_s)
  have hsub : ((2 ^ L - 1 : ℕ) : ZMod (∏ p ∈ A, p)) = 0 :=
    (ZMod.natCast_eq_zero_iff (2 ^ L - 1) (∏ p ∈ A, p)).mpr hdvd
  have hpow : (2 : ZMod (∏ p ∈ A, p)) ^ L = 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one] at hsub
    exact sub_eq_zero.mp hsub
  exact orderOf_dvd_of_pow_eq_one hpow

private lemma c33_rpow_le_pow_div_of_log_budget {x : ℝ} {M B Y k : ℕ} {ε : ℝ}
    (hx : 0 < x) (hB : 1 ≤ B) (hM : 1 ≤ M) (hk : 1 ≤ k)
    (hlog : (1 - ε) * Real.log x ≤ (k : ℝ) * Real.log ((M : ℝ) / (k : ℝ)) - (Y : ℝ) * Real.log (B : ℝ)) :
    x ^ (1 - ε) ≤ ((M : ℝ) / (k : ℝ)) ^ k / (B : ℝ) ^ Y := by
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv_pos : (0 : ℝ) < (M : ℝ) / (k : ℝ) := div_pos hMpos hkpos
  have hexp := Real.exp_le_exp.mpr hlog
  rw [mul_comm (1 - ε) (Real.log x), ← Real.rpow_def_of_pos hx] at hexp
  have hrhs : Real.exp ((k : ℝ) * Real.log ((M : ℝ) / (k : ℝ)) - (Y : ℝ) * Real.log (B : ℝ)) =
      ((M : ℝ) / (k : ℝ)) ^ k / (B : ℝ) ^ Y := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hdiv_pos, Real.exp_log hBpos]
  rwa [hrhs] at hexp

private lemma c33_odd_prod (A : Finset ℕ) (hA : ∀ p ∈ A, Odd p) : Odd (∏ p ∈ A, p) := by
  induction A using Finset.induction_on with
  | empty => exact odd_one
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    exact (hA p (Finset.mem_insert_self p s)).mul
      (ih (fun q hq => hA q (Finset.mem_insert_of_mem hq)))

private lemma c33_log_le_four_rpow_quarter {t : ℝ} (ht : 0 < t) :
    Real.log t ≤ 4 * t ^ ((1 : ℝ) / 4) := by
  have h1 : Real.log (t ^ ((1 : ℝ) / 4)) ≤ t ^ ((1 : ℝ) / 4) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht _)
  rw [Real.log_rpow ht] at h1
  linarith

private lemma c34_S2_ge_pow_div_lcm {P : Finset ℕ} {N B Y k : ℕ}
    (hB : 1 ≤ B) (hk : 1 ≤ k) (hkP : k ≤ P.card)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ p ≤ B ∧ ∀ q ∈ (p - 1).primeFactors, q ≤ Y)
    (hBk : B ^ k ≤ N) :
    ((P.card : ℝ) / (k : ℝ)) ^ k / (B : ℝ) ^ Y ≤
      ∑ n ∈ (Finset.Icc 3 N).filter Odd, (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ) := by
  let L : ℕ := ∏ q ∈ (Finset.Icc 2 Y).filter Nat.Prime, q ^ (Nat.log q B)
  have hL_pos : 0 < L :=
    Finset.prod_pos fun q hq => pow_pos (Nat.Prime.pos (Finset.mem_filter.mp hq).2) _
  have hL_le : L ≤ B ^ Y := c31_smooth_lcm_le B Y hB
  let S : Finset ℕ := (P.powersetCard k).image (fun A => ∏ p ∈ A, p)
  have hcard : S.card = P.card.choose k := by
    rw [Finset.card_image_of_injOn (c28_prod_primes_injOn (fun p hp => (hP p hp).1) k),
      Finset.card_powersetCard]
  have hsub : S ⊆ (Finset.Icc 3 N).filter Odd := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨A, hA, rfl⟩
    rcases Finset.mem_powersetCard.mp hA with ⟨hAP, hAk⟩
    have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
    rcases hA_ne with ⟨p0, hp0⟩
    have h3 : 3 ≤ ∏ p ∈ A, p :=
      le_trans (hP p0 (hAP hp0)).2.1
        (Finset.single_le_prod (f := fun p : ℕ => p)
          (fun p hp => by have := (hP p (hAP hp)).2.1; omega) hp0)
    have hN : ∏ p ∈ A, p ≤ N :=
      le_trans (c31_prod_le_pow_card A B (fun p hp => (hP p (hAP hp)).2.2.1))
        (by rw [hAk]; exact hBk)
    have hodd : Odd (∏ p ∈ A, p) :=
      c33_odd_prod A fun p hp => (hP p (hAP hp)).1.odd_of_ne_two (by have := (hP p (hAP hp)).2.1; omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h3, hN⟩, hodd⟩
  have hterm : ∀ n ∈ S, (1 : ℝ) / (L : ℝ) ≤ (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨A, hA, rfl⟩
    rcases Finset.mem_powersetCard.mp hA with ⟨hAP, _⟩
    have hdvd : orderOf (2 : ZMod (∏ p ∈ A, p)) ∣ L :=
      c33_orderOf_two_prod_dvd
        (fun p hp => ⟨(hP p (hAP hp)).1, (hP p (hAP hp)).2.1⟩)
        (fun p hp => c33_dvd_smooth_lcm_prod
          (by have := (hP p (hAP hp)).2.1; omega)
          (by have := (hP p (hAP hp)).2.2.1; omega)
          (hP p (hAP hp)).2.2.2)
    have hord_pos : 0 < orderOf (2 : ZMod (∏ p ∈ A, p)) := Nat.pos_of_dvd_of_pos hdvd hL_pos
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hord_pos)
      (Nat.cast_le.mpr (Nat.le_of_dvd hL_pos hdvd))
  have hsum1 : (S.card : ℝ) / (L : ℝ) ≤ ∑ n ∈ S, (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ) := by
    have hconst : (S.card : ℝ) / (L : ℝ) = ∑ _n ∈ S, (1 : ℝ) / (L : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hconst]
    exact Finset.sum_le_sum hterm
  have hsum2 : ∑ n ∈ S, (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ) ≤
      ∑ n ∈ (Finset.Icc 3 N).filter Odd, (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hpow : ((P.card : ℝ) / (k : ℝ)) ^ k ≤ (S.card : ℝ) := by
    rw [div_pow, div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hk) k), hcard]
    exact_mod_cast c28_pow_le_choose_mul_pow hkP
  have hdiv1 : ((P.card : ℝ) / (k : ℝ)) ^ k / (B : ℝ) ^ Y ≤ (S.card : ℝ) / (B : ℝ) ^ Y :=
    div_le_div_of_nonneg_right hpow (by positivity)
  have hdiv2 : (S.card : ℝ) / (B : ℝ) ^ Y ≤ (S.card : ℝ) / (L : ℝ) := by
    refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hL_pos) ?_
    exact_mod_cast hL_le
  exact le_trans (le_trans hdiv1 hdiv2) (le_trans hsum1 hsum2)

private lemma c34_rpow_quarter_bound {C t : ℝ} (hC : 0 < C) (ht : 1 ≤ t) (hCt : C ^ 4 ≤ t) :
    C * t ^ ((3 : ℝ) / 4) ≤ t ∧ C * t ^ ((1 : ℝ) / 4) ≤ t := by
  have ht0 : 0 < t := by linarith
  have h1 : C ≤ t ^ ((1 : ℝ) / 4) := by
    have hpow : (C ^ 4) ^ ((1 : ℝ) / 4) ≤ t ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) hCt (by norm_num)
    have hsimp : (C ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = C := by
      rw [← Real.rpow_natCast C 4, ← Real.rpow_mul (le_of_lt hC)]
      norm_num
    linarith
  have hmul : t ^ ((1 : ℝ) / 4) * t ^ ((3 : ℝ) / 4) = t := by
    rw [← Real.rpow_add ht0]
    norm_num
  have h34 : C * t ^ ((3 : ℝ) / 4) ≤ t := by
    calc C * t ^ ((3 : ℝ) / 4) ≤ t ^ ((1 : ℝ) / 4) * t ^ ((3 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = t := hmul
  have h14_le_34 : t ^ ((1 : ℝ) / 4) ≤ t ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  exact ⟨h34, le_trans (mul_le_mul_of_nonneg_left h14_le_34 (le_of_lt hC)) h34⟩

private lemma c34_sp_B_bounds {ε t : ℝ} {N : ℕ} (hε : 0 < ε) (hN2 : 2 ≤ N)
    (ht16 : 16 ≤ t) (htC : (32 * (N : ℝ) / ε) ^ 4 ≤ t) :
    let B : ℕ := Nat.floor (t ^ (2 * N))
    2 ≤ B ∧ t ^ N ≤ (B : ℝ) ∧ (B : ℝ) ≤ t ^ (2 * N) ∧
    (N : ℝ) * Real.log t ≤ Real.log (B : ℝ) ∧
    Real.log (B : ℝ) ≤ 2 * (N : ℝ) * Real.log t ∧
    Real.log (B : ℝ) ≤ 8 * (N : ℝ) * t ^ ((1 : ℝ) / 4) ∧
    Real.log (B : ℝ) ≤ (ε / 4) * t := by
  have ht_pos : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  set B : ℕ := Nat.floor (t ^ (2 * N))
  have hB_le : (B : ℝ) ≤ t ^ (2 * N) := Nat.floor_le (by positivity)
  have htN_ge2 : 2 ≤ t ^ N := by
    have : t ^ 1 ≤ t ^ N := pow_le_pow_right₀ ht1 (by omega)
    linarith [pow_one t]
  have htN_le_B : t ^ N ≤ (B : ℝ) := by
    have hsq : t ^ (2 * N) = t ^ N * t ^ N := by rw [two_mul, pow_add]
    have h1 : t ^ N + 1 ≤ t ^ (2 * N) := by nlinarith
    have h2 : t ^ (2 * N) < (B : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hB2 : 2 ≤ B := by
    have : (2 : ℝ) ≤ (B : ℝ) := by linarith
    exact_mod_cast this
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have hlogB_lo : (N : ℝ) * Real.log t ≤ Real.log (B : ℝ) := by
    have := Real.log_le_log (by positivity) htN_le_B
    rwa [Real.log_pow] at this
  have hlogB_hi : Real.log (B : ℝ) ≤ 2 * (N : ℝ) * Real.log t := by
    have := Real.log_le_log hB_pos hB_le
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have hlogB_q : Real.log (B : ℝ) ≤ 8 * (N : ℝ) * t ^ ((1 : ℝ) / 4) := by
    have h1 := mul_le_mul_of_nonneg_left (c33_log_le_four_rpow_quarter ht_pos)
      (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))
    linarith
  have hlogB_eps : Real.log (B : ℝ) ≤ (ε / 4) * t := by
    have hCq := c34_rpow_quarter_bound (by positivity : 0 < 32 * (N : ℝ) / ε) ht1 htC
    have heq : 8 * (N : ℝ) * t ^ ((1 : ℝ) / 4) =
        (ε / 4) * ((32 * (N : ℝ) / ε) * t ^ ((1 : ℝ) / 4)) := by field_simp; ring
    have hmul := mul_le_mul_of_nonneg_left hCq.2 (by positivity : (0 : ℝ) ≤ ε / 4)
    linarith
  exact ⟨hB2, htN_le_B, hB_le, hlogB_lo, hlogB_hi, hlogB_q, hlogB_eps⟩

private lemma c34_sp_Y_k_bounds {ε t : ℝ} {N B : ℕ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hN2 : 2 ≤ N) (h8N : 8 / ε ≤ (N : ℝ))
    (ht16 : 16 ≤ t) (ht_exp2 : Real.exp 2 ≤ t)
    (htC : (32 * (N : ℝ) / ε) ^ 4 ≤ t)
    (hB_le : (B : ℝ) ≤ t ^ (2 * N))
    (hlogB_lo : (N : ℝ) * Real.log t ≤ Real.log (B : ℝ))
    (hlogB_q : Real.log (B : ℝ) ≤ 8 * (N : ℝ) * t ^ ((1 : ℝ) / 4))
    (hlogB_eps : Real.log (B : ℝ) ≤ (ε / 4) * t) :
    let Y : ℕ := Nat.floor ((B : ℝ) ^ ((1 : ℝ) / (4 * (N : ℝ))))
    let k : ℕ := Nat.floor (t / Real.log (B : ℝ))
    0 < Real.log (B : ℝ) ∧ 1 ≤ k ∧ (k : ℝ) ≤ t ∧
    t - Real.log (B : ℝ) ≤ (k : ℝ) * Real.log (B : ℝ) ∧
    (k : ℝ) * Real.log (B : ℝ) ≤ t ∧
    (k : ℝ) * (1 + Real.log t) ≤ (ε / 4) * t ∧
    (Y : ℝ) * Real.log (B : ℝ) ≤ (ε / 4) * t := by
  have ht_pos : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogt2 : 2 ≤ Real.log t := by
    have := Real.log_le_log (Real.exp_pos 2) ht_exp2
    rwa [Real.log_exp] at this
  have hlogB_ge1 : 1 ≤ Real.log (B : ℝ) := by
    have hN2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have hmul : (2 : ℝ) * 2 ≤ (N : ℝ) * Real.log t :=
      mul_le_mul hN2r hlogt2 (by norm_num) (le_of_lt hN_pos)
    linarith
  have hlogB_pos : 0 < Real.log (B : ℝ) := by linarith
  set Y : ℕ := Nat.floor ((B : ℝ) ^ ((1 : ℝ) / (4 * (N : ℝ))))
  set k : ℕ := Nat.floor (t / Real.log (B : ℝ))
  have hk1 : 1 ≤ k := by
    refine Nat.le_floor ?_
    rw [Nat.cast_one, le_div_iff₀ hlogB_pos]
    have : (ε / 4) * t ≤ t := mul_le_of_le_one_left (le_of_lt ht_pos) (by linarith)
    linarith
  have hk_le_div : (k : ℝ) ≤ t / Real.log (B : ℝ) := Nat.floor_le (by positivity)
  have hk_logB_hi : (k : ℝ) * Real.log (B : ℝ) ≤ t := (le_div_iff₀ hlogB_pos).mp hk_le_div
  have hk_le_t : (k : ℝ) ≤ t := le_trans hk_le_div (div_le_self (le_of_lt ht_pos) hlogB_ge1)
  have hk_logB_lo : t - Real.log (B : ℝ) ≤ (k : ℝ) * Real.log (B : ℝ) := by
    have h1 : t / Real.log (B : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : t < ((k : ℝ) + 1) * Real.log (B : ℝ) := (div_lt_iff₀ hlogB_pos).mp h1
    linarith
  have hk_err : (k : ℝ) * (1 + Real.log t) ≤ (ε / 4) * t := by
    have h1 : (k : ℝ) * ((N : ℝ) * Real.log t) ≤ t :=
      le_trans (mul_le_mul_of_nonneg_left hlogB_lo (Nat.cast_nonneg k)) hk_logB_hi
    have h2 : 2 * ((k : ℝ) * Real.log t) ≤ (2 / (N : ℝ)) * t := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hN_pos]
      have hring : 2 * ((k : ℝ) * Real.log t) * (N : ℝ) =
          2 * ((k : ℝ) * ((N : ℝ) * Real.log t)) := by ring
      linarith
    have h3 : 2 / (N : ℝ) ≤ ε / 4 := by
      rw [div_le_div_iff₀ hN_pos (by norm_num)]
      have : 8 ≤ (N : ℝ) * ε := (div_le_iff₀ hε).mp h8N
      linarith
    have h4 : (2 / (N : ℝ)) * t ≤ (ε / 4) * t := mul_le_mul_of_nonneg_right h3 (le_of_lt ht_pos)
    have h5 : (k : ℝ) * (1 + Real.log t) ≤ (k : ℝ) * (2 * Real.log t) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k)
    linarith
  have hY_le : (Y : ℝ) ≤ t ^ ((1 : ℝ) / 2) := by
    have h1 : (Y : ℝ) ≤ (B : ℝ) ^ ((1 : ℝ) / (4 * (N : ℝ))) := Nat.floor_le (by positivity)
    have h2 : (B : ℝ) ^ ((1 : ℝ) / (4 * (N : ℝ))) ≤
        (t ^ (2 * N)) ^ ((1 : ℝ) / (4 * (N : ℝ))) :=
      Real.rpow_le_rpow (by positivity) hB_le (by positivity)
    have h3 : (t ^ (2 * N)) ^ ((1 : ℝ) / (4 * (N : ℝ))) = t ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast t (2 * N), ← Real.rpow_mul (le_of_lt ht_pos)]
      congr 1; push_cast; field_simp; ring
    linarith
  have hYlogB : (Y : ℝ) * Real.log (B : ℝ) ≤ (ε / 4) * t := by
    have h1 : (Y : ℝ) * Real.log (B : ℝ) ≤ t ^ ((1 : ℝ) / 2) * (8 * (N : ℝ) * t ^ ((1 : ℝ) / 4)) :=
      mul_le_mul hY_le hlogB_q (le_of_lt hlogB_pos) (by positivity)
    have hadd : t ^ ((1 : ℝ) / 2) * t ^ ((1 : ℝ) / 4) = t ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add ht_pos]; norm_num
    have h2 : t ^ ((1 : ℝ) / 2) * (8 * (N : ℝ) * t ^ ((1 : ℝ) / 4)) =
        (ε / 4) * ((32 * (N : ℝ) / ε) * t ^ ((3 : ℝ) / 4)) := by
      calc t ^ ((1 : ℝ) / 2) * (8 * (N : ℝ) * t ^ ((1 : ℝ) / 4))
          = 8 * (N : ℝ) * (t ^ ((1 : ℝ) / 2) * t ^ ((1 : ℝ) / 4)) := by ring
        _ = 8 * (N : ℝ) * t ^ ((3 : ℝ) / 4) := by rw [hadd]
        _ = (ε / 4) * ((32 * (N : ℝ) / ε) * t ^ ((3 : ℝ) / 4)) := by field_simp; ring
    have hCq := c34_rpow_quarter_bound (by positivity : 0 < 32 * (N : ℝ) / ε) ht1 htC
    have h3 := mul_le_mul_of_nonneg_left hCq.1 (by positivity : (0 : ℝ) ≤ ε / 4)
    linarith
  exact ⟨hlogB_pos, hk1, hk_le_t, hk_logB_lo, hk_logB_hi, hk_err, hYlogB⟩

private lemma c34_sp_log_budget_combine {ε t : ℝ} {B Y k M : ℕ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (ht16 : 16 ≤ t) (hB2 : 2 ≤ B) (hk1 : 1 ≤ k)
    (hB_ge_t2 : t ^ 2 ≤ (B : ℝ))
    (hk_le_t : (k : ℝ) ≤ t)
    (hlogB_pos : 0 < Real.log (B : ℝ))
    (hlogB_eps : Real.log (B : ℝ) ≤ (ε / 4) * t)
    (hk_logB_lo : t - Real.log (B : ℝ) ≤ (k : ℝ) * Real.log (B : ℝ))
    (hk_err : (k : ℝ) * (1 + Real.log t) ≤ (ε / 4) * t)
    (hYlogB : (Y : ℝ) * Real.log (B : ℝ) ≤ (ε / 4) * t)
    (hM : (1 / 2 : ℝ) * (B : ℝ) ^ (1 - ε / 4) ≤ (M : ℝ)) :
    1 ≤ M ∧ k ≤ M ∧
    (1 - ε) * t ≤ (k : ℝ) * Real.log ((M : ℝ) / (k : ℝ)) - (Y : ℝ) * Real.log (B : ℝ) := by
  have ht_pos : 0 < t := by linarith
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 1 ≤ B)
  have hM_ge_t : t ≤ (M : ℝ) := by
    have hr1 : (B : ℝ) ^ ((3 : ℝ) / 4) ≤ (B : ℝ) ^ (1 - ε / 4) :=
      Real.rpow_le_rpow_of_exponent_le hB1 (by linarith)
    have hr2 : (t ^ (2 : ℕ)) ^ ((3 : ℝ) / 4) ≤ (B : ℝ) ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) hB_ge_t2 (by norm_num)
    have hr3 : (t ^ (2 : ℕ)) ^ ((3 : ℝ) / 4) = t * t ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_mul (le_of_lt ht_pos)]
      have hexp : ((2 : ℕ) : ℝ) * ((3 : ℝ) / 4) = 1 + (1 : ℝ) / 2 := by norm_num
      rw [hexp, Real.rpow_add ht_pos, Real.rpow_one]
    have ht_half : 4 ≤ t ^ ((1 : ℝ) / 2) := by
      have h4 : ((4 : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 2) ≤ t ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have h4s : ((4 : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 2) = 4 := by
        rw [← Real.rpow_natCast (4 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    have hmul : 4 * t ≤ t * t ^ ((1 : ℝ) / 2) := by
      have := mul_le_mul_of_nonneg_left ht_half (le_of_lt ht_pos)
      linarith
    linarith
  have hkM : k ≤ M := by
    have : (k : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast this
  have hM1 : 1 ≤ M := le_trans hk1 hkM
  refine ⟨hM1, hkM, ?_⟩
  have hlogM : (1 - ε / 4) * Real.log (B : ℝ) - 1 ≤ Real.log (M : ℝ) := by
    have hpos : 0 < (1 / 2 : ℝ) * (B : ℝ) ^ (1 - ε / 4) := by positivity
    have h1 := Real.log_le_log hpos hM
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hB_pos,
      one_div, Real.log_inv] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hlogk : Real.log (k : ℝ) ≤ Real.log t :=
    Real.log_le_log (by positivity) hk_le_t
  rw [Real.log_div (by positivity) (by positivity)]
  have hstep1 : (k : ℝ) * ((1 - ε / 4) * Real.log (B : ℝ) - (1 + Real.log t)) ≤
      (k : ℝ) * (Real.log (M : ℝ) - Real.log (k : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k)
  have hring : (k : ℝ) * ((1 - ε / 4) * Real.log (B : ℝ) - (1 + Real.log t)) =
      (1 - ε / 4) * ((k : ℝ) * Real.log (B : ℝ)) - (k : ℝ) * (1 + Real.log t) := by ring
  have hstep2 : (1 - ε / 4) * (t - Real.log (B : ℝ)) ≤
      (1 - ε / 4) * ((k : ℝ) * Real.log (B : ℝ)) :=
    mul_le_mul_of_nonneg_left hk_logB_lo (by linarith)
  have hstep3 : (1 - ε / 4) * Real.log (B : ℝ) ≤ Real.log (B : ℝ) :=
    mul_le_of_le_one_left (le_of_lt hlogB_pos) (by linarith)
  have hring2 : (1 - ε / 4) * (t - Real.log (B : ℝ)) =
      (1 - ε / 4) * t - (1 - ε / 4) * Real.log (B : ℝ) := by ring
  linarith

private lemma c35_sp_S2_lower_of_params {ε x : ℝ} {B Y k : ℕ} {P : Finset ℕ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : 0 < x)
    (ht16 : 16 ≤ Real.log x) (hB2 : 2 ≤ B) (hk1 : 1 ≤ k)
    (hB_ge_t2 : (Real.log x) ^ 2 ≤ (B : ℝ))
    (hk_le_t : (k : ℝ) ≤ Real.log x)
    (hlogB_pos : 0 < Real.log (B : ℝ))
    (hlogB_eps : Real.log (B : ℝ) ≤ (ε / 4) * Real.log x)
    (hk_logB_lo : Real.log x - Real.log (B : ℝ) ≤ (k : ℝ) * Real.log (B : ℝ))
    (hk_logB_hi : (k : ℝ) * Real.log (B : ℝ) ≤ Real.log x)
    (hk_err : (k : ℝ) * (1 + Real.log (Real.log x)) ≤ (ε / 4) * Real.log x)
    (hYlogB : (Y : ℝ) * Real.log (B : ℝ) ≤ (ε / 4) * Real.log x)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ p ≤ B ∧ ∀ q ∈ (p - 1).primeFactors, q ≤ Y)
    (hM : (1 / 2 : ℝ) * (B : ℝ) ^ (1 - ε / 4) ≤ (P.card : ℝ)) :
    x ^ (1 - ε) ≤
      ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter Odd, (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ) := by
  obtain ⟨hM1, hkM, hlog⟩ := c34_sp_log_budget_combine hε hε1 ht16 hB2 hk1 hB_ge_t2 hk_le_t
    hlogB_pos hlogB_eps hk_logB_lo hk_err hYlogB hM
  have hB1 : 1 ≤ B := by omega
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have hBk_real : ((B ^ k : ℕ) : ℝ) ≤ x := by
    rw [Nat.cast_pow]
    have h1 : Real.exp ((k : ℝ) * Real.log (B : ℝ)) ≤ Real.exp (Real.log x) :=
      Real.exp_le_exp.mpr hk_logB_hi
    rw [Real.exp_log hx, Real.exp_nat_mul, Real.exp_log hB_pos] at h1
    exact h1
  have hBk : B ^ k ≤ Nat.floor x := Nat.le_floor hBk_real
  have hstep1 : x ^ (1 - ε) ≤ ((P.card : ℝ) / (k : ℝ)) ^ k / (B : ℝ) ^ Y :=
    c33_rpow_le_pow_div_of_log_budget hx hB1 hM1 hk1 hlog
  have hstep2 : ((P.card : ℝ) / (k : ℝ)) ^ k / (B : ℝ) ^ Y ≤
      ∑ n ∈ (Finset.Icc 3 (Nat.floor x)).filter Odd, (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ) :=
    c34_S2_ge_pow_div_lcm hB1 hk1 hkM hP hBk
  have hsub : (Finset.Icc 3 (Nat.floor x)).filter Odd ⊆ (Finset.Icc 1 (Nat.floor x)).filter Odd := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
  have hstep3 :
      ∑ n ∈ (Finset.Icc 3 (Nat.floor x)).filter Odd, (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ) ≤
      ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter Odd, (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  linarith

private lemma c35_sp_card_lower_clean {ε : ℝ} {B : ℕ} (hε : 0 < ε) (hB2 : 2 ≤ B)
    (hlogB : 16 / ε ≤ Real.log (B : ℝ)) :
    (1 / 2 : ℝ) * (B : ℝ) ^ (1 - ε / 4) ≤ ((B : ℝ) / 5) ^ (1 - ε / 8) := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have h5_le_exp2 : (5 : ℝ) ≤ Real.exp 2 := by
    have h1 : (2.5 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have h2_le : (2 : ℝ) ≤ (ε / 8) * Real.log (B : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hlogB (show (0 : ℝ) ≤ ε / 8 by linarith)
    have hmul : (ε / 8) * (16 / ε) = 2 := by field_simp; ring
    linarith
  have h5_le_B : (5 : ℝ) ≤ (B : ℝ) ^ (ε / 8) := by
    rw [Real.rpow_def_of_pos hB_pos, mul_comm]
    exact le_trans h5_le_exp2 (Real.exp_le_exp.mpr h2_le)
  have h5_pow : (5 : ℝ) ^ (1 - ε / 8) ≤ 5 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5) (by linarith : 1 - ε / 8 ≤ 1)
    simpa only [Real.rpow_one] using this
  have hdiv : ((B : ℝ) / 5) ^ (1 - ε / 8) = (B : ℝ) ^ (1 - ε / 8) / (5 : ℝ) ^ (1 - ε / 8) :=
    Real.div_rpow (le_of_lt hB_pos) (by norm_num) _
  rw [hdiv]
  have hsplit : (B : ℝ) ^ (1 - ε / 8) = (B : ℝ) ^ (ε / 8) * (B : ℝ) ^ (1 - ε / 4) := by
    rw [← Real.rpow_add hB_pos]
    congr 1; ring
  have hBpow_nonneg : 0 ≤ (B : ℝ) ^ (1 - ε / 4) := Real.rpow_nonneg (le_of_lt hB_pos) _
  have hnum : 5 * (B : ℝ) ^ (1 - ε / 4) ≤ (B : ℝ) ^ (1 - ε / 8) := by
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right h5_le_B hBpow_nonneg
  have h5p_pos : (0 : ℝ) < (5 : ℝ) ^ (1 - ε / 8) := by positivity
  have hquot : (B : ℝ) ^ (1 - ε / 4) ≤ (B : ℝ) ^ (1 - ε / 8) / (5 : ℝ) ^ (1 - ε / 8) := by
    rw [le_div_iff₀ h5p_pos]
    nlinarith
  linarith

private lemma c36_sp_Ioc_prime_prop {B N p : ℕ} (hB5 : 5 ≤ B)
    (hlo : Nat.floor (2 * ((B : ℝ) / 5)) < p)
    (hhi : p ≤ Nat.floor (5 * ((B : ℝ) / 5)))
    (hprime : p.Prime)
    (hsmooth : ∀ q ∈ (p - 1).primeFactors,
      q ≤ Nat.floor (((B : ℝ) / 5) ^ ((1 : ℝ) / (4 * (N : ℝ))))) :
    p.Prime ∧ 3 ≤ p ∧ p ≤ B ∧
      ∀ q ∈ (p - 1).primeFactors, q ≤ Nat.floor ((B : ℝ) ^ ((1 : ℝ) / (4 * (N : ℝ)))) := by
  have h5X : Nat.floor (5 * ((B : ℝ) / 5)) = B := by
    have : 5 * ((B : ℝ) / 5) = (B : ℝ) := by ring
    rw [this, Nat.floor_natCast]
  have h2X : 2 ≤ Nat.floor (2 * ((B : ℝ) / 5)) := by
    rw [Nat.le_floor_iff (by positivity)]
    have : (5 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB5
    linarith
  have hXY : Nat.floor (((B : ℝ) / 5) ^ ((1 : ℝ) / (4 * (N : ℝ)))) ≤
      Nat.floor ((B : ℝ) ^ ((1 : ℝ) / (4 * (N : ℝ)))) := by
    apply Nat.floor_mono
    apply Real.rpow_le_rpow (by positivity)
    · linarith [show (0 : ℝ) ≤ (B : ℝ) by positivity]
    · positivity
  exact ⟨hprime, by omega, by omega, fun q hq => le_trans (hsmooth q hq) hXY⟩

private lemma c37_target_4_SP_ge_one {ε x : ℝ} (hε : 1 ≤ ε) (hx : 1 ≤ x) :
    x ^ (1 - ε) ≤
      ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter Odd,
        (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ) := by
  have h1_mem : 1 ∈ (Finset.Icc 1 (Nat.floor x)).filter Odd := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, Nat.le_floor (by exact_mod_cast hx)⟩, ⟨0, rfl⟩⟩
  have hord1 : orderOf (2 : ZMod 1) = 1 := by
    rw [orderOf_eq_one_iff]
    exact Subsingleton.elim _ _
  have hterm : (1 : ℝ) / (orderOf (2 : ZMod 1) : ℝ) = 1 := by
    rw [hord1]; norm_num
  have hle_sum : (1 : ℝ) / (orderOf (2 : ZMod 1) : ℝ) ≤
      ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter Odd,
        (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ) :=
    Finset.single_le_sum
      (f := fun n : ℕ => (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ))
      (fun n _ => by positivity) h1_mem
  have hrpow : x ^ (1 - ε) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  linarith

private lemma c38_sp_x0_thresholds {ε X0 x : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (N : ℕ) (hN : N = max 5 (Nat.ceil (8 / ε)))
    (hx : Real.exp (max (max 16 (Real.exp 2))
      (max ((32 * (N : ℝ) / ε) ^ 4) (5 * max X0 1))) ≤ x) :
    0 < x ∧ 5 ≤ N ∧ (8 / ε ≤ (N : ℝ)) ∧ (0 < (1 : ℝ) / (N : ℝ)) ∧
    ((1 : ℝ) / (N : ℝ) < 1 / 4) ∧ 16 ≤ Real.log x ∧ Real.exp 2 ≤ Real.log x ∧
    ((32 * (N : ℝ) / ε) ^ 4 ≤ Real.log x) ∧ (5 * max X0 1 ≤ Real.log x) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have ht : max (max 16 (Real.exp 2)) (max ((32 * (N : ℝ) / ε) ^ 4) (5 * max X0 1)) ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx_pos).mpr hx
  have hN5 : 5 ≤ N := by rw [hN]; exact le_max_left _ _
  have hN_real : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN5
  have h8N : 8 / ε ≤ (N : ℝ) := by
    have h1 : Nat.ceil (8 / ε) ≤ N := by rw [hN]; exact le_max_right _ _
    exact le_trans (Nat.le_ceil (8 / ε)) (by exact_mod_cast h1)
  have h1N_pos : 0 < (1 : ℝ) / (N : ℝ) := by positivity
  have h1N_lt : (1 : ℝ) / (N : ℝ) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h16 : 16 ≤ Real.log x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have hexp2 : Real.exp 2 ≤ Real.log x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have hC4 : (32 * (N : ℝ) / ε) ^ 4 ≤ Real.log x :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have hX0 : 5 * max X0 1 ≤ Real.log x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
  exact ⟨hx_pos, hN5, h8N, h1N_pos, h1N_lt, h16, hexp2, hC4, hX0⟩

private lemma c41_sp_prime_set_props {B N : ℕ} (hB5 : 5 ≤ B) :
    ∀ p ∈ (Finset.Ioc (Nat.floor (2 * ((B : ℝ) / 5))) (Nat.floor (5 * ((B : ℝ) / 5)))).filter
      (fun p => p.Prime ∧ ∀ q ∈ (p - 1).primeFactors, q ≤ Nat.floor (((B : ℝ) / 5) ^ ((1 : ℝ) / (4 * (N : ℝ))))),
      p.Prime ∧ 3 ≤ p ∧ p ≤ B ∧ ∀ q ∈ (p - 1).primeFactors, q ≤ Nat.floor ((B : ℝ) ^ ((1 : ℝ) / (4 * (N : ℝ)))) := by
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
  exact c36_sp_Ioc_prime_prop hB5 hp.1.1 hp.1.2 hp.2.1 hp.2.2

private lemma c41_sp_X_ge_X0_and_card {ε t X0 : ℝ} {N B M : ℕ}
    (hε : 0 < ε) (hB2 : 2 ≤ B) (h8N : 8 / ε ≤ (N : ℝ))
    (ht16 : 16 ≤ t) (ht_exp2 : Real.exp 2 ≤ t)
    (hB_ge_t2 : t ^ 2 ≤ (B : ℝ))
    (hlogB_lo : (N : ℝ) * Real.log t ≤ Real.log (B : ℝ))
    (hX0t : 5 * max X0 1 ≤ t)
    (hM : X0 ≤ (B : ℝ) / 5 → ((B : ℝ) / 5) ^ (1 - ε / 8) ≤ (M : ℝ)) :
    5 ≤ B ∧ (1 / 2 : ℝ) * (B : ℝ) ^ (1 - ε / 4) ≤ (M : ℝ) := by
  have hB5_real : (5 : ℝ) ≤ (B : ℝ) := by nlinarith
  have hB5 : 5 ≤ B := by exact_mod_cast hB5_real
  have hX0_le : X0 ≤ (B : ℝ) / 5 := by
    have h1 : 5 * X0 ≤ 5 * max X0 1 := by linarith [le_max_left X0 1]
    nlinarith
  have hlogt : (2 : ℝ) ≤ Real.log t := by
    have h := Real.log_le_log (Real.exp_pos 2) ht_exp2
    rwa [Real.log_exp] at h
  have hlogB : 16 / ε ≤ Real.log (B : ℝ) := by
    have h1 : (8 / ε) * 2 ≤ (N : ℝ) * Real.log t :=
      mul_le_mul h8N hlogt (by positivity) (by positivity)
    have h2 : (16 : ℝ) / ε = (8 / ε) * 2 := by ring
    linarith
  exact ⟨hB5, le_trans (c35_sp_card_lower_clean hε hB2 hlogB) (hM hX0_le)⟩

private lemma c41_target_4_SP :
    (∀ (δ : ℝ), 0 < δ → δ < 1 / 4 → ∀ (η : ℝ), 0 < η → ∃ X0 : ℝ, ∀ (X : ℝ), X0 ≤ X →
        (((Finset.Ioc (Nat.floor (2 * X)) (Nat.floor (5 * X))).filter
          (fun p => p.Prime ∧ ∀ q ∈ (p - 1).primeFactors, q ≤ Nat.floor (X ^ δ))).card : ℝ) ≥ X ^ (1 - η)) →
      ∀ (ε : ℝ), 0 < ε → ∃ x0 : ℝ, ∀ (x : ℝ), x0 ≤ x →
        x ^ (1 - ε) ≤ ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter Odd, (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ) := by
  intro hSP ε hε
  by_cases hε1 : 1 ≤ ε
  · exact ⟨1, fun x hx => c37_target_4_SP_ge_one hε1 hx⟩
  · have hε_lt : ε < 1 := lt_of_not_ge hε1
    let N : ℕ := max 5 (Nat.ceil (8 / ε))
    have hN5 : 5 ≤ N := le_max_left _ _
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hδ_pos : (0 : ℝ) < 1 / (4 * (N : ℝ)) := by positivity
    have hδ_lt : (1 : ℝ) / (4 * (N : ℝ)) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hN5' : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN5
      linarith
    obtain ⟨X0, hX0⟩ := hSP (1 / (4 * (N : ℝ))) hδ_pos hδ_lt (ε / 8) (by linarith)
    refine ⟨Real.exp (max (max 16 (Real.exp 2)) (max ((32 * (N : ℝ) / ε) ^ 4) (5 * max X0 1))), fun x hx => ?_⟩
    obtain ⟨hx0, _, h8N, _, _, ht16, ht_exp2, htC, hX0t⟩ :=
      c38_sp_x0_thresholds hε hε_lt N rfl hx
    have hN2 : 2 ≤ N := by omega
    set B : ℕ := Nat.floor ((Real.log x) ^ (2 * N))
    obtain ⟨hB2, hB_ge_tN, hB_le_t2N, hlogB_lo, _, hlogB_q, hlogB_eps⟩ :=
      c34_sp_B_bounds hε hN2 ht16 htC
    obtain ⟨hlogB_pos, hk1, hk_le_t, hk_logB_lo, hk_logB_hi, hk_err, hYlogB⟩ :=
      c34_sp_Y_k_bounds hε hε_lt.le hN2 h8N ht16 ht_exp2 htC hB_le_t2N hlogB_lo hlogB_q hlogB_eps
    have hB_ge_t2 : (Real.log x) ^ 2 ≤ (B : ℝ) :=
      le_trans (pow_le_pow_right₀ (by linarith) hN2) hB_ge_tN
    have ⟨hB5, hcard⟩ := c41_sp_X_ge_X0_and_card hε hB2 h8N ht16 ht_exp2 hB_ge_t2 hlogB_lo hX0t
      (fun hX => hX0 ((B : ℝ) / 5) hX)
    exact c35_sp_S2_lower_of_params hε hε_lt.le hx0 ht16 hB2 hk1 hB_ge_t2 hk_le_t
      hlogB_pos hlogB_eps hk_logB_lo hk_logB_hi hk_err hYlogB
      (c41_sp_prime_set_props hB5) hcard

private lemma c44_harmonic_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp
    | succ j =>
      have hj1 : 1 ≤ j + 1 := by omega
      have hih := ih hj1
      have hsplit : Finset.Icc 1 (j + 2) = insert (j + 2) (Finset.Icc 1 (j + 1)) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : j + 2 ∉ Finset.Icc 1 (j + 1) := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnotmem]
      have hpos1 : (0 : ℝ) < (j + 1 : ℕ) := by positivity
      have hpos2 : (0 : ℝ) < (j + 2 : ℕ) := by positivity
      have hdiv : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) := div_pos hpos2 hpos1
      have hlog := Real.one_sub_inv_le_log_of_pos hdiv
      rw [Real.log_div (ne_of_gt hpos2) (ne_of_gt hpos1)] at hlog
      have hinv : 1 - (((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ))⁻¹ = (1 : ℝ) / ((j + 2 : ℕ) : ℝ) := by
        field_simp
        push_cast
        ring
      rw [hinv] at hlog
      linarith

private lemma c44_orderOf_two_bounds {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n) :
    1 ≤ orderOf (2 : ZMod n) ∧ orderOf (2 : ZMod n) ≤ n := by
  by_cases hn1 : n = 1
  · subst hn1
    have h2 : (2 : ZMod 1) = 1 := Subsingleton.elim _ _
    rw [h2, orderOf_one]
    omega
  · have : NeZero n := ⟨by omega⟩
    have hcop : Nat.Coprime 2 n := by
      rw [Nat.coprime_two_left]
      exact hodd
    have hpow : (2 : ZMod n) ^ n.totient = 1 := by
      have hu := ZMod.pow_totient (ZMod.unitOfCoprime 2 hcop)
      have hval := congr_arg (fun u : (ZMod n)ˣ => (u : ZMod n)) hu
      rw [Units.val_pow_eq_pow_val, Units.val_one, ZMod.coe_unitOfCoprime] at hval
      exact hval
    have hdvd : orderOf (2 : ZMod n) ∣ n.totient := orderOf_dvd_of_pow_eq_one hpow
    have hphi_pos : 0 < n.totient := Nat.totient_pos.mpr (by omega)
    have hpos : 0 < orderOf (2 : ZMod n) := Nat.pos_of_dvd_of_pos hdvd hphi_pos
    have hle : orderOf (2 : ZMod n) ≤ n.totient := Nat.le_of_dvd hphi_pos hdvd
    exact ⟨hpos, le_trans hle (Nat.totient_le n)⟩

private lemma c44_S2_le_sum_Nm_div_m (x B : ℝ) (hx : 1 ≤ x)
    (hNm : ∀ m ∈ Finset.Icc 1 (Nat.floor x),
      (((Finset.Icc 1 (Nat.floor x)).filter (fun n => Odd n ∧ orderOf (2 : ZMod n) ∣ m)).card : ℝ) ≤ B) :
    ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter Odd, (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ) ≤
      B * (1 + Real.log x) := by
  classical
  have hN1 : 1 ≤ Nat.floor x := Nat.le_floor (by norm_num; linarith)
  have hB0 : 0 ≤ B := by
    have h1 : 1 ∈ Finset.Icc 1 (Nat.floor x) := Finset.mem_Icc.mpr ⟨le_refl 1, hN1⟩
    exact le_trans (Nat.cast_nonneg _) (hNm 1 h1)
  have hmaps : ∀ n ∈ (Finset.Icc 1 (Nat.floor x)).filter Odd,
      orderOf (2 : ZMod n) ∈ Finset.Icc 1 (Nat.floor x) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    have hb := c44_orderOf_two_bounds hn.1.1 hn.2
    exact ⟨hb.1, le_trans hb.2 hn.1.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hstep : ∑ m ∈ Finset.Icc 1 (Nat.floor x),
      ∑ n ∈ ((Finset.Icc 1 (Nat.floor x)).filter Odd).filter (fun n => orderOf (2 : ZMod n) = m),
        (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ)
      ≤ ∑ m ∈ Finset.Icc 1 (Nat.floor x), B * ((1 : ℝ) / (m : ℝ)) := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hconst : ∑ n ∈ ((Finset.Icc 1 (Nat.floor x)).filter Odd).filter (fun n => orderOf (2 : ZMod n) = m),
        (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ)
        = ((((Finset.Icc 1 (Nat.floor x)).filter Odd).filter (fun n => orderOf (2 : ZMod n) = m)).card : ℝ) *
            ((1 : ℝ) / (m : ℝ)) := by
      rw [Finset.sum_congr rfl (fun n hn => by
        simp only [Finset.mem_filter] at hn; rw [hn.2])]
      simp only [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hsub : ((Finset.Icc 1 (Nat.floor x)).filter Odd).filter (fun n => orderOf (2 : ZMod n) = m) ⊆
        (Finset.Icc 1 (Nat.floor x)).filter (fun n => Odd n ∧ orderOf (2 : ZMod n) ∣ m) := by
      intro n hn
      simp only [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1.1, hn.1.2, hn.2 ▸ dvd_refl m⟩
    have hcard : ((((Finset.Icc 1 (Nat.floor x)).filter Odd).filter (fun n => orderOf (2 : ZMod n) = m)).card : ℝ) ≤ B :=
      le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) (hNm m hm)
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  calc
    ∑ m ∈ Finset.Icc 1 (Nat.floor x),
        ∑ n ∈ ((Finset.Icc 1 (Nat.floor x)).filter Odd).filter (fun n => orderOf (2 : ZMod n) = m),
          (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ)
      ≤ ∑ m ∈ Finset.Icc 1 (Nat.floor x), B * ((1 : ℝ) / (m : ℝ)) := hstep
    _ = B * ∑ m ∈ Finset.Icc 1 (Nat.floor x), (1 : ℝ) / (m : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ B * (1 + Real.log (Nat.floor x : ℝ)) :=
        mul_le_mul_of_nonneg_left (c44_harmonic_le_one_add_log (Nat.floor x) hN1) hB0
    _ ≤ B * (1 + Real.log x) := by
        refine mul_le_mul_of_nonneg_left ?_ hB0
        have hfl_pos : (0 : ℝ) < (Nat.floor x : ℝ) := by exact_mod_cast (by omega : 0 < Nat.floor x)
        linarith [Real.log_le_log hfl_pos (Nat.floor_le (by linarith))]

private lemma c47_log_absorb_into_L {C δ γ : ℝ} (hC : 0 < C) (hδγ : δ < γ) :
    ∃ x0 : ℝ, ∀ x ≥ x0,
      let Lx : ℝ := Real.exp (Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x))
      C * (1 + Real.log x) * Lx ^ (-γ) ≤ Lx ^ (-δ) := by
  set η : ℝ := γ - δ with hη_def
  have hη : 0 < η := by linarith
  set A : ℝ := max (Real.exp (Real.exp 1)) (max ((64 / η) ^ 2) ((16 * max 1 (Real.log (2 * C)) / η) ^ 4))
  refine ⟨Real.exp A, fun x hx => ?_⟩
  intro Lx
  have hA1 : Real.exp (Real.exp 1) ≤ A := le_max_left _ _
  have hA2 : (64 / η) ^ 2 ≤ A := le_trans (le_max_left _ _) (le_max_right _ _)
  have hA3 : (16 * max 1 (Real.log (2 * C)) / η) ^ 4 ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
  have hlogx_ge_A : A ≤ Real.log x := by
    rw [← Real.log_exp A]
    exact Real.log_le_log (Real.exp_pos _) hx
  have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he2 : Real.exp 1 ≤ Real.exp (Real.exp 1) := Real.exp_le_exp.mpr he1
  have hlogx_ge_e2 : Real.exp (Real.exp 1) ≤ Real.log x := le_trans hA1 hlogx_ge_A
  have hlogx_ge_1 : (1 : ℝ) ≤ Real.log x := by linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  have hllx_ge_e : Real.exp 1 ≤ Real.log (Real.log x) := by
    rw [← Real.log_exp (Real.exp 1)]
    exact Real.log_le_log (Real.exp_pos _) hlogx_ge_e2
  have hllx_pos : 0 < Real.log (Real.log x) := lt_of_lt_of_le (Real.exp_pos _) hllx_ge_e
  have hlllx_ge_1 : (1 : ℝ) ≤ Real.log (Real.log (Real.log x)) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hllx_ge_e
  have hllx_ub : Real.log (Real.log x) ≤ 4 * (Real.log x) ^ ((1 : ℝ) / 4) :=
    c33_log_le_four_rpow_quarter hlogx_pos
  have hlog_lhs_pos : 0 < C * (1 + Real.log x) := by positivity
  have hLx_pos : 0 < Lx := Real.exp_pos _
  have hsplit : Lx ^ (-δ) = Lx ^ η * Lx ^ (-γ) := by
    rw [← Real.rpow_add hLx_pos]; congr 1; linarith
  rw [hsplit]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hLx_pos.le _)
  have hLx_pow : Lx ^ η = Real.exp (η * (Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x))) := by
    dsimp only [Lx]; rw [← Real.exp_mul]; ring_nf
  rw [hLx_pow, ← Real.exp_log hlog_lhs_pos]
  apply Real.exp_le_exp.mpr
  have h1 : Real.log (C * (1 + Real.log x)) ≤ Real.log (2 * C) + Real.log (Real.log x) := by
    have hle : C * (1 + Real.log x) ≤ (2 * C) * Real.log x := by nlinarith
    calc Real.log (C * (1 + Real.log x)) ≤ Real.log ((2 * C) * Real.log x) :=
            Real.log_le_log hlog_lhs_pos hle
      _ = Real.log (2 * C) + Real.log (Real.log x) := Real.log_mul (by positivity) hlogx_pos.ne'
  have hq_pos : 0 < (Real.log x) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hlogx_pos _
  have h34_eq : (Real.log x) ^ ((3 : ℝ) / 4) * (Real.log x) ^ ((1 : ℝ) / 4) = Real.log x := by
    rw [← Real.rpow_add hlogx_pos]; norm_num
  have h12_eq : (Real.log x) ^ ((1 : ℝ) / 2) * (Real.log x) ^ ((1 : ℝ) / 4) = (Real.log x) ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_add hlogx_pos]; norm_num
  have h_rhs_lb : (η / 4) * (Real.log x) ^ ((3 : ℝ) / 4) ≤
      η * (Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x)) := by
    rw [← mul_div_assoc, le_div_iff₀ hllx_pos]
    have hmul : (Real.log x) ^ ((3 : ℝ) / 4) * Real.log (Real.log x) ≤ 4 * Real.log x := by
      calc (Real.log x) ^ ((3 : ℝ) / 4) * Real.log (Real.log x)
          ≤ (Real.log x) ^ ((3 : ℝ) / 4) * (4 * (Real.log x) ^ ((1 : ℝ) / 4)) := by
              nlinarith [Real.rpow_nonneg hlogx_pos.le ((3 : ℝ) / 4)]
        _ = 4 * ((Real.log x) ^ ((3 : ℝ) / 4) * (Real.log x) ^ ((1 : ℝ) / 4)) := by ring
        _ = 4 * Real.log x := by rw [h34_eq]
    have hmul2 : Real.log x ≤ Real.log x * Real.log (Real.log (Real.log x)) := by nlinarith
    nlinarith
  have h_term1 : 4 * (Real.log x) ^ ((1 : ℝ) / 4) ≤ (η / 8) * (Real.log x) ^ ((3 : ℝ) / 4) := by
    have hsq : 64 / η ≤ (Real.log x) ^ ((1 : ℝ) / 2) := by
      have h1' : ((64 / η) ^ 2) ^ ((1 : ℝ) / 2) ≤ (Real.log x) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) (le_trans hA2 hlogx_ge_A) (by norm_num)
      rw [← Real.rpow_natCast (64 / η) 2, ← Real.rpow_mul (by positivity)] at h1'
      norm_num at h1'; exact h1'
    have h32 : 32 / η ≤ (Real.log x) ^ ((1 : ℝ) / 2) :=
      le_trans (div_le_div_of_nonneg_right (by norm_num) hη.le) hsq
    have hmul : (32 / η) * (Real.log x) ^ ((1 : ℝ) / 4) ≤ (Real.log x) ^ ((3 : ℝ) / 4) := by
      rw [← h12_eq]; exact mul_le_mul_of_nonneg_right h32 hq_pos.le
    have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ η / 8)
    have hsimp : η / 8 * (32 / η * (Real.log x) ^ ((1 : ℝ) / 4)) = 4 * (Real.log x) ^ ((1 : ℝ) / 4) := by
      field_simp; ring
    linarith
  have h_term2 : Real.log (2 * C) ≤ (η / 8) * (Real.log x) ^ ((3 : ℝ) / 4) := by
    set M : ℝ := max 1 (Real.log (2 * C))
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hq_ge : 16 * M / η ≤ (Real.log x) ^ ((1 : ℝ) / 4) := by
      have h1' : ((16 * M / η) ^ 4) ^ ((1 : ℝ) / 4) ≤ (Real.log x) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (by positivity) (le_trans hA3 hlogx_ge_A) (by norm_num)
      rw [← Real.rpow_natCast (16 * M / η) 4, ← Real.rpow_mul (by positivity)] at h1'
      norm_num at h1'; exact h1'
    have hq_le_34 : (Real.log x) ^ ((1 : ℝ) / 4) ≤ (Real.log x) ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hlogx_ge_1 (by norm_num)
    have hM_le : M ≤ (η / 8) * (Real.log x) ^ ((3 : ℝ) / 4) := by
      have h1' : 16 * M / η ≤ (Real.log x) ^ ((3 : ℝ) / 4) := le_trans hq_ge hq_le_34
      have h2' := mul_le_mul_of_nonneg_left h1' (by positivity : (0 : ℝ) ≤ η / 8)
      have hsimp : η / 8 * (16 * M / η) = 2 * M := by field_simp; ring
      linarith
    exact le_trans (le_max_right _ _) hM_le
  linarith

private lemma c51_S2_of_Nm_bound {δ γ C x₁ : ℝ} (hδγ : δ < γ) (hC : 0 < C)
    (hNm : ∀ x ≥ x₁, ∀ m ∈ Finset.Icc 1 (Nat.floor x),
      (((Finset.Icc 1 (Nat.floor x)).filter (fun n => Odd n ∧ orderOf (2 : ZMod n) ∣ m)).card : ℝ) ≤
        C * x * (Real.exp (Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x))) ^ (-γ)) :
    ∃ x0 : ℝ, ∀ x ≥ x0,
      ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter Odd, (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ) ≤
        x * (Real.exp (Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x))) ^ (-δ) := by
  obtain ⟨x₂, hx₂⟩ := c47_log_absorb_into_L hC hδγ
  refine ⟨max (max x₁ x₂) 1, fun x hx => ?_⟩
  have hx1 : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx_ge1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx_nonneg : (0 : ℝ) ≤ x := by linarith
  have hS := c44_S2_le_sum_Nm_div_m x _ hx_ge1 (hNm x hx1)
  have habs := hx₂ x hx2
  dsimp only at habs
  have hmul : C * x * (Real.exp (Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x))) ^ (-γ) * (1 + Real.log x) =
      x * (C * (1 + Real.log x) * (Real.exp (Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x))) ^ (-γ)) := by ring
  rw [hmul] at hS
  exact le_trans hS (mul_le_mul_of_nonneg_left habs hx_nonneg)

private lemma c51_geom_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ j ∈ Finset.range K, r ^ j ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  have hne : r ≠ 1 := by linarith
  rw [geom_sum_eq hne]
  have hrK : 0 ≤ r ^ K := pow_nonneg hr0 K
  have hrew : (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) := by
    have h1 : r - 1 = -(1 - r) := by ring
    have h2 : r ^ K - 1 = -(1 - r ^ K) := by ring
    rw [h1, h2, neg_div_neg_eq]
  rw [hrew]
  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h1r)

private lemma c51_rpow_inv_sum_le {a : ℝ} (ha : 0 < a) :
    ∃ C_a > 0, ∀ (D : Finset ℕ), ∑ d ∈ D, (d : ℝ) ^ (-(1 + a)) ≤ C_a := by
  have hsum : Summable (fun d : ℕ => ((d : ℝ) ^ (1 + a))⁻¹) := by
    rw [Real.summable_nat_rpow_inv]
    linarith
  refine ⟨(∑' d : ℕ, ((d : ℝ) ^ (1 + a))⁻¹) + 1, ?_, fun D => ?_⟩
  · have hnn : 0 ≤ ∑' d : ℕ, ((d : ℝ) ^ (1 + a))⁻¹ :=
      tsum_nonneg (fun d => inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg d) _))
    linarith
  · have hle : ∑ d ∈ D, (d : ℝ) ^ (-(1 + a)) ≤ ∑' d : ℕ, ((d : ℝ) ^ (1 + a))⁻¹ := by
      have heq : ∀ d : ℕ, (d : ℝ) ^ (-(1 + a)) = ((d : ℝ) ^ (1 + a))⁻¹ := fun d =>
        Real.rpow_neg (Nat.cast_nonneg d) (1 + a)
      simp_rw [heq]
      exact hsum.sum_le_tsum D (fun d _ => inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg d) _))
    linarith

private lemma c52_L_shift_lower {η c : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) (hc : 0 < c) :
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ t : ℝ,
      x * (Real.exp (Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x))) ^ (-c) ≤ t →
      t ≤ x →
      (Real.exp (Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x))) ^ ((1 - η) ^ 2) ≤
        Real.exp (Real.log t * Real.log (Real.log (Real.log t)) / Real.log (Real.log t)) := by
  let u0 : ℝ := max 16 (max ((2 * c / η) ^ 2) (Real.exp (1 / η)))
  refine ⟨Real.exp (Real.exp u0), fun x hx t hlo hhi => ?_⟩
  have h1η : 0 < 1 - η := by linarith
  have hu0_ge16 : (16 : ℝ) ≤ u0 := le_max_left _ _
  have hu0_sq : (2 * c / η) ^ 2 ≤ u0 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hu0_exp : Real.exp (1 / η) ≤ u0 := le_trans (le_max_right _ _) (le_max_right _ _)
  have hexp_u0_gt2 : (2 : ℝ) < Real.exp u0 := by linarith [Real.add_one_le_exp u0]
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlogx_ge : Real.exp u0 ≤ Real.log x := by
    rw [← Real.log_exp (Real.exp u0)]
    exact Real.log_le_log (Real.exp_pos _) hx
  have hlogx_gt2 : (2 : ℝ) < Real.log x := lt_of_lt_of_le hexp_u0_gt2 hlogx_ge
  have hu_ge : u0 ≤ Real.log (Real.log x) := by
    rw [← Real.log_exp u0]
    exact Real.log_le_log (Real.exp_pos _) hlogx_ge
  set u := Real.log (Real.log x)
  have hu_pos : 0 < u := by linarith
  have hlogu_ge : 1 / η ≤ Real.log u := by
    rw [← Real.log_exp (1 / η)]
    exact Real.log_le_log (Real.exp_pos _) (le_trans hu0_exp hu_ge)
  have hlogu_pos : 0 < Real.log u := lt_of_lt_of_le (by positivity) hlogu_ge
  have hsqrt_u : 2 * c / η ≤ Real.sqrt u := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * c / η)]
    exact Real.sqrt_le_sqrt (le_trans hu0_sq hu_ge)
  have hlogu_le : Real.log u ≤ 2 * Real.sqrt u := by
    have h1 : Real.log u = 2 * Real.log (Real.sqrt u) := by
      have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
      conv_lhs => rw [← hsq, Real.log_pow]
      ring
    have h2 : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu_pos)
    linarith
  have hc_ratio : c * (Real.log u / u) ≤ η := by
    have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
    have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
    have h1 : c * (Real.log u / u) ≤ c * (2 * Real.sqrt u / u) := by gcongr
    have h2 : c * (2 * Real.sqrt u / u) = 2 * c / Real.sqrt u := by
      field_simp [hu_pos.ne', hsqrt_pos.ne']
      nlinarith [hsq]
    have h3 : 2 * c / Real.sqrt u ≤ η := by
      rw [div_le_iff₀ hsqrt_pos]
      have h4 := (div_le_iff₀ hη0).mp hsqrt_u
      linarith
    linarith
  set A := Real.log x * Real.log u / u
  have hlo' : Real.exp (Real.log x - c * A) ≤ t := by
    have hrew : x * (Real.exp A) ^ (-c) = Real.exp (Real.log x - c * A) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos A), Real.log_exp]
      conv_lhs => rw [← Real.exp_log hx_pos]
      rw [← Real.exp_add]
      congr 1; ring
    rwa [hrew] at hlo
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos _) hlo'
  have hlogt_ge : (1 - η) * Real.log x ≤ Real.log t := by
    have h1 : Real.log x - c * A ≤ Real.log t := by
      rw [← Real.log_exp (Real.log x - c * A)]
      exact Real.log_le_log (Real.exp_pos _) hlo'
    have h2 : c * A = c * (Real.log u / u) * Real.log x := by simp only [A]; ring
    have h3 : c * (Real.log u / u) * Real.log x ≤ η * Real.log x :=
      mul_le_mul_of_nonneg_right hc_ratio (by linarith)
    linarith
  have hlogt_half : (1 / 2 : ℝ) * Real.log x ≤ Real.log t := by nlinarith
  have hlogt_gt1 : (1 : ℝ) < Real.log t := by linarith
  have hlogt_le : Real.log t ≤ Real.log x := Real.log_le_log ht_pos hhi
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog2t_ge : u / 2 ≤ Real.log (Real.log t) := by
    have h1 : Real.log ((1 / 2 : ℝ) * Real.log x) ≤ Real.log (Real.log t) :=
      Real.log_le_log (by linarith) hlogt_half
    have h2 : Real.log ((1 / 2 : ℝ) * Real.log x) = u - Real.log 2 := by
      rw [Real.log_mul (by norm_num) (by linarith), one_div, Real.log_inv]
      ring
    linarith
  have hlog2t_pos : 0 < Real.log (Real.log t) := by linarith
  have hlog2t_le : Real.log (Real.log t) ≤ u := Real.log_le_log (by linarith) hlogt_le
  have hlog3t_ge : (1 - η) * Real.log u ≤ Real.log (Real.log (Real.log t)) := by
    have h1 : Real.log (u / 2) ≤ Real.log (Real.log (Real.log t)) :=
      Real.log_le_log (by linarith) hlog2t_ge
    rw [Real.log_div hu_pos.ne' (by norm_num)] at h1
    have h2 : 1 ≤ η * Real.log u := by
      have h3 := (div_le_iff₀ hη0).mp hlogu_ge
      linarith
    linarith
  have hlog3t_nonneg : 0 ≤ Real.log (Real.log (Real.log t)) :=
    le_trans (mul_nonneg h1η.le hlogu_pos.le) hlog3t_ge
  rw [Real.rpow_def_of_pos (Real.exp_pos A), Real.log_exp]
  apply Real.exp_le_exp.mpr
  have hnum : (1 - η) * Real.log x * ((1 - η) * Real.log u) ≤
      Real.log t * Real.log (Real.log (Real.log t)) :=
    mul_le_mul hlogt_ge hlog3t_ge (mul_nonneg h1η.le hlogu_pos.le) (by linarith)
  have hdiv : (1 - η) * Real.log x * ((1 - η) * Real.log u) / u ≤
      Real.log t * Real.log (Real.log (Real.log t)) / Real.log (Real.log t) :=
    le_trans (div_le_div_of_nonneg_right hnum hu_pos.le)
      (div_le_div_of_nonneg_left (mul_nonneg (by linarith) hlog3t_nonneg) hlog2t_pos hlog2t_le)
  have heq : A * (1 - η) ^ 2 = (1 - η) * Real.log x * ((1 - η) * Real.log u) / u := by
    simp only [A]; ring
  linarith

private lemma c53_Lx_pow_bounds {c : ℝ} (hc : 0 < c) :
    ∃ x0 : ℝ, ∀ x ≥ x0,
      2 ≤ (Real.exp (Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x))) ^ c ∧
      (Real.exp (Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x))) ^ (3 * c) ≤ Real.sqrt x := by
  let u0 : ℝ := max (max 16 (Real.exp (1 / c))) ((12 * c) ^ 2)
  refine ⟨Real.exp (Real.exp u0), fun x hx => ?_⟩
  have hu0_16 : 16 ≤ u0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hu0_exp : Real.exp (1 / c) ≤ u0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hu0_sq : (12 * c) ^ 2 ≤ u0 := le_max_right _ _
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlogx_ge : Real.exp u0 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at h
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos _) hlogx_ge
  set u : ℝ := Real.log (Real.log x)
  have hu_ge_u0 : u0 ≤ u := by
    have h := Real.log_le_log (Real.exp_pos _) hlogx_ge
    rwa [Real.log_exp] at h
  have hu_pos : 0 < u := by linarith
  have hu_le_logx : u ≤ Real.log x := by
    have h := Real.log_le_sub_one_of_pos hlogx_pos
    linarith
  have hlogu_ge : 1 / c ≤ Real.log u := by
    have h := Real.log_le_log (Real.exp_pos _) (le_trans hu0_exp hu_ge_u0)
    rwa [Real.log_exp] at h
  have hlogu_pos : 0 < Real.log u := lt_of_lt_of_le (div_pos one_pos hc) hlogu_ge
  constructor
  · rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    refine le_trans h2e (Real.exp_le_exp.mpr ?_)
    have hc_logu : 1 ≤ c * Real.log u := by
      have h := mul_le_mul_of_nonneg_left hlogu_ge hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at h
    have hnum : u ≤ Real.log x * Real.log u * c := by
      nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hu_pos]
    linarith
  · rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
        Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos]
    refine Real.exp_le_exp.mpr ?_
    have hrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
    have hlogu_le : Real.log u ≤ 2 * Real.sqrt u := by
      have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
      have h1 : Real.log u = 2 * Real.log (Real.sqrt u) := by
        conv_lhs => rw [← hsq]
        rw [Real.log_mul hrt_pos.ne' hrt_pos.ne']
        ring
      have h2 := Real.log_le_sub_one_of_pos hrt_pos
      linarith
    have h12c_le : 12 * c ≤ Real.sqrt u := by
      nlinarith [Real.sq_sqrt hu_pos.le, Real.sqrt_nonneg u]
    have h6 : 6 * c * Real.log u ≤ u := by
      have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
      nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hu_pos]
    nlinarith

private lemma c53_Nm_finset_setup (N m dKS : ℕ) (hm : 1 ≤ m) :
    let S := (Finset.Icc 1 N).filter (fun n => Odd n ∧ orderOf (2 : ZMod n) ∣ m)
    let P := (Finset.Icc 1 N).filter (fun p => p.Prime ∧ Odd p ∧ orderOf (2 : ZMod p) ∣ m)
    let P₀ := P.filter (fun p => orderOf (2 : ZMod p) < dKS)
    let D := m.divisors.filter (fun d => dKS ≤ d)
    let F : ℕ → Finset ℕ := fun d => P.filter (fun p => orderOf (2 : ZMod p) = d)
    (∀ n ∈ S, 1 ≤ n ∧ n ≤ N ∧ ∀ p ∈ n.primeFactors, p ∈ P) ∧
    (P₀ ⊆ P) ∧
    (P \ P₀ ⊆ D.biUnion F) ∧
    (D ⊆ m.divisors) ∧
    (∀ d ∈ D, ∀ p ∈ F d, p.Prime ∧ d ∣ p - 1 ∧ 2 ≤ d) := by
  intro S P P₀ D F
  refine ⟨?_, Finset.filter_subset _ _, ?_, Finset.filter_subset _ _, ?_⟩
  · intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    refine ⟨hn.1.1, hn.1.2, fun p hp => ?_⟩
    rw [Nat.mem_primeFactors] at hp
    have hp_odd : Odd p := by
      by_contra h
      rw [Nat.not_odd_iff_even] at h
      have h2n : 2 ∣ n := dvd_trans (even_iff_two_dvd.mp h) hp.2.1
      rcases hn.2.1 with ⟨r, hr⟩
      rcases h2n with ⟨t, ht⟩
      omega
    simp only [P, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hp.1.one_le, le_trans (Nat.le_of_dvd (by omega) hp.2.1) hn.1.2⟩,
      hp.1, hp_odd, dvd_trans (c1_orderOf_two_dvd_of_dvd hp.2.1) hn.2.2⟩
  · intro p hp
    rw [Finset.mem_sdiff] at hp
    have hpP : p ∈ P := hp.1
    have hge : dKS ≤ orderOf (2 : ZMod p) := by
      by_contra hlt
      exact hp.2 (Finset.mem_filter.mpr ⟨hpP, Nat.lt_of_not_ge hlt⟩)
    simp only [P, Finset.mem_filter, Finset.mem_Icc] at hpP
    rw [Finset.mem_biUnion]
    refine ⟨orderOf (2 : ZMod p), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hpP.2.2.2, by omega⟩, hge⟩
    · exact Finset.mem_filter.mpr ⟨hp.1, rfl⟩
  · intro d _ p hp
    simp only [F, P, Finset.mem_filter, Finset.mem_Icc] at hp
    have hp_prime : p.Prime := hp.1.2.1
    have hp_odd : Odd p := hp.1.2.2.1
    have hord : orderOf (2 : ZMod p) = d := hp.2
    have : Fact p.Prime := ⟨hp_prime⟩
    have hp_ne2 : p ≠ 2 := by
      rcases hp_odd with ⟨k, hk⟩
      omega
    have h2_ne0 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hcast : ((2 : ℕ) : ZMod p) = 0 := by simpa using h0
      rw [ZMod.natCast_eq_zero_iff] at hcast
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hcast
      have hge2 : 2 ≤ p := hp_prime.two_le
      omega
    have hdvd : d ∣ p - 1 := by
      rw [← hord]
      exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2_ne0)
    have hd_ge2 : 2 ≤ d := by
      have hge1 : 1 ≤ orderOf (2 : ZMod p) := (c44_orderOf_two_bounds hp_prime.one_le hp_odd).1
      have hne1 : orderOf (2 : ZMod p) ≠ 1 := by
        intro h1
        have h21 : (2 : ZMod p) = 1 := orderOf_eq_one_iff.mp h1
        have h10 : (1 : ZMod p) = 0 := by
          have hsub := sub_eq_zero.mpr h21
          norm_num at hsub
        exact one_ne_zero h10
      omega
    exact ⟨hp_prime, hdvd, hd_ge2⟩

private lemma c53_sSup_div_le {a b M : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hM : ∀ t : ℝ, a ≤ t → t ≤ b → f t / t ≤ M) :
    sSup {r : ℝ | ∃ t : ℝ, a ≤ t ∧ t ≤ b ∧ r = f t / t} ≤ M := by
  refine csSup_le ?_ ?_
  · exact ⟨f a / a, a, le_rfl, hab, rfl⟩
  · rintro r ⟨t, hta, htb, rfl⟩
    exact hM t hta htb

private lemma c55_rpow_sum_le_div_beta {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-(1 - β)) ≤ (K : ℝ) ^ β / β := by
  induction K with
  | zero =>
    simp [Real.zero_rpow hβ0.ne']
  | succ K ih =>
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp only [Nat.reduceAdd, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.one_rpow]
      exact (one_le_div hβ0).mpr hβ1
    · rw [Finset.sum_Icc_succ_top (by omega)]
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
      have hstep : ((K + 1 : ℕ) : ℝ) ^ (-(1 - β)) ≤
          (((K + 1 : ℕ) : ℝ) ^ β - (K : ℝ) ^ β) / β := by
        have hlt : (K : ℝ) < ((K + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hcont : ContinuousOn (fun t : ℝ => t ^ β) (Set.Icc (K : ℝ) ((K + 1 : ℕ) : ℝ)) :=
          fun t ht => (Real.continuousAt_rpow_const t β (Or.inl (lt_of_lt_of_le hK_pos ht.1).ne')).continuousWithinAt
        have hderiv : ∀ t ∈ Set.Ioo (K : ℝ) ((K + 1 : ℕ) : ℝ),
            HasDerivAt (fun x : ℝ => x ^ β) (β * t ^ (β - 1)) t :=
          fun t ht => Real.hasDerivAt_rpow_const (Or.inl (lt_trans hK_pos ht.1).ne')
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ β) _ hlt hcont hderiv
        have hsub : ((K + 1 : ℕ) : ℝ) - (K : ℝ) = 1 := by push_cast; ring
        rw [hsub, div_one] at hslope
        have hc_pos : 0 < c := lt_trans hK_pos hc.1
        have hmono : ((K + 1 : ℕ) : ℝ) ^ (β - 1) ≤ c ^ (β - 1) := by
          rcases eq_or_lt_of_le hβ1 with rfl | hβlt
          · simp
          · exact Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
        rw [le_div_iff₀ hβ0, show -(1 - β) = β - 1 by ring, ← hslope]
        nlinarith
      calc
        (∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-(1 - β))) + ((K + 1 : ℕ) : ℝ) ^ (-(1 - β))
            ≤ (K : ℝ) ^ β / β + (((K + 1 : ℕ) : ℝ) ^ β - (K : ℝ) ^ β) / β := add_le_add ih hstep
        _ = ((K + 1 : ℕ) : ℝ) ^ β / β := by ring

private lemma c55_sum_biUnion_le_nonneg {α : Type*} [DecidableEq α] (s : Finset ℕ) (t : ℕ → Finset α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg (fun x _ => hf x)
      linarith
    linarith

private lemma c55_tail_fiber_sum_of_HypKS {ε β : ℝ} {dKS d N : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hβ0 : 0 < β) (hβ : β ≤ ε ^ 2 / (4 * (1 + ε)))
    (hd : max dKS 2 ≤ d)
    (hKS : ∀ (d' : ℕ) (I : ℝ), dKS ≤ d' → (d' : ℝ) ^ ε ≤ I →
      (((Finset.Icc 3 (Nat.floor (I * d' + 1))).filter
        (fun q => q.Prime ∧ orderOf (2 : ZMod q) = d')).card : ℝ) ≤ I ^ (1 - ε)) :
    ∑ q ∈ (Finset.Icc 3 N).filter
        (fun q => q.Prime ∧ orderOf (2 : ZMod q) = d ∧ Nat.floor ((d : ℝ) ^ (1 + ε) + 1) < q),
        (q : ℝ) ^ (-(1 - β)) ≤
      (2 / (1 - (2 : ℝ) ^ (-(ε / 2)))) * (d : ℝ) ^ (-(1 + 3 * ε ^ 2 / 4)) := by
  classical
  have hd_ge2 : 2 ≤ d := le_trans (le_max_right dKS 2) hd
  have hd_geKS : dKS ≤ d := le_trans (le_max_left dKS 2) hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hβ_lt1 : β < 1 := by
    have : ε ^ 2 / (4 * (1 + ε)) < 1 := by
      rw [div_lt_one (by linarith)]; nlinarith
    linarith
  set F : Finset ℕ := (Finset.Icc 3 N).filter (fun q => q.Prime ∧ orderOf (2 : ZMod q) = d)
  set B : ℕ := Nat.floor ((d : ℝ) ^ (1 + ε) + 1)
  let a : ℕ → ℕ := fun j => Nat.floor ((2 : ℝ) ^ j * (d : ℝ) ^ (1 + ε) + 1)
  let S : ℕ → Finset ℕ := fun j => F.filter (fun q => a j < q ∧ q ≤ a (j + 1))
  have hcov : (Finset.Icc 3 N).filter
      (fun q => q.Prime ∧ orderOf (2 : ZMod q) = d ∧ B < q) ⊆
      (Finset.range (N + 1)).biUnion S := by
    intro q hq
    have hqIcc := (Finset.mem_filter.mp hq).1
    have hqp := (Finset.mem_filter.mp hq).2.1
    have hqord := (Finset.mem_filter.mp hq).2.2.1
    have hqB : B < q := (Finset.mem_filter.mp hq).2.2.2
    have hqF : q ∈ F := Finset.mem_filter.mpr ⟨hqIcc, hqp, hqord⟩
    have hqN : q ≤ N := (Finset.mem_Icc.mp hqIcc).2
    have hle_aN : q ≤ a (N + 1) := by
      refine le_trans hqN (Nat.le_floor ?_)
      have h2N : (N : ℝ) ≤ (2 : ℝ) ^ (N + 1) := by
        have : N < 2 ^ (N + 1) := lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by norm_num) (by omega))
        exact_mod_cast this.le
      have hd_pow : (1 : ℝ) ≤ (d : ℝ) ^ (1 + ε) := Real.one_le_rpow hd_ge1 (by linarith)
      nlinarith
    have hex : ∃ j, q ≤ a (j + 1) := ⟨N, hle_aN⟩
    let j := Nat.find hex
    have hj_le : q ≤ a (j + 1) := Nat.find_spec hex
    have hj_lt : j < N + 1 := by
      have hleN : j ≤ N := Nat.find_min' hex hle_aN
      omega
    have haj_lt : a j < q := by
      cases hj0 : j with
      | zero =>
        simpa [a, B] using hqB
      | succ k =>
        have hmin : ¬ q ≤ a (k + 1) := Nat.find_min hex (by omega : k < j)
        omega
    rw [Finset.mem_biUnion]
    exact ⟨j, Finset.mem_range.mpr hj_lt, Finset.mem_filter.mpr ⟨hqF, haj_lt, hj_le⟩⟩
  have hshell : ∀ j : ℕ, ∑ q ∈ S j, (q : ℝ) ^ (-(1 - β)) ≤
      (2 * (d : ℝ) ^ (-(1 + 3 * ε ^ 2 / 4))) * ((2 : ℝ) ^ (-(ε / 2))) ^ j := by
    intro j
    have hterm : ∀ q ∈ S j, (q : ℝ) ^ (-(1 - β)) ≤ ((2 : ℝ) ^ j * (d : ℝ) ^ (1 + ε)) ^ (-(1 - β)) := by
      intro q hq
      have haj : a j < q := (Finset.mem_filter.mp hq).2.1
      have hq_gt : (2 : ℝ) ^ j * (d : ℝ) ^ (1 + ε) < (q : ℝ) := by
        have h1 : (2 : ℝ) ^ j * (d : ℝ) ^ (1 + ε) + 1 < (a j : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have h2 : (a j : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast haj
        linarith
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hq_gt.le (by linarith)
    have hcard : ((S j).card : ℝ) ≤ ((2 : ℝ) ^ (j + 1) * (d : ℝ) ^ ε) ^ (1 - ε) := by
      let I : ℝ := (2 : ℝ) ^ (j + 1) * (d : ℝ) ^ ε
      have hI_ge : (d : ℝ) ^ ε ≤ I := by
        have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
        have hd_eps : 0 ≤ (d : ℝ) ^ ε := by positivity
        dsimp [I]; nlinarith
      have hId_eq : I * (d : ℝ) + 1 = (2 : ℝ) ^ (j + 1) * (d : ℝ) ^ (1 + ε) + 1 := by
        dsimp [I]
        rw [Real.rpow_add hd_pos, Real.rpow_one]
        ring
      have hsub : S j ⊆ (Finset.Icc 3 (Nat.floor (I * (d : ℝ) + 1))).filter
          (fun q => q.Prime ∧ orderOf (2 : ZMod q) = d) := by
        intro q hq
        have hqF := (Finset.mem_filter.mp hq).1
        have hqhi : q ≤ a (j + 1) := (Finset.mem_filter.mp hq).2.2
        have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hqF).1).1
        have hqp := (Finset.mem_filter.mp hqF).2
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨hq3, ?_⟩, hqp⟩
        rwa [hId_eq]
      exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) (hKS d I hd_geKS hI_ge)
    calc ∑ q ∈ S j, (q : ℝ) ^ (-(1 - β))
        ≤ ∑ _q ∈ S j, ((2 : ℝ) ^ j * (d : ℝ) ^ (1 + ε)) ^ (-(1 - β)) := Finset.sum_le_sum hterm
      _ = ((S j).card : ℝ) * ((2 : ℝ) ^ j * (d : ℝ) ^ (1 + ε)) ^ (-(1 - β)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 : ℝ) ^ (j + 1) * (d : ℝ) ^ ε) ^ (1 - ε) * ((2 : ℝ) ^ j * (d : ℝ) ^ (1 + ε)) ^ (-(1 - β)) :=
          mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (by positivity) _)
      _ = ((2 : ℝ) ^ (1 - ε) * ((2 : ℝ) ^ (β - ε)) ^ j) *
          (d : ℝ) ^ (ε * (1 - ε) - (1 + ε) * (1 - β)) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_natCast (2 : ℝ) (j + 1), ← Real.rpow_natCast (2 : ℝ) j,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_mul hd_pos.le, ← Real.rpow_mul hd_pos.le,
              ← Real.rpow_natCast ((2 : ℝ) ^ (β - ε)) j,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          have h2split : (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * (1 - ε)) * (2 : ℝ) ^ ((j : ℝ) * -(1 - β)) =
              (2 : ℝ) ^ (1 - ε) * (2 : ℝ) ^ ((β - ε) * (j : ℝ)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; push_cast; ring
          have hdsplit : (d : ℝ) ^ (ε * (1 - ε)) * (d : ℝ) ^ ((1 + ε) * -(1 - β)) =
              (d : ℝ) ^ (ε * (1 - ε) - (1 + ε) * (1 - β)) := by
            rw [← Real.rpow_add hd_pos]; congr 1; ring
          calc (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * (1 - ε)) * (d : ℝ) ^ (ε * (1 - ε)) *
                ((2 : ℝ) ^ ((j : ℝ) * -(1 - β)) * (d : ℝ) ^ ((1 + ε) * -(1 - β)))
              = ((2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * (1 - ε)) * (2 : ℝ) ^ ((j : ℝ) * -(1 - β))) *
                ((d : ℝ) ^ (ε * (1 - ε)) * (d : ℝ) ^ ((1 + ε) * -(1 - β))) := by ring
            _ = ((2 : ℝ) ^ (1 - ε) * (2 : ℝ) ^ ((β - ε) * (j : ℝ))) *
                (d : ℝ) ^ (ε * (1 - ε) - (1 + ε) * (1 - β)) := by rw [h2split, hdsplit]
      _ ≤ (2 * ((2 : ℝ) ^ (-(ε / 2))) ^ j) * (d : ℝ) ^ (-(1 + 3 * ε ^ 2 / 4)) := by
          have h2_1 : (2 : ℝ) ^ (1 - ε) ≤ 2 := by
            calc (2 : ℝ) ^ (1 - ε) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 2 := Real.rpow_one 2
          have hβ_eps : β - ε ≤ -(ε / 2) := by
            have h1 : β * (4 * (1 + ε)) ≤ ε ^ 2 := (le_div_iff₀ (by linarith)).mp hβ
            nlinarith
          have h2_j : ((2 : ℝ) ^ (β - ε)) ^ j ≤ ((2 : ℝ) ^ (-(ε / 2))) ^ j :=
            pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ_eps) j
          have hd_exp : ε * (1 - ε) - (1 + ε) * (1 - β) ≤ -(1 + 3 * ε ^ 2 / 4) := by
            have h1 : β * (4 * (1 + ε)) ≤ ε ^ 2 := (le_div_iff₀ (by linarith)).mp hβ
            nlinarith
          have hd_le : (d : ℝ) ^ (ε * (1 - ε) - (1 + ε) * (1 - β)) ≤ (d : ℝ) ^ (-(1 + 3 * ε ^ 2 / 4)) :=
            Real.rpow_le_rpow_of_exponent_le hd_ge1 hd_exp
          exact mul_le_mul (mul_le_mul h2_1 h2_j (by positivity) (by norm_num)) hd_le (by positivity) (by positivity)
      _ = (2 * (d : ℝ) ^ (-(1 + 3 * ε ^ 2 / 4))) * ((2 : ℝ) ^ (-(ε / 2))) ^ j := by ring
  have hr0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(ε / 2)) := by positivity
  have hr1 : (2 : ℝ) ^ (-(ε / 2)) < 1 := by
    calc (2 : ℝ) ^ (-(ε / 2)) < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      _ = 1 := Real.rpow_zero 2
  calc ∑ q ∈ (Finset.Icc 3 N).filter (fun q => q.Prime ∧ orderOf (2 : ZMod q) = d ∧ B < q), (q : ℝ) ^ (-(1 - β))
      ≤ ∑ q ∈ (Finset.range (N + 1)).biUnion S, (q : ℝ) ^ (-(1 - β)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun q _ _ => Real.rpow_nonneg (Nat.cast_nonneg q) _)
    _ ≤ ∑ j ∈ Finset.range (N + 1), ∑ q ∈ S j, (q : ℝ) ^ (-(1 - β)) :=
        c55_sum_biUnion_le_nonneg (Finset.range (N + 1)) S (fun q => (q : ℝ) ^ (-(1 - β)))
          (fun q => Real.rpow_nonneg (Nat.cast_nonneg q) _)
    _ ≤ ∑ j ∈ Finset.range (N + 1), (2 * (d : ℝ) ^ (-(1 + 3 * ε ^ 2 / 4))) * ((2 : ℝ) ^ (-(ε / 2))) ^ j :=
        Finset.sum_le_sum (fun j _ => hshell j)
    _ = (2 * (d : ℝ) ^ (-(1 + 3 * ε ^ 2 / 4))) * ∑ j ∈ Finset.range (N + 1), ((2 : ℝ) ^ (-(ε / 2))) ^ j := by
        rw [← Finset.mul_sum]
    _ ≤ (2 * (d : ℝ) ^ (-(1 + 3 * ε ^ 2 / 4))) * (1 / (1 - (2 : ℝ) ^ (-(ε / 2)))) :=
        mul_le_mul_of_nonneg_left (c51_geom_sum_le hr0 hr1 (N + 1)) (by positivity)
    _ = (2 / (1 - (2 : ℝ) ^ (-(ε / 2)))) * (d : ℝ) ^ (-(1 + 3 * ε ^ 2 / 4)) := by ring

private lemma c56_beta_le_of_sqrt_ge {u κ ε : ℝ} (hε0 : 0 < ε) (hκ0 : 0 < κ)
    (hu : (8 * κ * (1 + ε) / ε ^ 2) ^ 2 ≤ u) :
    κ * Real.log u / u ≤ ε ^ 2 / (4 * (1 + ε)) := by
  have hA : 0 < 8 * κ * (1 + ε) / ε ^ 2 := by positivity
  have hu0 : 0 < u := lt_of_lt_of_le (sq_pos_of_pos hA) hu
  have hsq : 8 * κ * (1 + ε) / ε ^ 2 ≤ Real.sqrt u := Real.le_sqrt_of_sq_le hu
  have hmul : 8 * κ * (1 + ε) ≤ ε ^ 2 * Real.sqrt u := by
    have h := (div_le_iff₀ (sq_pos_of_pos hε0)).mp hsq
    linarith
  have hlog : Real.log u ≤ 2 * Real.sqrt u := by
    have h1 : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu0)
    have h2 : Real.log (Real.sqrt u) = Real.log u / 2 := Real.log_sqrt (le_of_lt hu0)
    linarith
  rw [div_le_div_iff₀ hu0 (by positivity)]
  have h3 : (κ * Real.log u) * (4 * (1 + ε)) ≤ 8 * κ * (1 + ε) * Real.sqrt u := by
    have hpos : 0 ≤ κ * (4 * (1 + ε)) := by positivity
    have h := mul_le_mul_of_nonneg_left hlog hpos
    linarith
  have h4 : 8 * κ * (1 + ε) * Real.sqrt u ≤ ε ^ 2 * (Real.sqrt u * Real.sqrt u) := by
    nlinarith [Real.sqrt_nonneg u]
  rw [Real.mul_self_sqrt (le_of_lt hu0)] at h4
  linarith

private lemma c56_P2_of_S2_bound {δ γ t₁ : ℝ} (hδ0 : 0 < δ) (hδγ : δ < γ) (hγ1 : γ < 1)
    (hS2 : ∀ t ≥ t₁, ∑ n ∈ (Finset.Icc 1 (Nat.floor t)).filter Odd,
        (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ) ≤
        t * (Real.exp (Real.log t * Real.log (Real.log (Real.log t)) / Real.log (Real.log t))) ^ (-γ)) :
    ∃ x0 : ℝ, ∀ x ≥ x0,
      (((Finset.Icc 2 (Nat.floor x)).filter
        (fun n => Odd n ∧ ¬ n.Prime ∧ 2 ^ (n - 1) ≡ 1 [MOD n])).card : ℝ) ≤
      x * (Real.exp (Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x))) ^ (-δ) := by
  set c : ℝ := (δ + γ) / 2
  have hc0 : 0 < c := by dsimp [c]; linarith
  have hc1 : c < 1 := by dsimp [c]; linarith
  have hδc : δ < c := by dsimp [c]; linarith
  set η : ℝ := min (1 / 4) ((γ - δ) / (4 * γ))
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hη1 : η < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hη_sq : c ≤ γ * (1 - η) ^ 2 := by
    have hη_le : η ≤ (γ - δ) / (4 * γ) := min_le_right _ _
    have h1 : 4 * γ * η ≤ γ - δ := by
      have := (le_div_iff₀ (by linarith : (0 : ℝ) < 4 * γ)).mp hη_le
      linarith
    have h2 : c ≤ γ * (1 - 2 * η) := by dsimp [c]; linarith
    nlinarith [sq_nonneg η]
  obtain ⟨x1, hx1⟩ := c53_Lx_pow_bounds hc0
  obtain ⟨x2, hx2⟩ := c52_L_shift_lower hη0 hη1 (show 0 < 3 * c by linarith)
  obtain ⟨x3, hx3⟩ := c47_log_absorb_into_L (C := 6) (δ := δ) (γ := c) (by norm_num) hδc
  refine ⟨max (max (max x1 x2) (max x3 (Real.exp (Real.exp 2)))) (max 4 (max t₁ 0 ^ 2)), fun x hx => ?_⟩
  have hx_x1 : x1 ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hx_x2 : x2 ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hx_x3 : x3 ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hx
  have hx_ee2 : Real.exp (Real.exp 2) ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hx
  have hx4 : 4 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxt1 : max t₁ 0 ^ 2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  set Lx : ℝ := Real.exp (Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x))
  set Y : ℝ := Lx ^ c
  have hLx_pos : 0 < Lx := Real.exp_pos _
  obtain ⟨hY2, hY3_le_sq⟩ := hx1 x hx_x1
  have hY1 : 1 < Y := by linarith
  have hY_pos : 0 < Y := by linarith
  have hY3_eq : Y ^ 3 = Lx ^ (3 * c) := by
    dsimp [Y]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hLx_pos)]; ring_nf
  have hY3_le_x : Y ^ 3 ≤ x := by
    rw [hY3_eq]
    have hsq_le : Real.sqrt x ≤ x := by
      have : Real.sqrt x ≤ Real.sqrt (x * x) := Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_mul_self (by linarith)] at this
    linarith
  have hx_div_Y3_ge_sq : Real.sqrt x ≤ x / Y ^ 3 := by
    rw [le_div_iff₀ (pow_pos hY_pos 3), hY3_eq]
    have h := mul_le_mul_of_nonneg_left hY3_le_sq (Real.sqrt_nonneg x)
    rwa [Real.mul_self_sqrt (by linarith)] at h
  have hx_div_Y3_ge_t1 : t₁ ≤ x / Y ^ 3 := by
    have h1 : max t₁ 0 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le hxt1
    linarith [le_max_left t₁ 0]
  have hLx_ge1 : 1 ≤ Lx := by
    by_contra hlt
    have hlt' : Lx < 1 := lt_of_not_ge hlt
    have : Lx ^ c ≤ 1 := Real.rpow_le_one (le_of_lt hLx_pos) (le_of_lt hlt') (le_of_lt hc0)
    linarith
  have hSup : sSup {r : ℝ | ∃ t : ℝ, x / Y ^ 3 ≤ t ∧ t ≤ x / Y ∧
      r = (∑ n ∈ (Finset.Icc 1 (Nat.floor t)).filter Odd,
            (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ)) / t} ≤ Lx ^ (-c) := by
    apply c53_sSup_div_le
    · exact div_le_div_of_nonneg_left (by linarith) hY_pos (by nlinarith [sq_nonneg Y])
    · intro t ht_lo ht_hi
      have ht_pos : 0 < t := lt_of_lt_of_le (Real.sqrt_pos.mpr (by linarith)) (le_trans hx_div_Y3_ge_sq ht_lo)
      have ht_t1 : t₁ ≤ t := le_trans hx_div_Y3_ge_t1 ht_lo
      have ht_shift : x * Lx ^ (-(3 * c)) ≤ t := by
        rwa [Real.rpow_neg (le_of_lt hLx_pos), ← div_eq_mul_inv, ← hY3_eq]
      have ht_le_x : t ≤ x := le_trans ht_hi (div_le_self (by linarith) (le_of_lt hY1))
      have hLt_ge : Lx ^ ((1 - η) ^ 2) ≤
          Real.exp (Real.log t * Real.log (Real.log (Real.log t)) / Real.log (Real.log t)) :=
        hx2 x hx_x2 t ht_shift ht_le_x
      have hS2_t : (∑ n ∈ (Finset.Icc 1 (Nat.floor t)).filter Odd,
          (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ)) / t ≤
          (Real.exp (Real.log t * Real.log (Real.log (Real.log t)) / Real.log (Real.log t))) ^ (-γ) := by
        rw [div_le_iff₀ ht_pos]; linarith [hS2 t ht_t1]
      have h1 : (Real.exp (Real.log t * Real.log (Real.log (Real.log t)) / Real.log (Real.log t))) ^ (-γ) ≤
          (Lx ^ ((1 - η) ^ 2)) ^ (-γ) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hLx_pos _) hLt_ge (by linarith)
      have h2 : (Lx ^ ((1 - η) ^ 2)) ^ (-γ) = Lx ^ (-(γ * (1 - η) ^ 2)) := by
        rw [← Real.rpow_mul (le_of_lt hLx_pos)]; ring_nf
      have h3 : Lx ^ (-(γ * (1 - η) ^ 2)) ≤ Lx ^ (-c) :=
        Real.rpow_le_rpow_of_exponent_le hLx_ge1 (by linarith)
      linarith
  have hT1 := pseudoprime_transfer_from_reciprocal_order x Y (by linarith) hY1 hY3_le_x
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2x_pos : 0 < Real.log (Real.log x) := by
    have : Real.exp 2 ≤ Real.log x := by
      have h := Real.log_le_log (Real.exp_pos _) hx_ee2
      rwa [Real.log_exp] at h
    have h2 : (2 : ℝ) ≤ Real.log (Real.log x) := by
      have h := Real.log_le_log (Real.exp_pos _) this
      rwa [Real.log_exp] at h
    linarith
  have hlogY : Real.log Y ≤ Real.log x := by
    dsimp [Y]
    rw [Real.log_rpow hLx_pos]
    dsimp [Lx]
    rw [Real.log_exp]
    have hratio : Real.log (Real.log (Real.log x)) / Real.log (Real.log x) ≤ 1 := by
      rw [div_le_one hlog2x_pos]
      linarith [Real.log_le_sub_one_of_pos hlog2x_pos]
    have : Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x) ≤ Real.log x := by
      rw [mul_div_assoc]
      nlinarith
    nlinarith
  have hinvY : x / Y = x * Lx ^ (-c) := by
    dsimp [Y]; rw [Real.rpow_neg (le_of_lt hLx_pos), div_eq_mul_inv]
  have habs := hx3 x hx_x3
  have hcomb : (3 + Real.log x) * (x / Y) + (1 + 2 * Real.log Y) * x * Lx ^ (-c) ≤
      x * (6 * (1 + Real.log x) * Lx ^ (-c)) := by
    rw [hinvY]
    have hLx_neg_pos : 0 ≤ Lx ^ (-c) := le_of_lt (Real.rpow_pos_of_pos hLx_pos _)
    have hcoef : (3 + Real.log x) + (1 + 2 * Real.log Y) ≤ 6 * (1 + Real.log x) := by linarith
    have hmul : ((3 + Real.log x) + (1 + 2 * Real.log Y)) * (x * Lx ^ (-c)) ≤
        (6 * (1 + Real.log x)) * (x * Lx ^ (-c)) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    calc (3 + Real.log x) * (x * Lx ^ (-c)) + (1 + 2 * Real.log Y) * x * Lx ^ (-c)
        = ((3 + Real.log x) + (1 + 2 * Real.log Y)) * (x * Lx ^ (-c)) := by ring
      _ ≤ (6 * (1 + Real.log x)) * (x * Lx ^ (-c)) := hmul
      _ = x * (6 * (1 + Real.log x) * Lx ^ (-c)) := by ring
  have hsup_mul : (1 + 2 * Real.log Y) * x *
      sSup {r : ℝ | ∃ t : ℝ, x / Y ^ 3 ≤ t ∧ t ≤ x / Y ∧
        r = (∑ n ∈ (Finset.Icc 1 (Nat.floor t)).filter Odd,
              (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ)) / t} ≤
      (1 + 2 * Real.log Y) * x * Lx ^ (-c) := by
    have h12Y : 0 ≤ (1 + 2 * Real.log Y) * x := by
      have : 0 ≤ Real.log Y := Real.log_nonneg (le_of_lt hY1)
      positivity
    exact mul_le_mul_of_nonneg_left hSup h12Y
  have hfinal : x * (6 * (1 + Real.log x) * Lx ^ (-c)) ≤ x * Lx ^ (-δ) :=
    mul_le_mul_of_nonneg_left habs (by linarith)
  have hT1' : (((Finset.Icc 2 (Nat.floor x)).filter
        (fun n => Odd n ∧ ¬ n.Prime ∧ 2 ^ (n - 1) ≡ 1 [MOD n])).card : ℝ) ≤
      (3 + Real.log x) * (x / Y) + (1 + 2 * Real.log Y) * x *
        sSup {r : ℝ | ∃ t : ℝ, x / Y ^ 3 ≤ t ∧ t ≤ x / Y ∧
          r = (∑ n ∈ (Finset.Icc 1 (Nat.floor t)).filter Odd,
                (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ)) / t} := hT1
  exact le_trans hT1' (le_trans (add_le_add le_rfl hsup_mul) (le_trans hcomb hfinal))

private lemma c60_head_fiber_sum {ε β : ℝ} {d N : ℕ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hd : 2 ≤ d) :
    ∑ p ∈ (Finset.Icc 3 N).filter (fun p => p.Prime ∧ orderOf (2 : ZMod p) = d ∧
          p ≤ Nat.floor ((d : ℝ) ^ (1 + ε) + 1)),
      (p : ℝ) ^ (-(1 - β)) ≤ (d : ℝ) ^ (-(1 - (1 + ε) * β)) / β := by
  set S := (Finset.Icc 3 N).filter (fun p => p.Prime ∧ orderOf (2 : ZMod p) = d ∧
    p ≤ Nat.floor ((d : ℝ) ^ (1 + ε) + 1))
  set K := Nat.floor ((d : ℝ) ^ ε)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hdvd : ∀ p ∈ S, d ∣ p - 1 := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hp
    have : Fact p.Prime := ⟨hp.2.1⟩
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      have := Nat.le_of_dvd (by omega) hdiv
      omega
    rw [← hp.2.2.1]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2)
  have hmap : ∀ p ∈ S, (p - 1) / d ∈ Finset.Icc 1 K := by
    intro p hp
    have hdiv := hdvd p hp
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hp
    have hmul : d * ((p - 1) / d) = p - 1 := Nat.mul_div_cancel' hdiv
    have hk_pos : 1 ≤ (p - 1) / d := by
      rcases Nat.eq_zero_or_pos ((p - 1) / d) with hze | hpos
      · rw [hze, mul_zero] at hmul; omega
      · exact hpos
    have hp_le : (p : ℝ) ≤ (d : ℝ) ^ (1 + ε) + 1 := by
      have h1 : (p : ℝ) ≤ (Nat.floor ((d : ℝ) ^ (1 + ε) + 1) : ℝ) := by exact_mod_cast hp.2.2.2
      exact h1.trans (Nat.floor_le (by positivity))
    have hdk_le : (d : ℝ) * (((p - 1) / d : ℕ) : ℝ) ≤ (d : ℝ) * (d : ℝ) ^ ε := by
      have h1 : (d : ℝ) * (((p - 1) / d : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hmul
      have h2 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      have h3 : (d : ℝ) ^ (1 + ε) = (d : ℝ) * (d : ℝ) ^ ε := by
        rw [Real.rpow_add hd_pos, Real.rpow_one]
      linarith
    exact Finset.mem_Icc.mpr ⟨hk_pos, Nat.le_floor (le_of_mul_le_mul_left hdk_le hd_pos)⟩
  have hinj : Set.InjOn (fun p => (p - 1) / d) (S : Set ℕ) := by
    intro p1 hp1 p2 hp2 heq
    have h1 := Nat.mul_div_cancel' (hdvd p1 hp1)
    have h2 := Nat.mul_div_cancel' (hdvd p2 hp2)
    have hp1' : 3 ≤ p1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).1
    have hp2' : 3 ≤ p2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).1
    dsimp only at heq
    rw [heq] at h1
    omega
  have hpt : ∀ p ∈ S, (p : ℝ) ^ (-(1 - β)) ≤ (d : ℝ) ^ (-(1 - β)) * (((p - 1) / d : ℕ) : ℝ) ^ (-(1 - β)) := by
    intro p hp
    have hmul : d * ((p - 1) / d) = p - 1 := Nat.mul_div_cancel' (hdvd p hp)
    have hk_pos : (0 : ℝ) < (((p - 1) / d : ℕ) : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (hmap p hp)).1
    have hdk_pos : (0 : ℝ) < (d : ℝ) * (((p - 1) / d : ℕ) : ℝ) := mul_pos hd_pos hk_pos
    have hdk_le_p : (d : ℝ) * (((p - 1) / d : ℕ) : ℝ) ≤ (p : ℝ) := by
      have : d * ((p - 1) / d) ≤ p := by omega
      exact_mod_cast this
    calc (p : ℝ) ^ (-(1 - β))
        ≤ ((d : ℝ) * (((p - 1) / d : ℕ) : ℝ)) ^ (-(1 - β)) :=
          Real.rpow_le_rpow_of_nonpos hdk_pos hdk_le_p (by linarith)
      _ = (d : ℝ) ^ (-(1 - β)) * (((p - 1) / d : ℕ) : ℝ) ^ (-(1 - β)) :=
          Real.mul_rpow hd_pos.le hk_pos.le
  have himg : ∑ k ∈ S.image (fun p => (p - 1) / d), (k : ℝ) ^ (-(1 - β)) =
      ∑ p ∈ S, (((p - 1) / d : ℕ) : ℝ) ^ (-(1 - β)) :=
    Finset.sum_image hinj
  have hsum1 : ∑ p ∈ S, (p : ℝ) ^ (-(1 - β)) ≤
      (d : ℝ) ^ (-(1 - β)) * ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-(1 - β)) := by
    calc ∑ p ∈ S, (p : ℝ) ^ (-(1 - β))
        ≤ ∑ p ∈ S, (d : ℝ) ^ (-(1 - β)) * (((p - 1) / d : ℕ) : ℝ) ^ (-(1 - β)) :=
          Finset.sum_le_sum hpt
      _ = (d : ℝ) ^ (-(1 - β)) * ∑ p ∈ S, (((p - 1) / d : ℕ) : ℝ) ^ (-(1 - β)) := by
          rw [← Finset.mul_sum]
      _ = (d : ℝ) ^ (-(1 - β)) * ∑ k ∈ S.image (fun p => (p - 1) / d), (k : ℝ) ^ (-(1 - β)) := by
          rw [← himg]
      _ ≤ (d : ℝ) ^ (-(1 - β)) * ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-(1 - β)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk
            rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
            exact hmap p hp
          · intro k _ _; positivity
  have hK_pow : (K : ℝ) ^ β ≤ (d : ℝ) ^ (ε * β) := by
    calc (K : ℝ) ^ β ≤ ((d : ℝ) ^ ε) ^ β :=
          Real.rpow_le_rpow (Nat.cast_nonneg K) (Nat.floor_le (by positivity)) hβ0.le
      _ = (d : ℝ) ^ (ε * β) := (Real.rpow_mul hd_pos.le ε β).symm
  calc ∑ p ∈ S, (p : ℝ) ^ (-(1 - β))
      ≤ (d : ℝ) ^ (-(1 - β)) * ((K : ℝ) ^ β / β) :=
        hsum1.trans (mul_le_mul_of_nonneg_left (c55_rpow_sum_le_div_beta hβ0 hβ1 K) (by positivity))
    _ ≤ (d : ℝ) ^ (-(1 - β)) * ((d : ℝ) ^ (ε * β) / β) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div_of_nonneg_right hK_pow hβ0.le
    _ = ((d : ℝ) ^ (-(1 - β)) * (d : ℝ) ^ (ε * β)) / β := by ring
    _ = (d : ℝ) ^ (-(1 - (1 + ε) * β)) / β := by
        rw [← Real.rpow_add hd_pos]
        congr 2; ring

private lemma c60_fiber_sum_of_HypKS {ε β : ℝ} {dKS d N : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hβ0 : 0 < β) (hβ : β ≤ ε ^ 2 / (4 * (1 + ε)))
    (hd : max dKS 2 ≤ d)
    (hKS : ∀ (d' : ℕ) (I : ℝ), dKS ≤ d' → (d' : ℝ) ^ ε ≤ I →
      (((Finset.Icc 3 (Nat.floor (I * d' + 1))).filter
        (fun q => q.Prime ∧ orderOf (2 : ZMod q) = d')).card : ℝ) ≤ I ^ (1 - ε)) :
    ∑ p ∈ (Finset.Icc 3 N).filter (fun p => p.Prime ∧ orderOf (2 : ZMod p) = d),
      (p : ℝ) ^ (-(1 - β)) ≤
      (d : ℝ) ^ (-(1 - (1 + ε) * β)) / β +
      (2 / (1 - (2 : ℝ) ^ (-(ε / 2)))) * (d : ℝ) ^ (-(1 + 3 * ε ^ 2 / 4)) := by
  have hd2 : 2 ≤ d := le_trans (le_max_right dKS 2) hd
  have hβ1 : β ≤ 1 := by
    have hnum : ε ^ 2 ≤ 4 * (1 + ε) := by nlinarith
    have hden : (0 : ℝ) < 4 * (1 + ε) := by linarith
    exact hβ.trans ((div_le_one hden).mpr hnum)
  set F := (Finset.Icc 3 N).filter (fun p => p.Prime ∧ orderOf (2 : ZMod p) = d)
  set T := Nat.floor ((d : ℝ) ^ (1 + ε) + 1)
  have hsplit : ∑ p ∈ F, (p : ℝ) ^ (-(1 - β)) =
      ∑ p ∈ F.filter (fun p => p ≤ T), (p : ℝ) ^ (-(1 - β)) +
      ∑ p ∈ F.filter (fun p => ¬ p ≤ T), (p : ℝ) ^ (-(1 - β)) :=
    (Finset.sum_filter_add_sum_filter_not F (fun p => p ≤ T) _).symm
  have hF_head : F.filter (fun p => p ≤ T) =
      (Finset.Icc 3 N).filter (fun p => p.Prime ∧ orderOf (2 : ZMod p) = d ∧ p ≤ T) := by
    ext p; simp only [F, Finset.mem_filter, and_assoc]
  have hF_tail : F.filter (fun p => ¬ p ≤ T) =
      (Finset.Icc 3 N).filter (fun p => p.Prime ∧ orderOf (2 : ZMod p) = d ∧ T < p) := by
    ext p; simp only [F, Finset.mem_filter, not_le, and_assoc]
  rw [hsplit, hF_head, hF_tail]
  exact add_le_add (c60_head_fiber_sum hβ0 hβ1 hd2)
    (c55_tail_fiber_sum_of_HypKS hε0 hε1 hβ0 hβ hd hKS)

private lemma c64_small_d_fiber_sum {β : ℝ} (hβ1 : β ≤ 1) (N D₀ : ℕ) :
    ∑ p ∈ (Finset.Icc 3 N).filter (fun p => p.Prime ∧ orderOf (2 : ZMod p) < D₀),
      (p : ℝ) ^ (-(1 - β)) ≤ (2 ^ D₀ : ℝ) := by
  set S := (Finset.Icc 3 N).filter (fun p => p.Prime ∧ orderOf (2 : ZMod p) < D₀)
  have hsub : S ⊆ Finset.Icc 1 (2 ^ D₀) := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    obtain ⟨⟨hp3, _⟩, hpP, hlt⟩ := hp
    have hdvd : p ∣ 2 ^ orderOf (2 : ZMod p) - 1 := c1_orderOf_two_prime_dvd_mersenne hpP hp3
    have hpos : 0 < 2 ^ orderOf (2 : ZMod p) - 1 := by
      have h1 : 1 ≤ orderOf (2 : ZMod p) :=
        (c44_orderOf_two_bounds (by omega) (hpP.odd_of_ne_two (by omega))).1
      have h2 : 2 ≤ 2 ^ orderOf (2 : ZMod p) :=
        le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h1)
      omega
    have hle1 : p ≤ 2 ^ orderOf (2 : ZMod p) - 1 := Nat.le_of_dvd hpos hdvd
    have hle2 : 2 ^ orderOf (2 : ZMod p) ≤ 2 ^ D₀ := Nat.pow_le_pow_right (by norm_num) (le_of_lt hlt)
    omega
  have hcard : S.card ≤ 2 ^ D₀ := by
    calc S.card ≤ (Finset.Icc 1 (2 ^ D₀)).card := Finset.card_le_card hsub
      _ = 2 ^ D₀ := by simp only [Nat.card_Icc, Nat.add_sub_cancel]
  calc ∑ p ∈ S, (p : ℝ) ^ (-(1 - β))
      ≤ ∑ _p ∈ S, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hp
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ p)) (by linarith)
    _ = (S.card : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (2 ^ D₀ : ℝ) := by exact_mod_cast hcard

private lemma c64_prime_sum_of_HypKS {ε : ℝ} {dKS : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hKS : ∀ (d : ℕ) (I : ℝ), dKS ≤ d → (d : ℝ) ^ ε ≤ I →
      (((Finset.Icc 3 (Nat.floor (I * d + 1))).filter
        (fun q => q.Prime ∧ orderOf (2 : ZMod q) = d)).card : ℝ) ≤ I ^ (1 - ε)) :
    ∃ C₀ > 0, ∀ (N m : ℕ) (β : ℝ), 1 ≤ m → 0 < β → β ≤ ε ^ 2 / (4 * (1 + ε)) →
      ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ Odd p ∧ orderOf (2 : ZMod p) ∣ m),
        (p : ℝ) ^ (-(1 - β)) ≤
      (∑ d ∈ m.divisors, (d : ℝ) ^ (-(1 - (1 + ε) * β))) / β + C₀ := by
  obtain ⟨C_a, hCa, hsum_a⟩ := c51_rpow_inv_sum_le (a := 3 * ε ^ 2 / 4) (by positivity)
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-(ε / 2)) := by
    have hlt : (2 : ℝ) ^ (-(ε / 2)) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    simpa only [Real.rpow_zero] using sub_pos.mpr hlt
  set D₀ := max dKS 2
  set K_tail : ℝ := 2 / (1 - (2 : ℝ) ^ (-(ε / 2)))
  refine ⟨(2 ^ D₀ : ℝ) + K_tail * C_a + 1, by positivity, ?_⟩
  intro N m β hm hβ0 hβ_cap
  have hβ1 : β ≤ 1 := by
    have h1 : ε ^ 2 ≤ 4 * (1 + ε) := by nlinarith
    exact le_trans hβ_cap ((div_le_one (by positivity)).mpr h1)
  have hsetup := c53_Nm_finset_setup N m D₀ hm
  dsimp only at hsetup
  obtain ⟨_, hP0_sub, hP_diff, hD_sub, _⟩ := hsetup
  set P := (Finset.Icc 1 N).filter (fun p => p.Prime ∧ Odd p ∧ orderOf (2 : ZMod p) ∣ m)
  set P₀ := P.filter (fun p => orderOf (2 : ZMod p) < D₀)
  set D := m.divisors.filter (fun d => D₀ ≤ d)
  set F : ℕ → Finset ℕ := fun d => P.filter (fun p => orderOf (2 : ZMod p) = d)
  have hf_nn : ∀ p : ℕ, 0 ≤ (p : ℝ) ^ (-(1 - β)) := fun p => Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hsplit : ∑ p ∈ P, (p : ℝ) ^ (-(1 - β)) =
      (∑ p ∈ P₀, (p : ℝ) ^ (-(1 - β))) + ∑ p ∈ P \ P₀, (p : ℝ) ^ (-(1 - β)) := by
    rw [← Finset.sum_sdiff hP0_sub, add_comm]
  have hsmall : ∑ p ∈ P₀, (p : ℝ) ^ (-(1 - β)) ≤ (2 ^ D₀ : ℝ) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => hf_nn p))
      (c64_small_d_fiber_sum hβ1 N D₀)
    intro p hp
    simp only [P₀, P, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    obtain ⟨⟨⟨_, hpN⟩, hpP, hpOdd, _⟩, hlt⟩ := hp
    have hp2 : 2 ≤ p := hpP.two_le
    have hne2 : p ≠ 2 := by intro h; subst h; exact (by decide : ¬ Odd 2) hpOdd
    exact ⟨⟨by omega, hpN⟩, hpP, hlt⟩
  have hlarge : ∑ p ∈ P \ P₀, (p : ℝ) ^ (-(1 - β)) ≤
      (∑ d ∈ m.divisors, (d : ℝ) ^ (-(1 - (1 + ε) * β))) / β + K_tail * C_a := by
    have h1 : ∑ p ∈ P \ P₀, (p : ℝ) ^ (-(1 - β)) ≤ ∑ d ∈ D, ∑ p ∈ F d, (p : ℝ) ^ (-(1 - β)) :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg hP_diff (fun p _ _ => hf_nn p))
        (c55_sum_biUnion_le_nonneg D F _ hf_nn)
    have h2 : ∑ d ∈ D, ∑ p ∈ F d, (p : ℝ) ^ (-(1 - β)) ≤
        ∑ d ∈ D, ((d : ℝ) ^ (-(1 - (1 + ε) * β)) / β + K_tail * (d : ℝ) ^ (-(1 + 3 * ε ^ 2 / 4))) := by
      apply Finset.sum_le_sum
      intro d hd
      have hd_ge : max dKS 2 ≤ d := (Finset.mem_filter.mp hd).2
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => hf_nn p))
        (c60_fiber_sum_of_HypKS (N := N) hε0 hε1 hβ0 hβ_cap hd_ge hKS)
      intro p hp
      simp only [F, P, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      obtain ⟨⟨⟨_, hpN⟩, hpP, hpOdd, _⟩, heq⟩ := hp
      have hp2 : 2 ≤ p := hpP.two_le
      have hne2 : p ≠ 2 := by intro h; subst h; exact (by decide : ¬ Odd 2) hpOdd
      exact ⟨⟨by omega, hpN⟩, hpP, heq⟩
    have h3 : ∑ d ∈ D, (d : ℝ) ^ (-(1 - (1 + ε) * β)) / β ≤
        (∑ d ∈ m.divisors, (d : ℝ) ^ (-(1 - (1 + ε) * β))) / β := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum_of_subset_of_nonneg hD_sub (fun d _ _ => Real.rpow_nonneg (Nat.cast_nonneg d) _))
        (le_of_lt hβ0)
    have h4 : ∑ d ∈ D, K_tail * (d : ℝ) ^ (-(1 + 3 * ε ^ 2 / 4)) ≤ K_tail * C_a := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum_a D) (by positivity)
    rw [Finset.sum_add_distrib] at h2
    linarith
  linarith

private lemma c68_slack_param_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    let γ₁ : ℝ := (1 - ε ^ 2 / 2) / (1 + ε)
    let κ : ℝ := (1 - ε ^ 2 / 4) / (1 + ε)
    1 - ε < γ₁ ∧ γ₁ < κ ∧ κ < 1 ∧ (1 + ε) * κ = 1 - ε ^ 2 / 4 ∧ 0 < κ := by
  have h1 : 0 < 1 + ε := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ h1]; nlinarith
  · exact div_lt_div_of_pos_right (by nlinarith) h1
  · rw [div_lt_one h1]; nlinarith
  · field_simp [ne_of_gt h1]
  · exact div_pos (by nlinarith) h1

private lemma c68_target_3_of_bridges_slack
    (hNm_slack : ∀ (ε : ℝ), 0 < ε → ε < 1 / 2 →
      (∃ dKS : ℕ, ∀ (d : ℕ) (I : ℝ), dKS ≤ d → (d : ℝ) ^ ε ≤ I →
        (((Finset.Icc 3 (Nat.floor (I * d + 1))).filter
          (fun q => q.Prime ∧ orderOf (2 : ZMod q) = d)).card : ℝ) ≤ I ^ (1 - ε)) →
      ∃ γ₁ : ℝ, 1 - ε < γ₁ ∧ γ₁ < 1 ∧ ∃ C > 0, ∃ x₁ : ℝ, ∀ x ≥ x₁,
        ∀ m ∈ Finset.Icc 1 (Nat.floor x),
          (((Finset.Icc 1 (Nat.floor x)).filter
            (fun n => Odd n ∧ orderOf (2 : ZMod n) ∣ m)).card : ℝ) ≤
          C * x * (Real.exp (Real.log x * Real.log (Real.log (Real.log x)) /
            Real.log (Real.log x))) ^ (-γ₁)) :
    ∀ (ε : ℝ), 0 < ε → ε < 1 / 2 →
      (∃ dKS : ℕ, ∀ (d : ℕ) (I : ℝ), dKS ≤ d → (d : ℝ) ^ ε ≤ I →
        (((Finset.Icc 3 (Nat.floor (I * d + 1))).filter
          (fun q => q.Prime ∧ orderOf (2 : ZMod q) = d)).card : ℝ) ≤ I ^ (1 - ε)) →
      ∃ x0 : ℝ, ∀ (x : ℝ), x0 ≤ x →
        let Lx : ℝ := Real.exp (Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x))
        let S2x : ℝ := ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter Odd, (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ)
        let P2x : ℕ := ((Finset.Icc 2 (Nat.floor x)).filter (fun n => Odd n ∧ ¬ n.Prime ∧ 2 ^ (n - 1) ≡ 1 [MOD n])).card
        S2x ≤ x * Lx ^ (-(1 - ε)) ∧ (P2x : ℝ) ≤ x * Lx ^ (-(1 - ε)) := by
  intro ε hε0 hε1 hKS
  rcases hNm_slack ε hε0 hε1 hKS with ⟨γ₁, hγ₁_lo, hγ₁_hi, C, hC, x₁, hNm⟩
  let γ₂ : ℝ := (1 - ε + γ₁) / 2
  have hδ0 : 0 < 1 - ε := by linarith
  have hδγ₂ : 1 - ε < γ₂ := by dsimp [γ₂]; linarith
  have hγ₂γ₁ : γ₂ < γ₁ := by dsimp [γ₂]; linarith
  have hγ₂1 : γ₂ < 1 := by dsimp [γ₂]; linarith
  obtain ⟨t₁, ht₁⟩ := c51_S2_of_Nm_bound hγ₂γ₁ hC hNm
  obtain ⟨xS, hxS⟩ := c51_S2_of_Nm_bound (lt_trans hδγ₂ hγ₂γ₁) hC hNm
  obtain ⟨xP, hxP⟩ := c56_P2_of_S2_bound hδ0 hδγ₂ hγ₂1 ht₁
  refine ⟨max xS xP, fun x hx => ?_⟩
  exact ⟨hxS x (le_trans (le_max_left _ _) hx), hxP x (le_trans (le_max_right _ _) hx)⟩

private lemma c71_two_le_rpow_ge_three {p β : ℝ} (hp : 3 ≤ p) (hβ3 : β ≤ 1 / 3) :
    (2 : ℝ) ≤ p ^ (1 - β) := by
  have h23 : (2 : ℝ) ≤ (3 : ℝ) ^ ((2 : ℝ) / 3) := by
    have hpow : (2 : ℝ) ^ (3 : ℕ) ≤ ((3 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast ((3 : ℝ) ^ ((2 : ℝ) / 3)) 3,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      have hexp : ((2 : ℝ) / 3) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (by positivity) hpow
  have h1 : (3 : ℝ) ^ ((2 : ℝ) / 3) ≤ (3 : ℝ) ^ (1 - β) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2 : (3 : ℝ) ^ (1 - β) ≤ p ^ (1 - β) :=
    Real.rpow_le_rpow (by norm_num) hp (by linarith)
  exact h23.trans (h1.trans h2)

private lemma c71_rankin_Nm_pointwise {x β C₀ ε : ℝ} {m : ℕ}
    (hx : 1 ≤ x) (hβ0 : 0 < β) (hβ3 : β ≤ 1 / 3)
    (hPsum : ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ Odd p ∧ orderOf (2 : ZMod p) ∣ m),
        (p : ℝ) ^ (-(1 - β)) ≤
      (∑ d ∈ m.divisors, (d : ℝ) ^ (-(1 - (1 + ε) * β))) / β + C₀) :
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun n => Odd n ∧ orderOf (2 : ZMod n) ∣ m)).card : ℝ) ≤
      Real.exp (2 * C₀) * (x * Real.exp (-(β * Real.log x) +
        (2 / β) * ∑ d ∈ m.divisors, (d : ℝ) ^ (-(1 - (1 + ε) * β)))) := by
  let S := (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Odd n ∧ orderOf (2 : ZMod n) ∣ m)
  let P := (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ Odd p ∧ orderOf (2 : ZMod p) ∣ m)
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hP_half : ∀ p ∈ P, (p : ℝ) ^ (-(1 - β)) ≤ 1 / 2 := by
    intro p hp
    have hpf := (Finset.mem_filter.mp hp).2
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have hp2 : 2 ≤ p := hpf.1.two_le
      have hpne2 : p ≠ 2 := by
        intro h2
        rcases hpf.2.1 with ⟨k, hk⟩
        omega
      have : 3 ≤ p := by omega
      exact_mod_cast this
    have hle : (2 : ℝ) ≤ (p : ℝ) ^ (1 - β) := c71_two_le_rpow_ge_three hp3 hβ3
    rw [Real.rpow_neg (by linarith), one_div]
    exact inv_anti₀ (by norm_num) hle
  have hS : ∀ n ∈ S, 1 ≤ n ∧ (n : ℝ) ≤ x ∧ ∀ q, q.Prime → q ∣ n → q ∈ P := by
    intro n hn
    have hnf := Finset.mem_filter.mp hn
    have hnI := Finset.mem_Icc.mp hnf.1
    refine ⟨hnI.1, le_trans (Nat.cast_le.mpr hnI.2) (Nat.floor_le (by linarith)), ?_⟩
    intro q hq hqn
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.one_le, le_trans (Nat.le_of_dvd (by omega) hqn) hnI.2⟩,
      hq, hnf.2.1.of_dvd_nat hqn, dvd_trans (c1_orderOf_two_dvd_of_dvd hqn) hnf.2.2⟩
  have hmain := c10_rankin_fiber_euler_bound S P P ∅ (fun _ => ∅) x β hx hβ0 (by linarith)
    hP_prime hP_half hS (by intro p hp; exact Finset.mem_union_left _ hp)
    (by intro d hd; simp at hd) (by intro d hd; simp at hd)
  simp only [Finset.sum_empty, mul_zero, add_zero] at hmain
  have hpow : x ^ (1 - β) = x * Real.exp (-(β * Real.log x)) := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < x)]
    calc Real.exp (Real.log x * (1 - β))
        = Real.exp (Real.log x + -(β * Real.log x)) := by ring_nf
      _ = Real.exp (Real.log x) * Real.exp (-(β * Real.log x)) := Real.exp_add _ _
      _ = x * Real.exp (-(β * Real.log x)) := by rw [Real.exp_log (by linarith)]
  rw [hpow] at hmain
  have hexp : Real.exp (2 * ∑ p ∈ P, (p : ℝ) ^ (-(1 - β))) ≤
      Real.exp (2 * ((∑ d ∈ m.divisors, (d : ℝ) ^ (-(1 - (1 + ε) * β))) / β + C₀)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hrew : Real.exp (-(β * Real.log x)) *
      Real.exp (2 * ((∑ d ∈ m.divisors, (d : ℝ) ^ (-(1 - (1 + ε) * β))) / β + C₀)) =
      Real.exp (2 * C₀) * Real.exp (-(β * Real.log x) +
        (2 / β) * ∑ d ∈ m.divisors, (d : ℝ) ^ (-(1 - (1 + ε) * β))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  calc (S.card : ℝ)
      ≤ (x * Real.exp (-(β * Real.log x))) * Real.exp (2 * ∑ p ∈ P, (p : ℝ) ^ (-(1 - β))) := hmain
    _ ≤ (x * Real.exp (-(β * Real.log x))) *
        Real.exp (2 * ((∑ d ∈ m.divisors, (d : ℝ) ^ (-(1 - (1 + ε) * β))) / β + C₀)) := by
          gcongr
    _ = x * (Real.exp (-(β * Real.log x)) *
        Real.exp (2 * ((∑ d ∈ m.divisors, (d : ℝ) ^ (-(1 - (1 + ε) * β))) / β + C₀))) := by ring
    _ = x * (Real.exp (2 * C₀) * Real.exp (-(β * Real.log x) +
        (2 / β) * ∑ d ∈ m.divisors, (d : ℝ) ^ (-(1 - (1 + ε) * β)))) := by rw [hrew]
    _ = Real.exp (2 * C₀) * (x * Real.exp (-(β * Real.log x) +
        (2 / β) * ∑ d ∈ m.divisors, (d : ℝ) ^ (-(1 - (1 + ε) * β)))) := by ring

private lemma c73_rankin_slack_budget {ε κ γ₁ x : ℝ} {m : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hγ0 : 0 < γ₁) (hγκ : γ₁ < κ) (hκ0 : 0 < κ)
    (hθ_eq : (1 + ε) * κ = 1 - ε ^ 2 / 4)
    (hx : 1 < x) (hm1 : 1 ≤ m) (hmx : (m : ℝ) ≤ x)
    (hu_ge : 36 ≤ Real.log (Real.log x))
    (hη_pow : 100 + 32 / ((1 - (1 - ε ^ 2 / 4)) / 2) ≤
      (Real.log (Real.log x)) ^ ((1 - (1 - ε ^ 2 / 4)) / 2))
    (hlogx : (1024 * 1 / (κ * (κ - γ₁))) ^ 4 ≤ Real.log x) :
    let β : ℝ := κ * Real.log (Real.log (Real.log x)) / Real.log (Real.log x)
    x * Real.exp (-(β * Real.log x) +
      (2 / β) * ∑ d ∈ m.divisors, (d : ℝ) ^ (-(1 - (1 + ε) * β))) ≤
    x * (Real.exp (Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x))) ^ (-γ₁) := by
  dsimp only
  set u : ℝ := Real.log (Real.log x)
  set θ : ℝ := 1 - ε ^ 2 / 4
  set β : ℝ := κ * Real.log u / u
  have hu_pos : 0 < u := by linarith
  have hlu_pos : 0 < Real.log u := Real.log_pos (by linarith)
  have hβ_pos : 0 < β := div_pos (mul_pos hκ0 hlu_pos) hu_pos
  have hθ0 : 0 < θ := by dsimp only [θ]; nlinarith
  have hθ1 : θ < 1 := by dsimp only [θ]; nlinarith
  have hσ : 1 - (1 - (1 + ε) * β) = θ * Real.log u / u := by
    have h1 : 1 - (1 - (1 + ε) * β) = ((1 + ε) * κ) * Real.log u / u := by
      dsimp only [β]; ring
    rw [h1, hθ_eq]
  have hdiv := c14_divisor_sum_le_four_sqrt_log m x (1 - (1 + ε) * β) θ hm1 hmx hθ0 hθ1 hu_ge hη_pow hσ
  have hE_le1 : (2 / β) * ∑ d ∈ m.divisors, (d : ℝ) ^ (-(1 - (1 + ε) * β)) ≤
      (8 * 1 / β) * Real.sqrt (Real.log x) := by
    calc (2 / β) * ∑ d ∈ m.divisors, (d : ℝ) ^ (-(1 - (1 + ε) * β))
        ≤ (2 / β) * (4 * Real.sqrt (Real.log x)) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = (8 * 1 / β) * Real.sqrt (Real.log x) := by ring
  have hE0 : (0 : ℝ) ≤ ((κ - γ₁) / 2) * (Real.log u / u) * Real.log x := by
    have hlogx_pos : 0 < Real.log x := Real.log_pos hx
    have hκγ : 0 < κ - γ₁ := by linarith
    positivity
  have hbud := c15_rankin_error_budget x 1 κ γ₁ 0 hx hu_ge le_rfl hγ0 hγκ hE0 hlogx
  have hE_le : (2 / β) * ∑ d ∈ m.divisors, (d : ℝ) ^ (-(1 - (1 + ε) * β)) ≤
      (β - γ₁ * Real.log u / u) * Real.log x := by
    have hbud' : (8 * 1 / β) * Real.sqrt (Real.log x) ≤
        (β - γ₁ * Real.log u / u) * Real.log x := by
      simpa only [zero_add] using hbud
    exact le_trans hE_le1 hbud'
  exact c14_exp_le_L_rpow_neg x β γ₁ _ hx hu_pos hE_le

private lemma c73_Nm_slack_of_HypKS :
    ∀ (ε : ℝ), 0 < ε → ε < 1 / 2 →
      (∃ dKS : ℕ, ∀ (d : ℕ) (I : ℝ), dKS ≤ d → (d : ℝ) ^ ε ≤ I →
        (((Finset.Icc 3 (Nat.floor (I * d + 1))).filter
          (fun q => q.Prime ∧ orderOf (2 : ZMod q) = d)).card : ℝ) ≤ I ^ (1 - ε)) →
      ∃ γ₁ : ℝ, 1 - ε < γ₁ ∧ γ₁ < 1 ∧ ∃ C > 0, ∃ x₁ : ℝ, ∀ x ≥ x₁,
        ∀ m ∈ Finset.Icc 1 (Nat.floor x),
          (((Finset.Icc 1 (Nat.floor x)).filter
            (fun n => Odd n ∧ orderOf (2 : ZMod n) ∣ m)).card : ℝ) ≤
          C * x * (Real.exp (Real.log x * Real.log (Real.log (Real.log x)) /
            Real.log (Real.log x))) ^ (-γ₁) := by
  intro ε hε0 hε1 ⟨dKS, hKS⟩
  have hpar := c68_slack_param_bounds hε0 hε1
  dsimp only at hpar
  rcases hpar with ⟨hγ_gt, hγκ, hκ_lt, hθ_eq, hκ0⟩
  set γ₁ : ℝ := (1 - ε ^ 2 / 2) / (1 + ε)
  set κ : ℝ := (1 - ε ^ 2 / 4) / (1 + ε)
  have hγ_lt1 : γ₁ < 1 := lt_trans hγκ hκ_lt
  have hγ0 : 0 < γ₁ := by linarith
  obtain ⟨C₀, hC₀, hPsum_all⟩ := c64_prime_sum_of_HypKS hε0 (by linarith) hKS
  set η : ℝ := (1 - (1 - ε ^ 2 / 4)) / 2
  have hη_pos : 0 < η := by dsimp only [η]; nlinarith
  set A : ℝ := 100 + 32 / η
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  set U : ℝ := max 36 (max ((8 * κ * (1 + ε) / ε ^ 2) ^ 2)
    (max (A ^ (1 / η)) ((1024 * 1 / (κ * (κ - γ₁))) ^ 4)))
  refine ⟨γ₁, hγ_gt, hγ_lt1, Real.exp (2 * C₀), Real.exp_pos _, Real.exp (Real.exp U), ?_⟩
  intro x hx m hm
  have hU36 : 36 ≤ U := le_max_left _ _
  have hlogx_ge_expU : Real.exp U ≤ Real.log x := by
    have h1 : Real.log (Real.exp (Real.exp U)) ≤ Real.log x :=
      Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at h1
  have hu_ge_U : U ≤ Real.log (Real.log x) := by
    have h1 : Real.log (Real.exp U) ≤ Real.log (Real.log x) :=
      Real.log_le_log (Real.exp_pos _) hlogx_ge_expU
    rwa [Real.log_exp] at h1
  have hu_ge : 36 ≤ Real.log (Real.log x) := le_trans hU36 hu_ge_U
  have hx1 : 1 < x := by
    have h1 : (1 : ℝ) < Real.exp (Real.exp U) := Real.one_lt_exp_iff.mpr (Real.exp_pos U)
    linarith
  have hlogx_ge_U : U ≤ Real.log x := le_trans (by linarith [Real.add_one_le_exp U]) hlogx_ge_expU
  have hlogx_bud : (1024 * 1 / (κ * (κ - γ₁))) ^ 4 ≤ Real.log x :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlogx_ge_U
  have hu_beta : (8 * κ * (1 + ε) / ε ^ 2) ^ 2 ≤ Real.log (Real.log x) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hu_ge_U
  have hu_A : A ^ (1 / η) ≤ Real.log (Real.log x) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hu_ge_U
  have hη_pow : A ≤ (Real.log (Real.log x)) ^ η := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hA_pos.le _) hu_A hη_pos.le
    rw [← Real.rpow_mul hA_pos.le, one_div_mul_cancel hη_pos.ne', Real.rpow_one] at h1
    exact h1
  set β : ℝ := κ * Real.log (Real.log (Real.log x)) / Real.log (Real.log x)
  have hβ0 : 0 < β := div_pos (mul_pos hκ0 (Real.log_pos (by linarith))) (by linarith)
  have hβ_eps : β ≤ ε ^ 2 / (4 * (1 + ε)) := c56_beta_le_of_sqrt_ge hε0 hκ0 hu_beta
  have hβ3 : β ≤ 1 / 3 := by
    have h1 : ε ^ 2 / (4 * (1 + ε)) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    exact le_trans hβ_eps h1
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hmx : (m : ℝ) ≤ x := le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2) (Nat.floor_le (by linarith))
  have hPsum := hPsum_all (Nat.floor x) m β hm1 hβ0 hβ_eps
  have hpt := c71_rankin_Nm_pointwise (le_of_lt hx1) hβ0 hβ3 hPsum
  have hbud := c73_rankin_slack_budget hε0 hε1 hγ0 hγκ hκ0 hθ_eq hx1 hm1 hmx hu_ge hη_pow hlogx_bud
  have hmul := mul_le_mul_of_nonneg_left hbud (Real.exp_pos (2 * C₀)).le
  calc (((Finset.Icc 1 (Nat.floor x)).filter (fun n => Odd n ∧ orderOf (2 : ZMod n) ∣ m)).card : ℝ)
      ≤ Real.exp (2 * C₀) * (x * Real.exp (-(β * Real.log x) +
          (2 / β) * ∑ d ∈ m.divisors, (d : ℝ) ^ (-(1 - (1 + ε) * β)))) := hpt
    _ ≤ Real.exp (2 * C₀) * (x * (Real.exp (Real.log x * Real.log (Real.log (Real.log x)) /
          Real.log (Real.log x))) ^ (-γ₁)) := hmul
    _ = Real.exp (2 * C₀) * x * (Real.exp (Real.log x * Real.log (Real.log (Real.log x)) /
          Real.log (Real.log x))) ^ (-γ₁) := by ring

private lemma c73_target_3_KS :
    ∀ (ε : ℝ), 0 < ε → ε < 1 / 2 →
      (∃ dKS : ℕ, ∀ (d : ℕ) (I : ℝ), dKS ≤ d → (d : ℝ) ^ ε ≤ I →
        (((Finset.Icc 3 (Nat.floor (I * d + 1))).filter
          (fun q => q.Prime ∧ orderOf (2 : ZMod q) = d)).card : ℝ) ≤ I ^ (1 - ε)) →
      ∃ x0 : ℝ, ∀ (x : ℝ), x0 ≤ x →
        let Lx : ℝ := Real.exp (Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x))
        let S2x : ℝ := ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter Odd, (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ)
        let P2x : ℕ := ((Finset.Icc 2 (Nat.floor x)).filter (fun n => Odd n ∧ ¬ n.Prime ∧ 2 ^ (n - 1) ≡ 1 [MOD n])).card
        S2x ≤ x * Lx ^ (-(1 - ε)) ∧ (P2x : ℝ) ≤ x * Lx ^ (-(1 - ε)) :=
  c68_target_3_of_bridges_slack c73_Nm_slack_of_HypKS

private lemma c74_verified_target_2 :
    ∀ (x : ℝ), 2 ≤ x →
      (∑ p ∈ (Finset.Icc 3 (Nat.floor x)).filter Nat.Prime,
        (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ)) < 5 * Real.sqrt x / Real.log x :=
  c10_F2_lt_five_sqrt_div_log

private lemma c74_verified_target_3 :
    ∀ (ε : ℝ), 0 < ε → ε < 1 / 2 →
      (∃ dKS : ℕ, ∀ (d : ℕ) (I : ℝ), dKS ≤ d → (d : ℝ) ^ ε ≤ I →
        (((Finset.Icc 3 (Nat.floor (I * d + 1))).filter
          (fun q => q.Prime ∧ orderOf (2 : ZMod q) = d)).card : ℝ) ≤ I ^ (1 - ε)) →
      ∃ x0 : ℝ, ∀ (x : ℝ), x0 ≤ x →
        let Lx : ℝ := Real.exp (Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x))
        let S2x : ℝ := ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter Odd, (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ)
        let P2x : ℕ := ((Finset.Icc 2 (Nat.floor x)).filter (fun n => Odd n ∧ ¬ n.Prime ∧ 2 ^ (n - 1) ≡ 1 [MOD n])).card
        S2x ≤ x * Lx ^ (-(1 - ε)) ∧ (P2x : ℝ) ≤ x * Lx ^ (-(1 - ε)) :=
  c73_target_3_KS

private lemma c74_verified_target_4 :
    (∀ (δ : ℝ), 0 < δ → δ < 1 / 4 → ∀ (η : ℝ), 0 < η → ∃ X0 : ℝ, ∀ (X : ℝ), X0 ≤ X →
        (((Finset.Ioc (Nat.floor (2 * X)) (Nat.floor (5 * X))).filter
          (fun p => p.Prime ∧ ∀ q ∈ (p - 1).primeFactors, q ≤ Nat.floor (X ^ δ))).card : ℝ) ≥ X ^ (1 - η)) →
      ∀ (ε : ℝ), 0 < ε → ∃ x0 : ℝ, ∀ (x : ℝ), x0 ≤ x →
        x ^ (1 - ε) ≤ ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter Odd, (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ) :=
  c41_target_4_SP

theorem prime_reciprocal_order_sum_lt_five_sqrt_div_log :
    ∀ (x : ℝ), 2 ≤ x →
      (∑ p ∈ (Finset.Icc 3 (Nat.floor x)).filter Nat.Prime,
        (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ)) < 5 * Real.sqrt x / Real.log x :=
  c74_verified_target_2

theorem reciprocal_order_and_pseudoprime_upper_of_KS :
    ∀ (ε : ℝ), 0 < ε → ε < 1 / 2 →
      (∃ dKS : ℕ, ∀ (d : ℕ) (I : ℝ), dKS ≤ d → (d : ℝ) ^ ε ≤ I →
        (((Finset.Icc 3 (Nat.floor (I * d + 1))).filter
          (fun q => q.Prime ∧ orderOf (2 : ZMod q) = d)).card : ℝ) ≤ I ^ (1 - ε)) →
      ∃ x0 : ℝ, ∀ (x : ℝ), x0 ≤ x →
        let Lx : ℝ := Real.exp (Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x))
        let S2x : ℝ := ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter Odd, (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ)
        let P2x : ℕ := ((Finset.Icc 2 (Nat.floor x)).filter (fun n => Odd n ∧ ¬ n.Prime ∧ 2 ^ (n - 1) ≡ 1 [MOD n])).card
        S2x ≤ x * Lx ^ (-(1 - ε)) ∧ (P2x : ℝ) ≤ x * Lx ^ (-(1 - ε)) :=
  c74_verified_target_3

theorem reciprocal_order_sum_lower_of_SP :
    (∀ (δ : ℝ), 0 < δ → δ < 1 / 4 → ∀ (η : ℝ), 0 < η → ∃ X0 : ℝ, ∀ (X : ℝ), X0 ≤ X →
        (((Finset.Ioc (Nat.floor (2 * X)) (Nat.floor (5 * X))).filter
          (fun p => p.Prime ∧ ∀ q ∈ (p - 1).primeFactors, q ≤ Nat.floor (X ^ δ))).card : ℝ) ≥ X ^ (1 - η)) →
      ∀ (ε : ℝ), 0 < ε → ∃ x0 : ℝ, ∀ (x : ℝ), x0 ≤ x →
        x ^ (1 - ε) ≤ ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter Odd, (1 : ℝ) / (orderOf (2 : ZMod n) : ℝ) :=
  c74_verified_target_4

private lemma c76_korselt_carmichael {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hcard : 2 ≤ S.card)
    (hkorselt : ∀ p ∈ S, p - 1 ∣ (∏ q ∈ S, q) - 1) :
    let n := ∏ q ∈ S, q
    ¬ n.Prime ∧ ∀ a ∈ Finset.Icc 1 n, Nat.Coprime a n → a ^ (n - 1) ≡ 1 [MOD n] := by
  intro n
  constructor
  · intro hn_prime
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hpdvd : p ∣ n := Finset.dvd_prod_of_mem _ hp
    have hpeq : p = n := (Nat.prime_dvd_prime_iff_eq (hS p hp) hn_prime).mp hpdvd
    have hmul : n = p * ∏ r ∈ S.erase p, r := (Finset.mul_prod_erase S id hp).symm
    have hqmem : q ∈ S.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
    have hqdvd : q ∣ ∏ r ∈ S.erase p, r := Finset.dvd_prod_of_mem _ hqmem
    have hrem_pos : 0 < ∏ r ∈ S.erase p, r :=
      Finset.prod_pos (fun r hr => (hS r (Finset.mem_of_mem_erase hr)).pos)
    have hrem_ge2 : 2 ≤ ∏ r ∈ S.erase p, r :=
      le_trans (hS q hq).two_le (Nat.le_of_dvd hrem_pos hqdvd)
    have hp_pos : 0 < p := (hS p hp).pos
    nlinarith
  · intro a ha hcop
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hpow1 : 1 ≤ a ^ (n - 1) := Nat.one_le_pow _ _ ha1
    have hdvd_all : ∀ p ∈ S, p ∣ a ^ (n - 1) - 1 := by
      intro p hp
      have hcop_p : Nat.Coprime a p := hcop.coprime_dvd_right (Finset.dvd_prod_of_mem _ hp)
      have hflt : a ^ (p - 1) ≡ 1 [MOD p] := by
        simpa [Nat.totient_prime (hS p hp)] using Nat.ModEq.pow_totient hcop_p
      obtain ⟨k, hk⟩ := hkorselt p hp
      have hmod : a ^ (n - 1) ≡ 1 [MOD p] := by
        rw [hk, pow_mul]
        simpa [one_pow] using hflt.pow k
      exact (Nat.modEq_iff_dvd' hpow1).mp hmod.symm
    have hndvd : ∀ T : Finset ℕ, T ⊆ S → (∏ q ∈ T, q) ∣ a ^ (n - 1) - 1 := by
      intro T
      classical
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | @insert p T hpT ih =>
        intro hTS
        rw [Finset.prod_insert hpT]
        have hpS : p ∈ S := hTS (Finset.mem_insert_self p T)
        have hTsub : T ⊆ S := fun q hq => hTS (Finset.mem_insert_of_mem hq)
        have hcop_pT : Nat.Coprime p (∏ q ∈ T, q) := by
          refine Nat.Coprime.prod_right (fun q hq => ?_)
          exact (Nat.coprime_primes (hS p hpS) (hS q (hTsub hq))).mpr (fun h => hpT (h ▸ hq))
        exact hcop_pT.mul_dvd_of_dvd_of_dvd (hdvd_all p hpS) (ih hTsub)
    exact ((Nat.modEq_iff_dvd' hpow1).mpr (hndvd S Finset.Subset.rfl)).symm

private lemma c76_prod_congr_one_mod_kM_carmichael {k M : ℕ} {S : Finset ℕ}
    (hcop : Nat.Coprime k M) (hS : ∀ p ∈ S, p.Prime) (hcard : 2 ≤ S.card)
    (hform : ∀ p ∈ S, ∃ d, d ∣ M ∧ p = d * k + 1)
    (hmodM : (∏ p ∈ S, p) ≡ 1 [MOD M]) :
    let n := ∏ p ∈ S, p
    2 ≤ n ∧ ¬ n.Prime ∧ ∀ a ∈ Finset.Icc 1 n, Nat.Coprime a n → a ^ (n - 1) ≡ 1 [MOD n] := by
  intro n
  have hn_pos : 0 < n := Finset.prod_pos (fun p hp => (hS p hp).pos)
  have hn_ge2 : 2 ≤ n := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact le_trans (hS p hp).two_le (Nat.le_of_dvd hn_pos (Finset.dvd_prod_of_mem _ hp))
  have hmodk : n ≡ 1 [MOD k] := by
    have h1 : ∀ p ∈ S, p ≡ 1 [MOD k] := by
      intro p hp
      obtain ⟨d, _, rfl⟩ := hform p hp
      simp [Nat.ModEq, Nat.add_mod, Nat.mul_mod_left]
    have hprod : ∀ T : Finset ℕ, T ⊆ S → (∏ p ∈ T, p) ≡ 1 [MOD k] := by
      intro T
      classical
      induction T using Finset.induction_on with
      | empty => intro _; simp [Nat.ModEq]
      | @insert p T hpT ih =>
        intro hTS
        rw [Finset.prod_insert hpT]
        have hpS : p ∈ S := hTS (Finset.mem_insert_self p T)
        have hTsub : T ⊆ S := fun q hq => hTS (Finset.mem_insert_of_mem hq)
        simpa using (h1 p hpS).mul (ih hTsub)
    exact hprod S Finset.Subset.rfl
  have hk_dvd : k ∣ n - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hmodk.symm
  have hM_dvd : M ∣ n - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hmodM.symm
  have hkM_dvd : k * M ∣ n - 1 := hcop.mul_dvd_of_dvd_of_dvd hk_dvd hM_dvd
  have hkorselt : ∀ p ∈ S, p - 1 ∣ n - 1 := by
    intro p hp
    obtain ⟨d, hdM, rfl⟩ := hform p hp
    have hdvd_kM : d * k ∣ k * M := by
      rw [mul_comm k M]
      exact mul_dvd_mul_right hdM k
    simpa [Nat.add_sub_cancel] using dvd_trans hdvd_kM hkM_dvd
  exact ⟨hn_ge2, c76_korselt_carmichael hS hcard hkorselt⟩

private lemma c77_agp_subsequence_count {ι G : Type*} [DecidableEq ι] [DecidableEq G] [CommGroup G]
    {A : Finset ι} {f : ι → G} {n t : ℕ}
    (hnt : n + 2 ≤ t)
    (hdav : ∀ B ⊆ A, n < B.card → ∃ T ⊆ B, T.Nonempty ∧ ∏ i ∈ T, f i = 1) :
    Nat.choose A.card t ≤
      (A.powerset.filter (fun T => 2 ≤ T.card ∧ T.card ≤ t ∧ ∏ i ∈ T, f i = 1)).card
        * Nat.choose A.card n := by
  classical
  let S := A.powerset.filter (fun T => 2 ≤ T.card ∧ T.card ≤ t ∧ ∏ i ∈ T, f i = 1)
  let S' := S.filter (fun T => t - n ≤ T.card)
  have hcover : A.powersetCard t ⊆ S'.biUnion (fun T => (A.powersetCard t).filter (fun B => T ⊆ B)) := by
    intro B hB
    rw [Finset.mem_powersetCard] at hB
    let C := B.powerset.filter (fun T => ∏ i ∈ T, f i = 1)
    have hCne : C.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset B, Finset.prod_empty⟩⟩
    obtain ⟨T, hTC, hTmax⟩ := Finset.exists_max_image C Finset.card hCne
    rw [Finset.mem_filter, Finset.mem_powerset] at hTC
    have hsdiff_le : (B \ T).card ≤ n := by
      by_contra hgt
      have hgt' : n < (B \ T).card := by omega
      obtain ⟨U, hUsub, hUne, hUprod⟩ := hdav (B \ T) (Finset.sdiff_subset.trans hB.1) hgt'
      have hdisj : Disjoint T U := Finset.disjoint_sdiff.mono_right hUsub
      have hTU_mem : T ∪ U ∈ C := by
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.union_subset hTC.1 (hUsub.trans Finset.sdiff_subset),
          by rw [Finset.prod_union hdisj, hTC.2, hUprod, mul_one]⟩
      have hle := hTmax (T ∪ U) hTU_mem
      rw [Finset.card_union_of_disjoint hdisj] at hle
      have hUpos : 0 < U.card := hUne.card_pos
      omega
    have hcard_eq := Finset.card_sdiff_add_card_eq_card hTC.1
    have hT_S' : T ∈ S' := by
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨⟨hTC.1.trans hB.1, by omega, by omega, hTC.2⟩, by omega⟩
    exact Finset.mem_biUnion.mpr ⟨T, hT_S',
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr hB, hTC.1⟩⟩
  have hchoose_step : ∀ d a b : ℕ, Nat.choose a b ≤ Nat.choose (a + d) (b + d) := by
    intro d
    induction d with
    | zero => intro a b; simp only [add_zero, le_refl]
    | succ d ih =>
      intro a b
      calc Nat.choose a b ≤ Nat.choose (a + d) (b + d) := ih a b
        _ ≤ Nat.choose (a + d) (b + d) + Nat.choose (a + d) (b + d + 1) := Nat.le_add_right _ _
        _ = Nat.choose (a + (d + 1)) (b + (d + 1)) := by
            rw [← add_assoc, ← add_assoc, Nat.choose_succ_succ]
  have hfiber : ∀ T ∈ S', ((A.powersetCard t).filter (fun B => T ⊆ B)).card ≤ Nat.choose A.card n := by
    intro T hT
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset] at hT
    have hmaps : ∀ B ∈ (A.powersetCard t).filter (fun B => T ⊆ B), B \ T ∈ (A \ T).powersetCard (t - T.card) := by
      intro B hB
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hB
      rw [Finset.mem_powersetCard]
      have hcard_B := Finset.card_sdiff_add_card_eq_card hB.2
      exact ⟨Finset.sdiff_subset_sdiff hB.1.1 (Finset.Subset.refl T), by omega⟩
    have hinj : Set.InjOn (fun B => B \ T) (((A.powersetCard t).filter (fun B => T ⊆ B)) : Set (Finset ι)) := by
      intro B₁ hB₁ B₂ hB₂ hEq
      dsimp only at hEq
      rw [Finset.mem_coe, Finset.mem_filter] at hB₁ hB₂
      calc B₁ = B₁ \ T ∪ T := (Finset.sdiff_union_of_subset hB₁.2).symm
        _ = B₂ \ T ∪ T := by rw [hEq]
        _ = B₂ := Finset.sdiff_union_of_subset hB₂.2
    have hle1 : ((A.powersetCard t).filter (fun B => T ⊆ B)).card ≤ Nat.choose (A \ T).card (t - T.card) := by
      rw [← Finset.card_powersetCard]
      exact Finset.card_le_card_of_injOn (fun B => B \ T) hmaps hinj
    have hcard_A := Finset.card_sdiff_add_card_eq_card hT.1.1
    have hle2 := hchoose_step (n - (t - T.card)) (A \ T).card (t - T.card)
    have hbn : (t - T.card) + (n - (t - T.card)) = n := by omega
    have han : (A \ T).card + (n - (t - T.card)) ≤ A.card := by omega
    rw [hbn] at hle2
    exact le_trans hle1 (le_trans hle2 (Nat.choose_le_choose n han))
  calc Nat.choose A.card t = (A.powersetCard t).card := (Finset.card_powersetCard t A).symm
    _ ≤ (S'.biUnion (fun T => (A.powersetCard t).filter (fun B => T ⊆ B))).card := Finset.card_le_card hcover
    _ ≤ ∑ T ∈ S', ((A.powersetCard t).filter (fun B => T ⊆ B)).card := Finset.card_biUnion_le
    _ ≤ ∑ _T ∈ S', Nat.choose A.card n := Finset.sum_le_sum hfiber
    _ = S'.card * Nat.choose A.card n := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ S.card * Nat.choose A.card n := Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ S))

private lemma c77_davenport_prod_mul {ι : Type*} [DecidableEq ι]
    (R : Finset ℕ) (G : ℕ → Type*) [∀ r, AddCommGroup (G r)] (B : ℕ → ℕ)
    (hB : ∀ r ∈ R, ∀ (s : Finset ι) (φ : ι → G r), B r ≤ s.card →
      ∃ T ⊆ s, T.Nonempty ∧ ∑ i ∈ T, φ i = 0)
    (s : Finset ι) (φ : ι → ∀ r ∈ R, G r)
    (hcard : (∏ r ∈ R, B r) ≤ s.card) :
    ∃ T ⊆ s, T.Nonempty ∧ ∀ r (hr : r ∈ R), ∑ i ∈ T, φ i r hr = 0 := by
  classical
  induction R using Finset.induction_on generalizing s with
  | empty =>
    rw [Finset.prod_empty] at hcard
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hne
    exact ⟨{i}, Finset.singleton_subset_iff.mpr hi, Finset.singleton_nonempty i,
      fun r hr => absurd hr (Finset.notMem_empty r)⟩
  | @insert r₀ R' hr₀_not ih =>
    have hBr₀_pos : 1 ≤ B r₀ := by
      by_contra h0
      obtain ⟨T, hTsub, hTne, _⟩ := hB r₀ (Finset.mem_insert_self r₀ R') ∅ (fun _ => 0) (by omega)
      rw [Finset.subset_empty.mp hTsub] at hTne
      exact Finset.not_nonempty_empty hTne
    have hextract : ∀ (k : ℕ) (u : Finset ι), k * B r₀ ≤ u.card →
        ∃ (s' : Finset ι) (blk : ι → Finset ι),
          s'.card = k ∧
          (∀ x ∈ s', blk x ⊆ u) ∧
          (∀ x ∈ s', x ∈ blk x) ∧
          (∀ x ∈ s', ∑ i ∈ blk x, φ i r₀ (Finset.mem_insert_self r₀ R') = 0) ∧
          (s' : Set ι).PairwiseDisjoint blk := by
      intro k
      induction k with
      | zero =>
        intro u _
        exact ⟨∅, fun _ => ∅, Finset.card_empty,
          fun x hx => absurd hx (Finset.notMem_empty x),
          fun x hx => absurd hx (Finset.notMem_empty x),
          fun x hx => absurd hx (Finset.notMem_empty x),
          by simp only [Finset.coe_empty, Set.pairwiseDisjoint_empty]⟩
      | succ k ihk =>
        intro u hu
        have hle : B r₀ ≤ u.card := by
          have : 1 * B r₀ ≤ (k + 1) * B r₀ := Nat.mul_le_mul_right _ (Nat.succ_pos k)
          omega
        obtain ⟨S₀, hS₀u, hS₀c⟩ := Finset.exists_subset_card_eq hle
        obtain ⟨T₀, hT₀S₀, hT₀ne, hT₀sum⟩ :=
          hB r₀ (Finset.mem_insert_self r₀ R') S₀ (fun i => φ i r₀ (Finset.mem_insert_self r₀ R')) (by omega)
        obtain ⟨x₀, hx₀T₀⟩ := hT₀ne
        have hdiff_card : k * B r₀ ≤ (u \ S₀).card := by
          have hcs := Finset.card_sdiff_add_card_eq_card hS₀u
          have : (k + 1) * B r₀ = k * B r₀ + B r₀ := by rw [Nat.succ_mul]
          omega
        obtain ⟨s', blk, hs'c, hblku, hmem, hsum, hdisj⟩ := ihk (u \ S₀) hdiff_card
        have hx₀_not : x₀ ∉ s' := by
          intro hx₀s'
          have := hblku x₀ hx₀s' (hmem x₀ hx₀s')
          rw [Finset.mem_sdiff] at this
          exact this.2 (hT₀S₀ hx₀T₀)
        refine ⟨insert x₀ s', fun x => if x = x₀ then T₀ else blk x, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hx₀_not, hs'c]
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · simp only [↓reduceIte]; exact hT₀S₀.trans hS₀u
          · have hne : x ≠ x₀ := fun h => hx₀_not (h ▸ hx')
            simp only [hne, ↓reduceIte]
            exact (hblku x hx').trans Finset.sdiff_subset
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · simp only [↓reduceIte]; exact hx₀T₀
          · have hne : x ≠ x₀ := fun h => hx₀_not (h ▸ hx')
            simp only [hne, ↓reduceIte]; exact hmem x hx'
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · simp only [↓reduceIte]; exact hT₀sum
          · have hne : x ≠ x₀ := fun h => hx₀_not (h ▸ hx')
            simp only [hne, ↓reduceIte]; exact hsum x hx'
        · intro x hx y hy hxy
          rw [Finset.mem_coe, Finset.mem_insert] at hx hy
          rcases hx with rfl | hx'
          · rcases hy with rfl | hy'
            · exact absurd rfl hxy
            · have hyne : y ≠ x := hxy.symm
              simp only [Function.onFun, ↓reduceIte, hyne]
              exact Finset.disjoint_sdiff.mono hT₀S₀ (hblku y hy')
          · rcases hy with rfl | hy'
            · simp only [Function.onFun, ↓reduceIte, hxy]
              exact (Finset.disjoint_sdiff.mono hT₀S₀ (hblku x hx')).symm
            · have hxne : x ≠ x₀ := fun h => hx₀_not (h ▸ hx')
              have hyne : y ≠ x₀ := fun h => hx₀_not (h ▸ hy')
              simp only [Function.onFun, hxne, hyne, ↓reduceIte]
              exact hdisj hx' hy' hxy
    rw [Finset.prod_insert hr₀_not, mul_comm] at hcard
    obtain ⟨s', blk, hs'c, hblku, hmem, hsum, hdisj⟩ := hextract (∏ r ∈ R', B r) s hcard
    have hB' : ∀ r ∈ R', ∀ (u : Finset ι) (ψ : ι → G r), B r ≤ u.card →
        ∃ T ⊆ u, T.Nonempty ∧ ∑ i ∈ T, ψ i = 0 :=
      fun r hr => hB r (Finset.mem_insert_of_mem hr)
    obtain ⟨J, hJs', hJne, hJsum⟩ :=
      ih hB' s' (fun x r hr => ∑ i ∈ blk x, φ i r (Finset.mem_insert_of_mem hr)) (by omega)
    refine ⟨J.biUnion blk, Finset.biUnion_subset.mpr (fun x hx => hblku x (hJs' hx)), ?_, ?_⟩
    · obtain ⟨x, hxJ⟩ := hJne
      exact ⟨x, Finset.mem_biUnion.mpr ⟨x, hxJ, hmem x (hJs' hxJ)⟩⟩
    · intro r hr
      rw [Finset.sum_biUnion (hdisj.subset (by exact_mod_cast hJs'))]
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact Finset.sum_eq_zero (fun x hx => hsum x (hJs' hx))
      · exact hJsum r hr'

private lemma c77_prod_primes_injOn_powerset {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) :
    Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (A.powerset : Set (Finset ℕ)) := by
  intro T₁ hT₁ T₂ hT₂ hEq
  rw [Finset.mem_coe, Finset.mem_powerset] at hT₁ hT₂
  dsimp only at hEq
  ext p
  constructor
  · intro hp
    have hdvd : p ∣ ∏ q ∈ T₂, q := hEq ▸ Finset.dvd_prod_of_mem (fun x : ℕ => x) hp
    obtain ⟨q, hq, hpq⟩ := c28_prime_dvd_prod_of_dvd (hA p (hT₁ hp)) hdvd
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq (hA p (hT₁ hp)) (hA q (hT₂ hq))).mp hpq
    exact heq ▸ hq
  · intro hp
    have hdvd : p ∣ ∏ q ∈ T₁, q := hEq.symm ▸ Finset.dvd_prod_of_mem (fun x : ℕ => x) hp
    obtain ⟨q, hq, hpq⟩ := c28_prime_dvd_prod_of_dvd (hA p (hT₂ hp)) hdvd
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq (hA p (hT₂ hp)) (hA q (hT₁ hq))).mp hpq
    exact heq ▸ hq

private lemma c78_olson_prod_sub_single_eq_zero {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ]
    {r : ℕ} [Fact r.Prime] (e : κ → ℕ) (s : Finset ι)
    (φ : ι → (∀ k : κ, ZMod (r ^ e k))) (hs : 1 + ∑ k : κ, (r ^ e k - 1) ≤ s.card) :
    ∏ x ∈ s, ((1 : AddMonoidAlgebra (ZMod r) (∀ k : κ, ZMod (r ^ e k))) -
      AddMonoidAlgebra.single (φ x) 1) = 0 := by
  classical
  let G := ∀ k : κ, ZMod (r ^ e k)
  let u : κ → G := fun k => Pi.single k (1 : ZMod (r ^ e k))
  let X : κ → AddMonoidAlgebra (ZMod r) G := fun k => 1 - AddMonoidAlgebra.single (u k) 1
  have hchar : CharP (AddMonoidAlgebra (ZMod r) G) r := by
    let f : ZMod r →+* AddMonoidAlgebra (ZMod r) G := AddMonoidAlgebra.singleZeroRingHom
    exact (RingHom.charP_iff_charP f r).mp inferInstance
  have hpow : ∀ (g : G) (n : ℕ),
      (AddMonoidAlgebra.single g (1 : ZMod r)) ^ n = AddMonoidAlgebra.single (n • g) 1 := by
    intro g n
    induction n with
    | zero => simp [AddMonoidAlgebra.one_def]
    | succ n ih => rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul, succ_nsmul]
  have hXpow : ∀ k : κ, X k ^ (r ^ e k) = 0 := by
    intro k
    dsimp only [X]
    rw [sub_pow_char_pow, one_pow, hpow]
    have hu : (r ^ e k) • u k = 0 := by
      ext j
      change (r ^ e k) • (u k j) = 0
      dsimp only [u]
      by_cases hjk : j = k
      · subst hjk
        rw [Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_self]
      · rw [Pi.single_eq_of_ne hjk, smul_zero]
    rw [hu, ← AddMonoidAlgebra.one_def, sub_self]
  have hgeom : ∀ (a : AddMonoidAlgebra (ZMod r) G) (m : ℕ),
      1 - a ^ m = (∑ i ∈ Finset.range m, a ^ i) * (1 - a) := by
    intro a m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ← ih, pow_succ]
      ring
  have hdecomp : ∀ g : G, ∃ c : κ → AddMonoidAlgebra (ZMod r) G,
      (1 : AddMonoidAlgebra (ZMod r) G) - AddMonoidAlgebra.single g 1 = ∑ k : κ, c k * X k := by
    intro g
    have hS : ∀ S : Finset κ, ∃ c : κ → AddMonoidAlgebra (ZMod r) G,
        (1 : AddMonoidAlgebra (ZMod r) G) -
          AddMonoidAlgebra.single (∑ k ∈ S, (g k).val • u k) 1 = ∑ k ∈ S, c k * X k := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        refine ⟨0, ?_⟩
        simp [AddMonoidAlgebra.one_def]
      | @insert a S ha ih =>
        rcases ih with ⟨c, hc⟩
        let A : G := (g a).val • u a
        let B : G := ∑ k ∈ S, (g k).val • u k
        let d : AddMonoidAlgebra (ZMod r) G :=
          ∑ i ∈ Finset.range (g a).val, (AddMonoidAlgebra.single (u a) 1) ^ i
        refine ⟨fun k => if k = a then d else AddMonoidAlgebra.single A 1 * c k, ?_⟩
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        simp only [↓reduceIte]
        have hsumS : ∑ k ∈ S, (if k = a then d else AddMonoidAlgebra.single A 1 * c k) * X k =
            AddMonoidAlgebra.single A 1 * ∑ k ∈ S, c k * X k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hka : k ≠ a := fun h => ha (h ▸ hk)
          simp only [hka, ↓reduceIte, mul_assoc]
        rw [hsumS, ← hc]
        have hA : (1 : AddMonoidAlgebra (ZMod r) G) - AddMonoidAlgebra.single A 1 = d * X a := by
          dsimp only [A, d, X]
          rw [← hpow, hgeom]
        have hAB : AddMonoidAlgebra.single (A + B) (1 : ZMod r) =
            AddMonoidAlgebra.single A 1 * AddMonoidAlgebra.single B 1 := by
          rw [AddMonoidAlgebra.single_mul_single, mul_one]
        change (1 : AddMonoidAlgebra (ZMod r) G) - AddMonoidAlgebra.single (A + B) 1 =
          d * X a + AddMonoidAlgebra.single A 1 * (1 - AddMonoidAlgebra.single B 1)
        rw [hAB, ← hA]
        ring
    rcases hS Finset.univ with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hg : ∑ k ∈ Finset.univ, (g k).val • u k = g := by
      ext j
      have : NeZero (r ^ e j) := ⟨pow_ne_zero _ (Fact.out : r.Prime).ne_zero⟩
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · change (g j).val • (u j j) = g j
        dsimp only [u]
        rw [Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      · intro k _ hkj
        change (g k).val • (u k j) = 0
        dsimp only [u]
        rw [Pi.single_eq_of_ne (Ne.symm hkj), smul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simpa only [hg] using hc
  choose c hc using fun x : ι => hdecomp (φ x)
  calc ∏ x ∈ s, ((1 : AddMonoidAlgebra (ZMod r) G) - AddMonoidAlgebra.single (φ x) 1)
      = ∏ x ∈ s, ∑ k : κ, c x k * X k := Finset.prod_congr rfl fun x _ => hc x
    _ = ∏ x : s, ∑ k : κ, c x.1 k * X k := (Finset.prod_coe_sort s _).symm
    _ = ∑ f : s → κ, ∏ x : s, (c x.1 (f x) * X (f x)) := Fintype.prod_sum _
    _ = 0 := by
      refine Finset.sum_eq_zero fun f _ => ?_
      rw [Finset.prod_mul_distrib]
      have hprod : ∏ x : s, X (f x) = 0 := by
        have hfib : ∏ x : s, X (f x) =
            ∏ k : κ, ∏ x ∈ Finset.univ.filter (fun x : s => f x = k), X (f x) := by
          symm
          exact Finset.prod_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
        rw [hfib]
        have hsum_card : ∑ k : κ, (Finset.univ.filter (fun x : s => f x = k)).card = s.card := by
          have := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)
          simpa using this.symm
        have hlt : ∑ k : κ, (r ^ e k - 1) <
            ∑ k : κ, (Finset.univ.filter (fun x : s => f x = k)).card := by
          rw [hsum_card]; omega
        rcases Finset.exists_lt_of_sum_lt hlt with ⟨k, _, hk⟩
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        have hconst : ∏ x ∈ Finset.univ.filter (fun x : s => f x = k), X (f x) =
            X k ^ (Finset.univ.filter (fun x : s => f x = k)).card := by
          rw [← Finset.prod_const]
          exact Finset.prod_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
        rw [hconst]
        have hle : r ^ e k ≤ (Finset.univ.filter (fun x : s => f x = k)).card := by
          have hpos : 0 < r ^ e k := pow_pos (Fact.out : r.Prime).pos _
          omega
        rw [← Nat.add_sub_of_le hle, pow_add, hXpow k, zero_mul]
      rw [hprod, mul_zero]

private lemma c78_zmod_units_addEquiv {q : ℕ} (hq : q.Prime) :
    Nonempty (Additive (ZMod q)ˣ ≃+ ZMod (q - 1)) := by
  have : Fact q.Prime := ⟨hq⟩
  have hq1 : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
  have : NeZero (q - 1) := ⟨hq1.ne'⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  let a : Additive (ZMod q)ˣ := Additive.ofMul g
  have hcard : Fintype.card (ZMod q)ˣ = q - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hq]
  have hpow : g ^ (q - 1) = 1 := by
    rw [← hcard, pow_card_eq_one]
  have hzero : (zmultiplesHom (Additive (ZMod q)ˣ) a) (q - 1 : ℕ) = 0 := by
    change ((q - 1 : ℕ) : ℤ) • a = 0
    rw [natCast_zsmul]
    exact congr_arg Additive.ofMul hpow
  let Φ : ZMod (q - 1) →+ Additive (ZMod q)ˣ :=
    ZMod.lift (q - 1) ⟨zmultiplesHom (Additive (ZMod q)ˣ) a, hzero⟩
  have hsurj : Function.Surjective Φ := by
    intro x
    obtain ⟨k, hk⟩ := hg (Additive.toMul x)
    refine ⟨(k : ZMod (q - 1)), ?_⟩
    dsimp only [Φ]
    rw [ZMod.lift_coe]
    change k • a = x
    exact congr_arg Additive.ofMul hk
  have hbij : Function.Bijective Φ := by
    refine ⟨?_, hsurj⟩
    have hcard_eq : Fintype.card (ZMod (q - 1)) = Fintype.card (Additive (ZMod q)ˣ) := by
      rw [ZMod.card, Fintype.card_additive, hcard]
    exact (Fintype.bijective_iff_surjective_and_card Φ).mpr ⟨hsurj, hcard_eq⟩ |>.1
  exact ⟨(AddEquiv.ofBijective Φ hbij).symm⟩

private lemma c80_squarefree_prod_primes (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) :
    Squarefree (∏ q ∈ Q, q) ∧ (∏ q ∈ Q, q).primeFactors = Q ∧ 1 ≤ ∏ q ∈ Q, q := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, squarefree_one, Nat.primeFactors_one, le_refl, and_self]
  | @insert a Q ha ih =>
    have ha_p : a.Prime := hQ a (Finset.mem_insert_self a Q)
    have hQ' : ∀ q ∈ Q, q.Prime := fun q hq => hQ q (Finset.mem_insert_of_mem hq)
    rcases ih hQ' with ⟨hsq, hpf, h1⟩
    have hcop : Nat.Coprime a (∏ q ∈ Q, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes ha_p (hQ' q hq)).mpr (fun h => ha (h ▸ hq))
    rw [Finset.prod_insert ha]
    refine ⟨(Nat.squarefree_mul hcop).mpr ⟨ha_p.squarefree, hsq⟩, ?_, ?_⟩
    · rw [Nat.primeFactors_mul ha_p.ne_zero (by omega), ha_p.primeFactors, hpf]
      ext p; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    · exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero ha_p.ne_zero (by omega))

private lemma c80_carmichael_lower_of_log_budget {x : ℝ} (hx : 1 < x) {exp_val : ℝ}
    {Pcard D t C : ℕ} (hP : 0 < Pcard) (ht : 0 < t) (_hDt : D ≤ t)
    (hpow : Pcard ^ (t - D) ≤ C * t ^ t)
    (hlog : exp_val * Real.log x + (t : ℝ) * Real.log (t : ℝ) ≤
      ((t - D : ℕ) : ℝ) * Real.log (Pcard : ℝ)) :
    x ^ exp_val ≤ (C : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hP_pos : (0 : ℝ) < (Pcard : ℝ) := by exact_mod_cast hP
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hC_pos : (0 : ℝ) < (C : ℝ) := by
    have hpos : 0 < C * t ^ t := lt_of_lt_of_le (pow_pos hP _) hpow
    have hC0 : 0 < C := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hpos; exact lt_irrefl 0 hpos
    exact_mod_cast hC0
  have hpow_r : ((Pcard : ℝ) ^ (t - D)) ≤ (C : ℝ) * (t : ℝ) ^ t := by exact_mod_cast hpow
  have hlog_ineq : Real.log ((Pcard : ℝ) ^ (t - D)) ≤ Real.log ((C : ℝ) * (t : ℝ) ^ t) :=
    Real.log_le_log (pow_pos hP_pos _) hpow_r
  rw [Real.log_pow, Real.log_mul hC_pos.ne' (pow_pos ht_pos _).ne', Real.log_pow] at hlog_ineq
  have hexp_le : exp_val * Real.log x ≤ Real.log (C : ℝ) := by linarith
  rw [Real.rpow_def_of_pos hx_pos, ← Real.exp_log hC_pos]
  exact Real.exp_le_exp.mpr (by linarith)

private lemma c80_prime_count_le_chebyshev {N : ℕ} (hN : 256 ≤ N) :
    (((Finset.Icc 2 N).filter Nat.Prime).card : ℝ) ≤ 4 * (N : ℝ) / Real.log N := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hodd := c4_card_odd_primes_le (N : ℝ) hN1
  rw [Nat.floor_natCast] at hodd
  have hcard : ((Finset.Icc 2 N).filter Nat.Prime).card =
      ((Finset.Icc 3 N).filter Nat.Prime).card + 1 := by
    have hsplit : (Finset.Icc 2 N).filter Nat.Prime =
        insert 2 ((Finset.Icc 3 N).filter Nat.Prime) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        rcases eq_or_lt_of_le h1 with rfl | hlt
        · left; rfl
        · right; exact ⟨⟨hlt, h2⟩, hp⟩
      · rintro (rfl | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨le_rfl, by omega⟩, Nat.prime_two⟩
        · exact ⟨⟨by omega, h2⟩, hp⟩
    rw [hsplit, Finset.card_insert_of_notMem]
    simp only [Finset.mem_filter, Finset.mem_Icc, not_and]
    omega
  have hcard_r : (((Finset.Icc 2 N).filter Nat.Prime).card : ℝ) =
      (((Finset.Icc 3 N).filter Nat.Prime).card : ℝ) + 1 := by exact_mod_cast hcard
  have hlog2 : Real.log 2 < 3 / 4 := by
    have := Real.log_two_lt_d9; linarith
  have hterm2 : (8 * Real.log 2 / 3) * ((N : ℝ) / Real.log (N : ℝ)) ≤ 2 * (N : ℝ) / Real.log (N : ℝ) := by
    have hq : 0 ≤ (N : ℝ) / Real.log (N : ℝ) := div_nonneg hN_pos.le hlog_pos.le
    have hrw : 2 * (N : ℝ) / Real.log (N : ℝ) = 2 * ((N : ℝ) / Real.log (N : ℝ)) := by ring
    rw [hrw]; nlinarith
  set t : ℝ := (N : ℝ) ^ (1 / 4 : ℝ)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hN_pos _
  have ht4 : t ^ 4 = (N : ℝ) := by
    rw [← Real.rpow_natCast t 4, ← Real.rpow_mul hN_pos.le]; norm_num
  have ht3 : t ^ 3 = (N : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast t 3, ← Real.rpow_mul hN_pos.le]; norm_num
  have ht_ge4 : 4 ≤ t := by
    by_contra hlt; push Not at hlt
    have h1 : t ^ 4 < 4 ^ 4 := by gcongr
    have h2 : (256 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [show (4 : ℝ) ^ 4 = 256 by norm_num]
  have hlog_le : Real.log (N : ℝ) ≤ 4 * (t - 1) := by
    have h1 : Real.log (N : ℝ) = 4 * Real.log t := by
      rw [← ht4, Real.log_pow]; ring
    have h2 : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht_pos
    linarith
  have hterm1 : (N : ℝ) ^ (3 / 4 : ℝ) / 2 + 1 ≤ 2 * (N : ℝ) / Real.log (N : ℝ) := by
    rw [le_div_iff₀ hlog_pos]
    have hmul : ((N : ℝ) ^ (3 / 4 : ℝ) / 2 + 1) * Real.log (N : ℝ) ≤
        (t ^ 3 / 2 + 1) * (4 * (t - 1)) := by
      rw [ht3]
      exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
    have hpoly : (t ^ 3 / 2 + 1) * (4 * (t - 1)) ≤ 2 * t ^ 4 := by
      nlinarith [sq_nonneg t, sq_nonneg (t - 4)]
    linarith
  have hsum : 2 * (N : ℝ) / Real.log (N : ℝ) + 2 * (N : ℝ) / Real.log (N : ℝ) =
      4 * (N : ℝ) / Real.log (N : ℝ) := by ring
  linarith

private lemma c80_davenport_smooth_pow_bound {δ x y : ℝ} (hδ : 0 < δ)
    (hx : Real.exp (Real.exp 1) < x) (hy_eq : y ^ δ = (δ / 32) * Real.log (Real.log x))
    (hu_ge : (256 : ℝ) ≤ y ^ δ) (hy_ge : (2 : ℝ) ≤ y)
    (Q : Finset ℕ) (hQ_prime : ∀ q ∈ Q, q.Prime) (hQ_le : ∀ q ∈ Q, q ≤ Nat.floor y)
    (_hsmooth : ∀ q ∈ Q, ∀ r ∈ (q - 1).primeFactors, (r : ℝ) ≤ y ^ δ) :
    ((∏ r ∈ (Finset.Icc 2 (Nat.floor (y ^ δ))).filter Nat.Prime,
       (1 + ∑ q ∈ Q, (r ^ (q - 1).factorization r - 1)) : ℕ) : ℝ) ≤ (Real.log x) ^ (1 / 2 : ℝ) := by
  set m : ℕ := Nat.floor y
  set u : ℕ := Nat.floor (y ^ δ)
  set R : Finset ℕ := (Finset.Icc 2 u).filter Nat.Prime
  have hm2 : 2 ≤ m := Nat.le_floor hy_ge
  have hu256 : 256 ≤ u := Nat.le_floor hu_ge
  have hQ_sub : Q ⊆ Finset.Icc 2 m := fun q hq =>
    Finset.mem_Icc.mpr ⟨(hQ_prime q hq).two_le, hQ_le q hq⟩
  have hQ_card : Q.card ≤ m - 1 := by
    have h1 := Finset.card_le_card hQ_sub
    rw [Nat.card_Icc] at h1
    omega
  have hfac : ∀ r ∈ R, 1 + ∑ q ∈ Q, (r ^ (q - 1).factorization r - 1) ≤ m ^ 2 := by
    intro r _
    have hterm : ∀ q ∈ Q, r ^ (q - 1).factorization r - 1 ≤ m - 1 := by
      intro q hq
      have hq1 : 0 < q - 1 := Nat.sub_pos_of_lt (hQ_prime q hq).one_lt
      have hdvd : r ^ (q - 1).factorization r ≤ q - 1 :=
        Nat.le_of_dvd hq1 (Nat.ordProj_dvd (q - 1) r)
      have hqm : q ≤ m := hQ_le q hq
      omega
    have hsum_le : ∑ q ∈ Q, (r ^ (q - 1).factorization r - 1) ≤ (m - 1) * (m - 1) := by
      calc ∑ q ∈ Q, (r ^ (q - 1).factorization r - 1)
          ≤ ∑ _q ∈ Q, (m - 1) := Finset.sum_le_sum hterm
        _ = Q.card * (m - 1) := by simp only [Finset.sum_const, smul_eq_mul]
        _ ≤ (m - 1) * (m - 1) := Nat.mul_le_mul_right _ hQ_card
    have hsq : 1 + (m - 1) * (m - 1) ≤ m ^ 2 := by
      zify [show 1 ≤ m by omega]
      nlinarith
    omega
  have hprod_nat : ∏ r ∈ R, (1 + ∑ q ∈ Q, (r ^ (q - 1).factorization r - 1)) ≤ (m ^ 2) ^ R.card := by
    calc ∏ r ∈ R, (1 + ∑ q ∈ Q, (r ^ (q - 1).factorization r - 1))
        ≤ ∏ _r ∈ R, m ^ 2 := Finset.prod_le_prod hfac
      _ = (m ^ 2) ^ R.card := Finset.prod_const _
  have hy_pos : 0 < y := by linarith
  have hlog_y_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hm_le_y : (m : ℝ) ≤ y := Nat.floor_le hy_pos.le
  have hprod_real : ((∏ r ∈ R, (1 + ∑ q ∈ Q, (r ^ (q - 1).factorization r - 1)) : ℕ) : ℝ) ≤
      Real.exp ((2 * (R.card : ℝ)) * Real.log y) := by
    have h1 : ((∏ r ∈ R, (1 + ∑ q ∈ Q, (r ^ (q - 1).factorization r - 1)) : ℕ) : ℝ) ≤
        ((m : ℝ) ^ 2) ^ R.card := by exact_mod_cast hprod_nat
    have h2 : ((m : ℝ) ^ 2) ^ R.card ≤ (y ^ 2) ^ R.card := by gcongr
    have h3 : (y ^ 2) ^ R.card = Real.exp ((2 * (R.card : ℝ)) * Real.log y) := by
      rw [← pow_mul, ← Real.rpow_natCast y (2 * R.card), Real.rpow_def_of_pos hy_pos]
      push_cast; ring_nf
    linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < Real.log x := by
      rw [← Real.log_exp (Real.exp 1)]
      exact Real.log_lt_log (Real.exp_pos _) hx
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlogx_pos : 0 < Real.log x := by linarith
  have hrhs_eq : (Real.log x) ^ (1 / 2 : ℝ) = Real.exp ((1 / 2) * Real.log (Real.log x)) := by
    rw [Real.rpow_def_of_pos hlogx_pos]; ring_nf
  rw [hrhs_eq]
  refine hprod_real.trans (Real.exp_le_exp.mpr ?_)
  have hcheb : (R.card : ℝ) ≤ 4 * (u : ℝ) / Real.log (u : ℝ) :=
    c80_prime_count_le_chebyshev hu256
  have hu_le : (u : ℝ) ≤ y ^ δ := Nat.floor_le (by linarith)
  have hsqrt_le : Real.sqrt (y ^ δ) ≤ (u : ℝ) := by
    have hsub : y ^ δ - 1 < (u : ℝ) := Nat.sub_one_lt_floor (y ^ δ)
    have hsq : Real.sqrt (y ^ δ) ≤ y ^ δ - 1 := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    linarith
  have hlog_u_ge : (δ / 2) * Real.log y ≤ Real.log (u : ℝ) := by
    have h1 : Real.log (Real.sqrt (y ^ δ)) ≤ Real.log (u : ℝ) :=
      Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) hsqrt_le
    rw [Real.log_sqrt (by linarith), Real.log_rpow hy_pos] at h1
    linarith
  have hlog_u_pos : 0 < Real.log (u : ℝ) := by nlinarith
  have hR_bound : (R.card : ℝ) ≤ 4 * (y ^ δ) / ((δ / 2) * Real.log y) := by
    calc (R.card : ℝ) ≤ 4 * (u : ℝ) / Real.log (u : ℝ) := hcheb
      _ ≤ 4 * (y ^ δ) / ((δ / 2) * Real.log y) := by
        gcongr
  have hmul : (2 * (R.card : ℝ)) * Real.log y ≤
      (2 * (4 * (y ^ δ) / ((δ / 2) * Real.log y))) * Real.log y := by
    gcongr
  have hcancel : (2 * (4 * (y ^ δ) / ((δ / 2) * Real.log y))) * Real.log y =
      (1 / 2) * Real.log (Real.log x) := by
    rw [hy_eq]
    field_simp
    ring
  linarith

private lemma c80_divisors_count_ge_choose {y U : ℝ} (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime)
    (hQ_le : ∀ q ∈ Q, (q : ℝ) ≤ y) {s : ℕ} (hs : y ^ s ≤ U) :
    Nat.choose Q.card s ≤
      ((∏ q ∈ Q, q).divisors.filter (fun d : ℕ => 1 ≤ d ∧ (d : ℝ) ≤ U)).card := by
  classical
  set M : ℕ := ∏ q ∈ Q, q
  have hM_ne : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hQ q hq).ne_zero
  rw [← Finset.card_powersetCard s Q]
  refine Finset.card_le_card_of_injOn (fun T : Finset ℕ => ∏ q ∈ T, q) ?_ ?_
  · intro T hT
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hT
    rcases hT with ⟨hTQ, hTs⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨Finset.prod_dvd_prod_of_subset T Q (fun x : ℕ => x) hTQ, hM_ne⟩, ?_, ?_⟩
    · exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun q hq => (hQ q (hTQ hq)).ne_zero)
    · calc ((∏ q ∈ T, q : ℕ) : ℝ)
          = ∏ q ∈ T, (q : ℝ) := by push_cast; rfl
        _ ≤ ∏ _q ∈ T, y := by gcongr with q hq; exact hQ_le q (hTQ hq)
        _ = y ^ T.card := Finset.prod_const _
        _ = y ^ s := by rw [hTs]
        _ ≤ U := hs
  · intro T₁ hT₁ T₂ hT₂ heq
    have h1 : T₁ ∈ (Q.powerset : Set (Finset ℕ)) :=
      Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hT₁)).1)
    have h2 : T₂ ∈ (Q.powerset : Set (Finset ℕ)) :=
      Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hT₂)).1)
    exact c77_prod_primes_injOn_powerset hQ h1 h2 heq

private lemma c80_prachar_primes_from_divisors {z : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) :
    let M := ∏ q ∈ Q, q
    let Dgood := M.divisors.filter (fun d : ℕ => ((d * k + 1 : ℕ) : ℝ) ≤ z ∧ Nat.Prime (d * k + 1))
    let P := (Dgood.image (fun d : ℕ => d * k + 1)) \ Q
    (∀ p ∈ P, p.Prime) ∧
    (∀ p ∈ P, ∃ d, d ∣ M ∧ p = d * k + 1) ∧
    (∀ p ∈ P, (p : ℝ) ≤ z) ∧
    (∀ p ∈ P, Nat.Coprime p M) ∧
    Dgood.card ≤ P.card + Q.card := by
  classical
  intro M Dgood P
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hp).1 with ⟨d, hd, rfl⟩
    exact (Finset.mem_filter.mp hd).2.2
  · intro p hp
    rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hp).1 with ⟨d, hd, rfl⟩
    exact ⟨d, (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1, rfl⟩
  · intro p hp
    rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hp).1 with ⟨d, hd, rfl⟩
    exact (Finset.mem_filter.mp hd).2.1
  · intro p hp
    have hnotQ : p ∉ Q := (Finset.mem_sdiff.mp hp).2
    rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hp).1 with ⟨d, hd, rfl⟩
    have hp_prime : (d * k + 1).Prime := (Finset.mem_filter.mp hd).2.2
    refine Nat.Coprime.prod_right fun q hq => ?_
    exact (Nat.coprime_primes hp_prime (hQ q hq)).mpr (fun h => hnotQ (h ▸ hq))
  · have hinj : Set.InjOn (fun d : ℕ => d * k + 1) (Dgood : Set ℕ) := by
      intro d₁ _ d₂ _ heq
      have h1 : d₁ * k = d₂ * k := Nat.succ.inj heq
      exact Nat.eq_of_mul_eq_mul_right (by omega) h1
    have hcard_img : (Dgood.image (fun d : ℕ => d * k + 1)).card = Dgood.card :=
      Finset.card_image_of_injOn hinj
    have hsub : Dgood.image (fun d : ℕ => d * k + 1) ⊆ P ∪ Q := by
      intro x hx
      by_cases hxQ : x ∈ Q
      · exact Finset.mem_union_right _ hxQ
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxQ⟩)
    calc Dgood.card = (Dgood.image (fun d : ℕ => d * k + 1)).card := hcard_img.symm
      _ ≤ (P ∪ Q).card := Finset.card_le_card hsub
      _ ≤ P.card + Q.card := Finset.card_union_le P Q

private lemma c80_recip_sum_primes_le {X : ℝ} (hX : 60 ≤ X)
    (Q : Finset ℕ) (hQ_prime : ∀ q ∈ Q, q.Prime)
    (hQ_sub : Q ⊆ Finset.Ioc (Nat.floor (2 * X)) (Nat.floor (5 * X))) :
    ∑ q ∈ Q, (1 : ℝ) / (q : ℝ) ≤ 10 / Real.log X := by
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have h256 : 256 ≤ Nat.floor (5 * X) := Nat.le_floor (by push_cast; linarith)
  have hQ_primes : Q ⊆ (Finset.Icc 2 (Nat.floor (5 * X))).filter Nat.Prime := by
    intro q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hQ_prime q hq).two_le,
      (Finset.mem_Ioc.mp (hQ_sub hq)).2⟩, hQ_prime q hq⟩
  have hcard_le : (Q.card : ℝ) ≤ 4 * (Nat.floor (5 * X) : ℝ) / Real.log (Nat.floor (5 * X) : ℝ) := by
    have h1 : (Q.card : ℝ) ≤ (((Finset.Icc 2 (Nat.floor (5 * X))).filter Nat.Prime).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hQ_primes
    exact h1.trans (c80_prime_count_le_chebyshev h256)
  have hfl_ge : X ≤ (Nat.floor (5 * X) : ℝ) := by
    have := Nat.sub_one_lt_floor (5 * X); linarith
  have hfl_le : (Nat.floor (5 * X) : ℝ) ≤ 5 * X := Nat.floor_le (by linarith)
  have hlog_ge : Real.log X ≤ Real.log (Nat.floor (5 * X) : ℝ) :=
    Real.log_le_log hX_pos hfl_ge
  have hcard_X : (Q.card : ℝ) ≤ 20 * X / Real.log X := by
    calc (Q.card : ℝ) ≤ 4 * (Nat.floor (5 * X) : ℝ) / Real.log (Nat.floor (5 * X) : ℝ) := hcard_le
      _ ≤ 4 * (5 * X) / Real.log X := by gcongr
      _ = 20 * X / Real.log X := by ring
  have hsum : ∑ q ∈ Q, (1 : ℝ) / (q : ℝ) ≤ (Q.card : ℝ) / (2 * X) := by
    calc ∑ q ∈ Q, (1 : ℝ) / (q : ℝ)
        ≤ ∑ _q ∈ Q, (1 : ℝ) / (2 * X) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq_gt : 2 * X < (q : ℝ) := (Nat.floor_lt (by linarith)).mp (Finset.mem_Ioc.mp (hQ_sub hq)).1
          exact one_div_le_one_div_of_le (by linarith) hq_gt.le
      _ = (Q.card : ℝ) * ((1 : ℝ) / (2 * X)) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ = (Q.card : ℝ) / (2 * X) := by ring
  calc ∑ q ∈ Q, (1 : ℝ) / (q : ℝ)
      ≤ (Q.card : ℝ) / (2 * X) := hsum
    _ ≤ (20 * X / Real.log X) / (2 * X) := by gcongr
    _ = 10 / Real.log X := by field_simp; ring

private lemma c82_nat_prod_dvd_of_coprime {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℕ} {n : ℕ}
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b))
    (hdvd : ∀ a ∈ s, f a ∣ n) :
    (∏ a ∈ s, f a) ∣ n := by
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty, one_dvd]
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : f a ∣ n := hdvd a (Finset.mem_insert_self a t)
    have h2 : (∏ b ∈ t, f b) ∣ n :=
      ih (fun x hx y hy hxy => hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
         (fun x hx => hdvd x (Finset.mem_insert_of_mem hx))
    have hc : Nat.Coprime (f a) (∏ b ∈ t, f b) := by
      refine Nat.Coprime.prod_right (fun b hb => ?_)
      exact hcop a (Finset.mem_insert_self a t) b (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb))
    exact hc.mul_dvd_of_dvd_of_dvd h1 h2

private lemma c82_zmod_eq_zero_of_cast_primes {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    (z : ZMod (∏ q ∈ Q, q))
    (hz : ∀ q (hq : q ∈ Q), ZMod.castHom (Finset.dvd_prod_of_mem id hq) (ZMod q) z = 0) :
    z = 0 := by
  have hMpos : 1 ≤ ∏ q ∈ Q, q := (c80_squarefree_prod_primes Q hQ).2.2
  have : NeZero (∏ q ∈ Q, q) := ⟨by omega⟩
  have hdvd : ∀ q ∈ Q, q ∣ z.val := by
    intro q hq
    have h1 := hz q hq
    rw [← ZMod.natCast_zmod_val z, map_natCast] at h1
    exact (ZMod.natCast_eq_zero_iff z.val q).mp h1
  have hMdvd : (∏ q ∈ Q, q) ∣ z.val :=
    c82_nat_prod_dvd_of_coprime (fun q₁ hq₁ q₂ hq₂ hne =>
      (Nat.coprime_primes (hQ q₁ hq₁) (hQ q₂ hq₂)).mpr hne) hdvd
  have hval0 : z.val = 0 := Nat.eq_zero_of_dvd_of_lt hMdvd (ZMod.val_lt z)
  rw [← ZMod.natCast_zmod_val z, hval0, Nat.cast_zero]

private lemma c82_zmod_eq_zero_of_cast_prime_powers {m : ℕ} (hm : m ≠ 0) {R : Finset ℕ}
    (hsub : m.primeFactors ⊆ R) (y : ZMod m)
    (hy : ∀ r ∈ R, ZMod.castHom (Nat.ordProj_dvd m r) (ZMod (r ^ m.factorization r)) y = 0) :
    y = 0 := by
  have : NeZero m := ⟨hm⟩
  have hdvd : ∀ r ∈ m.primeFactors, r ^ m.factorization r ∣ y.val := by
    intro r hr
    have h1 := hy r (hsub hr)
    rw [← ZMod.natCast_zmod_val y, map_natCast] at h1
    exact (ZMod.natCast_eq_zero_iff y.val (r ^ m.factorization r)).mp h1
  have hpdvd : (∏ r ∈ m.primeFactors, r ^ m.factorization r) ∣ y.val := by
    refine c82_nat_prod_dvd_of_coprime (fun r₁ hr₁ r₂ hr₂ hne => ?_) hdvd
    have hp1 : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁
    have hp2 : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂
    exact ((Nat.coprime_primes hp1 hp2).mpr hne).pow _ _
  have hprod_eq : ∏ r ∈ m.primeFactors, r ^ m.factorization r = m := by
    simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm
  rw [hprod_eq] at hpdvd
  have hval0 : y.val = 0 := Nat.eq_zero_of_dvd_of_lt hpdvd (ZMod.val_lt y)
  rw [← ZMod.natCast_zmod_val y, hval0, Nat.cast_zero]

private lemma c84_prod_one_sub_single_eq_sum_powerset
    {ι G R : Type*} [DecidableEq ι] [AddCommMonoid G] [CommRing R]
    (s : Finset ι) (φ : ι → G) :
    ∏ i ∈ s, ((1 : AddMonoidAlgebra R G) - AddMonoidAlgebra.single (φ i) 1) =
      ∑ T ∈ s.powerset, AddMonoidAlgebra.single (∑ i ∈ T, φ i) ((-1 : R) ^ T.card) := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.powerset_empty, Finset.sum_singleton,
      Finset.sum_empty, Finset.card_empty, pow_zero]
    exact AddMonoidAlgebra.one_def
  | insert a s ha ih =>
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro T hT hTim
      rw [Finset.mem_image] at hTim
      rcases hTim with ⟨U, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hT (Finset.mem_insert_self a U))
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset ι)) := by
      intro U hU V hV hUV
      have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
      have haV : a ∉ V := fun h => ha (Finset.mem_powerset.mp hV h)
      have := congrArg (fun W => W.erase a) hUV
      simpa only [Finset.erase_insert haU, Finset.erase_insert haV] using this
    rw [Finset.prod_insert ha, ih, sub_mul, one_mul, Finset.mul_sum,
      Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun T hT => ?_
    have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
    rw [AddMonoidAlgebra.single_mul_single, one_mul, ← AddMonoidAlgebra.single_neg,
      Finset.sum_insert haT, Finset.card_insert_of_notMem haT, pow_succ', neg_one_mul]

private lemma c84_davenport_olson_pgroup
    {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ]
    {r : ℕ} [Fact r.Prime] (e : κ → ℕ) (s : Finset ι)
    (φ : ι → ∀ k : κ, ZMod (r ^ e k))
    (hs : 1 + ∑ k : κ, (r ^ e k - 1) ≤ s.card) :
    ∃ T ⊆ s, T.Nonempty ∧ ∑ i ∈ T, φ i = 0 := by
  by_contra h
  push Not at h
  have hprod := c78_olson_prod_sub_single_eq_zero e s φ hs
  rw [c84_prod_one_sub_single_eq_sum_powerset] at hprod
  have hcoeff := congrArg
    (fun f : AddMonoidAlgebra (ZMod r) (∀ k : κ, ZMod (r ^ e k)) => f.coeff 0) hprod
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at hcoeff
  rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset s)] at hcoeff
  rw [Finset.sum_empty, Finset.card_empty, pow_zero] at hcoeff
  rw [Finset.sum_eq_zero, add_zero, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hcoeff
  · simp only [↓reduceIte] at hcoeff
    exact one_ne_zero hcoeff
  · intro T hT
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hT)
    have hTsub : T ⊆ s := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT)
    have hne : ∑ i ∈ T, φ i ≠ 0 := h T hTsub hTne
    simp only [hne, ↓reduceIte]

private lemma c86_pow_le_of_choose_le {m n t C : ℕ} (hnt : n ≤ t) (htm : t ≤ m)
    (h : Nat.choose m t ≤ C * Nat.choose m n) :
    (m - t) ^ (t - n) ≤ C * t ^ t := by
  have hdesc_mul : m.descFactorial t = m.descFactorial n * (m - n).descFactorial (t - n) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
      Nat.descFactorial_eq_prod_range]
    conv_lhs => rw [← Nat.add_sub_cancel' hnt, Finset.prod_range_add]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by omega
  have hpow_le : (m - t) ^ (t - n) ≤ (m - n).descFactorial (t - n) := by
    rw [Nat.descFactorial_eq_prod_range]
    calc (m - t) ^ (t - n) = ∏ _i ∈ Finset.range (t - n), (m - t) := by
            simp only [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range (t - n), (m - n - i) :=
            Finset.prod_le_prod fun i hi => by rw [Finset.mem_range] at hi; omega
  have hpos : 0 < m.descFactorial n := Nat.descFactorial_pos.mpr (le_trans hnt htm)
  have hstep : m.descFactorial n * (m - t) ^ (t - n) ≤ m.descFactorial n * (C * t ^ t) := by
    calc m.descFactorial n * (m - t) ^ (t - n)
        ≤ m.descFactorial n * (m - n).descFactorial (t - n) := Nat.mul_le_mul_left _ hpow_le
      _ = t.factorial * Nat.choose m t := by
            rw [← hdesc_mul, Nat.descFactorial_eq_factorial_mul_choose]
      _ ≤ t.factorial * (C * Nat.choose m n) := Nat.mul_le_mul_left _ h
      _ ≤ t ^ t * (C * (n.factorial * Nat.choose m n)) := by
            refine Nat.mul_le_mul (Nat.factorial_le_pow t) (Nat.mul_le_mul_left C ?_)
            exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos n)
      _ = m.descFactorial n * (C * t ^ t) := by
            rw [← Nat.descFactorial_eq_factorial_mul_choose]; ring
  exact Nat.le_of_mul_le_mul_left hstep hpos

private lemma c87_zmod_units_cast_eq_one {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    (u : (ZMod (∏ q ∈ Q, q))ˣ)
    (hu : ∀ q (hq : q ∈ Q),
      Units.map (ZMod.castHom (Finset.dvd_prod_of_mem id hq) (ZMod q)).toMonoidHom u = 1) :
    u = 1 := by
  apply Units.ext
  have hsub : (u : ZMod (∏ q ∈ Q, q)) - 1 = 0 := by
    apply c82_zmod_eq_zero_of_cast_primes hQ
    intro q hq
    have hq1 := congrArg Units.val (hu q hq)
    rw [Units.val_one, Units.coe_map] at hq1
    change (ZMod.castHom (Finset.dvd_prod_of_mem id hq) (ZMod q)) (u : ZMod (∏ q ∈ Q, q)) = 1 at hq1
    rw [map_sub, map_one, hq1, sub_self]
  exact sub_eq_zero.mp hsub

private lemma c87_davenport_zmod_units_smooth_mul {ι : Type*} [DecidableEq ι]
    {Q R : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) (hR : ∀ r ∈ R, r.Prime)
    (hsmooth : ∀ q ∈ Q, (q - 1).primeFactors ⊆ R)
    (s : Finset ι) (f : ι → (ZMod (∏ q ∈ Q, q))ˣ)
    (hcard : (∏ r ∈ R, (1 + ∑ q ∈ Q, (r ^ (q - 1).factorization r - 1))) ≤ s.card) :
    ∃ T ⊆ s, T.Nonempty ∧ ∏ i ∈ T, f i = 1 := by
  classical
  let e : ∀ q ∈ Q, Additive (ZMod q)ˣ ≃+ ZMod (q - 1) :=
    fun q hq => Classical.choice (c78_zmod_units_addEquiv (hQ q hq))
  let G : ℕ → Type := fun r => ∀ q : Q, ZMod (r ^ (q.1 - 1).factorization r)
  let B : ℕ → ℕ := fun r => 1 + ∑ q ∈ Q, (r ^ (q - 1).factorization r - 1)
  have hB : ∀ r ∈ R, ∀ (s' : Finset ι) (φ : ι → G r),
      B r ≤ s'.card → ∃ T ⊆ s', T.Nonempty ∧ ∑ i ∈ T, φ i = 0 := by
    intro r hr s' φ hs'
    have : Fact r.Prime := ⟨hR r hr⟩
    refine c84_davenport_olson_pgroup (fun q : Q => (q.1 - 1).factorization r) s' φ ?_
    rwa [Finset.sum_coe_sort Q (fun q => r ^ (q - 1).factorization r - 1)]
  let φ : ι → ∀ r ∈ R, G r := fun i r _ q =>
    ZMod.castHom (Nat.ordProj_dvd (q.1 - 1) r) (ZMod (r ^ (q.1 - 1).factorization r))
      (e q.1 q.2 (Additive.ofMul
        (Units.map (ZMod.castHom (Finset.dvd_prod_of_mem id q.2) (ZMod q.1)).toMonoidHom (f i))))
  obtain ⟨T, hTs, hTne, hTzero⟩ := c77_davenport_prod_mul R G B hB s φ hcard
  refine ⟨T, hTs, hTne, c87_zmod_units_cast_eq_one hQ _ (fun q hq => ?_)⟩
  apply Additive.ofMul.injective
  apply (e q hq).injective
  rw [ofMul_one, map_zero, map_prod, ofMul_prod, map_sum]
  refine c82_zmod_eq_zero_of_cast_prime_powers (by have := (hQ q hq).two_le; omega) (hsmooth q hq) _ ?_
  intro r hr
  rw [map_sum]
  have h0 := congrFun (hTzero r hr) ⟨q, hq⟩
  rwa [Finset.sum_apply] at h0

private lemma c87_carmichael_count_of_prachar_primes {x : ℝ} {k D t : ℕ}
    {Q R P : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime) (hR : ∀ r ∈ R, r.Prime)
    (hsmooth : ∀ q ∈ Q, (q - 1).primeFactors ⊆ R)
    (hcop_kM : Nat.Coprime k (∏ q ∈ Q, q))
    (hP_prime : ∀ p ∈ P, p.Prime)
    (hP_form : ∀ p ∈ P, ∃ d, d ∣ ∏ q ∈ Q, q ∧ p = d * k + 1)
    (hP_cop : ∀ p ∈ P, Nat.Coprime p (∏ q ∈ Q, q))
    (hprod_le : ∀ T ⊆ P, T.card ≤ t → ((∏ p ∈ T, p : ℕ) : ℝ) ≤ x)
    (hD_ge : (∏ r ∈ R, (1 + ∑ q ∈ Q, (r ^ (q - 1).factorization r - 1))) ≤ D)
    (hDt : D + 2 ≤ t) (htP : t ≤ P.card) :
    let C := ((Finset.Icc 2 (Nat.floor x)).filter
      (fun n => ¬ n.Prime ∧ ∀ a ∈ Finset.Icc 1 n, Nat.Coprime a n → a ^ (n - 1) ≡ 1 [MOD n])).card
    (P.card - t) ^ (t - D) ≤ C * t ^ t := by
  classical
  intro C
  set M := ∏ q ∈ Q, q
  let f : ℕ → (ZMod M)ˣ := fun p => if h : Nat.Coprime p M then ZMod.unitOfCoprime p h else 1
  have hdav : ∀ B ⊆ P, D < B.card → ∃ T ⊆ B, T.Nonempty ∧ ∏ p ∈ T, f p = 1 := by
    intro B hBP hBcard
    exact c87_davenport_zmod_units_smooth_mul hQ hR hsmooth B f (by omega)
  have hchoose := c77_agp_subsequence_count hDt hdav
  set Sgood := P.powerset.filter (fun T => 2 ≤ T.card ∧ T.card ≤ t ∧ ∏ p ∈ T, f p = 1)
  set Cset := (Finset.Icc 2 (Nat.floor x)).filter
    (fun n => ¬ n.Prime ∧ ∀ a ∈ Finset.Icc 1 n, Nat.Coprime a n → a ^ (n - 1) ≡ 1 [MOD n])
  have hsub : Sgood.image (fun T => ∏ p ∈ T, p) ⊆ Cset := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨T, hT, rfl⟩
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    rcases hT with ⟨hTP, hT2, hTt, hTprod⟩
    have hTprime : ∀ p ∈ T, p.Prime := fun p hp => hP_prime p (hTP hp)
    have hTmod : (∏ p ∈ T, p) ≡ 1 [MOD M] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one]
      have hval := congrArg (Units.coeHom (ZMod M)) hTprod
      rw [map_one, map_prod] at hval
      rw [Nat.cast_prod, ← hval]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpc : Nat.Coprime p M := hP_cop p (hTP hp)
      have hfp : f p = ZMod.unitOfCoprime p hpc := by
        dsimp only [f]
        split_ifs
        rfl
      rw [hfp, Units.coeHom_apply, ZMod.coe_unitOfCoprime]
    have hcarm := c76_prod_congr_one_mod_kM_carmichael hcop_kM hTprime hT2
      (fun p hp => hP_form p (hTP hp)) hTmod
    have hlex : ∏ p ∈ T, p ≤ Nat.floor x := Nat.le_floor (hprod_le T hTP hTt)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hcarm.1, hlex⟩, hcarm.2⟩
  have hcard_le : Sgood.card ≤ C := by
    have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (Sgood : Set (Finset ℕ)) :=
      (c77_prod_primes_injOn_powerset hP_prime).mono (fun T hT => (Finset.mem_filter.mp hT).1)
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  have hch : Nat.choose P.card t ≤ C * Nat.choose P.card D :=
    le_trans hchoose (Nat.mul_le_mul_right _ hcard_le)
  exact c86_pow_le_of_choose_le (by omega) htP hch

private lemma c87_choose_pow_lower {m s : ℕ} (hsm : s ≤ m) :
    (m - s) ^ s ≤ Nat.choose m s * s ^ s := by
  have hpow : (m - s) ^ s ≤ m.descFactorial s := by
    rw [Nat.descFactorial_eq_prod_range]
    calc (m - s) ^ s = ∏ _i ∈ Finset.range s, (m - s) := by
            simp only [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range s, (m - i) :=
            Finset.prod_le_prod (fun i hi => by rw [Finset.mem_range] at hi; omega)
  calc (m - s) ^ s ≤ m.descFactorial s := hpow
    _ = s.factorial * Nat.choose m s := Nat.descFactorial_eq_factorial_mul_choose m s
    _ ≤ s ^ s * Nat.choose m s := Nat.mul_le_mul_right _ (Nat.factorial_le_pow s)
    _ = Nat.choose m s * s ^ s := Nat.mul_comm _ _

private lemma c87_target_5_log_budget_real
    {B0 eps lx lz lP lt : ℝ} {t D : ℕ}
    (hB0 : 0 < B0) (hB0_le : B0 ≤ 1) (heps : 0 < eps) (hepsB : eps ≤ B0 / 2)
    (hlx : 0 < lx) (hlz : 0 < lz)
    (ht_lo : lx / lz - 1 ≤ (t : ℝ)) (ht_hi : (t : ℝ) ≤ lx / lz)
    (hDt : D ≤ t)
    (hD_small : ((D : ℝ) + 1) * lz ≤ (eps / 4) * lx)
    (hP_lb : (B0 - eps / 2) * lz ≤ lP)
    (hlt_nn : 0 ≤ lt) (hlt_small : lt ≤ (eps / 4) * lz) :
    (B0 - eps) * lx + (t : ℝ) * lt ≤ ((t - D : ℕ) : ℝ) * lP := by
  have htd_cast : ((t - D : ℕ) : ℝ) = (t : ℝ) - (D : ℝ) := Nat.cast_sub hDt
  rw [htd_cast]
  have h1 : (t : ℝ) * lt ≤ (eps / 4) * lx := by
    have hmul : (t : ℝ) * lt ≤ (lx / lz) * ((eps / 4) * lz) :=
      mul_le_mul ht_hi hlt_small hlt_nn (div_nonneg hlx.le hlz.le)
    have hsimp : (lx / lz) * ((eps / 4) * lz) = (eps / 4) * lx := by
      field_simp [hlz.ne']
    linarith
  have h2 : (lx / lz - ((D : ℝ) + 1)) * lz = lx - ((D : ℝ) + 1) * lz := by
    field_simp [hlz.ne']
  have h3 : (1 - eps / 4) * lx ≤ ((t : ℝ) - (D : ℝ)) * lz := by
    have : lx / lz - ((D : ℝ) + 1) ≤ (t : ℝ) - (D : ℝ) := by linarith
    have : (lx / lz - ((D : ℝ) + 1)) * lz ≤ ((t : ℝ) - (D : ℝ)) * lz := by nlinarith
    linarith
  have htd_nn : (0 : ℝ) ≤ (t : ℝ) - (D : ℝ) := by
    have : (D : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hDt
    linarith
  have h4 : (B0 - eps / 2) * ((1 - eps / 4) * lx) ≤ ((t : ℝ) - (D : ℝ)) * lP := by
    have hstep1 : (B0 - eps / 2) * (((t : ℝ) - (D : ℝ)) * lz) ≤ ((t : ℝ) - (D : ℝ)) * lP := by
      nlinarith
    nlinarith
  have hcoeff : B0 - 3 * eps / 4 ≤ (B0 - eps / 2) * (1 - eps / 4) := by nlinarith
  nlinarith

private lemma c87_prod_le_exp_of_card_le {x lz : ℝ} {t : ℕ} {P : Finset ℕ}
    (hx : 0 < x) (hlz : 0 ≤ lz)
    (hP_le : ∀ p ∈ P, (p : ℝ) ≤ Real.exp lz)
    (ht_le : (t : ℝ) * lz ≤ Real.log x) :
    ∀ T ⊆ P, T.card ≤ t → ((∏ p ∈ T, p : ℕ) : ℝ) ≤ x := by
  intro T hTP hTt
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp lz := Real.one_le_exp hlz
  have h1 : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ (Real.exp lz) ^ T.card := by
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Nat.cast_one, Finset.card_empty, pow_zero, le_refl]
    | @insert a s has ih =>
      rw [Finset.prod_insert has, Nat.cast_mul, Finset.card_insert_of_notMem has, pow_succ']
      have ha_le : (a : ℝ) ≤ Real.exp lz := hP_le a (hTP (Finset.mem_insert_self a s))
      have ih' := ih (fun p hp => hTP (Finset.mem_insert_of_mem hp))
        (by rw [Finset.card_insert_of_notMem has] at hTt; omega)
      exact mul_le_mul ha_le ih' (Nat.cast_nonneg _) (Real.exp_pos lz).le
  have h2 : (Real.exp lz) ^ T.card ≤ (Real.exp lz) ^ t := pow_le_pow_right₀ hexp_ge1 hTt
  have h3 : (Real.exp lz) ^ t ≤ x := by
    rw [← Real.exp_nat_mul]
    calc Real.exp ((t : ℝ) * lz) ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr ht_le
      _ = x := Real.exp_log hx
  exact le_trans (le_trans h1 h2) h3

private lemma c87_real_log_choose_lower {B η ly lz : ℝ} {Qcard s : ℕ}
    (_hB : 0 < B) (hη : 0 < η) (hη_le : η ≤ 1 / 16)
    (hly : 4 / η ≤ ly) (_hlz : 0 < lz)
    (hQ_pos : 0 < Qcard)
    (hQ_log : (1 - 2 * η) * ly ≤ Real.log (Qcard : ℝ))
    (hs_pos : 0 < s) (hs_lo : B * lz / ly - 1 ≤ (s : ℝ))
    (hs_log : Real.log (s : ℝ) ≤ (η / 2) * ly)
    (hs_half : 2 * s ≤ Qcard) :
    B * (1 - 3 * η) * lz - (1 - 3 * η) * ly ≤ Real.log ((Nat.choose Qcard s : ℕ) : ℝ) := by
  have hsm : s ≤ Qcard := by omega
  have hly_pos : 0 < ly := by
    have : (0 : ℝ) < 4 / η := by positivity
    linarith
  have h1_le : (1 : ℝ) ≤ (η / 2) * ly := by
    have hmul := mul_le_mul_of_nonneg_left hly hη.le
    have hsimp : η * (4 / η) = 4 := mul_div_cancel₀ 4 hη.ne'
    linarith
  have hQms_pos : (0 : ℝ) < ((Qcard - s : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < Qcard - s)
  have hQ_pos' : (0 : ℝ) < (Qcard : ℝ) := by exact_mod_cast hQ_pos
  have hs_pos' : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hQms_ge : (Qcard : ℝ) / 2 ≤ ((Qcard - s : ℕ) : ℝ) := by
    rw [Nat.cast_sub hsm]
    have : (2 * s : ℝ) ≤ (Qcard : ℝ) := by exact_mod_cast hs_half
    linarith
  have hlog_Qms : (1 - 2 * η) * ly - 1 ≤ Real.log ((Qcard - s : ℕ) : ℝ) := by
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hstep := Real.log_le_log (by positivity) hQms_ge
    rw [Real.log_div hQ_pos'.ne' (by norm_num)] at hstep
    linarith
  have hpow_nat := c87_choose_pow_lower hsm
  have hpow_real : (((Qcard - s : ℕ) : ℝ)) ^ s ≤ ((Nat.choose Qcard s : ℕ) : ℝ) * (s : ℝ) ^ s := by
    exact_mod_cast hpow_nat
  have hch_pos : (0 : ℝ) < ((Nat.choose Qcard s : ℕ) : ℝ) := by
    have hpos_lhs : (0 : ℝ) < (((Qcard - s : ℕ) : ℝ)) ^ s := pow_pos hQms_pos s
    have hpos_s : (0 : ℝ) < (s : ℝ) ^ s := pow_pos hs_pos' s
    nlinarith
  have hlog_pow := Real.log_le_log (pow_pos hQms_pos s) hpow_real
  rw [Real.log_pow, Real.log_mul hch_pos.ne' (pow_pos hs_pos' s).ne', Real.log_pow] at hlog_pow
  have hdiff : (1 - 3 * η) * ly ≤ Real.log ((Qcard - s : ℕ) : ℝ) - Real.log (s : ℝ) := by linarith
  have hprod_eq : (B * lz / ly - 1) * ((1 - 3 * η) * ly) = B * (1 - 3 * η) * lz - (1 - 3 * η) * ly := by
    field_simp [hly_pos.ne']
  have h1m3 : 0 ≤ (1 - 3 * η) * ly := by nlinarith
  nlinarith

private lemma c87_target_5_D_and_t_bounds {eps lx llx lz : ℝ} {D t : ℕ}
    (heps : 0 < eps) (heps_le : eps ≤ 1 / 4)
    (hlx_eq : lx = Real.exp llx) (hlz_eq : lz = llx ^ 2)
    (hllx_ge : max 32 (2048 / eps) ≤ llx)
    (hD_le : (D : ℝ) ≤ lx ^ (1 / 2 : ℝ))
    (ht_eq : t = Nat.floor (lx / lz)) :
    0 < t ∧ D + 2 ≤ t ∧
    ((D : ℝ) + 1) * lz ≤ (eps / 4) * lx ∧
    Real.log (t : ℝ) ≤ (eps / 4) * lz ∧
    lx / lz - 1 ≤ (t : ℝ) ∧ (t : ℝ) ≤ lx / lz := by
  have hllx32 : 32 ≤ llx := le_trans (le_max_left _ _) hllx_ge
  have hllx_eps : 2048 / eps ≤ llx := le_trans (le_max_right _ _) hllx_ge
  have hlz_ge1 : 1 ≤ lz := by rw [hlz_eq]; nlinarith
  have hlz_pos : 0 < lz := by linarith
  have hlx_pos : 0 < lx := by rw [hlx_eq]; exact Real.exp_pos llx
  have hD_exp : (D : ℝ) ≤ Real.exp (llx / 2) := by
    rw [hlx_eq, ← Real.exp_mul] at hD_le
    have hhalf : llx * (1 / 2 : ℝ) = llx / 2 := by ring
    rwa [hhalf] at hD_le
  have hllx_le_exp : llx ≤ 8 * Real.exp (llx / 8) := by
    have := Real.add_one_le_exp (llx / 8)
    linarith
  have hlz_le_exp : lz ≤ 64 * Real.exp (llx / 4) := by
    rw [hlz_eq]
    have hsq : llx ^ 2 ≤ (8 * Real.exp (llx / 8)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hllx_le_exp 2
    have heq : (8 * Real.exp (llx / 8)) ^ 2 = 64 * Real.exp (llx / 4) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      ring_nf
    linarith
  have hD1_le : (D : ℝ) + 1 ≤ 2 * Real.exp (llx / 2) := by
    have : (1 : ℝ) ≤ Real.exp (llx / 2) := Real.one_le_exp (by linarith)
    linarith
  have hexp_eps : 128 ≤ (eps / 4) * Real.exp (llx / 4) := by
    have h1 : llx / 4 ≤ Real.exp (llx / 4) := by
      have := Real.add_one_le_exp (llx / 4)
      linarith
    have h2 : 512 / eps ≤ llx / 4 := by
      have hdiv : 512 / eps = (2048 / eps) / 4 := by ring
      linarith
    have h3 : 512 / eps ≤ Real.exp (llx / 4) := le_trans h2 h1
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ eps / 4)
    have hsimp : (eps / 4) * (512 / eps) = 128 := by field_simp [heps.ne']; ring
    linarith
  have hD_small : ((D : ℝ) + 1) * lz ≤ (eps / 4) * lx := by
    have hmul : ((D : ℝ) + 1) * lz ≤ (2 * Real.exp (llx / 2)) * (64 * Real.exp (llx / 4)) :=
      mul_le_mul hD1_le hlz_le_exp hlz_pos.le (by positivity)
    have hcomb : (2 * Real.exp (llx / 2)) * (64 * Real.exp (llx / 4)) =
        128 * Real.exp (3 * llx / 4) := by
      have : Real.exp (llx / 2) * Real.exp (llx / 4) = Real.exp (3 * llx / 4) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    have hcomb2 : (eps / 4) * Real.exp (llx / 4) * Real.exp (3 * llx / 4) = (eps / 4) * lx := by
      rw [hlx_eq, mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hstep := mul_le_mul_of_nonneg_right hexp_eps (Real.exp_pos (3 * llx / 4)).le
    linarith
  have hdiv_ge16 : 16 ≤ lx / lz := by
    have h1 : lz ≤ (eps / 4) * lx := by
      have hDnn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
      nlinarith
    have h2 : 16 * lz ≤ lx := by nlinarith
    exact (le_div_iff₀ hlz_pos).mpr h2
  have ht_hi : (t : ℝ) ≤ lx / lz := by
    rw [ht_eq]
    exact Nat.floor_le (by linarith)
  have ht_lo : lx / lz - 1 ≤ (t : ℝ) := by
    rw [ht_eq]
    have := Nat.sub_one_lt_floor (lx / lz)
    linarith
  have ht_pos : 0 < t := by
    have : (1 : ℝ) ≤ (t : ℝ) := by linarith
    exact_mod_cast (by linarith : (0 : ℝ) < (t : ℝ))
  have hDt : D + 2 ≤ t := by
    have hD1_div : (D : ℝ) + 1 ≤ (eps / 4) * (lx / lz) := by
      rw [mul_div_assoc']
      exact (le_div_iff₀ hlz_pos).mpr hD_small
    have : ((D + 2 : ℕ) : ℝ) ≤ (t : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast this
  have hlt_small : Real.log (t : ℝ) ≤ (eps / 4) * lz := by
    have ht_le_lx : (t : ℝ) ≤ lx := le_trans ht_hi (div_le_self hlx_pos.le hlz_ge1)
    have hlog_t : Real.log (t : ℝ) ≤ llx := by
      have := Real.log_le_log (by exact_mod_cast ht_pos) ht_le_lx
      rwa [hlx_eq, Real.log_exp] at this
    have h4 : 4 / eps ≤ llx := by
      have : 4 / eps ≤ 2048 / eps :=
        div_le_div_of_nonneg_right (by norm_num) heps.le
      linarith
    have hmul : 4 ≤ llx * eps := (div_le_iff₀ heps).mp h4
    rw [hlz_eq]
    nlinarith
  exact ⟨ht_pos, hDt, hD_small, hlt_small, ht_lo, ht_hi⟩

private lemma c87_dgood_to_P_log {target_log : ℝ} {Dgood_card P_card Q_card t : ℕ}
    (hQ_pos : 0 < Q_card) (hD_pos : 0 < Dgood_card)
    (hD_le : Dgood_card ≤ P_card + Q_card)
    (hsmall : Real.log (2 * ((Q_card : ℝ) + (t : ℝ))) ≤ target_log)
    (hbig : target_log + Real.log 2 ≤ Real.log (Dgood_card : ℝ)) :
    0 < P_card - t ∧ t ≤ P_card ∧ target_log ≤ Real.log ((P_card - t : ℕ) : ℝ) := by
  have hQt_pos : (0 : ℝ) < 2 * ((Q_card : ℝ) + (t : ℝ)) := by
    have : (0 : ℝ) < (Q_card : ℝ) := by exact_mod_cast hQ_pos
    have : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    linarith
  have hD_pos' : (0 : ℝ) < (Dgood_card : ℝ) := by exact_mod_cast hD_pos
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h2Qt_le_D_real : 2 * ((Q_card : ℝ) + (t : ℝ)) ≤ (Dgood_card : ℝ) := by
    have h1 : Real.log (2 * ((Q_card : ℝ) + (t : ℝ))) ≤ Real.log (Dgood_card : ℝ) := by linarith
    have hexp := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log hQt_pos, Real.exp_log hD_pos'] at hexp
  have h2Qt_le_D : 2 * (Q_card + t) ≤ Dgood_card := by exact_mod_cast h2Qt_le_D_real
  have ht_lt_P : t < P_card := by omega
  have hPmt_pos : 0 < P_card - t := by omega
  have ht_le_P : t ≤ P_card := by omega
  have hD_le_2Pmt : Dgood_card ≤ 2 * (P_card - t) := by omega
  have hhalf_le : (Dgood_card : ℝ) / 2 ≤ ((P_card - t : ℕ) : ℝ) := by
    have : (Dgood_card : ℝ) ≤ 2 * ((P_card - t : ℕ) : ℝ) := by exact_mod_cast hD_le_2Pmt
    linarith
  have hlog_step := Real.log_le_log (by positivity : (0 : ℝ) < (Dgood_card : ℝ) / 2) hhalf_le
  rw [Real.log_div hD_pos'.ne' (by norm_num)] at hlog_step
  exact ⟨hPmt_pos, ht_le_P, by linarith⟩

private lemma c88_exists_llx0 {B0 eps δ η X0 x3 : ℝ} {DB : ℕ} :
    ∃ llx0 : ℝ,
      32 ≤ llx0 ∧
      2048 / eps ≤ llx0 ∧
      (32 / δ) ^ 2 ≤ llx0 ∧
      8192 / δ ≤ llx0 ∧
      64 * ((DB : ℝ) + 3) / eps ≤ llx0 ∧
      8 / B0 ≤ llx0 ∧
      Real.log (max 1 x3) ≤ llx0 ∧
      (32 / δ) * Real.exp (δ * max (max 644 (4 / η)) (Real.log (5 * max 1 X0))) ≤ llx0 := by
  let a1 := max 32 (2048 / eps)
  let a2 := max ((32 / δ) ^ 2) (8192 / δ)
  let a3 := max (64 * ((DB : ℝ) + 3) / eps) (8 / B0)
  let a4 := max (Real.log (max 1 x3))
    ((32 / δ) * Real.exp (δ * max (max 644 (4 / η)) (Real.log (5 * max 1 X0))))
  refine ⟨max (max a1 a2) (max a3 a4), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

private lemma c89_target_5_scale_setup {B0 eps δ η X0 x3 llx0 x : ℝ}
    (_hB0 : 0 < B0) (_heps : 0 < eps) (hδ : 0 < δ) (_hη : 0 < η)
    (h1 : 32 ≤ llx0)
    (h4 : 8192 / δ ≤ llx0)
    (h7 : Real.log (max 1 x3) ≤ llx0)
    (h8 : (32 / δ) * Real.exp (δ * max (max 644 (4 / η)) (Real.log (5 * max 1 X0))) ≤ llx0)
    (hx : Real.exp (Real.exp llx0) ≤ x) :
    let lx := Real.log x
    let llx := Real.log lx
    let lz := llx ^ 2
    let ly := Real.log (δ * llx / 32) / δ
    let y := Real.exp ly
    let t := Nat.floor (lx / lz)
    llx0 ≤ llx ∧ 1 < x ∧ Real.exp (Real.exp 1) < x ∧ 0 < lx ∧ lx = Real.exp llx ∧ 0 < lz ∧
      5 * max 1 X0 ≤ y ∧ 2 ≤ y ∧ max 644 (4 / η) ≤ ly ∧ ly ≤ llx / 32 ∧
      max 1 x3 ≤ lx ∧ lx ≤ Real.exp lz ∧ (t : ℝ) * lz ≤ lx ∧ lx / lz - 1 ≤ (t : ℝ) ∧
      y ^ δ = δ / 32 * llx ∧ 256 ≤ y ^ δ := by
  intro lx llx lz ly y t
  have hx1 : 1 < x := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (Real.exp_pos _)) hx
  have hx_ee : Real.exp (Real.exp 1) < x := by
    have hlt : Real.exp (Real.exp 1) < Real.exp (Real.exp llx0) :=
      Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (by linarith))
    exact lt_of_lt_of_le hlt hx
  have hlx_ge : Real.exp llx0 ≤ lx := by
    have hlog := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at hlog
  have hlx_pos : 0 < lx := lt_of_lt_of_le (Real.exp_pos _) hlx_ge
  have hllx_ge : llx0 ≤ llx := by
    have hlog := Real.log_le_log (Real.exp_pos _) hlx_ge
    rwa [Real.log_exp] at hlog
  have hllx32 : 32 ≤ llx := le_trans h1 hllx_ge
  have hlz_pos : 0 < lz := by positivity
  have hlx_eq : lx = Real.exp llx := (Real.exp_log hlx_pos).symm
  have hM_le : max (max 644 (4 / η)) (Real.log (5 * max 1 X0)) ≤ ly := by
    have h8' : Real.exp (δ * max (max 644 (4 / η)) (Real.log (5 * max 1 X0))) ≤ δ * llx / 32 := by
      have hmul := mul_le_mul_of_nonneg_left (le_trans h8 hllx_ge) (by positivity : (0 : ℝ) ≤ δ / 32)
      have hcancel : (δ / 32) * (32 / δ) = 1 := by field_simp [hδ.ne']
      calc Real.exp (δ * max (max 644 (4 / η)) (Real.log (5 * max 1 X0)))
          = ((δ / 32) * (32 / δ)) * Real.exp (δ * max (max 644 (4 / η)) (Real.log (5 * max 1 X0))) := by rw [hcancel, one_mul]
        _ ≤ (δ / 32) * llx := by simpa [mul_assoc] using hmul
        _ = δ * llx / 32 := by ring
    have hlog := Real.log_le_log (Real.exp_pos _) h8'
    rw [Real.log_exp] at hlog
    exact (le_div_iff₀ hδ).mpr (by linarith)
  have hly_hi : ly ≤ llx / 32 := by
    have hpos : 0 < δ * llx / 32 := by positivity
    have hle : Real.log (δ * llx / 32) ≤ δ * llx / 32 := le_trans (Real.log_le_sub_one_of_pos hpos) (by linarith)
    exact (div_le_iff₀ hδ).mpr (by linarith)
  have hy_ge : 5 * max 1 X0 ≤ y := by
    have hpos : 0 < 5 * max 1 X0 := by positivity
    calc 5 * max 1 X0 = Real.exp (Real.log (5 * max 1 X0)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp ly := Real.exp_le_exp.mpr (le_trans (le_max_right _ _) hM_le)
  have hy2 : 2 ≤ y := by
    have : (1 : ℝ) ≤ max 1 X0 := le_max_left _ _
    linarith
  have hx3_le : max 1 x3 ≤ lx := by
    have hpos : 0 < max 1 x3 := by positivity
    calc max 1 x3 = Real.exp (Real.log (max 1 x3)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp llx := Real.exp_le_exp.mpr (le_trans h7 hllx_ge)
      _ = lx := hlx_eq.symm
  have hlx_le_z : lx ≤ Real.exp lz := by
    rw [hlx_eq]; exact Real.exp_le_exp.mpr (by nlinarith)
  have ht_hi : (t : ℝ) * lz ≤ lx := (le_div_iff₀ hlz_pos).mp (Nat.floor_le (div_nonneg hlx_pos.le hlz_pos.le))
  have ht_lo : lx / lz - 1 ≤ (t : ℝ) := (Nat.sub_one_lt_floor (lx / lz)).le
  have hy_pow : y ^ δ = δ / 32 * llx := by
    have hpos : 0 < δ * llx / 32 := by positivity
    rw [Real.rpow_def_of_pos (Real.exp_pos ly), Real.log_exp]
    have hmul : ly * δ = Real.log (δ * llx / 32) := by
      dsimp [ly]; field_simp [hδ.ne']
    rw [hmul, Real.exp_log hpos]; ring
  have h256 : 256 ≤ y ^ δ := by
    rw [hy_pow]
    have hmul := mul_le_mul_of_nonneg_left (le_trans h4 hllx_ge) (by positivity : (0 : ℝ) ≤ δ / 32)
    have hcalc : (δ / 32) * (8192 / δ) = 256 := by field_simp [hδ.ne']; norm_num
    linarith
  exact ⟨hllx_ge, hx1, hx_ee, hlx_pos, hlx_eq, hlz_pos, hy_ge, hy2,
    le_trans (le_max_left _ _) hM_le, hly_hi, hx3_le, hlx_le_z, ht_hi, ht_lo, hy_pow, h256⟩

private lemma c89_target_5_count_at_x {B0 eps δ x : ℝ} {k : ℕ} {Q P : Finset ℕ}
    (hB0 : 0 < B0) (hB0_le : B0 ≤ 1) (heps : 0 < eps) (hepsB : eps ≤ B0 / 2) (heps4 : eps ≤ 1 / 4)
    (hδ : 0 < δ)
    (hx1 : 1 < x) (hx_ee : Real.exp (Real.exp 1) < x)
    (hlx_pos : 0 < Real.log x)
    (hlx_eq : Real.log x = Real.exp (Real.log (Real.log x)))
    (hlz_pos : 0 < (Real.log (Real.log x)) ^ 2)
    (hllx_ge : max 32 (2048 / eps) ≤ Real.log (Real.log x))
    (hy_pow : (Real.exp (Real.log (δ * Real.log (Real.log x) / 32) / δ)) ^ δ = δ / 32 * Real.log (Real.log x))
    (hy_pow_ge : 256 ≤ (Real.exp (Real.log (δ * Real.log (Real.log x) / 32) / δ)) ^ δ)
    (hy2 : 2 ≤ Real.exp (Real.log (δ * Real.log (Real.log x) / 32) / δ))
    (hQ_prime : ∀ q ∈ Q, q.Prime)
    (hQ_le : ∀ q ∈ Q, q ≤ Nat.floor (Real.exp (Real.log (δ * Real.log (Real.log x) / 32) / δ)))
    (hQ_smooth : ∀ q ∈ Q, ∀ r ∈ (q - 1).primeFactors, (r : ℝ) ≤ (Real.exp (Real.log (δ * Real.log (Real.log x) / 32) / δ)) ^ δ)
    (hcop_kM : Nat.Coprime k (∏ q ∈ Q, q))
    (hP_prime : ∀ p ∈ P, p.Prime)
    (hP_form : ∀ p ∈ P, ∃ d, d ∣ ∏ q ∈ Q, q ∧ p = d * k + 1)
    (hP_le : ∀ p ∈ P, (p : ℝ) ≤ Real.exp ((Real.log (Real.log x)) ^ 2))
    (hP_cop : ∀ p ∈ P, Nat.Coprime p (∏ q ∈ Q, q))
    (hP_sub_pos : 0 < P.card - Nat.floor (Real.log x / (Real.log (Real.log x)) ^ 2))
    (htP : Nat.floor (Real.log x / (Real.log (Real.log x)) ^ 2) ≤ P.card)
    (hP_log : (B0 - eps / 2) * (Real.log (Real.log x)) ^ 2 ≤
      Real.log ((P.card - Nat.floor (Real.log x / (Real.log (Real.log x)) ^ 2) : ℕ) : ℝ)) :
    x ^ (B0 - eps) ≤
      (((Finset.Icc 2 (Nat.floor x)).filter
        (fun n => ¬ n.Prime ∧ ∀ a ∈ Finset.Icc 1 n, Nat.Coprime a n → a ^ (n - 1) ≡ 1 [MOD n])).card : ℝ) := by
  set lx := Real.log x
  set llx := Real.log lx
  set lz := llx ^ 2
  set y := Real.exp (Real.log (δ * llx / 32) / δ)
  set t := Nat.floor (lx / lz)
  set R := (Finset.Icc 2 (Nat.floor (y ^ δ))).filter Nat.Prime
  set D := ∏ r ∈ R, (1 + ∑ q ∈ Q, (r ^ (q - 1).factorization r - 1))
  have hR_prime : ∀ r ∈ R, r.Prime := fun r hr => (Finset.mem_filter.mp hr).2
  have hsmooth_R : ∀ q ∈ Q, (q - 1).primeFactors ⊆ R := by
    intro q hq r hr
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrp.two_le, Nat.le_floor (hQ_smooth q hq r hr)⟩, hrp⟩
  have hD_le : (D : ℝ) ≤ lx ^ (1 / 2 : ℝ) :=
    c80_davenport_smooth_pow_bound hδ hx_ee hy_pow hy_pow_ge hy2 Q hQ_prime hQ_le hQ_smooth
  obtain ⟨ht_pos, hDt2, hD_small, hlog_t, ht_lo, ht_hi⟩ :=
    c87_target_5_D_and_t_bounds (t := t) (D := D) heps heps4 hlx_eq rfl hllx_ge hD_le rfl
  have hDt : D ≤ t := le_trans (Nat.le_add_right D 2) hDt2
  have hprod_le : ∀ T ⊆ P, T.card ≤ t → ((∏ p ∈ T, p : ℕ) : ℝ) ≤ x :=
    c87_prod_le_exp_of_card_le (by linarith) hlz_pos.le hP_le ((le_div_iff₀ hlz_pos).mp ht_hi)
  have hcard_bound :=
    c87_carmichael_count_of_prachar_primes hQ_prime hR_prime hsmooth_R hcop_kM
      hP_prime hP_form hP_cop hprod_le le_rfl hDt2 htP
  have hlog_budget : (B0 - eps) * lx + (t : ℝ) * Real.log (t : ℝ) ≤
      ((t - D : ℕ) : ℝ) * Real.log ((P.card - t : ℕ) : ℝ) :=
    c87_target_5_log_budget_real hB0 hB0_le heps hepsB hlx_pos hlz_pos ht_lo ht_hi
      hDt hD_small hP_log (Real.log_nonneg (by exact_mod_cast ht_pos)) hlog_t
  exact c80_carmichael_lower_of_log_budget hx1 hP_sub_pos ht_pos hDt hcard_bound hlog_budget

private lemma c90_target_5_Q_and_M {B δ η X0 ly lz : ℝ}
    (hB_lt : B < 1 / 2) (hδ : 0 < δ) (hη : 0 < η)
    (hly_lo : max 644 (4 / η) ≤ ly) (hly_lz : ly ≤ (1 - B) / 2 * lz)
    (hy_X0 : 5 * max 1 X0 ≤ Real.exp ly)
    (hSP_X : ∀ (X : ℝ), X0 ≤ X →
      (((Finset.Ioc (Nat.floor (2 * X)) (Nat.floor (5 * X))).filter
        (fun p => p.Prime ∧ ∀ q ∈ (p - 1).primeFactors, q ≤ Nat.floor (X ^ δ))).card : ℝ) ≥ X ^ (1 - η)) :
    let y := Real.exp ly
    let X := y / 5
    let Q := (Finset.Ioc (Nat.floor (2 * X)) (Nat.floor (5 * X))).filter
      (fun p => p.Prime ∧ ∀ r ∈ (p - 1).primeFactors, r ≤ Nat.floor (X ^ δ))
    (∀ q ∈ Q, q.Prime) ∧ (∀ q ∈ Q, q ≤ Nat.floor y) ∧
    (∀ q ∈ Q, ∀ r ∈ (q - 1).primeFactors, (r : ℝ) ≤ y ^ δ) ∧
    Squarefree (∏ q ∈ Q, q) ∧ 1 ≤ ∏ q ∈ Q, q ∧
    (∀ q ∈ (∏ q ∈ Q, q).primeFactors, (q : ℝ) ≤ (Real.exp lz) ^ ((1 - B) / 2)) ∧
    (∑ q ∈ (∏ q ∈ Q, q).primeFactors, (1 : ℝ) / (q : ℝ)) < (1 - B) / 32 ∧
    0 < Q.card ∧ (Q.card : ℝ) ≤ y ∧ (1 - 2 * η) * ly ≤ Real.log (Q.card : ℝ) := by
  intro y X Q
  have h5X : 5 * X = y := by dsimp only [X]; ring
  have hy_pos : 0 < y := Real.exp_pos ly
  have hX_pos : 0 < X := by dsimp only [X]; positivity
  have hQ_prime : ∀ q ∈ Q, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2.1
  have hQ_le : ∀ q ∈ Q, q ≤ Nat.floor y := fun q hq => by
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2; rwa [h5X] at this
  have hQ_smooth : ∀ q ∈ Q, ∀ r ∈ (q - 1).primeFactors, (r : ℝ) ≤ y ^ δ := fun q hq r hr => by
    have h1 : (r : ℝ) ≤ (Nat.floor (X ^ δ) : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.2 r hr
    exact le_trans h1 (le_trans (Nat.floor_le (Real.rpow_nonneg hX_pos.le δ))
      (Real.rpow_le_rpow hX_pos.le (by dsimp only [X]; linarith) hδ.le))
  obtain ⟨hM_sq, hM_pf, hM_pos⟩ := c80_squarefree_prod_primes Q hQ_prime
  have hM_pf_le : ∀ q ∈ (∏ q ∈ Q, q).primeFactors, (q : ℝ) ≤ (Real.exp lz) ^ ((1 - B) / 2) := by
    intro q hq; rw [hM_pf] at hq
    have h1 : (q : ℝ) ≤ y := le_trans (by exact_mod_cast hQ_le q hq) (Nat.floor_le hy_pos.le)
    rw [← Real.exp_mul]; exact le_trans h1 (Real.exp_le_exp.mpr (by linarith))
  have hly644 : 644 ≤ ly := le_trans (le_max_left _ _) hly_lo
  have hly_eta : 4 / η ≤ ly := le_trans (le_max_right _ _) hly_lo
  have hlog5 : Real.log 5 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)]
  have hlogX_eq : Real.log X = ly - Real.log 5 := by
    dsimp only [X, y]; rw [Real.log_div (Real.exp_pos ly).ne' (by norm_num), Real.log_exp]
  have hX60 : 60 ≤ X := by
    dsimp only [X, y]; linarith [Real.add_one_le_exp ly]
  have hM_recip : (∑ q ∈ (∏ q ∈ Q, q).primeFactors, (1 : ℝ) / (q : ℝ)) < (1 - B) / 32 := by
    rw [hM_pf]
    have h1 := c80_recip_sum_primes_le hX60 Q hQ_prime (Finset.filter_subset _ _)
    have h2 : 10 / Real.log X ≤ 10 / 640 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hX_ge_X0 : X0 ≤ X := by
    have : X0 ≤ max 1 X0 := le_max_right _ _
    dsimp only [X, y] at *; linarith
  have hQ_ge : X ^ (1 - η) ≤ (Q.card : ℝ) := hSP_X X hX_ge_X0
  have hQ_pos : 0 < Q.card := by
    have h0 : (0 : ℝ) < (Q.card : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hX_pos _) hQ_ge
    exact_mod_cast h0
  have hQ_card_le : (Q.card : ℝ) ≤ y := by
    have hsub : Q.card ≤ Nat.floor y := by
      calc Q.card ≤ (Finset.Ioc (Nat.floor (2 * X)) (Nat.floor (5 * X))).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ ≤ Nat.floor (5 * X) := by rw [Nat.card_Ioc]; omega
        _ = Nat.floor y := by rw [h5X]
    exact le_trans (by exact_mod_cast hsub) (Nat.floor_le hy_pos.le)
  have hQ_log : (1 - 2 * η) * ly ≤ Real.log (Q.card : ℝ) := by
    have h1 : Real.log (X ^ (1 - η)) ≤ Real.log (Q.card : ℝ) :=
      Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) hQ_ge
    rw [Real.log_rpow hX_pos, hlogX_eq] at h1
    have h4 : 4 ≤ η * ly := by rwa [div_le_iff₀ hη, mul_comm] at hly_eta
    have hlog5_nn : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
    nlinarith
  exact ⟨hQ_prime, hQ_le, hQ_smooth, hM_sq, hM_pos, hM_pf_le, hM_recip, hQ_pos, hQ_card_le, hQ_log⟩

private lemma c90_target_5_P_from_AP {B x3 ly lz : ℝ} {DB : ℕ} {Q : Finset ℕ}
    (hB : 0 < B) (hly_pos : 0 < ly) (hlz_pos : 0 < lz)
    (hx3_z : x3 ≤ Real.exp lz)
    (hQ_prime : ∀ q ∈ Q, q.Prime)
    (hQ_le : ∀ q ∈ Q, q ≤ Nat.floor (Real.exp ly))
    (hM_sq : Squarefree (∏ q ∈ Q, q)) (hM_pos : 1 ≤ ∏ q ∈ Q, q)
    (hM_pf_le : ∀ q ∈ (∏ q ∈ Q, q).primeFactors, (q : ℝ) ≤ (Real.exp lz) ^ ((1 - B) / 2))
    (hM_recip : (∑ q ∈ (∏ q ∈ Q, q).primeFactors, (1 : ℝ) / (q : ℝ)) < (1 - B) / 32)
    (hAP_B : ∀ (z : ℝ) (M : ℕ), x3 ≤ z → Squarefree M → 1 ≤ M →
      (∀ q ∈ M.primeFactors, (q : ℝ) ≤ z ^ ((1 - B) / 2)) →
      (∑ q ∈ M.primeFactors, (1 : ℝ) / (q : ℝ)) < (1 - B) / 32 →
      ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ z ^ (1 - B) ∧ Nat.Coprime k M ∧
        (((M.divisors.filter (fun d : ℕ => ((d * k + 1 : ℕ) : ℝ) ≤ z ∧ Nat.Prime (d * k + 1))).card : ℝ) ≥
          ((2 : ℝ) ^ (-(DB : ℤ) - 2) / Real.log z) *
            ((M.divisors.filter (fun d : ℕ => 1 ≤ d ∧ (d : ℝ) ≤ z ^ B)).card : ℝ))) :
    ∃ (k : ℕ) (P : Finset ℕ) (Dgood_card : ℕ),
      Nat.Coprime k (∏ q ∈ Q, q) ∧
      (∀ p ∈ P, p.Prime) ∧
      (∀ p ∈ P, ∃ d, d ∣ ∏ q ∈ Q, q ∧ p = d * k + 1) ∧
      (∀ p ∈ P, (p : ℝ) ≤ Real.exp lz) ∧
      (∀ p ∈ P, Nat.Coprime p (∏ q ∈ Q, q)) ∧
      Dgood_card ≤ P.card + Q.card ∧
      ((2 : ℝ) ^ (-(DB : ℤ) - 2) / lz) * ((Nat.choose Q.card (Nat.floor (B * lz / ly)) : ℕ) : ℝ) ≤
        (Dgood_card : ℝ) := by
  set z := Real.exp lz
  set M := ∏ q ∈ Q, q
  set s := Nat.floor (B * lz / ly)
  obtain ⟨k, hk1, _hk_le, hcop_kM, hDgood_ge⟩ := hAP_B z M hx3_z hM_sq hM_pos hM_pf_le hM_recip
  have hpr := c80_prachar_primes_from_divisors (z := z) hk1 Q hQ_prime
  dsimp only at hpr
  obtain ⟨hP_prime, hP_form, hP_le, hP_cop, hD_le⟩ := hpr
  have hQ_le_real : ∀ q ∈ Q, (q : ℝ) ≤ Real.exp ly := fun q hq =>
    le_trans (by exact_mod_cast hQ_le q hq) (Nat.floor_le (Real.exp_pos ly).le)
  have hs_pow : (Real.exp ly) ^ s ≤ z ^ B := by
    rw [← Real.exp_nat_mul, show z ^ B = Real.exp (lz * B) by rw [← Real.exp_mul]]
    apply Real.exp_le_exp.mpr
    have hs_le : (s : ℝ) ≤ B * lz / ly := Nat.floor_le (by positivity)
    have := (le_div_iff₀ hly_pos).mp hs_le
    linarith
  have hchoose_le : Nat.choose Q.card s ≤ (M.divisors.filter (fun d : ℕ => 1 ≤ d ∧ (d : ℝ) ≤ z ^ B)).card :=
    c80_divisors_count_ge_choose Q hQ_prime hQ_le_real hs_pow
  have hcoeff_nn : 0 ≤ (2 : ℝ) ^ (-(DB : ℤ) - 2) / lz := by
    exact div_nonneg (zpow_nonneg (by norm_num) _) hlz_pos.le
  rw [Real.log_exp] at hDgood_ge
  refine ⟨k, _, _, hcop_kM, hP_prime, hP_form, hP_le, hP_cop, hD_le, ?_⟩
  exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hchoose_le) hcoeff_nn) hDgood_ge

private lemma c90_target_5_s_bounds {B0 eps B η δ llx ly lz : ℝ} {Q_card : ℕ}
    (hB0 : 0 < B0) (hB0_le : B0 ≤ 1 / 2) (heps : 0 < eps) (hepsB : eps ≤ B0 / 2) (_heps4 : eps ≤ 1 / 4)
    (hB_eq : B = B0 - eps / 8) (hη_eq : η = eps / 16) (hδ_eq : δ = η / 8)
    (hlz_eq : lz = llx ^ 2) (hly_eq : ly = Real.log (δ * llx / 32) / δ)
    (hllx32 : 32 ≤ llx) (hllx_δ : (32 / δ) ^ 2 ≤ llx) (hllx_B0 : 8 / B0 ≤ llx)
    (hly_lo : max 644 (4 / η) ≤ ly) (hly_hi : ly ≤ llx / 32)
    (hQ_pos : 0 < Q_card) (hQ_log : (1 - 2 * η) * ly ≤ Real.log (Q_card : ℝ)) :
    let s := Nat.floor (B * lz / ly)
    0 < s ∧ B * lz / ly - 1 ≤ (s : ℝ) ∧ Real.log (s : ℝ) ≤ (η / 2) * ly ∧ 2 * s ≤ Q_card := by
  intro s
  have hB : 0 < B := by linarith
  have hB_le1 : B ≤ 1 := by linarith
  have hη : 0 < η := by linarith
  have hη_le : η ≤ 1 / 16 := by linarith
  have hδ : 0 < δ := by linarith
  have hly644 : 644 ≤ ly := le_trans (le_max_left _ _) hly_lo
  have hly_pos : 0 < ly := by linarith
  have hllx_pos : 0 < llx := by linarith
  have hB_ge : B0 / 2 ≤ B := by linarith
  have hB0_llx : 8 ≤ llx * B0 := (div_le_iff₀ hB0).mp hllx_B0
  have hBlz_ge : ly ≤ B * lz := by
    rw [hlz_eq]
    have h4 : 4 ≤ B * llx := by nlinarith only [hB_ge, hB0_llx, hllx_pos]
    have h1 : 4 * llx ≤ B * llx ^ 2 := by nlinarith only [h4, hllx_pos]
    linarith
  have hs_pos : 0 < s := Nat.floor_pos.mpr ((one_le_div hly_pos).mpr hBlz_ge)
  have hs_lo : B * lz / ly - 1 ≤ (s : ℝ) := (Nat.sub_one_lt_floor _).le
  have hs_le_lz : (s : ℝ) ≤ llx ^ 2 := by
    have h1 : (s : ℝ) ≤ B * lz / ly := Nat.floor_le (by rw [hlz_eq]; positivity)
    have hlz_nn : 0 ≤ lz := by rw [hlz_eq]; positivity
    have h2 : B * lz / ly ≤ lz := (div_le_iff₀ hly_pos).mpr (by nlinarith only [hB_le1, hlz_nn, hly644])
    linarith
  have harg_pos : 0 < δ * llx / 32 := by positivity
  have hsq : llx ≤ (δ * llx / 32) ^ 2 := by
    have hprod : (32 / δ) ^ 2 * (δ / 32) ^ 2 = 1 := by field_simp
    have h1 : 1 ≤ (δ / 32) ^ 2 * llx := by
      nlinarith only [hprod, mul_le_mul_of_nonneg_right hllx_δ (sq_nonneg (δ / 32))]
    have h2 : (δ * llx / 32) ^ 2 = ((δ / 32) ^ 2 * llx) * llx := by ring
    nlinarith only [h1, h2, hllx_pos]
  have hs_log : Real.log (s : ℝ) ≤ (η / 2) * ly := by
    have h1 : Real.log (s : ℝ) ≤ Real.log (llx ^ 2) := Real.log_le_log (by exact_mod_cast hs_pos) hs_le_lz
    have h2 : Real.log llx ≤ Real.log ((δ * llx / 32) ^ 2) := Real.log_le_log hllx_pos hsq
    rw [Real.log_pow] at h1 h2; push_cast at h1 h2
    have h3 : (η / 2) * ly = 4 * Real.log (δ * llx / 32) := by
      rw [hly_eq, hδ_eq]; field_simp; ring
    linarith
  have hs_half : 2 * s ≤ Q_card := by
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog_le : Real.log ((2 * s : ℕ) : ℝ) ≤ Real.log (Q_card : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by exact_mod_cast hs_pos.ne')]
      nlinarith only [hlog2, hs_log, hQ_log, hη_le, hly644]
    have hle : ((2 * s : ℕ) : ℝ) ≤ (Q_card : ℝ) :=
      (Real.log_le_log_iff (by exact_mod_cast Nat.mul_pos (by norm_num) hs_pos) (by exact_mod_cast hQ_pos)).mp hlog_le
    exact_mod_cast hle
  exact ⟨hs_pos, hs_lo, hs_log, hs_half⟩

private lemma c90_target_5_P_log_bound {B0 eps B η δ lx llx ly lz : ℝ} {DB Dgood_card P_card Q_card t : ℕ}
    (hB0 : 0 < B0) (hB0_le : B0 ≤ 1 / 2) (heps : 0 < eps) (hepsB : eps ≤ B0 / 2) (heps4 : eps ≤ 1 / 4)
    (hB_eq : B = B0 - eps / 8) (hη_eq : η = eps / 16) (hδ_eq : δ = η / 8)
    (hlx_eq : lx = Real.exp llx) (hlz_eq : lz = llx ^ 2) (hly_eq : ly = Real.log (δ * llx / 32) / δ)
    (hllx32 : 32 ≤ llx) (hllx_eps : 2048 / eps ≤ llx) (hllx_δ : (32 / δ) ^ 2 ≤ llx)
    (hllx_DB : 64 * ((DB : ℝ) + 3) / eps ≤ llx) (hllx_B0 : 8 / B0 ≤ llx)
    (hly_lo : max 644 (4 / η) ≤ ly) (hly_hi : ly ≤ llx / 32) (ht_hi : (t : ℝ) * lz ≤ lx)
    (hQ_pos : 0 < Q_card) (hQ_card_le : (Q_card : ℝ) ≤ Real.exp ly)
    (hQ_log : (1 - 2 * η) * ly ≤ Real.log (Q_card : ℝ))
    (hD_le : Dgood_card ≤ P_card + Q_card)
    (hD_ge : ((2 : ℝ) ^ (-(DB : ℤ) - 2) / lz) * ((Nat.choose Q_card (Nat.floor (B * lz / ly)) : ℕ) : ℝ) ≤ (Dgood_card : ℝ)) :
    0 < P_card - t ∧ t ≤ P_card ∧ (B0 - eps / 2) * lz ≤ Real.log ((P_card - t : ℕ) : ℝ) := by
  have hB : 0 < B := by linarith
  have hη : 0 < η := by linarith
  have hη_le : η ≤ 1 / 16 := by linarith
  have hly_eta : 4 / η ≤ ly := le_trans (le_max_right _ _) hly_lo
  have hllx_pos : 0 < llx := by linarith
  have hlz_pos : 0 < lz := by rw [hlz_eq]; positivity
  obtain ⟨hs_pos, hs_lo, hs_log, hs_half⟩ :=
    c90_target_5_s_bounds hB0 hB0_le heps hepsB heps4 hB_eq hη_eq hδ_eq hlz_eq hly_eq
      hllx32 hllx_δ hllx_B0 hly_lo hly_hi hQ_pos hQ_log
  set s := Nat.floor (B * lz / ly)
  have hchoose_log := c87_real_log_choose_lower hB hη hη_le hly_eta hlz_pos hQ_pos hQ_log hs_pos hs_lo hs_log hs_half
  have hchoose_pos : 0 < Nat.choose Q_card s := Nat.choose_pos (by omega)
  have hcoeff_pos : 0 < (2 : ℝ) ^ (-(DB : ℤ) - 2) / lz := div_pos (zpow_pos (by norm_num) _) hlz_pos
  have hD_pos : 0 < Dgood_card := by
    have : (0 : ℝ) < (Dgood_card : ℝ) := lt_of_lt_of_le (mul_pos hcoeff_pos (by exact_mod_cast hchoose_pos)) hD_ge
    exact_mod_cast this
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog_llx : Real.log llx ≤ llx := by linarith [Real.log_le_sub_one_of_pos hllx_pos]
  have hDB_llx : 64 * ((DB : ℝ) + 3) ≤ llx * eps := (div_le_iff₀ heps).mp hllx_DB
  have heps_llx : 2048 ≤ llx * eps := (div_le_iff₀ heps).mp hllx_eps
  have hB0_llx : 8 ≤ llx * B0 := (div_le_iff₀ hB0).mp hllx_B0
  have hD_log : Real.log ((2 : ℝ) ^ (-(DB : ℤ) - 2) / lz) + Real.log ((Nat.choose Q_card s : ℕ) : ℝ) ≤ Real.log (Dgood_card : ℝ) := by
    rw [← Real.log_mul hcoeff_pos.ne' (by exact_mod_cast hchoose_pos.ne')]
    exact Real.log_le_log (mul_pos hcoeff_pos (by exact_mod_cast hchoose_pos)) hD_ge
  have hcoeff_log : Real.log ((2 : ℝ) ^ (-(DB : ℤ) - 2) / lz) = (-(DB : ℝ) - 2) * Real.log 2 - 2 * Real.log llx := by
    rw [Real.log_div (zpow_pos (by norm_num) _).ne' hlz_pos.ne', Real.log_zpow, hlz_eq, Real.log_pow]
    push_cast; ring
  have hbig : (B0 - eps / 2) * lz + Real.log 2 ≤ Real.log (Dgood_card : ℝ) := by
    rw [hcoeff_log] at hD_log
    have hDB_le : ((DB : ℝ) + 3) * Real.log 2 ≤ (DB : ℝ) + 3 := by
      nlinarith only [hlog2, Nat.cast_nonneg (α := ℝ) DB]
    have hly_nn : 0 ≤ ly := by linarith [le_max_left 644 (4 / η)]
    have hllx_sq : llx ≤ llx ^ 2 := by nlinarith only [hllx32]
    have hllx_eps_sq : llx * eps ≤ eps * llx ^ 2 := by nlinarith only [hllx_sq, heps]
    have h1 : (DB : ℝ) + 3 ≤ (eps / 64) * lz := by rw [hlz_eq]; linarith
    have h2 : llx ≤ (eps / 2048) * lz := by rw [hlz_eq]; nlinarith only [heps_llx, hllx_pos]
    have h3 : B0 - 5 / 16 * eps ≤ B * (1 - 3 * η) := by nlinarith only [hB_eq, hη_eq, hB0_le, heps]
    have h3z : (B0 - 5 / 16 * eps) * lz ≤ B * (1 - 3 * η) * lz := mul_le_mul_of_nonneg_right h3 hlz_pos.le
    have hly_term : (1 - 3 * η) * ly ≤ ly := by nlinarith only [hη, hly_nn]
    linarith
  have hsmall : Real.log (2 * ((Q_card : ℝ) + (t : ℝ))) ≤ (B0 - eps / 2) * lz := by
    have hQ_lx : (Q_card : ℝ) ≤ lx := le_trans hQ_card_le (by rw [hlx_eq]; exact Real.exp_le_exp.mpr (by linarith))
    have ht_lx : (t : ℝ) ≤ lx := by
      have : 1 ≤ lz := by rw [hlz_eq]; nlinarith only [hllx32]
      nlinarith only [ht_hi, this, Nat.cast_nonneg (α := ℝ) t]
    have hsum : 2 * ((Q_card : ℝ) + (t : ℝ)) ≤ 4 * Real.exp llx := by rw [← hlx_eq]; linarith
    have hpos : 0 < 2 * ((Q_card : ℝ) + (t : ℝ)) := by positivity
    have h1 : Real.log (2 * ((Q_card : ℝ) + (t : ℝ))) ≤ Real.log (4 * Real.exp llx) := Real.log_le_log hpos hsum
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
    have hlog4 : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hB0_eps_llx : 6 ≤ (B0 - eps / 2) * llx := by nlinarith only [hB0_llx, hepsB, hllx_pos]
    have h2 : 6 * llx ≤ (B0 - eps / 2) * lz := by rw [hlz_eq]; nlinarith only [hB0_eps_llx, hllx_pos]
    linarith
  exact c87_dgood_to_P_log hQ_pos hD_pos hD_le hsmall hbig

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
  intro B0 hB0 hB0_half hSP hAP ε hε
  set eps := min ε (min (B0 / 2) (1 / 4)) with heps_def
  set B := B0 - eps / 8 with hB_def
  set η := eps / 16 with hη_def
  set δ := η / 8 with hδ_def
  have heps : 0 < eps := lt_min hε (lt_min (by linarith) (by norm_num))
  have heps_ε : eps ≤ ε := min_le_left _ _
  have hepsB : eps ≤ B0 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have heps4 : eps ≤ 1 / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hB_pos : 0 < B := by linarith
  have hB_lt : B < B0 := by linarith
  have hB_lt_half : B < 1 / 2 := by linarith
  have hη_pos : 0 < η := by linarith
  have hδ_pos : 0 < δ := by linarith
  have hδ_lt : δ < 1 / 4 := by linarith
  obtain ⟨X0, hSP_X⟩ := hSP δ hδ_pos hδ_lt η hη_pos
  obtain ⟨x3, DB, hAP_B⟩ := hAP B hB_pos hB_lt
  obtain ⟨llx0, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    c88_exists_llx0 (B0 := B0) (eps := eps) (δ := δ) (η := η) (X0 := X0) (x3 := x3) (DB := DB)
  refine ⟨Real.exp (Real.exp llx0), fun x hx => ?_⟩
  have hsc := c89_target_5_scale_setup hB0 heps hδ_pos hη_pos h1 h4 h7 h8 hx
  dsimp only at hsc
  obtain ⟨hllx, hx1, hx_ee, hlx_pos, hlx_eq, hlz_pos, hy_X0, hy2, hly_lo, hly_hi,
    hlx_x3, hlx_le_z, ht_hi, _ht_lo, hy_pow, hy_pow_ge⟩ := hsc
  set lx := Real.log x
  set llx := Real.log lx
  set lz := llx ^ 2
  set ly := Real.log (δ * llx / 32) / δ
  have hllx32 : 32 ≤ llx := le_trans h1 hllx
  have hly_lz : ly ≤ (1 - B) / 2 * lz := by
    have hB14 : 1 / 4 ≤ (1 - B) / 2 := by linarith
    have hllx_q : llx / 32 ≤ 1 / 4 * llx ^ 2 := by nlinarith only [hllx32]
    have hlz_nn : 0 ≤ lz := by positivity
    nlinarith only [hB14, hllx_q, hlz_nn, hly_hi]
  have hQM := c90_target_5_Q_and_M hB_lt_half hδ_pos hη_pos hly_lo hly_lz hy_X0 hSP_X
  dsimp only at hQM
  obtain ⟨hQ_prime, hQ_le, hQ_smooth, hM_sq, hM_pos, hM_pf_le, hM_recip, hQ_pos, hQ_card_le, hQ_log⟩ := hQM
  have hx3_z : x3 ≤ Real.exp lz := le_trans (le_max_right 1 x3) (le_trans hlx_x3 hlx_le_z)
  have hly_pos : 0 < ly := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hly_lo)
  obtain ⟨k, P, Dgood_card, hcop_kM, hP_prime, hP_form, hP_le, hP_cop, hD_le, hD_ge⟩ :=
    c90_target_5_P_from_AP hB_pos hly_pos hlz_pos hx3_z hQ_prime hQ_le hM_sq hM_pos hM_pf_le hM_recip hAP_B
  obtain ⟨hP_sub_pos, htP, hP_log⟩ :=
    c90_target_5_P_log_bound hB0 hB0_half heps hepsB heps4 hB_def hη_def hδ_def hlx_eq rfl rfl
      hllx32 (le_trans h2 hllx) (le_trans h3 hllx) (le_trans h5 hllx) (le_trans h6 hllx)
      hly_lo hly_hi ht_hi hQ_pos hQ_card_le hQ_log hD_le hD_ge
  have hllx_ge : max 32 (2048 / eps) ≤ llx := max_le hllx32 (le_trans h2 hllx)
  have hcount := c89_target_5_count_at_x hB0 (by linarith) heps hepsB heps4 hδ_pos hx1 hx_ee
    hlx_pos hlx_eq hlz_pos hllx_ge hy_pow hy_pow_ge hy2 hQ_prime hQ_le hQ_smooth
    hcop_kM hP_prime hP_form hP_le hP_cop hP_sub_pos htP hP_log
  exact le_trans (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)) hcount

private lemma c91_rpow_sub_one_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    α * (n : ℝ) ^ (α - 1) ≤ (n : ℝ) ^ α - ((n - 1 : ℕ) : ℝ) ^ α := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1 : 0 ≤ ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by positivity
  have hw : α + (1 - α) = 1 := by ring
  have hgm := Real.geom_mean_le_arith_mean2_weighted hα0.le (by linarith) h1 zero_le_one hw
  rw [Real.one_rpow, mul_one, Real.div_rpow (by positivity) hn_pos.le] at hgm
  have hmul := mul_le_mul_of_nonneg_right hgm (Real.rpow_nonneg hn_pos.le α)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hn_pos α).ne'] at hmul
  have hrhs : (α * (((n - 1 : ℕ) : ℝ) / (n : ℝ)) + (1 - α) * 1) * (n : ℝ) ^ α =
      (n : ℝ) ^ α - α * (n : ℝ) ^ (α - 1) := by
    rw [hcast, Real.rpow_sub hn_pos, Real.rpow_one]
    field_simp
    ring
  linarith

private lemma c91_sum_rpow_pred_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ (α - 1) ≤ (M : ℝ) ^ α / α := by
  have htel : ∑ n ∈ Finset.Icc 1 M, (((n : ℝ) ^ α) - ((n - 1 : ℕ) : ℝ) ^ α) = (M : ℝ) ^ α := by
    induction M with
    | zero => simp [Real.zero_rpow hα0.ne']
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih]
      simp
  have hsum : ∑ n ∈ Finset.Icc 1 M, α * (n : ℝ) ^ (α - 1) ≤ (M : ℝ) ^ α := by
    rw [← htel]
    exact Finset.sum_le_sum (fun n hn => c91_rpow_sub_one_le hα0 hα1 n (Finset.mem_Icc.mp hn).1)
  rw [← Finset.mul_sum] at hsum
  exact (le_div_iff₀ hα0).2 (by linarith)

private lemma c91_abel_sum_inv_le {f : ℕ → ℝ} {θ C : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hC : 0 ≤ C)
    (hA : ∀ n : ℕ, 1 ≤ n → ∑ d ∈ Finset.Icc 1 n, f d ≤ C * (n : ℝ) ^ (1 + θ)) (M : ℕ) (hM : 1 ≤ M) :
    ∑ d ∈ Finset.Icc 1 M, f d / (d : ℝ) ≤ C * (1 + 1 / θ) * (M : ℝ) ^ θ := by
  let A : ℕ → ℝ := fun n => ∑ d ∈ Finset.Icc 1 n, f d
  have habel : ∀ m : ℕ, 1 ≤ m →
      ∑ d ∈ Finset.Icc 1 m, f d / (d : ℝ) =
        A m / (m : ℝ) + ∑ n ∈ Finset.Icc 1 (m - 1), A n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · simp [A]
      · have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
        rw [Finset.sum_Icc_succ_top (Nat.succ_pos (k + 1)), ih hk1]
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
        simp only [Nat.add_sub_cancel]
        rw [hIcc, Finset.sum_insert hnotmem]
        have hAk : A (k + 2) = A (k + 1) + f (k + 2) := by
          simp only [A, Finset.sum_Icc_succ_top (Nat.succ_pos (k + 1))]
        rw [hAk]
        ring
  rw [habel M hM]
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have h1 : A M / (M : ℝ) ≤ C * (M : ℝ) ^ θ := by
    rw [div_le_iff₀ hMpos]
    calc A M ≤ C * (M : ℝ) ^ (1 + θ) := hA M hM
      _ = C * (M : ℝ) ^ θ * (M : ℝ) := by
        rw [Real.rpow_add hMpos, Real.rpow_one]; ring
  have h2 : ∑ n ∈ Finset.Icc 1 (M - 1), A n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) ≤
      C * ∑ n ∈ Finset.Icc 1 (M - 1), (n : ℝ) ^ (θ - 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hdiff_nn : 0 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
      have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      exact sub_nonneg.mpr (one_div_le_one_div_of_le hn_pos this)
    have hdiff_le : 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((n : ℝ) * (n : ℝ)) := by
      have h1 : 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) = 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      rw [h1]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ n) hn_pos.le)
    calc A n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))
        ≤ (C * (n : ℝ) ^ (1 + θ)) * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (hA n hn1) hdiff_nn
      _ ≤ (C * (n : ℝ) ^ (1 + θ)) * (1 / ((n : ℝ) * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hdiff_le (by positivity)
      _ = C * (n : ℝ) ^ (θ - 1) := by
          have hr : (n : ℝ) ^ (1 + θ) * (1 / ((n : ℝ) * (n : ℝ))) = (n : ℝ) ^ (θ - 1) := by
            rw [Real.rpow_add hn_pos, Real.rpow_one, Real.rpow_sub hn_pos, Real.rpow_one]
            field_simp
          rw [mul_assoc, hr]
  have h3 : ∑ n ∈ Finset.Icc 1 (M - 1), (n : ℝ) ^ (θ - 1) ≤ (M : ℝ) ^ θ / θ := by
    calc ∑ n ∈ Finset.Icc 1 (M - 1), (n : ℝ) ^ (θ - 1)
        ≤ ((M - 1 : ℕ) : ℝ) ^ θ / θ := c91_sum_rpow_pred_le hθ0 hθ1 (M - 1)
      _ ≤ (M : ℝ) ^ θ / θ := by
          gcongr
          exact_mod_cast Nat.sub_le M 1
  have h23 : ∑ n ∈ Finset.Icc 1 (M - 1), A n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) ≤
      C * ((M : ℝ) ^ θ / θ) := le_trans h2 (mul_le_mul_of_nonneg_left h3 hC)
  linarith [show C * (1 + 1 / θ) * (M : ℝ) ^ θ = C * (M : ℝ) ^ θ + C * ((M : ℝ) ^ θ / θ) by ring]

private lemma c91_F2_split_le {x Y : ℝ} (hx : 2 ≤ x) (hY : 0 < Y) :
    (∑ p ∈ (Finset.Icc 3 (Nat.floor x)).filter Nat.Prime,
      (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ)) ≤
    (∑ d ∈ Finset.Icc 1 (Nat.floor Y),
      (((Finset.Icc 3 (2 ^ d)).filter (fun q => q.Prime ∧ orderOf (2 : ZMod q) = d)).card : ℝ) / (d : ℝ)) +
    x / Y := by
  let P := (Finset.Icc 3 (Nat.floor x)).filter Nat.Prime
  let M := Nat.floor Y
  have hsplit : ∑ p ∈ P, (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ) =
      (∑ p ∈ P.filter (fun p => orderOf (2 : ZMod p) ≤ M), (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ)) +
      (∑ p ∈ P.filter (fun p => ¬ orderOf (2 : ZMod p) ≤ M), (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not P (fun p => orderOf (2 : ZMod p) ≤ M) _).symm
  rw [hsplit]
  have hsmall : ∑ p ∈ P.filter (fun p => orderOf (2 : ZMod p) ≤ M), (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ) ≤
      ∑ d ∈ Finset.Icc 1 M,
        (((Finset.Icc 3 (2 ^ d)).filter (fun q => q.Prime ∧ orderOf (2 : ZMod q) = d)).card : ℝ) / (d : ℝ) := by
    have hmaps : ∀ p ∈ P.filter (fun p => orderOf (2 : ZMod p) ≤ M),
        orderOf (2 : ZMod p) ∈ Finset.Icc 1 M := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp
      refine Finset.mem_Icc.mpr ⟨?_, hp.2⟩
      have hodd : Odd p := hp.1.2.odd_of_ne_two (by omega)
      exact c1_orderOf_two_pos p hp.1.1.1 hodd
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_le_sum
    intro d hd
    have hsub : (P.filter (fun p => orderOf (2 : ZMod p) ≤ M)).filter (fun p => orderOf (2 : ZMod p) = d) ⊆
        (Finset.Icc 3 (2 ^ d)).filter (fun q => q.Prime ∧ orderOf (2 : ZMod q) = d) := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      have hle : p ≤ 2 ^ orderOf (2 : ZMod p) - 1 := c1_prime_le_mersenne_of_orderOf hp.1.1.2 hp.1.1.1.1
      rw [hp.2] at hle
      exact ⟨⟨hp.1.1.1.1, le_trans hle (Nat.sub_le _ _)⟩, hp.1.1.2, hp.2⟩
    have heq : ∑ p ∈ (P.filter (fun p => orderOf (2 : ZMod p) ≤ M)).filter (fun p => orderOf (2 : ZMod p) = d),
        (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ) =
        (((P.filter (fun p => orderOf (2 : ZMod p) ≤ M)).filter (fun p => orderOf (2 : ZMod p) = d)).card : ℝ) / (d : ℝ) := by
      rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])]
      simp [div_eq_mul_inv]
    rw [heq]
    have hd_pos : (0 : ℝ) ≤ (d : ℝ) := by positivity
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hd_pos
  have hlarge : ∑ p ∈ P.filter (fun p => ¬ orderOf (2 : ZMod p) ≤ M), (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ) ≤ x / Y := by
    have hterm : ∀ p ∈ P.filter (fun p => ¬ orderOf (2 : ZMod p) ≤ M),
        (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ) ≤ 1 / Y := by
      intro p hp
      have hgt : M < orderOf (2 : ZMod p) := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2
      have hYlt : Y < (orderOf (2 : ZMod p) : ℝ) := by
        have h1 : Y < (M : ℝ) + 1 := Nat.lt_floor_add_one Y
        have h2 : (M : ℝ) + 1 ≤ (orderOf (2 : ZMod p) : ℝ) := by exact_mod_cast hgt
        linarith
      exact one_div_le_one_div_of_le hY hYlt.le
    have hcard : ((P.filter (fun p => ¬ orderOf (2 : ZMod p) ≤ M)).card : ℝ) ≤ x := by
      have hsub : P.filter (fun p => ¬ orderOf (2 : ZMod p) ≤ M) ⊆ Finset.Icc 1 (Nat.floor x) := by
        intro p hp
        simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
        omega
      have hc : (P.filter (fun p => ¬ orderOf (2 : ZMod p) ≤ M)).card ≤ Nat.floor x := by
        calc (P.filter (fun p => ¬ orderOf (2 : ZMod p) ≤ M)).card
            ≤ (Finset.Icc 1 (Nat.floor x)).card := Finset.card_le_card hsub
          _ = Nat.floor x := by simp
      exact le_trans (Nat.cast_le.mpr hc) (Nat.floor_le (by linarith))
    calc ∑ p ∈ P.filter (fun p => ¬ orderOf (2 : ZMod p) ≤ M), (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ)
        ≤ ∑ _p ∈ P.filter (fun p => ¬ orderOf (2 : ZMod p) ≤ M), (1 : ℝ) / Y := Finset.sum_le_sum hterm
      _ = ((P.filter (fun p => ¬ orderOf (2 : ZMod p) ≤ M)).card : ℝ) * (1 / Y) := by simp
      _ ≤ x * (1 / Y) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = x / Y := by ring
  exact add_le_add hsmall hlarge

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
  constructor
  · intro θ Cθ hθ0 hθ3 hCθ hFS
    refine ⟨Cθ * (1 + 1 / θ) + 1, by positivity, ?_⟩
    intro x hx
    have hx1 : (1 : ℝ) ≤ x := by linarith
    have hx0 : (0 : ℝ) < x := by linarith
    let Y : ℝ := x ^ ((3 : ℝ) / 4)
    have hY1 : 1 ≤ Y := Real.one_le_rpow hx1 (by norm_num)
    have hY0 : 0 < Y := by linarith
    have hM1 : 1 ≤ Nat.floor Y := Nat.le_floor (by simpa using hY1)
    have hA : ∀ n : ℕ, 1 ≤ n →
        ∑ d ∈ Finset.Icc 1 n,
          (((Finset.Icc 3 (2 ^ d)).filter (fun q => q.Prime ∧ orderOf (2 : ZMod q) = d)).card : ℝ) ≤
        Cθ * (n : ℝ) ^ (1 + θ) := by
      intro n hn
      rcases eq_or_lt_of_le hn with rfl | hn2
      · simp only [Finset.Icc_self, Finset.sum_singleton, pow_one, Nat.cast_one, Real.one_rpow, mul_one]
        have hempty : (Finset.Icc 3 2).filter (fun q => q.Prime ∧ orderOf (2 : ZMod q) = 1) = ∅ := by
          simp
        rw [hempty]
        simp [hCθ.le]
      · have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        have hfl := hFS (n : ℝ) h2n
        rwa [Nat.floor_natCast] at hfl
    have hsplit := c91_F2_split_le hx hY0
    have habel := c91_abel_sum_inv_le hθ0 (by linarith) hCθ.le hA (Nat.floor Y) hM1
    have hMY : ((Nat.floor Y : ℕ) : ℝ) ^ θ ≤ x ^ ((1 : ℝ) / 4) := by
      calc ((Nat.floor Y : ℕ) : ℝ) ^ θ
          ≤ Y ^ θ := Real.rpow_le_rpow (by positivity) (Nat.floor_le hY0.le) hθ0.le
        _ = x ^ (((3 : ℝ) / 4) * θ) := (Real.rpow_mul hx0.le _ _).symm
        _ ≤ x ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hxY : x / Y = x ^ ((1 : ℝ) / 4) := by
      rw [show x = x ^ (1 : ℝ) from (Real.rpow_one x).symm]
      rw [← Real.rpow_sub hx0]
      norm_num
    calc (∑ p ∈ (Finset.Icc 3 (Nat.floor x)).filter Nat.Prime,
            (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ))
        ≤ (∑ d ∈ Finset.Icc 1 (Nat.floor Y),
            (((Finset.Icc 3 (2 ^ d)).filter (fun q => q.Prime ∧ orderOf (2 : ZMod q) = d)).card : ℝ) / (d : ℝ)) +
          x / Y := hsplit
      _ ≤ Cθ * (1 + 1 / θ) * ((Nat.floor Y : ℕ) : ℝ) ^ θ + x ^ ((1 : ℝ) / 4) := by
          rw [hxY]; linarith
      _ ≤ Cθ * (1 + 1 / θ) * x ^ ((1 : ℝ) / 4) + x ^ ((1 : ℝ) / 4) := by
          have hc : 0 ≤ Cθ * (1 + 1 / θ) := by positivity
          linarith [mul_le_mul_of_nonneg_left hMY hc]
      _ = (Cθ * (1 + 1 / θ) + 1) * x ^ ((1 : ℝ) / 4) := by ring
  · intro hErdos ε hε
    let ε' : ℝ := min ε 1 / 2
    have hε'0 : 0 < ε' := by positivity
    have hε'1 : ε' ≤ 1 := by
      dsimp only [ε']
      have : min ε 1 ≤ 1 := min_le_right ε 1
      linarith
    have hε'le : ε' ≤ ε := by
      dsimp only [ε']
      have : min ε 1 ≤ ε := min_le_left ε 1
      linarith
    obtain ⟨Cε, hCε, hbd⟩ := hErdos ε' hε'0
    refine ⟨Cε / ε' + 1, by positivity, ?_⟩
    intro x hx
    have hx1 : (1 : ℝ) ≤ x := by linarith
    have hx0 : (0 : ℝ) < x := by linarith
    let Y : ℝ := x ^ (1 - ε')
    have hY1 : 1 ≤ Y := Real.one_le_rpow hx1 (by linarith)
    have hY0 : 0 < Y := by linarith
    have hsplit := c91_F2_split_le hx hY0
    have hsmall : ∑ d ∈ Finset.Icc 1 (Nat.floor Y),
        (((Finset.Icc 3 (2 ^ d)).filter (fun q => q.Prime ∧ orderOf (2 : ZMod q) = d)).card : ℝ) / (d : ℝ) ≤
        Cε * (((Nat.floor Y : ℕ) : ℝ) ^ ε' / ε') := by
      calc ∑ d ∈ Finset.Icc 1 (Nat.floor Y),
            (((Finset.Icc 3 (2 ^ d)).filter (fun q => q.Prime ∧ orderOf (2 : ZMod q) = d)).card : ℝ) / (d : ℝ)
          ≤ ∑ d ∈ Finset.Icc 1 (Nat.floor Y), Cε * (d : ℝ) ^ (ε' - 1) := by
            apply Finset.sum_le_sum
            intro d hd
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
            have hd0 : (0 : ℝ) < (d : ℝ) := by positivity
            calc (((Finset.Icc 3 (2 ^ d)).filter (fun q => q.Prime ∧ orderOf (2 : ZMod q) = d)).card : ℝ) / (d : ℝ)
                ≤ (Cε * (d : ℝ) ^ ε') / (d : ℝ) := div_le_div_of_nonneg_right (hbd d hd1) hd0.le
              _ = Cε * (d : ℝ) ^ (ε' - 1) := by
                  rw [Real.rpow_sub hd0, Real.rpow_one]; ring
        _ = Cε * ∑ d ∈ Finset.Icc 1 (Nat.floor Y), (d : ℝ) ^ (ε' - 1) := (Finset.mul_sum _ _ _).symm
        _ ≤ Cε * (((Nat.floor Y : ℕ) : ℝ) ^ ε' / ε') :=
            mul_le_mul_of_nonneg_left (c91_sum_rpow_pred_le hε'0 hε'1 (Nat.floor Y)) hCε.le
    have hMY : ((Nat.floor Y : ℕ) : ℝ) ^ ε' ≤ x ^ ε := by
      calc ((Nat.floor Y : ℕ) : ℝ) ^ ε'
          ≤ Y ^ ε' := Real.rpow_le_rpow (by positivity) (Nat.floor_le hY0.le) hε'0.le
        _ = x ^ ((1 - ε') * ε') := (Real.rpow_mul hx0.le _ _).symm
        _ ≤ x ^ ε := Real.rpow_le_rpow_of_exponent_le hx1 (by nlinarith)
    have hxY : x / Y ≤ x ^ ε := by
      have heq : x / Y = x ^ ε' := by
        calc x / Y = x ^ (1 : ℝ) / x ^ (1 - ε') := by rw [Real.rpow_one]
          _ = x ^ (1 - (1 - ε')) := by rw [← Real.rpow_sub hx0]
          _ = x ^ ε' := by rw [show (1 : ℝ) - (1 - ε') = ε' by ring]
      rw [heq]
      exact Real.rpow_le_rpow_of_exponent_le hx1 hε'le
    calc (∑ p ∈ (Finset.Icc 3 (Nat.floor x)).filter Nat.Prime,
            (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ))
        ≤ (∑ d ∈ Finset.Icc 1 (Nat.floor Y),
            (((Finset.Icc 3 (2 ^ d)).filter (fun q => q.Prime ∧ orderOf (2 : ZMod q) = d)).card : ℝ) / (d : ℝ)) +
          x / Y := hsplit
      _ ≤ Cε * (((Nat.floor Y : ℕ) : ℝ) ^ ε' / ε') + x ^ ε := add_le_add hsmall hxY
      _ = (Cε / ε') * ((Nat.floor Y : ℕ) : ℝ) ^ ε' + x ^ ε := by ring
      _ ≤ (Cε / ε') * x ^ ε + x ^ ε := by
          have hc : 0 ≤ Cε / ε' := by positivity
          linarith [mul_le_mul_of_nonneg_left hMY hc]
      _ = (Cε / ε' + 1) * x ^ ε := by ring

private lemma c91_semiprime_mul_inj {r s r' s' : ℕ}
    (hr : r.Prime) (hr' : r'.Prime) (hs' : s'.Prime)
    (hrs' : r < s') (h : r * s = r' * s') :
    r = r' ∧ s = s' := by
  have hdvd : r ∣ r' * s' := ⟨s, h.symm⟩
  rcases hr.dvd_mul.mp hdvd with hrr' | hrs'_dvd
  · have heq : r = r' := (hr'.eq_one_or_self_of_dvd r hrr').resolve_left hr.ne_one
    rw [heq] at h
    exact ⟨heq, mul_left_cancel₀ hr'.ne_zero h⟩
  · have heq : r = s' := (hs'.eq_one_or_self_of_dvd r hrs'_dvd).resolve_left hr.ne_one
    omega

private lemma c91_semiprime_add_one_inj {B r s r' s' : ℕ}
    (hr : r.Prime) (hr' : r'.Prime) (hs' : s'.Prime)
    (hrB : r ≤ B) (hBs' : B < s') (h : r * s + 1 = r' * s' + 1) :
    r = r' ∧ s = s' :=
  c91_semiprime_mul_inj hr hr' hs' (by omega) (by omega)

private lemma c91_corridor_product_bounds {x : ℝ} (hx : 0 ≤ x) {r s : ℕ}
    (hr1 : Nat.floor ((1 / 2 : ℝ) * Real.sqrt x) < r)
    (hr2 : r ≤ Nat.floor ((7 / 10 : ℝ) * Real.sqrt x))
    (hs1 : Nat.floor ((7 / 10 : ℝ) * Real.sqrt x) < s)
    (hs2 : s ≤ Nat.floor (Real.sqrt x)) :
    (7 / 20 : ℝ) * x < (r : ℝ) * (s : ℝ) ∧ (r : ℝ) * (s : ℝ) ≤ (7 / 10 : ℝ) * x := by
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx
  have hsq_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have h1_nn : 0 ≤ (1 / 2 : ℝ) * Real.sqrt x := mul_nonneg (by norm_num) hsq_nn
  have h2_nn : 0 ≤ (7 / 10 : ℝ) * Real.sqrt x := mul_nonneg (by norm_num) hsq_nn
  have hr_gt : (1 / 2 : ℝ) * Real.sqrt x < (r : ℝ) := by
    have ha : (1 / 2 : ℝ) * Real.sqrt x < (Nat.floor ((1 / 2 : ℝ) * Real.sqrt x) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hb : (Nat.floor ((1 / 2 : ℝ) * Real.sqrt x) : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hr1
    linarith
  have hr_le : (r : ℝ) ≤ (7 / 10 : ℝ) * Real.sqrt x :=
    le_trans (Nat.cast_le.mpr hr2) (Nat.floor_le h2_nn)
  have hs_gt : (7 / 10 : ℝ) * Real.sqrt x < (s : ℝ) := by
    have ha : (7 / 10 : ℝ) * Real.sqrt x < (Nat.floor ((7 / 10 : ℝ) * Real.sqrt x) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hb : (Nat.floor ((7 / 10 : ℝ) * Real.sqrt x) : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hs1
    linarith
  have hs_le : (s : ℝ) ≤ Real.sqrt x :=
    le_trans (Nat.cast_le.mpr hs2) (Nat.floor_le hsq_nn)
  have h1 : (7 / 20 : ℝ) * x < (r : ℝ) * (s : ℝ) := by
    have hs_pos : (0 : ℝ) < (s : ℝ) := lt_of_le_of_lt h2_nn hs_gt
    have hmul : ((1 / 2 : ℝ) * Real.sqrt x) * ((7 / 10 : ℝ) * Real.sqrt x) < (r : ℝ) * (s : ℝ) :=
      calc ((1 / 2 : ℝ) * Real.sqrt x) * ((7 / 10 : ℝ) * Real.sqrt x)
          ≤ ((1 / 2 : ℝ) * Real.sqrt x) * (s : ℝ) := mul_le_mul_of_nonneg_left hs_gt.le h1_nn
        _ < (r : ℝ) * (s : ℝ) := mul_lt_mul_of_pos_right hr_gt hs_pos
    have heq : ((1 / 2 : ℝ) * Real.sqrt x) * ((7 / 10 : ℝ) * Real.sqrt x) = (7 / 20 : ℝ) * x := by
      calc ((1 / 2 : ℝ) * Real.sqrt x) * ((7 / 10 : ℝ) * Real.sqrt x)
          = (7 / 20 : ℝ) * (Real.sqrt x * Real.sqrt x) := by ring
        _ = (7 / 20 : ℝ) * x := by rw [hsq]
    linarith
  have h2 : (r : ℝ) * (s : ℝ) ≤ (7 / 10 : ℝ) * x := by
    have hmul : (r : ℝ) * (s : ℝ) ≤ ((7 / 10 : ℝ) * Real.sqrt x) * Real.sqrt x :=
      mul_le_mul hr_le hs_le (Nat.cast_nonneg s) h2_nn
    have heq : ((7 / 10 : ℝ) * Real.sqrt x) * Real.sqrt x = (7 / 10 : ℝ) * x := by
      calc ((7 / 10 : ℝ) * Real.sqrt x) * Real.sqrt x
          = (7 / 10 : ℝ) * (Real.sqrt x * Real.sqrt x) := by ring
        _ = (7 / 10 : ℝ) * x := by rw [hsq]
    linarith
  exact ⟨h1, h2⟩

private lemma c92_sqrt_ge_exp8 {x : ℝ} (hx : Real.exp 16 ≤ x) : Real.exp 8 ≤ Real.sqrt x := by
  have h0 : (0 : ℝ) ≤ Real.exp 8 := by positivity
  rw [← Real.sqrt_sq h0]
  apply Real.sqrt_le_sqrt
  rw [sq, ← Real.exp_add]
  norm_num at *
  exact hx

private lemma c93_exp8_gt_2500 : (2500 : ℝ) < Real.exp 8 := by
  have h1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    exact h
  have h2 : (8 / 3 : ℝ) ^ 8 ≤ Real.exp 1 ^ 8 := by gcongr
  have h3 : Real.exp 1 ^ 8 = Real.exp 8 := by
    rw [← Real.exp_nat_mul]
    norm_num
  linarith [show (2500 : ℝ) < (8 / 3 : ℝ) ^ 8 by norm_num]

private lemma c93_corridor_r_bounds {x : ℝ} (hx : Real.exp 16 ≤ x) {r s : ℕ}
    (hr1 : Nat.floor ((1 / 2 : ℝ) * Real.sqrt x) < r)
    (hr2 : r ≤ Nat.floor ((7 / 10 : ℝ) * Real.sqrt x))
    (hs1 : Nat.floor ((7 / 10 : ℝ) * Real.sqrt x) < s)
    (hs2 : s ≤ Nat.floor (Real.sqrt x)) :
    (1 / 2 : ℝ) * Real.sqrt x < r ∧ (r : ℝ) ≤ (7 / 10 : ℝ) * Real.sqrt x ∧
    (7 / 10 : ℝ) * Real.sqrt x < s ∧ (s : ℝ) ≤ Real.sqrt x ∧ 1000 < r ∧ r < s := by
  have hu : (2500 : ℝ) < Real.sqrt x := lt_of_lt_of_le c93_exp8_gt_2500 (c92_sqrt_ge_exp8 hx)
  have hr_lo : (1 / 2 : ℝ) * Real.sqrt x < (r : ℝ) := by
    have h1 : (Nat.floor ((1 / 2 : ℝ) * Real.sqrt x) : ℝ) + 1 ≤ (r : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hr1
    have h2 : (1 / 2 : ℝ) * Real.sqrt x < (Nat.floor ((1 / 2 : ℝ) * Real.sqrt x) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    linarith
  have hr_hi : (r : ℝ) ≤ (7 / 10 : ℝ) * Real.sqrt x := by
    have h1 : (r : ℝ) ≤ (Nat.floor ((7 / 10 : ℝ) * Real.sqrt x) : ℝ) := by exact_mod_cast hr2
    have h2 : (Nat.floor ((7 / 10 : ℝ) * Real.sqrt x) : ℝ) ≤ (7 / 10 : ℝ) * Real.sqrt x :=
      Nat.floor_le (by linarith)
    linarith
  have hs_lo : (7 / 10 : ℝ) * Real.sqrt x < (s : ℝ) := by
    have h1 : (Nat.floor ((7 / 10 : ℝ) * Real.sqrt x) : ℝ) + 1 ≤ (s : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hs1
    have h2 : (7 / 10 : ℝ) * Real.sqrt x < (Nat.floor ((7 / 10 : ℝ) * Real.sqrt x) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    linarith
  have hs_hi : (s : ℝ) ≤ Real.sqrt x := by
    have h1 : (s : ℝ) ≤ (Nat.floor (Real.sqrt x) : ℝ) := by exact_mod_cast hs2
    have h2 : (Nat.floor (Real.sqrt x) : ℝ) ≤ Real.sqrt x := Nat.floor_le (by linarith)
    linarith
  have hr_1000 : 1000 < r := by
    have : (1000 : ℝ) < (r : ℝ) := by linarith
    exact_mod_cast this
  exact ⟨hr_lo, hr_hi, hs_lo, hs_hi, hr_1000, lt_of_le_of_lt hr2 hs1⟩

private lemma c93_fiber_card {r : ℕ} (hr : 0 < r) (S0 : Finset ℕ) :
    (S0.image (fun s => r * s + 1)).card = S0.card := by
  apply Finset.card_image_of_injective
  intro s1 s2 h
  have hmul : r * s1 = r * s2 := Nat.add_right_cancel h
  exact Nat.eq_of_mul_eq_mul_left hr hmul

private lemma c93_log_x_lt {x : ℝ} (hx : Real.exp 16 ≤ x) :
    Real.log x < (10 / 7 : ℝ) * x ^ ((1 / 4 : ℝ)) := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 16) hx
  have ht_pos : 0 < x ^ ((1 / 8 : ℝ)) := Real.rpow_pos_of_pos hx0 _
  have hlog : Real.log x = 8 * Real.log (x ^ ((1 / 8 : ℝ))) := by
    rw [Real.log_rpow hx0]; ring
  have hle : Real.log (x ^ ((1 / 8 : ℝ))) ≤ x ^ ((1 / 8 : ℝ)) - 1 :=
    Real.log_le_sub_one_of_pos ht_pos
  have hsq : (x ^ ((1 / 8 : ℝ))) ^ 2 = x ^ ((1 / 4 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hx0)]; norm_num
  have ht_ge : Real.exp 2 ≤ x ^ ((1 / 8 : ℝ)) := by
    have h1 : (Real.exp 16) ^ ((1 / 8 : ℝ)) ≤ x ^ ((1 / 8 : ℝ)) :=
      Real.rpow_le_rpow (le_of_lt (Real.exp_pos 16)) hx (by norm_num)
    rw [← Real.exp_mul] at h1
    norm_num at h1
    exact h1
  have he2 : (7 : ℝ) < Real.exp 2 := by
    have h1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      exact h
    have h2 : (8 / 3 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := by gcongr
    have h3 : Real.exp 1 ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [show (7 : ℝ) < (8 / 3 : ℝ) ^ 2 by norm_num]
  have ht7 : (7 : ℝ) < x ^ ((1 / 8 : ℝ)) := lt_of_lt_of_le he2 ht_ge
  nlinarith

private lemma c93_corridor_geometry {x : ℝ} (hx : Real.exp 16 ≤ x) {r s : ℕ}
    (hr1 : Nat.floor ((1 / 2 : ℝ) * Real.sqrt x) < r)
    (hr2 : r ≤ Nat.floor ((7 / 10 : ℝ) * Real.sqrt x))
    (hs1 : Nat.floor ((7 / 10 : ℝ) * Real.sqrt x) < s)
    (hs2 : s ≤ Nat.floor (Real.sqrt x)) :
    Real.sqrt x < ((r * s + 1 : ℕ) : ℝ) ∧ ((r * s + 1 : ℕ) : ℝ) ≤ x ∧
    x ^ ((1 / 4 : ℝ)) < (r : ℝ) ∧ (r : ℝ) ≤ x ^ ((3 / 4 : ℝ)) / Real.log x ∧
    x ^ ((1 / 4 : ℝ)) < (s : ℝ) ∧ (s : ℝ) < x ^ ((3 / 4 : ℝ)) := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 16) hx
  have hu : (2500 : ℝ) < Real.sqrt x := lt_of_lt_of_le c93_exp8_gt_2500 (c92_sqrt_ge_exp8 hx)
  have hbd := c93_corridor_r_bounds hx hr1 hr2 hs1 hs2
  have hprod := c91_corridor_product_bounds (le_of_lt hx0) hr1 hr2 hs1 hs2
  have hq_lo : Real.sqrt x < ((r * s + 1 : ℕ) : ℝ) := by
    have hu2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx0)
    push_cast; nlinarith [hprod.1, hu, hu2]
  have hq_hi : ((r * s + 1 : ℕ) : ℝ) ≤ x := by
    have hu2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx0)
    push_cast; nlinarith [hprod.2, hu, hu2]
  have hx14 : x ^ ((1 / 4 : ℝ)) = Real.sqrt (Real.sqrt x) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hx0)]; norm_num
  have hx34 : x ^ ((3 / 4 : ℝ)) = Real.sqrt x * x ^ ((1 / 4 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]; norm_num
  have hsu_pos : 0 < x ^ ((1 / 4 : ℝ)) := Real.rpow_pos_of_pos hx0 _
  have hsu2 : x ^ ((1 / 4 : ℝ)) * x ^ ((1 / 4 : ℝ)) = Real.sqrt x := by
    rw [hx14]; exact Real.mul_self_sqrt (by linarith)
  have hsu50 : (50 : ℝ) < x ^ ((1 / 4 : ℝ)) := by nlinarith [hsu_pos, hsu2, hu]
  have hr_lo14 : x ^ ((1 / 4 : ℝ)) < (r : ℝ) := by nlinarith [hbd.1, hsu2, hsu50]
  have hs_lo14 : x ^ ((1 / 4 : ℝ)) < (s : ℝ) := by nlinarith [hbd.2.2.1, hsu2, hsu50]
  have hs_hi34 : (s : ℝ) < x ^ ((3 / 4 : ℝ)) := by rw [hx34]; nlinarith [hbd.2.2.2.1, hu, hsu50]
  have hlog_pos : 0 < Real.log x := by
    have h16 : (16 : ℝ) ≤ Real.log x := by
      rw [← Real.log_exp 16]; exact Real.log_le_log (Real.exp_pos 16) hx
    linarith
  have hr_hi34 : (r : ℝ) ≤ x ^ ((3 / 4 : ℝ)) / Real.log x := by
    rw [le_div_iff₀ hlog_pos, hx34]
    have hlt := c93_log_x_lt hx
    nlinarith [hbd.2.1, hlt, hlog_pos, hu]
  exact ⟨hq_lo, hq_hi, hr_lo14, hr_hi34, hs_lo14, hs_hi34⟩

private lemma c94_fiber_disjoint {B : ℕ} {R1 S1 : Finset ℕ}
    (hR : ∀ r ∈ R1, r.Prime ∧ r ≤ B) (hS : ∀ s ∈ S1, s.Prime ∧ B < s) :
    (R1 : Set ℕ).PairwiseDisjoint (fun r => S1.image (fun s => r * s + 1)) := by
  intro r₁ hr₁ r₂ hr₂ hne
  change Disjoint (S1.image (fun s => r₁ * s + 1)) (S1.image (fun s => r₂ * s + 1))
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rcases Finset.mem_image.mp hp₁ with ⟨s₁, _hs₁, rfl⟩
  rcases Finset.mem_image.mp hp₂ with ⟨s₂, hs₂, h_eq⟩
  exact hne (c91_semiprime_add_one_inj (hR r₁ hr₁).1 (hR r₂ hr₂).1 (hS s₂ hs₂).1
    (hR r₁ hr₁).2 (hS s₂ hs₂).2 h_eq.symm).1

private lemma c95_div_log_mono {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b) :
    a / Real.log a ≤ b / Real.log b := by
  have ha0 : 0 < a := lt_of_lt_of_le (Real.exp_pos 1) ha
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  have h1a : 1 ≤ Real.log a := by
    have h := Real.log_le_log (Real.exp_pos 1) ha
    rwa [Real.log_exp] at h
  have h1b : 1 ≤ Real.log b := le_trans h1a (Real.log_le_log ha0 hab)
  have hba : Real.log b - Real.log a ≤ (b - a) / a := by
    rw [← Real.log_div hb0.ne' ha0.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    have hEq : b / a - 1 = (b - a) / a := by field_simp
    linarith
  have hmul : a * Real.log b ≤ b * Real.log a := by
    have h2 : a * (Real.log b - Real.log a) ≤ b - a := by
      have h3 := mul_le_mul_of_nonneg_left hba ha0.le
      have hEq : a * ((b - a) / a) = b - a := by field_simp
      linarith
    nlinarith
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  exact hmul

private lemma c95_corridor_index_subset {B : ℕ} {R1 S1 : Finset ℕ}
    (hR : ∀ r ∈ R1, r.Prime ∧ r ≤ B) (hS : ∀ s ∈ S1, s.Prime ∧ B < s)
    {s : ℕ} (hs : s ∈ S1) :
    (R1.biUnion (fun r => S1.image (fun t => r * t + 1))).filter (fun q => q ≡ 1 [MOD s]) ⊆
      R1.image (fun r => r * s + 1) := by
  intro q hq
  rw [Finset.mem_filter, Finset.mem_biUnion] at hq
  rcases hq with ⟨⟨r, hr, hqF⟩, hmod⟩
  rw [Finset.mem_image] at hqF ⊢
  rcases hqF with ⟨t, ht, rfl⟩
  have hsdvd : s ∣ r * t := by
    have h2 : s ∣ (r * t + 1) - 1 := by
      have hle : 1 ≤ r * t + 1 := Nat.le_add_left 1 (r * t)
      exact (Nat.modEq_iff_dvd' hle).1 hmod.symm
    simpa using h2
  have hs_prime : s.Prime := (hS s hs).1
  have hr_prime : r.Prime := (hR r hr).1
  have ht_prime : t.Prime := (hS t ht).1
  have hst : s = t := by
    rcases hs_prime.dvd_mul.1 hsdvd with hsr | hst_dvd
    · exfalso
      have hle : s ≤ r := Nat.le_of_dvd hr_prime.pos hsr
      have hlt : r < s := lt_of_le_of_lt (hR r hr).2 (hS s hs).2
      omega
    · exact (Nat.prime_dvd_prime_iff_eq hs_prime ht_prime).1 hst_dvd
  exact ⟨r, hr, by rw [hst]⟩

private lemma c95_corridor_bt_bound {x z : ℝ} (hx : Real.exp 16 ≤ x) {m : ℕ}
    (hm1 : (1 / 2 : ℝ) * Real.sqrt x < (m : ℝ)) (hm2 : (m : ℝ) ≤ Real.sqrt x)
    (hm_prime : m.Prime) (hz : (m : ℝ) < z) {S : Finset ℕ}
    (hS_card : (S.card : ℝ) ≤ Real.sqrt x / (12 * Real.log x))
    (hS_lb : ∀ q ∈ S, (7 / 20 : ℝ) * x < (q : ℝ)) :
    ((S.filter (fun (q : ℕ) => (q : ℝ) ≤ z)).card : ℝ) <
      2 * z / ((Nat.totient m : ℝ) * Real.log (z / (m : ℝ))) := by
  classical
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 16) hx
  have hsq : Real.exp 8 ≤ Real.sqrt x := c92_sqrt_ge_exp8 hx
  have hexp8 : (2500 : ℝ) < Real.exp 8 := c93_exp8_gt_2500
  have hsq_pos : 0 < Real.sqrt x := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have htot_pos : (0 : ℝ) < (Nat.totient m : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hm_prime.pos
  have htot_lt : (Nat.totient m : ℝ) < (m : ℝ) := by
    rw [Nat.totient_prime hm_prime]
    have : (m - 1 : ℕ) < m := Nat.sub_lt hm_prime.pos Nat.one_pos
    exact_mod_cast this
  have hzm_gt1 : 1 < z / (m : ℝ) := (one_lt_div hm_pos).2 hz
  have hlog_zm_pos : 0 < Real.log (z / (m : ℝ)) := Real.log_pos hzm_gt1
  have hlogx_ge : 16 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 16) hx
    rwa [Real.log_exp] at h
  have hlogx_pos : 0 < Real.log x := by linarith
  by_cases hcase : z ≤ (7 / 20 : ℝ) * x
  · have hempty : S.filter (fun (q : ℕ) => (q : ℝ) ≤ z) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro q hq hqz
      linarith [hS_lb q hq]
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    exact div_pos (by linarith) (mul_pos htot_pos hlog_zm_pos)
  · have hcase' : (7 / 20 : ℝ) * x < z := lt_of_not_ge hcase
    have hsq2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    have ha_ge_e : Real.exp 1 ≤ ((7 / 20 : ℝ) * x) / (m : ℝ) := by
      have h1 : (7 / 20 : ℝ) * Real.sqrt x ≤ ((7 / 20 : ℝ) * x) / (m : ℝ) := by
        rw [le_div_iff₀ hm_pos]
        nlinarith
      have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      linarith
    have hab : ((7 / 20 : ℝ) * x) / (m : ℝ) ≤ z / (m : ℝ) :=
      div_le_div_of_nonneg_right hcase'.le hm_pos.le
    have hmono := c95_div_log_mono ha_ge_e hab
    have hlog_a_le : Real.log (((7 / 20 : ℝ) * x) / (m : ℝ)) ≤ Real.log x := by
      apply Real.log_le_log (div_pos (by linarith) hm_pos)
      rw [div_le_iff₀ hm_pos]
      nlinarith
    have hlog_a_pos : 0 < Real.log (((7 / 20 : ℝ) * x) / (m : ℝ)) := by
      have h := Real.log_le_log (Real.exp_pos 1) ha_ge_e
      rw [Real.log_exp] at h
      linarith
    have hstep1 : ((7 / 20 : ℝ) * x / (m : ℝ)) / Real.log x ≤ (z / (m : ℝ)) / Real.log (z / (m : ℝ)) :=
      le_trans (div_le_div_of_nonneg_left (div_nonneg (by linarith) hm_pos.le) hlog_a_pos hlog_a_le) hmono
    have hstep2 : (7 / 10 : ℝ) * Real.sqrt x / Real.log x ≤ 2 * z / ((m : ℝ) * Real.log (z / (m : ℝ))) := by
      have h3 : (7 / 20 : ℝ) * Real.sqrt x / Real.log x ≤ ((7 / 20 : ℝ) * x / (m : ℝ)) / Real.log x := by
        apply div_le_div_of_nonneg_right _ hlogx_pos.le
        rw [le_div_iff₀ hm_pos]
        nlinarith
      have h4 := le_trans h3 hstep1
      have h5 : 2 * ((z / (m : ℝ)) / Real.log (z / (m : ℝ))) = 2 * z / ((m : ℝ) * Real.log (z / (m : ℝ))) := by
        field_simp
      have h6 : 2 * ((7 / 20 : ℝ) * Real.sqrt x / Real.log x) = (7 / 10 : ℝ) * Real.sqrt x / Real.log x := by
        ring
      linarith
    have hstep3 : 2 * z / ((m : ℝ) * Real.log (z / (m : ℝ))) < 2 * z / ((Nat.totient m : ℝ) * Real.log (z / (m : ℝ))) := by
      apply div_lt_div_of_pos_left (by linarith) (mul_pos htot_pos hlog_zm_pos)
      exact mul_lt_mul_of_pos_right htot_lt hlog_zm_pos
    have hcard_le : ((S.filter (fun (q : ℕ) => (q : ℝ) ≤ z)).card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le S _
    have hsmall : Real.sqrt x / (12 * Real.log x) < (7 / 10 : ℝ) * Real.sqrt x / Real.log x := by
      have h1 : Real.sqrt x / (12 * Real.log x) = (1 / 12 : ℝ) * (Real.sqrt x / Real.log x) := by ring
      have h2 : (7 / 10 : ℝ) * Real.sqrt x / Real.log x = (7 / 10 : ℝ) * (Real.sqrt x / Real.log x) := by ring
      have hpos : 0 < Real.sqrt x / Real.log x := div_pos hsq_pos hlogx_pos
      nlinarith
    linarith

private lemma c95_K_bounds {x : ℝ} (hx : Real.exp 16 ≤ x) :
    let K : ℕ := Nat.floor (Real.sqrt x / (12 * Real.log x))
    15 ≤ K ∧ (K : ℝ) ≤ Real.sqrt x / (12 * Real.log x) ∧
      (7 : ℝ) * Real.sqrt x / (90 * Real.log x) < (K : ℝ) := by
  intro K
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 16) hx
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hlogx_ge : 16 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 16) hx
    rwa [Real.log_exp] at h
  have hlogx_pos : 0 < Real.log x := by linarith
  have hdiv_ge : (15 : ℝ) ≤ Real.sqrt x / (12 * Real.log x) := by
    have hsq_ge : Real.exp 8 ≤ Real.sqrt x := c92_sqrt_ge_exp8 hx
    have hmono := c95_div_log_mono (show Real.exp 1 ≤ Real.exp 8 by exact Real.exp_le_exp.2 (by norm_num)) hsq_ge
    rw [Real.log_exp] at hmono
    have hlog_sq : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx0.le
    rw [hlog_sq] at hmono
    have hexp8_2900 : (2900 : ℝ) < Real.exp 8 := by
      have h1 : (2.71828 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h8 : Real.exp 8 = (Real.exp 1) ^ 8 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h8]
      have hpow : (2.71828 : ℝ) ^ 8 < (Real.exp 1) ^ 8 := by gcongr
      norm_num at hpow ⊢
      linarith
    have h2 : Real.exp 8 / 8 ≤ 2 * Real.sqrt x / Real.log x := by
      have : Real.sqrt x / (Real.log x / 2) = 2 * Real.sqrt x / Real.log x := by ring
      linarith
    have h3 : (15 : ℝ) ≤ Real.exp 8 / 192 := by linarith
    have h4 : Real.sqrt x / (12 * Real.log x) = (2 * Real.sqrt x / Real.log x) / 24 := by ring
    linarith
  have hK_ge : 15 ≤ K := Nat.le_floor hdiv_ge
  have hK_le : (K : ℝ) ≤ Real.sqrt x / (12 * Real.log x) := Nat.floor_le (by positivity)
  have hK_gt : Real.sqrt x / (12 * Real.log x) - 1 < (K : ℝ) := Nat.sub_one_lt_floor _
  refine ⟨hK_ge, hK_le, ?_⟩
  have h7 : (7 : ℝ) * Real.sqrt x / (90 * Real.log x) = (14 / 15 : ℝ) * (Real.sqrt x / (12 * Real.log x)) := by ring
  linarith

private lemma c96_corridor_cyclo_and_sum {x : ℝ} (hx : Real.exp 16 ≤ x)
    {R0 S0 : Finset ℕ}
    (hR_sub : R0 ⊆ (Finset.Ioc (Nat.floor ((1 / 2 : ℝ) * Real.sqrt x))
      (Nat.floor ((7 / 10 : ℝ) * Real.sqrt x))).filter Nat.Prime)
    (hS_sub : S0 ⊆ (Finset.Ioc (Nat.floor ((7 / 10 : ℝ) * Real.sqrt x))
      (Nat.floor (Real.sqrt x))).filter Nat.Prime)
    (hR_card : R0.card = Nat.floor (Real.sqrt x / (12 * Real.log x)))
    (hS_card : S0.card = Nat.floor (Real.sqrt x / (12 * Real.log x))) :
    let F : ℕ → Finset ℕ := fun r => S0.image (fun s => r * s + 1)
    let U : Finset ℕ := R0.biUnion F
    (∀ r ∈ R0, ∑ q ∈ F r, Real.log (q : ℝ) < (r : ℝ) * Real.log 2) ∧
    (U.card : ℝ) < x / Real.log x ∧
    Real.sqrt x / (120 * (Real.log x) ^ 2) < ∑ r ∈ R0, ((F r).card : ℝ) / (r : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 16) hx
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hlog_ge : (16 : ℝ) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 16) hx; rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log x := by linarith
  have hK := c95_K_bounds hx
  set K : ℕ := Nat.floor (Real.sqrt x / (12 * Real.log x))
  have hR_mem : ∀ r ∈ R0, (1 / 2 : ℝ) * Real.sqrt x < (r : ℝ) ∧ (r : ℝ) ≤ (7 / 10 : ℝ) * Real.sqrt x := by
    intro r hr
    have hmem := Finset.mem_filter.mp (hR_sub hr)
    have hI := Finset.mem_Ioc.mp hmem.1
    exact ⟨Nat.lt_of_floor_lt hI.1, le_trans (Nat.cast_le.mpr hI.2) (Nat.floor_le (by positivity))⟩
  have hS_mem : ∀ s ∈ S0, Nat.floor ((7 / 10 : ℝ) * Real.sqrt x) < s ∧ s ≤ Nat.floor (Real.sqrt x) := by
    intro s hs; exact Finset.mem_Ioc.mp (Finset.mem_filter.mp (hS_sub hs)).1
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    have hr_b := hR_mem r hr
    have hr_pos : 0 < r := by
      have : (0 : ℝ) < (r : ℝ) := by linarith
      exact_mod_cast this
    have hF_card : (S0.image (fun s => r * s + 1)).card = K := by
      rw [c93_fiber_card hr_pos S0, hS_card]
    have hlog_le : ∀ q ∈ S0.image (fun s => r * s + 1), Real.log (q : ℝ) ≤ Real.log x := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨s, hs, rfl⟩
      have hIr := Finset.mem_Ioc.mp (Finset.mem_filter.mp (hR_sub hr)).1
      have hIs := hS_mem s hs
      have hgeom := c93_corridor_geometry hx hIr.1 hIr.2 hIs.1 hIs.2
      exact Real.log_le_log (by positivity) hgeom.2.1
    have hsum_le : ∑ q ∈ S0.image (fun s => r * s + 1), Real.log (q : ℝ) ≤ (K : ℝ) * Real.log x := by
      calc ∑ q ∈ S0.image (fun s => r * s + 1), Real.log (q : ℝ)
          ≤ ∑ _q ∈ S0.image (fun s => r * s + 1), Real.log x := Finset.sum_le_sum hlog_le
        _ = (K : ℝ) * Real.log x := by simp only [Finset.sum_const, nsmul_eq_mul, hF_card]
    have hKlog : (K : ℝ) * Real.log x ≤ Real.sqrt x / 12 := by
      have := mul_le_mul_of_nonneg_right hK.2.1 hlog_pos.le
      calc (K : ℝ) * Real.log x ≤ Real.sqrt x / (12 * Real.log x) * Real.log x := this
        _ = Real.sqrt x / 12 := by field_simp
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith
  · have hU_le : (R0.biUnion (fun r => S0.image (fun s => r * s + 1))).card ≤ K * K := by
      calc (R0.biUnion (fun r => S0.image (fun s => r * s + 1))).card
          ≤ ∑ r ∈ R0, (S0.image (fun s => r * s + 1)).card := Finset.card_biUnion_le
        _ ≤ ∑ _r ∈ R0, K := Finset.sum_le_sum fun r _ => by
            calc (S0.image (fun s => r * s + 1)).card ≤ S0.card := Finset.card_image_le
              _ = K := hS_card
        _ = K * K := by simp only [Finset.sum_const, smul_eq_mul, hR_card]
    have hU_r : ((R0.biUnion (fun r => S0.image (fun s => r * s + 1))).card : ℝ) ≤ (K : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast hU_le
    have hK2 : (K : ℝ) ^ 2 ≤ x / (144 * (Real.log x) ^ 2) := by
      have h1 : (K : ℝ) ^ 2 ≤ (Real.sqrt x / (12 * Real.log x)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg K) hK.2.1 2
      have h2 : (Real.sqrt x / (12 * Real.log x)) ^ 2 = x / (144 * (Real.log x) ^ 2) := by
        rw [div_pow, Real.sq_sqrt hx_pos.le]; ring
      linarith
    have hdiv : x / (144 * (Real.log x) ^ 2) < x / Real.log x := by
      apply div_lt_div_of_pos_left hx_pos hlog_pos
      nlinarith
    linarith
  · have hterm : ∀ r ∈ R0, (K : ℝ) / ((7 / 10 : ℝ) * Real.sqrt x) ≤
        ((S0.image (fun s => r * s + 1)).card : ℝ) / (r : ℝ) := by
      intro r hr
      have hr_b := hR_mem r hr
      have hr_pos : 0 < r := by
        have : (0 : ℝ) < (r : ℝ) := by linarith
        exact_mod_cast this
      rw [c93_fiber_card hr_pos S0, hS_card]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg K) (by positivity) hr_b.2
    have hsum_ge : (K : ℝ) * ((K : ℝ) / ((7 / 10 : ℝ) * Real.sqrt x)) ≤
        ∑ r ∈ R0, ((S0.image (fun s => r * s + 1)).card : ℝ) / (r : ℝ) := by
      calc (K : ℝ) * ((K : ℝ) / ((7 / 10 : ℝ) * Real.sqrt x))
          = ∑ _r ∈ R0, (K : ℝ) / ((7 / 10 : ℝ) * Real.sqrt x) := by
            simp only [Finset.sum_const, nsmul_eq_mul, hR_card]
        _ ≤ ∑ r ∈ R0, ((S0.image (fun s => r * s + 1)).card : ℝ) / (r : ℝ) := Finset.sum_le_sum hterm
    have hK_sq : ((7 : ℝ) * Real.sqrt x / (90 * Real.log x)) ^ 2 < (K : ℝ) ^ 2 :=
      sq_lt_sq' (by linarith [hK.2.2, show (0 : ℝ) ≤ (7 : ℝ) * Real.sqrt x / (90 * Real.log x) by positivity]) hK.2.2
    have hK_alg : Real.sqrt x / (120 * (Real.log x) ^ 2) < (K : ℝ) * ((K : ℝ) / ((7 / 10 : ℝ) * Real.sqrt x)) := by
      have h1 : (K : ℝ) * ((K : ℝ) / ((7 / 10 : ℝ) * Real.sqrt x)) = (K : ℝ) ^ 2 / ((7 / 10 : ℝ) * Real.sqrt x) := by ring
      rw [h1]
      have h2 : ((7 : ℝ) * Real.sqrt x / (90 * Real.log x)) ^ 2 / ((7 / 10 : ℝ) * Real.sqrt x) <
          (K : ℝ) ^ 2 / ((7 / 10 : ℝ) * Real.sqrt x) :=
        div_lt_div_of_pos_right hK_sq (by positivity)
      have h3 : ((7 : ℝ) * Real.sqrt x / (90 * Real.log x)) ^ 2 / ((7 / 10 : ℝ) * Real.sqrt x) =
          (7 : ℝ) * Real.sqrt x / (810 * (Real.log x) ^ 2) := by
        field_simp; ring
      have h4 : Real.sqrt x / (120 * (Real.log x) ^ 2) < (7 : ℝ) * Real.sqrt x / (810 * (Real.log x) ^ 2) := by
        have hpos : 0 < Real.sqrt x / (Real.log x) ^ 2 := by positivity
        have : Real.sqrt x / (120 * (Real.log x) ^ 2) = (1 / 120 : ℝ) * (Real.sqrt x / (Real.log x) ^ 2) := by ring
        have : (7 : ℝ) * Real.sqrt x / (810 * (Real.log x) ^ 2) = (7 / 810 : ℝ) * (Real.sqrt x / (Real.log x) ^ 2) := by ring
        nlinarith
      linarith
    linarith

private lemma c97_stirling_f_diff {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    0 ≤ (b * Real.log b - b + (1 / 2 : ℝ) * Real.log b) -
        (a * Real.log a - a + (1 / 2 : ℝ) * Real.log a) ∧
    (b * Real.log b - b + (1 / 2 : ℝ) * Real.log b) -
        (a * Real.log a - a + (1 / 2 : ℝ) * Real.log a) ≤
      (Real.log b + 1 / (2 * b)) * (b - a) := by
  let f : ℝ → ℝ := fun s => s * Real.log s - s + (1 / 2 : ℝ) * Real.log s
  let g : ℝ → ℝ := fun s => Real.log s + 1 / (2 * s)
  have hf : ∀ t ∈ Set.Ici (1 : ℝ), HasDerivAt f (g t) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have hd1 : HasDerivAt (fun s : ℝ => s * Real.log s) (1 * Real.log t + t * t⁻¹) t :=
      (hasDerivAt_id' t).mul (Real.hasDerivAt_log ht0)
    have hd2 : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * Real.log s) ((1 / 2 : ℝ) * t⁻¹) t :=
      (Real.hasDerivAt_log ht0).const_mul (1 / 2 : ℝ)
    have hsum : HasDerivAt f ((1 * Real.log t + t * t⁻¹) - 1 + (1 / 2 : ℝ) * t⁻¹) t :=
      (hd1.sub (hasDerivAt_id' t)).add hd2
    refine hsum.congr_deriv ?_
    show (1 * Real.log t + t * t⁻¹) - 1 + (1 / 2 : ℝ) * t⁻¹ = Real.log t + 1 / (2 * t)
    field_simp
    ring
  have hg : ∀ t ∈ Set.Ici (1 : ℝ), HasDerivAt g ((2 * t - 1) / (2 * t ^ 2)) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have h2t : 2 * t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have hd1 : HasDerivAt (fun s : ℝ => Real.log s) t⁻¹ t := Real.hasDerivAt_log ht0
    have hd2 : HasDerivAt (fun s : ℝ => 1 / (2 * s)) ((0 * (2 * t) - 1 * 2) / (2 * t) ^ 2) t := by
      have ha' : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t (1 : ℝ)
      have hb' : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
        simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
      exact ha'.div hb' h2t
    refine (hd1.add hd2).congr_deriv ?_
    field_simp
    ring
  have hg_mono : MonotoneOn g (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · exact fun t ht => (hg t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hg t (Set.Ioi_subset_Ici_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hg t (Set.Ioi_subset_Ici_self ht)).deriv]
      have ht1 : 1 < t := ht
      have hnum : 0 ≤ 2 * t - 1 := by linarith
      positivity
  have hf_mono : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · exact fun t ht => (hf t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hf t (Set.Ioi_subset_Ici_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hf t (Set.Ioi_subset_Ici_self ht)).deriv]
      have ht1 : 1 < t := ht
      have hl : 0 ≤ Real.log t := Real.log_nonneg (le_of_lt ht1)
      show 0 ≤ Real.log t + 1 / (2 * t)
      positivity
  let h : ℝ → ℝ := fun s => g b * s - f s
  have hup_mono : MonotoneOn h (Set.Icc 1 b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 1 b)
    · intro t ht
      have h1 : HasDerivAt (fun s : ℝ => g b * s) (g b) t := by
        simpa using (hasDerivAt_id' t).const_mul (g b)
      exact (h1.sub (hf t ht.1)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have h1 : HasDerivAt (fun s : ℝ => g b * s) (g b) t := by
        simpa using (hasDerivAt_id' t).const_mul (g b)
      exact (h1.sub (hf t (le_of_lt ht.1))).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have h1 : HasDerivAt (fun s : ℝ => g b * s) (g b) t := by
        simpa using (hasDerivAt_id' t).const_mul (g b)
      have hsub : HasDerivAt h (g b - g t) t := h1.sub (hf t (le_of_lt ht.1))
      rw [hsub.deriv]
      have hle := hg_mono (Set.mem_Ici.mpr (le_of_lt ht.1)) (Set.mem_Ici.mpr (le_trans ha hab))
        (le_of_lt ht.2)
      linarith
  have h1 := hf_mono ha (le_trans ha hab) hab
  have h2 := hup_mono ⟨ha, hab⟩ ⟨le_trans ha hab, le_rfl⟩ hab
  change 0 ≤ f b - f a ∧ f b - f a ≤ g b * (b - a)
  exact ⟨by linarith, by linarith⟩

private lemma c97_log_one_add_bounds {u : ℝ} (hu : 0 ≤ u) :
    2 * u / (2 + u) ≤ Real.log (1 + u) ∧
    Real.log (1 + u) ≤ u * (2 + u) / (2 * (1 + u)) := by
  have h1 : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (fun s => Real.log (1 + s) - 2 * s / (2 + s))
      (t ^ 2 / ((1 + t) * (2 + t) ^ 2)) t := by
    intro t ht
    have ht1 : 1 + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have ht2 : 2 + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have hd0 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
      simpa using (hasDerivAt_id' t).const_add (1 : ℝ)
    have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := hd0.log ht1
    have ha : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
    have hb : HasDerivAt (fun s : ℝ => 2 + s) 1 t := by
      simpa using (hasDerivAt_id' t).const_add (2 : ℝ)
    refine (hd1.sub (ha.div hb ht2)).congr_deriv ?_
    field_simp
    ring
  have h2 : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt
      (fun s => s * (2 + s) / (2 * (1 + s)) - Real.log (1 + s))
      (t ^ 2 / (2 * (1 + t) ^ 2)) t := by
    intro t ht
    have ht1 : 1 + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have hden0 : 2 * (1 + t) ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have hd0 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
      simpa using (hasDerivAt_id' t).const_add (1 : ℝ)
    have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := hd0.log ht1
    have hb : HasDerivAt (fun s : ℝ => 2 + s) 1 t := by
      simpa using (hasDerivAt_id' t).const_add (2 : ℝ)
    have hnum : HasDerivAt (fun s : ℝ => s * (2 + s)) (1 * (2 + t) + t * 1) t :=
      (hasDerivAt_id' t).mul hb
    have hden : HasDerivAt (fun s : ℝ => 2 * (1 + s)) 2 t := by
      simpa using hd0.const_mul (2 : ℝ)
    refine ((hnum.div hden hden0).sub hd1).congr_deriv ?_
    field_simp
    ring
  have hm1 : MonotoneOn (fun s => Real.log (1 + s) - 2 * s / (2 + s)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t ht => (h1 t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (h1 t (Set.Ioi_subset_Ici_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(h1 t (Set.Ioi_subset_Ici_self ht)).deriv]
      have ht0 : 0 < t := ht
      positivity
  have hm2 : MonotoneOn (fun s => s * (2 + s) / (2 * (1 + s)) - Real.log (1 + s)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t ht => (h2 t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (h2 t (Set.Ioi_subset_Ici_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(h2 t (Set.Ioi_subset_Ici_self ht)).deriv]
      have ht0 : 0 < t := ht
      positivity
  have hlo := hm1 (Set.mem_Ici.mpr le_rfl) hu hu
  have hhi := hm2 (Set.mem_Ici.mpr le_rfl) hu hu
  simp only [add_zero, Real.log_one, mul_zero, zero_div, sub_zero, zero_mul] at hlo hhi
  exact ⟨by linarith, by linarith⟩

private lemma c97_log_constants :
    (0.693147 : ℝ) < Real.log 2 ∧ Real.log 2 < 0.693148 ∧
    (1.0985 : ℝ) < Real.log 3 ∧ Real.log 3 < 1.0988 ∧
    (1.6094 : ℝ) < Real.log 5 ∧ Real.log 5 < 1.6095 ∧
    (0.9212 : ℝ) < (7 / 15 : ℝ) * Real.log 2 + (3 / 10 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5 ∧
    (7 / 15 : ℝ) * Real.log 2 + (3 / 10 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5 < 0.9214 := by
  have h2lo : (0.693147 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2hi : Real.log 2 < 0.693148 := by linarith [Real.log_two_lt_d9]
  have hb3 := c97_log_one_add_bounds (by norm_num : (0 : ℝ) ≤ 1 / 8)
  have hl3 : Real.log (1 + 1 / 8 : ℝ) = 2 * Real.log 3 - 3 * Real.log 2 := by
    have h98 : (1 + 1 / 8 : ℝ) = (3 : ℝ) ^ 2 / (2 : ℝ) ^ 3 := by norm_num
    rw [h98, Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
  rw [hl3] at hb3
  have h3lo : (1.0985 : ℝ) < Real.log 3 := by linarith [hb3.1]
  have h3hi : Real.log 3 < 1.0988 := by linarith [hb3.2]
  have hb5 := c97_log_one_add_bounds (by norm_num : (0 : ℝ) ≤ 3 / 125)
  have hl5 : Real.log (1 + 3 / 125 : ℝ) = 7 * Real.log 2 - 3 * Real.log 5 := by
    have h128 : (1 + 3 / 125 : ℝ) = (2 : ℝ) ^ 7 / (5 : ℝ) ^ 3 := by norm_num
    rw [h128, Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
  rw [hl5] at hb5
  have h5lo : (1.6094 : ℝ) < Real.log 5 := by linarith [hb5.2]
  have h5hi : Real.log 5 < 1.6095 := by linarith [hb5.1]
  refine ⟨h2lo, h2hi, h3lo, h3hi, h5lo, h5hi, ?_, ?_⟩ <;> linarith

private lemma c98_stirling_T_bounds {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + (1 / 2 : ℝ) * Real.log (n : ℝ)) + 3 / 4 ≤
      ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) ∧
    ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) ≤
      ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + (1 / 2 : ℝ) * Real.log (n : ℝ)) + 1 := by
  suffices h : ∀ m : ℕ, 1 ≤ m →
      ((m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + (1 / 2 : ℝ) * Real.log (m : ℝ)) +
        3 / 4 + 1 / (4 * (m : ℝ)) ≤ ∑ k ∈ Finset.Icc 1 m, Real.log (k : ℝ) ∧
      ∑ k ∈ Finset.Icc 1 m, Real.log (k : ℝ) ≤
        ((m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + (1 / 2 : ℝ) * Real.log (m : ℝ)) + 1 by
    have ⟨h1, h2⟩ := h n hn
    have hpos : (0 : ℝ) < 1 / (4 * (n : ℝ)) := by positivity
    exact ⟨by linarith, h2⟩
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    norm_num
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hsum : ∑ j ∈ Finset.Icc 1 (k + 1), Real.log (j : ℝ) =
        (∑ j ∈ Finset.Icc 1 k, Real.log (j : ℝ)) + Real.log ((k : ℝ) + 1) := by
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      push_cast; ring
    have hlog_div : Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) = Real.log (1 + 1 / (k : ℝ)) := by
      rw [← Real.log_div (ne_of_gt hk1_pos) (ne_of_gt hk_pos)]
      congr 1; field_simp
    have hb := c97_log_one_add_bounds (u := 1 / (k : ℝ)) (by positivity)
    have hlo : 1 ≤ ((k : ℝ) + 1 / 2) * Real.log (1 + 1 / (k : ℝ)) := by
      have h1 : 2 * (1 / (k : ℝ)) / (2 + 1 / (k : ℝ)) = 2 / (2 * (k : ℝ) + 1) := by field_simp
      have h2 : ((k : ℝ) + 1 / 2) * (2 / (2 * (k : ℝ) + 1)) = 1 := by field_simp
      nlinarith [hb.1]
    have hhi : ((k : ℝ) + 1 / 2) * Real.log (1 + 1 / (k : ℝ)) ≤
        1 + (1 / (4 * (k : ℝ)) - 1 / (4 * ((k : ℝ) + 1))) := by
      have h1 : (1 / (k : ℝ)) * (2 + 1 / (k : ℝ)) / (2 * (1 + 1 / (k : ℝ))) =
          (2 * (k : ℝ) + 1) / (2 * (k : ℝ) * ((k : ℝ) + 1)) := by field_simp
      have h2 : ((k : ℝ) + 1 / 2) * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) * ((k : ℝ) + 1))) =
          1 + (1 / (4 * (k : ℝ)) - 1 / (4 * ((k : ℝ) + 1))) := by field_simp; ring
      nlinarith [hb.2]
    rw [hsum]
    push_cast
    constructor <;> nlinarith [ih.1, ih.2, hlog_div, hlo, hhi]

private lemma c98_T_eq_sum_vonMangoldt (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) =
      ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ) := by
  have h1 : ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d := by
    refine Finset.sum_congr rfl fun n _ => ?_
    exact (ArithmeticFunction.vonMangoldt_sum).symm
  rw [h1]
  have h2 : ∀ n ∈ Finset.Icc 1 N,
      ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d =
        ∑ d ∈ Finset.Icc 1 N, if d ∣ n then ArithmeticFunction.vonMangoldt d else 0 := by
    intro n hn
    have hn' := Finset.mem_Icc.mp hn
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hdn, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdn (by omega), le_trans (Nat.le_of_dvd (by omega) hdn) hn'.2⟩, hdn⟩
    · rintro ⟨_, hdn⟩
      exact ⟨hdn, by omega⟩
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
  have hcard : ((Finset.Icc 1 N).filter (fun n => d ∣ n)).card = N / d := by
    have hbij : (Finset.Icc 1 N).filter (fun n => d ∣ n) = (Finset.Icc 1 (N / d)).image (fun k => d * k) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hn1, hnN⟩, ⟨k, rfl⟩⟩
        refine ⟨k, ⟨?_, ?_⟩, rfl⟩
        · by_contra hk0
          have : k = 0 := by omega
          subst this; omega
        · exact (Nat.le_div_iff_mul_le hd_pos).2 (by simpa [mul_comm] using hnN)
      · rintro ⟨k, ⟨hk1, hkN⟩, rfl⟩
        refine ⟨⟨Nat.mul_pos hd_pos hk1, ?_⟩, dvd_mul_right d k⟩
        have := (Nat.le_div_iff_mul_le hd_pos).1 hkN
        linarith
    rw [hbij, Finset.card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_left hd_pos hab)]
    simp only [Nat.card_Icc, add_tsub_cancel_right]
  rw [hcard]

private lemma c98_chebyshev_U_psi_sandwich (N : ℕ) :
    (∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d) -
      (∑ d ∈ Finset.Icc 1 (N / 6), ArithmeticFunction.vonMangoldt d) ≤
      (∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ)) -
        (∑ n ∈ Finset.Icc 1 (N / 2), Real.log (n : ℝ)) -
        (∑ n ∈ Finset.Icc 1 (N / 3), Real.log (n : ℝ)) -
        (∑ n ∈ Finset.Icc 1 (N / 5), Real.log (n : ℝ)) +
        (∑ n ∈ Finset.Icc 1 (N / 30), Real.log (n : ℝ)) ∧
    (∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ)) -
      (∑ n ∈ Finset.Icc 1 (N / 2), Real.log (n : ℝ)) -
      (∑ n ∈ Finset.Icc 1 (N / 3), Real.log (n : ℝ)) -
      (∑ n ∈ Finset.Icc 1 (N / 5), Real.log (n : ℝ)) +
      (∑ n ∈ Finset.Icc 1 (N / 30), Real.log (n : ℝ)) ≤
      ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d := by
  have hext : ∀ q : ℕ, 1 ≤ q →
      ∑ n ∈ Finset.Icc 1 (N / q), Real.log (n : ℝ) =
        ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d * (((N / d) / q : ℕ) : ℝ) := by
    intro q hq
    rw [c98_T_eq_sum_vonMangoldt (N / q)]
    have hsub : Finset.Icc 1 (N / q) ⊆ Finset.Icc 1 N :=
      Finset.Icc_subset_Icc_right (Nat.div_le_self N q)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm q d]
    · intro d hd hdn
      have hgt : N / q < d := by
        simp only [Finset.mem_Icc] at hd hdn; omega
      have h0 : (N / q) / d = 0 := Nat.div_eq_of_lt hgt
      rw [Nat.div_div_eq_div_mul, mul_comm d q, ← Nat.div_div_eq_div_mul, h0]
      simp only [Nat.cast_zero, mul_zero]
  have hU :
      (∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ)) -
        (∑ n ∈ Finset.Icc 1 (N / 2), Real.log (n : ℝ)) -
        (∑ n ∈ Finset.Icc 1 (N / 3), Real.log (n : ℝ)) -
        (∑ n ∈ Finset.Icc 1 (N / 5), Real.log (n : ℝ)) +
        (∑ n ∈ Finset.Icc 1 (N / 30), Real.log (n : ℝ)) =
      ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d *
        ((((N / d : ℕ) : ℝ) - (((N / d) / 2 : ℕ) : ℝ) - (((N / d) / 3 : ℕ) : ℝ) -
          (((N / d) / 5 : ℕ) : ℝ) + (((N / d) / 30 : ℕ) : ℝ))) := by
    rw [c98_T_eq_sum_vonMangoldt N, hext 2 (by omega), hext 3 (by omega),
      hext 5 (by omega), hext 30 (by omega)]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => by ring
  rw [hU]
  have hg_bounds : ∀ q : ℕ,
      (0 : ℝ) ≤ (q : ℝ) - ((q / 2 : ℕ) : ℝ) - ((q / 3 : ℕ) : ℝ) -
        ((q / 5 : ℕ) : ℝ) + ((q / 30 : ℕ) : ℝ) ∧
      (q : ℝ) - ((q / 2 : ℕ) : ℝ) - ((q / 3 : ℕ) : ℝ) -
        ((q / 5 : ℕ) : ℝ) + ((q / 30 : ℕ) : ℝ) ≤ 1 := by
    intro q
    have h1 : (q / 2 : ℕ) + (q / 3 : ℕ) + (q / 5 : ℕ) ≤ q + (q / 30 : ℕ) := by omega
    have h2 : q + (q / 30 : ℕ) ≤ (q / 2 : ℕ) + (q / 3 : ℕ) + (q / 5 : ℕ) + 1 := by omega
    have h1r : ((q / 2 : ℕ) : ℝ) + ((q / 3 : ℕ) : ℝ) + ((q / 5 : ℕ) : ℝ) ≤
        (q : ℝ) + ((q / 30 : ℕ) : ℝ) := by exact_mod_cast h1
    have h2r : (q : ℝ) + ((q / 30 : ℕ) : ℝ) ≤
        ((q / 2 : ℕ) : ℝ) + ((q / 3 : ℕ) : ℝ) + ((q / 5 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
    exact ⟨by linarith, by linarith⟩
  have hg_eq1 : ∀ q : ℕ, 1 ≤ q → q ≤ 5 →
      (q : ℝ) - ((q / 2 : ℕ) : ℝ) - ((q / 3 : ℕ) : ℝ) -
        ((q / 5 : ℕ) : ℝ) + ((q / 30 : ℕ) : ℝ) = 1 := by
    intro q hq1 hq5
    have heq : q + (q / 30 : ℕ) = (q / 2 : ℕ) + (q / 3 : ℕ) + (q / 5 : ℕ) + 1 := by omega
    have heqr : (q : ℝ) + ((q / 30 : ℕ) : ℝ) =
        ((q / 2 : ℕ) : ℝ) + ((q / 3 : ℕ) : ℝ) + ((q / 5 : ℕ) : ℝ) + 1 := by exact_mod_cast heq
    linarith
  constructor
  · have hsplit :
        (∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d) -
          (∑ d ∈ Finset.Icc 1 (N / 6), ArithmeticFunction.vonMangoldt d) =
        ∑ d ∈ Finset.Icc 1 N, if N / 6 < d then ArithmeticFunction.vonMangoldt d else 0 := by
      have hsub : Finset.Icc 1 (N / 6) ⊆ Finset.Icc 1 N :=
        Finset.Icc_subset_Icc_right (Nat.div_le_self N 6)
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hpart : (Finset.Icc 1 N).filter (fun d => N / 6 < d) = Finset.Icc 1 N \ Finset.Icc 1 (N / 6) := by
        ext d; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc]; omega
      rw [hpart, Finset.sum_sdiff_eq_sub hsub]
    rw [hsplit]
    refine Finset.sum_le_sum fun d hd => ?_
    have hL : 0 ≤ ArithmeticFunction.vonMangoldt d := ArithmeticFunction.vonMangoldt_nonneg
    split_ifs with hgt
    · have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
      have hdN : d ≤ N := (Finset.mem_Icc.mp hd).2
      have hq1 : 1 ≤ N / d := (Nat.le_div_iff_mul_le hd_pos).2 (by omega)
      have hq5 : N / d ≤ 5 := by
        have hlt : N / d < 6 := by
          rw [Nat.div_lt_iff_lt_mul hd_pos]
          have h1 : N / 6 + 1 ≤ d := hgt
          have h2 : N < 6 * (N / 6 + 1) := by omega
          nlinarith
        omega
      rw [hg_eq1 (N / d) hq1 hq5, mul_one]
    · exact mul_nonneg hL (hg_bounds (N / d)).1
  · refine Finset.sum_le_sum fun d _ => ?_
    have hL : 0 ≤ ArithmeticFunction.vonMangoldt d := ArithmeticFunction.vonMangoldt_nonneg
    calc ArithmeticFunction.vonMangoldt d *
          ((((N / d : ℕ) : ℝ) - (((N / d) / 2 : ℕ) : ℝ) - (((N / d) / 3 : ℕ) : ℝ) -
            (((N / d) / 5 : ℕ) : ℝ) + (((N / d) / 30 : ℕ) : ℝ)))
      _ ≤ ArithmeticFunction.vonMangoldt d * 1 :=
          mul_le_mul_of_nonneg_left (hg_bounds (N / d)).2 hL
      _ = ArithmeticFunction.vonMangoldt d := mul_one _

private lemma c99_prime_power_interval_le {a b : ℕ} (hba : b ≤ 2 * a) :
    ∑ n ∈ (Finset.Ioc a b).filter (fun n => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
      ArithmeticFunction.vonMangoldt n ≤
    ∑ d ∈ Finset.Icc 1 (Nat.sqrt b), ArithmeticFunction.vonMangoldt d := by
  let S := (Finset.Ioc a b).filter (fun n => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0)
  have hpow : ∀ n ∈ S, ∃ (p k : ℕ), p.Prime ∧ 2 ≤ k ∧ n = p ^ k ∧ n.minFac = p := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hn
    have hpp : IsPrimePow n := by
      by_contra hnot
      exact hn.2.2 (by rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_right_iff.mpr (fun h => (hnot h).elim)])
    rcases (isPrimePow_nat_iff n).mp hpp with ⟨p, k, hp, hk, hpk⟩
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      rw [pow_one] at hpk
      exact hn.2.1 (hpk ▸ hp)
    have hmin : n.minFac = p := by
      have hn1 : n ≠ 1 := by
        rw [← hpk]
        exact ne_of_gt (one_lt_pow₀ hp.one_lt (by omega))
      have hdvd : n.minFac ∣ p ^ k := hpk ▸ Nat.minFac_dvd n
      have hmp : n.minFac.Prime := Nat.minFac_prime hn1
      have hdp : n.minFac ∣ p := hmp.dvd_of_dvd_pow hdvd
      exact (hp.eq_one_or_self_of_dvd _ hdp).resolve_left hmp.ne_one
    exact ⟨p, k, hp, hk2, hpk.symm, hmin⟩
  have hsum_eq : ∑ n ∈ S, ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ S, ArithmeticFunction.vonMangoldt n.minFac := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rcases hpow n hn with ⟨p, k, hp, hk2, hpk, hmin⟩
    have hpp : IsPrimePow n := by
      rw [hpk]
      exact hp.isPrimePow.pow (by omega)
    rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_left_iff.mpr (fun h => (h hpp).elim), hmin,
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  have hinj : Set.InjOn Nat.minFac (S : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ heq
    rcases hpow n₁ hn₁ with ⟨p₁, k₁, hp₁, hk₁, hpk₁, hmin₁⟩
    rcases hpow n₂ hn₂ with ⟨p₂, k₂, hp₂, hk₂, hpk₂, hmin₂⟩
    have hp : p₁ = p₂ := hmin₁.symm.trans (heq.trans hmin₂)
    subst hp
    have hmem₁ := (Finset.mem_filter.mp hn₁).1
    have hmem₂ := (Finset.mem_filter.mp hn₂).1
    rw [Finset.mem_Ioc] at hmem₁ hmem₂
    have hk_eq : k₁ = k₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : p₁ ^ (k₁ + 1) ≤ p₁ ^ k₂ := Nat.pow_le_pow_right hp₁.pos hlt
        have h2 : 2 ≤ p₁ := hp₁.two_le
        have hstep : 2 * n₁ ≤ n₂ := by
          calc 2 * n₁ = 2 * p₁ ^ k₁ := by rw [hpk₁]
            _ ≤ p₁ * p₁ ^ k₁ := Nat.mul_le_mul_right _ h2
            _ = p₁ ^ (k₁ + 1) := by rw [pow_succ']
            _ ≤ p₁ ^ k₂ := hle
            _ = n₂ := hpk₂.symm
        omega
      · have hle : p₁ ^ (k₂ + 1) ≤ p₁ ^ k₁ := Nat.pow_le_pow_right hp₁.pos hgt
        have h2 : 2 ≤ p₁ := hp₁.two_le
        have hstep : 2 * n₂ ≤ n₁ := by
          calc 2 * n₂ = 2 * p₁ ^ k₂ := by rw [hpk₂]
            _ ≤ p₁ * p₁ ^ k₂ := Nat.mul_le_mul_right _ h2
            _ = p₁ ^ (k₂ + 1) := by rw [pow_succ']
            _ ≤ p₁ ^ k₁ := hle
            _ = n₁ := hpk₁.symm
        omega
    rw [hpk₁, hpk₂, hk_eq]
  have hsub : S.image Nat.minFac ⊆ Finset.Icc 1 (Nat.sqrt b) := by
    intro p hp_mem
    rcases Finset.mem_image.mp hp_mem with ⟨n, hn, rfl⟩
    rcases hpow n hn with ⟨q, k, hq, hk2, hpk, hmin⟩
    rw [hmin, Finset.mem_Icc]
    have hnb : n ≤ b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2
    refine ⟨hq.one_lt.le, Nat.le_sqrt.mpr ?_⟩
    calc q * q = q ^ 2 := (sq q).symm
      _ ≤ q ^ k := Nat.pow_le_pow_right hq.pos hk2
      _ = n := hpk.symm
      _ ≤ b := hnb
  calc ∑ n ∈ S, ArithmeticFunction.vonMangoldt n
      = ∑ n ∈ S, ArithmeticFunction.vonMangoldt n.minFac := hsum_eq
    _ = ∑ p ∈ S.image Nat.minFac, ArithmeticFunction.vonMangoldt p :=
        (Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)).symm
    _ ≤ ∑ d ∈ Finset.Icc 1 (Nat.sqrt b), ArithmeticFunction.vonMangoldt d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

private lemma c100_U_bounds {N : ℕ} (hN : 30 ≤ N) :
    let U := (∑ k ∈ Finset.Icc 1 N, Real.log (k : ℝ))
      - (∑ k ∈ Finset.Icc 1 (N / 2), Real.log (k : ℝ))
      - (∑ k ∈ Finset.Icc 1 (N / 3), Real.log (k : ℝ))
      - (∑ k ∈ Finset.Icc 1 (N / 5), Real.log (k : ℝ))
      + (∑ k ∈ Finset.Icc 1 (N / 30), Real.log (k : ℝ))
    (0.9212 : ℝ) * (N : ℝ) - 2 * Real.log (N : ℝ) - 3 ≤ U ∧
    U ≤ (0.9214 : ℝ) * (N : ℝ) + (3 / 2 : ℝ) * Real.log (N : ℝ) := by
  intro U
  have hx30 : (30 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hxpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogc := c97_log_constants
  let f : ℝ → ℝ := fun t => t * Real.log t - t + (1 / 2 : ℝ) * Real.log t
  have hfid : f (N : ℝ) - f ((N : ℝ) / 2) - f ((N : ℝ) / 3) - f ((N : ℝ) / 5) + f ((N : ℝ) / 30) =
      ((7 / 15 : ℝ) * Real.log 2 + (3 / 10 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5) * (N : ℝ)
        - (1 / 2 : ℝ) * Real.log (N : ℝ) := by
    dsimp only [f]
    have h30 : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
      have h1 : (30 : ℝ) = 2 * 3 * 5 := by norm_num
      rw [h1, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    rw [Real.log_div hxpos.ne' (by norm_num), Real.log_div hxpos.ne' (by norm_num),
      Real.log_div hxpos.ne' (by norm_num), Real.log_div hxpos.ne' (by norm_num), h30]
    ring
  have hfloor : ∀ (m : ℕ), 2 ≤ m → m ≤ N →
      0 ≤ f ((N : ℝ) / (m : ℝ)) - f ((N / m : ℕ) : ℝ) ∧
      f ((N : ℝ) / (m : ℝ)) - f ((N / m : ℕ) : ℝ) ≤ (((m : ℝ) - 1) / (m : ℝ)) * Real.log (N : ℝ) := by
    intro m hm hmN
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hq1 : (1 : ℝ) ≤ ((N / m : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_pos hmN (by omega : 0 < m))
    have hqle : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hmpos]
      exact_mod_cast Nat.div_mul_le_self N m
    have hdiff := c97_stirling_f_diff hq1 hqle
    have hsub : (N : ℝ) / (m : ℝ) - ((N / m : ℕ) : ℝ) ≤ ((m : ℝ) - 1) / (m : ℝ) := by
      have hdiv := Nat.div_add_mod N m
      have hdivR : (m : ℝ) * ((N / m : ℕ) : ℝ) + ((N % m : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hdiv
      have hmod1 : (N % m : ℕ) + 1 ≤ m := Nat.mod_lt N (by omega : 0 < m)
      have hmodR : ((N % m : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hmod1
      have h1 : (N : ℝ) - ((N / m : ℕ) : ℝ) * (m : ℝ) ≤ (m : ℝ) - 1 := by linarith
      have h2 : (N : ℝ) / (m : ℝ) - ((N / m : ℕ) : ℝ) =
          ((N : ℝ) - ((N / m : ℕ) : ℝ) * (m : ℝ)) / (m : ℝ) := by
        field_simp [hmpos.ne']
      rw [h2]
      exact div_le_div_of_nonneg_right h1 hmpos.le
    have hlogm : Real.log 2 ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hm)
    have hxm1 : (1 : ℝ) ≤ (N : ℝ) / (m : ℝ) := le_trans hq1 hqle
    have hinv : 1 / (2 * ((N : ℝ) / (m : ℝ))) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hfac : Real.log ((N : ℝ) / (m : ℝ)) + 1 / (2 * ((N : ℝ) / (m : ℝ))) ≤ Real.log (N : ℝ) := by
      rw [Real.log_div hxpos.ne' hmpos.ne']
      linarith
    have hsub_nn : 0 ≤ (N : ℝ) / (m : ℝ) - ((N / m : ℕ) : ℝ) := sub_nonneg.mpr hqle
    have hlogx_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
    refine ⟨hdiff.1, le_trans hdiff.2 ?_⟩
    calc (Real.log ((N : ℝ) / (m : ℝ)) + 1 / (2 * ((N : ℝ) / (m : ℝ)))) * ((N : ℝ) / (m : ℝ) - ((N / m : ℕ) : ℝ))
        ≤ Real.log (N : ℝ) * ((N : ℝ) / (m : ℝ) - ((N / m : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hfac hsub_nn
      _ ≤ Real.log (N : ℝ) * (((m : ℝ) - 1) / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hsub hlogx_nn
      _ = (((m : ℝ) - 1) / (m : ℝ)) * Real.log (N : ℝ) := mul_comm _ _
  have hT1 := c98_stirling_T_bounds (show 1 ≤ N by omega)
  have hT2 := c98_stirling_T_bounds (show 1 ≤ N / 2 by omega)
  have hT3 := c98_stirling_T_bounds (show 1 ≤ N / 3 by omega)
  have hT5 := c98_stirling_T_bounds (show 1 ≤ N / 5 by omega)
  have hT30 := c98_stirling_T_bounds (show 1 ≤ N / 30 by omega)
  have hd2 := hfloor 2 (by omega) (by omega)
  have hd3 := hfloor 3 (by omega) (by omega)
  have hd5 := hfloor 5 (by omega) (by omega)
  have hd30 := hfloor 30 (by omega) (by omega)
  simp only [Nat.cast_ofNat] at hd2 hd3 hd5 hd30
  have hlogx_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  have hA1 : (0.9212 : ℝ) * (N : ℝ) ≤
      ((7 / 15 : ℝ) * Real.log 2 + (3 / 10 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5) * (N : ℝ) :=
    mul_le_mul_of_nonneg_right hlogc.2.2.2.2.2.2.1.le hxpos.le
  have hA2 :
      ((7 / 15 : ℝ) * Real.log 2 + (3 / 10 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5) * (N : ℝ) ≤
      (0.9214 : ℝ) * (N : ℝ) :=
    mul_le_mul_of_nonneg_right hlogc.2.2.2.2.2.2.2.le hxpos.le
  dsimp only [f] at hfid hd2 hd3 hd5 hd30
  constructor <;> linarith

private lemma c100_psi_base_lt30 {N : ℕ} (hN : 1 ≤ N) (h30 : N < 30) :
    ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d ≤
      (1.106 : ℝ) * (N : ℝ) + 6 := by
  have hlogc := c97_log_constants
  have hzero : ∀ d p q : ℕ, p.Prime → q.Prime → p ≠ q → p ∣ d → q ∣ d →
      ArithmeticFunction.vonMangoldt d = 0 := by
    intro d p q hp hq hpq hpd hqd
    rw [ArithmeticFunction.vonMangoldt_eq_zero_iff]
    rintro ⟨r, k, hr, _hk, rfl⟩
    have hrp : r.Prime := Nat.prime_iff.mpr hr
    have h1 : r = p := (hrp.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hpd)
    have h2 : r = q := (hrp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hqd)
    exact hpq (h1.symm.trans h2)
  have hL1 : ArithmeticFunction.vonMangoldt 1 = 0 := ArithmeticFunction.vonMangoldt_apply_one
  have hL2 : ArithmeticFunction.vonMangoldt 2 = Real.log 2 :=
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two
  have hL3 : ArithmeticFunction.vonMangoldt 3 = Real.log 3 :=
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three
  have hL4 : ArithmeticFunction.vonMangoldt 4 = Real.log 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by omega), hL2]
  have hL5 : ArithmeticFunction.vonMangoldt 5 = Real.log 5 :=
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_five
  have hL6 : ArithmeticFunction.vonMangoldt 6 = 0 :=
    hzero 6 2 3 Nat.prime_two Nat.prime_three (by omega) (by norm_num) (by norm_num)
  have hL7 : ArithmeticFunction.vonMangoldt 7 ≤ 3 * Real.log 2 := by
    calc ArithmeticFunction.vonMangoldt 7 ≤ Real.log (7 : ℕ) := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log ((2 : ℝ) ^ 3) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 3 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hL8 : ArithmeticFunction.vonMangoldt 8 = Real.log 2 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by omega), hL2]
  have hL9 : ArithmeticFunction.vonMangoldt 9 = Real.log 3 := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by omega), hL3]
  have hL10 : ArithmeticFunction.vonMangoldt 10 = 0 :=
    hzero 10 2 5 Nat.prime_two Nat.prime_five (by omega) (by norm_num) (by norm_num)
  have hL11 : ArithmeticFunction.vonMangoldt 11 ≤ Real.log 3 + Real.log 5 := by
    calc ArithmeticFunction.vonMangoldt 11 ≤ Real.log (11 : ℕ) := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log (3 * 5 : ℝ) := Real.log_le_log (by norm_num) (by norm_num)
      _ = Real.log 3 + Real.log 5 := Real.log_mul (by norm_num) (by norm_num)
  have hL12 : ArithmeticFunction.vonMangoldt 12 = 0 :=
    hzero 12 2 3 Nat.prime_two Nat.prime_three (by omega) (by norm_num) (by norm_num)
  have hL13 : ArithmeticFunction.vonMangoldt 13 ≤ Real.log 3 + Real.log 5 := by
    calc ArithmeticFunction.vonMangoldt 13 ≤ Real.log (13 : ℕ) := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log (3 * 5 : ℝ) := Real.log_le_log (by norm_num) (by norm_num)
      _ = Real.log 3 + Real.log 5 := Real.log_mul (by norm_num) (by norm_num)
  have hL14 : ArithmeticFunction.vonMangoldt 14 = 0 :=
    hzero 14 2 7 Nat.prime_two (by norm_num) (by omega) (by norm_num) (by norm_num)
  have hL15 : ArithmeticFunction.vonMangoldt 15 = 0 :=
    hzero 15 3 5 Nat.prime_three Nat.prime_five (by omega) (by norm_num) (by norm_num)
  have hL16 : ArithmeticFunction.vonMangoldt 16 = Real.log 2 := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by omega), hL2]
  have hL17 : ArithmeticFunction.vonMangoldt 17 ≤ 2 * Real.log 2 + Real.log 5 := by
    calc ArithmeticFunction.vonMangoldt 17 ≤ Real.log (17 : ℕ) := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log ((2 : ℝ) ^ 2 * 5) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 2 * Real.log 2 + Real.log 5 := by
        rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have hL18 : ArithmeticFunction.vonMangoldt 18 = 0 :=
    hzero 18 2 3 Nat.prime_two Nat.prime_three (by omega) (by norm_num) (by norm_num)
  have hL19 : ArithmeticFunction.vonMangoldt 19 ≤ 2 * Real.log 2 + Real.log 5 := by
    calc ArithmeticFunction.vonMangoldt 19 ≤ Real.log (19 : ℕ) := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log ((2 : ℝ) ^ 2 * 5) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 2 * Real.log 2 + Real.log 5 := by
        rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have hL20 : ArithmeticFunction.vonMangoldt 20 = 0 :=
    hzero 20 2 5 Nat.prime_two Nat.prime_five (by omega) (by norm_num) (by norm_num)
  have hL21 : ArithmeticFunction.vonMangoldt 21 = 0 :=
    hzero 21 3 7 Nat.prime_three (by norm_num) (by omega) (by norm_num) (by norm_num)
  have hL22 : ArithmeticFunction.vonMangoldt 22 = 0 :=
    hzero 22 2 11 Nat.prime_two (by norm_num) (by omega) (by norm_num) (by norm_num)
  have hL23 : ArithmeticFunction.vonMangoldt 23 ≤ Real.log 2 + Real.log 3 + Real.log 5 := by
    calc ArithmeticFunction.vonMangoldt 23 ≤ Real.log (23 : ℕ) := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log (2 * 3 * 5 : ℝ) := Real.log_le_log (by norm_num) (by norm_num)
      _ = Real.log 2 + Real.log 3 + Real.log 5 := by
        rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have hL24 : ArithmeticFunction.vonMangoldt 24 = 0 :=
    hzero 24 2 3 Nat.prime_two Nat.prime_three (by omega) (by norm_num) (by norm_num)
  have hL25 : ArithmeticFunction.vonMangoldt 25 = Real.log 5 := by
    rw [show (25 : ℕ) = 5 ^ 2 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by omega), hL5]
  have hL26 : ArithmeticFunction.vonMangoldt 26 = 0 :=
    hzero 26 2 13 Nat.prime_two (by norm_num) (by omega) (by norm_num) (by norm_num)
  have hL27 : ArithmeticFunction.vonMangoldt 27 = Real.log 3 := by
    rw [show (27 : ℕ) = 3 ^ 3 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by omega), hL3]
  have hL28 : ArithmeticFunction.vonMangoldt 28 = 0 :=
    hzero 28 2 7 Nat.prime_two (by norm_num) (by omega) (by norm_num) (by norm_num)
  have hL29 : ArithmeticFunction.vonMangoldt 29 ≤ Real.log 2 + Real.log 3 + Real.log 5 := by
    calc ArithmeticFunction.vonMangoldt 29 ≤ Real.log (29 : ℕ) := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log (2 * 3 * 5 : ℝ) := Real.log_le_log (by norm_num) (by norm_num)
      _ = Real.log 2 + Real.log 3 + Real.log 5 := by
        rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have hmono : ∀ M, N ≤ M →
      ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d ≤
      ∑ d ∈ Finset.Icc 1 M, ArithmeticFunction.vonMangoldt d := fun M hNM =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hNM)
      (fun d _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hS7 : ∑ d ∈ Finset.Icc 1 7, ArithmeticFunction.vonMangoldt d ≤
      5 * Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show Finset.Icc 1 7 = {1, 2, 3, 4, 5, 6, 7} by decide]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true]
    linarith
  have hS15 : ∑ d ∈ Finset.Icc 1 15, ArithmeticFunction.vonMangoldt d ≤
      6 * Real.log 2 + 4 * Real.log 3 + 3 * Real.log 5 := by
    have hsplit : Finset.Icc 1 15 = Finset.Icc 1 7 ∪ {8, 9, 10, 11, 12, 13, 14, 15} := by decide
    have hdisj : Disjoint (Finset.Icc 1 7) {8, 9, 10, 11, 12, 13, 14, 15} := by decide
    rw [hsplit, Finset.sum_union hdisj]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true]
    linarith
  have hS22 : ∑ d ∈ Finset.Icc 1 22, ArithmeticFunction.vonMangoldt d ≤
      11 * Real.log 2 + 4 * Real.log 3 + 5 * Real.log 5 := by
    have hsplit : Finset.Icc 1 22 = Finset.Icc 1 15 ∪ {16, 17, 18, 19, 20, 21, 22} := by decide
    have hdisj : Disjoint (Finset.Icc 1 15) {16, 17, 18, 19, 20, 21, 22} := by decide
    rw [hsplit, Finset.sum_union hdisj]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true]
    linarith
  have hS29 : ∑ d ∈ Finset.Icc 1 29, ArithmeticFunction.vonMangoldt d ≤
      13 * Real.log 2 + 7 * Real.log 3 + 8 * Real.log 5 := by
    have hsplit : Finset.Icc 1 29 = Finset.Icc 1 22 ∪ {23, 24, 25, 26, 27, 28, 29} := by decide
    have hdisj : Disjoint (Finset.Icc 1 22) {23, 24, 25, 26, 27, 28, 29} := by decide
    rw [hsplit, Finset.sum_union hdisj]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true]
    linarith
  by_cases h7 : N ≤ 7
  · have hs := hmono 7 h7
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  · by_cases h15 : N ≤ 15
    · have hs := hmono 15 h15
      have hN8 : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 8 ≤ N by omega)
      linarith
    · by_cases h22 : N ≤ 22
      · have hs := hmono 22 h22
        have hN16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 16 ≤ N by omega)
        linarith
      · have hs := hmono 29 (by omega)
        have hN23 : (23 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 23 ≤ N by omega)
        linarith

private lemma c100_psi_upper_bound {N : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d ≤
      (1.106 : ℝ) * (N : ℝ) + (3 / 5 : ℝ) * (Real.log (N : ℝ)) ^ 2 + 6 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases h30 : N < 30
    · have hbase := c100_psi_base_lt30 hN h30
      have hsq : 0 ≤ (3 / 5 : ℝ) * (Real.log (N : ℝ)) ^ 2 := by positivity
      linarith
    · have hN30 : 30 ≤ N := by omega
      have hlogc := c97_log_constants
      have hsand := (c98_chebyshev_U_psi_sandwich N).1
      have hU := (c100_U_bounds hN30).2
      have hih := ih (N / 6) (by omega) (by omega)
      have hN6_le : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 6)]
        exact_mod_cast Nat.div_mul_le_self N 6
      have hN6_ge1 : (1 : ℝ) ≤ ((N / 6 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N / 6 by omega)
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hs_nn : 0 ≤ Real.log ((N / 6 : ℕ) : ℝ) := Real.log_nonneg hN6_ge1
      have hs_le : Real.log ((N / 6 : ℕ) : ℝ) ≤ Real.log (N : ℝ) - (Real.log 2 + Real.log 3) := by
        have h1 : Real.log ((N / 6 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) / 6) :=
          Real.log_le_log (by linarith) hN6_le
        rw [Real.log_div hNpos.ne' (by norm_num),
          show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at h1
        exact h1
      have ht_ge : Real.log 2 + Real.log 3 + Real.log 5 ≤ Real.log (N : ℝ) := by
        have h1 : Real.log (30 : ℝ) ≤ Real.log (N : ℝ) :=
          Real.log_le_log (by norm_num) (by exact_mod_cast hN30)
        rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num,
          Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)] at h1
        exact h1
      have hsq : (Real.log ((N / 6 : ℕ) : ℝ)) ^ 2 ≤ (Real.log (N : ℝ) - 1.79) ^ 2 := by
        have h1 : Real.log ((N / 6 : ℕ) : ℝ) ≤ Real.log (N : ℝ) - 1.79 := by linarith
        nlinarith
      nlinarith

private lemma c100_psi_interval_split {a b : ℕ} {y : ℝ} (hab : a ≤ b) (hba : b ≤ 2 * a)
    (hby : (b : ℝ) ≤ y) (_hy1 : 1 ≤ y) :
    (∑ d ∈ Finset.Icc 1 b, ArithmeticFunction.vonMangoldt d)
      - (∑ d ∈ Finset.Icc 1 a, ArithmeticFunction.vonMangoldt d)
      - (∑ d ∈ Finset.Icc 1 (Nat.sqrt b), ArithmeticFunction.vonMangoldt d)
    ≤ (((Finset.Ioc a b).filter Nat.Prime).card : ℝ) * Real.log y := by
  have hIcc : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Ioc a b := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Ioc a b) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  have hsub : (∑ d ∈ Finset.Icc 1 b, ArithmeticFunction.vonMangoldt d)
      - (∑ d ∈ Finset.Icc 1 a, ArithmeticFunction.vonMangoldt d)
      = ∑ n ∈ Finset.Ioc a b, ArithmeticFunction.vonMangoldt n := by
    rw [hIcc, Finset.sum_union hdisj]
    ring
  rw [hsub]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc a b) Nat.Prime]
  have hnp_eq : ∑ n ∈ (Finset.Ioc a b).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ (Finset.Ioc a b).filter (fun n => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
        ArithmeticFunction.vonMangoldt n := by
    symm
    apply Finset.sum_subset
    · intro n hn
      simp only [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, hn.2.1⟩
    · intro n hn1 hn2
      simp only [Finset.mem_filter] at hn1 hn2
      by_contra hne
      exact hn2 ⟨hn1.1, hn1.2, hne⟩
  have hnp_le : ∑ n ∈ (Finset.Ioc a b).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n ≤
      ∑ d ∈ Finset.Icc 1 (Nat.sqrt b), ArithmeticFunction.vonMangoldt d := by
    rw [hnp_eq]
    exact c99_prime_power_interval_le hba
  have hp_le : ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, ArithmeticFunction.vonMangoldt p ≤
      (((Finset.Ioc a b).filter Nat.Prime).card : ℝ) * Real.log y := by
    calc ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, ArithmeticFunction.vonMangoldt p
        ≤ ∑ _p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log y := by
          apply Finset.sum_le_sum
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
          rw [ArithmeticFunction.vonMangoldt_apply_prime hp.2]
          exact Real.log_le_log (by exact_mod_cast hp.2.pos) (le_trans (by exact_mod_cast hp.1.2) hby)
      _ = (((Finset.Ioc a b).filter Nat.Prime).card : ℝ) * Real.log y := by
          rw [Finset.sum_const, nsmul_eq_mul]
  linarith

private lemma c101_psi_lower_bound {N : ℕ} (hN : 30 ≤ N) :
    (0.9212 : ℝ) * (N : ℝ) - 2 * Real.log (N : ℝ) - 3 ≤
      ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d :=
  le_trans (c100_U_bounds hN).1 (c98_chebyshev_U_psi_sandwich N).2

private lemma c101_exp_error_bound {y : ℝ} (hy : Real.exp 8 ≤ y) :
    (1.106 : ℝ) * Real.sqrt y + (3 / 4 : ℝ) * (Real.log y) ^ 2 + 2 * Real.log y + 16 ≤
      (0.05 : ℝ) * y := by
  have he1 : (2.71828 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have he4 : (54.59 : ℝ) ≤ Real.exp 4 := by
    have h4 : Real.exp 4 = (Real.exp 1) ^ (4 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    have : (2.71828 : ℝ) ^ (4 : ℕ) ≤ (Real.exp 1) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) he1.le 4
    norm_num at this ⊢
    linarith
  have he8 : (2980 : ℝ) ≤ Real.exp 8 := by
    have h8 : Real.exp 8 = (Real.exp 4) ^ (2 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h8]
    nlinarith
  have hy_pos : (0 : ℝ) < y := lt_of_lt_of_le (by linarith) hy
  have hsqrt_ge : (54.59 : ℝ) ≤ Real.sqrt y := by
    have hsq : Real.exp 4 ≤ Real.sqrt y := by
      rw [← Real.sqrt_sq (Real.exp_pos 4).le]
      apply Real.sqrt_le_sqrt
      have h8 : (Real.exp 4) ^ 2 = Real.exp 8 := by
        rw [← Real.exp_nat_mul]; norm_num
      linarith
    linarith
  have hsqrt_le : (1.106 : ℝ) * Real.sqrt y ≤ (0.0203 : ℝ) * y := by
    have hsq_eq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy_pos.le
    nlinarith
  set t : ℝ := Real.log y
  have ht8 : (8 : ℝ) ≤ t := by
    have := Real.log_le_log (Real.exp_pos 8) hy
    rwa [Real.log_exp] at this
  set u : ℝ := t - 8
  have hu : (0 : ℝ) ≤ u := by linarith
  have hexp_u : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
    have h := Real.sum_le_exp_of_nonneg hu 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one] at h
    linarith
  have hy_eq : y = Real.exp 8 * Real.exp u := by
    rw [← Real.exp_add, show (8 : ℝ) + u = t by ring, Real.exp_log hy_pos]
  have hy_ge : (2980 : ℝ) * (1 + u + u ^ 2 / 2) ≤ y := by
    rw [hy_eq]
    have h1 : (2980 : ℝ) * (1 + u + u ^ 2 / 2) ≤ Real.exp 8 * (1 + u + u ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right he8 (by nlinarith)
    have h2 : Real.exp 8 * (1 + u + u ^ 2 / 2) ≤ Real.exp 8 * Real.exp u :=
      mul_le_mul_of_nonneg_left hexp_u (Real.exp_pos 8).le
    linarith
  have ht_eq : t = u + 8 := by ring
  nlinarith

private lemma c102_prime_card_from_psi {a b : ℕ} {y : ℝ} (hy : Real.exp 8 ≤ y)
    (ha : 30 ≤ a) (hab : a ≤ b) (hba : b ≤ 2 * a) (hby : (b : ℝ) ≤ y) :
    (0.9212 : ℝ) * (b : ℝ) - (1.106 : ℝ) * (a : ℝ) + 1 - (0.05 : ℝ) * y ≤
      (((Finset.Ioc a b).filter Nat.Prime).card : ℝ) * Real.log y := by
  have hy_gt : (2500 : ℝ) < y := lt_of_lt_of_le c93_exp8_gt_2500 hy
  have hy1 : (1 : ℝ) ≤ y := by linarith
  have ha1 : 1 ≤ a := by omega
  have hb30 : 30 ≤ b := le_trans ha hab
  have hsb1 : 1 ≤ Nat.sqrt b := Nat.le_sqrt.mpr (by omega)
  have hsplit := c100_psi_interval_split hab hba hby hy1
  have hlb := c101_psi_lower_bound hb30
  have hub_a := c100_psi_upper_bound ha1
  have hub_sb := c100_psi_upper_bound hsb1
  have herr := c101_exp_error_bound hy
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hsb_pos : (0 : ℝ) < (Nat.sqrt b : ℝ) := by exact_mod_cast (by omega : 0 < Nat.sqrt b)
  have ha_le_y : (a : ℝ) ≤ y := le_trans (by exact_mod_cast hab) hby
  have hlog_a_le : Real.log (a : ℝ) ≤ Real.log y := Real.log_le_log ha_pos ha_le_y
  have hlog_a_nn : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha1)
  have hlog_a_sq : (Real.log (a : ℝ)) ^ 2 ≤ (Real.log y) ^ 2 := by
    nlinarith
  have hlog_b_le : Real.log (b : ℝ) ≤ Real.log y := Real.log_le_log hb_pos hby
  have hsb_le_sqrt : (Nat.sqrt b : ℝ) ≤ Real.sqrt y := by
    apply Real.le_sqrt_of_sq_le
    have hsq : Nat.sqrt b * Nat.sqrt b ≤ b := Nat.sqrt_le b
    have hsq_r : ((Nat.sqrt b : ℝ)) ^ 2 ≤ (b : ℝ) := by
      rw [sq]
      exact_mod_cast hsq
    linarith
  have hlog_sb_le : Real.log (Nat.sqrt b : ℝ) ≤ Real.log y / 2 := by
    calc Real.log (Nat.sqrt b : ℝ)
        ≤ Real.log (Real.sqrt y) := Real.log_le_log hsb_pos hsb_le_sqrt
      _ = Real.log y / 2 := Real.log_sqrt (by linarith)
  have hlog_sb_nn : 0 ≤ Real.log (Nat.sqrt b : ℝ) := Real.log_nonneg (by exact_mod_cast hsb1)
  have hlog_sb_sq : (Real.log (Nat.sqrt b : ℝ)) ^ 2 ≤ (1 / 4 : ℝ) * (Real.log y) ^ 2 := by
    nlinarith
  linarith

private lemma c102_prime_counts_ge {y : ℝ} (hy : Real.exp 8 ≤ y) :
    y / (24 * Real.log y) ≤
      (((Finset.Ioc (Nat.floor ((1 / 2 : ℝ) * y))
        (Nat.floor ((7 / 10 : ℝ) * y))).filter Nat.Prime).card : ℝ) ∧
    y / (24 * Real.log y) ≤
      (((Finset.Ioc (Nat.floor ((7 / 10 : ℝ) * y))
        (Nat.floor y)).filter Nat.Prime).card : ℝ) := by
  have hy_gt : (2500 : ℝ) < y := lt_of_lt_of_le c93_exp8_gt_2500 hy
  have hlogy_ge : (8 : ℝ) ≤ Real.log y := by
    have h := Real.log_le_log (Real.exp_pos 8) hy
    rw [Real.log_exp] at h
    exact h
  have hlogy_pos : 0 < Real.log y := by linarith
  set a := Nat.floor ((1 / 2 : ℝ) * y)
  set b := Nat.floor ((7 / 10 : ℝ) * y)
  set c := Nat.floor y
  have ha_le : (a : ℝ) ≤ (1 / 2 : ℝ) * y := Nat.floor_le (by linarith)
  have ha_gt : (1 / 2 : ℝ) * y - 1 < (a : ℝ) := by
    have := Nat.lt_floor_add_one ((1 / 2 : ℝ) * y)
    linarith
  have hb_le : (b : ℝ) ≤ (7 / 10 : ℝ) * y := Nat.floor_le (by linarith)
  have hb_gt : (7 / 10 : ℝ) * y - 1 < (b : ℝ) := by
    have := Nat.lt_floor_add_one ((7 / 10 : ℝ) * y)
    linarith
  have hc_le : (c : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hc_gt : y - 1 < (c : ℝ) := by
    have := Nat.lt_floor_add_one y
    linarith
  have ha30 : 30 ≤ a := by
    have : (30 : ℝ) ≤ (a : ℝ) := by linarith
    exact_mod_cast this
  have hab : a ≤ b := Nat.floor_mono (by linarith)
  have hba : b ≤ 2 * a := by
    have : (b : ℝ) ≤ ((2 * a : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  have hb30 : 30 ≤ b := le_trans ha30 hab
  have hbc : b ≤ c := Nat.floor_mono (by linarith)
  have hcb : c ≤ 2 * b := by
    have : (c : ℝ) ≤ ((2 * b : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  have h1 := c102_prime_card_from_psi hy ha30 hab hba (by linarith)
  have h2 := c102_prime_card_from_psi hy hb30 hbc hcb hc_le
  constructor
  · rw [div_eq_mul_inv, mul_inv, ← mul_assoc, ← div_eq_mul_inv, ← div_eq_mul_inv]
    rw [div_le_iff₀ hlogy_pos]
    linarith
  · rw [div_eq_mul_inv, mul_inv, ← mul_assoc, ← div_eq_mul_inv, ← div_eq_mul_inv]
    rw [div_le_iff₀ hlogy_pos]
    linarith

private lemma c102_corridor_exists {x : ℝ} (hx : Real.exp 16 ≤ x) :
    ∃ R0 S0 : Finset ℕ,
      R0 ⊆ (Finset.Ioc (Nat.floor ((1 / 2 : ℝ) * Real.sqrt x))
        (Nat.floor ((7 / 10 : ℝ) * Real.sqrt x))).filter Nat.Prime ∧
      S0 ⊆ (Finset.Ioc (Nat.floor ((7 / 10 : ℝ) * Real.sqrt x))
        (Nat.floor (Real.sqrt x))).filter Nat.Prime ∧
      R0.card = Nat.floor (Real.sqrt x / (12 * Real.log x)) ∧
      S0.card = Nat.floor (Real.sqrt x / (12 * Real.log x)) := by
  have hy : Real.exp 8 ≤ Real.sqrt x := c92_sqrt_ge_exp8 hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 16) hx
  have hlogx_ge : (16 : ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 16) hx
    rw [Real.log_exp] at h
    exact h
  have hlogx_pos : 0 < Real.log x := by linarith
  have hcounts := c102_prime_counts_ge hy
  have hscale : Real.sqrt x / (24 * Real.log (Real.sqrt x)) =
      Real.sqrt x / (12 * Real.log x) := by
    rw [Real.log_sqrt (le_of_lt hx_pos)]
    ring
  rw [hscale] at hcounts
  have hK_nn : 0 ≤ Real.sqrt x / (12 * Real.log x) := by positivity
  have hR_le : Nat.floor (Real.sqrt x / (12 * Real.log x)) ≤
      ((Finset.Ioc (Nat.floor ((1 / 2 : ℝ) * Real.sqrt x))
        (Nat.floor ((7 / 10 : ℝ) * Real.sqrt x))).filter Nat.Prime).card := by
    exact_mod_cast le_trans (Nat.floor_le hK_nn) hcounts.1
  have hS_le : Nat.floor (Real.sqrt x / (12 * Real.log x)) ≤
      ((Finset.Ioc (Nat.floor ((7 / 10 : ℝ) * Real.sqrt x))
        (Nat.floor (Real.sqrt x))).filter Nat.Prime).card := by
    exact_mod_cast le_trans (Nat.floor_le hK_nn) hcounts.2
  obtain ⟨R0, hR_sub, hR_card⟩ := Finset.exists_subset_card_eq hR_le
  obtain ⟨S0, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hS_le
  exact ⟨R0, S0, hR_sub, hS_sub, hR_card, hS_card⟩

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
  intro x hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 16) hx
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  obtain ⟨R0, S0, hR_sub, hS_sub, hR_card, hS_card⟩ := c102_corridor_exists hx
  have hK := c95_K_bounds hx
  have hR_ne : R0.Nonempty := Finset.card_pos.mp (by omega)
  have hS_ne : S0.Nonempty := Finset.card_pos.mp (by omega)
  set B : ℕ := Nat.floor ((7 / 10 : ℝ) * Real.sqrt x)
  have hR_B : ∀ r ∈ R0, r.Prime ∧ r ≤ B := by
    intro r hr
    have hmem := Finset.mem_filter.mp (hR_sub hr)
    exact ⟨hmem.2, (Finset.mem_Ioc.mp hmem.1).2⟩
  have hS_B : ∀ s ∈ S0, s.Prime ∧ B < s := by
    intro s hs
    have hmem := Finset.mem_filter.mp (hS_sub hs)
    exact ⟨hmem.2, (Finset.mem_Ioc.mp hmem.1).1⟩
  have hR_real : ∀ r ∈ R0, r.Prime ∧ (1 / 2 : ℝ) * Real.sqrt x < (r : ℝ) ∧
      (r : ℝ) ≤ (7 / 10 : ℝ) * Real.sqrt x := by
    intro r hr
    have hmem := Finset.mem_filter.mp (hR_sub hr)
    have hioc := Finset.mem_Ioc.mp hmem.1
    refine ⟨hmem.2, (Nat.floor_lt (by positivity)).mp hioc.1, ?_⟩
    exact le_trans (Nat.cast_le.mpr hioc.2) (Nat.floor_le (by positivity))
  have hS_real : ∀ s ∈ S0, s.Prime ∧ (7 / 10 : ℝ) * Real.sqrt x < (s : ℝ) ∧
      (s : ℝ) ≤ Real.sqrt x := by
    intro s hs
    have hmem := Finset.mem_filter.mp (hS_sub hs)
    have hioc := Finset.mem_Ioc.mp hmem.1
    refine ⟨hmem.2, (Nat.floor_lt (by positivity)).mp hioc.1, ?_⟩
    exact le_trans (Nat.cast_le.mpr hioc.2) (Nat.floor_le (by positivity))
  have hprod_lb : ∀ r ∈ R0, ∀ s ∈ S0, (7 / 20 : ℝ) * x < ((r * s + 1 : ℕ) : ℝ) := by
    intro r hr s hs
    have hr' := hR_real r hr
    have hs' := hS_real s hs
    have hmul : ((1 / 2 : ℝ) * Real.sqrt x) * ((7 / 10 : ℝ) * Real.sqrt x) < (r : ℝ) * (s : ℝ) :=
      mul_lt_mul'' hr'.2.1 hs'.2.1 (by positivity) (by positivity)
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx_pos)
    push_cast
    linarith
  have hcyclo := c96_corridor_cyclo_and_sum hx hR_sub hS_sub hR_card hS_card
  refine ⟨R0, S0, hR_ne, hS_ne, ?_, ?_, ?_⟩
  · intro r hr
    rw [← Real.sqrt_eq_rpow]
    exact hR_real r hr
  · intro s hs
    rw [← Real.sqrt_eq_rpow]
    exact hS_real s hs
  · dsimp only
    rw [← Real.sqrt_eq_rpow]
    refine ⟨c94_fiber_disjoint hR_B hS_B, ?_, hcyclo.1, ?_, ?_, hcyclo.2.1, hcyclo.2.2⟩
    · intro r hr q hq
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hq
      have hrm := Finset.mem_Ioc.mp (Finset.mem_filter.mp (hR_sub hr)).1
      have hsm := Finset.mem_Ioc.mp (Finset.mem_filter.mp (hS_sub hs)).1
      have hgeom := c93_corridor_geometry hx hrm.1 hrm.2 hsm.1 hsm.2
      exact ⟨hgeom.1, hgeom.2.1⟩
    · intro r hr z hz
      have hr' := hR_real r hr
      have hcard_le : ((S0.image (fun s => r * s + 1)).card : ℝ) ≤
          Real.sqrt x / (12 * Real.log x) := by
        have h1 : (S0.image (fun s => r * s + 1)).card ≤ S0.card := Finset.card_image_le
        rw [hS_card] at h1
        exact le_trans (Nat.cast_le.mpr h1) hK.2.1
      have hlb : ∀ q ∈ S0.image (fun s => r * s + 1), (7 / 20 : ℝ) * x < (q : ℝ) := by
        intro q hq
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hq
        exact hprod_lb r hr s hs
      exact c95_corridor_bt_bound hx hr'.2.1 (by linarith [hr'.2.2]) hr'.1 hz hcard_le hlb
    · intro s hs z hz
      have hs' := hS_real s hs
      set T : Finset ℕ := R0.image (fun r => r * s + 1)
      have hsub_idx := c95_corridor_index_subset hR_B hS_B hs
      have hsub :
          ((R0.biUnion (fun r => S0.image (fun t => r * t + 1))).filter
            (fun q : ℕ => (q : ℝ) ≤ z ∧ q ≡ 1 [MOD s])) ⊆
          T.filter (fun q : ℕ => (q : ℝ) ≤ z) := by
        intro q hq
        rw [Finset.mem_filter] at hq ⊢
        refine ⟨hsub_idx (Finset.mem_filter.mpr ⟨hq.1, hq.2.2⟩), hq.2.1⟩
      have hcard_sub :
          (((R0.biUnion (fun r => S0.image (fun t => r * t + 1))).filter
            (fun q : ℕ => (q : ℝ) ≤ z ∧ q ≡ 1 [MOD s])).card : ℝ) ≤
          ((T.filter (fun q : ℕ => (q : ℝ) ≤ z)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      have hT_card : (T.card : ℝ) ≤ Real.sqrt x / (12 * Real.log x) := by
        have h1 : T.card ≤ R0.card := Finset.card_image_le
        rw [hR_card] at h1
        exact le_trans (Nat.cast_le.mpr h1) hK.2.1
      have hT_lb : ∀ q ∈ T, (7 / 20 : ℝ) * x < (q : ℝ) := by
        intro q hq
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
        exact hprod_lb r hr s hs
      exact lt_of_le_of_lt hcard_sub
        (c95_corridor_bt_bound hx (by linarith [hs'.2.1]) hs'.2.2 hs'.1 hz hT_card hT_lb)

end PseudoprimesOrder2

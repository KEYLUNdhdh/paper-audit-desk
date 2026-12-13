import Mathlib

set_option autoImplicit false

namespace Audit.A2720

/-- Binary digit of `i` at position `j`, as a natural number. -/
def bitAt (i j : ℕ) : ℕ := i / 2 ^ j % 2

theorem bitAt_lt_two (i j : ℕ) : bitAt i j < 2 := Nat.mod_lt _ (by norm_num)

theorem bitAt_of_lt {n j : ℕ} (h : n < 2 ^ j) : bitAt n j = 0 := by
  unfold bitAt
  rw [Nat.div_eq_of_lt h]

theorem bitAt_two_pow (j k : ℕ) : bitAt (2 ^ j) k = if k = j then 1 else 0 := by
  by_cases hkj : k = j
  · subst hkj
    simp [bitAt, Nat.div_self (show 0 < 2 ^ k by positivity)]
  · simp only [hkj, ite_false]
    rcases lt_trichotomy k j with h | h | h
    · unfold bitAt
      rw [Nat.pow_div (le_of_lt h) (by norm_num : 0 < 2)]
      obtain ⟨t, ht⟩ : ∃ t, j - k = t + 1 := ⟨j - k - 1, by omega⟩
      rw [ht, pow_succ, mul_comm]
      exact Nat.mul_mod_right _ _
    · exact absurd h hkj
    · unfold bitAt
      rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) h)]
theorem bitAt_add_two_pow {n k : ℕ} (h : bitAt n k = 0) (m : ℕ) :
    bitAt (n + 2 ^ k) m = if m = k then 1 else bitAt n m := by
  have hstep : (n + 2 ^ k) / 2 ^ k = n / 2 ^ k + 1 := by
    have h1 := Nat.add_mul_div_left n 1 (show 0 < 2 ^ k by positivity)
    simpa using h1
  unfold bitAt at h ⊢
  by_cases hm : m = k
  · subst hm
    rw [if_pos rfl, hstep]
    omega
  · rw [if_neg hm]
    rcases lt_trichotomy m k with hmk | hmk | hmk
    · have hdiv : (n + 2 ^ k) / 2 ^ m = n / 2 ^ m + 2 ^ (k - m) := by
        rw [add_comm n (2 ^ k), Nat.add_div_of_dvd_right (pow_dvd_pow 2 (le_of_lt hmk)),
          Nat.pow_div (le_of_lt hmk) (by norm_num : 0 < 2)]
        exact add_comm _ _
      have hev : 2 ^ (k - m) % 2 = 0 := by
        obtain ⟨t, ht⟩ : ∃ t, k - m = t + 1 := ⟨k - m - 1, by omega⟩
        rw [ht, pow_succ, mul_comm]
        exact Nat.mul_mod_right _ _
      rw [hdiv]
      omega
    · exact absurd hmk hm
    · have h2m : 2 ^ m = 2 ^ k * 2 ^ (m - k) := by
        calc 2 ^ m = 2 ^ (k + (m - k)) := by rw [Nat.add_sub_cancel' (le_of_lt hmk)]
          _ = 2 ^ k * 2 ^ (m - k) := by rw [pow_add]
      have hA : (n + 2 ^ k) / 2 ^ m = ((n + 2 ^ k) / 2 ^ k) / 2 ^ (m - k) := by
        rw [Nat.div_div_eq_div_mul, h2m]
      have hB : n / 2 ^ m = (n / 2 ^ k) / 2 ^ (m - k) := by
        rw [Nat.div_div_eq_div_mul, h2m]
      have hdiv : (n + 2 ^ k) / 2 ^ m = n / 2 ^ m := by
        rw [hA, hB, hstep]
        obtain ⟨s, hs⟩ : ∃ s, 2 ^ (m - k) = 2 * s := by
          refine ⟨2 ^ (m - k - 1), ?_⟩
          have hmk1 : m - k = (m - k - 1) + 1 := by omega
          rw [hmk1, pow_succ]
          simp only [Nat.add_sub_cancel]
          ring
        obtain ⟨t, ht2⟩ : ∃ t, n / 2 ^ k = t + t := by
          refine ⟨(n / 2 ^ k) / 2, ?_⟩
          have hd := Nat.div_add_mod (n / 2 ^ k) 2
          omega
        have hspos : 0 < s := by
          have hp := pow_pos (show 0 < 2 by norm_num) (m - k)
          omega
        rw [hs, ht2]
        have hR : (t + t) / (2 * s) = t / s := by
          have htt : t + t = 2 * t := by ring
          rw [htt]
          exact Nat.mul_div_mul_left t s (by norm_num)
        rw [hR]
        apply Nat.div_eq_of_lt_le
        · have hdm := Nat.div_add_mod t s
          have hlt := Nat.mod_lt t hspos
          have e1 : (t / s) * (2 * s) = 2 * (s * (t / s)) := by ring
          rw [e1]
          omega
        · have hdm := Nat.div_add_mod t s
          have hlt := Nat.mod_lt t hspos
          have e2 : (t / s + 1) * (2 * s) = 2 * (s * (t / s)) + 2 * s := by ring
          rw [e2]
          omega
      rw [hdiv]

theorem bitAt_sum_range_add_div (r i : ℕ) :
    (∑ j ∈ Finset.range r, bitAt i j * 2 ^ j) + (i / 2 ^ r) * 2 ^ r = i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ]
    have hdiv : i / 2 ^ r = bitAt i r + 2 * (i / 2 ^ (r + 1)) := by
      have h1 : (i / 2 ^ r) / 2 = i / 2 ^ (r + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ]
      have h2 := Nat.div_add_mod (i / 2 ^ r) 2
      unfold bitAt
      omega
    have hmul2 : (i / 2 ^ r) * 2 ^ r
        = bitAt i r * 2 ^ r + (i / 2 ^ (r + 1)) * 2 ^ (r + 1) := by
      rw [pow_succ]
      calc (i / 2 ^ r) * 2 ^ r = (bitAt i r + 2 * (i / 2 ^ (r + 1))) * 2 ^ r := by rw [hdiv]
        _ = bitAt i r * 2 ^ r + (i / 2 ^ (r + 1)) * (2 ^ r * 2) := by ring
    linear_combination ih - hmul2

theorem bitAt_sum_of_lt {i r : ℕ} (h : i < 2 ^ r) :
    ∑ j ∈ Finset.range r, bitAt i j * 2 ^ j = i := by
  have hsum := bitAt_sum_range_add_div r i
  rw [Nat.div_eq_of_lt h] at hsum
  simpa using hsum

theorem bitAt_sub_two_pow {i l : ℕ} (h : bitAt i l = 1) :
    bitAt (i - 2 ^ l) l = 0 ∧ ∀ j : ℕ, j ≠ l → bitAt (i - 2 ^ l) j = bitAt i j := by
  have hq : (i / 2 ^ l) % 2 = 1 := h
  have hq1 : 1 ≤ i / 2 ^ l := by
    rcases Nat.eq_zero_or_pos (i / 2 ^ l) with h0 | hpos
    · rw [h0] at hq
      simp at hq
    · exact hpos
  have hle : 2 ^ l ≤ i := by
    calc 2 ^ l = 2 ^ l * 1 := by ring
      _ ≤ 2 ^ l * (i / 2 ^ l) := Nat.mul_le_mul_left _ hq1
      _ = (i / 2 ^ l) * 2 ^ l := by ring
      _ ≤ i := Nat.div_mul_le_self i _
  have hdiv : (i - 2 ^ l) / 2 ^ l = i / 2 ^ l - 1 := by
    apply Nat.div_eq_of_lt_le
    · have hmod := Nat.div_add_mod i (2 ^ l)
      have e1 : (i / 2 ^ l - 1) * 2 ^ l = 2 ^ l * (i / 2 ^ l) - 2 ^ l := by
        rw [tsub_mul, one_mul, mul_comm]
      rw [e1]
      omega
    · have hmod := Nat.div_add_mod i (2 ^ l)
      have hlt := Nat.mod_lt i (show 0 < 2 ^ l by positivity)
      have e2 : (i / 2 ^ l - 1 + 1) * 2 ^ l = 2 ^ l * (i / 2 ^ l) := by
        rw [Nat.sub_add_cancel hq1, mul_comm]
      rw [e2]
      omega
  have h0 : bitAt (i - 2 ^ l) l = 0 := by
    unfold bitAt
    rw [hdiv]
    omega
  refine ⟨h0, ?_⟩
  intro j hj
  have hadd := bitAt_add_two_pow h0 j
  rw [Nat.sub_add_cancel hle] at hadd
  rw [if_neg hj] at hadd
  exact hadd.symm
/-- The point `ω_i`, the sum of the basis vectors picked out by the binary digits of `i`. -/
def omegaOf {K : Type} [Field K] {r : ℕ} (v : Fin r → K) (i : ℕ) : K :=
  ∑ j : Fin r, (bitAt i (j : ℕ) : K) * v j

theorem omegaOf_zero {K : Type} [Field K] {r : ℕ} (v : Fin r → K) : omegaOf v 0 = 0 := by
  simp [omegaOf, bitAt]

theorem omegaOf_two_pow {K : Type} [Field K] {r : ℕ} (v : Fin r → K) {j : ℕ} (hj : j < r) :
    omegaOf v (2 ^ j) = v ⟨j, hj⟩ := by
  unfold omegaOf
  rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin r)]
  · simp [bitAt_two_pow]
  · intro k _ hkne
    have hkv : (k : ℕ) ≠ j := by
      intro hv
      exact hkne (Fin.ext hv)
    rw [bitAt_two_pow, if_neg hkv]
    simp
  · simp

theorem omegaOf_add_two_pow {K : Type} [Field K] {r : ℕ} (v : Fin r → K) {j : ℕ} (hj : j < r)
    {l : ℕ} (hl : l < 2 ^ j) :
    omegaOf v (l + 2 ^ j) = omegaOf v l + v ⟨j, hj⟩ := by
  have hbj : bitAt l j = 0 := bitAt_of_lt hl
  have hterm : ∀ k : Fin r, (bitAt (l + 2 ^ j) (k : ℕ) : K) * v k
      = (bitAt l (k : ℕ) : K) * v k + (if k = ⟨j, hj⟩ then v ⟨j, hj⟩ else 0) := by
    intro k
    by_cases hk : k = ⟨j, hj⟩
    · subst hk
      dsimp only
      rw [bitAt_add_two_pow hbj j, if_pos rfl, if_pos rfl, hbj]
      simp
    · have hkv : (k : ℕ) ≠ j := by
        intro hv
        exact hk (Fin.ext hv)
      rw [if_neg hk, bitAt_add_two_pow hbj (k : ℕ), if_neg hkv]
      simp
  unfold omegaOf
  rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin r)]
  · simp
  · intro k _ hkne
    rw [if_neg hkne]
  · simp

theorem omegaOf_injective {K : Type} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
    {r : ℕ} {v : Fin r → K} (hv : LinearIndependent (ZMod 2) v)
    {a b : ℕ} (ha : a < 2 ^ r) (hb : b < 2 ^ r)
    (h : omegaOf v a = omegaOf v b) : a = b := by
  have hbit : ∀ j : Fin r, bitAt a (j : ℕ) = bitAt b (j : ℕ) := by
    intro j
    have hsum : (∑ j : Fin r, ((bitAt a (j : ℕ) : ZMod 2) - (bitAt b (j : ℕ) : ZMod 2)) • v j) = 0 := by
      have hterm : ∀ j : Fin r, (((bitAt a (j : ℕ) : ZMod 2) - (bitAt b (j : ℕ) : ZMod 2)) • v j)
          = (bitAt a (j : ℕ) : K) * v j - (bitAt b (j : ℕ) : K) * v j := by
        intro j
        simp only [Algebra.smul_def, map_sub, map_natCast, sub_mul]
      rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_sub_distrib]
      show omegaOf v a - omegaOf v b = 0
      rw [h, sub_self]
    have hg := (Fintype.linearIndependent_iff.mp hv) _ hsum j
    have hcast : (bitAt a (j : ℕ) : ZMod 2) = (bitAt b (j : ℕ) : ZMod 2) := sub_eq_zero.mp hg
    have hmod : bitAt a (j : ℕ) % 2 = bitAt b (j : ℕ) % 2 := by
      have hme := (ZMod.natCast_eq_natCast_iff (bitAt a (j : ℕ)) (bitAt b (j : ℕ)) 2).mp hcast
      exact hme
    have ha2 := bitAt_lt_two a (j : ℕ)
    have hb2 := bitAt_lt_two b (j : ℕ)
    omega
  have hsuma := bitAt_sum_of_lt ha
  have hsumb := bitAt_sum_of_lt hb
  rw [← hsuma, ← hsumb]
  apply Finset.sum_congr rfl
  intro j hj
  have hjb := hbit ⟨j, Finset.mem_range.mp hj⟩
  exact congrArg (· * 2 ^ j) hjb
/-- The subspace vanishing polynomial `W_j`, as a product over the first `2^j` points. -/
noncomputable def wPoly {K : Type} [Field K] (ω : ℕ → K) (j : ℕ) : Polynomial K :=
  ∏ l ∈ Finset.range (2 ^ j), (Polynomial.X + Polynomial.C (ω l))

theorem wPoly_monic {K : Type} [Field K] (ω : ℕ → K) (j : ℕ) : (wPoly ω j).Monic := by
  unfold wPoly
  exact Polynomial.monic_prod_of_monic _ _ (fun l _ => Polynomial.monic_X_add_C _)

theorem wPoly_ne_zero {K : Type} [Field K] (ω : ℕ → K) (j : ℕ) : wPoly ω j ≠ 0 :=
  (wPoly_monic ω j).ne_zero

theorem natDegree_wPoly {K : Type} [Field K] (ω : ℕ → K) (j : ℕ) :
    (wPoly ω j).natDegree = 2 ^ j := by
  unfold wPoly
  rw [Polynomial.natDegree_prod]
  · simp [Polynomial.natDegree_X_add_C]
  · intro l _
    exact (Polynomial.monic_X_add_C _).ne_zero

theorem eval_wPoly_zero_at_point {K : Type} [Field K] [CharP K 2] (ω : ℕ → K)
    {j b : ℕ} (hb : b < 2 ^ j) : (wPoly ω j).eval (ω b) = 0 := by
  unfold wPoly
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hb)
  rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, CharTwo.add_self_eq_zero]

theorem eval_wPoly_ne_zero_of_forall_ne {K : Type} [Field K] [CharP K 2] (ω : ℕ → K)
    {j : ℕ} (h : ∀ l : ℕ, l < 2 ^ j → ω (2 ^ j) ≠ ω l) :
    (wPoly ω j).eval (ω (2 ^ j)) ≠ 0 := by
  unfold wPoly
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro l hl hsum
  rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hsum
  have hbl : ω (2 ^ j) = -(ω l) := eq_neg_of_add_eq_zero_left hsum
  rw [CharTwo.neg_eq] at hbl
  exact h l (Finset.mem_range.mp hl) hbl

theorem eval_wPoly_two_pow_ne_zero {K : Type} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
    {r : ℕ} {v : Fin r → K} (hv : LinearIndependent (ZMod 2) v) {j : ℕ} (hj : j < r) :
    (wPoly (omegaOf v) j).eval (omegaOf v (2 ^ j)) ≠ 0 := by
  apply eval_wPoly_ne_zero_of_forall_ne
  intro l hl heq
  have hjr : 2 ^ j < 2 ^ r := Nat.pow_lt_pow_right (by norm_num) hj
  have h2 := omegaOf_injective hv hjr (lt_trans hl hjr) heq
  omega

theorem eval_sum_aux {K : Type} [Field K] {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Polynomial K) (x : K) :
    Polynomial.eval x (∑ j ∈ s, f j) = ∑ j ∈ s, Polynomial.eval x (f j) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, Polynomial.eval_add, ih]

theorem eval_linForm_add {K : Type} [Field K] [CharP K 2] (s : Finset ℕ) (a : ℕ → K) (x y : K) :
    Polynomial.eval (x + y) (∑ k ∈ s, Polynomial.C (a k) * Polynomial.X ^ (2 ^ k))
      = Polynomial.eval x (∑ k ∈ s, Polynomial.C (a k) * Polynomial.X ^ (2 ^ k))
        + Polynomial.eval y (∑ k ∈ s, Polynomial.C (a k) * Polynomial.X ^ (2 ^ k)) := by
  rw [eval_sum_aux, eval_sum_aux, eval_sum_aux, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    add_pow_char_pow, mul_add]

theorem comp_linForm {K : Type} [Field K] [CharP K 2] (s : Finset ℕ) (a : ℕ → K) (v : K) :
    (∑ k ∈ s, Polynomial.C (a k) * Polynomial.X ^ (2 ^ k)).comp (Polynomial.X + Polynomial.C v)
      = (∑ k ∈ s, Polynomial.C (a k) * Polynomial.X ^ (2 ^ k))
        + Polynomial.C ((∑ k ∈ s, Polynomial.C (a k) * Polynomial.X ^ (2 ^ k)).eval v) := by
  have hterm : ∀ k : ℕ, (Polynomial.C (a k) * Polynomial.X ^ (2 ^ k)).comp (Polynomial.X + Polynomial.C v)
      = Polynomial.C (a k) * Polynomial.X ^ (2 ^ k) + Polynomial.C (a k * v ^ (2 ^ k)) := by
    intro k
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      add_pow_char_pow, ← map_pow]
    rw [mul_add, ← map_mul]
  rw [Polynomial.sum_comp, Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib]
  congr 1
  rw [eval_sum_aux]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  exact (map_sum Polynomial.C (fun k => a k * v ^ (2 ^ k)) s).symm
/-- The normalized factor `W_i(x) / W_i(ω_{2^i})` from equation (9) of the paper. -/
noncomputable def factorW {K : Type} [Field K] (ω : ℕ → K) (W : ℕ → Polynomial K) (i : ℕ) : Polynomial K :=
  Polynomial.C ((W i).eval (ω (2 ^ i)))⁻¹ * W i

/-- The recursively defined polynomials `Δ_i^m`, unfolded from the top level. -/
noncomputable def deltaAux {K : Type} [Field K] (L : ℕ) (W : ℕ → Polynomial K) (ω : ℕ → K)
    (d : ℕ → K) : ℕ → ℕ → Polynomial K
  | 0, m => Polynomial.C (d m)
  | f + 1, m => deltaAux L W ω d f m
      + factorW ω W (L - f - 1) * deltaAux L W ω d f (m + 2 ^ (L - f - 1))

/-- `Δ_i^m` for a transform of length `2^L`. -/
noncomputable def deltaAt {K : Type} [Field K] (L : ℕ) (W : ℕ → Polynomial K) (ω : ℕ → K)
    (d : ℕ → K) (i m : ℕ) : Polynomial K :=
  deltaAux L W ω d (L - i) m

theorem deltaAux_succ {K : Type} [Field K] (L : ℕ) (W : ℕ → Polynomial K) (ω : ℕ → K) (d : ℕ → K)
    (f m : ℕ) :
    deltaAux L W ω d (f + 1) m
      = deltaAux L W ω d f m + factorW ω W (L - f - 1) * deltaAux L W ω d f (m + 2 ^ (L - f - 1)) := rfl

theorem deltaAt_succ {K : Type} [Field K] (L : ℕ) (W : ℕ → Polynomial K) (ω : ℕ → K) (d : ℕ → K)
    {i : ℕ} (hi : i < L) (m : ℕ) :
    deltaAt L W ω d i m
      = deltaAt L W ω d (i + 1) m + factorW ω W i * deltaAt L W ω d (i + 1) (m + 2 ^ i) := by
  have h1 : L - i = (L - (i + 1)) + 1 := by omega
  have h2 : L - (L - (i + 1)) - 1 = i := by omega
  unfold deltaAt
  rw [h1, deltaAux_succ, h2]

theorem deltaAux_eval_add {K : Type} [Field K] [CharP K 2] {L : ℕ} (W : ℕ → Polynomial K)
    (ω : ℕ → K) (d : ℕ → K)
    (hW : ∀ i : ℕ, i < L → ∀ x y : K, (∃ b : ℕ, b < 2 ^ i ∧ y = ω b) → (W i).eval (x + y) = (W i).eval x)
    {f : ℕ} (hf : f ≤ L) (m : ℕ) (x y : K) (hy : ∃ b : ℕ, b < 2 ^ (L - f) ∧ y = ω b) :
    (deltaAux L W ω d f m).eval (x + y) = (deltaAux L W ω d f m).eval x := by
  induction f generalizing m with
  | zero => simp [deltaAux]
  | succ f ih =>
    obtain ⟨b, hb, hyb⟩ := hy
    subst hyb
    rw [show L - (f + 1) = L - f - 1 by omega] at hb
    have hb1 : b < 2 ^ (L - f) := by
      have hle : 2 ^ (L - f - 1) ≤ 2 ^ (L - f) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      exact lt_of_lt_of_le hb hle
    have ih1 := ih (by omega) m ⟨b, hb1, rfl⟩
    have ih2 := ih (by omega) (m + 2 ^ (L - f - 1)) ⟨b, hb1, rfl⟩
    have hw := hW (L - f - 1) (by omega) x (ω b) ⟨b, hb, rfl⟩
    rw [deltaAux_succ]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, factorW, Polynomial.eval_C]
    rw [ih1, ih2, hw]
theorem wPoly_succ_factor_of_form {K : Type} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
    {r : ℕ} {v : Fin r → K} {j : ℕ} (hj : j < r)
    (hform : ∃ a : ℕ → K, wPoly (omegaOf v) j
      = ∑ k ∈ Finset.range (j + 1), Polynomial.C (a k) * Polynomial.X ^ (2 ^ k)) :
    wPoly (omegaOf v) (j + 1)
      = wPoly (omegaOf v) j * (wPoly (omegaOf v) j
        + Polynomial.C ((wPoly (omegaOf v) j).eval (omegaOf v (2 ^ j)))) := by
  obtain ⟨a, ha⟩ := hform
  have hcomp : (wPoly (omegaOf v) j).comp (Polynomial.X + Polynomial.C (omegaOf v (2 ^ j)))
      = wPoly (omegaOf v) j
        + Polynomial.C ((wPoly (omegaOf v) j).eval (omegaOf v (2 ^ j))) := by
    rw [ha]
    exact comp_linForm _ _ _
  have hfactor : wPoly (omegaOf v) (j + 1)
      = wPoly (omegaOf v) j * (wPoly (omegaOf v) j).comp
        (Polynomial.X + Polynomial.C (omegaOf v (2 ^ j))) := by
    unfold wPoly
    have h2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
    rw [h2, Finset.prod_range_add]
    congr 1
    rw [Polynomial.prod_comp]
    apply Finset.prod_congr rfl
    intro l hl
    have hl2 : l < 2 ^ j := Finset.mem_range.mp hl
    have homega : omegaOf v (2 ^ j + l) = omegaOf v l + omegaOf v (2 ^ j) := by
      rw [add_comm (2 ^ j) l, omegaOf_add_two_pow v hj hl2, omegaOf_two_pow v hj]
    rw [homega]
    simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, map_add]
    ring
  rw [hfactor, hcomp]

theorem sum_pow_two_char {R : Type} [CommRing R] [CharP R 2] {ι : Type} [DecidableEq ι]
    (s : Finset ι) (t : ι → R) : (∑ k ∈ s, t k) ^ 2 = ∑ k ∈ s, (t k) ^ 2 := by
  have hsq : ∀ x y : R, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => add_pow_char_pow x y 2 1
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, hsq, ih]

theorem wPoly_form {K : Type} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
    {r : ℕ} {v : Fin r → K} :
    ∀ {j : ℕ}, j < r → ∃ a : ℕ → K, wPoly (omegaOf v) j
      = ∑ k ∈ Finset.range (j + 1), Polynomial.C (a k) * Polynomial.X ^ (2 ^ k) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun k => if k = 0 then 1 else 0, ?_⟩
    simp [wPoly, omegaOf_zero]
  | succ j ih =>
    intro hj
    obtain ⟨a, ha⟩ := ih (by omega)
    have hfactor := wPoly_succ_factor_of_form (show j < r by omega) ⟨a, ha⟩
    have hsquare : (wPoly (omegaOf v) j) ^ 2
        = ∑ k ∈ Finset.range (j + 1), Polynomial.C ((a k) ^ 2) * Polynomial.X ^ (2 ^ (k + 1)) := by
      rw [ha, sum_pow_two_char]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_pow, ← map_pow]
      congr 1
      rw [← pow_mul]
      congr 1
    have heform : Polynomial.C ((wPoly (omegaOf v) j).eval (omegaOf v (2 ^ j))) * wPoly (omegaOf v) j
        = ∑ k ∈ Finset.range (j + 1),
          Polynomial.C (((wPoly (omegaOf v) j).eval (omegaOf v (2 ^ j))) * a k) * Polynomial.X ^ (2 ^ k) := by
      rw [ha, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [← mul_assoc, ← map_mul]
    refine ⟨fun k => (if k ≤ j then ((wPoly (omegaOf v) j).eval (omegaOf v (2 ^ j))) * a k else 0)
      + (if k = 0 then 0 else (a (k - 1)) ^ 2), ?_⟩
    have hsum : (∑ k ∈ Finset.range (j + 2),
          Polynomial.C ((if k ≤ j then ((wPoly (omegaOf v) j).eval (omegaOf v (2 ^ j))) * a k else 0)
            + (if k = 0 then 0 else (a (k - 1)) ^ 2)) * Polynomial.X ^ (2 ^ k))
        = (∑ k ∈ Finset.range (j + 1),
            Polynomial.C (((wPoly (omegaOf v) j).eval (omegaOf v (2 ^ j))) * a k) * Polynomial.X ^ (2 ^ k))
          + (∑ k ∈ Finset.range (j + 1), Polynomial.C ((a k) ^ 2) * Polynomial.X ^ (2 ^ (k + 1))) := by
      have hsplit : ∀ k : ℕ,
          Polynomial.C ((if k ≤ j then ((wPoly (omegaOf v) j).eval (omegaOf v (2 ^ j))) * a k else 0)
            + (if k = 0 then 0 else (a (k - 1)) ^ 2)) * Polynomial.X ^ (2 ^ k)
          = Polynomial.C (if k ≤ j then ((wPoly (omegaOf v) j).eval (omegaOf v (2 ^ j))) * a k else 0)
              * Polynomial.X ^ (2 ^ k)
            + Polynomial.C (if k = 0 then 0 else (a (k - 1)) ^ 2) * Polynomial.X ^ (2 ^ k) := by
        intro k
        rw [map_add, add_mul]
      rw [Finset.sum_congr rfl (fun k _ => hsplit k), Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_range_succ]
        have hlast : Polynomial.C (if j + 1 ≤ j
              then ((wPoly (omegaOf v) j).eval (omegaOf v (2 ^ j))) * a (j + 1) else 0)
            * Polynomial.X ^ (2 ^ (j + 1)) = 0 := by
          rw [if_neg (by omega)]
          simp
        rw [hlast, add_zero]
        apply Finset.sum_congr rfl
        intro k hk
        have hk2 : k ≤ j := by have := Finset.mem_range.mp hk; omega
        rw [if_pos hk2]
      · rw [Finset.sum_range_succ']
        simp
    calc wPoly (omegaOf v) (j + 1)
        = (wPoly (omegaOf v) j) ^ 2
          + Polynomial.C ((wPoly (omegaOf v) j).eval (omegaOf v (2 ^ j))) * wPoly (omegaOf v) j := by
          rw [hfactor]; ring
      _ = (∑ k ∈ Finset.range (j + 1), Polynomial.C ((a k) ^ 2) * Polynomial.X ^ (2 ^ (k + 1)))
          + (∑ k ∈ Finset.range (j + 1),
            Polynomial.C (((wPoly (omegaOf v) j).eval (omegaOf v (2 ^ j))) * a k) * Polynomial.X ^ (2 ^ k)) := by
          rw [hsquare, heform]
      _ = (∑ k ∈ Finset.range (j + 1),
            Polynomial.C (((wPoly (omegaOf v) j).eval (omegaOf v (2 ^ j))) * a k) * Polynomial.X ^ (2 ^ k))
          + (∑ k ∈ Finset.range (j + 1), Polynomial.C ((a k) ^ 2) * Polynomial.X ^ (2 ^ (k + 1))) := by
          rw [add_comm]
      _ = ∑ k ∈ Finset.range (j + 2),
          Polynomial.C ((if k ≤ j then ((wPoly (omegaOf v) j).eval (omegaOf v (2 ^ j))) * a k else 0)
            + (if k = 0 then 0 else (a (k - 1)) ^ 2)) * Polynomial.X ^ (2 ^ k) := hsum.symm
theorem wPoly_eval_add {K : Type} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
    {r : ℕ} {v : Fin r → K} {j : ℕ} (hj : j < r) (x y : K) :
    (wPoly (omegaOf v) j).eval (x + y)
      = (wPoly (omegaOf v) j).eval x + (wPoly (omegaOf v) j).eval y := by
  obtain ⟨a, ha⟩ := wPoly_form (K := K) (v := v) hj
  rw [ha]
  exact eval_linForm_add _ _ _ _

theorem wPoly_derivative {K : Type} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
    {r : ℕ} {v : Fin r → K} :
    ∀ {i : ℕ}, i < r → Polynomial.derivative (wPoly (omegaOf v) i)
      = Polynomial.C (∏ j ∈ Finset.Ico 1 (2 ^ i), omegaOf v j) := by
  intro i
  induction i with
  | zero =>
    intro _
    have hw0 : wPoly (omegaOf v) 0 = Polynomial.X := by simp [wPoly, omegaOf_zero]
    rw [hw0]
    simp
  | succ i ih =>
    intro hi
    have hir : i < r := by omega
    have hiw := ih hir
    have hfactor := wPoly_succ_factor_of_form (K := K) (v := v) hir (wPoly_form (K := K) (v := v) hir)
    have hprod : (∏ j ∈ Finset.Ico 1 (2 ^ (i + 1)), omegaOf v j)
        = (∏ j ∈ Finset.Ico 1 (2 ^ i), omegaOf v j)
          * (wPoly (omegaOf v) i).eval (omegaOf v (2 ^ i)) := by
      have hle1 : 1 ≤ 2 ^ i := by
        have hpos : 0 < 2 ^ i := by positivity
        exact hpos
      have hle2 : 2 ^ i ≤ 2 ^ (i + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ i)
      have hsplit := (Finset.prod_Ico_consecutive (omegaOf v) hle1 hle2).symm
      rw [hsplit]
      congr 1
      have hIco : Finset.Ico (2 ^ i) (2 ^ (i + 1))
          = (Finset.range (2 ^ i)).image (fun t => t + 2 ^ i) := by
        ext j
        simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · intro hj
          have hj2 : j < 2 ^ i + 2 ^ i := by
            have h2 := hj.2
            rw [pow_succ] at h2
            have e2 : (2 : ℕ) ^ i * 2 = 2 ^ i + 2 ^ i := by ring
            omega
          exact ⟨j - 2 ^ i, by omega, by omega⟩
        · rintro ⟨t, ht, rfl⟩
          have h2 : t + 2 ^ i < 2 ^ i + 2 ^ i := by omega
          have e2 : (2 : ℕ) ^ i * 2 = 2 ^ i + 2 ^ i := by ring
          rw [pow_succ]
          omega
      rw [hIco, Finset.prod_image (fun x _ y _ hxy => by omega)]
      unfold wPoly
      rw [Polynomial.eval_prod]
      apply Finset.prod_congr rfl
      intro t ht
      have ht2 : t < 2 ^ i := Finset.mem_range.mp ht
      rw [omegaOf_add_two_pow v hir ht2, omegaOf_two_pow v hir]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      exact add_comm _ _
    rw [hfactor, Polynomial.derivative_mul]
    have hder2 : Polynomial.derivative (wPoly (omegaOf v) i
        + Polynomial.C ((wPoly (omegaOf v) i).eval (omegaOf v (2 ^ i))))
        = Polynomial.derivative (wPoly (omegaOf v) i) := by
      simp only [Polynomial.derivative_add, Polynomial.derivative_C, add_zero]
    rw [hder2, hiw, hprod, map_mul]
    have hcc : ∀ a b c : Polynomial K, a * (b + c) + b * a = a * c := by
      intro a b c
      have h2p : (2 : Polynomial K) = 0 := by
        rw [← Nat.cast_ofNat]
        exact CharP.cast_eq_zero _ _
      calc a * (b + c) + b * a = a * c + (b * a + a * b) := by ring
        _ = a * c + (b * a + b * a) := by rw [mul_comm a b]
        _ = a * c := by rw [← two_mul, h2p, zero_mul, add_zero]
    exact hcc _ _ _
/-- The polynomial `X_i` of the new basis, as a product of normalized factors. -/
noncomputable def xPoly {K : Type} [Field K] (r : ℕ) (ω : ℕ → K) (W : ℕ → Polynomial K) (i : ℕ) : Polynomial K :=
  ∏ j ∈ Finset.range r, (factorW ω W j) ^ (bitAt i j)

/-- The scalar `W'_l` from equation (27) of the paper. -/
noncomputable def wPrimeScalar {K : Type} [Field K] (ω : ℕ → K) (W : ℕ → Polynomial K) (l : ℕ) : K :=
  (∏ j ∈ Finset.Ico 1 (2 ^ l), ω j) / (W l).eval (ω (2 ^ l))

theorem factorW_wPoly_ne_zero {K : Type} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
    {r : ℕ} {v : Fin r → K} (hv : LinearIndependent (ZMod 2) v) {j : ℕ} (hj : j < r) :
    factorW (omegaOf v) (wPoly (omegaOf v)) j ≠ 0 := by
  unfold factorW
  apply mul_ne_zero _ (wPoly_ne_zero _ _)
  rw [Polynomial.C_ne_zero]
  exact inv_ne_zero (eval_wPoly_two_pow_ne_zero hv hj)

theorem natDegree_factorW_wPoly {K : Type} [Field K] (ω : ℕ → K) (j : ℕ)
    (hev : (wPoly ω j).eval (ω (2 ^ j)) ≠ 0) :
    (factorW ω (wPoly ω) j).natDegree = 2 ^ j := by
  unfold factorW
  rw [Polynomial.natDegree_C_mul (inv_ne_zero hev), natDegree_wPoly]

theorem natDegree_xPoly {K : Type} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
    {r : ℕ} {v : Fin r → K} (hv : LinearIndependent (ZMod 2) v)
    {i : ℕ} (hi : i < 2 ^ r) :
    (xPoly r (omegaOf v) (wPoly (omegaOf v)) i).natDegree = i := by
  unfold xPoly
  rw [Polynomial.natDegree_prod]
  · have hterm : ∀ j ∈ Finset.range r,
        ((factorW (omegaOf v) (wPoly (omegaOf v)) j) ^ (bitAt i j)).natDegree
          = bitAt i j * 2 ^ j := by
      intro j hj
      have hjr : j < r := Finset.mem_range.mp hj
      rw [Polynomial.natDegree_pow,
        natDegree_factorW_wPoly _ _ (eval_wPoly_two_pow_ne_zero hv hjr)]
    rw [Finset.sum_congr rfl hterm]
    exact bitAt_sum_of_lt hi
  · intro j hj
    exact pow_ne_zero _ (factorW_wPoly_ne_zero hv (Finset.mem_range.mp hj))

theorem natDegree_dh_le {K : Type} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
    {r : ℕ} {v : Fin r → K} (hv : LinearIndependent (ZMod 2) v)
    {h : ℕ} (hh2 : h ≤ 2 ^ r) (d : ℕ → K) :
    (∑ i ∈ Finset.range h, Polynomial.C (d i) * xPoly r (omegaOf v) (wPoly (omegaOf v)) i).natDegree
      ≤ h - 1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  have hii : i < h := Finset.mem_range.mp hi
  have hi2 : i < 2 ^ r := lt_of_lt_of_le hii hh2
  calc (Polynomial.C (d i) * xPoly r (omegaOf v) (wPoly (omegaOf v)) i).natDegree
      ≤ (xPoly r (omegaOf v) (wPoly (omegaOf v)) i).natDegree :=
        Polynomial.natDegree_C_mul_le _ _
    _ = i := natDegree_xPoly hv hi2
    _ ≤ h - 1 := by omega
theorem derivative_prod_finset {K : Type} [Field K] {ι : Type} [DecidableEq ι]
    (s : Finset ι) (f : ι → Polynomial K) :
    Polynomial.derivative (∏ j ∈ s, f j)
      = ∑ l ∈ s, (∏ j ∈ s.erase l, f j) * Polynomial.derivative (f l) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    have hal : ∀ l ∈ s, a ≠ l := by
      intro l hl h
      subst h
      exact has hl
    have hprod : ∀ l ∈ s, (∏ j ∈ (insert a s).erase l, f j) = f a * ∏ j ∈ s.erase l, f j := by
      intro l hl
      have h1 : (insert a s).erase l = insert a (s.erase l) := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hxl, rfl | hxs⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxl, hxs⟩
        · rintro (rfl | ⟨hxl, hxs⟩)
          · exact ⟨hal l hl, Or.inl rfl⟩
          · exact ⟨hxl, Or.inr hxs⟩
      rw [h1, Finset.prod_insert (fun hmem => has (Finset.mem_of_mem_erase hmem))]
    rw [Finset.prod_insert has, Polynomial.derivative_mul, ih, Finset.sum_insert has,
      Finset.erase_insert has]
    congr 1
    · exact mul_comm _ _
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l hl
      rw [hprod l hl, mul_assoc]

theorem derivative_xPoly {K : Type} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
    {r : ℕ} {v : Fin r → K} (hv : LinearIndependent (ZMod 2) v) :
    ∀ {i : ℕ}, i < 2 ^ r → Polynomial.derivative (xPoly r (omegaOf v) (wPoly (omegaOf v)) i)
      = ∑ l ∈ (Finset.range r).filter (fun l => bitAt i l = 1),
        Polynomial.C (wPrimeScalar (omegaOf v) (wPoly (omegaOf v)) l)
          * xPoly r (omegaOf v) (wPoly (omegaOf v)) (i - 2 ^ l) := by
  intro i hi
  have hFder : ∀ l : ℕ, l < r → Polynomial.derivative (factorW (omegaOf v) (wPoly (omegaOf v)) l)
      = Polynomial.C (wPrimeScalar (omegaOf v) (wPoly (omegaOf v)) l) := by
    intro l hl
    unfold factorW wPrimeScalar
    rw [Polynomial.derivative_C_mul, wPoly_derivative (K := K) (v := v) hl, ← map_mul,
      div_eq_mul_inv,
      mul_comm (∏ j ∈ Finset.Ico 1 (2 ^ l), omegaOf v j)
        (((wPoly (omegaOf v) l).eval (omegaOf v (2 ^ l)))⁻¹)]
  have hbit01 : ∀ l : ℕ, bitAt i l = 0 ∨ bitAt i l = 1 := by
    intro l
    have h2 := bitAt_lt_two i l
    omega
  unfold xPoly
  rw [derivative_prod_finset, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro l hl
  have hlr : l < r := Finset.mem_range.mp hl
  rcases hbit01 l with hb | hb
  · rw [hb]
    simp
  · rw [if_pos hb, hb, pow_one, hFder l hlr]
    have hsub := bitAt_sub_two_pow hb
    have hprod_eq : (∏ j ∈ Finset.range r,
          (factorW (omegaOf v) (wPoly (omegaOf v)) j) ^ (bitAt (i - 2 ^ l) j))
        = ∏ j ∈ (Finset.range r).erase l,
          (factorW (omegaOf v) (wPoly (omegaOf v)) j) ^ (bitAt i j) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hlr), hsub.1]
      simp only [pow_zero, one_mul]
      apply Finset.prod_congr rfl
      intro j hj
      have hjl : j ≠ l := (Finset.mem_erase.mp hj).1
      rw [hsub.2 j hjl]
    rw [hprod_eq, mul_comm]
def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2] [Algebra (ZMod 2) K] (r : ℕ) (v : Fin r → K),
    LinearIndependent (ZMod 2) v → ∀ j : ℕ, j < r →
      (∃ a : ℕ → K, wPoly (omegaOf v) j
        = ∑ k ∈ Finset.range (j + 1), Polynomial.C (a k) * Polynomial.X ^ (2 ^ k))
      ∧ ∀ x y : K, (wPoly (omegaOf v) j).eval (x + y)
        = (wPoly (omegaOf v) j).eval x + (wPoly (omegaOf v) j).eval y

def claim_2 : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2] [Algebra (ZMod 2) K] (r : ℕ) (v : Fin r → K),
    LinearIndependent (ZMod 2) v → ∀ L : ℕ, L ≤ r → ∀ i : ℕ, i ≤ L →
      ∀ (d : ℕ → K) (m : ℕ) (x y : K) (b : ℕ), b < 2 ^ i → y = omegaOf v b →
        (deltaAt L (wPoly (omegaOf v)) (omegaOf v) d i m).eval (x + y)
          = (deltaAt L (wPoly (omegaOf v)) (omegaOf v) d i m).eval x

def claim_3 : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2] [Algebra (ZMod 2) K] (r : ℕ) (v : Fin r → K),
    LinearIndependent (ZMod 2) v → ∀ i : ℕ, i < r →
      Polynomial.derivative (wPoly (omegaOf v) i)
        = Polynomial.C (∏ j ∈ Finset.Ico 1 (2 ^ i), omegaOf v j)

def claim_4 : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2] [Algebra (ZMod 2) K] (r : ℕ) (v : Fin r → K),
    LinearIndependent (ZMod 2) v → ∀ h : ℕ, 1 ≤ h → h ≤ 2 ^ r → ∀ d : ℕ → K,
      (∑ i ∈ Finset.range h, Polynomial.C (d i) * xPoly r (omegaOf v) (wPoly (omegaOf v)) i).natDegree
        ≤ h - 1

def claim_5 : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2] [Algebra (ZMod 2) K] (r : ℕ) (v : Fin r → K),
    LinearIndependent (ZMod 2) v → ∀ j b : ℕ, b < 2 ^ j →
      (wPoly (omegaOf v) j).eval (omegaOf v b) = 0

def claim_6 : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2] [Algebra (ZMod 2) K] (r : ℕ) (v : Fin r → K),
    LinearIndependent (ZMod 2) v → ∀ j : ℕ, j < r →
      (wPoly (omegaOf v) j).eval (omegaOf v (2 ^ j)) ≠ 0

def claim_7 : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2] [Algebra (ZMod 2) K] (r : ℕ) (v : Fin r → K),
    LinearIndependent (ZMod 2) v → ∀ j : ℕ, (wPoly (omegaOf v) j).natDegree = 2 ^ j

def claim_8 : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2] [Algebra (ZMod 2) K] (r : ℕ) (v : Fin r → K),
    LinearIndependent (ZMod 2) v → ∀ i : ℕ, i < 2 ^ r →
      (xPoly r (omegaOf v) (wPoly (omegaOf v)) i).natDegree = i

def claim_9 : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2] [Algebra (ZMod 2) K] (r : ℕ) (v : Fin r → K),
    LinearIndependent (ZMod 2) v → ∀ L : ℕ, L ≤ r → ∀ i : ℕ, i ≤ L →
      ∀ (d : ℕ → K) (m : ℕ),
        (deltaAt L (wPoly (omegaOf v)) (omegaOf v) d i m).natDegree ≤ 2 ^ L / 2 ^ i - 1

def claim_10 : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2] [Algebra (ZMod 2) K] (r : ℕ) (v : Fin r → K),
    LinearIndependent (ZMod 2) v → ∀ i : ℕ, i < 2 ^ r →
      xPoly r (omegaOf v) (wPoly (omegaOf v)) i
        = ∑ l ∈ (Finset.range r).filter (fun l => bitAt i l = 1),
          Polynomial.C (wPrimeScalar (omegaOf v) (wPoly (omegaOf v)) l)
            * xPoly r (omegaOf v) (wPoly (omegaOf v)) (i - 2 ^ l)

def claim_11 : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2] [Algebra (ZMod 2) K] (r : ℕ) (v : Fin r → K),
    LinearIndependent (ZMod 2) v → ∀ i : ℕ, i < 2 ^ r →
      Polynomial.derivative (xPoly r (omegaOf v) (wPoly (omegaOf v)) i)
        = ∑ l ∈ (Finset.range r).filter (fun l => bitAt i l = 1),
          Polynomial.C (wPrimeScalar (omegaOf v) (wPoly (omegaOf v)) l)
            * xPoly r (omegaOf v) (wPoly (omegaOf v)) (i - 2 ^ l)

theorem prove_claim_1 : claim_1 := by
  intro K _ _ _ r v hv j hj
  exact ⟨wPoly_form hj, fun x y => wPoly_eval_add hj x y⟩

theorem prove_claim_2 : claim_2 := by
  intro K _ _ _ r v hv L hLr i hi d m x y b hb hyb
  subst hyb
  unfold deltaAt
  have hb' : b < 2 ^ (L - (L - i)) := by
    rw [Nat.sub_sub_self hi]
    exact hb
  refine deltaAux_eval_add _ _ _ ?_ (by omega) _ _ _ ⟨b, hb', rfl⟩
  intro i' hi' x' y' hy'
  obtain ⟨b', hb', hyb'⟩ := hy'
  subst hyb'
  have h1 := wPoly_eval_add (K := K) (v := v) (show i' < r by omega) x' (omegaOf v b')
  have h2 := eval_wPoly_zero_at_point (omegaOf v) hb'
  rw [h1, h2, add_zero]

theorem prove_claim_3 : claim_3 := by
  intro K _ _ _ r v hv i hi
  exact wPoly_derivative hi

theorem prove_claim_4 : claim_4 := by
  intro K _ _ _ r v hv h _hh1 hh2 d
  exact natDegree_dh_le hv hh2 d

theorem prove_claim_5 : claim_5 := by
  intro K _ _ _ r v hv j b hb
  exact eval_wPoly_zero_at_point (omegaOf v) hb

theorem prove_claim_6 : claim_6 := by
  intro K _ _ _ r v hv j hj
  exact eval_wPoly_two_pow_ne_zero hv hj

theorem prove_claim_7 : claim_7 := by
  intro K _ _ _ r v hv j
  exact natDegree_wPoly (omegaOf v) j

theorem prove_claim_8 : claim_8 := by
  intro K _ _ _ r v hv i hi
  exact natDegree_xPoly hv hi
theorem prove_claim_11 : claim_11 := by
  intro K _ _ _ r v hv i hi
  exact derivative_xPoly hv hi

theorem refute_claim_9 : ¬ claim_9 := by
  intro h9
  haveI : Fintype (GaloisField 2 3) := Fintype.ofFinite _
  have hfr : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 := by
    have hcard := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 3)
    rw [GaloisField.card 2 3 (by norm_num)] at hcard
    have h2 : Nat.card (ZMod 2) = 2 := by simp
    rw [h2] at hcard
    exact (Nat.pow_right_injective (by norm_num : 2 ≤ 2) hcard).symm
  have hb2 : Module.Basis (Fin 3) (ZMod 2) (GaloisField 2 3) :=
    (Module.finBasis (ZMod 2) (GaloisField 2 3)).reindex (finCongr hfr)
  have hv : LinearIndependent (ZMod 2) ⇑hb2 := hb2.linearIndependent
  specialize h9 (GaloisField 2 3) 3 ⇑hb2 hv 3 (by norm_num) 2 (by norm_num) (fun m => if m = 4 then (1 : GaloisField 2 3) else 0) 0
  have hdelta : deltaAt 3 (wPoly (omegaOf ⇑hb2)) (omegaOf ⇑hb2)
        (fun m => if m = 4 then (1 : GaloisField 2 3) else 0) 2 0
      = factorW (omegaOf ⇑hb2) (wPoly (omegaOf ⇑hb2)) 2 := by
    simp [deltaAt, deltaAux, deltaAux_succ, factorW]
  have hdeg : (deltaAt 3 (wPoly (omegaOf ⇑hb2)) (omegaOf ⇑hb2)
        (fun m => if m = 4 then (1 : GaloisField 2 3) else 0) 2 0).natDegree = 4 := by
    rw [hdelta]
    unfold factorW
    rw [Polynomial.natDegree_C_mul (inv_ne_zero (eval_wPoly_two_pow_ne_zero hv (show 2 < 3 by norm_num))), natDegree_wPoly]
    norm_num
  rw [hdeg] at h9
  norm_num at h9

theorem refute_claim_10 : ¬ claim_10 := by
  intro h10
  have hv : LinearIndependent (ZMod 2) (fun _ : Fin 1 => (1 : ZMod 2)) := by
    rw [linearIndependent_unique_iff]
    simp
  specialize h10 (ZMod 2) 1 (fun _ => (1 : ZMod 2)) hv 1 (by norm_num)
  have hleft : xPoly 1 (omegaOf (fun _ : Fin 1 => (1 : ZMod 2)))
        (wPoly (omegaOf (fun _ : Fin 1 => (1 : ZMod 2)))) 1 = Polynomial.X := by
    simp [xPoly, factorW, wPoly, omegaOf, bitAt, Fin.sum_univ_one]
  have hright : (∑ l ∈ (Finset.range 1).filter (fun l => bitAt 1 l = 1),
        Polynomial.C (wPrimeScalar (omegaOf (fun _ : Fin 1 => (1 : ZMod 2)))
          (wPoly (omegaOf (fun _ : Fin 1 => (1 : ZMod 2)))) l)
          * xPoly 1 (omegaOf (fun _ : Fin 1 => (1 : ZMod 2)))
            (wPoly (omegaOf (fun _ : Fin 1 => (1 : ZMod 2)))) (1 - 2 ^ l))
      = 1 := by
    rw [show (Finset.range 1).filter (fun l => bitAt 1 l = 1) = {0} by decide]
    simp [xPoly, factorW, wPoly, omegaOf, bitAt, wPrimeScalar, Fin.sum_univ_one]
  rw [hleft, hright] at h10
  have hd := congrArg Polynomial.degree h10
  simp at hd

end Audit.A2720

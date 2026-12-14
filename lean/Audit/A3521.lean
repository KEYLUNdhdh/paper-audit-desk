import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3521

/-- A slice of a three-variable function, in one of the three forms from the paper. -/
def IsSlice3 {α : Type} {F : Type} [Field F] (s : α → α → α → F) : Prop :=
  (∃ (h : α → F) (g : α → α → F), ∀ x y z, s x y z = h x * g y z) ∨
  (∃ (h : α → F) (g : α → α → F), ∀ x y z, s x y z = h y * g x z) ∨
  (∃ (h : α → F) (g : α → α → F), ∀ x y z, s x y z = h z * g x y)

/-- A decomposition of a three-variable function into m slices, valid on a finset. -/
def HasSliceDecompOn {α : Type} {F : Type} [Field F] (S : Finset α)
    (T : α → α → α → F) (m : Nat) : Prop :=
  ∃ s : Fin m → (α → α → α → F), (∀ i, IsSlice3 (s i)) ∧
    ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, T x y z = ∑ i, s i x y z

/-- A decomposition of a three-variable function into m slices, valid everywhere. -/
def HasSliceDecomp {α : Type} {F : Type} [Field F] (T : α → α → α → F) (m : Nat) : Prop :=
  ∃ s : Fin m → (α → α → α → F), (∀ i, IsSlice3 (s i)) ∧
    ∀ x y z, T x y z = ∑ i, s i x y z

/-- Hamming weight of a boolean vector. -/
def wt {n : Nat} (x : Fin n → Bool) : Nat :=
  ∑ i, (x i).toNat

/-- The product function used for subsets of an n-element set. -/
def Tbool {n : Nat} (x y z : Fin n → Bool) : ℝ :=
  ∏ i, (2 - ((x i).toNat : ℝ) - ((y i).toNat : ℝ) - ((z i).toNat : ℝ))

/-- The truncated sum of binomial coefficients up to n/3, as a real number. -/
def binomSumThird (n : Nat) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), if 3 * k ≤ n then (n.choose k : ℝ) else 0

/-- The truncated character sum appearing in the proof of Theorem 5. -/
def charSum (D n : Nat) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), if 3 * k ≤ 2 * n then (n.choose k : ℝ) * ((D : ℝ) - 1) ^ k else 0

/-- The constant c_D from Theorem 5. -/
noncomputable def cD (D : Nat) : ℝ :=
  3 / (2 : ℝ) ^ ((2 : ℝ) / 3) * ((D : ℝ) - 1) ^ ((2 : ℝ) / 3)

/-- If a nonnegative sequence is eventually at most b + eps for every positive eps, its limsup is at most b. -/
theorem aux_limsup_le {u : Nat → ℝ} {b : ℝ} (hu : ∀ n, 0 ≤ u n)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, u n ≤ b + ε) :
    Filter.limsup u Filter.atTop ≤ b := by
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u := by
    refine ⟨0, fun a ha => ?_⟩
    rw [Filter.eventually_map] at ha
    obtain ⟨n, hn⟩ := ha.exists
    have hn0 := hu n
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  exact Filter.limsup_le_of_le hcob (h ε hε)

/-- The n-th root of a linear function tends to 1. -/
theorem aux_nthroot_tendsto_one :
    Filter.Tendsto (fun n : Nat => (3 * ((n : ℝ) + 1)) ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun n : Nat => 3 * ((n : ℝ) + 1)) Filter.atTop Filter.atTop := by
    have ha : Filter.Tendsto (fun n : Nat => (n : ℝ) + 1) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact (ha.atTop_mul_const (by norm_num : (0:ℝ) < 3)).congr (fun n => by ring)
  have h2 : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
    have ho := Real.isLittleO_log_id_atTop
    exact Asymptotics.IsLittleO.tendsto_div_nhds_zero ho
  have h3 : Filter.Tendsto (fun n : Nat => Real.log (3 * ((n : ℝ) + 1)) / (3 * ((n : ℝ) + 1)))
      Filter.atTop (nhds 0) := h2.comp h1
  have h4 : Filter.Tendsto (fun n : Nat => (3 * ((n : ℝ) + 1)) / (n : ℝ)) Filter.atTop (nhds 3) := by
    have hev : (fun n : Nat => (3 * ((n : ℝ) + 1)) / (n : ℝ)) =ᶠ[Filter.atTop]
        (fun n : Nat => 3 + 3 / (n : ℝ)) := by
      filter_upwards [Filter.eventually_atTop.2 ⟨1, fun n hn => hn⟩] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp
    have ht : Filter.Tendsto (fun n : Nat => 3 / (n : ℝ)) Filter.atTop (nhds 0) := by
      exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hlim : Filter.Tendsto (fun n : Nat => 3 + 3 / (n : ℝ)) Filter.atTop (nhds 3) := by
      have hconst : Filter.Tendsto (fun _ : Nat => (3:ℝ)) Filter.atTop (nhds 3) := tendsto_const_nhds
      simpa using hconst.add ht
    exact Filter.Tendsto.congr' hev.symm hlim
  have hlog : Filter.Tendsto (fun n : Nat => Real.log (3 * ((n : ℝ) + 1)) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    have hev : (fun n : Nat => Real.log (3 * ((n : ℝ) + 1)) / (3 * ((n : ℝ) + 1)) *
        ((3 * ((n : ℝ) + 1)) / (n : ℝ))) =
        (fun n : Nat => Real.log (3 * ((n : ℝ) + 1)) / (n : ℝ)) := by
      funext n
      by_cases hn : (n : ℝ) = 0
      · simp [hn]
      · have hpos : (3 * ((n : ℝ) + 1)) ≠ 0 := by positivity
        field_simp
    have hm := h3.mul h4
    simp only [zero_mul] at hm
    exact hev ▸ hm
  have hev2 : (fun n : Nat => (3 * ((n : ℝ) + 1)) ^ ((n : ℝ)⁻¹)) =ᶠ[Filter.atTop]
      (fun n : Nat => Real.exp (Real.log (3 * ((n : ℝ) + 1)) / (n : ℝ))) := by
    filter_upwards [Filter.eventually_atTop.2 ⟨1, fun n hn => hn⟩] with n hn
    have hpos : (0:ℝ) < 3 * ((n : ℝ) + 1) := by positivity
    rw [Real.rpow_def_of_pos hpos, div_eq_mul_inv]
  have hexp : Filter.Tendsto (fun n : Nat => Real.exp (Real.log (3 * ((n : ℝ) + 1)) / (n : ℝ)))
      Filter.atTop (nhds 1) := by
    have := (Real.continuous_exp.tendsto 0).comp hlog
    simpa only [Function.comp_def, Real.exp_zero] using this
  exact Filter.Tendsto.congr' hev2.symm hexp

/-- Binomial truncated sum bound up to n/3. -/
theorem aux_binomSumThird_le (n : Nat) :
    binomSumThird n ≤ (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ n := by
  have hC3nn : (0:ℝ) ≤ 3 / (2 : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  have hSnn : (0:ℝ) ≤ binomSumThird n := by
    apply Finset.sum_nonneg
    intro k _
    split_ifs <;> positivity
  have hfact : ∀ k : Nat, 3 * k ≤ n →
      (1:ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 3) * (1 / 2) ^ k := by
    intro k hk
    have hk1 : (k : ℝ) ≤ (n : ℝ) / 3 := by
      have hcast : (3 * k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
      push_cast at hcast
      linarith
    have heq : (2 : ℝ) ^ ((n : ℝ) / 3) * (1 / 2) ^ k = (2 : ℝ) ^ ((n : ℝ) / 3 - (k : ℝ)) := by
      have h1 : (1 / 2 : ℝ) ^ k = ((2 : ℝ) ^ (k : ℝ))⁻¹ := by
        rw [Real.rpow_natCast]
        rw [one_div, inv_pow]
      rw [h1, ← div_eq_mul_inv, ← Real.rpow_sub (by norm_num : (0:ℝ) < 2)]
    rw [heq]
    apply Real.one_le_rpow (by norm_num)
    linarith
  have hterm : binomSumThird n ≤ (3 / 2 : ℝ) ^ n * (2 : ℝ) ^ ((n : ℝ) / 3) := by
    have hsum1 : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (1 / 2) ^ k) = (3 / 2 : ℝ) ^ n := by
      have h := add_pow ((1 / 2 : ℝ)) (1 : ℝ) n
      simp only [one_pow, mul_one] at h
      have h32 : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
      rw [h32] at h
      rw [h]
      apply Finset.sum_congr rfl
      intro k _
      ring
    calc binomSumThird n
        ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (1 / 2) ^ k * (2 : ℝ) ^ ((n : ℝ) / 3) := by
          apply Finset.sum_le_sum
          intro k _
          by_cases hk : 3 * k ≤ n
          · simp only [binomSumThird, hk, if_true]
            have hcnn : (0:ℝ) ≤ (n.choose k : ℝ) := by positivity
            have hf := hfact k hk
            have hle := mul_le_mul_of_nonneg_left hf hcnn
            calc (n.choose k : ℝ) = (n.choose k : ℝ) * 1 := by ring
              _ ≤ (n.choose k : ℝ) * ((2 : ℝ) ^ ((n : ℝ) / 3) * (1 / 2) ^ k) := hle
              _ = (n.choose k : ℝ) * (1 / 2) ^ k * (2 : ℝ) ^ ((n : ℝ) / 3) := by ring
          · simp only [binomSumThird, hk, if_false]
            positivity
      _ = (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (1 / 2) ^ k) * (2 : ℝ) ^ ((n : ℝ) / 3) := by
          rw [Finset.sum_mul]
      _ = (3 / 2 : ℝ) ^ n * (2 : ℝ) ^ ((n : ℝ) / 3) := by rw [hsum1]
  have hcubed : (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = 27 / 4 := by
    have h2cubed : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = (4 : ℝ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    rw [div_pow, h2cubed]
    norm_num
  have h2cube : ∀ m : Nat, ((2 : ℝ) ^ ((m : ℝ) / 3)) ^ 3 = (2 : ℝ) ^ m := by
    intro m
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((m : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    have hcast3 : ((m : ℝ) / 3) * (((3 : Nat) : ℝ)) = (m : ℝ) := by push_cast; ring
    rw [hcast3, Real.rpow_natCast]
  refine le_of_pow_le_pow_left₀ (by norm_num : (3:Nat) ≠ 0)
    (pow_nonneg hC3nn n) ?_
  calc (binomSumThird n) ^ 3
      ≤ ((3 / 2 : ℝ) ^ n * (2 : ℝ) ^ ((n : ℝ) / 3)) ^ 3 :=
        pow_le_pow_left₀ hSnn hterm 3
    _ = (27 / 4 : ℝ) ^ n := by
        rw [mul_pow, ← pow_mul, h2cube, show n * 3 = 3 * n from mul_comm n 3, pow_mul]
        have h32 : ((3 / 2 : ℝ) ^ 3) = 27 / 8 := by norm_num
        rw [h32, ← mul_pow]
        norm_num
    _ = ((3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ n) ^ 3 := by
        rw [← pow_mul, mul_comm n 3, pow_mul, hcubed]

/-- Character truncated sum bound. -/
theorem aux_charSum_le {D n : Nat} (hD : 3 ≤ D) :
    charSum D n ≤ (cD D) ^ n := by
  have hDcast : (3:ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hrnn : (0:ℝ) ≤ (D : ℝ) - 1 := by linarith
  have hrpos : (0:ℝ) < (D : ℝ) - 1 := by linarith
  have hs1 : (1:ℝ) ≤ ((D : ℝ) - 1) / 2 := by linarith
  have hsnn : (0:ℝ) ≤ ((D : ℝ) - 1) / 2 := by linarith
  have hcnn : (0:ℝ) ≤ cD D := by
    unfold cD
    apply mul_nonneg
    · exact div_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _)
    · exact Real.rpow_nonneg hrnn _
  have hSnn : (0:ℝ) ≤ charSum D n := by
    apply Finset.sum_nonneg
    intro k _
    split_ifs <;> positivity
  have hrpowcube : ∀ (a : ℝ) (m : Nat), 0 ≤ a → (a ^ ((m : ℝ) / 3)) ^ 3 = a ^ m := by
    intro a m ha
    rw [← Real.rpow_natCast (a ^ ((m : ℝ) / 3)) 3, ← Real.rpow_mul ha]
    have hcast3 : ((m : ℝ) / 3) * (((3 : Nat) : ℝ)) = (m : ℝ) := by push_cast; ring
    rw [hcast3, Real.rpow_natCast]
  have hbound0 : charSum D n ≤ (((D : ℝ) - 1) + ((D : ℝ) - 1) / 2) ^ n *
      ((((D : ℝ) - 1) / 2) ^ ((n : ℝ) / 3))⁻¹ := by
    have hsumfull : (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ((D : ℝ) - 1) ^ k * (((D : ℝ) - 1) / 2) ^ (n - k)) =
        (((D : ℝ) - 1) + ((D : ℝ) - 1) / 2) ^ n := by
      have h := add_pow ((D : ℝ) - 1) (((D : ℝ) - 1) / 2) n
      rw [h]
      apply Finset.sum_congr rfl
      intro k _
      ring
    calc charSum D n
        ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * ((D : ℝ) - 1) ^ k *
            (((D : ℝ) - 1) / 2) ^ (n - k) * ((((D : ℝ) - 1) / 2) ^ ((n : ℝ) / 3))⁻¹ := by
          apply Finset.sum_le_sum
          intro k hk
          rw [Finset.mem_range] at hk
          by_cases hcond : 3 * k ≤ 2 * n
          · simp only [charSum, hcond, ite_true]
            have hkn : k ≤ n := by omega
            have hexpnn : (0:ℝ) ≤ ((n : ℝ) - (k : ℝ)) - (n : ℝ) / 3 := by
              have hcast : ((3 * k : Nat) : ℝ) ≤ ((2 * n : Nat) : ℝ) := by exact_mod_cast hcond
              push_cast at hcast
              linarith
            have hfact : (1:ℝ) ≤ (((D : ℝ) - 1) / 2) ^ (n - k) *
                ((((D : ℝ) - 1) / 2) ^ ((n : ℝ) / 3))⁻¹ := by
              have heq : (((D : ℝ) - 1) / 2) ^ (n - k) *
                  ((((D : ℝ) - 1) / 2) ^ ((n : ℝ) / 3))⁻¹ =
                  (((D : ℝ) - 1) / 2) ^ (((n : ℝ) - (k : ℝ)) - (n : ℝ) / 3) := by
                have hcastsub : (((n - k : Nat)) : ℝ) = (n : ℝ) - (k : ℝ) := by
                  rw [Nat.cast_sub hkn]
                calc (((D : ℝ) - 1) / 2) ^ (n - k) *
                    ((((D : ℝ) - 1) / 2) ^ ((n : ℝ) / 3))⁻¹
                    = (((D : ℝ) - 1) / 2) ^ (((n - k : Nat)) : ℝ) /
                      (((D : ℝ) - 1) / 2) ^ ((n : ℝ) / 3) := by
                      rw [Real.rpow_natCast]
                      exact (div_eq_mul_inv _ _).symm
                  _ = (((D : ℝ) - 1) / 2) ^ (((n : ℝ) - (k : ℝ)) - (n : ℝ) / 3) := by
                      rw [hcastsub, ← Real.rpow_sub (by linarith : (0:ℝ) < ((D : ℝ) - 1) / 2)]
              rw [heq]
              exact Real.one_le_rpow hs1 hexpnn
            have hbase : (0:ℝ) ≤ (n.choose k : ℝ) * ((D : ℝ) - 1) ^ k := by positivity
            calc (n.choose k : ℝ) * ((D : ℝ) - 1) ^ k
                = (n.choose k : ℝ) * ((D : ℝ) - 1) ^ k * 1 := by ring
              _ ≤ (n.choose k : ℝ) * ((D : ℝ) - 1) ^ k *
                  ((((D : ℝ) - 1) / 2) ^ (n - k) *
                    ((((D : ℝ) - 1) / 2) ^ ((n : ℝ) / 3))⁻¹) :=
                  mul_le_mul_of_nonneg_left hfact hbase
              _ = (n.choose k : ℝ) * ((D : ℝ) - 1) ^ k * (((D : ℝ) - 1) / 2) ^ (n - k) *
                  ((((D : ℝ) - 1) / 2) ^ ((n : ℝ) / 3))⁻¹ := by ring
          · simp only [charSum, hcond, ite_false]
            positivity
      _ = (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * ((D : ℝ) - 1) ^ k *
            (((D : ℝ) - 1) / 2) ^ (n - k)) * ((((D : ℝ) - 1) / 2) ^ ((n : ℝ) / 3))⁻¹ := by
          rw [Finset.sum_mul]
      _ = (((D : ℝ) - 1) + ((D : ℝ) - 1) / 2) ^ n *
            ((((D : ℝ) - 1) / 2) ^ ((n : ℝ) / 3))⁻¹ := by rw [hsumfull]
  have hcDcube : (cD D) ^ 3 = (27 / 4 : ℝ) * ((D : ℝ) - 1) ^ 2 := by
    have h2cube : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = (4 : ℝ) := by
      have h := hrpowcube 2 2 (by norm_num)
      have hcast : (((2 : Nat) : ℝ)) = (2 : ℝ) := by norm_num
      rw [hcast] at h
      rw [h]
      norm_num
    have hrcube : (((D : ℝ) - 1) ^ ((2 : ℝ) / 3)) ^ 3 = ((D : ℝ) - 1) ^ 2 := by
      have h := hrpowcube ((D : ℝ) - 1) 2 hrnn
      have hcast : (((2 : Nat) : ℝ)) = (2 : ℝ) := by norm_num
      rw [hcast] at h
      exact h
    unfold cD
    rw [mul_pow, div_pow, h2cube, hrcube]
    norm_num
  refine le_of_pow_le_pow_left₀ (by norm_num : (3:Nat) ≠ 0) (pow_nonneg hcnn n) ?_
  calc (charSum D n) ^ 3
      ≤ ((((D : ℝ) - 1) + ((D : ℝ) - 1) / 2) ^ n *
          ((((D : ℝ) - 1) / 2) ^ ((n : ℝ) / 3))⁻¹) ^ 3 :=
        pow_le_pow_left₀ hSnn hbound0 3
    _ = ((27 / 4 : ℝ) * ((D : ℝ) - 1) ^ 2) ^ n := by
        rw [mul_pow, inv_pow, hrpowcube _ _ hsnn, ← pow_mul]
        have hbase : ((((D : ℝ) - 1) + ((D : ℝ) - 1) / 2) ^ 3) / (((D : ℝ) - 1) / 2) =
            (27 / 4 : ℝ) * ((D : ℝ) - 1) ^ 2 := by
          have hr0 : ((D : ℝ) - 1) ≠ 0 := ne_of_gt hrpos
          field_simp
          ring
        have hleft : ∀ a b : ℝ, (a ^ n) * (b ^ n)⁻¹ = (a / b) ^ n := by
          intro a b
          rw [div_pow, div_eq_mul_inv]
        rw [show n * 3 = 3 * n from mul_comm n 3, pow_mul, hleft, hbase]
    _ = ((cD D) ^ n) ^ 3 := by
        rw [← pow_mul, mul_comm n 3, pow_mul, hcDcube]

/-- Cardinality of boolean vectors of a given weight. -/
theorem aux_card_wt_eq {n k : Nat} :
    (Finset.univ.filter (fun x : Fin n → Bool => wt x = k)).card = n.choose k := by
  have hwtcard : ∀ a : Fin n → Bool,
      (Finset.univ.filter (fun i => a i = true)).card = wt a := by
    intro a
    unfold wt
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    cases h : a i <;> simp [h]
  have hbij : (Finset.univ.filter (fun x : Fin n → Bool => wt x = k)).card =
      (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij' (fun a _ => Finset.univ.filter (fun i => a i = true))
      (fun S _ => fun i => decide (i ∈ S)) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by rw [hwtcard, ha]⟩
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have heq : Finset.univ.filter (fun i => decide (i ∈ S) = true) = S := by
        ext i
        simp
      rw [← hwtcard, heq, hS.2]
    · intro a _
      funext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases h : a i <;> simp [h]
    · intro S _
      ext i
      simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
/-- Hamming weight is at most the ambient dimension. -/
theorem aux_wt_le {n : Nat} (x : Fin n → Bool) : wt x ≤ n := by
  unfold wt
  calc (∑ i, (x i).toNat) ≤ ∑ _i : Fin n, 1 := by
        apply Finset.sum_le_sum
        intro i _
        cases x i <;> simp
    _ = n := by simp

/-- Summing a function of the weight over all boolean vectors, grouped by weight. -/
theorem aux_sum_wt {n : Nat} (g : Nat → ℝ) :
    (∑ x : Fin n → Bool, g (wt x)) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * g k := by
  have hmaps : ∀ x ∈ (Finset.univ : Finset (Fin n → Bool)), wt x ∈ Finset.range (n + 1) := by
    intro x _
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (aux_wt_le x)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro k _
  have hinner : (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => wt x = k), g (wt x)) =
      ((Finset.univ.filter (fun x : Fin n → Bool => wt x = k)).card : ℝ) * g k := by
    rw [Finset.sum_eq_card_nsmul (b := g k)]
    · rw [nsmul_eq_mul]
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [hx]
  rw [hinner, aux_card_wt_eq]

/-- Proof step: three subset vectors of a sunflower-free family have a coordinate of pattern 0,1,1 in some order, exactly when their pairwise intersections differ. -/
def claim_9 : Prop :=
  ∀ (n : Nat) (x y z : Fin n → Bool),
    (((fun i => x i && y i) = (fun i => x i && z i)) ∧
      ((fun i => x i && y i) = (fun i => y i && z i))) ↔
    ∀ i, ((x i && y i) ≤ (z i)) ∧ ((x i && z i) ≤ (y i)) ∧ ((y i && z i) ≤ (x i))

theorem prove_claim_9 : claim_9 := by
  intro n x y z
  have key : ∀ a b c : Bool,
      ((a && b) = (a && c) ∧ (a && b) = (b && c)) ↔
      ((a && b) ≤ c) ∧ ((a && c) ≤ b) ∧ ((b && c) ≤ a) := by
    intro a b c
    cases a <;> cases b <;> cases c <;> decide
  constructor
  · intro h i
    exact (key (x i) (y i) (z i)).1 ⟨congrFun h.1 i, congrFun h.2 i⟩
  · intro h
    constructor
    · funext i
      exact ((key (x i) (y i) (z i)).2 (h i)).1
    · funext i
      exact ((key (x i) (y i) (z i)).2 (h i)).2

/-- Proof step: the product function is nonzero exactly when no coordinate has coordinate sum 2. -/
def claim_10 : Prop :=
  ∀ (n : Nat) (x y z : Fin n → Bool),
    Tbool x y z ≠ 0 ↔ ∀ i, (x i).toNat + (y i).toNat + (z i).toNat ≠ 2

theorem prove_claim_10 : claim_10 := by
  intro n x y z
  unfold Tbool
  rw [Finset.prod_ne_zero_iff]
  constructor
  · intro h i hsum
    have hf := h i (Finset.mem_univ i)
    apply hf
    have hcast : ((x i).toNat : ℝ) + ((y i).toNat : ℝ) + ((z i).toNat : ℝ) = 2 := by
      exact_mod_cast hsum
    linarith
  · intro h i _
    intro hf0
    apply h i
    have hreal : ((x i).toNat : ℝ) + ((y i).toNat : ℝ) + ((z i).toNat : ℝ) = 2 := by
      linarith
    have hnat : ((x i).toNat + (y i).toNat + (z i).toNat : ℝ) = ((2 : Nat) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hnat

/-- Proof step: boolean vectors of weight at most m are counted by the truncated binomial sum. -/
def claim_11 : Prop :=
  ∀ (n m : Nat),
    (Finset.univ.filter (fun x : Fin n → Bool => wt x ≤ m)).card =
      ∑ k ∈ Finset.range (n + 1), if k ≤ m then n.choose k else 0

theorem prove_claim_11 : claim_11 := by
  intro n m
  have hmaps : Set.MapsTo (wt (n := n))
      ↑(Finset.univ.filter (fun x : Fin n → Bool => wt x ≤ m)) ↑(Finset.range (n + 1)) := by
    intro x hx
    simp only [Finset.coe_filter, Finset.coe_univ, Set.mem_setOf_eq, Set.mem_univ, true_and] at hx
    simp only [Finset.coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le (aux_wt_le x)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k ≤ m
  · simp only [hk, ite_true]
    have hfilter : (Finset.univ.filter (fun x : Fin n → Bool => wt x ≤ m)).filter
        (fun x : Fin n → Bool => wt x = k) =
        Finset.univ.filter (fun x : Fin n → Bool => wt x = k) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        exact h.2
      · intro h
        exact ⟨by rw [h]; exact hk, h⟩
    rw [hfilter, aux_card_wt_eq]
  · simp only [hk, ite_false]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    omega

/-- Proof step: the capset capacity sum over boolean weights equals one plus C, all to the n. -/
def claim_13 : Prop :=
  ∀ (n : Nat) (C : ℝ),
    (∑ x : Fin n → Bool, C ^ (n - wt x)) = (1 + C) ^ n

theorem prove_claim_13 : claim_13 := by
  intro n C
  rw [aux_sum_wt (fun k => C ^ (n - k)), add_pow]
  apply Finset.sum_congr rfl
  intro k _
  simp
  ring
/-- A family of boolean vectors with no k-sunflower, where a sunflower has all pairwise intersections equal. -/
def SunflowerFreeBool {n : Nat} (k : Nat) (S : Finset (Fin n → Bool)) : Prop :=
  ∀ t : Fin k → (Fin n → Bool), (∀ i, t i ∈ S) → Function.Injective t →
    ¬ ∃ P : Fin n → Bool, ∀ i j, i ≠ j → ∀ x, (t i x && t j x) = P x

/-- A family of vectors over ZMod D with no k-sunflower in the all-equal-or-all-different coordinate sense. -/
def SunflowerFreeZD {D n : Nat} (k : Nat) (A : Finset (Fin n → ZMod D)) : Prop :=
  ∀ t : Fin k → (Fin n → ZMod D), (∀ i, t i ∈ A) → Function.Injective t →
    ¬ ∀ i, (∀ j l, t j i = t l i) ∨ (∀ j l, j ≠ l → t j i ≠ t l i)

/-- Conjecture 1: the Erdos-Rado sunflower conjecture. -/
def claim_1 : Prop :=
  ∀ k : Nat, 3 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (α : Type) [Fintype α] [DecidableEq α] (m : Nat) (F : Finset (Finset α)),
      (∀ s ∈ F, s.card = m) →
      (∀ t : Fin k → Finset α, (∀ i, t i ∈ F) → Function.Injective t →
        ¬ ∃ P : Finset α, ∀ i j, i ≠ j → t i ∩ t j = P) →
      (F.card : ℝ) ≤ C ^ m

/-- Conjecture 2: the Erdos-Szemeredi sunflower conjecture. -/
def claim_2 : Prop :=
  ∀ k : Nat, 3 ≤ k → ∃ c : ℝ, 0 < c ∧ c < 2 ∧
    ∀ (n : Nat) (S : Finset (Fin n → Bool)), SunflowerFreeBool k S →
      (S.card : ℝ) < c ^ n

/-- Conjecture 4: the sunflower conjecture over ZMod D. -/
def claim_5 : Prop :=
  ∀ (k D : Nat), k ≤ D → ∃ b : ℝ, 0 < b ∧
    ∀ (n : Nat) (A : Finset (Fin n → ZMod D)), SunflowerFreeZD k A →
      (A.card : ℝ) ≤ b ^ n

/-- Lemma 6: the slice rank of a diagonal three-variable function equals the cardinality of the index set. -/
def claim_8 : Prop :=
  ∀ (α : Type) [Fintype α] (F : Type) [Field F] (T : α → α → α → F),
    (∀ x y z, T x y z ≠ 0 ↔ x = y ∧ y = z) →
    HasSliceDecomp T (Fintype.card α) ∧
      ∀ m : Nat, HasSliceDecomp T m → Fintype.card α ≤ m
/-- Proof step of Theorem 5: removing the factor 3 by amplification. -/
def claim_7 : Prop :=
  ∀ (a c0 : ℝ) (n : Nat), 0 ≤ a → 0 < c0 →
    (∀ k : Nat, 1 ≤ k → a ^ k ≤ 3 * (c0 ^ n) ^ k) → a ≤ c0 ^ n

theorem prove_claim_7 : claim_7 := by
  intro a c0 n ha hc0 hbound
  by_contra hcon
  push_neg at hcon
  have hcnpos : (0:ℝ) < c0 ^ n := pow_pos hc0 n
  have hr1 : (1:ℝ) < a / (c0 ^ n) := by
    rw [one_lt_div hcnpos]
    exact hcon
  have hrk : ∀ k : Nat, 1 ≤ k → (a / (c0 ^ n)) ^ k ≤ 3 := by
    intro k hk
    rw [div_pow, div_le_iff₀ (pow_pos hcnpos k)]
    have := hbound k hk
    linarith [this]
  have htend : Filter.Tendsto (fun k : Nat => (a / (c0 ^ n)) ^ k) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hr1
  have hev := (htend.eventually_gt_atTop (3:ℝ)).and (Filter.eventually_ge_atTop 1)
  obtain ⟨k, hk3, hk1⟩ := hev.exists
  have hle := hrk k hk1
  linarith

/-- Theorem 3, bound part: a sunflower-free family of subsets of an n-element set is at most 3(n+1) times the truncated binomial sum, given the slice decomposition count and the slice rank lower input from Lemma 6. -/
def claim_3 : Prop :=
  ∀ (n : Nat) (S : Finset (Fin n → Bool)), SunflowerFreeBool 3 S →
    (∀ l : Nat, ∀ x ∈ S.filter (fun x : Fin n → Bool => wt x = l),
      ∀ y ∈ S.filter (fun x : Fin n → Bool => wt x = l),
      ∀ z ∈ S.filter (fun x : Fin n → Bool => wt x = l),
      Tbool x y z ≠ 0 ↔ x = y ∧ y = z) →
    (∀ l : Nat, ∃ m : Nat,
      HasSliceDecompOn (S.filter (fun x : Fin n → Bool => wt x = l)) Tbool m ∧
      m ≤ 3 * (∑ k ∈ Finset.range (n + 1), if 3 * k ≤ n then n.choose k else 0)) →
    (∀ (l m : Nat), HasSliceDecompOn (S.filter (fun x : Fin n → Bool => wt x = l)) Tbool m →
      (S.filter (fun x : Fin n → Bool => wt x = l)).card ≤ m) →
    (S.card : ℝ) ≤ 3 * ((n : ℝ) + 1) * binomSumThird n

theorem prove_claim_3 : claim_3 := by
  intro n S _hsfree _hdiag hdecomp hlower
  have hmaps : Set.MapsTo (wt (n := n)) ↑S ↑(Finset.range (n + 1)) := by
    intro x _
    simp only [Finset.coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le (aux_wt_le x)
  have hpart := Finset.card_eq_sum_card_fiberwise hmaps
  have hnat : S.card ≤ (n + 1) * (3 *
      (∑ k ∈ Finset.range (n + 1), if 3 * k ≤ n then n.choose k else 0)) := by
    rw [hpart]
    calc (∑ l ∈ Finset.range (n + 1), (S.filter (fun x : Fin n → Bool => wt x = l)).card)
        ≤ ∑ _l ∈ Finset.range (n + 1), (3 *
            (∑ k ∈ Finset.range (n + 1), if 3 * k ≤ n then n.choose k else 0)) := by
          apply Finset.sum_le_sum
          intro l _
          obtain ⟨m, hmdecomp, hmle⟩ := hdecomp l
          exact le_trans (hlower l m hmdecomp) hmle
      _ = (n + 1) * (3 *
            (∑ k ∈ Finset.range (n + 1), if 3 * k ≤ n then n.choose k else 0)) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hcastsum : ((∑ k ∈ Finset.range (n + 1), if 3 * k ≤ n then n.choose k else 0 : Nat) : ℝ) =
      binomSumThird n := by
    unfold binomSumThird
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> simp
  calc (S.card : ℝ)
      ≤ (((n + 1) * (3 *
          (∑ k ∈ Finset.range (n + 1), if 3 * k ≤ n then n.choose k else 0)) : Nat) : ℝ) := by
        exact_mod_cast hnat
    _ = 3 * ((n : ℝ) + 1) * binomSumThird n := by
        rw [Nat.cast_mul, Nat.cast_mul, hcastsum]
        push_cast
        ring

/-- Theorem 5, first bound: given the diagonal property, the character slice decomposition count, and the slice rank lower input from Lemma 6, the set is at most 3 c_D to the n. -/
def claim_6 : Prop :=
  ∀ (D n : Nat), 3 ≤ D → ∀ (A : Finset (Fin n → ZMod D))
    (T : (Fin n → ZMod D) → (Fin n → ZMod D) → (Fin n → ZMod D) → ℂ),
    SunflowerFreeZD 3 A →
    (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, T x y z ≠ 0 ↔ x = y ∧ y = z) →
    (∃ m : Nat, HasSliceDecompOn A T m ∧
      m ≤ 3 * (∑ k ∈ Finset.range (n + 1), if 3 * k ≤ 2 * n then n.choose k * (D - 1) ^ k else 0)) →
    (∀ m : Nat, HasSliceDecompOn A T m → A.card ≤ m) →
    (A.card : ℝ) ≤ 3 * (cD D) ^ n

theorem prove_claim_6 : claim_6 := by
  intro D n hD A T _hfree _hdiag hdecomp hlower
  obtain ⟨m, hmdecomp, hmle⟩ := hdecomp
  have hcardle : A.card ≤ 3 *
      (∑ k ∈ Finset.range (n + 1), if 3 * k ≤ 2 * n then n.choose k * (D - 1) ^ k else 0) :=
    le_trans (hlower m hmdecomp) hmle
  have hcastsum : ((∑ k ∈ Finset.range (n + 1), if 3 * k ≤ 2 * n then n.choose k * (D - 1) ^ k else 0 : Nat) : ℝ) =
      charSum D n := by
    unfold charSum
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : 3 * k ≤ 2 * n
    · simp only [hk, ite_true]
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by
        have : (3:ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
        linarith
      have hcastsub : (((D - 1 : Nat)) : ℝ) = (D : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ D)]
        simp
      rw [Nat.cast_mul, Nat.cast_pow, hcastsub]
    · simp only [hk, ite_false]
      simp
  calc (A.card : ℝ)
      ≤ ((3 * (∑ k ∈ Finset.range (n + 1), if 3 * k ≤ 2 * n then n.choose k * (D - 1) ^ k else 0) : Nat) : ℝ) := by
        exact_mod_cast hcardle
    _ = 3 * charSum D n := by
        rw [Nat.cast_mul, hcastsum]
        norm_num
    _ ≤ 3 * (cD D) ^ n :=
        mul_le_mul_of_nonneg_left (aux_charSum_le hD) (by norm_num)
/-- Theorem 3, capacity part: the limsup bound from the finite-n bound. -/
def claim_4 : Prop :=
  ∀ (F3 : Nat → Nat) (μ : ℝ),
    μ = Filter.limsup (fun n : Nat => ((F3 n : ℝ)) ^ ((n : ℝ)⁻¹)) Filter.atTop →
    (∀ n : Nat, (F3 n : ℝ) ≤ 3 * ((n : ℝ) + 1) * binomSumThird n) →
    μ ≤ 3 / (2 : ℝ) ^ ((2 : ℝ) / 3)

theorem prove_claim_4 : claim_4 := by
  intro F3 μ hμ hbound
  have hC3pos : (0:ℝ) < 3 / (2 : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  have hbinomnn : ∀ n : Nat, (0:ℝ) ≤ binomSumThird n := by
    intro n
    unfold binomSumThird
    apply Finset.sum_nonneg
    intro k _
    split_ifs <;> positivity
  have hrootpow : ∀ (a : ℝ) (n : Nat), 0 ≤ a → n ≠ 0 → (a ^ n) ^ ((n : ℝ)⁻¹) = a := by
    intro a n ha hn
    rw [← Real.rpow_natCast a n, ← Real.rpow_mul ha]
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [mul_inv_cancel₀ hnR, Real.rpow_one]
  rw [hμ]
  apply aux_limsup_le
  · intro n
    exact Real.rpow_nonneg (by positivity) _
  · intro ε hε
    have hevfact : ∀ᶠ (n : Nat) in Filter.atTop,
        (3 * ((n : ℝ) + 1)) ^ ((n : ℝ)⁻¹) ≤ 1 + ε / (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) := by
      have hlt : ∀ᶠ (n : Nat) in Filter.atTop,
          (3 * ((n : ℝ) + 1)) ^ ((n : ℝ)⁻¹) < 1 + ε / (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) :=
        aux_nthroot_tendsto_one.eventually (Iio_mem_nhds (by
          have hpos : (0:ℝ) < ε / (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) := div_pos hε hC3pos
          linarith))
      exact hlt.mono fun n hn => le_of_lt hn
    filter_upwards [hevfact, Filter.eventually_ge_atTop 1] with n hfact hn1
    have hn0 : n ≠ 0 := by omega
    have hnRnn : (0:ℝ) ≤ ((n : ℝ)⁻¹) := by positivity
    calc ((F3 n : ℝ)) ^ ((n : ℝ)⁻¹)
        ≤ (3 * ((n : ℝ) + 1) * binomSumThird n) ^ ((n : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) (hbound n) hnRnn
      _ ≤ (3 * ((n : ℝ) + 1) * (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ n) ^ ((n : ℝ)⁻¹) :=
          Real.rpow_le_rpow (mul_nonneg (by positivity) (hbinomnn n))
            (mul_le_mul_of_nonneg_left (aux_binomSumThird_le n) (by positivity)) hnRnn
      _ = (3 * ((n : ℝ) + 1)) ^ ((n : ℝ)⁻¹) * (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) := by
          rw [Real.mul_rpow (by positivity) (pow_nonneg hC3pos.le n),
            hrootpow _ _ hC3pos.le hn0]
      _ ≤ (1 + ε / (3 / (2 : ℝ) ^ ((2 : ℝ) / 3))) * (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_right hfact hC3pos.le
      _ = 3 / (2 : ℝ) ^ ((2 : ℝ) / 3) + ε := by
          field_simp

/-- Theorem 8: the sunflower-free capacity is at most the square root of one plus the capset capacity, given monotonicity and the even-dimensional bound from the proof. -/
def claim_14 : Prop :=
  ∀ (F3 : Nat → Nat) (C μ : ℝ), 1 ≤ C →
    μ = Filter.limsup (fun n : Nat => ((F3 n : ℝ)) ^ ((n : ℝ)⁻¹)) Filter.atTop →
    (∀ n : Nat, F3 n ≤ F3 (n + 1)) →
    (∀ m : Nat, (F3 (2 * m) : ℝ) ≤ (1 + C) ^ m) →
    μ ≤ Real.sqrt (1 + C)

theorem prove_claim_14 : claim_14 := by
  intro F3 C μ hC hμ hmono heven
  have hmonoM : Monotone F3 := monotone_nat_of_le_succ hmono
  have hC1pos : (0:ℝ) < 1 + C := by linarith
  have hratio : Filter.Tendsto (fun n : Nat => (((n / 2 + 1 : Nat)) : ℝ) / (n : ℝ))
      Filter.atTop (nhds (1 / 2)) := by
    have htop : Filter.Tendsto (fun n : Nat => (1 / 2 : ℝ) + ((n : ℝ)⁻¹)) Filter.atTop (nhds (1 / 2)) := by
      have h1 : Filter.Tendsto (fun n : Nat => ((n : ℝ)⁻¹)) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hconst : Filter.Tendsto (fun _ : Nat => (1 / 2 : ℝ)) Filter.atTop (nhds (1 / 2)) :=
        tendsto_const_nhds
      simpa using hconst.add h1
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hnR : (0:ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) hn)
      rw [le_div_iff₀ hnR]
      have hnat : n ≤ 2 * (n / 2 + 1) := by omega
      have hcast : (n : ℝ) ≤ 2 * (((n / 2 + 1 : Nat)) : ℝ) := by exact_mod_cast hnat
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hnR : (0:ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) hn)
      have hnR0 : (n : ℝ) ≠ 0 := ne_of_gt hnR
      rw [div_le_iff₀ hnR]
      have hcast1 : (((n / 2 + 1 : Nat)) : ℝ) = ((n / 2 : Nat) : ℝ) + 1 := by push_cast; ring
      have hcast2 : ((n / 2 : Nat) : ℝ) ≤ (n : ℝ) / 2 := by
        have hnat2 : 2 * (n / 2) ≤ n := by omega
        have hcast3 : ((2 * (n / 2) : Nat) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat2
        push_cast at hcast3
        linarith
      have hgoal : (((n / 2 : Nat) : ℝ) + 1) ≤ (1 / 2 + ((n : ℝ)⁻¹)) * (n : ℝ) := by
        have heq : (1 / 2 + ((n : ℝ)⁻¹)) * (n : ℝ) = (n : ℝ) / 2 + 1 := by
          field_simp
        rw [heq]
        linarith [hcast2]
      rw [hcast1]
      exact hgoal
  have hpowtend : Filter.Tendsto (fun n : Nat => (1 + C) ^ ((((n / 2 + 1 : Nat)) : ℝ) / (n : ℝ)))
      Filter.atTop (nhds (Real.sqrt (1 + C))) := by
    have heq : (fun n : Nat => (1 + C) ^ ((((n / 2 + 1 : Nat)) : ℝ) / (n : ℝ))) =
        (fun n : Nat => Real.exp (Real.log (1 + C) * ((((n / 2 + 1 : Nat)) : ℝ) / (n : ℝ)))) := by
      funext n
      rw [Real.rpow_def_of_pos hC1pos]
    rw [heq]
    have ht := (Real.continuous_exp.tendsto (Real.log (1 + C) * (1 / 2))).comp
      (tendsto_const_nhds.mul hratio)
    have hsqrt : Real.exp (Real.log (1 + C) * (1 / 2)) = Real.sqrt (1 + C) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hC1pos]
    rw [hsqrt] at ht
    exact ht
  rw [hμ]
  apply aux_limsup_le
  · intro n
    exact Real.rpow_nonneg (by positivity) _
  · intro ε hε
    have hevlt : ∀ᶠ n in Filter.atTop,
        (1 + C) ^ ((((n / 2 + 1 : Nat)) : ℝ) / (n : ℝ)) < Real.sqrt (1 + C) + ε :=
      hpowtend.eventually (Iio_mem_nhds (by linarith : Real.sqrt (1 + C) < Real.sqrt (1 + C) + ε))
    filter_upwards [hevlt, Filter.eventually_ge_atTop 1] with n hlt hn1
    have hFle : (F3 n : ℝ) ≤ (1 + C) ^ (n / 2 + 1) := by
      have hle1 : F3 n ≤ F3 (2 * (n / 2 + 1)) := hmonoM (by omega)
      have hle1R : (F3 n : ℝ) ≤ (F3 (2 * (n / 2 + 1)) : ℝ) := by exact_mod_cast hle1
      exact le_trans hle1R (heven (n / 2 + 1))
    calc ((F3 n : ℝ)) ^ ((n : ℝ)⁻¹)
        ≤ ((1 + C) ^ (n / 2 + 1)) ^ ((n : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) hFle (by positivity)
      _ = (1 + C) ^ ((((n / 2 + 1 : Nat)) : ℝ) / (n : ℝ)) := by
          rw [← Real.rpow_natCast (1 + C) (n / 2 + 1), ← Real.rpow_mul (by linarith : (0:ℝ) ≤ 1 + C)]
          congr 1
      _ ≤ Real.sqrt (1 + C) + ε := le_of_lt hlt
/-- Proof step: the three-term character sum from orthogonality, with values 0, 1, 3 as printed. -/
def claim_12 : Prop :=
  ∀ (D : Nat) [NeZero D], ∀ a b c : ZMod D,
    (∀ u : ZMod D, ∑ χ : AddChar (ZMod D) ℂ, χ u = if u = 0 then (D : ℂ) else 0) →
    ((D : ℂ))⁻¹ * (∑ χ : AddChar (ZMod D) ℂ,
      (χ a * (starRingEnd ℂ) (χ b) + χ b * (starRingEnd ℂ) (χ c) +
        χ a * (starRingEnd ℂ) (χ c))) =
    if a = b ∧ b = c then 3 else if a = b ∨ b = c ∨ a = c then 1 else 0

theorem prove_claim_12 : claim_12 := by
  intro D _inst a b c horth
  have hR : 0 < ringChar (ZMod D) := by
    rw [ZMod.ringChar_zmod_n]
    exact NeZero.pos D
  have hconj : ∀ (χ : AddChar (ZMod D) ℂ) (v : ZMod D),
      (starRingEnd ℂ) (χ v) = χ (-v) := by
    intro χ v
    rw [AddChar.starComp_apply hR, AddChar.inv_apply]
  have hkey : ∀ u v : ZMod D,
      (∑ χ : AddChar (ZMod D) ℂ, χ u * (starRingEnd ℂ) (χ v)) =
        if u = v then (D : ℂ) else 0 := by
    intro u v
    have hterm : ∀ χ : AddChar (ZMod D) ℂ,
        χ u * (starRingEnd ℂ) (χ v) = χ (u - v) := by
      intro χ
      rw [hconj, ← AddChar.map_add_eq_mul]
      congr 1
      rw [sub_eq_add_neg]
    calc (∑ χ : AddChar (ZMod D) ℂ, χ u * (starRingEnd ℂ) (χ v))
        = ∑ χ : AddChar (ZMod D) ℂ, χ (u - v) :=
          Finset.sum_congr rfl fun χ _ => hterm χ
      _ = if u = v then (D : ℂ) else 0 := by
          by_cases huv : u = v
          · subst huv
            simp [horth]
          · have hne : u - v ≠ 0 := sub_ne_zero.mpr huv
            simp [horth, hne, huv]
  have hsum : (∑ χ : AddChar (ZMod D) ℂ,
        (χ a * (starRingEnd ℂ) (χ b) + χ b * (starRingEnd ℂ) (χ c) +
          χ a * (starRingEnd ℂ) (χ c))) =
      (∑ χ : AddChar (ZMod D) ℂ, χ a * (starRingEnd ℂ) (χ b)) +
      (∑ χ : AddChar (ZMod D) ℂ, χ b * (starRingEnd ℂ) (χ c)) +
      (∑ χ : AddChar (ZMod D) ℂ, χ a * (starRingEnd ℂ) (χ c)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hsum, hkey a b, hkey b c, hkey a c]
  have hD0 : (D : ℂ) ≠ 0 := by
    exact_mod_cast (NeZero.ne D)
  by_cases hab : a = b
  · by_cases hbc : b = c
    · have hac : a = c := hab.trans hbc
      rw [if_pos hab, if_pos hbc, if_pos hac, if_pos ⟨hab, hbc⟩]
      field_simp
      ring
    · have hac : a ≠ c := fun h => hbc (hab.symm.trans h)
      have hnotall : ¬ (a = b ∧ b = c) := fun h => hbc h.2
      rw [if_pos hab, if_neg hbc, if_neg hac, if_neg hnotall, if_pos (Or.inl hab)]
      field_simp
      ring
  · by_cases hbc : b = c
    · have hac : a ≠ c := fun h => hab (h.trans hbc.symm)
      have hnotall : ¬ (a = b ∧ b = c) := fun h => hab h.1
      rw [if_neg hab, if_pos hbc, if_neg hac, if_neg hnotall,
        if_pos (Or.inr (Or.inl hbc))]
      field_simp
      ring
    · by_cases hac : a = c
      · have hnotall : ¬ (a = b ∧ b = c) := fun h => hab h.1
        rw [if_neg hab, if_neg hbc, if_pos hac, if_neg hnotall,
          if_pos (Or.inr (Or.inr hac))]
        field_simp
        ring
      · have hnotall : ¬ (a = b ∧ b = c) := fun h => hab h.1
        have hnone : ¬ (a = b ∨ b = c ∨ a = c) := by simp [hab, hbc, hac]
        rw [if_neg hab, if_neg hbc, if_neg hac, if_neg hnotall, if_neg hnone]
        simp

end Audit.A3521

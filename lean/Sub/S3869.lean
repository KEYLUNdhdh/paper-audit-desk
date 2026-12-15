import Mathlib
import Audit.A3751

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3869

open Audit.A3751

theorem diff1 {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π β ν : S → A → ℝ) (γ : ℝ) (q0 : S → A → ℝ) (s' : S) :
    PolicyExp (π s') (NuCQLIter M π β ν γ 1 q0 1 s')
      - PolicyExp (π s') (TrueIter M π γ q0 1 s')
    = -CQLPenalty (π s') (ν s') (β s') := by
  simp only [NuCQLIter, TrueIter, Bellman, PolicyExp, CQLPenalty]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem diff2 {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π β ν : S → A → ℝ) (γ : ℝ) (q0 : S → A → ℝ) (s : S) :
    PolicyExp (π s) (NuCQLIter M π β ν γ 1 q0 2 s)
      - PolicyExp (π s) (TrueIter M π γ q0 2 s)
    = -(CQLPenalty (π s) (ν s) (β s))
      - γ * ∑ a, π s a * ∑ s', M.trans s a s' * CQLPenalty (π s') (ν s') (β s') := by
  have hpt : ∀ a : A,
      π s a * (NuCQLIter M π β ν γ 1 q0 2 s a - TrueIter M π γ q0 2 s a)
        = π s a * (γ * ∑ s', M.trans s a s' * (-CQLPenalty (π s') (ν s') (β s'))
          - ((π s a - ν s a) / β s a)) := by
    intro a
    have hsumdiff : (∑ s', M.trans s a s' * PolicyExp (π s') (NuCQLIter M π β ν γ 1 q0 1 s'))
        - (∑ s', M.trans s a s' * PolicyExp (π s') (TrueIter M π γ q0 1 s'))
        = ∑ s', M.trans s a s' * (-CQLPenalty (π s') (ν s') (β s')) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro s' _
      linear_combination M.trans s a s' * diff1 M π β ν γ q0 s'
    simp only [NuCQLIter, TrueIter, Bellman, PolicyExp] at hsumdiff ⊢
    linear_combination π s a * γ * hsumdiff
  have hdouble : ∀ a : A,
      π s a * (γ * ∑ s', M.trans s a s' * (-CQLPenalty (π s') (ν s') (β s')))
        = -(γ * (π s a * ∑ s', M.trans s a s' * CQLPenalty (π s') (ν s') (β s'))) := by
    intro a
    calc π s a * (γ * ∑ s', M.trans s a s' * (-CQLPenalty (π s') (ν s') (β s')))
        = γ * (π s a * ∑ s', M.trans s a s' * (-CQLPenalty (π s') (ν s') (β s'))) := by ring
      _ = γ * ∑ s', π s a * (M.trans s a s' * (-CQLPenalty (π s') (ν s') (β s'))) := by
          rw [Finset.mul_sum]
      _ = γ * ∑ s', -(π s a * (M.trans s a s' * CQLPenalty (π s') (ν s') (β s'))) := by
          congr 1
          apply Finset.sum_congr rfl
          intro s' _
          ring
      _ = -(γ * (π s a * ∑ s', M.trans s a s' * CQLPenalty (π s') (ν s') (β s'))) := by
          rw [Finset.sum_neg_distrib, Finset.mul_sum]
          ring
  calc PolicyExp (π s) (NuCQLIter M π β ν γ 1 q0 2 s)
        - PolicyExp (π s) (TrueIter M π γ q0 2 s)
      = ∑ a, π s a * (NuCQLIter M π β ν γ 1 q0 2 s a
          - TrueIter M π γ q0 2 s a) := by
        simp only [PolicyExp, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro a _
        rw [mul_sub]
    _ = ∑ a, π s a * (γ * ∑ s', M.trans s a s' * (-CQLPenalty (π s') (ν s') (β s'))
          - ((π s a - ν s a) / β s a)) :=
        Finset.sum_congr rfl (fun a _ => hpt a)
    _ = (∑ a, π s a * (γ * ∑ s', M.trans s a s' * (-CQLPenalty (π s') (ν s') (β s'))))
          - ∑ a, π s a * ((π s a - ν s a) / β s a) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro a _
        rw [mul_sub]
    _ = -(CQLPenalty (π s) (ν s) (β s))
        - γ * ∑ a, π s a * ∑ s', M.trans s a s' * CQLPenalty (π s') (ν s') (β s') := by
        have hfirst : (∑ a, π s a * (γ * ∑ s', M.trans s a s'
            * (-CQLPenalty (π s') (ν s') (β s'))))
            = -(γ * ∑ a, π s a * ∑ s', M.trans s a s'
              * CQLPenalty (π s') (ν s') (β s')) := by
          rw [Finset.sum_congr rfl (fun a _ => hdouble a)]
          rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
        rw [hfirst]
        simp only [CQLPenalty]
        ring

theorem prove_claim_4 : Audit.A3751.claim_4 := by
  intro S A _ _ _ _ M β ν q0 γ hβ hβpos hν hγ0 hγ1 hbound
  set πm : S → A → ℝ := fun s a => (β s a + ν s a) / 2 with hπmdef
  have hπpol : IsPolicyFamily πm := by
    intro s
    constructor
    · intro a
      have h1 := (hβ s).1 a
      have h2 := (hν s).1 a
      simp only [hπmdef]
      linarith
    · simp only [hπmdef]
      rw [← Finset.sum_div, Finset.sum_add_distrib, (hβ s).2, (hν s).2]
      norm_num
  have hpen : ∀ s, CQLPenalty (πm s) (ν s) (β s)
      = -(∑ a, (ν s a - β s a) ^ 2 / β s a) / 4 := by
    intro s
    unfold CQLPenalty
    have hterm2 : ∀ a : A, πm s a * ((πm s a - ν s a) / β s a)
        = ((β s a) ^ 2 - (ν s a) ^ 2) / β s a / 4 := by
      intro a
      have hβa : β s a ≠ 0 := ne_of_gt (hβpos s a)
      simp only [hπmdef]
      field_simp
      ring
    have hsum0 : (∑ a, ((β s a) ^ 2 - (ν s a) ^ 2) / β s a)
        + (∑ a, (ν s a - β s a) ^ 2 / β s a) = 0 := by
      rw [← Finset.sum_add_distrib]
      have hterm3 : ∀ a : A, ((β s a) ^ 2 - (ν s a) ^ 2) / β s a
          + (ν s a - β s a) ^ 2 / β s a = 2 * (β s a - ν s a) := by
        intro a
        have hβa : β s a ≠ 0 := ne_of_gt (hβpos s a)
        field_simp
        ring
      rw [Finset.sum_congr rfl (fun a _ => hterm3 a), ← Finset.mul_sum,
        Finset.sum_sub_distrib, (hβ s).2, (hν s).2]
      norm_num
    rw [Finset.sum_congr rfl (fun a _ => hterm2 a), ← Finset.sum_div]
    congr 1
    exact eq_neg_of_add_eq_zero_left hsum0
  have hδnn : ∀ s, 0 ≤ ∑ a, (ν s a - β s a) ^ 2 / β s a := by
    intro s
    apply Finset.sum_nonneg
    intro a _
    exact div_nonneg (sq_nonneg _) (le_of_lt (hβpos s a))
  have hPen_nonpos : ∀ s, CQLPenalty (πm s) (ν s) (β s) ≤ 0 := by
    intro s
    rw [hpen s]
    have hnn : 0 ≤ (∑ a, (ν s a - β s a) ^ 2 / β s a) / 4 :=
      div_nonneg (hδnn s) (by norm_num)
    linarith
  funext s a
  have hle := hbound πm hπpol 1 one_pos 1 one_pos s
  have hdiffle : PolicyExp (πm s) (NuCQLIter M πm β ν γ 1 q0 2 s)
      - PolicyExp (πm s) (TrueIter M πm γ q0 2 s) ≤ 0 := sub_nonpos.mpr hle
  rw [diff2 M πm β ν γ q0 s, hpen s] at hdiffle
  have hS_nonpos : (∑ a, πm s a * ∑ s', M.trans s a s'
      * CQLPenalty (πm s') (ν s') (β s')) ≤ 0 := by
    apply Finset.sum_nonpos
    intro a _
    have hinner : (∑ s', M.trans s a s' * CQLPenalty (πm s') (ν s') (β s')) ≤ 0 := by
      apply Finset.sum_nonpos
      intro s' _
      exact mul_nonpos_of_nonneg_of_nonpos (M.trans_nonneg s a s') (hPen_nonpos s')
    exact mul_nonpos_of_nonneg_of_nonpos ((hπpol s).1 a) hinner
  have hγS : γ * (∑ a, πm s a * ∑ s', M.trans s a s'
      * CQLPenalty (πm s') (ν s') (β s')) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt hγ0) hS_nonpos
  have hδeq : (∑ a, (ν s a - β s a) ^ 2 / β s a) = 0 := by
    have hδ := hδnn s
    linarith
  have hterm0 : (ν s a - β s a) ^ 2 / β s a = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (s := (Finset.univ : Finset A))
      (f := fun a => (ν s a - β s a) ^ 2 / β s a)
      (fun a _ => div_nonneg (sq_nonneg _) (le_of_lt (hβpos s a)))).mp hδeq a
      (Finset.mem_univ a)
  have hsq : (ν s a - β s a) ^ 2 = 0 := by
    rcases div_eq_zero_iff.mp hterm0 with h | h
    · exact h
    · exact absurd h (ne_of_gt (hβpos s a))
  have hsub : ν s a - β s a = 0 := by
    simpa using hsq
  linarith

end Sub.S3869

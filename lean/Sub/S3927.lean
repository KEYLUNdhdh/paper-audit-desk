import Mathlib
import Audit.A3760

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3927

open Audit.A3760

noncomputable def c8Mhat : MDPStruct Unit Bool where
  reward := fun _ a => if a = false then 1 else 0
  trans := fun _ _ _ => 1
  trans_nonneg := by intros; norm_num
  trans_sum := by intros; simp

noncomputable def c8M : MDPStruct Unit Bool where
  reward := fun _ _ => 0
  trans := fun _ _ _ => 1
  trans_nonneg := by intros; norm_num
  trans_sum := by intros; simp

noncomputable def c8Beta : Unit → Bool → ℝ :=
  fun _ a => if a = false then 1 / 100 else 99 / 100

noncomputable def c8Pi : Unit → Bool → ℝ :=
  fun _ a => if a = false then 1 else 0

noncomputable def c8CountsS : Unit → Bool → ℕ :=
  fun _ a => if a = false then 1 else 99

lemma c8_sum_unit (f : Unit → ℝ) : ∑ s, f s = f () := by
  have huniv : (Finset.univ : Finset Unit) = {()} := by decide
  rw [huniv, Finset.sum_singleton]

lemma c8_distIter (M : MDPStruct Unit Bool) (π : Unit → Bool → ℝ)
    (htr : ∀ s a s', M.trans s a s' = 1) (hπ : ∀ s, ∑ a, π s a = 1) :
    ∀ n s, DistIter (fun _ => (1 : ℝ)) (PolicyKernel M π) n s = 1 := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    show PushDist (DistIter (fun _ => (1 : ℝ)) (PolicyKernel M π) n)
      (PolicyKernel M π) s = 1
    simp only [PushDist, PolicyKernel, ih, htr, mul_one, one_mul]
    rw [c8_sum_unit]
    have hsum := hπ ()
    rw [Fintype.sum_bool] at hsum
    rw [Fintype.sum_bool]
    exact hsum

lemma c8_return (M : MDPStruct Unit Bool) (π : Unit → Bool → ℝ)
    (htr : ∀ s a s', M.trans s a s' = 1) (hπ : ∀ s, ∑ a, π s a = 1) :
    DiscountedReturn M π (fun _ => 1) (1 / 2) = 2 * PolicyReward M π () := by
  have hdist := c8_distIter M π htr hπ
  have hinner : ∀ n, (∑ s, DistIter (fun _ => (1 : ℝ)) (PolicyKernel M π) n s
        * PolicyReward M π s) = PolicyReward M π () := by
    intro n
    rw [c8_sum_unit]
    simp [hdist]
  unfold DiscountedReturn
  simp only [hinner]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num]

lemma c8_occ (M : MDPStruct Unit Bool) (π : Unit → Bool → ℝ)
    (htr : ∀ s a s', M.trans s a s' = 1) (hπ : ∀ s, ∑ a, π s a = 1) :
    DiscountedOccupancy M π (fun _ => 1) (1 / 2) () = 1 := by
  have hdist := c8_distIter M π htr hπ
  unfold DiscountedOccupancy
  simp only [hdist, mul_one]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

lemma c8_polrew (M : MDPStruct Unit Bool) (π : Unit → Bool → ℝ) :
    PolicyReward M π () = π () false * M.reward () false
      + π () true * M.reward () true := by
  simp only [PolicyReward, Fintype.sum_bool]
  ring

lemma c8_penself_det : CQLStatePenaltySelf c8Pi c8Beta () = 99 := by
  norm_num [CQLStatePenaltySelf, CQLPenaltySelf, Fintype.sum_bool, c8Pi, c8Beta]

theorem refute_claim_8 : ¬ Audit.A3760.claim_8 := by
  intro h
  have hπpol : IsPolicyFamily c8Pi := by
    intro s
    constructor
    · intro a
      cases a <;> norm_num [c8Pi]
    · simp [c8Pi, Fintype.sum_bool]
  have hβpol : IsPolicyFamily c8Beta := by
    intro s
    constructor
    · intro a
      cases a <;> norm_num [c8Beta]
    · norm_num [c8Beta, Fintype.sum_bool]
  have hβpos : ∀ s a, 0 < c8Beta s a := by
    intro s a
    cases a <;> norm_num [c8Beta]
  have hρ : IsStateDist (fun _ : Unit => (1 : ℝ)) := by
    constructor
    · intro s; norm_num
    · simp
  have hMrew : ∀ s a, |c8M.reward s a| ≤ 1 := by
    intro s a
    simp [c8M]
  have hEmp : IsEmpiricalMDP c8Mhat c8CountsS := by
    refine ⟨fun _ a _ => if a = false then 1 else 0, fun _ _ _ => (), ?_, ?_, ?_⟩
    · intro s a
      cases a <;> simp [c8CountsS]
    · funext s a
      cases a with
      | false =>
        simp [EmpiricalReward, c8CountsS, c8Mhat, Finset.card_univ, Fintype.card_fin]
        show (1 : ℝ) = ((1 : ℕ) : ℝ)
        norm_num
      | true =>
        simp [EmpiricalReward, c8CountsS, c8Mhat, Finset.card_univ, Fintype.card_fin]
    · funext s a s'
      cases a with
      | false =>
        simp [EmpiricalTrans, c8CountsS, c8Mhat, Finset.card_univ, Fintype.card_fin]
        show (1 : ℝ) = ((1 : ℕ) : ℝ)
        norm_num
      | true =>
        simp [EmpiricalTrans, c8CountsS, c8Mhat, Finset.card_univ, Fintype.card_fin]
        show (1 : ℝ) = ((99 : ℕ) : ℝ) / 99
        norm_num
  have hTie : ∀ s a, c8Beta s a * ((∑ a', c8CountsS s a' : ℕ) : ℝ)
      = (c8CountsS s a : ℝ) := by
    intro s a
    have hsum : ((∑ a', c8CountsS s a' : ℕ) : ℝ) = 100 := by
      norm_num [c8CountsS, Fintype.sum_bool]
    rw [hsum]
    cases a <;> simp [c8Beta, c8CountsS] <;> norm_num
  have hRewErr : ∀ s a, |c8Mhat.reward s a - c8M.reward s a|
      ≤ 1 / Real.sqrt (c8CountsS s a : ℝ) := by
    intro s a
    cases a with
    | false => norm_num [c8Mhat, c8M, c8CountsS]
    | true => simp [c8Mhat, c8M, c8CountsS]
  have hTransErr : ∀ s a, (∑ s', |c8Mhat.trans s a s' - c8M.trans s a s'|)
      ≤ 0 / Real.sqrt (c8CountsS s a : ℝ) := by
    intro s a
    simp [c8Mhat, c8M]
  have hspec := h Unit Bool c8M c8Mhat c8Pi c8Beta (fun _ => 1) (1 / 2) 1 0 1
    c8CountsS hπpol hβpol hβpos hρ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hMrew hEmp hTie hRewErr hTransErr
  have htrM : ∀ s a s', c8M.trans s a s' = 1 := fun s a s' => rfl
  have htrMhat : ∀ s a s', c8Mhat.trans s a s' = 1 := fun s a s' => rfl
  have hπsum : ∀ s, ∑ a, c8Pi s a = 1 := fun s => (hπpol s).2
  have hRetMhatπ : DiscountedReturn c8Mhat c8Pi (fun _ => 1) (1 / 2) = 2 := by
    rw [c8_return c8Mhat c8Pi htrMhat hπsum]
    simp [c8_polrew, c8Mhat, c8Pi]
  have hRetMπ : DiscountedReturn c8M c8Pi (fun _ => 1) (1 / 2) = 0 := by
    rw [c8_return c8M c8Pi htrM hπsum]
    simp [c8_polrew, c8M, c8Pi]
  have hSamp : SamplingTermNoSqrt c8M c8Mhat c8Pi c8Beta (fun _ => 1) (1 / 2)
        1 0 1 c8CountsS = Real.sqrt 2 / 5 := by
    have hcnt : ((∑ a, c8CountsS () a : ℕ) : ℝ) = 100 := by
      norm_num [c8CountsS, Fintype.sum_bool]
    have hsqrt100 : Real.sqrt (100 : ℝ) = 10 := by
      rw [show (100 : ℝ) = (10 : ℝ) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    simp only [SamplingTermNoSqrt, c8_sum_unit, hcnt,
      c8_occ c8Mhat c8Pi htrMhat hπsum, Fintype.card_bool, Nat.cast_ofNat,
      c8_penself_det]
    rw [show (99 : ℝ) + 1 = 100 by norm_num, hsqrt100]
    ring
  rw [hRetMhatπ, hRetMπ, hSamp] at hspec
  have h2 : Real.sqrt 2 < 10 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [show |(2 : ℝ) - 0| = 2 by norm_num] at hspec
  linarith

end Sub.S3927

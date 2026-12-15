import Mathlib
import Audit.A3760

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3903

open Audit.A3760

noncomputable def c6Mhat : MDPStruct Unit Bool where
  reward := fun _ a => if a = false then 1 else 0
  trans := fun _ _ _ => 1
  trans_nonneg := by intros; norm_num
  trans_sum := by intros; simp

noncomputable def c6M : MDPStruct Unit Bool where
  reward := fun _ a => if a = false then 0 else 1 / Real.sqrt 99
  trans := fun _ _ _ => 1
  trans_nonneg := by intros; norm_num
  trans_sum := by intros; simp

noncomputable def c6Beta : Unit → Bool → ℝ := fun _ _ => 1 / 2

noncomputable def c6PiStar : Unit → Unit → Bool → ℝ :=
  fun _ _ a => if a = false then 1 else 0

noncomputable def c6CountsS : Unit → Bool → ℕ :=
  fun _ a => if a = false then 1 else 99

lemma c6_sum_unit (f : Unit → ℝ) : ∑ s, f s = f () := by
  have huniv : (Finset.univ : Finset Unit) = {()} := by decide
  rw [huniv, Finset.sum_singleton]

lemma c6_distIter (M : MDPStruct Unit Bool) (π : Unit → Bool → ℝ)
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
    rw [c6_sum_unit]
    have hsum := hπ ()
    rw [Fintype.sum_bool] at hsum
    rw [Fintype.sum_bool]
    exact hsum

lemma c6_return (M : MDPStruct Unit Bool) (π : Unit → Bool → ℝ)
    (htr : ∀ s a s', M.trans s a s' = 1) (hπ : ∀ s, ∑ a, π s a = 1) :
    DiscountedReturn M π (fun _ => 1) (1 / 2) = 2 * PolicyReward M π () := by
  have hdist := c6_distIter M π htr hπ
  have hinner : ∀ n, (∑ s, DistIter (fun _ => (1 : ℝ)) (PolicyKernel M π) n s
        * PolicyReward M π s) = PolicyReward M π () := by
    intro n
    rw [c6_sum_unit]
    simp [hdist]
  unfold DiscountedReturn
  simp only [hinner]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num]

lemma c6_occ (M : MDPStruct Unit Bool) (π : Unit → Bool → ℝ)
    (htr : ∀ s a s', M.trans s a s' = 1) (hπ : ∀ s, ∑ a, π s a = 1) :
    DiscountedOccupancy M π (fun _ => 1) (1 / 2) () = 1 := by
  have hdist := c6_distIter M π htr hπ
  unfold DiscountedOccupancy
  simp only [hdist, mul_one]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

lemma c6_polrew (M : MDPStruct Unit Bool) (π : Unit → Bool → ℝ) :
    PolicyReward M π () = π () false * M.reward () false
      + π () true * M.reward () true := by
  simp only [PolicyReward, Fintype.sum_bool]
  ring

lemma c6_penself (π : Unit → Bool → ℝ) :
    CQLStatePenaltySelf π c6Beta () = π () false * (2 * π () false - 1)
      + π () true * (2 * π () true - 1) := by
  unfold CQLStatePenaltySelf CQLPenaltySelf
  simp only [c6Beta, Fintype.sum_bool]
  ring

lemma c6_penobj (π : Unit → Bool → ℝ) (hπ : ∀ s, ∑ a, π s a = 1) :
    CQLPenalizedObjective c6Mhat π c6Beta (fun _ => 1) (1 / 2) (1 / 10)
      = 2 * (π () false * 1 + π () true * 0)
        - (1 / 5) * (π () false * (2 * π () false - 1)
          + π () true * (2 * π () true - 1)) := by
  have htr : ∀ s a s', c6Mhat.trans s a s' = 1 := fun s a s' => rfl
  have hrewf : c6Mhat.reward () false = 1 := rfl
  have hrewtt : c6Mhat.reward () true = 0 := rfl
  simp only [CQLPenalizedObjective, c6_sum_unit,
    c6_return c6Mhat π htr hπ, c6_polrew, c6_occ c6Mhat π htr hπ, c6_penself,
    hrewf, hrewtt,
    show ((1 / 10 : ℝ) / (1 - 1 / 2)) = 1 / 5 by norm_num, one_mul]

theorem refute_claim_6 : ¬ Audit.A3760.claim_6 := by
  intro h
  -- abbreviations for the hypotheses
  have hβpol : IsPolicyFamily c6Beta := by
    intro s
    constructor
    · intro a; norm_num [c6Beta]
    · simp [c6Beta, Fintype.sum_bool]
  have hβpos : ∀ s a, 0 < c6Beta s a := fun s a => by norm_num [c6Beta]
  have hρ : IsStateDist (fun _ : Unit => (1 : ℝ)) := by
    constructor
    · intro s; norm_num
    · simp
  have hprobnn : ∀ ω : Unit, 0 ≤ (fun _ : Unit => (1 : ℝ)) ω := fun _ => by norm_num
  have hprobsum : ∑ ω : Unit, (fun _ : Unit => (1 : ℝ)) ω = 1 := by simp
  have hEvent : (1 : ℝ) - 1 / 2 ≤ EventProb (fun _ : Unit => (1 : ℝ)) (fun _ => True) := by
    simp [EventProb]
  have hMrew : ∀ s a, |c6M.reward s a| ≤ 1 := by
    intro s a
    cases a with
    | false => norm_num [c6M]
    | true =>
      have ht : (0 : ℝ) ≤ 1 / Real.sqrt 99 := by positivity
      have h99 : (1 : ℝ) ≤ Real.sqrt 99 := Real.one_le_sqrt.mpr (by norm_num)
      have hle : 1 / Real.sqrt 99 ≤ 1 := by
        rw [div_le_one (by positivity : (0 : ℝ) < Real.sqrt 99)]
        exact h99
      show |(1 : ℝ) / Real.sqrt 99| ≤ 1
      rw [abs_of_nonneg ht]
      exact hle
  have hEmp : ∀ ω : Unit, True → IsEmpiricalMDP ((fun _ => c6Mhat) ω) (c6CountsS) := by
    intro ω _
    refine ⟨fun _ a _ => if a = false then 1 else 0, fun _ _ _ => (), ?_, ?_, ?_⟩
    · intro s a
      cases a <;> simp [c6CountsS]
    · funext s a
      cases a with
      | false =>
        simp [EmpiricalReward, c6CountsS, c6Mhat, Finset.card_univ, Fintype.card_fin]
        show (1 : ℝ) = ((1 : ℕ) : ℝ)
        norm_num
      | true =>
        simp [EmpiricalReward, c6CountsS, c6Mhat, Finset.card_univ, Fintype.card_fin]
    · funext s a s'
      cases a with
      | false =>
        simp [EmpiricalTrans, c6CountsS, c6Mhat, Finset.card_univ, Fintype.card_fin]
        show (1 : ℝ) = ((1 : ℕ) : ℝ)
        norm_num
      | true =>
        simp [EmpiricalTrans, c6CountsS, c6Mhat, Finset.card_univ, Fintype.card_fin]
        show (1 : ℝ) = ((99 : ℕ) : ℝ) / 99
        norm_num
  have hRewErr : ∀ ω : Unit, True → ∀ s a,
      |((fun _ => c6Mhat) ω).reward s a - c6M.reward s a|
        ≤ 1 / Real.sqrt ((c6CountsS s a : ℕ) : ℝ) := by
    intro ω _ s a
    cases a with
    | false => norm_num [c6Mhat, c6M, c6CountsS]
    | true =>
      have ht : (0 : ℝ) ≤ 1 / Real.sqrt 99 := by positivity
      show |(0 : ℝ) - 1 / Real.sqrt 99| ≤ 1 / Real.sqrt ((99 : ℕ) : ℝ)
      rw [zero_sub, abs_neg, abs_of_nonneg ht]
      norm_num
  have hTransErr : ∀ ω : Unit, True → ∀ s a,
      (∑ s', |((fun _ => c6Mhat) ω).trans s a s' - c6M.trans s a s'|)
        ≤ 0 / Real.sqrt ((c6CountsS s a : ℕ) : ℝ) := by
    intro ω _ s a
    simp [c6Mhat, c6M]
  have hπstsum : ∀ s, ∑ a, c6PiStar () s a = 1 := by
    intro s
    simp [c6PiStar, Fintype.sum_bool]
  have hMax : ∀ ω : Unit, True →
      Maximizes (CQLPenalizedObjective ((fun _ => c6Mhat) ω) · c6Beta (fun _ => 1)
        (1 / 2) (1 / 10)) (c6PiStar ω) := by
    intro ω _
    constructor
    · intro s
      constructor
      · intro a
        cases a <;> norm_num [c6PiStar]
      · exact hπstsum s
    · intro q hq
      have hqsum : ∀ s, ∑ a, q s a = 1 := fun s => (hq s).2
      have hx0 : 0 ≤ q () false := (hq ()).1 false
      have hy0 : 0 ≤ q () true := (hq ()).1 true
      have hxy : q () true + q () false = 1 := by
        have := hqsum ()
        rwa [Fintype.sum_bool] at this
      show CQLPenalizedObjective c6Mhat q c6Beta (fun _ => 1) (1 / 2) (1 / 10)
        ≤ CQLPenalizedObjective c6Mhat (c6PiStar ()) c6Beta (fun _ => 1) (1 / 2) (1 / 10)
      rw [c6_penobj q hqsum, c6_penobj (c6PiStar ()) hπstsum]
      simp [c6PiStar]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - q () false by linarith)
        (show (0 : ℝ) ≤ 5 - 2 * q () false by linarith)]
  have hspec := h Unit Unit Bool (fun _ => 1) (1 / 2) (fun _ => True) c6M
    (fun _ => c6Mhat) c6Beta c6PiStar (fun _ => 1) (1 / 2) (1 / 10) 1 0 1
    (fun _ => c6CountsS) hprobnn hprobsum (by norm_num) (by norm_num) hEvent
    hβpol hβpos hρ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hMrew hEmp hRewErr hTransErr hMax () trivial
  obtain ⟨_, hpart2⟩ := hspec
  -- evaluate all quantities in Part 2
  have htrM : ∀ s a s', c6M.trans s a s' = 1 := fun s a s' => rfl
  have htrMhat : ∀ s a s', c6Mhat.trans s a s' = 1 := fun s a s' => rfl
  have hRetMπ : DiscountedReturn c6M (c6PiStar ()) (fun _ => 1) (1 / 2) = 0 := by
    rw [c6_return c6M (c6PiStar ()) htrM hπstsum]
    simp [c6_polrew, c6M, c6PiStar]
  have hRetMβ : DiscountedReturn c6M c6Beta (fun _ => 1) (1 / 2)
      = 1 / Real.sqrt 99 := by
    have hβsum : ∀ s, ∑ a, c6Beta s a = 1 := fun s => (hβpol s).2
    rw [c6_return c6M c6Beta htrM hβsum]
    simp [c6_polrew, c6M, c6Beta]
  have hRetMhatπ : DiscountedReturn c6Mhat (c6PiStar ()) (fun _ => 1) (1 / 2) = 2 := by
    rw [c6_return c6Mhat (c6PiStar ()) htrMhat hπstsum]
    simp [c6_polrew, c6Mhat, c6PiStar]
  have hRetMhatβ : DiscountedReturn c6Mhat c6Beta (fun _ => 1) (1 / 2) = 1 := by
    have hβsum : ∀ s, ∑ a, c6Beta s a = 1 := fun s => (hβpol s).2
    rw [c6_return c6Mhat c6Beta htrMhat hβsum]
    simp [c6_polrew, c6Mhat, c6Beta]
  have hSamp : SamplingTerm c6M c6Mhat (c6PiStar ()) c6Beta (fun _ => 1) (1 / 2)
        1 0 1 c6CountsS = 2 / 5 := by
    have hcnt : ((∑ a, c6CountsS () a : ℕ) : ℝ) = 100 := by norm_num [c6CountsS, Fintype.sum_bool]
    have hsqrt100 : Real.sqrt (100 : ℝ) = 10 := by
      rw [show (100 : ℝ) = (10 : ℝ) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have hpen : CQLStatePenaltySelf (c6PiStar ()) c6Beta () = 1 := by
      rw [c6_penself]
      simp only [c6PiStar, c6Beta]
      norm_num
    have hsqrt2 : Real.sqrt (1 + (1 : ℝ)) = Real.sqrt 2 := by norm_num
    have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 :=
      Real.mul_self_sqrt (by norm_num)
    simp only [SamplingTerm, c6_sum_unit, hcnt, hsqrt100, hpen,
      c6_occ c6Mhat (c6PiStar ()) htrMhat hπstsum, Fintype.card_bool,
      Nat.cast_ofNat, hsqrt2, one_mul]
    rw [div_mul_eq_mul_div (Real.sqrt 2) 10 (Real.sqrt 2), h22]
    norm_num
  have hZeta : Zeta c6M (fun _ => c6Mhat) (c6PiStar ()) c6Beta (fun _ => 1)
        (1 / 2) 1 0 1 c6CountsS () = -1 / 5 := by
    unfold Zeta
    simp only []
    rw [hSamp, hRetMhatπ, hRetMhatβ]
    norm_num
  rw [hRetMπ, hRetMβ, hZeta] at hpart2
  have ht : (0 : ℝ) < 1 / Real.sqrt 99 := by positivity
  linarith

end Sub.S3903

import Mathlib
import Audit.A3819

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3920

open Audit.A3819
open scoped Matrix

theorem return_split {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDPStruct S A) (π β : S → A → ℝ) (ρ : S → ℝ) (γ α : ℝ)
    (hπ : IsPolicyFamily π) (hρnn : ∀ s, 0 ≤ ρ s) (hρsum : ∑ s, ρ s = 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    MatrixDiscountedReturn γ (PolicyKernelMatrix M π) ρ
        (fun s => PolicyReward M π s - α * CQLStatePenalty π β s)
      = MatrixDiscountedReturn γ (PolicyKernelMatrix M π) ρ (PolicyReward M π)
        - α * (1 / (1 - γ)) *
          ∑ s, MatrixOccupancy γ (PolicyKernelMatrix M π) ρ s * CQLStatePenalty π β s := by
  set P := PolicyKernelMatrix M π with hPdef
  set pen : S → ℝ := fun s => CQLStatePenalty π β s with hpendef
  set r : S → ℝ := PolicyReward M π with hrdef
  have hPnn : ∀ s s', 0 ≤ P s s' := by
    intro s s'
    simp only [hPdef, PolicyKernelMatrix]
    apply Finset.sum_nonneg
    intro a _
    exact mul_nonneg ((hπ s).1 a) (M.trans_nonneg s a s')
  have hProw : ∀ s, ∑ s', P s s' = 1 := by
    intro s
    calc ∑ s', P s s' = ∑ s', ∑ a, π s a * M.trans s a s' := rfl
      _ = ∑ a, ∑ s', π s a * M.trans s a s' := Finset.sum_comm
      _ = ∑ a, π s a * ∑ s', M.trans s a s' := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
      _ = ∑ a, π s a := by
          apply Finset.sum_congr rfl
          intro a _
          rw [M.trans_sum, mul_one]
      _ = 1 := (hπ s).2
  set d : ℕ → S → ℝ := fun n => MatrixDistAt P ρ n with hddef
  have hdsucc : ∀ n, d (n + 1) = (d n) ᵥ* P := by
    intro n
    simp only [hddef, MatrixDistAt]
    rw [pow_succ]
    exact (Matrix.vecMul_vecMul ρ (P ^ n) P).symm
  have hdnn : ∀ n s, 0 ≤ d n s := by
    intro n
    induction n with
    | zero =>
      intro s
      have : d 0 = ρ := by simp [hddef, MatrixDistAt]
      rw [this]
      exact hρnn s
    | succ n ih =>
      intro s
      rw [hdsucc n]
      simp only [Matrix.vecMul, dotProduct]
      apply Finset.sum_nonneg
      intro s' _
      exact mul_nonneg (ih s') (hPnn s' s)
  have hdsum : ∀ n, ∑ s, d n s = 1 := by
    intro n
    induction n with
    | zero =>
      have : d 0 = ρ := by simp [hddef, MatrixDistAt]
      rw [this]
      exact hρsum
    | succ n ih =>
      rw [hdsucc n]
      calc ∑ s, ((d n) ᵥ* P) s
          = ∑ s, ∑ s', d n s' * P s' s := by
            apply Finset.sum_congr rfl
            intro s _
            rfl
        _ = ∑ s', ∑ s, d n s' * P s' s := Finset.sum_comm
        _ = ∑ s', d n s' * ∑ s, P s' s := by
            apply Finset.sum_congr rfl
            intro s' _
            rw [Finset.mul_sum]
        _ = ∑ s', d n s' := by
            apply Finset.sum_congr rfl
            intro s' _
            rw [hProw s', mul_one]
        _ = 1 := ih
  have hdle : ∀ n s, d n s ≤ 1 := by
    intro n s
    calc d n s ≤ ∑ t, d n t :=
          Finset.single_le_sum (fun t _ => hdnn n t) (Finset.mem_univ s)
      _ = 1 := hdsum n
  have hsumm : ∀ w : S → ℝ, Summable fun n => γ ^ n * ∑ s, d n s * w s := by
    intro w
    apply Summable.of_norm_bounded (g := fun n => (∑ s, |w s|) * γ ^ n)
    · exact (summable_geometric_of_lt_one (le_of_lt hγ0) hγ1).mul_left _
    · intro n
      have hbound : |∑ s, d n s * w s| ≤ ∑ s, |w s| := by
        calc |∑ s, d n s * w s| ≤ ∑ s, |d n s * w s| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s, |w s| := by
              apply Finset.sum_le_sum
              intro s _
              rw [abs_mul, abs_of_nonneg (hdnn n s)]
              exact mul_le_of_le_one_left (abs_nonneg _) (hdle n s)
      calc ‖γ ^ n * ∑ s, d n s * w s‖
          = γ ^ n * |∑ s, d n s * w s| := by
            rw [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (pow_nonneg (le_of_lt hγ0) n)]
        _ ≤ γ ^ n * (∑ s, |w s|) :=
            mul_le_mul_of_nonneg_left hbound (pow_nonneg (le_of_lt hγ0) n)
        _ = (∑ s, |w s|) * γ ^ n := by ring
  have hsumm2 : Summable fun n => γ ^ n * (α * ∑ s, d n s * pen s) := by
    have h := hsumm (fun s => α * pen s)
    apply h.congr
    intro n
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring
  have hsplit : MatrixDiscountedReturn γ P ρ (fun s => r s - α * pen s)
      = MatrixDiscountedReturn γ P ρ r
        - ∑' n, γ ^ n * (α * ∑ s, d n s * pen s) := by
    unfold MatrixDiscountedReturn
    rw [← Summable.tsum_sub (hsumm r) hsumm2]
    apply tsum_congr
    intro n
    have hterm : ∀ s : S, d n s * (r s - α * pen s)
        = d n s * r s - α * (d n s * pen s) := fun s => by ring
    rw [Finset.sum_congr rfl (fun s _ => hterm s), Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    ring
  have hsumm_s : ∀ s : S, Summable fun n => γ ^ n * (d n s * pen s) := by
    intro s
    apply Summable.of_norm_bounded (g := fun n => |pen s| * γ ^ n)
    · exact (summable_geometric_of_lt_one (le_of_lt hγ0) hγ1).mul_left _
    · intro n
      calc ‖γ ^ n * (d n s * pen s)‖
          = γ ^ n * (d n s * |pen s|) := by
            rw [Real.norm_eq_abs, abs_mul, abs_mul,
              abs_of_nonneg (pow_nonneg (le_of_lt hγ0) n),
              abs_of_nonneg (hdnn n s)]
        _ ≤ γ ^ n * |pen s| := by
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg (le_of_lt hγ0) n)
            exact mul_le_of_le_one_left (abs_nonneg _) (hdle n s)
        _ = |pen s| * γ ^ n := by ring
  have hpen_eq : (∑' n, γ ^ n * (α * ∑ s, d n s * pen s))
      = α * (1 / (1 - γ)) * ∑ s, MatrixOccupancy γ P ρ s * pen s := by
    have h1γ : (1 : ℝ) - γ ≠ 0 := by linarith
    calc (∑' n, γ ^ n * (α * ∑ s, d n s * pen s))
        = α * ∑' n, γ ^ n * ∑ s, d n s * pen s := by
          rw [← tsum_mul_left]
          apply tsum_congr
          intro n
          ring
      _ = α * ∑ s, pen s * ∑' n, γ ^ n * d n s := by
          congr 1
          have hswap : (∑' n, γ ^ n * ∑ s, d n s * pen s)
              = ∑ s, ∑' n, γ ^ n * (d n s * pen s) := by
            have hterm : ∀ n : ℕ, γ ^ n * ∑ s, d n s * pen s
                = ∑ s, γ ^ n * (d n s * pen s) := by
              intro n
              rw [Finset.mul_sum]
            rw [tsum_congr hterm]
            exact Summable.tsum_finsetSum (fun s _ => hsumm_s s)
          rw [hswap]
          apply Finset.sum_congr rfl
          intro s _
          rw [← tsum_mul_left]
          apply tsum_congr
          intro n
          ring
      _ = α * (1 / (1 - γ)) * ∑ s, MatrixOccupancy γ P ρ s * pen s := by
          have hocc : ∀ s : S, MatrixOccupancy γ P ρ s * pen s
              = (1 - γ) * (pen s * ∑' n, γ ^ n * d n s) := by
            intro s
            unfold MatrixOccupancy
            simp only [hddef]
            ring
          rw [Finset.sum_congr rfl (fun s _ => hocc s), ← Finset.mul_sum]
          field_simp
  rw [hsplit, hpen_eq]

theorem value_eq_of_fp {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDPStruct S A) (π β : S → A → ℝ) (γ α : ℝ)
    (Qhat : S → A → ℝ)
    (hFP : ∀ s a, Qhat s a = Bellman M π γ Qhat s a
      - α * ((π s a - β s a) / β s a)) (s : S) :
    PolicyExp (π s) (Qhat s)
      = (PolicyReward M π s - α * CQLStatePenalty π β s)
        + γ * ∑ s', PolicyKernelMatrix M π s s' * PolicyExp (π s') (Qhat s') := by
  have hpt : ∀ a : A, π s a * Qhat s a
      = π s a * (M.reward s a + γ * ∑ s', M.trans s a s' * PolicyExp (π s') (Qhat s'))
        - α * (π s a * ((π s a - β s a) / β s a)) := by
    intro a
    rw [hFP s a]
    simp only [Bellman]
    ring
  calc PolicyExp (π s) (Qhat s)
      = ∑ a, π s a * Qhat s a := rfl
    _ = ∑ a, (π s a * (M.reward s a + γ * ∑ s', M.trans s a s' * PolicyExp (π s') (Qhat s'))
        - α * (π s a * ((π s a - β s a) / β s a))) :=
      Finset.sum_congr rfl (fun a _ => hpt a)
    _ = (PolicyReward M π s - α * CQLStatePenalty π β s)
        + γ * ∑ s', PolicyKernelMatrix M π s s' * PolicyExp (π s') (Qhat s') := by
      simp only [PolicyReward, CQLStatePenalty, CQLPenalty, PolicyKernelMatrix,
        mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm (s := (Finset.univ : Finset A)) (t := (Finset.univ : Finset S))
        (f := fun a s' => π s a * (γ * (M.trans s a s' * PolicyExp (π s') (Qhat s'))))]
      have hD2 : (∑ y, ∑ x, π s x * (γ * (M.trans s x y * PolicyExp (π y) (Qhat y))))
          = ∑ x, ∑ i, γ * (π s i * M.trans s i x * PolicyExp (π x) (Qhat x)) := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hD2]
      ring

theorem value_eq_penalized {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDPStruct S A) (π β : S → A → ℝ) (ρ : S → ℝ) (γ α : ℝ)
    (Qhat : S → A → ℝ)
    (hπ : IsPolicyFamily π) (hρnn : ∀ s, 0 ≤ ρ s) (hρsum : ∑ s, ρ s = 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hFP : ∀ s a, Qhat s a = Bellman M π γ Qhat s a
      - α * ((π s a - β s a) / β s a)) :
    (∑ s, ρ s * PolicyExp (π s) (Qhat s))
      = CQLPenalizedObjectiveMatrix M π β ρ γ α := by
  set P := PolicyKernelMatrix M π with hPdef
  set pen : S → ℝ := fun s => CQLStatePenalty π β s with hpendef
  set r : S → ℝ := PolicyReward M π with hrdef
  set w : S → ℝ := fun s => r s - α * pen s with hwdef
  set V : S → ℝ := fun s => PolicyExp (π s) (Qhat s) with hVdef
  set d : ℕ → S → ℝ := fun n => MatrixDistAt P ρ n with hddef
  have hPnn : ∀ s s', 0 ≤ P s s' := by
    intro s s'
    simp only [hPdef, PolicyKernelMatrix]
    apply Finset.sum_nonneg
    intro a _
    exact mul_nonneg ((hπ s).1 a) (M.trans_nonneg s a s')
  have hProw : ∀ s, ∑ s', P s s' = 1 := by
    intro s
    calc ∑ s', P s s' = ∑ s', ∑ a, π s a * M.trans s a s' := rfl
      _ = ∑ a, ∑ s', π s a * M.trans s a s' := Finset.sum_comm
      _ = ∑ a, π s a * ∑ s', M.trans s a s' := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
      _ = ∑ a, π s a := by
          apply Finset.sum_congr rfl
          intro a _
          rw [M.trans_sum, mul_one]
      _ = 1 := (hπ s).2
  have hdsucc : ∀ n, d (n + 1) = (d n) ᵥ* P := by
    intro n
    simp only [hddef, MatrixDistAt]
    rw [pow_succ]
    exact (Matrix.vecMul_vecMul ρ (P ^ n) P).symm
  have hdnn : ∀ n s, 0 ≤ d n s := by
    intro n
    induction n with
    | zero =>
      intro s
      have h0 : d 0 = ρ := by simp [hddef, MatrixDistAt]
      rw [h0]
      exact hρnn s
    | succ n ih =>
      intro s
      rw [hdsucc n]
      simp only [Matrix.vecMul, dotProduct]
      apply Finset.sum_nonneg
      intro s' _
      exact mul_nonneg (ih s') (hPnn s' s)
  have hdsum : ∀ n, ∑ s, d n s = 1 := by
    intro n
    induction n with
    | zero =>
      have h0 : d 0 = ρ := by simp [hddef, MatrixDistAt]
      rw [h0]
      exact hρsum
    | succ n ih =>
      rw [hdsucc n]
      calc ∑ s, ((d n) ᵥ* P) s
          = ∑ s, ∑ s', d n s' * P s' s := by
            apply Finset.sum_congr rfl
            intro s _
            rfl
        _ = ∑ s', ∑ s, d n s' * P s' s := Finset.sum_comm
        _ = ∑ s', d n s' * ∑ s, P s' s := by
            apply Finset.sum_congr rfl
            intro s' _
            rw [Finset.mul_sum]
        _ = ∑ s', d n s' := by
            apply Finset.sum_congr rfl
            intro s' _
            rw [hProw s', mul_one]
        _ = 1 := ih
  have hdle : ∀ n s, d n s ≤ 1 := by
    intro n s
    calc d n s ≤ ∑ t, d n t :=
          Finset.single_le_sum (fun t _ => hdnn n t) (Finset.mem_univ s)
      _ = 1 := hdsum n
  have hV : ∀ s, V s = w s + γ * ∑ s', P s s' * V s' := by
    intro s
    exact value_eq_of_fp M π β γ α Qhat hFP s
  have hstep : ∀ n, (∑ s, d n s * w s)
      = (∑ s, d n s * V s) - γ * (∑ s, d (n + 1) s * V s) := by
    intro n
    have hterm : ∀ s : S, d n s * w s
        = d n s * V s - γ * (d n s * ∑ s', P s s' * V s') := by
      intro s
      have hw : w s = V s - γ * ∑ s', P s s' * V s' := by linarith [hV s]
      rw [hw]
      ring
    have hdouble : (∑ s, d n s * ∑ s', P s s' * V s')
        = ∑ s', d (n + 1) s' * V s' := by
      have step1 : (∑ s, d n s * ∑ s', P s s' * V s')
          = ∑ s, ∑ s', d n s * (P s s' * V s') := by
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.mul_sum]
      have step2 : (∑ s, ∑ s', d n s * (P s s' * V s'))
          = ∑ s', ∑ s, d n s * (P s s' * V s') := Finset.sum_comm
      have step3 : (∑ s', ∑ s, d n s * (P s s' * V s'))
          = ∑ s', d (n + 1) s' * V s' := by
        apply Finset.sum_congr rfl
        intro s' _
        rw [hdsucc n]
        simp only [Matrix.vecMul, dotProduct]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro s _
        ring
      rw [step1, step2, step3]
    rw [Finset.sum_congr rfl (fun s _ => hterm s), Finset.sum_sub_distrib,
      ← Finset.mul_sum, hdouble]
  have hd0 : d 0 = ρ := by simp [hddef, MatrixDistAt]
  have hteles : ∀ N, ∑ n ∈ Finset.range N, γ ^ n * (∑ s, d n s * w s)
      = (∑ s, ρ s * V s) - γ ^ N * (∑ s, d N s * V s) := by
    intro N
    induction N with
    | zero => simp [hd0]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      linear_combination γ ^ N * hstep N
  have hsummw : Summable fun n => γ ^ n * ∑ s, d n s * w s := by
    apply Summable.of_norm_bounded (g := fun n => (∑ s, |w s|) * γ ^ n)
    · exact (summable_geometric_of_lt_one (le_of_lt hγ0) hγ1).mul_left _
    · intro n
      have hbound : |∑ s, d n s * w s| ≤ ∑ s, |w s| := by
        calc |∑ s, d n s * w s| ≤ ∑ s, |d n s * w s| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s, |w s| := by
              apply Finset.sum_le_sum
              intro s _
              rw [abs_mul, abs_of_nonneg (hdnn n s)]
              exact mul_le_of_le_one_left (abs_nonneg _) (hdle n s)
      calc ‖γ ^ n * ∑ s, d n s * w s‖
          = γ ^ n * |∑ s, d n s * w s| := by
            rw [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (pow_nonneg (le_of_lt hγ0) n)]
        _ ≤ γ ^ n * (∑ s, |w s|) :=
            mul_le_mul_of_nonneg_left hbound (pow_nonneg (le_of_lt hγ0) n)
        _ = (∑ s, |w s|) * γ ^ n := by ring
  have hterm0 : Filter.Tendsto (fun N => γ ^ N * (∑ s, d N s * V s))
      Filter.atTop (nhds 0) := by
    have hbound : ∀ N, ‖γ ^ N * (∑ s, d N s * V s)‖ ≤ (∑ s, |V s|) * γ ^ N := by
      intro N
      have hbound' : |∑ s, d N s * V s| ≤ ∑ s, |V s| := by
        calc |∑ s, d N s * V s| ≤ ∑ s, |d N s * V s| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s, |V s| := by
              apply Finset.sum_le_sum
              intro s _
              rw [abs_mul, abs_of_nonneg (hdnn N s)]
              exact mul_le_of_le_one_left (abs_nonneg _) (hdle N s)
      calc ‖γ ^ N * (∑ s, d N s * V s)‖
          = γ ^ N * |∑ s, d N s * V s| := by
            rw [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (pow_nonneg (le_of_lt hγ0) N)]
        _ ≤ γ ^ N * (∑ s, |V s|) :=
            mul_le_mul_of_nonneg_left hbound' (pow_nonneg (le_of_lt hγ0) N)
        _ = (∑ s, |V s|) * γ ^ N := by ring
    have hlim0 : Filter.Tendsto (fun N => (∑ s, |V s|) * γ ^ N)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (le_of_lt hγ0) hγ1).const_mul (∑ s, |V s|)
    exact squeeze_zero_norm hbound hlim0
  have hlim : Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, γ ^ n * ∑ s, d n s * w s)
      Filter.atTop (nhds (∑ s, ρ s * V s)) := by
    have heq : (fun N => ∑ n ∈ Finset.range N, γ ^ n * ∑ s, d n s * w s)
        = fun N => (∑ s, ρ s * V s) - γ ^ N * (∑ s, d N s * V s) := funext hteles
    rw [heq]
    simpa using tendsto_const_nhds.sub hterm0
  have hreturn : MatrixDiscountedReturn γ P ρ w = ∑ s, ρ s * V s := by
    unfold MatrixDiscountedReturn
    show (∑' n, γ ^ n * ∑ s, d n s * w s) = ∑ s, ρ s * V s
    exact (tendsto_nhds_unique hlim (hsummw.hasSum.tendsto_sum_nat)).symm
  calc (∑ s, ρ s * PolicyExp (π s) (Qhat s))
      = ∑ s, ρ s * V s := rfl
    _ = MatrixDiscountedReturn γ P ρ w := hreturn.symm
    _ = CQLPenalizedObjectiveMatrix M π β ρ γ α := by
        unfold CQLPenalizedObjectiveMatrix
        exact return_split M π β ρ γ α hπ hρnn hρsum hγ0 hγ1

theorem prove_claim_2 : Audit.A3819.claim_2 := by
  intro S A _ _ _ _ _ M β πstar ρ γ α hβ hβpos hρnn hρsum hγ0 hγ1
  intro _hex QhatOf hFP
  have hid : ∀ π : S → A → ℝ, IsPolicyFamily π →
      (∑ s, ρ s * PolicyExp (π s) (QhatOf π s))
        = CQLPenalizedObjectiveMatrix M π β ρ γ α := by
    intro π hπ
    exact value_eq_penalized M π β ρ γ α (QhatOf π) hπ hρnn hρsum hγ0 hγ1 (hFP π hπ)
  constructor
  · rintro ⟨hpol, hmax⟩
    refine ⟨hpol, fun q hq => ?_⟩
    dsimp only
    rw [← hid πstar hpol, ← hid q hq]
    exact hmax q hq
  · rintro ⟨hpol, hmax⟩
    refine ⟨hpol, fun q hq => ?_⟩
    dsimp only
    rw [hid πstar hpol, hid q hq]
    exact hmax q hq

theorem prove_claim_5 : Audit.A3819.claim_5 := prove_claim_2

end Sub.S3920

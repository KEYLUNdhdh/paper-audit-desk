import Mathlib
import Audit.A3450
import Audit.A3450s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3450s18

theorem solution : Audit.A3450.claim_18 ↔ Audit.A3450s18.claim_1 := by
  have hnorm : ∀ (X : Type) [Fintype X] [Nonempty X] (H : X → ℝ),
      Audit.A3450.LInfNorm H = Audit.A3450s18.lInfNorm H := by
    intro X _ _ H
    have hbdd : BddAbove (Set.range fun x : X => |H x|) :=
      (Set.finite_range _).bddAbove
    have hne : (Set.range fun x : X => |H x|).Nonempty := Set.range_nonempty _
    apply le_antisymm
    · apply Finset.sup'_le
      intro i _
      exact le_csSup hbdd ⟨i, rfl⟩
    · apply csSup_le hne
      rintro y ⟨x, rfl⟩
      exact Finset.le_sup' (fun x => |H x|) (Finset.mem_univ x)
  have hprob_eq : ∀ (X : Type) [Fintype X] (p : ℝ) (P : Finset X → Prop),
      Audit.A3450s18.probEvent p P = Audit.A3450.binomProb p P := by
    intro X _ p P
    unfold Audit.A3450s18.probEvent Audit.A3450.binomProb
    apply Finset.sum_congr rfl
    intro U _
    by_cases hU : P U <;> simp [hU]
  have hinn : ∀ (X : Type) [Fintype X] [DecidableEq X] (p : ℝ) (U : Finset X)
      (φ : X → ℝ),
      Audit.A3450.innerProd (Audit.A3450.assocMeas p U - fun _ => 1) φ =
        Audit.A3450s18.innerProd (fun x : X => (if x ∈ U then p⁻¹ else 0) - 1) φ := by
    intro X _ _ p U φ
    simp [Audit.A3450.innerProd, Audit.A3450s18.innerProd, Audit.A3450.assocMeas, Pi.sub_apply]
  have hpred : ∀ (X : Type) [Fintype X] [DecidableEq X] (p ε : ℝ) (H : X → ℝ),
      (fun U : Finset X => ∀ φ ψ : X → ℝ, (∀ x : X, |φ x - ψ x| ≤ H x) →
        |Audit.A3450.innerProd (Audit.A3450.assocMeas p U - fun _ => 1) φ -
          Audit.A3450.innerProd (Audit.A3450.assocMeas p U - fun _ => 1) ψ| ≤ 3 * ε) =
      (fun U : Finset X => ∀ φ ψ : X → ℝ, (∀ x : X, |φ x - ψ x| ≤ H x) →
        |Audit.A3450s18.innerProd (fun x : X => (if x ∈ U then p⁻¹ else 0) - 1) φ -
          Audit.A3450s18.innerProd (fun x : X => (if x ∈ U then p⁻¹ else 0) - 1) ψ| ≤ 3 * ε) := by
    intro X _ _ p ε H
    funext U
    apply propext
    constructor
    · intro h φ ψ hxy
      have hh := h φ ψ hxy
      rw [hinn X p U φ, hinn X p U ψ] at hh
      exact hh
    · intro h φ ψ hxy
      have hh := h φ ψ hxy
      rw [hinn X p U φ, hinn X p U ψ]
      exact hh
  have hexpEq : ∀ (p ε R : ℝ) (n : ℕ),
      (-(ε ^ 2 * p * (n : ℝ) / (3 * R ^ 2))) = (-(ε ^ 2 * p * (n : ℝ)) / (3 * R ^ 2)) := by
    intro p ε R n
    ring
  constructor
  · intro h X _ _ _ p ε R hp0 hp1 H hH h1 hInf
    have hProbEq := hpred X p ε H
    have hProbNonneg : 0 ≤ Audit.A3450s18.probEvent p
        (fun U : Finset X =>
          ∀ φ ψ : X → ℝ,
            (∀ x : X, |φ x - ψ x| ≤ H x) →
            |Audit.A3450s18.innerProd (fun x : X => (if x ∈ U then p⁻¹ else 0) - 1) φ -
              Audit.A3450s18.innerProd (fun x : X => (if x ∈ U then p⁻¹ else 0) - 1) ψ| ≤ 3 * ε) := by
      rw [hprob_eq X p]
      unfold Audit.A3450.binomProb
      apply Finset.sum_nonneg
      intro U _
      by_cases hU : ∀ φ ψ : X → ℝ, (∀ x : X, |φ x - ψ x| ≤ H x) →
          |Audit.A3450s18.innerProd (fun x : X => (if x ∈ U then p⁻¹ else 0) - 1) φ -
            Audit.A3450s18.innerProd (fun x : X => (if x ∈ U then p⁻¹ else 0) - 1) ψ| ≤ 3 * ε
      · rw [if_pos hU]
        exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
      · rw [if_neg hU]
    have hεnn : 0 ≤ ε := by
      have hnn : 0 ≤ Audit.A3450.L1Norm H := by
        unfold Audit.A3450.L1Norm
        exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg (fun x _ => abs_nonneg _))
      exact le_trans hnn h1
    have hRnn : 0 ≤ R := by
      have hnn : 0 ≤ Audit.A3450.LInfNorm H := by
        obtain ⟨x0⟩ : Nonempty X := inferInstance
        unfold Audit.A3450.LInfNorm
        exact le_trans (abs_nonneg (H x0))
          (Finset.le_sup' (fun x => |H x|) (Finset.mem_univ x0))
      have hnn' : 0 ≤ Audit.A3450s18.lInfNorm H := by
        rw [← hnorm X H]
        exact hnn
      exact le_trans hnn' hInf
    by_cases hp : 0 < p
    · by_cases hε : 0 < ε
      · by_cases hR : 0 < R
        · have hInf' : Audit.A3450.LInfNorm H ≤ R := by
            rw [hnorm X H]
            exact hInf
          have hmain := h X p ε R hp hp1 hε hR H hH h1 hInf'
          rw [hprob_eq X p, ← hProbEq, hexpEq p ε R (Fintype.card X)]
          exact hmain
        · have hR0 : R = 0 := le_antisymm (le_of_not_gt hR) hRnn
          have hexp : Real.exp (-(ε ^ 2 * p * (Fintype.card X : ℝ) / (3 * R ^ 2))) = 1 := by
            simp [hR0]
          rw [hexp]
          linarith
      · have hε0 : ε = 0 := le_antisymm (le_of_not_gt hε) hεnn
        have hexp : Real.exp (-(ε ^ 2 * p * (Fintype.card X : ℝ) / (3 * R ^ 2))) = 1 := by
          simp [hε0]
        rw [hexp]
        linarith
    · have hp0' : p = 0 := le_antisymm (le_of_not_gt hp) hp0
      have hexp : Real.exp (-(ε ^ 2 * p * (Fintype.card X : ℝ) / (3 * R ^ 2))) = 1 := by
        simp [hp0']
      rw [hexp]
      linarith
  · intro h X _ _ _ p ε R hp hp1 hε hR H hH h1 hInf
    have hProbEq := hpred X p ε H
    have hInf' : Audit.A3450s18.lInfNorm H ≤ R := by
      rw [← hnorm X H]
      exact hInf
    have h1' : Audit.A3450s18.lOneNorm H ≤ ε := h1
    have hmain := h X p ε R (le_of_lt hp) hp1 H hH h1' hInf'
    rw [hprob_eq X p, ← hProbEq, hexpEq p ε R (Fintype.card X)] at hmain
    exact hmain

end Sub.S3450s18

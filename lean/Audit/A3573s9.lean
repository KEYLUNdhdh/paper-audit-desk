import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3573s9

noncomputable def H_entropy (q : ℝ) : ℝ :=
  -q * Real.log q - (1 - q) * Real.log (1 - q)

noncomputable def f_bound (p m r : ℝ) : ℝ :=
  Real.sqrt (m / p) * (Real.sqrt r + Real.sqrt (2 * H_entropy r))

noncomputable def rho_bound (p m r : ℝ) : ℝ :=
  (-1 + (1 + f_bound p m r) ^ 2) +
  (-1 + (1 + f_bound p m (2 * r)) ^ 2) +
  (-1 + (1 + f_bound p m (3 * r)) ^ 2)

def is_restricted_isometry_constant {p m : ℕ} (F : Matrix (Fin p) (Fin m) ℝ) (S : ℕ) (δ_S : ℝ) : Prop :=
  ∀ T : Finset (Fin m), T.card ≤ S →
    ∀ c : Fin m → ℝ, (∀ j, j ∉ T → c j = 0) →
      (1 - δ_S) * (Finset.sum Finset.univ (fun j => (c j) ^ 2)) ≤
        Finset.sum Finset.univ (fun i => (Finset.sum Finset.univ (fun j => F i j * c j)) ^ 2) ∧
      Finset.sum Finset.univ (fun i => (Finset.sum Finset.univ (fun j => F i j * c j)) ^ 2) ≤
        (1 + δ_S) * (Finset.sum Finset.univ (fun j => (c j) ^ 2))

noncomputable def delta_S {p m : ℕ} (F : Matrix (Fin p) (Fin m) ℝ) (S : ℕ) : ℝ :=
  sInf {δ | is_restricted_isometry_constant F S δ}

def is_restricted_orthogonality_constant {p m : ℕ} (F : Matrix (Fin p) (Fin m) ℝ) (S S' : ℕ) (θ : ℝ) : Prop :=
  ∀ T : Finset (Fin m), ∀ T' : Finset (Fin m), Disjoint T T' → T.card ≤ S → T'.card ≤ S' →
    ∀ c : Fin m → ℝ, ∀ c' : Fin m → ℝ, (∀ j, j ∉ T → c j = 0) → (∀ j, j ∉ T' → c' j = 0) →
      |Finset.sum Finset.univ (fun i => (Finset.sum Finset.univ (fun j => F i j * c j)) * (Finset.sum Finset.univ (fun j' => F i j' * c' j')))| ≤
        θ * Real.sqrt (Finset.sum Finset.univ (fun j => (c j) ^ 2)) * Real.sqrt (Finset.sum Finset.univ (fun j' => (c' j') ^ 2))

noncomputable def theta_const {p m : ℕ} (F : Matrix (Fin p) (Fin m) ℝ) (S S' : ℕ) : ℝ :=
  sInf {θ | is_restricted_orthogonality_constant F S S' θ}

def theorem_recover_better_condition {p m : ℕ} (F : Matrix (Fin p) (Fin m) ℝ) (S : ℕ) : Prop :=
  delta_S F S + theta_const F S S + theta_const F S (2 * S) < 1

def claim_1 : Prop :=
  ∀ p m S : ℕ, p ≤ m → 1 ≤ p → 1 ≤ S → 3 * S ≤ m →
    rho_bound (p : ℝ) (m : ℝ) ((S : ℝ) / (m : ℝ)) < 1 →
    ∃ C c_dec : ℝ, 0 < C ∧ 0 < c_dec ∧
      ∀ P : MeasureTheory.Measure (Matrix (Fin p) (Fin m) ℝ),
        P Set.univ = 1 →
        ProbabilityTheory.iIndepFun (fun (idx : Fin p × Fin m) (M : Matrix (Fin p) (Fin m) ℝ) => M idx.1 idx.2) P →
        (∀ i j, P.map (fun M : Matrix (Fin p) (Fin m) ℝ => M i j) =
          ProbabilityTheory.gaussianReal 0 (Real.toNNReal (1 / (p : ℝ)))) →
        P {F | ¬ theorem_recover_better_condition F S} ≤
          ENNReal.ofReal (C * Real.exp (-c_dec * (m : ℝ)))

end Audit.A3573s9

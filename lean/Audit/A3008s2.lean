import Mathlib

set_option autoImplicit false

namespace Audit.A3008s2

structure TrigPoly (n : ℕ) where
  coeff : Fin (n + 2) → ℝ

noncomputable def TrigPoly.a0 {n : ℕ} (p : TrigPoly n) : ℝ :=
  p.coeff ⟨0, by omega⟩

noncomputable def TrigPoly.a1 {n : ℕ} (p : TrigPoly n) : ℝ :=
  p.coeff ⟨1, by omega⟩

noncomputable def TrigPoly.value {n : ℕ} (p : TrigPoly n) (φ : ℝ) : ℝ :=
  ∑ k : Fin (n + 2), p.coeff k * Real.cos ((k.val : ℝ) * φ)

noncomputable def P (n : ℕ) : Set (TrigPoly n) :=
  {p | (∀ k : Fin (n + 2), 0 ≤ p.coeff k) ∧
    p.a1 > p.a0 ∧
    p.coeff ⟨n, by omega⟩ ≠ 0 ∧
    p.coeff ⟨n + 1, by omega⟩ = 0 ∧
    ∀ φ : ℝ, 0 ≤ p.value φ}

noncomputable def objective {n : ℕ} (p : TrigPoly n) : ℝ :=
  (p.value 0 - p.a0) /
    (Real.sqrt p.a1 - Real.sqrt p.a0) ^ 2

noncomputable def Vn (n : ℕ) : ℝ :=
  sInf (Set.range (objective : TrigPoly n → ℝ))

noncomputable def V : ℝ :=
  sInf (Set.range Vn)

def claim_1 : Prop :=
  34.468305 < V ∧ V < 34.4889920009

end Audit.A3008s2

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s2

open Classical in
noncomputable def dot3 {N : ℕ} (x y : Fin N → ZMod 3) : ZMod 3 :=
  ∑ i, x i * y i
def IsCap3 {N : ℕ} (A : Finset (Fin N → ZMod 3)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + b + c = 0 →
    a = b ∨ b = c ∨ a = c
noncomputable def interCard3 {N : ℕ} (A : Finset (Fin N → ZMod 3))
    (V : Submodule (ZMod 3) (Fin N → ZMod 3)) : ℕ :=
  Nat.card {a : Fin N → ZMod 3 // a ∈ A ∧ a ∈ V}
def NoStrongIncrements3 {N : ℕ} (A : Finset (Fin N → ZMod 3)) : Prop :=
  ∀ V : Submodule (ZMod 3) (Fin N → ZMod 3),
    ((N : ℝ) - (Module.finrank (ZMod 3) V : ℝ)) ≤ (N : ℝ) / 2 →
    (interCard3 A V : ℝ) / (Nat.card V : ℝ) ≤
      (A.card : ℝ) / (3 : ℝ) ^ N +
        20 * ((N : ℝ) - (Module.finrank (ZMod 3) V : ℝ)) *
          ((A.card : ℝ) / (3 : ℝ) ^ N) / (N : ℝ)
open Classical in
noncomputable def claim_1 : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧
    ∀ (N : ℕ) (A : Finset (Fin N → ZMod 3)),
      0 < N →
      IsCap3 A →
      NoStrongIncrements3 A →
      (A.card : ℝ) / (3 : ℝ) ^ N ≤ C / (N : ℝ) ^ (1 + ε)

end Audit.A3490s2

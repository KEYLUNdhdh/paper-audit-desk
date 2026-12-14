import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s14

open Classical in
noncomputable def dot3 {N : ℕ} (x y : Fin N → ZMod 3) : ZMod 3 :=
  ∑ i, x i * y i
noncomputable def e3 {N : ℕ} (x y : Fin N → ZMod 3) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((dot3 x y).val : ℂ) / 3)
noncomputable def Ahat3 {N : ℕ} (A : Finset (Fin N → ZMod 3)) (x : Fin N → ZMod 3) : ℂ :=
  ((3 : ℂ) ^ N)⁻¹ * ∑ a ∈ A, e3 a x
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
noncomputable def spectrum3 {N : ℕ} (A : Finset (Fin N → ZMod 3)) (c ρ : ℝ) :
    Finset (Fin N → ZMod 3) :=
  Finset.univ.filter (fun x => x ≠ 0 ∧ c * ρ ^ 2 ≤ ‖Ahat3 A x‖)
open Classical in
noncomputable def claim_1 : Prop :=
  ∀ (N : ℕ) (ε : ℝ) (A : Finset (Fin N → ZMod 3)),
    0 < ε →
    0 < N →
    IsCap3 A →
    NoStrongIncrements3 A →
    (3 : ℝ) ^ N / (N : ℝ) ^ (1 + ε) < (A.card : ℝ) →
    ∀ c0 : ℝ, 0 < c0 →
      ∃ C1 C2 C3 : ℝ, 0 < C1 ∧ 0 < C2 ∧ 0 < C3 ∧
        C1 * ((A.card : ℝ) / (3 : ℝ) ^ N) ^ 3 ≤
          ∑ x ∈ Finset.univ.filter (fun x : Fin N → ZMod 3 => x ≠ 0),
            ‖Ahat3 A x‖ ^ 3 ∧
        C2 * ((A.card : ℝ) / (3 : ℝ) ^ N) ^ 3 ≤
          ∑ x ∈ spectrum3 A c0 ((A.card : ℝ) / (3 : ℝ) ^ N),
            ‖Ahat3 A x‖ ^ 3 ∧
        (N : ℝ) ^ 3 ≤
          C3 * ((spectrum3 A c0 ((A.card : ℝ) / (3 : ℝ) ^ N)).card : ℝ) ∧
        ((spectrum3 A c0 ((A.card : ℝ) / (3 : ℝ) ^ N)).card : ℝ) ≤
          C3 * (N : ℝ) ^ (3 + 3 * ε)

end Audit.A3490s14

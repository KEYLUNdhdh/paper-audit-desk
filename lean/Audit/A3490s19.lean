import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s19

open Finset

noncomputable def eFun : ZMod 3 → ℂ := fun z => if z = 0 then 1 else if z = 1 then (-1 / 2 : ℂ) + (↑(Real.sqrt 3) : ℂ) / 2 * Complex.I else (-1 / 2 : ℂ) - (↑(Real.sqrt 3) : ℂ) / 2 * Complex.I

noncomputable def hatA (N : ℕ) (A : Finset (Fin N → ZMod 3)) (x : Fin N → ZMod 3) : ℂ :=
  ((3 : ℂ) ^ N)⁻¹ * ∑ a ∈ A, eFun (∑ i, a i * x i)

def IsCapSet (N : ℕ) (A : Finset (Fin N → ZMod 3)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + b + c = 0 → a = b ∨ b = c ∨ a = c

noncomputable def NoStrongIncrements (N : ℕ) (A : Finset (Fin N → ZMod 3)) : Prop :=
  ∀ V : Submodule (ZMod 3) (Fin N → ZMod 3),
    let d : ℕ := Module.finrank (ZMod 3) ((Fin N → ZMod 3) ⧸ V)
    (d : ℝ) ≤ (N : ℝ) / 2 →
    ((Nat.card {x : Fin N → ZMod 3 // x ∈ A ∧ x ∈ V} : ℝ) / (Nat.card V : ℝ)) ≤
      (A.card : ℝ) / (3 : ℝ) ^ N + 20 * (d : ℝ) * ((A.card : ℝ) / (3 : ℝ) ^ N) / (N : ℝ)

def IsSymmetric (N : ℕ) (Δ : Finset (Fin N → ZMod 3)) : Prop :=
  ∀ x ∈ Δ, -x ∈ Δ

def E4 (N : ℕ) (Δ : Finset (Fin N → ZMod 3)) : ℕ :=
  ((Δ ×ˢ Δ ×ˢ Δ ×ˢ Δ).filter (fun t => t.1 + t.2.1 = t.2.2.1 + t.2.2.2)).card

def E8 (N : ℕ) (Δ : Finset (Fin N → ZMod 3)) : ℕ :=
  ((Δ ×ˢ Δ ×ˢ Δ ×ˢ Δ ×ˢ Δ ×ˢ Δ ×ˢ Δ ×ˢ Δ).filter
    (fun t => t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 =
      t.2.2.2.2.1 + t.2.2.2.2.2.1 + t.2.2.2.2.2.2.1 + t.2.2.2.2.2.2.2)).card

def QuadCount (N : ℕ) (Δ : Finset (Fin N → ZMod 3)) (a : Fin N → ZMod 3) : ℕ :=
  ((Δ ×ˢ Δ ×ˢ Δ ×ˢ
    ((Finset.univ : Finset (Fin 4 → ZMod 3)).filter (fun s => ∀ i, s i = 1 ∨ s i = -1))).filter
    (fun t =>
      (t.2.2.2 0) • a + (t.2.2.2 1) • t.1 =
        (t.2.2.2 2) • t.2.1 + (t.2.2.2 3) • t.2.2.1)).card

noncomputable def RobustAdditivelyNonSmoothing (N : ℕ) (Δ : Finset (Fin N → ZMod 3)) (δ : ℝ) : Prop :=
  IsSymmetric N Δ ∧
  (∃ C : ℝ, 0 < C ∧ (N : ℝ) ^ (3 : ℝ) ≤ C * (Δ.card : ℝ)) ∧
  (∃ C : ℝ, 0 < C ∧ (Δ.card : ℝ) ≤ C * (N : ℝ) ^ (3 + δ : ℝ)) ∧
  (∃ c : ℝ, 0 < c ∧ ∀ Δ' : Finset (Fin N → ZMod 3), Δ' ⊆ Δ → IsSymmetric N Δ' →
    3 / 5 * (Δ.card : ℝ) ≤ (Δ'.card : ℝ) →
    c * (N : ℝ) ^ (7 - δ : ℝ) ≤ (E4 N Δ' : ℝ)) ∧
  (∃ C : ℝ, 0 < C ∧ (E8 N Δ : ℝ) ≤ C * (N : ℝ) ^ (15 + δ : ℝ)) ∧
  ∀ a ∈ Δ, (QuadCount N Δ a : ℝ) ≤ (N : ℝ) ^ (4 + δ : ℝ)

noncomputable def claim_1 : Prop :=
  ∀ (N : ℕ), 0 < N →
  ∀ (ε : ℝ), 0 < ε →
  ∀ (A : Finset (Fin N → ZMod 3)),
    IsCapSet N A →
    (3 : ℝ) ^ N / (N : ℝ) ^ (1 + ε : ℝ) < (A.card : ℝ) →
    NoStrongIncrements N A →
    ∀ (Δ : Finset (Fin N → ZMod 3)) (c : ℝ), 0 < c →
    (∀ x : Fin N → ZMod 3, x ∈ Δ ↔ x ≠ 0 ∧
      c * ((A.card : ℝ) / (3 : ℝ) ^ N) ^ 2 ≤ ‖hatA N A x‖) →
    ∃ Δ' : Finset (Fin N → ZMod 3), Δ' ⊆ Δ ∧
      ∃ δ : ℝ, 0 ≤ δ ∧ (∃ C : ℝ, 0 ≤ C ∧ δ ≤ C * ε) ∧
        RobustAdditivelyNonSmoothing N Δ' δ

end Audit.A3490s19

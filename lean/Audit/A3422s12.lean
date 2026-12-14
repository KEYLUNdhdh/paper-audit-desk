import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s12

def IsAutFun {D : Type} (Δ : ∀ n : ℕ, Set (Set (Fin n → D))) (e : D → D) : Prop :=
  Function.Bijective e ∧ ∀ (n : ℕ) (R : Set (Fin n → D)), R ∈ Δ n →
    ∀ a : Fin n → D, a ∈ R ↔ (fun i => e (a i)) ∈ R

def FODefinable {D : Type} (Δ : ∀ n : ℕ, Set (Set (Fin n → D))) {n : ℕ}
    (R : Set (Fin n → D)) : Prop :=
  ∀ e : D → D, IsAutFun Δ e → ∀ a : Fin n → D, a ∈ R ↔ (fun i => e (a i)) ∈ R

def IsReduct {D : Type} (Θ Δ : ∀ n : ℕ, Set (Set (Fin n → D))) : Prop :=
  ∀ (n : ℕ) (R : Set (Fin n → D)), R ∈ Θ n → FODefinable Δ R

def claim_1 : Prop :=
  ∀ {D : Type} (Θ Δ : ∀ n : ℕ, Set (Set (Fin n → D))),
    IsReduct Θ Δ → ∀ e : D → D, IsAutFun Δ e → IsAutFun Θ e

end Audit.A3422s12

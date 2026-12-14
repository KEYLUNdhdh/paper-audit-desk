import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s18

def SameT {D : Type} (R : ∀ k : ℕ, (Fin k → D) → Prop) {k : ℕ} (a b : Fin k → D) : Prop :=
  ∀ m : ℕ, ∀ idx : Fin m → Fin k, R m (fun j => a (idx j)) ↔ R m (fun j => b (idx j))
def IsAut {D : Type} (R : ∀ k : ℕ, (Fin k → D) → Prop) (α : D → D) : Prop :=
  Function.Bijective α ∧ ∀ k : ℕ, ∀ t : Fin k → D, R k t ↔ R k (fun j => α (t j))
def Homog {D : Type} (R : ∀ k : ℕ, (Fin k → D) → Prop) : Prop :=
  ∀ k : ℕ, ∀ a b : Fin k → D, SameT R a b → ∃ α : D → D, IsAut R α ∧ ∀ j : Fin k, α (a j) = b j
def HomogExp {D : Type} (R : ∀ k : ℕ, (Fin k → D) → Prop) {n : ℕ} (c : Fin n → D) : Prop :=
  ∀ k : ℕ, ∀ a b : Fin k → D,
    (SameT R a b ∧ ∀ j : Fin k, ∀ i : Fin n, (a j = c i ↔ b j = c i)) →
    ∃ α : D → D, IsAut R α ∧ (∀ i : Fin n, α (c i) = c i) ∧ ∀ j : Fin k, α (a j) = b j
def claim_1 : Prop :=
  ∀ (D : Type) (R : ∀ k : ℕ, (Fin k → D) → Prop), Homog R →
    ∀ n : ℕ, ∀ c : Fin n → D, HomogExp R c

end Audit.A3422s18

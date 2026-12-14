import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s17

def CanonicalFun {D E : Type} (tpD : ∀ n : ℕ, (Fin n → D) → ℕ) (tpE : ∀ n : ℕ, (Fin n → E) → ℕ) (h : D → E) : Prop :=
  ∀ (n : ℕ) (a b : Fin n → D), tpD n a = tpD n b → tpE n (fun i => h (a i)) = tpE n (fun i => h (b i))

inductive GenBy {D : Type} (gens : Set (D → D)) : (D → D) → Prop where
  | baseId : GenBy gens id
  | baseGen : ∀ g : D → D, g ∈ gens → GenBy gens g
  | baseComp : ∀ g h : D → D, GenBy gens g → GenBy gens h → GenBy gens (g ∘ h)

def GeneratesOver {D : Type} (Aut : Set (D → D)) (f g : D → D) : Prop :=
  GenBy (insert f Aut) g

def claim_1 : Prop :=
  ∀ (D : Type) (tpΔ : ∀ n : ℕ, (Fin n → D) → ℕ) (AutΔ : Set (D → D)) (f : D → D),
    ∃ g : D → D, GeneratesOver AutΔ f g ∧ CanonicalFun tpΔ tpΔ g ∧ g = id

end Audit.A3422s17

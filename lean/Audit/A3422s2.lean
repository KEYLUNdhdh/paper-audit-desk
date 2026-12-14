import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s2

def claim_1 : Prop :=
  ∀ (m n k : ℕ), 1 ≤ k →
  ∀ (Ξ : Fin m → Type) (ordered : ∀ i : Fin m, Prop) (ramsey : ∀ i : Fin m, Prop),
  (∀ i : Fin m, ordered i) → (∀ i : Fin m, ramsey i) →
  ∀ (tp : ∀ i : Fin m, (Fin n → Ξ i) → ℕ)
  (a : Fin n → ∀ i : Fin m, Ξ i)
  (F : ∀ i : Fin m, Finset (Ξ i)),
  ∃ S : ∀ i : Fin m, Finset (Ξ i),
  ∀ (χ : (Fin n → ∀ i : Fin m, Ξ i) → Fin k),
  ∀ (e : ∀ i : Fin m, Ξ i → Ξ i),
  (∀ i : Fin m, Function.Injective (e i)) →
  (∀ i : Fin m, ∀ x : Ξ i, x ∈ F i → e i x ∈ S i) →
  ∃ c : Fin k,
  ∀ b : Fin n → ∀ i : Fin m, Ξ i,
  (∀ j : Fin n, ∀ i : Fin m, ∃ x : Ξ i, x ∈ F i ∧ e i x = b j i) →
  (∀ i : Fin m, tp i (fun j : Fin n => b j i) = tp i (fun j : Fin n => a j i)) →
  χ b = c

end Audit.A3422s2

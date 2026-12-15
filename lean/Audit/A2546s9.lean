import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2546s9

def Vset (m : ℕ) : Finset ℕ := Finset.range m

def pairSet (A B : Finset ℕ) : Finset (Finset ℕ) :=
  (A ×ˢ B).image (fun p => ({p.1, p.2} : Finset ℕ))

def claim_1 : Prop :=
  ∀ m k : ℕ, IsPrimePow k → m = 4 * k →
    (∃ A C : Finset ℕ, A ⊆ Vset m ∧ C ⊆ Vset m ∧
      A.card = 2 * k ∧ C.card = 2 * k ∧ (A ∩ C).card = k) ∧
    (∀ A C A' C' : Finset ℕ,
      A ⊆ Vset m → C ⊆ Vset m → A' ⊆ Vset m → C' ⊆ Vset m →
      A.card = 2 * k → C.card = 2 * k → A'.card = 2 * k → C'.card = 2 * k →
      (A' ∩ C').card = k →
      (pairSet A' (Vset m \ A') ∩ pairSet C' (Vset m \ C')).card ≤
        (pairSet A (Vset m \ A) ∩ pairSet C (Vset m \ C)).card)

end Audit.A2546s9

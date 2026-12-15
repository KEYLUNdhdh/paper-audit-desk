import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3110s5

def inRp (n p : ℕ) (e : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j : Fin n, j ≤ i → ((p : ℤ) ^ (e i - e j)) ∣ A i j
def psiFun (n p : ℕ) (e : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i : Fin n, ZMod (p ^ e i)) : ∀ i : Fin n, ZMod (p ^ e i) :=
  fun i => (((∑ j : Fin n, A i j * ((h j).val : ℤ)) : ℤ) : ZMod (p ^ e i))
def claim_1 : Prop :=
  ∀ (n p : ℕ), Nat.Prime p → ∀ e : Fin n → ℕ,
    (∀ i : Fin n, 1 ≤ e i) → Monotone e →
    ∀ A : Matrix (Fin n) (Fin n) ℤ, inRp n p e A →
      ((∀ h : ∀ i : Fin n, ZMod (p ^ e i), psiFun n p e A h = 0) ↔
        ∀ i j : Fin n, ((p : ℤ) ^ (e i)) ∣ A i j)

end Audit.A3110s5

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3110s4

def inRp (n p : ℕ) (e : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j : Fin n, j ≤ i → ((p : ℤ) ^ (e i - e j)) ∣ A i j
def psiFun (n p : ℕ) (e : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i : Fin n, ZMod (p ^ e i)) : ∀ i : Fin n, ZMod (p ^ e i) :=
  fun i => (((∑ j : Fin n, A i j * ((h j).val : ℤ)) : ℤ) : ZMod (p ^ e i))
def claim_1 : Prop :=
  ∀ (n p : ℕ), Nat.Prime p → ∀ e : Fin n → ℕ,
    (∀ i : Fin n, 1 ≤ e i) → Monotone e →
    (∀ M : (∀ i : Fin n, ZMod (p ^ e i)) →+ (∀ i : Fin n, ZMod (p ^ e i)),
      ∃ A : Matrix (Fin n) (Fin n) ℤ,
        inRp n p e A ∧ ∀ h : ∀ i : Fin n, ZMod (p ^ e i), psiFun n p e A h = M h) ∧
    (∀ h : ∀ i : Fin n, ZMod (p ^ e i), psiFun n p e (1 : Matrix (Fin n) (Fin n) ℤ) h = h) ∧
    (∀ A B : Matrix (Fin n) (Fin n) ℤ, inRp n p e A → inRp n p e B →
      ∀ h : ∀ i : Fin n, ZMod (p ^ e i),
        psiFun n p e (A + B) h = psiFun n p e A h + psiFun n p e B h) ∧
    (∀ A B : Matrix (Fin n) (Fin n) ℤ, inRp n p e A → inRp n p e B →
      ∀ h : ∀ i : Fin n, ZMod (p ^ e i),
        psiFun n p e (A * B) h = psiFun n p e A (psiFun n p e B h))

end Audit.A3110s4

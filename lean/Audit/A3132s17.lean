import Mathlib

set_option autoImplicit false

namespace Audit.A3132s17

def deltaGr {n : ℕ} (x : Equiv.Perm (Fin n)) : ℚ := if x = 1 then 1 else 0

def cycCount (n : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  Multiset.count (i.1 + 1) σ.cycleType

def Zp (k n : ℕ) (p : Fin n → Fin (n + 1)) : ℚ :=
  (Finset.univ.filter (fun γ : Equiv.Perm (Fin n) => ∀ i : Fin n, cycCount n (γ ^ k) i = (p i).1)).card

def symP (n : ℕ) (p : Fin n → Fin (n + 1)) : ℚ :=
  ∏ i : Fin n, (((i.1 + 1) ^ (p i).1 * Nat.factorial (p i).1 : ℕ) : ℚ)

def partFinset (n : ℕ) : Finset (Fin n → Fin (n + 1)) :=
  Finset.univ.filter (fun p : Fin n → Fin (n + 1) => ∑ i : Fin n, (i.1 + 1) * (p i).1 = n)

def claim_1 : Prop :=
  ∀ n : ℕ,
    (((Nat.factorial n : ℚ))⁻¹ *
      (∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n), deltaGr (γ ^ 3 * σ ^ 3))
    = ((Nat.factorial n : ℚ) ^ 2)⁻¹ *
      (∑ p ∈ partFinset n, (Zp 3 n p) ^ 2 * symP n p))
    ∧
    (((Nat.factorial n : ℚ))⁻¹ *
      (∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n), deltaGr (γ ^ 3 * σ * (γ ^ 3)⁻¹ * σ⁻¹))
    = ((Nat.factorial n : ℚ))⁻¹ *
      (∑ p ∈ partFinset n, Zp 3 n p * symP n p))
    ∧
    (((Nat.factorial n : ℚ))⁻¹ *
      (∑ γ : Equiv.Perm (Fin n), ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
        deltaGr (σ₁ ^ 2 * γ ^ 2) * deltaGr (γ ^ 2 * σ₂ * (γ ^ 2)⁻¹ * σ₂⁻¹))
    = ((Nat.factorial n : ℚ) ^ 2)⁻¹ *
      (∑ p ∈ partFinset n, (Zp 2 n p) ^ 2 * (symP n p) ^ 2))

end Audit.A3132s17

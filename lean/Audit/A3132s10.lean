import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3132s10

def getP (n : ℕ) (f : Fin n → Fin (n + 1)) (m : ℕ) : ℕ :=
  if h : 1 ≤ m ∧ m ≤ n then (f ⟨m - 1, by omega⟩ : ℕ) else 0

def deltaPerm {n : ℕ} (x : Equiv.Perm (Fin n)) : ℚ :=
  if x = 1 then 1 else 0

def partProd (n : ℕ) (f : Fin n → Fin (n + 1)) : ℕ :=
  (∏ j ∈ Finset.Icc 1 (n / 2), (2 * j) ^ (2 * getP n f (4 * j)) * Nat.factorial (2 * getP n f (4 * j))) *
  (∏ j ∈ Finset.range (n / 2 + 1), (2 * j + 1) ^ (getP n f (2 * j + 1) + 2 * getP n f (4 * j + 2)) * Nat.factorial (getP n f (2 * j + 1) + 2 * getP n f (4 * j + 2)))

def claim_1 : Prop :=
  ∀ n : ℕ,
    (1 / (Nat.factorial n : ℚ)) *
      (∑ g : Equiv.Perm (Fin n), ∑ s1 : Equiv.Perm (Fin n), ∑ s2 : Equiv.Perm (Fin n),
        deltaPerm (g * s1 * g⁻¹ * s1⁻¹) * deltaPerm (g ^ 2 * s2 * g ^ (-2 : ℤ) * s2⁻¹))
    =
    ∑ f ∈ Finset.filter (fun f : Fin n → Fin (n + 1) => (∑ i : Fin n, ((i : ℕ) + 1) * (f i : ℕ)) = n) Finset.univ,
      (partProd n f : ℚ)

end Audit.A3132s10

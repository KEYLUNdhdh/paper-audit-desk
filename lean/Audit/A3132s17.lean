import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3132s17

def gdelta (n : ℕ) (g : Equiv.Perm (Fin n)) : ℚ := if g = 1 then 1 else 0

def symFac (n : ℕ) (p : Nat.Partition n) : ℕ :=
  ∏ i ∈ Finset.Icc 1 n, i ^ (p.parts.count i) * (p.parts.count i).factorial

def zPow (k n : ℕ) (p : Nat.Partition n) : ℚ :=
  ∑ g : Equiv.Perm (Fin n),
    if (g ^ k).cycleType = p.parts.map (fun i => i) then (1 : ℚ) else 0

def zPowCorrect (k n : ℕ) (p : Nat.Partition n) : ℚ :=
  ∑ g : Equiv.Perm (Fin n),
    if (Equiv.Perm.cycleType (g ^ k)).map (fun i => i) = p.parts then (1 : ℚ) else 0

def claim_1 : Prop :=
  (∀ n : ℕ,
    (((1 : ℚ) / (n.factorial : ℚ)) *
      ∑ g : Equiv.Perm (Fin n), ∑ s : Equiv.Perm (Fin n), gdelta n (g ^ 3 * s ^ 3)
      = ((1 : ℚ) / ((n.factorial : ℚ) ^ 2)) *
        ∑ p : Nat.Partition n, (zPowCorrect 3 n p) ^ 2 * (symFac n p : ℚ)))
  ∧
  (∀ n : ℕ,
    (((1 : ℚ) / (n.factorial : ℚ)) *
      ∑ g : Equiv.Perm (Fin n), ∑ s : Equiv.Perm (Fin n),
        gdelta n (g ^ 3 * s * (g ^ 3)⁻¹ * s⁻¹)
      = ((1 : ℚ) / (n.factorial : ℚ)) *
        ∑ p : Nat.Partition n, zPowCorrect 3 n p * (symFac n p : ℚ)))
  ∧
  (∀ n : ℕ,
    (((1 : ℚ) / (n.factorial : ℚ)) *
      ∑ g : Equiv.Perm (Fin n), ∑ s1 : Equiv.Perm (Fin n), ∑ s2 : Equiv.Perm (Fin n),
        (gdelta n (s1 ^ 2 * g ^ 2) * gdelta n (g ^ 2 * s2 * (g ^ 2)⁻¹ * s2⁻¹))
      = ((1 : ℚ) / ((n.factorial : ℚ) ^ 2)) *
        ∑ p : Nat.Partition n, (zPowCorrect 2 n p) ^ 2 * ((symFac n p : ℚ) ^ 2)))

end Audit.A3132s17

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2708s19

structure LVertexProcess where
  ell : Nat
  L1 : Nat → Nat
  Nge : Nat → Nat → Nat

def M (P : LVertexProcess) (k B m : Nat) : Nat :=
  P.Nge k m - P.Nge (B * k) m

def IsLittleO (h : Nat → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n →
    |h n / (n : ℝ)| < ε

def claim_1 : Prop :=
  ∀ (P : LVertexProcess) (n k B m_k : Nat) (δ : ℝ)
      (hL hM : Nat → ℝ),
    2 ≤ P.ell →
    1 ≤ k →
    2 ≤ B →
    0 < δ →
    (∀ n : Nat, 0 ≤ hL n) →
    (∀ n : Nat, 0 ≤ hM n) →
    IsLittleO hL →
    IsLittleO hM →
    δ * (n : ℝ) / 2 ≤ (P.Nge k m_k : ℝ) →
    (P.Nge (B * k) m_k : ℝ) < δ * (n : ℝ) / 4 →
    M P k B m_k = P.Nge k m_k - P.Nge (B * k) m_k ∧
      δ * (n : ℝ) / 4 ≤ (M P k B m_k : ℝ)

end Audit.A2708s19

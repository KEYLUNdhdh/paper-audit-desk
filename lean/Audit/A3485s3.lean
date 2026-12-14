import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485s3

def PrimitiveMod (n : ℕ) (χ : MulChar (ZMod n) ℂ) : Prop :=
  ∀ e : ℕ, e ∣ n → e < n →
    ¬ ∃ ψ : MulChar (ZMod e) ℂ, ∀ a : ℕ,
      χ (a : ZMod n) = if Nat.Coprime a n then ψ (a : ZMod e) else 0

def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n →
  ∀ (χ : MulChar (ZMod n) ℂ), PrimitiveMod n χ →
  ∀ (e : ℕ), e ∣ n → e < n →
  ∀ (s : ℤ),
    ∑ a ∈ Finset.filter (fun a : ℕ => (a : ℤ) % (e : ℤ) = s % (e : ℤ)) (Finset.Icc 1 n),
      χ (a : ZMod n) = 0

end Audit.A3485s3

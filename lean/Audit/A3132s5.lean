import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3132s5

def tupleEquiv (d n : ℕ) : Setoid (Fin d → Equiv.Perm (Fin n)) where
  r := fun x y => ∃ γ1 γ2 : Equiv.Perm (Fin n), ∀ a, y a = γ1 * x a * γ2
  iseqv :=
    { refl := fun x => ⟨1, 1, fun a => by simp⟩
      symm := fun {x y} h => by
        obtain ⟨γ1, γ2, h⟩ := h
        exact ⟨γ1⁻¹, γ2⁻¹, fun a => by rw [h a]; simp [mul_assoc]⟩
      trans := fun {x y z} hxy hyz => by
        obtain ⟨γ1, γ2, h1⟩ := hxy
        obtain ⟨δ1, δ2, h2⟩ := hyz
        exact ⟨δ1 * γ1, γ2 * δ2, fun a => by rw [h2 a, h1 a]; simp [mul_assoc]⟩ }

noncomputable def ZdOrbit (d n : ℕ) : ℕ :=
  Nat.card (Quotient (tupleEquiv d n))

def partitionsOf (n : ℕ) : Finset (Fin n → ℕ) :=
  Finset.filter (fun p => ∑ k : Fin n, (k.val + 1) * p k = n)
    (Fintype.piFinset fun _ => Finset.Icc 0 n)

def SymP (n : ℕ) (p : Fin n → ℕ) : ℕ :=
  ∏ k : Fin n, ((k.val + 1) ^ (p k)) * (Nat.factorial (p k))

def ZdSum (d n : ℕ) : ℕ :=
  ∑ p ∈ partitionsOf n, (SymP n p) ^ (d - 2)

def claim_1 : Prop :=
  ∀ d n N : ℕ, 3 ≤ d → n < N →
    ZdOrbit d n = ZdSum d n ∧
    (1 / ((Nat.factorial n : ℚ) ^ 2)) *
        (∑ p ∈ partitionsOf n,
          ((Nat.factorial n : ℚ) / (SymP n p : ℚ)) ^ 2 * (SymP n p : ℚ) ^ 3)
      = (ZdSum 3 n : ℚ) ∧
    ZdOrbit 3 n = ZdSum 3 n

end Audit.A3132s5

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3104s17

def IsPrimePowNat (q : ℕ) : Prop :=
  ∃ p e : ℕ, Nat.Prime p ∧ 0 < e ∧ q = p ^ e

def hermLin {n : ℕ} {K : Type} [Field K] (q : ℕ) (u : Fin n → K) : (Fin n → K) →ₗ[K] K :=
  ∑ i : Fin n, (u i) ^ q • LinearMap.proj i

def hermOrth {n : ℕ} {K : Type} [Field K] (q : ℕ) (C : Submodule K (Fin n → K)) : Submodule K (Fin n → K) :=
  ⨅ u : Fin n → K, ⨅ _ : u ∈ C, LinearMap.ker (hermLin q u)

def GRS {n : ℕ} {K : Type} [Field K] (γ w : Fin n → K) (k : ℕ) : Submodule K (Fin n → K) :=
  Submodule.span K (Set.range fun j : Fin k => fun i : Fin n => γ i * (w i) ^ (j : ℕ))

noncomputable def hullDimGRS {n : ℕ} {K : Type} [Field K] (q : ℕ) (γ w : Fin n → K) (k : ℕ) : ℕ :=
  Module.finrank K ↥(GRS γ w k ⊓ hermOrth q (GRS γ w k))

def claim_1 : Prop :=
  ∀ (q r n : ℕ), 2 < q → IsPrimePowNat q → 1 ≤ r → r ≤ q + 1 → Nat.Coprime r q →
    (n = (q - 1) * r ∨ n = (q - 1) * r + 1) →
    ∀ (K : Type) [Field K] [Fintype K], Fintype.card K = q ^ 2 →
      ∃ γ w : Fin n → K, (∀ i, γ i ≠ 0) ∧ Function.Injective w ∧ hullDimGRS q γ w 0 = 0 ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ n →
          ∃ i : ℕ, 0 < i ∧ (i - 1) * (q - 1) < k ∧ k ≤ i * (q - 1) ∧
            (k = (i - 1) * (q - 1) →
              (hullDimGRS q γ w k : ℤ) = (hullDimGRS q γ w (k - 1) : ℤ)) ∧
            ((i - 1) * (q - 1) + 1 < k ∧ k ≤ q * (i - 1) + i + 1 →
              (hullDimGRS q γ w k : ℤ) = (hullDimGRS q γ w (k - 1) : ℤ) - 1) ∧
            (q * (i - 1) + i + 1 < k ∧ k ≤ i * (q - 1) →
              (hullDimGRS q γ w k : ℤ) = (hullDimGRS q γ w (k - 1) : ℤ) + 1)

end Audit.A3104s17

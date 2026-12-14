import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3132s8

open Equiv

def delta_perm {α : Type*} [DecidableEq α] [Fintype α] (g : Perm α) : ℚ :=
  if g = 1 then 1 else 0

def Sym (n : ℕ) (p : Multiset ℕ) : ℕ :=
  ∏ i ∈ Finset.Icc 1 n, (i ^ p.count i) * (p.count i).factorial

def Z_3_sc (n : ℕ) : ℚ :=
  (1 / ((Nat.factorial 3 : ℚ)^2 * (Nat.factorial n : ℚ)^2)) *
    ∑ γ1 : Perm (Fin n),
    ∑ γ2 : Perm (Fin n),
    ∑ σ1 : Perm (Fin n),
    ∑ σ2 : Perm (Fin n),
    ∑ σ3 : Perm (Fin n),
    ∑ α : Perm (Fin 3),
    ∑ β : Perm (Fin 3),
      let σ : Fin 3 → Perm (Fin n) := fun i =>
        if i = 0 then σ1 else if i = 1 then σ2 else σ3
      delta_perm (γ1 * σ (α 0) * γ2 * (σ (β 0))⁻¹) *
      delta_perm (γ1 * σ (α 1) * γ2 * (σ (β 1))⁻¹) *
      delta_perm (γ1 * σ (α 2) * γ2 * (σ (β 2))⁻¹)

def claim_1 : Prop :=
  ∀ (n : ℕ),
    Z_3_sc n =
      (1 / (6 * (Nat.factorial n : ℚ))) *
        (∑ p ∈ (Nat.Partition.parts '' {p : Nat.Partition n | True}).toFinset,
          (Sym n p : ℚ)) +
      (1 / (2 * (Nat.factorial n : ℚ))) *
        (∑ γ : Perm (Fin n),
         ∑ σ : Perm (Fin n),
          delta_perm (γ^2 * σ * γ^(-2 : ℤ) * σ⁻¹)) +
      (1 / (3 * (Nat.factorial n : ℚ))) *
        (∑ γ : Perm (Fin n),
         ∑ σ : Perm (Fin n),
          delta_perm (γ^3 * σ^3))

end Audit.A3132s8

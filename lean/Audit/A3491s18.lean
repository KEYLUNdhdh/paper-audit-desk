import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s18

noncomputable def LL (δ : ℝ) : ℝ := (2 : ℝ) + (⌈Real.log δ⁻¹⌉ : ℝ)

noncomputable def bohrSet {N : ℕ} (Γ : Finset (AddChar (ZMod N) ℂ)) (ρ : AddChar (ZMod N) ℂ → ℝ) (lam : ℝ) : Set (ZMod N) :=
  {n | ∀ γ ∈ Γ, ‖γ n - 1‖ < lam * ρ γ}

noncomputable def isRegularBohr {N : ℕ} (Γ : Finset (AddChar (ZMod N) ℂ)) (ρ : AddChar (ZMod N) ℂ → ℝ) (lam : ℝ) : Prop :=
  ∀ κ : ℝ, |κ| ≤ ((2 : ℝ) ^ 6)⁻¹ * (Γ.card : ℝ)⁻¹ →
    |(Nat.card ↥(bohrSet Γ ρ (lam * (1 + κ))) : ℝ) - (Nat.card ↥(bohrSet Γ ρ lam) : ℝ)| ≤
      (2 : ℝ) ^ 6 * (Γ.card : ℝ) * |κ| * (Nat.card ↥(bohrSet Γ ρ lam) : ℝ)

noncomputable def convInner {N : ℕ} [NeZero N] (A1 A2 A3 : Finset (ZMod N)) : ℝ :=
  ∑ x : ZMod N, (∑ y : ZMod N, (if y ∈ A1 then (1 : ℝ) else 0) * (if x - y ∈ A2 then (1 : ℝ) else 0)) * (if x ∈ A3 then (1 : ℝ) else 0)

noncomputable def shiftedCard {N : ℕ} (A : Finset (ZMod N)) (x : ZMod N) (B' : Set (ZMod N)) : ℝ :=
  (Nat.card ↥(((fun a => a - x) '' (A : Set (ZMod N))) ∩ B') : ℝ)

noncomputable def claim_1 : Prop :=
  ∃ c : ℝ, 0 < c ∧
  ∃ Cgt : ℝ, 0 < Cgt ∧
  ∃ Crank Csiz : ℝ, 0 ≤ Crank ∧ 0 ≤ Csiz ∧
  ∀ (N : ℕ) [NeZero N], Nat.Prime N →
  ∀ (Γ : Finset (AddChar (ZMod N) ℂ)) (ρ : AddChar (ZMod N) ℂ → ℝ),
    (∀ γ ∈ Γ, ρ γ ∈ Set.Icc (0 : ℝ) 2) →
  ∀ (δ : ℝ) (A1 A2 A3 : Finset (ZMod N)),
    (A1 : Set (ZMod N)) ⊆ bohrSet Γ ρ 1 →
    (A2 : Set (ZMod N)) ⊆ bohrSet Γ ρ 1 →
    (A3 : Set (ZMod N)) ⊆ bohrSet Γ ρ δ →
    let α1 : ℝ := (A1.card : ℝ) / (Nat.card ↥(bohrSet Γ ρ 1) : ℝ)
    let α2 : ℝ := (A2.card : ℝ) / (Nat.card ↥(bohrSet Γ ρ 1) : ℝ)
    let α3 : ℝ := (A3.card : ℝ) / (Nat.card ↥(bohrSet Γ ρ δ) : ℝ)
    let α : ℝ := min c (min α1 (min α2 α3))
    ((Γ.card : ℝ) ≤ Real.exp (c * (LL α) ^ 2) ∧
      isRegularBohr Γ ρ 1 ∧
      isRegularBohr Γ ρ δ ∧
      c * (Γ.card : ℝ)⁻¹ * α / 4 ≤ δ ∧
      δ ≤ c * (Γ.card : ℝ)⁻¹ * α) →
    (Cgt * α1 * α2 * α3 * (Nat.card ↥(bohrSet Γ ρ 1) : ℝ) *
        (Nat.card ↥(bohrSet Γ ρ δ) : ℝ) ≤ convInner A1 A2 A3 ∨
     ∃ (Γ' : Finset (AddChar (ZMod N) ℂ)) (ρ' : AddChar (ZMod N) ℂ → ℝ),
       (∀ γ ∈ Γ', ρ' γ ∈ Set.Icc (0 : ℝ) 2) ∧
       isRegularBohr Γ' ρ' 1 ∧
       (Γ'.card : ℝ) ≤ (Γ.card : ℝ) + Crank * (LL α * α⁻¹) ∧
       Real.exp (-(Csiz * (LL α) ^ 2 * ((Γ.card : ℝ) + LL α * α⁻¹))) *
          (Nat.card ↥(bohrSet Γ ρ 1) : ℝ) ≤
          (Nat.card ↥(bohrSet Γ' ρ' 1) : ℝ) ∧
       ∃ x : ZMod N,
         (((1 + c) * α1 * (Nat.card ↥(bohrSet Γ' ρ' 1) : ℝ) ≤ shiftedCard A1 x (bohrSet Γ' ρ' 1)) ∨
          ((1 + c) * α2 * (Nat.card ↥(bohrSet Γ' ρ' 1) : ℝ) ≤ shiftedCard A2 x (bohrSet Γ' ρ' 1))))

end Audit.A3491s18

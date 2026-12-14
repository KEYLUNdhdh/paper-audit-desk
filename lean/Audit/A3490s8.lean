import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s8

abbrev F3 (N : ℕ) : Type := Fin N → ZMod 3

def dot3 (N : ℕ) (x y : F3 N) : ZMod 3 :=
  ∑ i, x i * y i

noncomputable def e3 (t : ZMod 3) : ℂ :=
  if t = 0 then 1
  else if t = 1 then (-1 / 2 + (Real.sqrt 3 / 2) * Complex.I : ℂ)
  else (-1 / 2 - (Real.sqrt 3 / 2) * Complex.I : ℂ)

noncomputable def hatA (N : ℕ) (A : Set (F3 N)) (x : F3 N) : ℂ :=
  ((3 : ℂ) ^ N)⁻¹ * ∑ a, Set.indicator A (fun a => e3 (dot3 N a x)) a

def IsCapSet (N : ℕ) (A : Set (F3 N)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + b + c = 0 → a = b ∧ b = c

def NoStrongIncrements (N : ℕ) (A : Set (F3 N)) (rho : ℝ) : Prop :=
  ∀ V : Submodule (ZMod 3) (F3 N),
    (Module.finrank (ZMod 3) (F3 N) : ℝ) - (Module.finrank (ZMod 3) V : ℝ) ≤ (N : ℝ) / 2 →
    ((A ∩ (V : Set (F3 N))).ncard : ℝ) / ((V : Set (F3 N)).ncard : ℝ) ≤
      rho + 20 * ((Module.finrank (ZMod 3) (F3 N) : ℝ) - (Module.finrank (ZMod 3) V : ℝ)) * rho / (N : ℝ)

def IsSpectrum (N : ℕ) (A Δ : Set (F3 N)) (rho : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ Δ = {x | x ≠ 0 ∧ c * rho ^ 2 ≤ ‖hatA N A x‖}

def claim_1 : Prop :=
  ∀ (N : ℕ) (ε rho : ℝ) (A Δ : Set (F3 N)),
    0 < N →
    0 < ε →
    ε ∈ Set.Icc (0 : ℝ) 1 →
    rho = (A.ncard : ℝ) / ((3 : ℝ) ^ N) →
    ((3 : ℝ) ^ N) / ((N : ℝ) ^ (1 + ε)) < (A.ncard : ℝ) →
    IsCapSet N A →
    NoStrongIncrements N A rho →
    IsSpectrum N A Δ rho →
    ∃ f : ℝ → ℝ,
      Filter.Tendsto f (nhdsWithin 0 (Set.Icc (0 : ℝ) 1)) (nhds 0) ∧
      ∃ (H : Submodule (ZMod 3) (F3 N)) (Lam : Set (F3 N)) (Hlam : F3 N → Set (F3 N)) (c : ℝ),
        0 < c ∧
        (Module.finrank (ZMod 3) H : ℝ) = (N : ℝ) ^ (f ε) ∧
        (Lam.ncard : ℝ) = (N : ℝ) ^ (2 - f ε) ∧
        (∀ lam ∈ Lam, Hlam lam ⊆ (H : Set (F3 N)) ∧ c * (N : ℝ) ^ (1 - f ε) ≤ ((Hlam lam).ncard : ℝ)) ∧
        (∀ lam ∈ Lam, (fun h => lam + h) '' (Hlam lam) ⊆ Δ) ∧
        (∀ lam ∈ Lam, ∀ mu ∈ Lam, lam ≠ mu → Disjoint ((fun h => lam + h) '' (Hlam lam)) ((fun h => mu + h) '' (Hlam mu))) ∧
        (∀ W : Submodule (ZMod 3) (F3 N),
          ((Lam ∩ (W : Set (F3 N))).ncard : ℝ) ≤ (Module.finrank (ZMod 3) W : ℝ) * (N : ℝ) ^ (f ε))

end Audit.A3490s8

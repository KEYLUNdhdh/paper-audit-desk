import Mathlib

set_option autoImplicit false

namespace Audit.A2540s5

noncomputable def avgFin {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a : α, f a) / (Fintype.card α : ℝ)

noncomputable def avgZMod (n : ℕ) (f : ZMod n → ℝ) : ℝ :=
  (∑ i : Fin n, f ((i : ℕ) : ZMod n)) / (n : ℝ)

noncomputable def avgTuple (n t : ℕ) (f : (Fin t → ZMod n) → ℝ) : ℝ :=
  avgFin (fun x : Fin t → Fin n => f (fun j => ((x j : ℕ) : ZMod n)))

def PrimeFamily : Type :=
  ∀ p : {N : ℕ // N.Prime}, ZMod p.1 → ℝ

def vconstF : PrimeFamily :=
  fun _ _ => 1

noncomputable def halfway (ν : PrimeFamily) : PrimeFamily :=
  fun p x => (ν p x + 1) / 2

noncomputable def ratCastZMod (p : {N : ℕ // N.Prime}) (q : ℚ) : ZMod p.1 := by
  letI : Fact p.1.Prime := ⟨p.2⟩
  exact (q : ZMod p.1)

def IsMeasureFamily (ν : PrimeFamily) : Prop :=
  (∀ p x, 0 ≤ ν p x) ∧
    ∃ e : {N : ℕ // N.Prime} → ℝ,
      Filter.Tendsto e Filter.atTop (nhds 0) ∧
      ∀ p, avgZMod p.1 (ν p) = 1 + e p

def LinearFormsCondition (ν : PrimeFamily) (m0 t0 L0 : ℕ) : Prop :=
  ∀ m t : ℕ, 1 ≤ m → m ≤ m0 → 1 ≤ t → t ≤ t0 →
    ∃ e : {N : ℕ // N.Prime} → ℝ,
      Filter.Tendsto e Filter.atTop (nhds 0) ∧
      ∀ p : {N : ℕ // N.Prime}, L0 < p.1 →
        ∀ L : Fin m → Fin t → ℚ,
          (∀ i j, (L i j).num.natAbs ≤ L0 ∧ (L i j).den ≤ L0) →
          (∀ i, ∃ j, L i j ≠ 0) →
          (∀ i i', i ≠ i' → ∀ c : ℚ, c ≠ 0 → ¬ ∀ j, L i j = c * L i' j) →
          ∀ b : Fin m → ZMod p.1,
            avgTuple p.1 t
              (fun x => ∏ i, ν p ((∑ j, ratCastZMod p (L i j) * x j) + b i)) = 1 + e p

def CorrelationCondition (ν : PrimeFamily) (m0 : ℕ) : Prop :=
  ∀ m : ℕ, 1 < m → m ≤ m0 →
    ∃ τ : PrimeFamily,
      (∀ p x, 0 ≤ τ p x) ∧
      (∀ q : ℕ, 1 ≤ q → ∃ C : ℝ, ∀ p, avgZMod p.1 (fun x => (τ p x) ^ q) ≤ C) ∧
      ∀ p, ∀ h : Fin m → ZMod p.1,
        avgZMod p.1 (fun x => ∏ i, ν p (x + h i)) ≤
          ∑ i : Fin m, ∑ j : Fin m, if i < j then τ p (h i - h j) else 0

def KPseudorandom (ν : PrimeFamily) (k : ℕ) : Prop :=
  IsMeasureFamily ν ∧
  LinearFormsCondition ν (k * 2 ^ (k - 1)) (3 * k - 4) k ∧
  CorrelationCondition ν (2 ^ (k - 1))

def claim_1 : Prop :=
  ∀ (k : ℕ) (ν : PrimeFamily), KPseudorandom ν k →
    KPseudorandom (halfway ν) k ∧
    ∀ p x, halfway ν p x = (ν p x + vconstF p x) / 2 ∧
      halfway ν p x = (ν p x + 1) / 2

end Audit.A2540s5

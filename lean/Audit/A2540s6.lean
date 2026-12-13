import Mathlib

set_option autoImplicit false

namespace Audit.A2540s6

abbrev FamRT : Type := ∀ (N : ℕ) [Fact N.Prime] [NeZero N], ZMod N → ℝ

noncomputable def avg {α : Type} [Fintype α] (g : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * Finset.sum Finset.univ g

noncomputable def ratToZMod (N : ℕ) [Fact N.Prime] [NeZero N] (q : ℚ) : ZMod N :=
  (q.num : ZMod N) * ((q.den : ZMod N))⁻¹

def IsMeasureFam (ν : FamRT) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ (N : ℕ) [Fact N.Prime] [NeZero N], N0 ≤ N →
    |avg (ν N) - 1| ≤ ε

def LinForm (ν : FamRT) (m0 t0 L0 : ℕ) : Prop :=
  ∀ (m t : ℕ), m ≤ m0 → t ≤ t0 →
    ∀ (L : Fin m → Fin t → ℚ),
      (∀ i j, (L i j).num.natAbs ≤ L0 ∧ (L i j).den ≤ L0) →
      (∀ i, ∃ j, L i j ≠ 0) →
      (∀ i i', i ≠ i' → ∀ c : ℚ, ∃ j, L i' j ≠ c * L i j) →
      ∀ ε : ℝ, 0 < ε →
        ∃ N0 : ℕ, ∀ (N : ℕ) [Fact N.Prime] [NeZero N], L0 < N → N0 ≤ N →
          ∀ b : Fin m → ZMod N,
            |avg (fun x : Fin t → ZMod N =>
              Finset.prod Finset.univ (fun i =>
                ν N (Finset.sum Finset.univ (fun j => ratToZMod N (L i j) * x j) + b i))) - 1| ≤ ε

def Corr (ν : FamRT) (m0 : ℕ) : Prop :=
  ∀ m : ℕ, 1 < m → m ≤ m0 →
    ∃ τ : FamRT,
      (∀ (N : ℕ) [Fact N.Prime] [NeZero N], ∀ x, 0 ≤ τ N x) ∧
      (∀ q : ℕ, 1 ≤ q → ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ,
        ∀ (N : ℕ) [Fact N.Prime] [NeZero N], N0 ≤ N →
          avg (fun x => (τ N x) ^ q) ≤ C) ∧
      (∀ (N : ℕ) [Fact N.Prime] [NeZero N], ∀ h : Fin m → ZMod N,
        avg (fun x => Finset.prod Finset.univ (fun i => ν N (x + h i))) ≤
          Finset.sum Finset.univ (fun i =>
            Finset.sum Finset.univ (fun j => if i < j then τ N (h i - h j) else 0)))

def KPseudo (ν : FamRT) (k : ℕ) : Prop :=
  (∀ (N : ℕ) [Fact N.Prime] [NeZero N], ∀ x, 0 ≤ ν N x) ∧
  IsMeasureFam ν ∧
  LinForm ν (k * 2 ^ (k - 1)) (3 * k - 4) k ∧
  Corr ν (2 ^ (k - 1))

noncomputable def apAvg (N : ℕ) [Fact N.Prime] [NeZero N] (k : ℕ) (f : ZMod N → ℝ) : ℝ :=
  avg (fun p : ZMod N × ZMod N =>
    Finset.prod (Finset.range k) (fun j => f (p.1 + (j : ZMod N) * p.2)))

def claim_1 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ c : ℝ, 0 < c ∧
        (∃ esz : ℕ → ℝ, Filter.Tendsto esz Filter.atTop (nhds 0) ∧
          ∀ (N : ℕ) [Fact N.Prime] [NeZero N], ∀ g : ZMod N → ℝ,
            (∀ x, 0 ≤ g x) → (∀ x, g x ≤ 1) → δ ≤ avg g →
              c - esz N ≤ apAvg N k g) ∧
        ∀ ν : FamRT, KPseudo ν k →
          ∃ e : ℕ → ℝ, Filter.Tendsto e Filter.atTop (nhds 0) ∧
            ∀ (N : ℕ) [Fact N.Prime] [NeZero N], ∀ f : ZMod N → ℝ,
              (∀ x, 0 ≤ f x) → (∀ x, f x ≤ ν N x) → δ ≤ avg f →
                c - e N ≤ apAvg N k f

end Audit.A2540s6

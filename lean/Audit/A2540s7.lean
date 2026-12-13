import Mathlib

set_option autoImplicit false

namespace Audit.A2540s7

def toZMod {p : {N : ℕ // N.Prime}} (j : Fin p.1) : ZMod p.1 :=
  (j.1 : ZMod p.1)

noncomputable def expectMod {p : {N : ℕ // N.Prime}} (f : ZMod p.1 → ℝ) : ℝ :=
  (p.1 : ℝ)⁻¹ * ∑ j : Fin p.1, f (toZMod j)

def vconstFun {p : {N : ℕ // N.Prime}} : ZMod p.1 → ℝ :=
  fun _ => 1

def cubeDot {p : {N : ℕ // N.Prime}} {d : ℕ} (ω : Fin d → Bool) (h : Fin d → ZMod p.1) : ZMod p.1 :=
  ∑ j, if ω j = true then h j else 0

noncomputable def gowersCubeAvg {p : {N : ℕ // N.Prime}} (d : ℕ) (f : ZMod p.1 → ℝ) : ℝ :=
  ((p.1 : ℝ) ^ (d + 1))⁻¹ *
    ∑ x : Fin p.1, ∑ h : Fin d → Fin p.1,
      ∏ ω : Fin d → Bool, f (toZMod x + cubeDot ω (fun j => toZMod (h j)))

noncomputable def gowersNorm {p : {N : ℕ // N.Prime}} (d : ℕ) (f : ZMod p.1 → ℝ) : ℝ :=
  Real.rpow (gowersCubeAvg d f) ((1 : ℝ) / (2 : ℝ) ^ d)

noncomputable def ratToZMod {p : {N : ℕ // N.Prime}} (q : ℚ) : ZMod p.1 :=
  (q.num : ZMod p.1) * (q.den : ZMod p.1)⁻¹

noncomputable def linearFormVal {p : {N : ℕ // N.Prime}} {m t : ℕ}
    (L : Fin m → Fin t → ℚ) (b : Fin m → ZMod p.1) (i : Fin m)
    (x : Fin t → ZMod p.1) : ZMod p.1 :=
  (∑ j, ratToZMod (L i j) * x j) + b i

noncomputable def linearFormsAvg {p : {N : ℕ // N.Prime}} {m t : ℕ}
    (νp : ZMod p.1 → ℝ) (L : Fin m → Fin t → ℚ) (b : Fin m → ZMod p.1) : ℝ :=
  ((p.1 : ℝ) ^ t)⁻¹ *
    ∑ x : Fin t → Fin p.1, ∏ i, νp (linearFormVal L b i (fun j => toZMod (x j)))

def IsMeasureFamily (ν : ∀ p : {N : ℕ // N.Prime}, ZMod p.1 → ℝ) : Prop :=
  (∀ p x, 0 ≤ ν p x) ∧
  Filter.Tendsto (fun p => expectMod (ν p) - 1) Filter.atTop (nhds 0)

def LinearFormsCondition (ν : ∀ p : {N : ℕ // N.Prime}, ZMod p.1 → ℝ)
    (m0 t0 L0 : ℕ) : Prop :=
  ∀ (m t : ℕ), m ≤ m0 → t ≤ t0 →
  ∀ (L : Fin m → Fin t → ℚ),
    (∀ i j, (L i j).num.natAbs ≤ L0 ∧ (L i j).den ≤ L0) →
    (∀ i, ∃ j, L i j ≠ 0) →
    (∀ i i', i ≠ i' → ¬ ∃ c : ℚ, ∀ j, L i' j = c * L i j) →
    ∀ (b : ∀ p : {N : ℕ // N.Prime}, Fin m → ZMod p.1),
      Filter.Tendsto
        (fun p => linearFormsAvg (ν p) L (b p) - 1)
        Filter.atTop (nhds 0)

def CorrelationCondition (ν : ∀ p : {N : ℕ // N.Prime}, ZMod p.1 → ℝ) (m0 : ℕ) : Prop :=
  ∀ (m : ℕ), 1 < m → m ≤ m0 →
    ∃ τ : ∀ p : {N : ℕ // N.Prime}, ZMod p.1 → ℝ,
      (∀ p x, 0 ≤ τ p x) ∧
      (∀ q : ℕ, 1 ≤ q → ∃ C : ℝ,
        Filter.Eventually (fun p => expectMod (fun x => (τ p x) ^ q) ≤ C) Filter.atTop) ∧
      Filter.Eventually
        (fun p => ∀ h : Fin m → ZMod p.1,
          expectMod (fun x => ∏ i, ν p (x + h i)) ≤
            ∑ i, ∑ j, if i < j then τ p (h i - h j) else 0)
        Filter.atTop

def IsKPseudorandom (k : ℕ) (ν : ∀ p : {N : ℕ // N.Prime}, ZMod p.1 → ℝ) : Prop :=
  IsMeasureFamily ν ∧
  LinearFormsCondition ν (k * 2 ^ (k - 1)) (3 * k - 4) k ∧
  CorrelationCondition ν (2 ^ (k - 1))

def claim_1 : Prop :=
  ∀ (k : ℕ), 3 ≤ k →
  ∀ (ν : ∀ p : {N : ℕ // N.Prime}, ZMod p.1 → ℝ), IsKPseudorandom k ν →
  ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 →
    (∀ p : {N : ℕ // N.Prime},
      gowersNorm d (fun x => ν p x - vconstFun x) =
        gowersNorm d (fun x => ν p x - 1)) ∧
    Filter.Tendsto (fun p => gowersNorm d (fun x => ν p x - 1)) Filter.atTop (nhds 0)

end Audit.A2540s7

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3471

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators Classical

noncomputable def sign0 (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else -1

noncomputable def condPhiRisk (φ : ℝ → ℝ) (η α : ℝ) : ℝ :=
  η * φ α + (1 - η) * φ (-α)

noncomputable def optCondRisk (φ : ℝ → ℝ) (η : ℝ) : ℝ :=
  sInf (Set.range (condPhiRisk φ η))

noncomputable def optCondRiskMinus (φ : ℝ → ℝ) (η : ℝ) : ℝ :=
  sInf (condPhiRisk φ η '' {α : ℝ | α * (2 * η - 1) ≤ 0})

def IsClassCalibrated (φ : ℝ → ℝ) : Prop :=
  ∀ η ∈ Set.Icc (0 : ℝ) 1, η ≠ 1 / 2 → optCondRisk φ η < optCondRiskMinus φ η

noncomputable def psiTilde (φ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  optCondRiskMinus φ ((1 + θ) / 2) - optCondRisk φ ((1 + θ) / 2)

noncomputable def psiStar (φ : ℝ → ℝ) (v : ℝ) : ℝ :=
  sSup ((fun u => u * v - psiTilde φ u) '' Set.Icc (0 : ℝ) 1)

noncomputable def psiTransform (φ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  sSup ((fun v => θ * v - psiStar φ v) '' Set.univ)

noncomputable def psiInv (φ : ℝ → ℝ) (u : ℝ) : ℝ :=
  sSup {θ ∈ Set.Icc (0 : ℝ) 1 | psiTransform φ θ ≤ u}

def ballIn {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x' ∈ X | dist x' x ≤ ε}

def boundaryNbhd {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ X | ∃ x' ∈ ballIn X ε x, f x * f x' ≤ 0}

def IsSupportedOn {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) : Prop :=
  μ (X ×ˢ ({(-1 : ℝ), 1} : Set ℝ))ᶜ = 0

noncomputable def robRisk {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  μ.real {p | ∃ x' ∈ ballIn X ε p.1, f x' * p.2 ≤ 0}

noncomputable def natRisk {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  μ.real {p | f p.1 * p.2 ≤ 0}

noncomputable def natRiskStar {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) : ℝ :=
  sInf {r : ℝ | ∃ f : EuclideanSpace ℝ (Fin d) → ℝ, Measurable f ∧ r = natRisk μ f}

noncomputable def bdyRisk {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  μ.real {p | p.1 ∈ boundaryNbhd X ε f ∧ 0 < f p.1 * p.2}

noncomputable def robRiskSign {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  μ.real {p | ∃ x' ∈ ballIn X ε p.1, sign0 (f x') ≠ p.2}

noncomputable def natRiskSign {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  μ.real {p | sign0 (f p.1) ≠ p.2}

noncomputable def bdyRiskSign {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  μ.real {p | p.1 ∈ boundaryNbhd X ε f ∧ sign0 (f p.1) = p.2}

noncomputable def phiRisk {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (φ : ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ p, φ (f p.1 * p.2) ∂μ

noncomputable def phiRiskStar {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (φ : ℝ → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
    Measurable f ∧ Integrable (fun p => φ (f p.1 * p.2)) μ ∧ r = phiRisk μ φ f}

noncomputable def supBdyPhi {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (φ : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun x' => φ (f x' * f x / lam)) '' ballIn X ε x)

noncomputable def condEta {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (((μ.restrict (Set.univ ×ˢ ({(1 : ℝ)} : Set ℝ))).map Prod.fst).rnDeriv
    (μ.map Prod.fst) x).toReal

noncomputable def expNegENN (t : ℝ≥0∞) : ℝ≥0∞ :=
  if t = ⊤ then 0 else ENNReal.ofReal (Real.exp (-t.toReal))

noncomputable def sqrtENN (t : ℝ≥0∞) : ℝ≥0∞ :=
  if t = ⊤ then ⊤ else ENNReal.ofReal (Real.sqrt t.toReal)

def ConvexENN (g : ℝ → ℝ≥0∞) : Prop :=
  ∀ (x y : ℝ) (a b : ℝ≥0), a + b = 1 → g (a * x + b * y) ≤ a * g x + b * g y

noncomputable def prodEuclidMeasure (d : ℕ) (μ : Measure ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi (fun _ : Fin d => μ)).map (MeasurableEquiv.toLp 2 (Fin d → ℝ))

noncomputable def bdyMeasure {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (A : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  Filter.liminf (fun ε : ℝ => (ν (Metric.cthickening ε A) - ν A) / ENNReal.ofReal ε)
    (nhdsWithin 0 (Set.Ioi 0))

noncomputable def isoFunc {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ⨅ (A : Set (EuclideanSpace ℝ (Fin d))) (_ : MeasurableSet A) (_ : ν A = 1 / 2),
    bdyMeasure ν A

noncomputable def stdGauss : Measure ℝ :=
  ProbabilityTheory.gaussianReal 0 ⟨1 / (2 * Real.pi), by positivity⟩

noncomputable def vecLpNorm {d : ℕ} (p : ℝ) (v : Fin d → ℝ) : ℝ :=
  (∑ i : Fin d, |v i| ^ p) ^ (1 / p)

def linearEvalSet (d n : ℕ) (q a : ℝ) (xs : Fin n → Fin d → ℝ) : Set (Fin n → ℝ) :=
  {u | ∃ w : Fin d → ℝ, vecLpNorm q w ≤ a ∧ ∀ i : Fin n, u i = ∑ j : Fin d, w j * xs i j}

noncomputable def robRiskLinear {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (ε : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  μ.real {p | ∃ x' : EuclideanSpace ℝ (Fin d), dist x' p.1 ≤ ε ∧ p.2 * inner ℝ w x' ≤ 0}

/-! ### Claim 1: Lemma 2.1 -/
def claim_1 : Prop :=
  ∀ (φ : ℝ → ℝ), (∀ α, 0 ≤ φ α) → IsClassCalibrated φ →
    MonotoneOn (psiTransform φ) (Set.Icc (0 : ℝ) 1) ∧
    ContinuousOn (psiTransform φ) (Set.Icc (0 : ℝ) 1) ∧
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (psiTransform φ) ∧
    psiTransform φ 0 = 0

/-! ### Claim 2: Theorem 3.1 (as printed) -/
def claim_2 : Prop :=
  ∀ (d : ℕ) (X : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ),
    0 < d → 0 ≤ ε →
    ∀ (φ : ℝ → ℝ), (∀ α, 0 ≤ φ α) → 1 ≤ φ 0 → IsClassCalibrated φ →
    ∀ (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)),
      IsProbabilityMeasure μ → IsSupportedOn X μ →
    ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), Measurable f →
      MeasurableSet (boundaryNbhd X ε f) →
      Integrable (fun p => φ (f p.1 * p.2)) μ →
    ∀ (lam : ℝ), 0 < lam →
      (∀ x ∈ X, BddAbove ((fun x' => φ (f x' * f x / lam)) '' ballIn X ε x)) →
      Integrable (fun p => supBdyPhi X ε φ f lam p.1) μ →
      robRisk X ε μ f - natRiskStar μ ≤
        psiInv φ (phiRisk μ φ f - phiRiskStar μ φ) + bdyRisk X ε μ f ∧
      psiInv φ (phiRisk μ φ f - phiRiskStar μ φ) + bdyRisk X ε μ f ≤
        psiInv φ (phiRisk μ φ f - phiRiskStar μ φ) +
          ∫ p, supBdyPhi X ε φ f lam p.1 ∂μ

/-! ### Claim 3: Theorem 3.1 (intended) -/
def claim_3 : Prop :=
  ∀ (d : ℕ) (X : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ),
    0 < d → 0 ≤ ε →
    ∀ (φ : ℝ → ℝ), (∀ α, 0 ≤ φ α) → 1 ≤ φ 0 → Antitone φ → IsClassCalibrated φ →
    ∀ (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)),
      IsProbabilityMeasure μ → IsSupportedOn X μ →
    ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), Measurable f →
      MeasurableSet (boundaryNbhd X ε f) →
      Integrable (fun p => φ (f p.1 * p.2)) μ →
    ∀ (lam : ℝ), 0 < lam →
      (∀ x ∈ X, BddAbove ((fun x' => φ (f x' * f x / lam)) '' ballIn X ε x)) →
      Integrable (fun p => supBdyPhi X ε φ f lam p.1) μ →
      robRiskSign X ε μ f - natRiskStar μ ≤
        psiInv φ (phiRisk μ φ f - phiRiskStar μ φ) + bdyRiskSign X ε μ f ∧
      psiInv φ (phiRisk μ φ f - phiRiskStar μ φ) + bdyRiskSign X ε μ f ≤
        psiInv φ (phiRisk μ φ f - phiRiskStar μ φ) +
          ∫ p, supBdyPhi X ε φ f lam p.1 ∂μ

/-! ### Claim 4: Theorem 3.2 (as printed) -/
def claim_4 : Prop :=
  ∀ (d : ℕ) (X : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ),
    0 < d → (∃ x₁ ∈ X, ∃ x₂ ∈ X, x₁ ≠ x₂) → 0 ≤ ε →
    ∀ (φ : ℝ → ℝ), (∀ α, 0 ≤ φ α) → IsClassCalibrated φ →
      Tendsto φ atTop (nhds 0) →
    ∀ (ξ θ : ℝ), 0 < ξ → θ ∈ Set.Icc (0 : ℝ) 1 →
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
      (f : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ),
      IsProbabilityMeasure μ ∧ IsSupportedOn X μ ∧ Measurable f ∧ 0 < lam ∧
      Integrable (fun p => φ (f p.1 * p.2)) μ ∧
      (∀ x ∈ X, BddAbove ((fun x' => φ (f x' * f x / lam)) '' ballIn X ε x)) ∧
      Integrable (fun p => supBdyPhi X ε φ f lam p.1) μ ∧
      robRisk X ε μ f - natRiskStar μ = θ ∧
      psiTransform φ (θ - ∫ p, supBdyPhi X ε φ f lam p.1 ∂μ) ≤
        phiRisk μ φ f - phiRiskStar μ φ ∧
      phiRisk μ φ f - phiRiskStar μ φ ≤
        psiTransform φ (θ - ∫ p, supBdyPhi X ε φ f lam p.1 ∂μ) + ξ

/-! ### Claim 5: Theorem 3.2 (intended) -/
def claim_5 : Prop :=
  ∀ (d : ℕ) (X : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ),
    0 < d → (∃ x₁ ∈ X, ∃ x₂ ∈ X, x₁ ≠ x₂) → 0 ≤ ε →
    ∀ (φ : ℝ → ℝ), (∀ α, 0 ≤ φ α) → IsClassCalibrated φ →
      ContinuousAt φ 0 → Tendsto φ atTop (nhds 0) →
    ∀ (ξ θ : ℝ), 0 < ξ → θ ∈ Set.Ioc (0 : ℝ) 1 →
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
      (f : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ),
      IsProbabilityMeasure μ ∧ IsSupportedOn X μ ∧ Measurable f ∧ 0 < lam ∧
      Integrable (fun p => φ (f p.1 * p.2)) μ ∧
      (∀ x ∈ X, BddAbove ((fun x' => φ (f x' * f x / lam)) '' ballIn X ε x)) ∧
      Integrable (fun p => supBdyPhi X ε φ f lam p.1) μ ∧
      robRisk X ε μ f - natRiskStar μ = θ ∧
      psiTransform φ (θ - ∫ p, supBdyPhi X ε φ f lam p.1 ∂μ) ≤
        phiRisk μ φ f - phiRiskStar μ φ ∧
      phiRisk μ φ f - phiRiskStar μ φ ≤
        psiTransform φ (θ - ∫ p, supBdyPhi X ε φ f lam p.1 ∂μ) + ξ

/-! ### Claim 6: Theorem C.1 -/
def claim_6 : Prop :=
  ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧
    (∀ (M : ℝ → ℝ≥0∞) (μ : Measure ℝ),
      Measurable M → (∀ x, M (-x) = M x) → M 0 = 0 →
      ConvexENN M → ConvexENN (fun x => sqrtENN (M x)) →
      μ = volume.withDensity (fun x => expNegENN (M x)) →
      IsProbabilityMeasure μ →
      ∀ (d : ℕ), 0 < d →
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), Measurable f →
        prodEuclidMeasure d μ {x | sign0 (f x) = 1} = 1 / 2 →
        c ≤ Filter.liminf
          (fun ε : ℝ => prodEuclidMeasure d μ (boundaryNbhd Set.univ ε f) / ENNReal.ofReal ε)
          (nhdsWithin 0 (Set.Ioi 0))) ∧
    (∀ (d : ℕ) (hd : 0 < d),
      Filter.liminf
        (fun ε : ℝ => prodEuclidMeasure d stdGauss
          (boundaryNbhd Set.univ ε (fun x => x ⟨0, hd⟩)) / ENNReal.ofReal ε)
        (nhdsWithin 0 (Set.Ioi 0)) = c)

/-! ### Claim 7: Lemma C.2 -/
def claim_7 : Prop :=
  ∀ (M : ℝ → ℝ≥0∞) (μ : Measure ℝ),
    Measurable M → (∀ x, M (-x) = M x) → M 0 = 0 →
    ConvexENN M → ConvexENN (fun x => sqrtENN (M x)) →
    μ = volume.withDensity (fun x => expNegENN (M x)) →
    IsProbabilityMeasure μ →
    ∀ (d : ℕ) (hd : 0 < d),
      isoFunc (prodEuclidMeasure d stdGauss) ≤ isoFunc (prodEuclidMeasure d μ) ∧
      bdyMeasure (prodEuclidMeasure d μ) {x : EuclideanSpace ℝ (Fin d) | 0 ≤ x ⟨0, hd⟩} =
        isoFunc (prodEuclidMeasure d μ)

/-! ### Claim 8: Lemma C.4 (as printed) -/
def claim_8 : Prop :=
  ∀ (d n : ℕ) (p q a b γ : ℝ) (hγ : 0 < γ),
    0 < d → 0 < n → 2 ≤ p → 1 / p + 1 / q = 1 → 0 < a → 0 < b →
    ∀ (xs : Fin n → Fin d → ℝ), (∀ i, vecLpNorm p (xs i) ≤ b) →
      Metric.coveringNumber ⟨γ, le_of_lt hγ⟩ (linearEvalSet d n q a xs) ≠ ⊤ ∧
      Real.logb 2
        ((Metric.coveringNumber ⟨γ, le_of_lt hγ⟩ (linearEvalSet d n q a xs)).toNat : ℝ) ≤
        36 * (p - 1) * (a ^ 2 * b ^ 2 / γ ^ 2) *
          Real.logb 2 (2 * (⌈4 * a * b / γ + 2⌉ : ℝ) + 1)

/-! ### Claim 9: Theorem C.5 (as printed) -/
def claim_9 : Prop :=
  ∃ C : ℝ,
    ∀ (d n : ℕ) (b ε δ : ℝ),
      0 < d → 0 < n → 0 < b → 0 ≤ ε → 0 < δ → δ < 1 →
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)),
        IsProbabilityMeasure μ →
        μ ({p | ‖p.1‖ ≤ b ∧ (p.2 = 1 ∨ p.2 = -1)}ᶜ) = 0 →
        1 - δ ≤ (Measure.pi (fun _ : Fin n => μ)).real
          {S : Fin n → EuclideanSpace ℝ (Fin d) × ℝ |
            ∀ (γ : ℝ), 0 < γ →
            ∀ (w : EuclideanSpace ℝ (Fin d)), ‖w‖ = 1 →
              robRiskLinear μ ε w ≤
                (1 / (n : ℝ)) *
                  (∑ i : Fin n,
                    if ∃ x' : EuclideanSpace ℝ (Fin d),
                      dist x' (S i).1 ≤ ε ∧ (S i).2 * inner ℝ w x' ≤ 2 * γ
                    then (1 : ℝ) else 0) +
                Real.sqrt ((C / (n : ℝ)) *
                  ((b ^ 2 / γ ^ 2) * Real.log (n : ℝ) + Real.log (1 / δ)))}

/-! ### Claim 10: Lemma C.6 -/
def claim_10 : Prop :=
  ∀ (d : ℕ) (X : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ),
    0 < d → 0 ≤ ε →
    ∀ (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)),
      IsProbabilityMeasure μ → IsSupportedOn X μ →
    ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), Measurable f →
      MeasurableSet (boundaryNbhd X ε f) →
      robRisk X ε μ f - natRiskStar μ =
        (∫ p, (if sign0 (f p.1) ≠ sign0 (2 * condEta μ p.1 - 1) ∧
                  p.1 ∉ boundaryNbhd X ε f
               then |2 * condEta μ p.1 - 1| else 0) ∂μ) +
        μ.real {p | p.1 ∈ boundaryNbhd X ε f ∧ sign0 (2 * condEta μ p.1 - 1) = p.2}

theorem condPhiRisk_nonneg {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) {η : ℝ}
    (hη : η ∈ Set.Icc (0 : ℝ) 1) (α : ℝ) : 0 ≤ condPhiRisk φ η α := by
  unfold condPhiRisk
  have h1 : 0 ≤ η * φ α := mul_nonneg hη.1 (hφ α)
  have h2 : 0 ≤ (1 - η) * φ (-α) := mul_nonneg (sub_nonneg.mpr hη.2) (hφ (-α))
  linarith

theorem condPhiRisk_symm (φ : ℝ → ℝ) (η α : ℝ) :
    condPhiRisk φ (1 - η) α = condPhiRisk φ η (-α) := by
  unfold condPhiRisk; ring

theorem optCondRisk_bddBelow {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) {η : ℝ}
    (hη : η ∈ Set.Icc (0 : ℝ) 1) : BddBelow (Set.range (condPhiRisk φ η)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨α, rfl⟩
  exact condPhiRisk_nonneg hφ hη α

theorem optCondRisk_le {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) {η : ℝ}
    (hη : η ∈ Set.Icc (0 : ℝ) 1) (α : ℝ) : optCondRisk φ η ≤ condPhiRisk φ η α :=
  csInf_le (optCondRisk_bddBelow hφ hη) ⟨α, rfl⟩

theorem optCondRisk_nonneg {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) {η : ℝ}
    (hη : η ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ optCondRisk φ η :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨α, rfl⟩; exact condPhiRisk_nonneg hφ hη α)

theorem optCondRisk_symm (φ : ℝ → ℝ) (η : ℝ) :
    optCondRisk φ (1 - η) = optCondRisk φ η := by
  unfold optCondRisk
  congr 1
  ext r
  constructor
  · rintro ⟨α, rfl⟩; exact ⟨-α, (condPhiRisk_symm φ η α).symm⟩
  · rintro ⟨α, rfl⟩; exact ⟨-α, by rw [condPhiRisk_symm, neg_neg]⟩

theorem optCondRiskMinus_bddBelow {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) {η : ℝ}
    (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    BddBelow (condPhiRisk φ η '' {α : ℝ | α * (2 * η - 1) ≤ 0}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨α, _, rfl⟩
  exact condPhiRisk_nonneg hφ hη α

theorem optCondRiskMinus_nonempty (φ : ℝ → ℝ) (η : ℝ) :
    (condPhiRisk φ η '' {α : ℝ | α * (2 * η - 1) ≤ 0}).Nonempty :=
  ⟨condPhiRisk φ η 0, 0, by simp, rfl⟩

theorem optCondRiskMinus_le {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) {η : ℝ}
    (hη : η ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : α * (2 * η - 1) ≤ 0) :
    optCondRiskMinus φ η ≤ condPhiRisk φ η α :=
  csInf_le (optCondRiskMinus_bddBelow hφ hη) ⟨α, hα, rfl⟩

theorem optCondRisk_le_optCondRiskMinus {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) {η : ℝ}
    (hη : η ∈ Set.Icc (0 : ℝ) 1) : optCondRisk φ η ≤ optCondRiskMinus φ η :=
  csInf_le_csInf (optCondRisk_bddBelow hφ hη) (optCondRiskMinus_nonempty φ η)
    (by rintro _ ⟨α, _, rfl⟩; exact ⟨α, rfl⟩)

theorem optCondRiskMinus_symm (φ : ℝ → ℝ) (η : ℝ) :
    optCondRiskMinus φ (1 - η) = optCondRiskMinus φ η := by
  unfold optCondRiskMinus
  congr 1
  ext r
  constructor
  · rintro ⟨α, hα, rfl⟩
    refine ⟨-α, ?_, (condPhiRisk_symm φ η α).symm⟩
    change (-α) * (2 * η - 1) ≤ 0
    change α * (2 * (1 - η) - 1) ≤ 0 at hα
    have : (-α) * (2 * η - 1) = α * (2 * (1 - η) - 1) := by ring
    linarith
  · rintro ⟨α, hα, rfl⟩
    refine ⟨-α, ?_, by rw [condPhiRisk_symm, neg_neg]⟩
    change (-α) * (2 * (1 - η) - 1) ≤ 0
    change α * (2 * η - 1) ≤ 0 at hα
    have : (-α) * (2 * (1 - η) - 1) = α * (2 * η - 1) := by ring
    linarith

theorem optCondRiskMinus_half (φ : ℝ → ℝ) :
    optCondRiskMinus φ (1 / 2) = optCondRisk φ (1 / 2) := by
  unfold optCondRiskMinus optCondRisk
  congr 1
  ext r
  constructor
  · rintro ⟨α, _, rfl⟩; exact ⟨α, rfl⟩
  · rintro ⟨α, rfl⟩; exact ⟨α, by norm_num, rfl⟩

theorem psiTilde_zero (φ : ℝ → ℝ) : psiTilde φ 0 = 0 := by
  unfold psiTilde
  have : (1 + (0 : ℝ)) / 2 = 1 / 2 := by norm_num
  rw [this, optCondRiskMinus_half, sub_self]

theorem psiTilde_nonneg {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ psiTilde φ θ := by
  unfold psiTilde
  have hη : (1 + θ) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  linarith [optCondRisk_le_optCondRiskMinus hφ hη]

theorem psiStar_bddAbove {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) (v : ℝ) :
    BddAbove ((fun u => u * v - psiTilde φ u) '' Set.Icc (0 : ℝ) 1) := by
  refine ⟨max 0 v, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hpt := psiTilde_nonneg hφ hu
  have huv : u * v ≤ max 0 v := by
    by_cases hv : 0 ≤ v
    · rw [max_eq_right hv]; nlinarith [hu.1, hu.2]
    · push Not at hv; rw [max_eq_left hv.le]; nlinarith [hu.1]
  linarith

theorem psiStar_ge {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (v : ℝ) : u * v - psiTilde φ u ≤ psiStar φ v :=
  le_csSup (psiStar_bddAbove hφ v) ⟨u, hu, rfl⟩

theorem psiStar_nonneg {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) (v : ℝ) : 0 ≤ psiStar φ v := by
  have h := psiStar_ge hφ (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num) v
  rw [zero_mul, psiTilde_zero, sub_zero] at h
  exact h

theorem psiStar_zero {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) : psiStar φ 0 = 0 := by
  apply le_antisymm
  · refine csSup_le ⟨0, 0, by norm_num, by simp [psiTilde_zero]⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    have := psiTilde_nonneg hφ hu
    linarith
  · exact psiStar_nonneg hφ 0

theorem psiTransform_bddAbove {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    BddAbove ((fun v => θ * v - psiStar φ v) '' Set.univ) := by
  refine ⟨psiTilde φ θ, ?_⟩
  rintro _ ⟨v, _, rfl⟩
  linarith [psiStar_ge hφ hθ v]

theorem psiTransform_le_psiTilde {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : psiTransform φ θ ≤ psiTilde φ θ :=
  csSup_le ⟨θ * 0 - psiStar φ 0, 0, Set.mem_univ _, rfl⟩ (by
    rintro _ ⟨v, _, rfl⟩; linarith [psiStar_ge hφ hθ v])

theorem psiTransform_ge {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (v : ℝ) : θ * v - psiStar φ v ≤ psiTransform φ θ :=
  le_csSup (psiTransform_bddAbove hφ hθ) ⟨v, Set.mem_univ v, rfl⟩

theorem psiTransform_nonneg {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ psiTransform φ θ := by
  have h := psiTransform_ge hφ hθ 0
  rw [mul_zero, psiStar_zero hφ, sub_zero] at h
  exact h

theorem psiTransform_zero {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) : psiTransform φ 0 = 0 :=
  le_antisymm
    ((psiTransform_le_psiTilde hφ (by norm_num)).trans (psiTilde_zero φ).le)
    (psiTransform_nonneg hφ (by norm_num))

theorem psiTransform_monotoneOn {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) :
    MonotoneOn (psiTransform φ) (Set.Icc (0 : ℝ) 1) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hle
  refine csSup_le ⟨θ₁ * 0 - psiStar φ 0, 0, Set.mem_univ _, rfl⟩ ?_
  rintro _ ⟨v, _, rfl⟩
  by_cases hv : 0 ≤ v
  · exact (sub_le_sub_right (mul_le_mul_of_nonneg_right hle hv) _).trans
      (psiTransform_ge hφ hθ₂ v)
  · push Not at hv
    have h1 : θ₁ * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ₁.1 hv.le
    have h2 : 0 ≤ psiStar φ v := psiStar_nonneg hφ v
    linarith [psiTransform_nonneg hφ hθ₂]

theorem psiTransform_convexOn {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (psiTransform φ) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxy : a • x + b • y ∈ Set.Icc (0 : ℝ) 1 := convex_Icc 0 1 hx hy ha hb hab
  refine csSup_le ⟨(a * x + b * y) * 0 - psiStar φ 0, 0, Set.mem_univ _, by simp⟩ ?_
  rintro _ ⟨v, _, rfl⟩
  have hx' := psiTransform_ge hφ hx v
  have hy' := psiTransform_ge hφ hy v
  have hlin : (a • x + b • y) * v - psiStar φ v =
      a * (x * v - psiStar φ v) + b * (y * v - psiStar φ v) := by
    simp only [smul_eq_mul]
    calc (a * x + b * y) * v - psiStar φ v
        = (a * x + b * y) * v - (a + b) * psiStar φ v := by rw [hab, one_mul]
      _ = a * (x * v - psiStar φ v) + b * (y * v - psiStar φ v) := by ring
  dsimp only
  rw [hlin]
  simp only [smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)

theorem optCondRisk_concaveOn {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (optCondRisk φ) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxy : a • x + b • y ∈ Set.Icc (0 : ℝ) 1 := convex_Icc 0 1 hx hy ha hb hab
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨α, rfl⟩
  have hx' := optCondRisk_le hφ hx α
  have hy' := optCondRisk_le hφ hy α
  have haff : condPhiRisk φ (a • x + b • y) α =
      a * condPhiRisk φ x α + b * condPhiRisk φ y α := by
    unfold condPhiRisk
    simp only [smul_eq_mul]
    have h1 : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by
      calc 1 - (a * x + b * y) = (a + b) - (a * x + b * y) := by rw [hab]
        _ = a * (1 - x) + b * (1 - y) := by ring
    rw [h1]; ring
  rw [haff]
  simp only [smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)

theorem optCondRisk_continuousAt_half {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) :
    ContinuousAt (optCondRisk φ) (1 / 2) := by
  have hcont_ioo : ContinuousOn (optCondRisk φ) (interior (Set.Icc (0 : ℝ) 1)) :=
    (optCondRisk_concaveOn hφ).continuousOn_interior
  rw [interior_Icc] at hcont_ioo
  exact hcont_ioo.continuousAt (Ioo_mem_nhds (by norm_num) (by norm_num))

theorem psiTilde_tendsto_zero {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) :
    Tendsto (psiTilde φ) (nhdsWithin 0 (Set.Ici 0)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hinf_lt : optCondRisk φ (1 / 2) < optCondRisk φ (1 / 2) + ε / 3 := by linarith
  obtain ⟨r, ⟨α₀, rfl⟩, hr⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hinf_lt
  let α : ℝ := -|α₀|
  have hα_le : α ≤ 0 := neg_nonpos.mpr (abs_nonneg α₀)
  have hα_val : condPhiRisk φ (1 / 2) α = condPhiRisk φ (1 / 2) α₀ := by
    dsimp [α]
    by_cases h0 : 0 ≤ α₀
    · rw [abs_of_nonneg h0]
      have hsym := condPhiRisk_symm φ (1 / 2) α₀
      have : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [this] at hsym
      exact hsym.symm
    · rw [abs_of_neg (lt_of_not_ge h0), neg_neg]
  have hC_cont : ContinuousAt (fun η => condPhiRisk φ η α) (1 / 2) := by
    unfold condPhiRisk
    fun_prop
  have hH_cont := optCondRisk_continuousAt_half hφ
  rw [Metric.continuousAt_iff] at hC_cont hH_cont
  obtain ⟨δ₁, hδ₁, hC_close⟩ := hC_cont (ε / 3) (by linarith)
  obtain ⟨δ₂, hδ₂, hH_close⟩ := hH_cont (ε / 3) (by linarith)
  refine ⟨min (min (2 * δ₁) (2 * δ₂)) 1, by positivity, ?_⟩
  intro θ hθ0 hdist
  have hθ_ge : 0 ≤ θ := hθ0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hθ_ge] at hdist
  have hθ_le1 : θ ≤ 1 := le_of_lt (lt_of_lt_of_le hdist (min_le_right _ _))
  have hθ_icc : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ_ge, hθ_le1⟩
  have hη_dist : dist ((1 + θ) / 2) (1 / 2) = θ / 2 := by
    rw [Real.dist_eq]
    have : (1 + θ) / 2 - 1 / 2 = θ / 2 := by ring
    rw [this, abs_of_nonneg (by linarith)]
  have hη_d1 : dist ((1 + θ) / 2) (1 / 2) < δ₁ := by
    rw [hη_dist]
    have := lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have hη_d2 : dist ((1 + θ) / 2) (1 / 2) < δ₂ := by
    rw [hη_dist]
    have := lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hC_est := hC_close hη_d1
  have hH_est := hH_close hη_d2
  rw [Real.dist_eq] at hC_est hH_est
  have hη_icc : (1 + θ) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hα_feas : α * (2 * ((1 + θ) / 2) - 1) ≤ 0 := by
    have : 2 * ((1 + θ) / 2) - 1 = θ := by ring
    rw [this]
    exact mul_nonpos_of_nonpos_of_nonneg hα_le hθ_ge
  have hHm_le : optCondRiskMinus φ ((1 + θ) / 2) ≤ condPhiRisk φ ((1 + θ) / 2) α :=
    optCondRiskMinus_le hφ hη_icc hα_feas
  have hpt_nonneg : 0 ≤ psiTilde φ θ := psiTilde_nonneg hφ hθ_icc
  have hpt_lt : psiTilde φ θ < ε := by
    unfold psiTilde
    have hc1 : condPhiRisk φ ((1 + θ) / 2) α - condPhiRisk φ (1 / 2) α < ε / 3 :=
      (abs_lt.mp hC_est).2
    have hh1 : optCondRisk φ (1 / 2) - optCondRisk φ ((1 + θ) / 2) < ε / 3 := by
      linarith [(abs_lt.mp hH_est).1]
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hpt_nonneg]
  exact hpt_lt

theorem psiTransform_continuousWithinAt_zero {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) :
    ContinuousWithinAt (psiTransform φ) (Set.Ici 0) 0 := by
  rw [ContinuousWithinAt, psiTransform_zero hφ]
  have h_tend := psiTilde_tendsto_zero hφ
  rw [Metric.tendsto_nhdsWithin_nhds] at h_tend ⊢
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := h_tend ε hε
  refine ⟨min δ 1, by positivity, ?_⟩
  intro θ hθ0 hdist
  have hθ_ge : 0 ≤ θ := hθ0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hθ_ge] at hdist
  have hθ_icc : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ_ge, (hdist.trans_le (min_le_right _ _)).le⟩
  have hdist_δ : dist θ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hθ_ge]
    exact hdist.trans_le (min_le_left _ _)
  have hpt := hclose hθ0 hdist_δ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (psiTilde_nonneg hφ hθ_icc)] at hpt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (psiTransform_nonneg hφ hθ_icc)]
  exact (psiTransform_le_psiTilde hφ hθ_icc).trans_lt hpt

theorem psiTransform_continuousWithinAt_one {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) :
    ContinuousWithinAt (psiTransform φ) (Set.Iic 1) 1 := by
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hlt : psiTransform φ 1 - ε / 2 < psiTransform φ 1 := by linarith
  have hne : ((fun v => (1 : ℝ) * v - psiStar φ v) '' Set.univ).Nonempty :=
    ⟨1 * 0 - psiStar φ 0, 0, Set.mem_univ _, rfl⟩
  obtain ⟨r, ⟨v, _, rfl⟩, hv⟩ := exists_lt_of_lt_csSup hne hlt
  have hlin_cont : ContinuousAt (fun θ : ℝ => θ * v - psiStar φ v) 1 := by fun_prop
  rw [Metric.continuousAt_iff] at hlin_cont
  obtain ⟨δ, hδ, hclose⟩ := hlin_cont (ε / 2) (by linarith)
  refine ⟨min δ 1, by positivity, ?_⟩
  intro θ hθ1 hdist
  have hθ_le : θ ≤ 1 := hθ1
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hθ_le)] at hdist
  have hθ_ge : 0 ≤ θ := by linarith [hdist.trans_le (min_le_right _ _)]
  have hθ_icc : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ_ge, hθ_le⟩
  have hdist_δ : dist θ 1 < δ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hθ_le)]
    exact hdist.trans_le (min_le_left _ _)
  have hc := hclose hdist_δ
  rw [Real.dist_eq] at hc
  have hlow : psiTransform φ 1 - ε < psiTransform φ θ := by
    have h1 : (1 : ℝ) * v - psiStar φ v - (θ * v - psiStar φ v) < ε / 2 := by
      linarith [(abs_lt.mp hc).1]
    have h2 : θ * v - psiStar φ v ≤ psiTransform φ θ := psiTransform_ge hφ hθ_icc v
    linarith
  have hhi : psiTransform φ θ ≤ psiTransform φ 1 :=
    psiTransform_monotoneOn hφ hθ_icc (by norm_num) hθ_le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem psiTransform_continuousOn {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) :
    ContinuousOn (psiTransform φ) (Set.Icc (0 : ℝ) 1) :=
  (psiTransform_convexOn hφ).continuousOn_Icc
    (psiTransform_continuousWithinAt_zero hφ)
    (psiTransform_continuousWithinAt_one hφ)

theorem prove_claim_1 : claim_1 := by
  intro φ hφ _
  exact ⟨psiTransform_monotoneOn hφ, psiTransform_continuousOn hφ,
    psiTransform_convexOn hφ, psiTransform_zero hφ⟩
noncomputable def phiC2 (α : ℝ) : ℝ :=
  if 1 ≤ α then 0
  else if 0 ≤ α then 1 - α
  else if -1 ≤ α then 1 + α / 2
  else 1 / 2

theorem phiC2_nonneg (α : ℝ) : 0 ≤ phiC2 α := by
  unfold phiC2; split_ifs <;> linarith

theorem phiC2_zero : phiC2 0 = 1 := by
  unfold phiC2; norm_num

theorem phiC2_cond_ge_pos {η α : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) (hα : 0 ≤ α) :
    (1 - η) / 2 ≤ condPhiRisk phiC2 η α := by
  unfold condPhiRisk phiC2
  by_cases h1 : 1 ≤ α
  · have hn1 : ¬ (1 ≤ -α) := by linarith
    have hn0 : ¬ (0 ≤ -α) := by linarith
    by_cases hm1 : -1 ≤ -α
    · have ha1 : α = 1 := by linarith
      subst ha1; norm_num; linarith
    · simp only [if_pos h1, if_neg hn1, if_neg hn0, if_neg hm1]; linarith
  · push Not at h1
    have hn1 : ¬ (1 ≤ -α) := by linarith
    by_cases h0 : α = 0
    · subst h0; norm_num; linarith [hη.1]
    · have hαpos : 0 < α := lt_of_le_of_ne hα (Ne.symm h0)
      have hn0 : ¬ (0 ≤ -α) := by linarith
      have hm1 : -1 ≤ -α := by linarith
      simp only [if_neg (not_le_of_gt h1), if_pos hα, if_neg hn1, if_neg hn0, if_pos hm1]
      nlinarith [hη.1, hη.2]

theorem phiC2_cond_ge_neg {η α : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) (hα : α ≤ 0) :
    η / 2 ≤ condPhiRisk phiC2 η α := by
  have h := phiC2_cond_ge_pos (η := 1 - η) (α := -α) ⟨by linarith [hη.2], by linarith [hη.1]⟩ (by linarith)
  rw [condPhiRisk_symm, neg_neg] at h
  linarith

theorem phiC2_calibrated : IsClassCalibrated phiC2 := by
  intro η hη hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hH : optCondRisk phiC2 η ≤ η / 2 := by
      have hle := optCondRisk_le phiC2_nonneg hη (-1)
      have hval : condPhiRisk phiC2 η (-1) = η / 2 := by unfold condPhiRisk phiC2; norm_num; ring
      linarith
    have hHm : (1 - η) / 2 ≤ optCondRiskMinus phiC2 η := by
      refine le_csInf (optCondRiskMinus_nonempty phiC2 η) ?_
      rintro _ ⟨α, hα, rfl⟩
      change α * (2 * η - 1) ≤ 0 at hα
      have hα0 : 0 ≤ α := by nlinarith
      exact phiC2_cond_ge_pos hη hα0
    linarith
  · have hH : optCondRisk phiC2 η ≤ (1 - η) / 2 := by
      have hle := optCondRisk_le phiC2_nonneg hη 1
      have hval : condPhiRisk phiC2 η 1 = (1 - η) / 2 := by unfold condPhiRisk phiC2; norm_num; ring
      linarith
    have hHm : η / 2 ≤ optCondRiskMinus phiC2 η := by
      refine le_csInf (optCondRiskMinus_nonempty phiC2 η) ?_
      rintro _ ⟨α, hα, rfl⟩
      change α * (2 * η - 1) ≤ 0 at hα
      have hα0 : α ≤ 0 := by nlinarith
      exact phiC2_cond_ge_neg hη hα0
    linarith

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  let μ : Measure (EuclideanSpace ℝ (Fin 1) × ℝ) := Measure.dirac (0, (1 : ℝ))
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => if x = 0 then 1 else -1
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have := congrFun (congrArg WithLp.ofLp h0) (0 : Fin 1)
    simp [e₀] at this
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hprob : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  have hsupp : IsSupportedOn (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) μ := by
    unfold IsSupportedOn
    have hm : MeasurableSet ((Set.univ ×ˢ ({(-1 : ℝ), 1} : Set ℝ))ᶜ :
        Set (EuclideanSpace ℝ (Fin 1) × ℝ)) :=
      (MeasurableSet.univ.prod (MeasurableSet.insert (measurableSet_singleton 1) (-1))).compl
    rw [Measure.dirac_apply' _ hm]
    simp
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
  have hbdy_eq : boundaryNbhd (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) 1 f =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    ext x
    simp only [boundaryNbhd, ballIn, Set.mem_setOf_eq, Set.mem_univ, true_and, Metric.mem_closedBall]
    constructor
    · rintro ⟨x', hd, hmul⟩
      by_cases hx0 : x = 0
      · subst hx0; simp
      · have hx'0 : x' = 0 := by
          by_contra hne
          dsimp [f] at hmul
          rw [ite_eq_right_iff.mpr (fun h => absurd h hx0),
              ite_eq_right_iff.mpr (fun h => absurd h hne)] at hmul
          norm_num at hmul
        subst hx'0
        rwa [dist_comm] at hd
    · intro hd
      by_cases hx0 : x = 0
      · subst hx0
        refine ⟨e₀, ?_, ?_⟩
        · rw [dist_zero_right, he₀_norm]
        · dsimp [f]
          rw [if_pos rfl, ite_eq_right_iff.mpr (fun h => absurd h he₀_ne)]
          norm_num
      · refine ⟨0, ?_, ?_⟩
        · rwa [dist_comm]
        · dsimp [f]
          rw [ite_eq_right_iff.mpr (fun h => absurd h hx0), if_pos rfl]
          norm_num
  have hbdy_meas : MeasurableSet (boundaryNbhd (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) 1 f) := by
    rw [hbdy_eq]; exact Metric.isClosed_closedBall.measurableSet
  have hint1 : Integrable (fun p : EuclideanSpace ℝ (Fin 1) × ℝ => phiC2 (f p.1 * p.2)) μ :=
    integrable_dirac (by norm_num)
  have hbdd : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))),
      BddAbove ((fun x' => phiC2 (f x' * f x / 1)) '' ballIn Set.univ 1 x) := by
    intro x _
    refine ⟨1, ?_⟩
    rintro _ ⟨x', _, rfl⟩
    dsimp only; unfold phiC2; split_ifs <;> linarith
  have hint2 : Integrable (fun p : EuclideanSpace ℝ (Fin 1) × ℝ =>
      supBdyPhi Set.univ 1 phiC2 f 1 p.1) μ :=
    integrable_dirac (by norm_num)
  have hspec := h 1 Set.univ 1 (by norm_num) (by norm_num) phiC2 phiC2_nonneg
    (by rw [phiC2_zero]) phiC2_calibrated μ hprob hsupp f hf_meas hbdy_meas hint1
    1 (by norm_num) hbdd hint2
  have hbdy_val : bdyRisk Set.univ 1 μ f = 1 := by
    unfold bdyRisk
    have hmem : ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ)) ∈
        {p : EuclideanSpace ℝ (Fin 1) × ℝ | p.1 ∈ boundaryNbhd Set.univ 1 f ∧ 0 < f p.1 * p.2} := by
      refine ⟨?_, ?_⟩
      · rw [hbdy_eq]; simp
      · dsimp [f]; norm_num
    have hμ1 : μ {p | p.1 ∈ boundaryNbhd Set.univ 1 f ∧ 0 < f p.1 * p.2} = 1 :=
      Measure.dirac_apply_of_mem hmem
    rw [Measure.real, hμ1]; norm_num
  have hsup0 : supBdyPhi Set.univ 1 phiC2 f 1 0 = 1 / 2 := by
    unfold supBdyPhi
    apply le_antisymm
    · refine csSup_le ⟨phiC2 (f 0 * f 0 / 1), 0, by simp [ballIn], rfl⟩ ?_
      rintro _ ⟨x', _, rfl⟩
      dsimp [f]
      by_cases hx' : x' = 0
      · subst hx'; unfold phiC2; norm_num
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hx'), if_pos rfl]
        unfold phiC2; norm_num
    · refine le_csSup (hbdd 0 (Set.mem_univ 0)) ?_
      refine ⟨e₀, ?_, ?_⟩
      · simp [ballIn, he₀_norm]
      · dsimp [f]
        rw [ite_eq_right_iff.mpr (fun h => absurd h he₀_ne), if_pos rfl]
        unfold phiC2; norm_num
  have hint_val : ∫ p, supBdyPhi Set.univ 1 phiC2 f 1 p.1 ∂μ = 1 / 2 := by
    rw [integral_dirac]
    exact hsup0
  linarith [hspec.2, hbdy_val, hint_val]
noncomputable def phiC4 (α : ℝ) : ℝ :=
  if 0 < α then 0 else if α = 0 then 1 / 2 else 1

theorem phiC4_nonneg (α : ℝ) : 0 ≤ phiC4 α := by
  unfold phiC4; split_ifs <;> norm_num

theorem phiC4_le_one (α : ℝ) : phiC4 α ≤ 1 := by
  unfold phiC4; split_ifs <;> norm_num

theorem phiC4_tendsto_zero : Tendsto phiC4 atTop (nhds 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  unfold phiC4
  simp [hx]

theorem phiC4_cond_val (η α : ℝ) :
    condPhiRisk phiC4 η α =
      if 0 < α then 1 - η else if α = 0 then 1 / 2 else η := by
  unfold condPhiRisk phiC4
  by_cases hpos : 0 < α
  · have hneg1 : ¬ (0 < -α) := by linarith
    have hneg2 : -α ≠ 0 := by linarith
    simp [hpos, hneg1, hneg2]
  · by_cases hzero : α = 0
    · subst hzero; norm_num; ring
    · have hneg1 : 0 < -α := by
        have : α < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hzero
        linarith
      simp [hpos, hzero, hneg1]

theorem phiC4_optCondRisk {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    optCondRisk phiC4 η = min η (1 - η) := by
  apply le_antisymm
  · apply le_min
    · have h := optCondRisk_le phiC4_nonneg hη (-1)
      rw [phiC4_cond_val] at h; norm_num at h; exact h
    · have h := optCondRisk_le phiC4_nonneg hη 1
      rw [phiC4_cond_val] at h; norm_num at h; exact h
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨α, rfl⟩
    rw [phiC4_cond_val]
    split_ifs
    · exact min_le_right _ _
    · have : min η (1 - η) ≤ 1 / 2 := by
        by_cases h : η ≤ 1 / 2
        · exact (min_le_left _ _).trans h
        · exact (min_le_right _ _).trans (by linarith)
      exact this
    · exact min_le_left _ _

theorem phiC4_optCondRiskMinus {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) (hne : η ≠ 1 / 2) :
    optCondRiskMinus phiC4 η = 1 / 2 := by
  apply le_antisymm
  · have h := optCondRiskMinus_le phiC4_nonneg hη (α := 0) (by simp)
    rw [phiC4_cond_val] at h; norm_num at h; exact h
  · refine le_csInf (optCondRiskMinus_nonempty phiC4 η) ?_
    rintro _ ⟨α, hα, rfl⟩
    rw [phiC4_cond_val]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · change α * (2 * η - 1) ≤ 0 at hα
      have hα0 : 0 ≤ α := by nlinarith
      rcases eq_or_lt_of_le hα0 with rfl | hpos
      · norm_num
      · simp [hpos]; linarith
    · change α * (2 * η - 1) ≤ 0 at hα
      have hα0 : α ≤ 0 := by nlinarith
      rcases eq_or_lt_of_le hα0 with rfl | hneg
      · norm_num
      · have h1 : ¬ (0 < α) := not_lt_of_ge hneg.le
        have h2 : α ≠ 0 := ne_of_lt hneg
        simp [h1, h2]; linarith

theorem phiC4_calibrated : IsClassCalibrated phiC4 := by
  intro η hη hne
  rw [phiC4_optCondRisk hη, phiC4_optCondRiskMinus hη hne]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (min_le_left _ _).trans_lt hlt
  · exact (min_le_right _ _).trans_lt (by linarith)

theorem phiC4_psiTilde {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    psiTilde phiC4 θ = θ / 2 := by
  by_cases h0 : θ = 0
  · subst h0; rw [psiTilde_zero]; norm_num
  · have hpos : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm h0)
    have hη : (1 + θ) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hη_ne : (1 + θ) / 2 ≠ 1 / 2 := by linarith
    unfold psiTilde
    rw [phiC4_optCondRisk hη, phiC4_optCondRiskMinus hη hη_ne]
    rw [min_eq_right (by linarith)]
    ring

theorem phiC4_psiTransform {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    psiTransform phiC4 θ = θ / 2 := by
  apply le_antisymm
  · exact (psiTransform_le_psiTilde phiC4_nonneg hθ).trans (phiC4_psiTilde hθ).le
  · have hstar : psiStar phiC4 (1 / 2) = 0 := by
      apply le_antisymm
      · refine csSup_le ⟨0 * (1 / 2) - psiTilde phiC4 0, 0, by norm_num, rfl⟩ ?_
        rintro _ ⟨u, hu, rfl⟩
        dsimp only; rw [phiC4_psiTilde hu]; linarith
      · exact psiStar_nonneg phiC4_nonneg (1 / 2)
    have hge := psiTransform_ge phiC4_nonneg hθ (1 / 2)
    rw [hstar] at hge
    linarith

theorem refute_claim_4 : ¬ claim_4 := by
  intro h
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let x₂ : EuclideanSpace ℝ (Fin 1) := (10 : ℝ) • e₀
  let X : Set (EuclideanSpace ℝ (Fin 1)) := {0, x₂}
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hdist_0_x2 : dist (0 : EuclideanSpace ℝ (Fin 1)) x₂ = 10 := by
    rw [dist_zero_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), he₀_norm]
    norm_num
  have hx_ne : (0 : EuclideanSpace ℝ (Fin 1)) ≠ x₂ := by
    intro h0; rw [h0, dist_self] at hdist_0_x2; norm_num at hdist_0_x2
  have hX2 : ∃ a ∈ X, ∃ b ∈ X, a ≠ b := ⟨0, by simp [X], x₂, by simp [X], hx_ne⟩
  obtain ⟨μ, f, lam, hprob, hsupp, hf_meas, hlam, hint_phi, hbdd_sup, hint_sup, hθ_eq, _, hupper⟩ :=
    h 1 X 1 (by norm_num) hX2 (by norm_num) phiC4 phiC4_nonneg phiC4_calibrated
      phiC4_tendsto_zero (1 / 8) 1 (by norm_num) (by norm_num)
  have hball_singleton : ∀ x ∈ X, ballIn X 1 x = {x} := by
    intro x hx
    ext x'
    simp only [ballIn, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx', hd⟩
      rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl
      · rfl
      · rw [dist_comm, hdist_0_x2] at hd; linarith
      · rw [hdist_0_x2] at hd; linarith
      · rfl
    · rintro rfl; exact ⟨hx, by simp⟩
  have hrob_le_one : robRisk X 1 μ f ≤ 1 := by
    unfold robRisk
    exact measureReal_le_one
  have hnat_star_nonneg : 0 ≤ natRiskStar μ := by
    unfold natRiskStar
    refine le_csInf ⟨natRisk μ (fun _ => 0), fun _ => 0, measurable_const, rfl⟩ ?_
    rintro _ ⟨g, _, rfl⟩
    exact measureReal_nonneg
  have hrob_eq_one : robRisk X 1 μ f = 1 := by linarith
  have hnat_star_zero : natRiskStar μ = 0 := by linarith
  have hphi_star_zero : phiRiskStar μ phiC4 = 0 := by
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun δ hδ => ?_
      rw [zero_add]
      have hne_nat : ({r : ℝ | ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ, Measurable f ∧ r = natRisk μ f}).Nonempty :=
        ⟨natRisk μ (fun _ => 0), fun _ => 0, measurable_const, rfl⟩
      have hlt : sInf {r : ℝ | ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ, Measurable f ∧ r = natRisk μ f} < δ := by
        simpa [natRiskStar] using (by linarith : natRiskStar μ < δ)
      obtain ⟨r, ⟨g, hg_meas, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hne_nat hlt
      have hphi_meas : Measurable (fun p : EuclideanSpace ℝ (Fin 1) × ℝ => phiC4 (g p.1 * p.2)) := by
        unfold phiC4
        have hm : Measurable (fun p : EuclideanSpace ℝ (Fin 1) × ℝ => g p.1 * p.2) :=
          (hg_meas.comp measurable_fst).mul measurable_snd
        exact Measurable.ite (measurableSet_lt measurable_const hm) measurable_const
          (Measurable.ite (measurableSet_eq_fun hm measurable_const) measurable_const measurable_const)
      have hphi_int : Integrable (fun p : EuclideanSpace ℝ (Fin 1) × ℝ => phiC4 (g p.1 * p.2)) μ :=
        Integrable.of_bound hphi_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (phiC4_nonneg _)]; exact phiC4_le_one _)
      have hle_star : phiRiskStar μ phiC4 ≤ phiRisk μ phiC4 g := by
        refine csInf_le ⟨0, ?_⟩ ⟨g, hg_meas, hphi_int, rfl⟩
        rintro _ ⟨g', _, _, rfl⟩
        exact integral_nonneg fun p => phiC4_nonneg _
      have hle_nat : phiRisk μ phiC4 g ≤ natRisk μ g := by
        unfold phiRisk natRisk
        have hset_meas : MeasurableSet {p : EuclideanSpace ℝ (Fin 1) × ℝ | g p.1 * p.2 ≤ 0} :=
          measurableSet_le ((hg_meas.comp measurable_fst).mul measurable_snd) measurable_const
        have hpt : ∀ p : EuclideanSpace ℝ (Fin 1) × ℝ,
            phiC4 (g p.1 * p.2) ≤
              Set.indicator {p : EuclideanSpace ℝ (Fin 1) × ℝ | g p.1 * p.2 ≤ 0}
                (fun _ => (1 : ℝ)) p := by
          intro p
          by_cases hp : g p.1 * p.2 ≤ 0
          · rw [Set.indicator_of_mem hp]; exact phiC4_le_one _
          · rw [Set.indicator_of_notMem hp]
            push Not at hp
            unfold phiC4; simp [hp]
        have hind_int : Integrable (Set.indicator {p : EuclideanSpace ℝ (Fin 1) × ℝ | g p.1 * p.2 ≤ 0}
            (fun _ => (1 : ℝ))) μ := (integrable_const (1 : ℝ)).indicator hset_meas
        have hint_le := integral_mono hphi_int hind_int hpt
        rw [integral_indicator hset_meas, setIntegral_const, smul_eq_mul, mul_one] at hint_le
        exact hint_le
      linarith
    · refine le_csInf ⟨phiRisk μ phiC4 (fun _ => 0), fun _ => 0, measurable_const,
          by simpa using (integrable_const (phiC4 0) : Integrable (fun _ : EuclideanSpace ℝ (Fin 1) × ℝ => phiC4 0) μ), rfl⟩ ?_
      rintro _ ⟨g, _, _, rfl⟩
      exact integral_nonneg fun p => phiC4_nonneg _
  have hsup_eq : ∀ x ∈ X, supBdyPhi X 1 phiC4 f lam x = if f x = 0 then 1 / 2 else 0 := by
    intro x hx
    unfold supBdyPhi
    rw [hball_singleton x hx, Set.image_singleton, csSup_singleton]
    by_cases hfx : f x = 0
    · rw [ite_eq_left_iff.mpr (fun h => absurd hfx h), hfx]
      unfold phiC4; norm_num
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hfx)]
      have hpos : 0 < f x * f x / lam := div_pos (mul_self_pos.mpr hfx) hlam
      unfold phiC4; simp [hpos]
  have hae_X : ∀ᵐ p ∂μ, p.1 ∈ X ∧ (p.2 = 1 ∨ p.2 = -1) := by
    have h0 : μ (X ×ˢ ({(-1 : ℝ), 1} : Set ℝ))ᶜ = 0 := hsupp
    rw [ae_iff]
    refine measure_mono_null ?_ h0
    intro p hp hmem
    apply hp
    exact ⟨hmem.1, Or.symm hmem.2⟩
  have hae_neg : ∀ᵐ p ∂μ, f p.1 * p.2 ≤ 0 := by
    have hmeas_nat : MeasurableSet {p : EuclideanSpace ℝ (Fin 1) × ℝ | f p.1 * p.2 ≤ 0} :=
      measurableSet_le ((hf_meas.comp measurable_fst).mul measurable_snd) measurable_const
    have hrob_le_nat : robRisk X 1 μ f ≤ natRisk μ f := by
      unfold robRisk natRisk
      have hsub : {p : EuclideanSpace ℝ (Fin 1) × ℝ | ∃ x' ∈ ballIn X 1 p.1, f x' * p.2 ≤ 0} ⊆
          {p | f p.1 * p.2 ≤ 0} ∪ (X ×ˢ ({(-1 : ℝ), 1} : Set ℝ))ᶜ := by
        intro p hp
        by_cases hpX : p ∈ X ×ˢ ({(-1 : ℝ), 1} : Set ℝ)
        · left
          rcases hp with ⟨x', hx', hle⟩
          rw [hball_singleton p.1 hpX.1, Set.mem_singleton_iff] at hx'
          subst hx'; exact hle
        · right; exact hpX
      have hle : μ {p | ∃ x' ∈ ballIn X 1 p.1, f x' * p.2 ≤ 0} ≤ μ {p | f p.1 * p.2 ≤ 0} := by
        calc μ {p | ∃ x' ∈ ballIn X 1 p.1, f x' * p.2 ≤ 0}
            ≤ μ ({p | f p.1 * p.2 ≤ 0} ∪ (X ×ˢ ({(-1 : ℝ), 1} : Set ℝ))ᶜ) := measure_mono hsub
          _ ≤ μ {p | f p.1 * p.2 ≤ 0} + μ (X ×ˢ ({(-1 : ℝ), 1} : Set ℝ))ᶜ := measure_union_le _ _
          _ = μ {p | f p.1 * p.2 ≤ 0} := by rw [hsupp, add_zero]
      exact ENNReal.toReal_mono (measure_ne_top μ _) hle
    have hnat_one : μ {p | f p.1 * p.2 ≤ 0} = 1 := by
      have hge1 : (1 : ℝ) ≤ μ.real {p | f p.1 * p.2 ≤ 0} := by change (1 : ℝ) ≤ natRisk μ f; linarith
      have hle1 : μ.real {p | f p.1 * p.2 ≤ 0} ≤ 1 := measureReal_le_one
      have heq1 : (μ {p | f p.1 * p.2 ≤ 0}).toReal = 1 := le_antisymm hle1 hge1
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), heq1, ENNReal.ofReal_one]
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff hmeas_nat).mpr hnat_one
  let M : ℝ := ∫ p, supBdyPhi X 1 phiC4 f lam p.1 ∂μ
  have hM_nonneg : 0 ≤ M := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hae_X] with p hp
    rw [hsup_eq p.1 hp.1]
    split_ifs <;> norm_num
  have hM_le_half : M ≤ 1 / 2 := by
    have hle := integral_mono_ae hint_sup (integrable_const (1 / 2 : ℝ)) (by
      filter_upwards [hae_X] with p hp
      rw [hsup_eq p.1 hp.1]
      split_ifs <;> norm_num)
    simpa [M] using hle
  have hphi_eq : phiRisk μ phiC4 f = 1 - M := by
    have hae_eq : (fun p : EuclideanSpace ℝ (Fin 1) × ℝ => phiC4 (f p.1 * p.2)) =ᵐ[μ]
        (fun p => 1 - supBdyPhi X 1 phiC4 f lam p.1) := by
      filter_upwards [hae_X, hae_neg] with p hpX hneg
      rw [hsup_eq p.1 hpX.1]
      by_cases hfx : f p.1 = 0
      · rw [ite_eq_left_iff.mpr (fun h => absurd hfx h), hfx]
        unfold phiC4; norm_num
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hfx)]
        have hlt : f p.1 * p.2 < 0 := lt_of_le_of_ne hneg (by
          intro h0
          rcases mul_eq_zero.mp h0 with h1 | h2
          · exact hfx h1
          · rcases hpX.2 with h2' | h2' <;> linarith)
        unfold phiC4
        have h1 : ¬ (0 < f p.1 * p.2) := not_lt_of_ge hlt.le
        have h2 : f p.1 * p.2 ≠ 0 := ne_of_lt hlt
        simp [h1, h2]
    unfold phiRisk
    rw [integral_congr_ae hae_eq, integral_sub (integrable_const 1) hint_sup]
    simp [M]
  have h1M_icc : 1 - M ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hpsi_val : psiTransform phiC4 (1 - M) = (1 - M) / 2 := phiC4_psiTransform h1M_icc
  rw [hphi_eq, hphi_star_zero, sub_zero] at hupper
  change 1 - M ≤ psiTransform phiC4 (1 - M) + 1 / 8 at hupper
  rw [hpsi_val] at hupper
  linarith
theorem refute_claim_8 : ¬ claim_8 := by
  intro h
  obtain ⟨n, hn_def⟩ : ∃ n : ℕ, n = 2 ^ 1621 := ⟨2 ^ 1621, rfl⟩
  have hn : 0 < n := by rw [hn_def]; positivity
  let xs : Fin n → Fin n → ℝ := fun i => Pi.single i (1 : ℝ)
  have hxs : ∀ i : Fin n, vecLpNorm 2 (xs i) ≤ 1 := by
    intro i
    unfold vecLpNorm xs
    have hsum : (∑ j : Fin n, |(Pi.single i (1 : ℝ) : Fin n → ℝ) j| ^ (2 : ℝ)) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi
        simp [Pi.single_eq_of_ne hbi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum]
    norm_num
  have hspec := h n n 2 2 1 1 (1 / 3) (by norm_num) hn hn (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) xs hxs
  rcases hspec with ⟨hne_top, hbound⟩
  let r : ℝ≥0 := ⟨1 / 3, by norm_num⟩
  have hcov_ge : (n : ℕ∞) ≤ Metric.coveringNumber r (linearEvalSet n n 2 1 xs) := by
    unfold Metric.coveringNumber
    refine le_iInf fun C => le_iInf fun _ => le_iInf fun hC => ?_
    have hmem : ∀ i : Fin n, (Pi.single i (1 : ℝ) : Fin n → ℝ) ∈ linearEvalSet n n 2 1 xs := by
      intro i
      refine ⟨Pi.single i (1 : ℝ), hxs i, fun k => ?_⟩
      unfold xs
      rw [Finset.sum_eq_single i]
      · by_cases hki : k = i
        · subst hki; simp
        · simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne (Ne.symm hki)]
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hex : ∀ i : Fin n, ∃ c ∈ C, edist (Pi.single i (1 : ℝ) : Fin n → ℝ) c ≤ (r : ℝ≥0∞) :=
      fun i => hC (hmem i)
    choose f hfC hfedist using hex
    have hinj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hd_one : (1 : ℝ) ≤ dist (Pi.single i (1 : ℝ) : Fin n → ℝ) (Pi.single j (1 : ℝ)) := by
        have hcoord := norm_le_pi_norm ((Pi.single i (1 : ℝ) : Fin n → ℝ) - Pi.single j (1 : ℝ)) i
        rw [dist_eq_norm]
        simpa [Pi.single_eq_same, Pi.single_eq_of_ne hne] using hcoord
      have hed1 : edist (Pi.single i (1 : ℝ) : Fin n → ℝ) (Pi.single j (1 : ℝ)) ≤
          ENNReal.ofReal (2 / 3) := by
        calc edist (Pi.single i (1 : ℝ) : Fin n → ℝ) (Pi.single j (1 : ℝ))
            ≤ edist (Pi.single i (1 : ℝ)) (f i) + edist (f i) (Pi.single j (1 : ℝ)) :=
              edist_triangle _ _ _
          _ = edist (Pi.single i (1 : ℝ)) (f i) + edist (Pi.single j (1 : ℝ)) (f j) := by
              rw [hij, edist_comm (f j)]
          _ ≤ (r : ℝ≥0∞) + (r : ℝ≥0∞) := add_le_add (hfedist i) (hfedist j)
          _ = ENNReal.ofReal (2 / 3) := by
              rw [← ENNReal.coe_add, ENNReal.ofReal_eq_coe_nnreal (by norm_num)]
              congr 1; ext; change (1 / 3 : ℝ) + 1 / 3 = 2 / 3; norm_num
      have hd2 : dist (Pi.single i (1 : ℝ) : Fin n → ℝ) (Pi.single j (1 : ℝ)) ≤ 2 / 3 := by
        rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 2 / 3), ← edist_dist]
        exact hed1
      linarith
    have hcard : (Set.range f).encard ≤ C.encard := Set.encard_le_encard (by
      rintro _ ⟨i, rfl⟩; exact hfC i)
    have hfin : (n : ℕ∞) = (Set.range f).encard := by
      rw [← Set.image_univ, hinj.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card,
        Fintype.card_fin]
    exact hfin.le.trans hcard
  have hnat : n ≤ (Metric.coveringNumber r (linearEvalSet n n 2 1 xs)).toNat := by
    have h1 := ENat.toNat_le_toNat hcov_ge hne_top
    rwa [ENat.toNat_natCast] at h1
  have hlog_ge : (1621 : ℝ) ≤ Real.logb 2
      ((Metric.coveringNumber r (linearEvalSet n n 2 1 xs)).toNat : ℝ) := by
    have hmono : Real.logb 2 (n : ℝ) ≤ Real.logb 2
        ((Metric.coveringNumber r (linearEvalSet n n 2 1 xs)).toNat : ℝ) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hn)
      exact_mod_cast hnat
    have hn_log : Real.logb 2 (n : ℝ) = 1621 := by
      have : (n : ℝ) = (2 : ℝ) ^ (1621 : ℕ) := by rw [hn_def, Nat.cast_pow, Nat.cast_ofNat]
      rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    linarith
  have hceil : (⌈(4 : ℝ) * 1 * 1 / (1 / 3) + 2⌉ : ℤ) = 14 := by
    have : (4 : ℝ) * 1 * 1 / (1 / 3) + 2 = (14 : ℤ) := by norm_num
    rw [this, Int.ceil_intCast]
  have hlog29 : Real.logb 2 29 < 5 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
    norm_num
  have hrhs_lt : 36 * (2 - 1) * (1 ^ 2 * 1 ^ 2 / (1 / 3) ^ 2) *
      Real.logb 2 (2 * (⌈(4 : ℝ) * 1 * 1 / (1 / 3) + 2⌉ : ℝ) + 1) < 1620 := by
    rw [hceil]
    have : (2 : ℝ) * ((14 : ℤ) : ℝ) + 1 = 29 := by norm_num
    rw [this]
    have hc : (36 : ℝ) * (2 - 1) * (1 ^ 2 * 1 ^ 2 / (1 / 3) ^ 2) = 324 := by norm_num
    rw [hc]
    linarith
  linarith
theorem helper_c9_dirac_pair_compl {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (a b : α) :
    ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b) ({a, b}ᶜ) = 0 := by
  have hm : MeasurableSet ({a, b}ᶜ : Set α) := (MeasurableSet.insert (measurableSet_singleton b) a).compl
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply' a hm, Measure.dirac_apply' b hm]
  simp

theorem helper_c9_rob_pos
    (e₀ : EuclideanSpace ℝ (Fin 1)) (he₀ : e₀ = EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :
    robRiskLinear ((1 / 2 : ℝ≥0∞) • Measure.dirac (e₀, (1 : ℝ)) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (e₀, (-1 : ℝ))) (1 / 4) e₀ = 1 / 2 := by
  subst he₀
  unfold robRiskLinear
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let p1 : EuclideanSpace ℝ (Fin 1) × ℝ := (e₀, 1)
  let pm1 : EuclideanSpace ℝ (Fin 1) × ℝ := (e₀, -1)
  let μ : Measure (EuclideanSpace ℝ (Fin 1) × ℝ) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac p1 + (1 / 2 : ℝ≥0∞) • Measure.dirac pm1
  have hp_ne : p1 ≠ pm1 := fun h => by have := congrArg Prod.snd h; norm_num [p1, pm1] at this
  have hinner : ∀ x : EuclideanSpace ℝ (Fin 1), inner ℝ e₀ x = x 0 := fun x => by
    simp [e₀, EuclideanSpace.inner_single_left]
  have hclose : ∀ x' : EuclideanSpace ℝ (Fin 1), dist x' e₀ ≤ 1 / 4 → (3 / 4 : ℝ) ≤ x' 0 := by
    intro x' hd
    have h1 : ‖(x' - e₀) 0‖ ≤ ‖x' - e₀‖ := PiLp.norm_apply_le (x' - e₀) 0
    rw [← dist_eq_norm] at h1
    have h2 : |x' 0 - 1| ≤ 1 / 4 := by
      have : (x' - e₀) 0 = x' 0 - 1 := by simp [e₀]
      rw [this, Real.norm_eq_abs] at h1; linarith
    linarith [(abs_le.mp h2).1]
  let A := {p : EuclideanSpace ℝ (Fin 1) × ℝ |
    ∃ x' : EuclideanSpace ℝ (Fin 1), dist x' p.1 ≤ 1 / 4 ∧ p.2 * inner ℝ e₀ x' ≤ 0}
  have hp1_not : p1 ∉ A := by
    rintro ⟨x', hd, hle⟩; dsimp [p1] at hd hle; rw [one_mul, hinner] at hle
    linarith [hclose x' hd]
  have hpm1_in : pm1 ∈ A := by
    refine ⟨e₀, by simp [pm1], ?_⟩; dsimp [pm1]; rw [hinner]; simp [e₀]
  have hμ_pm1 : μ {pm1} = 1 / 2 := by
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.dirac_apply' p1 (measurableSet_singleton pm1),
      Measure.dirac_apply' pm1 (measurableSet_singleton pm1)]
    simp [hp_ne]
  have hμA : μ A = 1 / 2 := by
    have hsub : A ⊆ {pm1} ∪ ({p1, pm1}ᶜ) := by
      intro q hq
      by_cases h1 : q = p1
      · exact absurd (h1 ▸ hq) hp1_not
      · by_cases h2 : q = pm1
        · exact Or.inl h2
        · exact Or.inr (by simp [h1, h2])
    have hle1 : 1 / 2 ≤ μ A := hμ_pm1 ▸ measure_mono (Set.singleton_subset_iff.mpr hpm1_in)
    have hle2 : μ A ≤ 1 / 2 := calc
      μ A ≤ μ ({pm1} ∪ ({p1, pm1}ᶜ)) := measure_mono hsub
      _ ≤ μ {pm1} + μ ({p1, pm1}ᶜ) := measure_union_le _ _
      _ = 1 / 2 := by rw [hμ_pm1, helper_c9_dirac_pair_compl, add_zero]
    exact le_antisymm hle2 hle1
  rw [Measure.real, hμA]; norm_num

theorem helper_c9_rob_neg
    (e₀ : EuclideanSpace ℝ (Fin 1)) (he₀ : e₀ = EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :
    robRiskLinear ((1 / 2 : ℝ≥0∞) • Measure.dirac (e₀, (1 : ℝ)) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (e₀, (-1 : ℝ))) (1 / 4) ((-1 : ℝ) • e₀) = 1 / 2 := by
  subst he₀
  unfold robRiskLinear
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let p1 : EuclideanSpace ℝ (Fin 1) × ℝ := (e₀, 1)
  let pm1 : EuclideanSpace ℝ (Fin 1) × ℝ := (e₀, -1)
  let μ : Measure (EuclideanSpace ℝ (Fin 1) × ℝ) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac p1 + (1 / 2 : ℝ≥0∞) • Measure.dirac pm1
  have hp_ne : p1 ≠ pm1 := fun h => by have := congrArg Prod.snd h; norm_num [p1, pm1] at this
  have hinner : ∀ x : EuclideanSpace ℝ (Fin 1), inner ℝ e₀ x = x 0 := fun x => by
    simp [e₀, EuclideanSpace.inner_single_left]
  have hclose : ∀ x' : EuclideanSpace ℝ (Fin 1), dist x' e₀ ≤ 1 / 4 → (3 / 4 : ℝ) ≤ x' 0 := by
    intro x' hd
    have h1 : ‖(x' - e₀) 0‖ ≤ ‖x' - e₀‖ := PiLp.norm_apply_le (x' - e₀) 0
    rw [← dist_eq_norm] at h1
    have h2 : |x' 0 - 1| ≤ 1 / 4 := by
      have : (x' - e₀) 0 = x' 0 - 1 := by simp [e₀]
      rw [this, Real.norm_eq_abs] at h1; linarith
    linarith [(abs_le.mp h2).1]
  let A := {p : EuclideanSpace ℝ (Fin 1) × ℝ |
    ∃ x' : EuclideanSpace ℝ (Fin 1), dist x' p.1 ≤ 1 / 4 ∧ p.2 * inner ℝ ((-1 : ℝ) • e₀) x' ≤ 0}
  have hpm1_not : pm1 ∉ A := by
    rintro ⟨x', hd, hle⟩; dsimp [pm1] at hd hle
    rw [inner_smul_left] at hle; simp only [conj_trivial, hinner] at hle
    linarith [hclose x' hd]
  have hp1_in : p1 ∈ A := by
    refine ⟨e₀, by simp [p1], ?_⟩; dsimp [p1]; rw [inner_smul_left]; simp [e₀]
  have hμ_p1 : μ {p1} = 1 / 2 := by
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.dirac_apply' p1 (measurableSet_singleton p1),
      Measure.dirac_apply' pm1 (measurableSet_singleton p1)]
    simp [hp_ne.symm]
  have hμA : μ A = 1 / 2 := by
    have hsub : A ⊆ {p1} ∪ ({p1, pm1}ᶜ) := by
      intro q hq
      by_cases h1 : q = p1
      · exact Or.inl h1
      · by_cases h2 : q = pm1
        · exact absurd (h2 ▸ hq) hpm1_not
        · exact Or.inr (by simp [h1, h2])
    have hle1 : 1 / 2 ≤ μ A := hμ_p1 ▸ measure_mono (Set.singleton_subset_iff.mpr hp1_in)
    have hle2 : μ A ≤ 1 / 2 := calc
      μ A ≤ μ ({p1} ∪ ({p1, pm1}ᶜ)) := measure_mono hsub
      _ ≤ μ {p1} + μ ({p1, pm1}ᶜ) := measure_union_le _ _
      _ = 1 / 2 := by rw [hμ_p1, helper_c9_dirac_pair_compl, add_zero]
    exact le_antisymm hle2 hle1
  rw [Measure.real, hμA]; norm_num

theorem refute_claim_9 : ¬ claim_9 := by
  intro h
  rcases h with ⟨C, hC⟩
  let δ : ℝ := if 0 < C then Real.exp (-1 / (16 * C)) else 1 / 2
  have hδ0 : 0 < δ := by
    dsimp [δ]; split_ifs
    · exact Real.exp_pos _
    · norm_num
  have hδ1 : δ < 1 := by
    dsimp [δ]; split_ifs with hpos
    · rw [Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (by norm_num) (by linarith)
    · norm_num
  have hsqrt_le : Real.sqrt ((C / ((1 : ℕ) : ℝ)) *
      (((1 : ℝ) ^ 2 / (1 / 4 : ℝ) ^ 2) * Real.log ((1 : ℕ) : ℝ) + Real.log (1 / δ))) ≤ 1 / 4 := by
    rw [Nat.cast_one, div_one, Real.log_one, mul_zero, zero_add]
    dsimp [δ]; split_ifs with hpos
    · rw [one_div, Real.log_inv, Real.log_exp]
      have hcalc : C * -(-1 / (16 * C)) = 1 / 16 := by field_simp
      rw [hcalc]
      have : (1 / 16 : ℝ) = (1 / 4) ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    · push_neg at hpos
      have harg : C * Real.log (1 / (1 / 2 : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hpos (Real.log_nonneg (by norm_num))
      rw [Real.sqrt_eq_zero_of_nonpos harg]; norm_num
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_inner : ∀ x : EuclideanSpace ℝ (Fin 1), inner ℝ e₀ x = x 0 := fun x => by
    simp [e₀, EuclideanSpace.inner_single_left]
  let p1 : EuclideanSpace ℝ (Fin 1) × ℝ := (e₀, 1)
  let pm1 : EuclideanSpace ℝ (Fin 1) × ℝ := (e₀, -1)
  have hp_ne : p1 ≠ pm1 := fun h => by have := congrArg Prod.snd h; norm_num [p1, pm1] at this
  let μ : Measure (EuclideanSpace ℝ (Fin 1) × ℝ) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac p1 + (1 / 2 : ℝ≥0∞) • Measure.dirac pm1
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one, ENNReal.add_halves]⟩
  have hsupp : μ ({p | ‖p.1‖ ≤ 1 ∧ (p.2 = 1 ∨ p.2 = -1)}ᶜ) = 0 := by
    have hsub : ({p : EuclideanSpace ℝ (Fin 1) × ℝ | ‖p.1‖ ≤ 1 ∧ (p.2 = 1 ∨ p.2 = -1)}ᶜ) ⊆
        ({p1, pm1}ᶜ) := by
      intro q hq hmem
      apply hq
      rcases hmem with rfl | rfl
      · exact ⟨by simp [p1, he₀_norm], Or.inl rfl⟩
      · exact ⟨by simp [pm1, he₀_norm], Or.inr rfl⟩
    exact le_antisymm ((measure_mono hsub).trans (helper_c9_dirac_pair_compl p1 pm1).le)
      zero_le
  have hmain := hC 1 1 1 (1 / 4) δ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hδ0 hδ1 μ hprob hsupp
  have hclose : ∀ x' : EuclideanSpace ℝ (Fin 1), dist x' e₀ ≤ 1 / 4 → (3 / 4 : ℝ) ≤ x' 0 := by
    intro x' hd
    have h1 : ‖(x' - e₀) 0‖ ≤ ‖x' - e₀‖ := PiLp.norm_apply_le (x' - e₀) 0
    rw [← dist_eq_norm] at h1
    have h2 : |x' 0 - 1| ≤ 1 / 4 := by
      have : (x' - e₀) 0 = x' 0 - 1 := by simp [e₀]
      rw [this, Real.norm_eq_abs] at h1; linarith
    linarith [(abs_le.mp h2).1]
  have hnot_bad_pos : ¬ (∃ x' : EuclideanSpace ℝ (Fin 1), dist x' e₀ ≤ 1 / 4 ∧
      (1 : ℝ) * inner ℝ e₀ x' ≤ 2 * (1 / 4 : ℝ)) := by
    rintro ⟨x', hd, hle⟩; rw [one_mul, he₀_inner] at hle; linarith [hclose x' hd]
  have hnot_bad_neg : ¬ (∃ x' : EuclideanSpace ℝ (Fin 1), dist x' e₀ ≤ 1 / 4 ∧
      (-1 : ℝ) * inner ℝ ((-1 : ℝ) • e₀) x' ≤ 2 * (1 / 4 : ℝ)) := by
    rintro ⟨x', hd, hle⟩; rw [inner_smul_left] at hle
    simp only [conj_trivial, he₀_inner] at hle; linarith [hclose x' hd]
  have hrob_pos : robRiskLinear μ (1 / 4) e₀ = 1 / 2 := helper_c9_rob_pos e₀ rfl
  have hrob_neg : robRiskLinear μ (1 / 4) ((-1 : ℝ) • e₀) = 1 / 2 := helper_c9_rob_neg e₀ rfl
  let G : Set (Fin 1 → EuclideanSpace ℝ (Fin 1) × ℝ) :=
    Set.univ.pi (fun _ : Fin 1 => ({p1, pm1} : Set (EuclideanSpace ℝ (Fin 1) × ℝ)))
  have hpair_meas : MeasurableSet ({p1, pm1} : Set (EuclideanSpace ℝ (Fin 1) × ℝ)) :=
    MeasurableSet.insert (measurableSet_singleton pm1) p1
  have hG_meas : MeasurableSet G := MeasurableSet.univ_pi (fun _ => hpair_meas)
  have hμ_pair : μ {p1, pm1} = 1 := by
    rw [← prob_compl_eq_zero_iff hpair_meas]
    exact helper_c9_dirac_pair_compl p1 pm1
  have hpi_compl : Measure.pi (fun _ : Fin 1 => μ) Gᶜ = 0 := by
    rw [prob_compl_eq_zero_iff hG_meas, Measure.pi_pi]
    simp [hμ_pair]
  have hsub_compl : {S : Fin 1 → EuclideanSpace ℝ (Fin 1) × ℝ |
      ∀ (γ : ℝ), 0 < γ →
      ∀ (w : EuclideanSpace ℝ (Fin 1)), ‖w‖ = 1 →
        robRiskLinear μ (1 / 4) w ≤
          (1 / ((1 : ℕ) : ℝ)) *
            (∑ i : Fin 1,
              if ∃ x' : EuclideanSpace ℝ (Fin 1),
                dist x' (S i).1 ≤ 1 / 4 ∧ (S i).2 * inner ℝ w x' ≤ 2 * γ
              then (1 : ℝ) else 0) +
          Real.sqrt ((C / ((1 : ℕ) : ℝ)) *
            (((1 : ℝ) ^ 2 / γ ^ 2) * Real.log ((1 : ℕ) : ℝ) + Real.log (1 / δ)))} ⊆ Gᶜ := by
    intro S hS hSG
    have hS0 : S 0 ∈ ({p1, pm1} : Set _) := hSG 0 (Set.mem_univ 0)
    rcases hS0 with hS1 | hSm1
    · have hspec := hS (1 / 4) (by norm_num) e₀ he₀_norm
      rw [hrob_pos, Fin.sum_univ_one, hS1] at hspec
      dsimp [p1] at hspec
      rw [if_neg hnot_bad_pos] at hspec
      have : (1 / ((1 : ℕ) : ℝ)) * (0 : ℝ) = 0 := by norm_num
      rw [this, zero_add] at hspec
      linarith
    · have hwn : ‖(-1 : ℝ) • e₀‖ = 1 := by rw [norm_smul, he₀_norm]; norm_num
      have hspec := hS (1 / 4) (by norm_num) ((-1 : ℝ) • e₀) hwn
      rw [hrob_neg, Fin.sum_univ_one, hSm1] at hspec
      dsimp [pm1] at hspec
      rw [if_neg hnot_bad_neg] at hspec
      have : (1 / ((1 : ℕ) : ℝ)) * (0 : ℝ) = 0 := by norm_num
      rw [this, zero_add] at hspec
      linarith
  have hreal_zero : (Measure.pi (fun _ : Fin 1 => μ)).real
      {S : Fin 1 → EuclideanSpace ℝ (Fin 1) × ℝ |
        ∀ (γ : ℝ), 0 < γ →
        ∀ (w : EuclideanSpace ℝ (Fin 1)), ‖w‖ = 1 →
          robRiskLinear μ (1 / 4) w ≤
            (1 / ((1 : ℕ) : ℝ)) *
              (∑ i : Fin 1,
                if ∃ x' : EuclideanSpace ℝ (Fin 1),
                  dist x' (S i).1 ≤ 1 / 4 ∧ (S i).2 * inner ℝ w x' ≤ 2 * γ
                then (1 : ℝ) else 0) +
            Real.sqrt ((C / ((1 : ℕ) : ℝ)) *
              (((1 : ℝ) ^ 2 / γ ^ 2) * Real.log ((1 : ℕ) : ℝ) + Real.log (1 / δ)))} = 0 := by
    have hle : Measure.pi (fun _ : Fin 1 => μ) _ ≤ Measure.pi (fun _ : Fin 1 => μ) Gᶜ :=
      measure_mono hsub_compl
    rw [hpi_compl, nonpos_iff_eq_zero] at hle
    rw [Measure.real, hle, ENNReal.toReal_zero]
  rw [hreal_zero] at hmain
  linarith
theorem support_ae {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (hsupp : IsSupportedOn X μ) :
    ∀ᵐ p ∂μ, p.1 ∈ X ∧ (p.2 = 1 ∨ p.2 = -1) := by
  rw [ae_iff]
  refine measure_mono_null ?_ hsupp
  intro p hp hmem
  apply hp
  exact ⟨hmem.1, Or.symm hmem.2⟩

theorem measure_eq_restrict_pos_add_neg {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (hsupp : IsSupportedOn X μ) :
    μ = μ.restrict (Set.univ ×ˢ ({(1 : ℝ)} : Set ℝ)) +
        μ.restrict (Set.univ ×ˢ ({(-1 : ℝ)} : Set ℝ)) := by
  have hm1 : MeasurableSet (Set.univ ×ˢ ({(1 : ℝ)} : Set ℝ) :
      Set (EuclideanSpace ℝ (Fin d) × ℝ)) :=
    MeasurableSet.univ.prod (measurableSet_singleton 1)
  have hmm1 : MeasurableSet (Set.univ ×ˢ ({(-1 : ℝ)} : Set ℝ) :
      Set (EuclideanSpace ℝ (Fin d) × ℝ)) :=
    MeasurableSet.univ.prod (measurableSet_singleton (-1))
  have hdisj : Disjoint (Set.univ ×ˢ ({(1 : ℝ)} : Set ℝ) :
      Set (EuclideanSpace ℝ (Fin d) × ℝ))
      (Set.univ ×ˢ ({(-1 : ℝ)} : Set ℝ)) := by
    rw [Set.disjoint_left]
    intro p h1 h2
    have h1' : p.2 = 1 := h1.2
    have h2' : p.2 = -1 := h2.2
    linarith
  have hunion : (Set.univ ×ˢ ({(1 : ℝ)} : Set ℝ) :
      Set (EuclideanSpace ℝ (Fin d) × ℝ)) ∪
      (Set.univ ×ˢ ({(-1 : ℝ)} : Set ℝ)) =
      Set.univ ×ˢ ({(-1 : ℝ), 1} : Set ℝ) := by
    ext p; simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, true_and,
      Set.mem_singleton_iff, Set.mem_insert_iff]; tauto
  rw [← Measure.restrict_union hdisj hmm1, hunion]
  symm
  refine Measure.restrict_eq_self_of_ae_mem ?_
  filter_upwards [support_ae hsupp] with p hp
  exact ⟨Set.mem_univ _, Or.symm hp.2⟩

theorem map_fst_eq_pos_add_neg {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (hsupp : IsSupportedOn X μ) :
    μ.map Prod.fst =
      (μ.restrict (Set.univ ×ˢ ({(1 : ℝ)} : Set ℝ))).map Prod.fst +
      (μ.restrict (Set.univ ×ˢ ({(-1 : ℝ)} : Set ℝ))).map Prod.fst := by
  conv_lhs => rw [measure_eq_restrict_pos_add_neg hsupp]
  exact Measure.map_add _ _ measurable_fst

theorem condEta_measurable {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    Measurable (condEta μ) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

theorem map_pos_le_map_fst {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (hsupp : IsSupportedOn X μ) :
    (μ.restrict (Set.univ ×ˢ ({(1 : ℝ)} : Set ℝ))).map Prod.fst ≤ μ.map Prod.fst := by
  rw [map_fst_eq_pos_add_neg hsupp]
  exact Measure.le_add_right le_rfl

theorem condEta_ae_mem_Icc {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure μ]
    (hsupp : IsSupportedOn X μ) :
    ∀ᵐ x ∂(μ.map Prod.fst), condEta μ x ∈ Set.Icc (0 : ℝ) 1 := by
  have hfinX : IsFiniteMeasure (μ.map Prod.fst) := Measure.isFiniteMeasure_map μ Prod.fst
  have hle : (μ.restrict (Set.univ ×ˢ ({(1 : ℝ)} : Set ℝ))).map Prod.fst ≤ μ.map Prod.fst :=
    map_pos_le_map_fst hsupp
  have hrn : ((μ.restrict (Set.univ ×ˢ ({(1 : ℝ)} : Set ℝ))).map Prod.fst).rnDeriv
      (μ.map Prod.fst) ≤ᵐ[μ.map Prod.fst] 1 :=
    @Measure.rnDeriv_le_one_of_le _ _ _ _ hle (@IsFiniteMeasure.toSigmaFinite _ _ _ hfinX)
  filter_upwards [hrn] with x hx
  unfold condEta
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have h1 : (1 : ℝ≥0∞) ≠ ⊤ := ENNReal.one_ne_top
  simpa using ENNReal.toReal_mono h1 hx

theorem map_pos_eq_withDensity {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure μ]
    (hsupp : IsSupportedOn X μ) :
    (μ.restrict (Set.univ ×ˢ ({(1 : ℝ)} : Set ℝ))).map Prod.fst =
      (μ.map Prod.fst).withDensity (fun x => ENNReal.ofReal (condEta μ x)) := by
  have hfinX : IsFiniteMeasure (μ.map Prod.fst) := Measure.isFiniteMeasure_map μ Prod.fst
  have hle : (μ.restrict (Set.univ ×ˢ ({(1 : ℝ)} : Set ℝ))).map Prod.fst ≤ μ.map Prod.fst :=
    map_pos_le_map_fst hsupp
  have hfin1 : IsFiniteMeasure ((μ.restrict (Set.univ ×ˢ ({(1 : ℝ)} : Set ℝ))).map Prod.fst) :=
    isFiniteMeasure_of_le (μ.map Prod.fst) hle
  have hld : ((μ.restrict (Set.univ ×ˢ ({(1 : ℝ)} : Set ℝ))).map Prod.fst).HaveLebesgueDecomposition
      (μ.map Prod.fst) :=
    @Measure.haveLebesgueDecomposition_of_finiteMeasure _ _ _ _ hfin1 hfinX
  have hac : (μ.restrict (Set.univ ×ˢ ({(1 : ℝ)} : Set ℝ))).map Prod.fst ≪ μ.map Prod.fst :=
    Measure.absolutelyContinuous_of_le hle
  rw [← @Measure.withDensity_rnDeriv_eq _ _ _ _ hld hac]
  refine withDensity_congr_ae ?_
  have hrn : ((μ.restrict (Set.univ ×ˢ ({(1 : ℝ)} : Set ℝ))).map Prod.fst).rnDeriv
      (μ.map Prod.fst) ≤ᵐ[μ.map Prod.fst] 1 :=
    @Measure.rnDeriv_le_one_of_le _ _ _ _ hle (@IsFiniteMeasure.toSigmaFinite _ _ _ hfinX)
  filter_upwards [hrn] with x hx
  have hne_top : ((μ.restrict (Set.univ ×ˢ ({(1 : ℝ)} : Set ℝ))).map Prod.fst).rnDeriv
      (μ.map Prod.fst) x ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top hx
  exact (ENNReal.ofReal_toReal hne_top).symm

theorem map_neg_eq_withDensity {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure μ]
    (hsupp : IsSupportedOn X μ) :
    (μ.restrict (Set.univ ×ˢ ({(-1 : ℝ)} : Set ℝ))).map Prod.fst =
      (μ.map Prod.fst).withDensity (fun x => ENNReal.ofReal (1 - condEta μ x)) := by
  have hprobX : IsProbabilityMeasure (μ.map Prod.fst) :=
    ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ]; simp⟩
  have hsum := map_fst_eq_pos_add_neg hsupp
  have hpos := map_pos_eq_withDensity hsupp
  have hadd_dens : (μ.map Prod.fst).withDensity (fun x => ENNReal.ofReal (condEta μ x)) +
      (μ.map Prod.fst).withDensity (fun x => ENNReal.ofReal (1 - condEta μ x)) =
      μ.map Prod.fst := by
    have hadd_fn := withDensity_add_left (μ := μ.map Prod.fst)
      (Measurable.ennreal_ofReal (condEta_measurable μ))
      (fun x => ENNReal.ofReal (1 - condEta μ x))
    rw [← hadd_fn]
    have hae : ((fun x => ENNReal.ofReal (condEta μ x)) +
        (fun x => ENNReal.ofReal (1 - condEta μ x))) =ᵐ[μ.map Prod.fst]
        (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) := by
      filter_upwards [condEta_ae_mem_Icc hsupp] with x hx
      change ENNReal.ofReal (condEta μ x) + ENNReal.ofReal (1 - condEta μ x) = 1
      rw [← ENNReal.ofReal_add hx.1 (sub_nonneg.mpr hx.2), add_sub_cancel, ENNReal.ofReal_one]
    rw [withDensity_congr_ae hae, withDensity_one]
  ext s hs
  have h1 : (μ.map Prod.fst) s =
      ((μ.restrict (Set.univ ×ˢ ({(1 : ℝ)} : Set ℝ))).map Prod.fst) s +
      ((μ.restrict (Set.univ ×ˢ ({(-1 : ℝ)} : Set ℝ))).map Prod.fst) s := by
    rw [hsum]; rfl
  have h2 : (μ.map Prod.fst) s =
      ((μ.restrict (Set.univ ×ˢ ({(1 : ℝ)} : Set ℝ))).map Prod.fst) s +
      ((μ.map Prod.fst).withDensity (fun x => ENNReal.ofReal (1 - condEta μ x))) s := by
    conv_lhs => rw [← hadd_dens, ← hpos]
    rfl
  have hfin : ((μ.restrict (Set.univ ×ˢ ({(1 : ℝ)} : Set ℝ))).map Prod.fst) s ≠ ⊤ := by
    have hle := map_pos_le_map_fst hsupp
    exact ne_top_of_le_ne_top (measure_ne_top (μ.map Prod.fst) s) (hle s)
  exact (ENNReal.add_right_inj hfin).mp (h1.symm.trans h2)

theorem integral_disintegrate {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure μ]
    (hsupp : IsSupportedOn X μ) {g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hg_meas : Measurable g) (hg_int : Integrable g μ) :
    Integrable (fun x => condEta μ x * g (x, 1)) (μ.map Prod.fst) ∧
    Integrable (fun x => (1 - condEta μ x) * g (x, -1)) (μ.map Prod.fst) ∧
    ∫ p, g p ∂μ =
      ∫ x, (condEta μ x * g (x, 1) + (1 - condEta μ x) * g (x, -1)) ∂(μ.map Prod.fst) := by
  have hprobX : IsProbabilityMeasure (μ.map Prod.fst) :=
    ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ]; simp⟩
  let μ₁ := μ.restrict (Set.univ ×ˢ ({(1 : ℝ)} : Set ℝ))
  let μ₂ := μ.restrict (Set.univ ×ˢ ({(-1 : ℝ)} : Set ℝ))
  have hdecomp : μ = μ₁ + μ₂ := measure_eq_restrict_pos_add_neg hsupp
  have hint1 : Integrable g μ₁ := hg_int.restrict
  have hint2 : Integrable g μ₂ := hg_int.restrict
  have hm1 : MeasurableSet (Set.univ ×ˢ ({(1 : ℝ)} : Set ℝ) :
      Set (EuclideanSpace ℝ (Fin d) × ℝ)) :=
    MeasurableSet.univ.prod (measurableSet_singleton 1)
  have hm2 : MeasurableSet (Set.univ ×ˢ ({(-1 : ℝ)} : Set ℝ) :
      Set (EuclideanSpace ℝ (Fin d) × ℝ)) :=
    MeasurableSet.univ.prod (measurableSet_singleton (-1))
  have hae1 : (fun p : EuclideanSpace ℝ (Fin d) × ℝ => g p) =ᵐ[μ₁] (fun p => g (p.1, 1)) := by
    have hmem : ∀ᵐ p ∂μ₁, p ∈ (Set.univ ×ˢ ({(1 : ℝ)} : Set ℝ)) := ae_restrict_mem hm1
    filter_upwards [hmem] with p hp
    have hp2 : p.2 = 1 := hp.2
    conv_lhs => rw [show p = (p.1, p.2) from rfl, hp2]
  have hae2 : (fun p : EuclideanSpace ℝ (Fin d) × ℝ => g p) =ᵐ[μ₂] (fun p => g (p.1, -1)) := by
    have hmem : ∀ᵐ p ∂μ₂, p ∈ (Set.univ ×ˢ ({(-1 : ℝ)} : Set ℝ)) := ae_restrict_mem hm2
    filter_upwards [hmem] with p hp
    have hp2 : p.2 = -1 := hp.2
    conv_lhs => rw [show p = (p.1, p.2) from rfl, hp2]
  have hg1_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) => g (x, 1)) :=
    hg_meas.comp (measurable_id.prodMk measurable_const)
  have hg2_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) => g (x, -1)) :=
    hg_meas.comp (measurable_id.prodMk measurable_const)
  have hint1_map : Integrable (fun x => g (x, 1)) (μ₁.map Prod.fst) := by
    rw [integrable_map_measure hg1_meas.aestronglyMeasurable measurable_fst.aemeasurable]
    exact hint1.congr hae1
  have hint2_map : Integrable (fun x => g (x, -1)) (μ₂.map Prod.fst) := by
    rw [integrable_map_measure hg2_meas.aestronglyMeasurable measurable_fst.aemeasurable]
    exact hint2.congr hae2
  have hpos_dens := map_pos_eq_withDensity hsupp
  have hneg_dens := map_neg_eq_withDensity hsupp
  have hint1_w : Integrable (fun x => condEta μ x * g (x, 1)) (μ.map Prod.fst) := by
    rw [hpos_dens, integrable_withDensity_iff_integrable_smul'
      (Measurable.ennreal_ofReal (condEta_measurable μ))
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hint1_map
    refine hint1_map.congr ?_
    filter_upwards [condEta_ae_mem_Icc hsupp] with x hx
    simp only [smul_eq_mul, ENNReal.toReal_ofReal hx.1]
  have hint2_w : Integrable (fun x => (1 - condEta μ x) * g (x, -1)) (μ.map Prod.fst) := by
    rw [hneg_dens, integrable_withDensity_iff_integrable_smul'
      (Measurable.ennreal_ofReal (show Measurable (fun x => 1 - condEta μ x) from measurable_const.sub (condEta_measurable μ)))
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hint2_map
    refine hint2_map.congr ?_
    filter_upwards [condEta_ae_mem_Icc hsupp] with x hx
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hx.2)]
  refine ⟨hint1_w, hint2_w, ?_⟩
  have hI1 : ∫ p, g p ∂μ₁ = ∫ x, condEta μ x * g (x, 1) ∂(μ.map Prod.fst) := by
    rw [integral_congr_ae hae1, ← integral_map measurable_fst.aemeasurable hg1_meas.aestronglyMeasurable,
      hpos_dens, integral_withDensity_eq_integral_toReal_smul
        (Measurable.ennreal_ofReal (condEta_measurable μ))
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [condEta_ae_mem_Icc hsupp] with x hx
    simp only [smul_eq_mul, ENNReal.toReal_ofReal hx.1]
  have hI2 : ∫ p, g p ∂μ₂ = ∫ x, (1 - condEta μ x) * g (x, -1) ∂(μ.map Prod.fst) := by
    rw [integral_congr_ae hae2, ← integral_map measurable_fst.aemeasurable hg2_meas.aestronglyMeasurable,
      hneg_dens, integral_withDensity_eq_integral_toReal_smul
        (Measurable.ennreal_ofReal (show Measurable (fun x => 1 - condEta μ x) from measurable_const.sub (condEta_measurable μ)))
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [condEta_ae_mem_Icc hsupp] with x hx
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hx.2)]
  calc ∫ p, g p ∂μ = ∫ p, g p ∂(μ₁ + μ₂) := by rw [← hdecomp]
    _ = (∫ p, g p ∂μ₁) + (∫ p, g p ∂μ₂) := integral_add_measure hint1 hint2
    _ = (∫ x, condEta μ x * g (x, 1) ∂(μ.map Prod.fst)) +
        (∫ x, (1 - condEta μ x) * g (x, -1) ∂(μ.map Prod.fst)) := by rw [hI1, hI2]
    _ = ∫ x, (condEta μ x * g (x, 1) + (1 - condEta μ x) * g (x, -1)) ∂(μ.map Prod.fst) :=
        (integral_add hint1_w hint2_w).symm

theorem measureReal_disintegrate {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure μ]
    (hsupp : IsSupportedOn X μ) {S : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (hS : MeasurableSet S) :
    μ.real S = ∫ x, (condEta μ x * (if (x, (1 : ℝ)) ∈ S then 1 else 0) +
      (1 - condEta μ x) * (if (x, (-1 : ℝ)) ∈ S then 1 else 0)) ∂(μ.map Prod.fst) := by
  have hg_meas : Measurable (S.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hS
  have hg_int : Integrable (S.indicator (fun _ => (1 : ℝ))) μ := (integrable_const (1 : ℝ)).indicator hS
  have hdis := (integral_disintegrate hsupp hg_meas hg_int).2.2
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one] at hdis
  rw [hdis]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [Set.indicator]

theorem natRisk_eq_integral {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure μ]
    (hsupp : IsSupportedOn X μ) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) :
    natRisk μ f = ∫ x, (if 0 < f x then 1 - condEta μ x
      else if f x < 0 then condEta μ x else 1) ∂(μ.map Prod.fst) := by
  unfold natRisk
  have hS : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 * p.2 ≤ 0} :=
    measurableSet_le ((hf.comp measurable_fst).mul measurable_snd) measurable_const
  rw [measureReal_disintegrate hsupp hS]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  change condEta μ x * (if f x * 1 ≤ 0 then 1 else 0) +
      (1 - condEta μ x) * (if f x * (-1) ≤ 0 then 1 else 0) = _
  by_cases hpos : 0 < f x
  · have h1 : ¬ (f x * 1 ≤ 0) := by linarith
    have h2 : f x * (-1) ≤ 0 := by linarith
    rw [if_neg h1, if_pos h2, if_pos hpos]; ring
  · by_cases hneg : f x < 0
    · have h1 : f x * 1 ≤ 0 := by linarith
      have h2 : ¬ (f x * (-1) ≤ 0) := by linarith
      rw [if_pos h1, if_neg h2, if_neg hpos, if_pos hneg]; ring
    · have h0 : f x = 0 := le_antisymm (le_of_not_gt hpos) (le_of_not_gt hneg)
      simp only [h0, lt_irrefl, ite_false, zero_mul, le_refl, ite_true, mul_one]
      ring

theorem natRiskSign_eq_integral {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure μ]
    (hsupp : IsSupportedOn X μ) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) :
    natRiskSign μ f = ∫ x, (if 0 ≤ f x then 1 - condEta μ x else condEta μ x) ∂(μ.map Prod.fst) := by
  unfold natRiskSign
  have hsf : Measurable (fun x : EuclideanSpace ℝ (Fin d) => sign0 (f x)) := by
    unfold sign0
    exact Measurable.ite (measurableSet_le measurable_const hf) measurable_const measurable_const
  have hS : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × ℝ | sign0 (f p.1) ≠ p.2} :=
    (measurableSet_eq_fun (hsf.comp measurable_fst) measurable_snd).compl
  rw [measureReal_disintegrate hsupp hS]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Set.mem_ofPred_eq]
  unfold sign0
  by_cases hge : 0 ≤ f x
  · have hne : (1 : ℝ) ≠ -1 := by norm_num
    simp [hge, hne]
  · have hne : (-1 : ℝ) ≠ 1 := by norm_num
    simp [hge, hne]

theorem natRiskStar_eq_integral {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure μ]
    (hsupp : IsSupportedOn X μ) :
    natRiskStar μ = ∫ x, min (condEta μ x) (1 - condEta μ x) ∂(μ.map Prod.fst) := by
  have hprobX : IsProbabilityMeasure (μ.map Prod.fst) :=
    ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ]; simp⟩
  have hmin_int : Integrable (fun x => min (condEta μ x) (1 - condEta μ x)) (μ.map Prod.fst) := by
    have hm : Measurable (fun x => min (condEta μ x) (1 - condEta μ x)) :=
      (condEta_measurable μ).min (measurable_const.sub (condEta_measurable μ))
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    filter_upwards [condEta_ae_mem_Icc hsupp] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min hx.1 (sub_nonneg.mpr hx.2))]
    exact (min_le_left _ _).trans hx.2
  let fstar : EuclideanSpace ℝ (Fin d) → ℝ := fun x => if (1 / 2 : ℝ) ≤ condEta μ x then 1 else -1
  have hfstar_meas : Measurable fstar :=
    Measurable.ite (measurableSet_le measurable_const (condEta_measurable μ))
      measurable_const measurable_const
  have hfstar_val : natRisk μ fstar = ∫ x, min (condEta μ x) (1 - condEta μ x) ∂(μ.map Prod.fst) := by
    rw [natRisk_eq_integral hsupp hfstar_meas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp [fstar]
    by_cases h : (1 / 2 : ℝ) ≤ condEta μ x
    · simp only [h, ite_true]
      have h1 : (0 : ℝ) < 1 := by norm_num
      simp only [h1, ite_true]
      exact (min_eq_right (by linarith)).symm
    · simp only [h, ite_false]
      have h1 : ¬ ((0 : ℝ) < -1) := by norm_num
      have h2 : (-1 : ℝ) < 0 := by norm_num
      simp only [h1, ite_false, h2, ite_true]
      exact (min_eq_left (by linarith)).symm
  apply le_antisymm
  · rw [← hfstar_val]
    refine csInf_le ⟨0, by rintro _ ⟨g, _, rfl⟩; exact measureReal_nonneg⟩
      ⟨fstar, hfstar_meas, rfl⟩
  · refine le_csInf ⟨natRisk μ fstar, fstar, hfstar_meas, rfl⟩ ?_
    rintro _ ⟨g, hg_meas, rfl⟩
    rw [natRisk_eq_integral hsupp hg_meas]
    have hg_int : Integrable (fun x => if 0 < g x then 1 - condEta μ x
        else if g x < 0 then condEta μ x else 1) (μ.map Prod.fst) := by
      have hm : Measurable (fun x => if 0 < g x then 1 - condEta μ x
          else if g x < 0 then condEta μ x else 1) :=
        Measurable.ite (measurableSet_lt measurable_const hg_meas)
          (measurable_const.sub (condEta_measurable μ))
          (Measurable.ite (measurableSet_lt hg_meas measurable_const)
            (condEta_measurable μ) measurable_const)
      refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
      filter_upwards [condEta_ae_mem_Icc hsupp] with x hx
      rw [Real.norm_eq_abs]
      split_ifs
      · rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]; linarith [hx.1]
      · rw [abs_of_nonneg hx.1]; exact hx.2
      · norm_num
    refine integral_mono_ae hmin_int hg_int ?_
    filter_upwards [condEta_ae_mem_Icc hsupp] with x hx
    split_ifs
    · exact min_le_right _ _
    · exact min_le_left _ _
    · exact (min_le_left _ _).trans hx.2

theorem support_ae_map_fst {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (hsupp : IsSupportedOn X μ) :
    ∀ᵐ x ∂(μ.map Prod.fst), x ∈ X := by
  let N := toMeasurable μ (X ×ˢ ({(-1 : ℝ), 1} : Set ℝ))ᶜ
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable μ _
  have hN_sub : (X ×ˢ ({(-1 : ℝ), 1} : Set ℝ))ᶜ ⊆ N := subset_toMeasurable μ _
  have hN_zero : μ N = 0 := by rw [measure_toMeasurable]; exact hsupp
  let N1 : Set (EuclideanSpace ℝ (Fin d)) := (fun x => (x, (1 : ℝ))) ⁻¹' N
  let N2 : Set (EuclideanSpace ℝ (Fin d)) := (fun x => (x, (-1 : ℝ))) ⁻¹' N
  have hN1_m : MeasurableSet N1 := hN_meas.preimage (measurable_id.prodMk measurable_const)
  have hN2_m : MeasurableSet N2 := hN_meas.preimage (measurable_id.prodMk measurable_const)
  have hXc_sub : Xᶜ ⊆ N1 ∩ N2 := by
    intro x hx
    exact ⟨hN_sub fun hmem => hx hmem.1, hN_sub fun hmem => hx hmem.1⟩
  have h1 : ((μ.restrict (Set.univ ×ˢ ({(1 : ℝ)} : Set ℝ))).map Prod.fst) (N1 ∩ N2) = 0 := by
    rw [Measure.map_apply measurable_fst (hN1_m.inter hN2_m),
      Measure.restrict_apply ((hN1_m.inter hN2_m).preimage measurable_fst)]
    refine measure_mono_null (fun p hp => ?_) hN_zero
    have hp2 : p.2 = 1 := hp.2.2
    have hpN1 : (p.1, (1 : ℝ)) ∈ N := hp.1.1
    rwa [← hp2] at hpN1
  have h2 : ((μ.restrict (Set.univ ×ˢ ({(-1 : ℝ)} : Set ℝ))).map Prod.fst) (N1 ∩ N2) = 0 := by
    rw [Measure.map_apply measurable_fst (hN1_m.inter hN2_m),
      Measure.restrict_apply ((hN1_m.inter hN2_m).preimage measurable_fst)]
    refine measure_mono_null (fun p hp => ?_) hN_zero
    have hp2 : p.2 = -1 := hp.2.2
    have hpN2 : (p.1, (-1 : ℝ)) ∈ N := hp.1.2
    rwa [← hp2] at hpN2
  rw [ae_iff]
  refine measure_mono_null hXc_sub ?_
  rw [map_fst_eq_pos_add_neg hsupp, Measure.coe_add, Pi.add_apply, h1, h2, add_zero]

theorem robRisk_eq_integral {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {ε : ℝ} (hε : 0 ≤ ε)
    {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure μ]
    (hsupp : IsSupportedOn X μ) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hbdy_meas : MeasurableSet (boundaryNbhd X ε f)) :
    robRisk X ε μ f =
      ∫ x, (if x ∈ boundaryNbhd X ε f then 1
        else if 0 < f x then 1 - condEta μ x
        else if f x < 0 then condEta μ x else 1) ∂(μ.map Prod.fst) := by
  let B := boundaryNbhd X ε f
  let S_rob : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    {p | p.1 ∈ B ∨ (p.1 ∉ B ∧ f p.1 * p.2 ≤ 0)}
  have hS_rob_meas : MeasurableSet S_rob :=
    (hbdy_meas.preimage measurable_fst).union
      ((hbdy_meas.compl.preimage measurable_fst).inter
        (measurableSet_le ((hf_meas.comp measurable_fst).mul measurable_snd) measurable_const))
  have hae_iff : ∀ᵐ p ∂μ,
      p ∈ {p : EuclideanSpace ℝ (Fin d) × ℝ | ∃ x' ∈ ballIn X ε p.1, f x' * p.2 ≤ 0} ↔
      p ∈ S_rob := by
    filter_upwards [support_ae hsupp] with p hp
    rcases hp with ⟨hpX, hpy⟩
    change (∃ x' ∈ ballIn X ε p.1, f x' * p.2 ≤ 0) ↔ (p.1 ∈ B ∨ (p.1 ∉ B ∧ f p.1 * p.2 ≤ 0))
    by_cases hpB : p.1 ∈ B
    · simp only [hpB, true_or, iff_true]
      rcases hpB with ⟨_, x', hx', hmul⟩
      by_cases hfx0 : f p.1 = 0
      · exact ⟨p.1, ⟨hpX, by simp [hε]⟩, by simp [hfx0]⟩
      · rcases lt_or_gt_of_ne hfx0 with hfx_neg | hfx_pos
        · have hfx'_ge : 0 ≤ f x' := by nlinarith
          rcases hpy with hy1 | hym1
          · exact ⟨p.1, ⟨hpX, by simp [hε]⟩, by rw [hy1]; linarith⟩
          · exact ⟨x', hx', by rw [hym1]; linarith⟩
        · have hfx'_le : f x' ≤ 0 := by nlinarith
          rcases hpy with hy1 | hym1
          · exact ⟨x', hx', by rw [hy1]; linarith⟩
          · exact ⟨p.1, ⟨hpX, by simp [hε]⟩, by rw [hym1]; linarith⟩
    · simp only [hpB, false_or, not_false_eq_true, true_and]
      have hall_pos : ∀ x' ∈ ballIn X ε p.1, 0 < f p.1 * f x' := by
        intro x' hx'
        by_contra hle; push Not at hle
        exact hpB ⟨hpX, x', hx', hle⟩
      have hfx_ne : f p.1 ≠ 0 := by
        intro h0; have := hall_pos p.1 ⟨hpX, by simp [hε]⟩; simp [h0] at this
      constructor
      · rintro ⟨x', hx', hle⟩
        have hpos := hall_pos x' hx'
        rcases lt_or_gt_of_ne hfx_ne with hneg | hposf
        · have : f x' < 0 := by nlinarith
          rcases hpy with hy1 | hym1
          · rw [hy1]; linarith
          · rw [hym1] at hle; linarith
        · have : 0 < f x' := by nlinarith
          rcases hpy with hy1 | hym1
          · rw [hy1] at hle; linarith
          · rw [hym1]; linarith
      · intro hle; exact ⟨p.1, ⟨hpX, by simp [hε]⟩, hle⟩
  have hrob_eq_S : robRisk X ε μ f = μ.real S_rob := by
    unfold robRisk
    have h1 : μ ({p : EuclideanSpace ℝ (Fin d) × ℝ | ∃ x' ∈ ballIn X ε p.1, f x' * p.2 ≤ 0} \ S_rob) = 0 := by
      have hae : ∀ᵐ p ∂μ, ¬ (p ∈ {p : EuclideanSpace ℝ (Fin d) × ℝ | ∃ x' ∈ ballIn X ε p.1, f x' * p.2 ≤ 0} \ S_rob) := by
        filter_upwards [hae_iff] with p hp h; exact h.2 (hp.mp h.1)
      rw [ae_iff] at hae
      convert hae using 2; ext p; simp; tauto
    have h2 : μ (S_rob \ {p : EuclideanSpace ℝ (Fin d) × ℝ | ∃ x' ∈ ballIn X ε p.1, f x' * p.2 ≤ 0}) = 0 := by
      have hae : ∀ᵐ p ∂μ, ¬ (p ∈ S_rob \ {p : EuclideanSpace ℝ (Fin d) × ℝ | ∃ x' ∈ ballIn X ε p.1, f x' * p.2 ≤ 0}) := by
        filter_upwards [hae_iff] with p hp h; exact h.2 (hp.mpr h.1)
      rw [ae_iff] at hae
      convert hae using 2; ext p; simp
    rw [Measure.real, Measure.real, measure_congr (ae_eq_set.mpr ⟨h1, h2⟩)]
  rw [hrob_eq_S, measureReal_disintegrate hsupp hS_rob_meas]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [S_rob, Set.mem_ofPred_eq]
  change _ = if x ∈ B then 1 else if 0 < f x then 1 - condEta μ x else if f x < 0 then condEta μ x else 1
  by_cases hxB : x ∈ B
  · simp only [hxB, true_or, ite_true, mul_one]; ring
  · simp only [hxB, false_or, not_false_eq_true, true_and, ite_false]
    by_cases hpos : 0 < f x
    · have h1 : ¬ (f x ≤ 0) := by linarith
      have h2 : 0 ≤ f x := hpos.le
      simp [hpos, h1, h2]
    · by_cases hneg : f x < 0
      · have h1 : f x ≤ 0 := hneg.le
        have h2 : ¬ (0 ≤ f x) := by linarith
        simp [hpos, hneg, h1, h2]
      · have h0 : f x = 0 := le_antisymm (le_of_not_gt hpos) (le_of_not_gt hneg)
        simp [h0]

theorem prove_claim_10 : claim_10 := by
  intro d X ε hd hε μ hprob hsupp f hf_meas hbdy_meas
  have hprobX : IsProbabilityMeasure (μ.map Prod.fst) :=
    ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ]; simp⟩
  let B := boundaryNbhd X ε f
  have hsign_eta_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) =>
      sign0 (2 * condEta μ x - 1)) := by
    unfold sign0
    exact Measurable.ite
      (measurableSet_le measurable_const
        ((measurable_const.mul (condEta_measurable μ)).sub measurable_const))
      measurable_const measurable_const
  have hsign_f_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) => sign0 (f x)) := by
    unfold sign0
    exact Measurable.ite (measurableSet_le measurable_const hf_meas) measurable_const measurable_const
  have hS2_meas : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × ℝ |
      p.1 ∈ B ∧ sign0 (2 * condEta μ p.1 - 1) = p.2} :=
    (hbdy_meas.preimage measurable_fst).inter
      (measurableSet_eq_fun (hsign_eta_meas.comp measurable_fst) measurable_snd)
  have hterm2 : μ.real {p | p.1 ∈ B ∧ sign0 (2 * condEta μ p.1 - 1) = p.2} =
      ∫ x, (if x ∈ B then max (condEta μ x) (1 - condEta μ x) else 0) ∂(μ.map Prod.fst) := by
    rw [measureReal_disintegrate hsupp hS2_meas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Set.mem_ofPred_eq]
    by_cases hxB : x ∈ B
    · simp only [hxB, true_and, ite_true]
      unfold sign0
      by_cases h : (0 : ℝ) ≤ 2 * condEta μ x - 1
      · have hne : (1 : ℝ) ≠ -1 := by norm_num
        simp [h, hne]; linarith
      · have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simp [h, hne]; linarith
    · simp [hxB]
  let g1 : EuclideanSpace ℝ (Fin d) → ℝ := fun x =>
    if sign0 (f x) ≠ sign0 (2 * condEta μ x - 1) ∧ x ∉ B then |2 * condEta μ x - 1| else 0
  have hg1_meas : Measurable g1 :=
    Measurable.ite
      ((measurableSet_eq_fun hsign_f_meas hsign_eta_meas).compl.inter hbdy_meas.compl)
      (((measurable_const.mul (condEta_measurable μ)).sub measurable_const).abs)
      measurable_const
  have hterm1 : ∫ p, g1 p.1 ∂μ = ∫ x, g1 x ∂(μ.map Prod.fst) :=
    (integral_map measurable_fst.aemeasurable hg1_meas.aestronglyMeasurable).symm
  have hint_rob : Integrable (fun x => if x ∈ B then 1
      else if 0 < f x then 1 - condEta μ x
      else if f x < 0 then condEta μ x else 1) (μ.map Prod.fst) := by
    have hm : Measurable (fun x => if x ∈ B then 1
        else if 0 < f x then 1 - condEta μ x
        else if f x < 0 then condEta μ x else 1) :=
      Measurable.ite hbdy_meas measurable_const
        (Measurable.ite (measurableSet_lt measurable_const hf_meas)
          (measurable_const.sub (condEta_measurable μ))
          (Measurable.ite (measurableSet_lt hf_meas measurable_const)
            (condEta_measurable μ) measurable_const))
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    filter_upwards [condEta_ae_mem_Icc hsupp] with x hx
    rw [Real.norm_eq_abs]; split_ifs
    · norm_num
    · rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]; linarith [hx.1]
    · rw [abs_of_nonneg hx.1]; exact hx.2
    · norm_num
  have hint_min : Integrable (fun x => min (condEta μ x) (1 - condEta μ x)) (μ.map Prod.fst) := by
    have hm : Measurable (fun x => min (condEta μ x) (1 - condEta μ x)) :=
      (condEta_measurable μ).min (measurable_const.sub (condEta_measurable μ))
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    filter_upwards [condEta_ae_mem_Icc hsupp] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min hx.1 (sub_nonneg.mpr hx.2))]
    exact (min_le_left _ _).trans hx.2
  have hint_g1 : Integrable g1 (μ.map Prod.fst) := by
    refine Integrable.of_bound hg1_meas.aestronglyMeasurable 1 ?_
    filter_upwards [condEta_ae_mem_Icc hsupp] with x hx
    change |g1 x| ≤ 1; dsimp [g1]; split_ifs
    · rw [abs_abs, abs_le]; constructor <;> linarith [hx.1, hx.2]
    · norm_num
  have hint_t2 : Integrable (fun x => if x ∈ B then max (condEta μ x) (1 - condEta μ x) else 0)
      (μ.map Prod.fst) := by
    have hm : Measurable (fun x => if x ∈ B then max (condEta μ x) (1 - condEta μ x) else 0) :=
      Measurable.ite hbdy_meas ((condEta_measurable μ).max (measurable_const.sub (condEta_measurable μ)))
        measurable_const
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    filter_upwards [condEta_ae_mem_Icc hsupp] with x hx
    rw [Real.norm_eq_abs]; split_ifs
    · rw [abs_of_nonneg (le_max_of_le_left hx.1)]
      exact max_le hx.2 (by linarith [hx.1])
    · norm_num
  rw [robRisk_eq_integral hε hsupp hf_meas hbdy_meas, natRiskStar_eq_integral hsupp,
    ← integral_sub hint_rob hint_min]
  change _ = (∫ p, g1 p.1 ∂μ) + _
  rw [hterm1, hterm2, ← integral_add hint_g1 hint_t2]
  refine integral_congr_ae ?_
  filter_upwards [support_ae_map_fst hsupp, condEta_ae_mem_Icc hsupp] with x hxX hη
  by_cases hxB : x ∈ B
  · simp only [hxB, ite_true, g1, not_true_eq_false, and_false, ite_false, zero_add]
    rcases le_total (condEta μ x) (1 - condEta μ x) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hle, max_eq_left hle]; ring
  · have hfx_ne : f x ≠ 0 := by
      intro h0
      exact hxB ⟨hxX, x, ⟨hxX, by simp [hε]⟩, by simp [h0]⟩
    simp only [hxB, ite_false, g1, not_false_eq_true, and_true, add_zero]
    rcases lt_or_gt_of_ne hfx_ne with hneg | hpos
    · have h1 : ¬ (0 < f x) := not_lt_of_ge hneg.le
      simp only [h1, ite_false, hneg, ite_true]
      unfold sign0
      have hsf : ¬ ((0 : ℝ) ≤ f x) := not_le_of_gt hneg
      simp only [hsf, ite_false]
      by_cases h2 : (0 : ℝ) ≤ 2 * condEta μ x - 1
      · have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simp only [h2, ite_true, hne, ne_eq, not_false_eq_true, abs_of_nonneg h2]
        rw [min_eq_right (by linarith)]; ring
      · simp only [h2, ite_false, ne_eq, not_true_eq_false]
        rw [min_eq_left (by linarith), sub_self]
    · simp only [hpos, ite_true]
      unfold sign0
      have hsf : (0 : ℝ) ≤ f x := hpos.le
      simp only [hsf, ite_true]
      by_cases h2 : (0 : ℝ) ≤ 2 * condEta μ x - 1
      · simp only [h2, ite_true, ne_eq, not_true_eq_false, ite_false]
        rw [min_eq_right (by linarith)]; ring
      · have hne : (1 : ℝ) ≠ -1 := by norm_num
        simp only [h2, ite_false, hne, ne_eq, not_false_eq_true, ite_true,
          abs_of_neg (lt_of_not_ge h2)]
        rw [min_eq_left (by linarith)]; ring

theorem optCondRisk_continuousWithinAt_one {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) :
    ContinuousWithinAt (optCondRisk φ) (Set.Iic 1) 1 := by
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have h1_mem : (1 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hinf_lt : optCondRisk φ 1 < optCondRisk φ 1 + ε / 2 := by linarith
  obtain ⟨r, ⟨α, rfl⟩, hα⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hinf_lt
  have hC_cont : ContinuousAt (fun η => condPhiRisk φ η α) 1 := by unfold condPhiRisk; fun_prop
  rw [Metric.continuousAt_iff] at hC_cont
  obtain ⟨δ, hδ, hclose⟩ := hC_cont (ε / 2) (by linarith)
  refine ⟨min δ 1, by positivity, ?_⟩
  intro η hη1 hdist
  have hη_le : η ≤ 1 := hη1
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hη_le)] at hdist
  have hη_ge : 0 ≤ η := by linarith [hdist.trans_le (min_le_right _ _)]
  have hη_icc : η ∈ Set.Icc (0 : ℝ) 1 := ⟨hη_ge, hη_le⟩
  have hdist_δ : dist η 1 < δ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hη_le)]
    exact hdist.trans_le (min_le_left _ _)
  have hc := hclose hdist_δ
  rw [Real.dist_eq] at hc
  have hlow : optCondRisk φ 1 ≤ optCondRisk φ η := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨β, rfl⟩
    have h1 : optCondRisk φ 1 ≤ φ β := by
      have := optCondRisk_le hφ h1_mem β
      unfold condPhiRisk at this; linarith
    have h2 : optCondRisk φ 1 ≤ φ (-β) := by
      have := optCondRisk_le hφ h1_mem (-β)
      unfold condPhiRisk at this; linarith
    unfold condPhiRisk
    nlinarith [hη_ge, hη_le]
  have hhi : optCondRisk φ η < optCondRisk φ 1 + ε := by
    have hle := optCondRisk_le hφ hη_icc α
    have hc2 := (abs_lt.mp hc).2
    linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]
  linarith

theorem optCondRisk_continuousOn {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) :
    ContinuousOn (optCondRisk φ) (Set.Icc (0 : ℝ) 1) := by
  have h1 := optCondRisk_continuousWithinAt_one hφ
  have h0 : ContinuousWithinAt (optCondRisk φ) (Set.Ici 0) 0 := by
    have hcomp : ContinuousWithinAt (fun η => optCondRisk φ (1 - η)) (Set.Ici 0) 0 := by
      have hsub_c : ContinuousWithinAt (fun η : ℝ => 1 - η) (Set.Ici 0) 0 :=
        (continuous_const.sub continuous_id).continuousWithinAt
      have h1' : ContinuousWithinAt (optCondRisk φ) (Set.Iic 1) (1 - (0 : ℝ)) := by simpa using h1
      refine h1'.comp hsub_c ?_
      intro η hη; change 1 - η ≤ 1; linarith [Set.mem_Ici.mp hη]
    refine hcomp.congr (fun η _ => (optCondRisk_symm φ η).symm) (optCondRisk_symm φ 0).symm
  exact (optCondRisk_concaveOn hφ).continuousOn_Icc h0 h1

theorem optCondRisk_clamp_ae_eq {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure μ]
    (hsupp : IsSupportedOn X μ) (φ : ℝ → ℝ) :
    (fun x => optCondRisk φ (condEta μ x)) =ᵐ[μ.map Prod.fst]
      (fun x => optCondRisk φ (max 0 (min 1 (condEta μ x)))) := by
  filter_upwards [condEta_ae_mem_Icc hsupp] with x hx
  rw [min_eq_right hx.2, max_eq_right hx.1]

theorem optCondRisk_integrable {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure μ]
    (hsupp : IsSupportedOn X μ) {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) :
    Integrable (fun x => optCondRisk φ (condEta μ x)) (μ.map Prod.fst) := by
  have hprobX : IsProbabilityMeasure (μ.map Prod.fst) :=
    ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ]; simp⟩
  have hc : Continuous (fun t : ℝ => optCondRisk φ (max 0 (min 1 t))) :=
    (optCondRisk_continuousOn hφ).comp_continuous (by fun_prop)
      (fun t => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)
  have hm : Measurable (fun x => optCondRisk φ (max 0 (min 1 (condEta μ x)))) :=
    hc.measurable.comp (condEta_measurable μ)
  have hint_clamp : Integrable (fun x => optCondRisk φ (max 0 (min 1 (condEta μ x)))) (μ.map Prod.fst) := by
    refine Integrable.of_bound hm.aestronglyMeasurable (φ 0) ?_
    refine Filter.Eventually.of_forall fun x => ?_
    have hmem : max 0 (min 1 (condEta μ x)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (optCondRisk_nonneg hφ hmem)]
    have hle := optCondRisk_le hφ hmem 0
    unfold condPhiRisk at hle; rw [neg_zero] at hle; linarith
  exact hint_clamp.congr (optCondRisk_clamp_ae_eq hsupp φ).symm

theorem phiRiskStar_le_integral_optCondRisk_clean {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure μ]
    (hsupp : IsSupportedOn X μ) {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) (hφ_meas : Measurable φ) :
    phiRiskStar μ φ ≤ ∫ x, optCondRisk φ (condEta μ x) ∂(μ.map Prod.fst) := by
  have hprobX : IsProbabilityMeasure (μ.map Prod.fst) :=
    ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ]; simp⟩
  have hH_cont : ContinuousOn (optCondRisk φ) (Set.Icc (0 : ℝ) 1) := optCondRisk_continuousOn hφ
  have hH_int : Integrable (fun x => optCondRisk φ (condEta μ x)) (μ.map Prod.fst) :=
    optCondRisk_integrable hsupp hφ
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hex_nbhd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ (U : Set ℝ) (α : ℝ),
      IsOpen U ∧ t ∈ U ∧ ∀ η ∈ U ∩ Set.Icc (0 : ℝ) 1, condPhiRisk φ η α ≤ optCondRisk φ η + δ := by
    intro t ht
    obtain ⟨r, ⟨α, rfl⟩, hα⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _)
      (show optCondRisk φ t < optCondRisk φ t + δ / 2 by linarith)
    have hC_cont : ContinuousOn (fun η => condPhiRisk φ η α) (Set.Icc (0 : ℝ) 1) := by
      unfold condPhiRisk; fun_prop
    have hdiff_cont : ContinuousOn (fun η => condPhiRisk φ η α - optCondRisk φ η) (Set.Icc (0 : ℝ) 1) :=
      hC_cont.sub hH_cont
    have hlt_t : condPhiRisk φ t α - optCondRisk φ t < δ := by linarith
    have hnhds : (fun η => condPhiRisk φ η α - optCondRisk φ η) ⁻¹' Set.Iio δ ∈
        nhdsWithin t (Set.Icc (0 : ℝ) 1) :=
      (hdiff_cont t ht).preimage_mem_nhdsWithin (Iio_mem_nhds hlt_t)
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hnhds
    obtain ⟨V, hV_nhds, hV_sub⟩ := hnhds
    obtain ⟨U, hUV, hU_open, htU⟩ := mem_nhds_iff.mp hV_nhds
    refine ⟨U, α, hU_open, htU, fun η hη => ?_⟩
    have hlt : condPhiRisk φ η α - optCondRisk φ η < δ := hV_sub ⟨hUV hη.1, hη.2⟩
    linarith
  choose U α hU_open htU hU_bound using hex_nbhd
  have hcover : Set.Icc (0 : ℝ) 1 ⊆ ⋃ t : Set.Icc (0 : ℝ) 1, U t.1 t.2 := by
    intro t ht
    exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, htU t ht⟩
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover (fun t : Set.Icc (0 : ℝ) 1 => U t.1 t.2)
    (fun t => hU_open t.1 t.2) hcover
  let L : List (Set.Icc (0 : ℝ) 1) := s.toList
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x =>
    L.foldr (fun t acc => if condEta μ x ∈ U t.1 t.2 then α t.1 t.2 else acc) 0
  have hg_meas : Measurable g := by
    have hfold : ∀ (l : List (Set.Icc (0 : ℝ) 1)),
        Measurable (fun x => l.foldr (fun t acc => if condEta μ x ∈ U t.1 t.2 then α t.1 t.2 else acc) 0) := by
      intro l
      induction l with
      | nil => exact measurable_const
      | cons hd tl ih =>
        dsimp [List.foldr]
        exact Measurable.ite ((hU_open hd.1 hd.2).measurableSet.preimage (condEta_measurable μ))
          measurable_const ih
    exact hfold L
  have hg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ p : EuclideanSpace ℝ (Fin d) × ℝ,
      p.2 = 1 ∨ p.2 = -1 → φ (g p.1 * p.2) ≤ M := by
    have hfold_bdd : ∀ (l : List (Set.Icc (0 : ℝ) 1)),
        ∃ M : ℝ, 0 ≤ M ∧ ∀ x : EuclideanSpace ℝ (Fin d),
          φ ((l.foldr (fun t acc => if condEta μ x ∈ U t.1 t.2 then α t.1 t.2 else acc) 0) * 1) ≤ M ∧
          φ ((l.foldr (fun t acc => if condEta μ x ∈ U t.1 t.2 then α t.1 t.2 else acc) 0) * (-1)) ≤ M := by
      intro l
      induction l with
      | nil =>
        refine ⟨φ 0, hφ 0, fun _ => by simp⟩
      | cons hd tl ih =>
        rcases ih with ⟨M, hM0, hM⟩
        refine ⟨max M (max (φ (α hd.1 hd.2)) (φ (-α hd.1 hd.2))), le_max_of_le_left hM0, fun x => ?_⟩
        dsimp [List.foldr]
        split_ifs
        · constructor
          · rw [mul_one]; exact (le_max_left _ _).trans (le_max_right _ _)
          · rw [mul_neg_one]; exact (le_max_right _ _).trans (le_max_right _ _)
        · exact ⟨(hM x).1.trans (le_max_left _ _), (hM x).2.trans (le_max_left _ _)⟩
    rcases hfold_bdd L with ⟨M, hM0, hM⟩
    refine ⟨M, hM0, fun p hp => ?_⟩
    rcases hp with h1 | hm1
    · rw [h1]; exact (hM p.1).1
    · rw [hm1]; exact (hM p.1).2
  rcases hg_bdd with ⟨M, hM0, hM⟩
  have hphi_g_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ => φ (g p.1 * p.2)) :=
    hφ_meas.comp ((hg_meas.comp measurable_fst).mul measurable_snd)
  have hphi_g_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ => φ (g p.1 * p.2)) μ := by
    refine Integrable.of_bound hphi_g_meas.aestronglyMeasurable M ?_
    filter_upwards [support_ae hsupp] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ _)]
    exact hM p hp.2
  have hfold_bound : ∀ (l : List (Set.Icc (0 : ℝ) 1)) (x : EuclideanSpace ℝ (Fin d)),
      condEta μ x ∈ Set.Icc (0 : ℝ) 1 →
      (∃ t ∈ l, condEta μ x ∈ U t.1 t.2) →
      condPhiRisk φ (condEta μ x)
        (l.foldr (fun t acc => if condEta μ x ∈ U t.1 t.2 then α t.1 t.2 else acc) 0) ≤
        optCondRisk φ (condEta μ x) + δ := by
    intro l
    induction l with
    | nil => intro x _ hex; rcases hex with ⟨_, hmem, _⟩; cases hmem
    | cons hd tl ih =>
      intro x hx hex
      dsimp [List.foldr]
      by_cases hhd : condEta μ x ∈ U hd.1 hd.2
      · simp only [hhd, ite_true]
        exact hU_bound hd.1 hd.2 (condEta μ x) ⟨hhd, hx⟩
      · simp only [hhd, ite_false]
        rcases hex with ⟨t, ht_mem, htU⟩
        rcases List.mem_cons.mp ht_mem with rfl | htl
        · exact absurd htU hhd
        · exact ih x hx ⟨t, htl, htU⟩
  have hpt_ae : ∀ᵐ x ∂(μ.map Prod.fst),
      condPhiRisk φ (condEta μ x) (g x) ≤ optCondRisk φ (condEta μ x) + δ := by
    filter_upwards [condEta_ae_mem_Icc hsupp] with x hx
    have hmem_cov := hs hx
    simp only [Set.mem_iUnion] at hmem_cov
    rcases hmem_cov with ⟨t, hts, htU⟩
    exact hfold_bound L x hx ⟨t, Finset.mem_toList.mpr hts, htU⟩
  have hdis := integral_disintegrate hsupp hphi_g_meas hphi_g_int
  have hphi_g_eq : phiRisk μ φ g = ∫ x, condPhiRisk φ (condEta μ x) (g x) ∂(μ.map Prod.fst) := by
    unfold phiRisk
    rw [hdis.2.2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    unfold condPhiRisk; simp
  have hC_int : Integrable (fun x => condPhiRisk φ (condEta μ x) (g x)) (μ.map Prod.fst) := by
    have hsum := hdis.1.add hdis.2.1
    refine hsum.congr (Filter.Eventually.of_forall fun x => ?_)
    unfold condPhiRisk; simp
  have hle_star : phiRiskStar μ φ ≤ phiRisk μ φ g := by
    refine csInf_le ⟨0, ?_⟩ ⟨g, hg_meas, hphi_g_int, rfl⟩
    rintro _ ⟨g', _, _, rfl⟩
    exact integral_nonneg fun p => hφ _
  have hint_le : phiRisk μ φ g ≤ (∫ x, optCondRisk φ (condEta μ x) ∂(μ.map Prod.fst)) + δ := by
    rw [hphi_g_eq]
    have hle := integral_mono_ae hC_int (hH_int.add (integrable_const δ)) hpt_ae
    change ∫ x, condPhiRisk φ (condEta μ x) (g x) ∂(μ.map Prod.fst) ≤
      ∫ x, (optCondRisk φ (condEta μ x) + δ) ∂(μ.map Prod.fst) at hle
    rw [integral_add hH_int (integrable_const δ), integral_const, probReal_univ, one_smul] at hle
    exact hle
  exact hle_star.trans hint_le

theorem prove_claim_3 : claim_3 := by
  intro d X ε hd hε φ hφ hφ0 hφ_anti hcal μ hprob hsupp f hf_meas hbdy_meas hint_phi
    lam hlam hbdd_sup hint_sup
  have hprobX : IsProbabilityMeasure (μ.map Prod.fst) :=
    ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ]; simp⟩
  have hφ_meas : Measurable φ := hφ_anti.measurable
  -- Step 1: robRiskSign ≤ natRiskSign + bdyRiskSign
  have hdecomp : robRiskSign X ε μ f ≤ natRiskSign μ f + bdyRiskSign X ε μ f := by
    unfold robRiskSign natRiskSign bdyRiskSign
    have hsub : {p : EuclideanSpace ℝ (Fin d) × ℝ | ∃ x' ∈ ballIn X ε p.1, sign0 (f x') ≠ p.2} ⊆
        ({p | sign0 (f p.1) ≠ p.2} ∪ {p | p.1 ∈ boundaryNbhd X ε f ∧ sign0 (f p.1) = p.2}) ∪
        (X ×ˢ ({(-1 : ℝ), 1} : Set ℝ))ᶜ := by
      intro p hp
      by_cases hpX : p ∈ X ×ˢ ({(-1 : ℝ), 1} : Set ℝ)
      · left
        by_cases hnat : sign0 (f p.1) ≠ p.2
        · exact Or.inl hnat
        · right
          push Not at hnat
          refine ⟨?_, hnat⟩
          rcases hp with ⟨x', hx', hne⟩
          refine ⟨hpX.1, x', hx', ?_⟩
          unfold sign0 at hnat hne
          by_cases hfx : 0 ≤ f p.1 <;> by_cases hfx' : 0 ≤ f x'
          · simp only [hfx, ite_true] at hnat; simp only [hfx', ite_true] at hne; exact absurd hnat hne
          · push Not at hfx'; exact mul_nonpos_of_nonneg_of_nonpos hfx hfx'.le
          · push Not at hfx; exact mul_nonpos_of_nonpos_of_nonneg hfx.le hfx'
          · simp only [hfx, ite_false] at hnat; simp only [hfx', ite_false] at hne; exact absurd hnat hne
      · right; exact hpX
    have hμ_le : μ {p | ∃ x' ∈ ballIn X ε p.1, sign0 (f x') ≠ p.2} ≤
        μ {p | sign0 (f p.1) ≠ p.2} + μ {p | p.1 ∈ boundaryNbhd X ε f ∧ sign0 (f p.1) = p.2} := by
      calc μ {p | ∃ x' ∈ ballIn X ε p.1, sign0 (f x') ≠ p.2}
          ≤ μ (({p | sign0 (f p.1) ≠ p.2} ∪
              {p | p.1 ∈ boundaryNbhd X ε f ∧ sign0 (f p.1) = p.2}) ∪
              (X ×ˢ ({(-1 : ℝ), 1} : Set ℝ))ᶜ) := measure_mono hsub
        _ ≤ μ ({p | sign0 (f p.1) ≠ p.2} ∪
              {p | p.1 ∈ boundaryNbhd X ε f ∧ sign0 (f p.1) = p.2}) +
              μ (X ×ˢ ({(-1 : ℝ), 1} : Set ℝ))ᶜ := measure_union_le _ _
        _ = μ ({p | sign0 (f p.1) ≠ p.2} ∪
              {p | p.1 ∈ boundaryNbhd X ε f ∧ sign0 (f p.1) = p.2}) := by rw [hsupp, add_zero]
        _ ≤ μ {p | sign0 (f p.1) ≠ p.2} +
              μ {p | p.1 ∈ boundaryNbhd X ε f ∧ sign0 (f p.1) = p.2} := measure_union_le _ _
    have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) hμ_le
    rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hreal
    exact hreal
  -- Step 2: natRiskSign - natRiskStar ≤ psiInv φ (phiRisk - phiRiskStar)
  have hcal_bound : natRiskSign μ f - natRiskStar μ ≤
      psiInv φ (phiRisk μ φ f - phiRiskStar μ φ) := by
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x =>
      if sign0 (f x) ≠ sign0 (2 * condEta μ x - 1) then |2 * condEta μ x - 1| else 0
    have hsf_meas : Measurable (fun x => sign0 (f x)) := by
      unfold sign0; exact Measurable.ite (measurableSet_le measurable_const hf_meas) measurable_const measurable_const
    have hse_meas : Measurable (fun x => sign0 (2 * condEta μ x - 1)) := by
      unfold sign0
      exact Measurable.ite (measurableSet_le measurable_const
        ((measurable_const.mul (condEta_measurable μ)).sub measurable_const))
        measurable_const measurable_const
    have hg_meas : Measurable g :=
      Measurable.ite (measurableSet_eq_fun hsf_meas hse_meas).compl
        (((measurable_const.mul (condEta_measurable μ)).sub measurable_const).abs)
        measurable_const
    have hg_icc : ∀ᵐ x ∂(μ.map Prod.fst), g x ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [condEta_ae_mem_Icc hsupp] with x hx
      dsimp [g]
      by_cases hne : sign0 (f x) ≠ sign0 (2 * condEta μ x - 1)
      · simp only [hne, ite_true]
        exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩⟩
      · simp only [hne, ite_false]; norm_num
    have hg_int : Integrable g (μ.map Prod.fst) := by
      refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 ?_
      filter_upwards [hg_icc] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2
    have hexcess_eq : natRiskSign μ f - natRiskStar μ = ∫ x, g x ∂(μ.map Prod.fst) := by
      rw [natRiskSign_eq_integral hsupp hf_meas, natRiskStar_eq_integral hsupp]
      have h1_int : Integrable (fun x => if 0 ≤ f x then 1 - condEta μ x else condEta μ x) (μ.map Prod.fst) := by
        have hm : Measurable (fun x => if 0 ≤ f x then 1 - condEta μ x else condEta μ x) :=
          Measurable.ite (measurableSet_le measurable_const hf_meas)
            (measurable_const.sub (condEta_measurable μ)) (condEta_measurable μ)
        refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
        filter_upwards [condEta_ae_mem_Icc hsupp] with x hx
        rw [Real.norm_eq_abs]; split_ifs
        · rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]; linarith [hx.1]
        · rw [abs_of_nonneg hx.1]; exact hx.2
      have h2_int : Integrable (fun x => min (condEta μ x) (1 - condEta μ x)) (μ.map Prod.fst) := by
        have hm : Measurable (fun x => min (condEta μ x) (1 - condEta μ x)) :=
          (condEta_measurable μ).min (measurable_const.sub (condEta_measurable μ))
        refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
        filter_upwards [condEta_ae_mem_Icc hsupp] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min hx.1 (sub_nonneg.mpr hx.2))]
        exact (min_le_left _ _).trans hx.2
      rw [← integral_sub h1_int h2_int]
      refine integral_congr_ae ?_
      filter_upwards [condEta_ae_mem_Icc hsupp] with x hx
      dsimp [g]; unfold sign0
      by_cases hf0 : 0 ≤ f x <;> by_cases hη0 : (0 : ℝ) ≤ 2 * condEta μ x - 1
      · simp only [hf0, hη0, ite_true, ne_eq, not_true_eq_false, ite_false]
        rw [min_eq_right (by linarith), sub_self]
      · have hne : (1 : ℝ) ≠ -1 := by norm_num
        simp only [hf0, hη0, ite_true, ite_false, ne_eq, hne, not_false_eq_true,
          abs_of_neg (lt_of_not_ge hη0)]
        rw [min_eq_left (by linarith)]; ring
      · have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simp only [hf0, hη0, ite_true, ite_false, ne_eq, hne, not_false_eq_true, abs_of_nonneg hη0]
        rw [min_eq_right (by linarith)]; ring
      · simp only [hf0, hη0, ite_false, ne_eq, not_true_eq_false]
        rw [min_eq_left (by linarith), sub_self]
    have hint_g_icc : (∫ x, g x ∂(μ.map Prod.fst)) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨integral_nonneg_of_ae (hg_icc.mono fun x hx => hx.1), ?_⟩
      have hle := integral_mono_ae hg_int (integrable_const (1 : ℝ)) (hg_icc.mono fun x hx => hx.2)
      rwa [integral_const, probReal_univ, one_smul] at hle
    have hpsi_g_int : Integrable (psiTransform φ ∘ g) (μ.map Prod.fst) := by
      have hc : Continuous (fun t : ℝ => psiTransform φ (max 0 (min 1 t))) :=
        (psiTransform_continuousOn hφ).comp_continuous (by fun_prop)
          (fun t => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)
      have hm : Measurable (fun x => psiTransform φ (max 0 (min 1 (g x)))) :=
        hc.measurable.comp hg_meas
      have hint_c : Integrable (fun x => psiTransform φ (max 0 (min 1 (g x)))) (μ.map Prod.fst) := by
        refine Integrable.of_bound hm.aestronglyMeasurable (psiTransform φ 1) ?_
        refine Filter.Eventually.of_forall fun x => ?_
        have hmem : max 0 (min 1 (g x)) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (psiTransform_nonneg hφ hmem)]
        exact psiTransform_monotoneOn hφ hmem (by norm_num) hmem.2
      refine hint_c.congr ?_
      filter_upwards [hg_icc] with x hx
      change psiTransform φ (max 0 (min 1 (g x))) = psiTransform φ (g x)
      rw [min_eq_right hx.2, max_eq_right hx.1]
    have hjensen : psiTransform φ (∫ x, g x ∂(μ.map Prod.fst)) ≤
        ∫ x, psiTransform φ (g x) ∂(μ.map Prod.fst) :=
      (psiTransform_convexOn hφ).map_integral_le (psiTransform_continuousOn hφ) isClosed_Icc
        hg_icc hg_int hpsi_g_int
    have hphi_f_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ => φ (f p.1 * p.2)) :=
      hφ_meas.comp ((hf_meas.comp measurable_fst).mul measurable_snd)
    have hdis := integral_disintegrate hsupp hphi_f_meas hint_phi
    have hC_int : Integrable (fun x => condPhiRisk φ (condEta μ x) (f x)) (μ.map Prod.fst) :=
      (hdis.1.add hdis.2.1).congr (Filter.Eventually.of_forall fun x => by unfold condPhiRisk; simp)
    have hH_int : Integrable (fun x => optCondRisk φ (condEta μ x)) (μ.map Prod.fst) :=
      optCondRisk_integrable hsupp hφ
    have hpt_psi : ∀ᵐ x ∂(μ.map Prod.fst),
        psiTransform φ (g x) ≤ condPhiRisk φ (condEta μ x) (f x) - optCondRisk φ (condEta μ x) := by
      filter_upwards [condEta_ae_mem_Icc hsupp] with x hx
      dsimp [g]
      by_cases hne : sign0 (f x) ≠ sign0 (2 * condEta μ x - 1)
      · simp only [hne, ite_true]
        by_cases hη_eq : condEta μ x = 1 / 2
        · have hle := optCondRisk_le hφ hx (f x)
          rw [hη_eq] at hle ⊢
          norm_num [psiTransform_zero hφ]
          linarith
        · have habs_icc : |2 * condEta μ x - 1| ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
          refine (psiTransform_le_psiTilde hφ habs_icc).trans ?_
          unfold psiTilde
          rcases lt_or_gt_of_ne hη_eq with hlt | hgt
          · have h_abs : |2 * condEta μ x - 1| = 1 - 2 * condEta μ x := by
              rw [abs_of_neg (by linarith)]; ring
            rw [h_abs]
            have harg : (1 + (1 - 2 * condEta μ x)) / 2 = 1 - condEta μ x := by ring
            rw [harg, optCondRiskMinus_symm, optCondRisk_symm]
            have hfx_nonneg : 0 ≤ f x := by
              unfold sign0 at hne
              have h1 : ¬ ((0 : ℝ) ≤ 2 * condEta μ x - 1) := by linarith
              simp only [h1, ite_false] at hne
              by_contra hltf; push Not at hltf
              simp only [not_le_of_gt hltf, ite_false] at hne; exact hne rfl
            have hfeas : f x * (2 * condEta μ x - 1) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hfx_nonneg (by linarith)
            linarith [optCondRiskMinus_le hφ hx hfeas]
          · have h_abs : |2 * condEta μ x - 1| = 2 * condEta μ x - 1 := abs_of_pos (by linarith)
            rw [h_abs]
            have harg : (1 + (2 * condEta μ x - 1)) / 2 = condEta μ x := by ring
            rw [harg]
            have hfx_neg : f x < 0 := by
              unfold sign0 at hne
              have h1 : (0 : ℝ) ≤ 2 * condEta μ x - 1 := by linarith
              simp only [h1, ite_true] at hne
              by_contra hge; push Not at hge
              simp only [hge, ite_true] at hne; exact hne rfl
            have hfeas : f x * (2 * condEta μ x - 1) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg hfx_neg.le (by linarith)
            linarith [optCondRiskMinus_le hφ hx hfeas]
      · simp only [hne, ite_false, psiTransform_zero hφ]
        linarith [optCondRisk_le hφ hx (f x)]
    have hphi_eq : phiRisk μ φ f = ∫ x, condPhiRisk φ (condEta μ x) (f x) ∂(μ.map Prod.fst) := by
      unfold phiRisk
      rw [hdis.2.2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      unfold condPhiRisk; simp
    have hpsi_le_diff : psiTransform φ (natRiskSign μ f - natRiskStar μ) ≤
        phiRisk μ φ f - phiRiskStar μ φ := by
      rw [hexcess_eq]
      calc psiTransform φ (∫ x, g x ∂(μ.map Prod.fst))
          ≤ ∫ x, psiTransform φ (g x) ∂(μ.map Prod.fst) := hjensen
        _ ≤ ∫ x, (condPhiRisk φ (condEta μ x) (f x) - optCondRisk φ (condEta μ x)) ∂(μ.map Prod.fst) :=
            integral_mono_ae hpsi_g_int (hC_int.sub hH_int) hpt_psi
        _ = (∫ x, condPhiRisk φ (condEta μ x) (f x) ∂(μ.map Prod.fst)) -
            (∫ x, optCondRisk φ (condEta μ x) ∂(μ.map Prod.fst)) := integral_sub hC_int hH_int
        _ = phiRisk μ φ f - ∫ x, optCondRisk φ (condEta μ x) ∂(μ.map Prod.fst) := by rw [← hphi_eq]
        _ ≤ phiRisk μ φ f - phiRiskStar μ φ :=
            sub_le_sub_left (phiRiskStar_le_integral_optCondRisk_clean hsupp hφ hφ_meas) _
    unfold psiInv
    have hmem_set : natRiskSign μ f - natRiskStar μ ∈
        {θ ∈ Set.Icc (0 : ℝ) 1 | psiTransform φ θ ≤ phiRisk μ φ f - phiRiskStar μ φ} :=
      ⟨hexcess_eq ▸ hint_g_icc, hpsi_le_diff⟩
    have hbdd_set : BddAbove {θ ∈ Set.Icc (0 : ℝ) 1 |
        psiTransform φ θ ≤ phiRisk μ φ f - phiRiskStar μ φ} :=
      ⟨1, fun _ ht => ht.1.2⟩
    exact le_csSup hbdd_set hmem_set
  -- Step 3: bdyRiskSign ≤ ∫ p, supBdyPhi ...
  have hbdy_bound : bdyRiskSign X ε μ f ≤ ∫ p, supBdyPhi X ε φ f lam p.1 ∂μ := by
    unfold bdyRiskSign
    have hsf_meas : Measurable (fun x => sign0 (f x)) := by
      unfold sign0; exact Measurable.ite (measurableSet_le measurable_const hf_meas) measurable_const measurable_const
    have hS_meas : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × ℝ |
        p.1 ∈ boundaryNbhd X ε f ∧ sign0 (f p.1) = p.2} :=
      (hbdy_meas.preimage measurable_fst).inter
        (measurableSet_eq_fun (hsf_meas.comp measurable_fst) measurable_snd)
    have hind_int : Integrable ({p : EuclideanSpace ℝ (Fin d) × ℝ |
        p.1 ∈ boundaryNbhd X ε f ∧ sign0 (f p.1) = p.2}.indicator (fun _ => (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator hS_meas
    have hpt : ∀ᵐ p ∂μ, {p : EuclideanSpace ℝ (Fin d) × ℝ |
        p.1 ∈ boundaryNbhd X ε f ∧ sign0 (f p.1) = p.2}.indicator (fun _ => (1 : ℝ)) p ≤
        supBdyPhi X ε φ f lam p.1 := by
      filter_upwards [support_ae hsupp] with p hp
      by_cases hmem : p.1 ∈ boundaryNbhd X ε f ∧ sign0 (f p.1) = p.2
      · rw [Set.indicator_of_mem hmem]
        rcases hmem.1 with ⟨_, x', hx', hmul⟩
        have hle0 : f x' * f p.1 / lam ≤ 0 := by
          have : f x' * f p.1 ≤ 0 := by linarith [mul_comm (f x') (f p.1)]
          exact div_nonpos_of_nonpos_of_nonneg this hlam.le
        have h1 : 1 ≤ φ (f x' * f p.1 / lam) := hφ0.trans (hφ_anti hle0)
        exact h1.trans (le_csSup (hbdd_sup p.1 hp.1) ⟨x', hx', rfl⟩)
      · rw [Set.indicator_of_notMem hmem]
        have hself : p.1 ∈ ballIn X ε p.1 := ⟨hp.1, by simp [hε]⟩
        exact (hφ _).trans (le_csSup (hbdd_sup p.1 hp.1) ⟨p.1, hself, rfl⟩)
    have hle := integral_mono_ae hind_int hint_sup hpt
    rwa [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_one] at hle
  exact ⟨by linarith, by linarith⟩

theorem optCondRiskMinus_continuousWithinAt_one {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) :
    ContinuousWithinAt (optCondRiskMinus φ) (Set.Iic 1) 1 := by
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have h1_mem : (1 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hinf_lt : optCondRiskMinus φ 1 < optCondRiskMinus φ 1 + ε / 2 := by linarith
  obtain ⟨r, ⟨α, hα, rfl⟩, hα_lt⟩ := exists_lt_of_csInf_lt (optCondRiskMinus_nonempty φ 1) hinf_lt
  have hα_le : α ≤ 0 := by change α * (2 * 1 - 1) ≤ 0 at hα; linarith
  have hC_cont : ContinuousAt (fun η => condPhiRisk φ η α) 1 := by unfold condPhiRisk; fun_prop
  rw [Metric.continuousAt_iff] at hC_cont
  obtain ⟨δ, hδ, hclose⟩ := hC_cont (ε / 2) (by linarith)
  have hHm1_nonneg : 0 ≤ optCondRiskMinus φ 1 :=
    le_csInf (optCondRiskMinus_nonempty φ 1) (by rintro _ ⟨β, _, rfl⟩; exact condPhiRisk_nonneg hφ h1_mem β)
  let δ₂ : ℝ := ε / (2 * (optCondRiskMinus φ 1 + 1))
  have hδ₂ : 0 < δ₂ := by positivity
  refine ⟨min (min δ δ₂) (1 / 4), by positivity, ?_⟩
  intro η hη1 hdist
  have hη_le : η ≤ 1 := hη1
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hη_le)] at hdist
  have hη_gt_half : 1 / 2 < η := by
    have := lt_of_lt_of_le hdist (min_le_right _ _); linarith
  have hη_icc : η ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hη_le⟩
  have hdist_δ : dist η 1 < δ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hη_le)]
    exact hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hdist_δ₂ : 1 - η < δ₂ := by linarith [hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _))]
  have hc := hclose hdist_δ
  rw [Real.dist_eq] at hc
  have hhi : optCondRiskMinus φ η < optCondRiskMinus φ 1 + ε := by
    have hfeas : α * (2 * η - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hα_le (by linarith)
    have hle := optCondRiskMinus_le hφ hη_icc hfeas
    have hc2 := (abs_lt.mp hc).2
    linarith
  have hlow : η * optCondRiskMinus φ 1 ≤ optCondRiskMinus φ η := by
    refine le_csInf (optCondRiskMinus_nonempty φ η) ?_
    rintro _ ⟨β, hβ, rfl⟩
    change β * (2 * η - 1) ≤ 0 at hβ
    have hβ_le : β ≤ 0 := by nlinarith
    have hβ_1 : β * (2 * 1 - 1) ≤ 0 := by linarith
    have hle1 := optCondRiskMinus_le hφ h1_mem hβ_1
    unfold condPhiRisk at hle1 ⊢
    have hterm2 : 0 ≤ (1 - η) * φ (-β) := mul_nonneg (by linarith) (hφ _)
    nlinarith
  have hlow2 : optCondRiskMinus φ 1 - ε < optCondRiskMinus φ η := by
    have hprod : (1 - η) * optCondRiskMinus φ 1 < ε := by
      have h1 : (1 - η) * optCondRiskMinus φ 1 ≤ (1 - η) * (optCondRiskMinus φ 1 + 1) := by
        nlinarith [hη_le]
      have h2 : (1 - η) * (optCondRiskMinus φ 1 + 1) < δ₂ * (optCondRiskMinus φ 1 + 1) :=
        mul_lt_mul_of_pos_right hdist_δ₂ (by linarith)
      have h3 : δ₂ * (optCondRiskMinus φ 1 + 1) = ε / 2 := by
        dsimp [δ₂]; field_simp
      linarith
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem psiTilde_continuousWithinAt_one {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) :
    ContinuousWithinAt (psiTilde φ) (Set.Iic 1) 1 := by
  have h1 := optCondRiskMinus_continuousWithinAt_one hφ
  have h2 := optCondRisk_continuousWithinAt_one hφ
  have hmap : ContinuousWithinAt (fun θ : ℝ => (1 + θ) / 2) (Set.Iic 1) 1 :=
    ((continuous_const.add continuous_id).div_const 2).continuousWithinAt
  have hmaps : Set.MapsTo (fun θ : ℝ => (1 + θ) / 2) (Set.Iic 1) (Set.Iic 1) := by
    intro θ hθ; change (1 + θ) / 2 ≤ 1; linarith [Set.mem_Iic.mp hθ]
  have h1' : ContinuousWithinAt (optCondRiskMinus φ) (Set.Iic 1) ((fun θ : ℝ => (1 + θ) / 2) 1) := by
    convert h1 using 1; norm_num
  have h2' : ContinuousWithinAt (optCondRisk φ) (Set.Iic 1) ((fun θ : ℝ => (1 + θ) / 2) 1) := by
    convert h2 using 1; norm_num
  have h1c : ContinuousWithinAt (fun θ : ℝ => optCondRiskMinus φ ((1 + θ) / 2)) (Set.Iic 1) 1 :=
    ContinuousWithinAt.comp (g := optCondRiskMinus φ) (f := fun θ : ℝ => (1 + θ) / 2) h1' hmap hmaps
  have h2c : ContinuousWithinAt (fun θ : ℝ => optCondRisk φ ((1 + θ) / 2)) (Set.Iic 1) 1 :=
    ContinuousWithinAt.comp (g := optCondRisk φ) (f := fun θ : ℝ => (1 + θ) / 2) h2' hmap hmaps
  exact h1c.sub h2c

theorem psiTransform_one_eq_psiTilde_one {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) :
    psiTransform φ 1 = psiTilde φ 1 := by
  apply le_antisymm (psiTransform_le_psiTilde hφ (by norm_num))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hcont := psiTilde_continuousWithinAt_one hφ
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds] at hcont
  obtain ⟨δ, hδ, hclose⟩ := hcont ε hε
  let δ' : ℝ := min δ (1 / 2)
  have hδ' : 0 < δ' := by positivity
  let v : ℝ := (psiTilde φ 1 + 1) / δ'
  have hv_nonneg : 0 ≤ v := div_nonneg (by linarith [psiTilde_nonneg hφ (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)]) hδ'.le
  have hstar_le : psiStar φ v ≤ v - (psiTilde φ 1 - ε) := by
    refine csSup_le ⟨0 * v - psiTilde φ 0, 0, by norm_num, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    by_cases hclose_u : 1 - δ' < u
    · have hdist : dist u 1 < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.2)]
        have : 1 - u < δ' := by linarith
        linarith [this.trans_le (min_le_left δ (1 / 2 : ℝ))]
      have hpt := hclose hu.2 hdist
      rw [Real.dist_eq, abs_lt] at hpt
      have huv : u * v ≤ v := by nlinarith [hu.2, hv_nonneg]
      linarith [hpt.1]
    · push Not at hclose_u
      have hpt_nonneg : 0 ≤ psiTilde φ u := psiTilde_nonneg hφ hu
      have huv : (u - 1) * v ≤ -(psiTilde φ 1 + 1) := by
        have h1 : u - 1 ≤ -δ' := by linarith
        have h2 : (u - 1) * v ≤ (-δ') * v := mul_le_mul_of_nonneg_right h1 hv_nonneg
        have h3 : (-δ') * v = -(psiTilde φ 1 + 1) := by dsimp [v]; field_simp
        linarith
      linarith
  have hge := psiTransform_ge hφ (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num) v
  linarith

theorem three_to_two_convex_comb {u₁ u₂ u₃ y₁ y₂ y₃ w₁ w₂ w₃ : ℝ}
    (hu₁ : u₁ ∈ Set.Icc (0 : ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0 : ℝ) 1) (hu₃ : u₃ ∈ Set.Icc (0 : ℝ) 1)
    (hord1 : u₁ ≤ u₂) (hord2 : u₂ ≤ u₃)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hwsum : w₁ + w₂ + w₃ = 1) :
    ∃ a b c d γ : ℝ,
      ((a = u₁ ∧ c = y₁) ∨ (a = u₂ ∧ c = y₂) ∨ (a = u₃ ∧ c = y₃)) ∧
      ((b = u₁ ∧ d = y₁) ∨ (b = u₂ ∧ d = y₂) ∨ (b = u₃ ∧ d = y₃)) ∧
      γ ∈ Set.Icc (0 : ℝ) 1 ∧
      γ * a + (1 - γ) * b = w₁ * u₁ + w₂ * u₂ + w₃ * u₃ ∧
      γ * c + (1 - γ) * d ≤ w₁ * y₁ + w₂ * y₂ + w₃ * y₃ := by
  by_cases h13 : u₁ = u₃
  · have h12 : u₁ = u₂ := le_antisymm hord1 (h13 ▸ hord2)
    subst h13; subst h12
    have hux : (1 : ℝ) * u₁ + (1 - 1) * u₁ = w₁ * u₁ + w₂ * u₁ + w₃ * u₁ := by
      calc (1 : ℝ) * u₁ + (1 - 1) * u₁ = (w₁ + w₂ + w₃) * u₁ := by rw [hwsum]; ring
        _ = w₁ * u₁ + w₂ * u₁ + w₃ * u₁ := by ring
    by_cases hmin1 : y₁ ≤ y₂ ∧ y₁ ≤ y₃
    · refine ⟨u₁, u₁, y₁, y₁, 1, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, by norm_num, hux, ?_⟩
      calc (1 : ℝ) * y₁ + (1 - 1) * y₁ = (w₁ + w₂ + w₃) * y₁ := by rw [hwsum]; ring
        _ ≤ w₁ * y₁ + w₂ * y₂ + w₃ * y₃ := by nlinarith [hmin1.1, hmin1.2]
    · by_cases hmin2 : y₂ ≤ y₃
      · have hy21 : y₂ ≤ y₁ := by
          by_contra hlt; push Not at hlt; exact hmin1 ⟨hlt.le, hlt.le.trans hmin2⟩
        refine ⟨u₁, u₁, y₂, y₂, 1, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inl ⟨rfl, rfl⟩), by norm_num, hux, ?_⟩
        calc (1 : ℝ) * y₂ + (1 - 1) * y₂ = (w₁ + w₂ + w₃) * y₂ := by rw [hwsum]; ring
          _ ≤ w₁ * y₁ + w₂ * y₂ + w₃ * y₃ := by nlinarith [hy21, hmin2]
      · push Not at hmin2
        have hy31 : y₃ ≤ y₁ := by
          by_contra hlt; push Not at hlt
          exact hmin1 ⟨by linarith, by linarith⟩
        refine ⟨u₁, u₁, y₃, y₃, 1, Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inr (Or.inr ⟨rfl, rfl⟩), by norm_num, hux, ?_⟩
        calc (1 : ℝ) * y₃ + (1 - 1) * y₃ = (w₁ + w₂ + w₃) * y₃ := by rw [hwsum]; ring
          _ ≤ w₁ * y₁ + w₂ * y₂ + w₃ * y₃ := by nlinarith [hy31, hmin2]
  · have hu13 : u₁ < u₃ := lt_of_le_of_ne (hord1.trans hord2) h13
    let t := w₁ * u₁ + w₂ * u₂ + w₃ * u₃
    have ht_ge : u₁ ≤ t := by
      dsimp [t]
      calc u₁ = (w₁ + w₂ + w₃) * u₁ := by rw [hwsum]; ring
        _ ≤ w₁ * u₁ + w₂ * u₂ + w₃ * u₃ := by nlinarith
    have ht_le : t ≤ u₃ := by
      dsimp [t]
      calc w₁ * u₁ + w₂ * u₂ + w₃ * u₃ ≤ (w₁ + w₂ + w₃) * u₃ := by nlinarith
        _ = u₃ := by rw [hwsum]; ring
    by_cases habove : (u₃ - u₂) * y₁ + (u₂ - u₁) * y₃ ≤ (u₃ - u₁) * y₂
    · let γ : ℝ := (u₃ - t) / (u₃ - u₁)
      have hγ0 : 0 ≤ γ := div_nonneg (by linarith) (by linarith)
      have hγ1 : γ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      refine ⟨u₁, u₃, y₁, y₃, γ, Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inr ⟨rfl, rfl⟩), ⟨hγ0, hγ1⟩, ?_, ?_⟩
      · dsimp [γ, t]; field_simp; ring
      · have hdiff : (u₃ - u₁) * (w₁ * y₁ + w₂ * y₂ + w₃ * y₃ - (γ * y₁ + (1 - γ) * y₃)) =
            w₂ * ((u₃ - u₁) * y₂ - ((u₃ - u₂) * y₁ + (u₂ - u₁) * y₃)) := by
          have hγ_mul : (u₃ - u₁) * γ = u₃ - t := mul_div_cancel₀ _ (by linarith)
          have h1γ_mul : (u₃ - u₁) * (1 - γ) = t - u₁ := by linarith
          dsimp [t] at hγ_mul h1γ_mul
          have hw : w₁ + w₂ + w₃ = 1 := hwsum
          calc (u₃ - u₁) * (w₁ * y₁ + w₂ * y₂ + w₃ * y₃ - (γ * y₁ + (1 - γ) * y₃))
              = (u₃ - u₁) * (w₁ * y₁ + w₂ * y₂ + w₃ * y₃) - ((u₃ - u₁) * γ) * y₁ - ((u₃ - u₁) * (1 - γ)) * y₃ := by ring
            _ = (u₃ - u₁) * (w₁ * y₁ + w₂ * y₂ + w₃ * y₃) - (u₃ - (w₁ * u₁ + w₂ * u₂ + w₃ * u₃)) * y₁ - ((w₁ * u₁ + w₂ * u₂ + w₃ * u₃) - u₁) * y₃ := by rw [hγ_mul, h1γ_mul]
            _ = (u₃ - u₁) * (w₁ * y₁ + w₂ * y₂ + w₃ * y₃) - ((w₁ + w₂ + w₃) * u₃ - (w₁ * u₁ + w₂ * u₂ + w₃ * u₃)) * y₁ - ((w₁ * u₁ + w₂ * u₂ + w₃ * u₃) - (w₁ + w₂ + w₃) * u₁) * y₃ := by rw [hw, one_mul, one_mul]
            _ = w₂ * ((u₃ - u₁) * y₂ - ((u₃ - u₂) * y₁ + (u₂ - u₁) * y₃)) := by ring
        have hnonneg : 0 ≤ (u₃ - u₁) * (w₁ * y₁ + w₂ * y₂ + w₃ * y₃ - (γ * y₁ + (1 - γ) * y₃)) := by
          rw [hdiff]; exact mul_nonneg hw₂ (by linarith)
        nlinarith
    · push Not at habove
      by_cases ht : t ≤ u₂
      · by_cases h12 : u₁ = u₂
        · subst h12
          have ht_eq : t = u₁ := le_antisymm ht ht_ge
          have hw3_0 : w₃ = 0 := by
            have h1 : w₃ * (u₃ - u₁) = t - (w₁ + w₂ + w₃) * u₁ := by dsimp [t]; ring
            rw [hwsum, one_mul, ht_eq, sub_self] at h1
            rcases mul_eq_zero.mp h1 with h | h
            · exact h
            · linarith
          have hy21 : y₂ < y₁ := by nlinarith
          refine ⟨u₁, u₁, y₂, y₂, 1, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inl ⟨rfl, rfl⟩), by norm_num, ?_, ?_⟩
          · dsimp [t] at ht_eq; linarith
          · have : (1 : ℝ) * y₂ + (1 - 1) * y₂ = (w₁ + w₂) * y₂ := by rw [hw3_0, add_zero] at hwsum; rw [hwsum]; ring
            rw [this, hw3_0, zero_mul, add_zero]; nlinarith
        · have hu12 : u₁ < u₂ := lt_of_le_of_ne hord1 h12
          let γ : ℝ := (u₂ - t) / (u₂ - u₁)
          have hγ0 : 0 ≤ γ := div_nonneg (by linarith) (by linarith)
          have hγ1 : γ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          refine ⟨u₁, u₂, y₁, y₂, γ, Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩), ⟨hγ0, hγ1⟩, ?_, ?_⟩
          · dsimp [γ, t]; field_simp; ring
          · have hdiff : (u₂ - u₁) * (w₁ * y₁ + w₂ * y₂ + w₃ * y₃ - (γ * y₁ + (1 - γ) * y₂)) =
                w₃ * ((u₂ - u₁) * y₃ + (u₃ - u₂) * y₁ - (u₃ - u₁) * y₂) := by
              have hγ_mul : (u₂ - u₁) * γ = u₂ - t := mul_div_cancel₀ _ (by linarith)
              have h1γ_mul : (u₂ - u₁) * (1 - γ) = t - u₁ := by linarith
              dsimp [t] at hγ_mul h1γ_mul
              have hw : w₁ + w₂ + w₃ = 1 := hwsum
              calc (u₂ - u₁) * (w₁ * y₁ + w₂ * y₂ + w₃ * y₃ - (γ * y₁ + (1 - γ) * y₂))
                  = (u₂ - u₁) * (w₁ * y₁ + w₂ * y₂ + w₃ * y₃) - ((u₂ - u₁) * γ) * y₁ - ((u₂ - u₁) * (1 - γ)) * y₂ := by ring
                _ = (u₂ - u₁) * (w₁ * y₁ + w₂ * y₂ + w₃ * y₃) - (u₂ - (w₁ * u₁ + w₂ * u₂ + w₃ * u₃)) * y₁ - ((w₁ * u₁ + w₂ * u₂ + w₃ * u₃) - u₁) * y₂ := by rw [hγ_mul, h1γ_mul]
                _ = (u₂ - u₁) * (w₁ * y₁ + w₂ * y₂ + w₃ * y₃) - ((w₁ + w₂ + w₃) * u₂ - (w₁ * u₁ + w₂ * u₂ + w₃ * u₃)) * y₁ - ((w₁ * u₁ + w₂ * u₂ + w₃ * u₃) - (w₁ + w₂ + w₃) * u₁) * y₂ := by rw [hw, one_mul, one_mul]
                _ = w₃ * ((u₂ - u₁) * y₃ + (u₃ - u₂) * y₁ - (u₃ - u₁) * y₂) := by ring
            have hnonneg : 0 ≤ (u₂ - u₁) * (w₁ * y₁ + w₂ * y₂ + w₃ * y₃ - (γ * y₁ + (1 - γ) * y₂)) := by
              rw [hdiff]; exact mul_nonneg hw₃ (by linarith)
            nlinarith
      · push Not at ht
        have hu23 : u₂ < u₃ := by linarith
        let γ : ℝ := (u₃ - t) / (u₃ - u₂)
        have hγ0 : 0 ≤ γ := div_nonneg (by linarith) (by linarith)
        have hγ1 : γ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        refine ⟨u₂, u₃, y₂, y₃, γ, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr ⟨rfl, rfl⟩), ⟨hγ0, hγ1⟩, ?_, ?_⟩
        · dsimp [γ, t]; field_simp; ring
        · have hdiff : (u₃ - u₂) * (w₁ * y₁ + w₂ * y₂ + w₃ * y₃ - (γ * y₂ + (1 - γ) * y₃)) =
              w₁ * ((u₃ - u₂) * y₁ + (u₂ - u₁) * y₃ - (u₃ - u₁) * y₂) := by
            have hγ_mul : (u₃ - u₂) * γ = u₃ - t := mul_div_cancel₀ _ (by linarith)
            have h1γ_mul : (u₃ - u₂) * (1 - γ) = t - u₂ := by linarith
            dsimp [t] at hγ_mul h1γ_mul
            have hw : w₁ + w₂ + w₃ = 1 := hwsum
            calc (u₃ - u₂) * (w₁ * y₁ + w₂ * y₂ + w₃ * y₃ - (γ * y₂ + (1 - γ) * y₃))
                = (u₃ - u₂) * (w₁ * y₁ + w₂ * y₂ + w₃ * y₃) - ((u₃ - u₂) * γ) * y₂ - ((u₃ - u₂) * (1 - γ)) * y₃ := by ring
              _ = (u₃ - u₂) * (w₁ * y₁ + w₂ * y₂ + w₃ * y₃) - (u₃ - (w₁ * u₁ + w₂ * u₂ + w₃ * u₃)) * y₂ - ((w₁ * u₁ + w₂ * u₂ + w₃ * u₃) - u₂) * y₃ := by rw [hγ_mul, h1γ_mul]
              _ = (u₃ - u₂) * (w₁ * y₁ + w₂ * y₂ + w₃ * y₃) - ((w₁ + w₂ + w₃) * u₃ - (w₁ * u₁ + w₂ * u₂ + w₃ * u₃)) * y₂ - ((w₁ * u₁ + w₂ * u₂ + w₃ * u₃) - (w₁ + w₂ + w₃) * u₂) * y₃ := by rw [hw, one_mul, one_mul]
              _ = w₁ * ((u₃ - u₂) * y₁ + (u₂ - u₁) * y₃ - (u₃ - u₁) * y₂) := by ring
          have hnonneg : 0 ≤ (u₃ - u₂) * (w₁ * y₁ + w₂ * y₂ + w₃ * y₃ - (γ * y₂ + (1 - γ) * y₃)) := by
            rw [hdiff]; exact mul_nonneg hw₁ (by linarith)
          nlinarith

theorem three_to_two_unordered {f : ℝ → ℝ} {u₁ u₂ u₃ w₁ w₂ w₃ : ℝ}
    (hu₁ : u₁ ∈ Set.Icc (0 : ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0 : ℝ) 1) (hu₃ : u₃ ∈ Set.Icc (0 : ℝ) 1)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hwsum : w₁ + w₂ + w₃ = 1) :
    ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1, ∃ γ ∈ Set.Icc (0 : ℝ) 1,
      γ * a + (1 - γ) * b = w₁ * u₁ + w₂ * u₂ + w₃ * u₃ ∧
      γ * f a + (1 - γ) * f b ≤ w₁ * f u₁ + w₂ * f u₂ + w₃ * f u₃ := by
  have hcase : ∀ {x₁ x₂ x₃ v₁ v₂ v₃ : ℝ},
      x₁ ∈ Set.Icc (0 : ℝ) 1 → x₂ ∈ Set.Icc (0 : ℝ) 1 → x₃ ∈ Set.Icc (0 : ℝ) 1 →
      x₁ ≤ x₂ → x₂ ≤ x₃ → 0 ≤ v₁ → 0 ≤ v₂ → 0 ≤ v₃ → v₁ + v₂ + v₃ = 1 →
      v₁ * x₁ + v₂ * x₂ + v₃ * x₃ = w₁ * u₁ + w₂ * u₂ + w₃ * u₃ →
      v₁ * f x₁ + v₂ * f x₂ + v₃ * f x₃ = w₁ * f u₁ + w₂ * f u₂ + w₃ * f u₃ →
      ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1, ∃ γ ∈ Set.Icc (0 : ℝ) 1,
        γ * a + (1 - γ) * b = w₁ * u₁ + w₂ * u₂ + w₃ * u₃ ∧
        γ * f a + (1 - γ) * f b ≤ w₁ * f u₁ + w₂ * f u₂ + w₃ * f u₃ := by
    intro x₁ x₂ x₃ v₁ v₂ v₃ hx₁ hx₂ hx₃ h12 h23 hv₁ hv₂ hv₃ hvsum htx hty
    obtain ⟨a, b, c, d, γ, hac, hbd, hγ, hcomb, hval⟩ :=
      three_to_two_convex_comb hx₁ hx₂ hx₃ h12 h23 hv₁ hv₂ hv₃ hvsum
    have ha : a ∈ Set.Icc (0 : ℝ) 1 ∧ c = f a := by
      rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hx₁, rfl⟩
      · exact ⟨hx₂, rfl⟩
      · exact ⟨hx₃, rfl⟩
    have hb : b ∈ Set.Icc (0 : ℝ) 1 ∧ d = f b := by
      rcases hbd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hx₁, rfl⟩
      · exact ⟨hx₂, rfl⟩
      · exact ⟨hx₃, rfl⟩
    refine ⟨a, ha.1, b, hb.1, γ, hγ, hcomb.trans htx, ?_⟩
    rw [← ha.2, ← hb.2]; exact hval.trans_eq hty
  rcases le_total u₁ u₂ with h12 | h21
  · rcases le_total u₂ u₃ with h23 | h32
    · exact hcase hu₁ hu₂ hu₃ h12 h23 hw₁ hw₂ hw₃ hwsum rfl rfl
    · rcases le_total u₁ u₃ with h13 | h31
      · exact hcase hu₁ hu₃ hu₂ h13 h32 hw₁ hw₃ hw₂ (by linarith) (by ring) (by ring)
      · exact hcase hu₃ hu₁ hu₂ h31 h12 hw₃ hw₁ hw₂ (by linarith) (by ring) (by ring)
  · rcases le_total u₁ u₃ with h13 | h31
    · exact hcase hu₂ hu₁ hu₃ h21 h13 hw₂ hw₁ hw₃ (by linarith) (by ring) (by ring)
    · rcases le_total u₂ u₃ with h23 | h32
      · exact hcase hu₂ hu₃ hu₁ h23 h31 hw₂ hw₃ hw₁ (by linarith) (by ring) (by ring)
      · exact hcase hu₃ hu₂ hu₁ h32 h21 hw₃ hw₂ hw₁ (by linarith) (by ring) (by ring)

noncomputable def psiEnv (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ γ ∈ Set.Icc (0 : ℝ) 1, ∃ α₁ ∈ Set.Icc (0 : ℝ) 1, ∃ α₂ ∈ Set.Icc (0 : ℝ) 1,
    γ * α₁ + (1 - γ) * α₂ = t ∧ y = γ * psiTilde φ α₁ + (1 - γ) * psiTilde φ α₂}

theorem psiEnv_bddBelow {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) (t : ℝ) :
    BddBelow {y : ℝ | ∃ γ ∈ Set.Icc (0 : ℝ) 1, ∃ α₁ ∈ Set.Icc (0 : ℝ) 1, ∃ α₂ ∈ Set.Icc (0 : ℝ) 1,
      γ * α₁ + (1 - γ) * α₂ = t ∧ y = γ * psiTilde φ α₁ + (1 - γ) * psiTilde φ α₂} := by
  refine ⟨0, ?_⟩
  rintro y ⟨γ, hγ, α₁, hα₁, α₂, hα₂, _, rfl⟩
  exact add_nonneg (mul_nonneg hγ.1 (psiTilde_nonneg hφ hα₁))
    (mul_nonneg (sub_nonneg.mpr hγ.2) (psiTilde_nonneg hφ hα₂))

theorem psiEnv_nonempty {φ : ℝ → ℝ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ({y : ℝ | ∃ γ ∈ Set.Icc (0 : ℝ) 1, ∃ α₁ ∈ Set.Icc (0 : ℝ) 1, ∃ α₂ ∈ Set.Icc (0 : ℝ) 1,
      γ * α₁ + (1 - γ) * α₂ = t ∧ y = γ * psiTilde φ α₁ + (1 - γ) * psiTilde φ α₂}).Nonempty :=
  ⟨psiTilde φ t, 1, by norm_num, t, ht, t, ht, by ring, by ring⟩

theorem psiEnv_le_psiTilde {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    psiEnv φ t ≤ psiTilde φ t :=
  csInf_le (psiEnv_bddBelow hφ t) ⟨1, by norm_num, t, ht, t, ht, by ring, by ring⟩

theorem psiEnv_convexOn {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (psiEnv φ) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have hxy : a * x + b * y ∈ Set.Icc (0 : ℝ) 1 := by
    have := convex_Icc (0 : ℝ) 1 hx hy ha hb hab; simpa [smul_eq_mul] using this
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨vx, ⟨γ₁, hγ₁, α₁, hα₁, α₂, hα₂, hx_eq, rfl⟩, hvx⟩ :=
    exists_lt_of_csInf_lt (psiEnv_nonempty hx) (show psiEnv φ x < psiEnv φ x + ε / 2 by linarith)
  obtain ⟨vy, ⟨γ₂, hγ₂, β₁, hβ₁, β₂, hβ₂, hy_eq, rfl⟩, hvy⟩ :=
    exists_lt_of_csInf_lt (psiEnv_nonempty hy) (show psiEnv φ y < psiEnv φ y + ε / 2 by linarith)
  -- Collapse 4-point convex combination (a*γ₁, a*(1-γ₁), b*γ₂, b*(1-γ₂)) into 2 points!
  let s1 := a * γ₁ + a * (1 - γ₁) + b * γ₂
  by_cases hs1 : s1 = 0
  · have h1 : a * γ₁ = 0 := by nlinarith [hγ₁.1, hγ₁.2, hγ₂.1]
    have h2 : a * (1 - γ₁) = 0 := by nlinarith [hγ₁.1, hγ₁.2, hγ₂.1]
    have h3 : b * γ₂ = 0 := by nlinarith [hγ₁.1, hγ₁.2, hγ₂.1]
    have ha0 : a = 0 := by linarith
    have hb1 : b = 1 := by linarith
    have hγ20 : γ₂ = 0 := by nlinarith
    have hmem : psiTilde φ β₂ ∈ {z : ℝ | ∃ γ ∈ Set.Icc (0 : ℝ) 1, ∃ c₁ ∈ Set.Icc (0 : ℝ) 1,
        ∃ c₂ ∈ Set.Icc (0 : ℝ) 1, γ * c₁ + (1 - γ) * c₂ = a * x + b * y ∧
        z = γ * psiTilde φ c₁ + (1 - γ) * psiTilde φ c₂} := by
      refine ⟨1, by norm_num, β₂, hβ₂, β₂, hβ₂, ?_, by ring⟩
      rw [ha0, hb1, ← hy_eq, hγ20]; ring
    have hle : psiEnv φ (a * x + b * y) ≤ psiTilde φ β₂ :=
      csInf_le (psiEnv_bddBelow hφ (a * x + b * y)) hmem
    have hvy' : psiTilde φ β₂ < psiEnv φ y + ε / 2 := by rw [hγ20] at hvy; linarith
    rw [ha0, hb1] at hle ⊢; linarith
  · have hs1_pos : 0 < s1 := lt_of_le_of_ne (by dsimp [s1]; nlinarith [hγ₁.1, hγ₁.2, hγ₂.1]) (Ne.symm hs1)
    have hs1_le1 : s1 ≤ 1 := by dsimp [s1]; nlinarith [hγ₁.1, hγ₁.2, hγ₂.1, hγ₂.2]
    obtain ⟨c₁, hc₁, c₂, hc₂, η, hη, hc_x, hc_y⟩ :=
      three_to_two_unordered (f := psiTilde φ) hα₁ hα₂ hβ₁
        (div_nonneg (mul_nonneg ha hγ₁.1) hs1_pos.le)
        (div_nonneg (mul_nonneg ha (sub_nonneg.mpr hγ₁.2)) hs1_pos.le)
        (div_nonneg (mul_nonneg hb hγ₂.1) hs1_pos.le)
        (by have hne : s1 ≠ 0 := hs1; field_simp; dsimp [s1]; ring)
    obtain ⟨d₁, hd₁, d₂, hd₂, μ, hμ, hd_x, hd_y⟩ :=
      three_to_two_unordered (f := psiTilde φ) hc₁ hc₂ hβ₂
        (mul_nonneg hs1_pos.le hη.1)
        (mul_nonneg hs1_pos.le (sub_nonneg.mpr hη.2))
        (mul_nonneg hb (sub_nonneg.mpr hγ₂.2))
        (by dsimp [s1]; ring_nf; linarith)
    have htx : μ * d₁ + (1 - μ) * d₂ = a * x + b * y := by
      have hsc : s1 * (η * c₁ + (1 - η) * c₂) = a * γ₁ * α₁ + a * (1 - γ₁) * α₂ + b * γ₂ * β₁ := by
        rw [hc_x]; field_simp
      rw [hd_x, ← hx_eq, ← hy_eq]
      calc s1 * η * c₁ + s1 * (1 - η) * c₂ + b * (1 - γ₂) * β₂
          = s1 * (η * c₁ + (1 - η) * c₂) + b * (1 - γ₂) * β₂ := by ring
        _ = a * γ₁ * α₁ + a * (1 - γ₁) * α₂ + b * γ₂ * β₁ + b * (1 - γ₂) * β₂ := by rw [hsc]
        _ = a * (γ₁ * α₁ + (1 - γ₁) * α₂) + b * (γ₂ * β₁ + (1 - γ₂) * β₂) := by ring
    have hty : μ * psiTilde φ d₁ + (1 - μ) * psiTilde φ d₂ ≤
        a * (γ₁ * psiTilde φ α₁ + (1 - γ₁) * psiTilde φ α₂) +
        b * (γ₂ * psiTilde φ β₁ + (1 - γ₂) * psiTilde φ β₂) := by
      have hsy : s1 * (η * psiTilde φ c₁ + (1 - η) * psiTilde φ c₂) ≤
          a * γ₁ * psiTilde φ α₁ + a * (1 - γ₁) * psiTilde φ α₂ + b * γ₂ * psiTilde φ β₁ := by
        have h1 := mul_le_mul_of_nonneg_left hc_y hs1_pos.le
        have h2 : s1 * (a * γ₁ / s1 * psiTilde φ α₁ + a * (1 - γ₁) / s1 * psiTilde φ α₂ +
            b * γ₂ / s1 * psiTilde φ β₁) =
            a * γ₁ * psiTilde φ α₁ + a * (1 - γ₁) * psiTilde φ α₂ + b * γ₂ * psiTilde φ β₁ := by
          field_simp
        linarith
      calc μ * psiTilde φ d₁ + (1 - μ) * psiTilde φ d₂
          ≤ s1 * η * psiTilde φ c₁ + s1 * (1 - η) * psiTilde φ c₂ + b * (1 - γ₂) * psiTilde φ β₂ := hd_y
        _ = s1 * (η * psiTilde φ c₁ + (1 - η) * psiTilde φ c₂) + b * (1 - γ₂) * psiTilde φ β₂ := by ring
        _ ≤ a * γ₁ * psiTilde φ α₁ + a * (1 - γ₁) * psiTilde φ α₂ + b * γ₂ * psiTilde φ β₁ +
            b * (1 - γ₂) * psiTilde φ β₂ := by linarith
        _ = a * (γ₁ * psiTilde φ α₁ + (1 - γ₁) * psiTilde φ α₂) +
            b * (γ₂ * psiTilde φ β₁ + (1 - γ₂) * psiTilde φ β₂) := by ring
    have hle : psiEnv φ (a * x + b * y) ≤ μ * psiTilde φ d₁ + (1 - μ) * psiTilde φ d₂ :=
      csInf_le (psiEnv_bddBelow hφ (a * x + b * y)) ⟨μ, hμ, d₁, hd₁, d₂, hd₂, htx, rfl⟩
    nlinarith

theorem psiEnv_le_psiTransform_ioo {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) : psiEnv φ θ ≤ psiTransform φ θ := by
  have hconv := psiEnv_convexOn hφ
  have hθ_icc : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2.le⟩
  let S : Set ℝ := (fun s => (psiEnv φ θ - psiEnv φ s) / (θ - s)) '' Set.Ico 0 θ
  have hS_ne : S.Nonempty := ⟨(psiEnv φ θ - psiEnv φ 0) / (θ - 0), 0, ⟨le_refl _, hθ.1⟩, rfl⟩
  have hslope_le : ∀ s ∈ Set.Ico (0 : ℝ) θ, ∀ u ∈ Set.Ioc θ (1 : ℝ),
      (psiEnv φ θ - psiEnv φ s) / (θ - s) ≤ (psiEnv φ u - psiEnv φ θ) / (u - θ) := by
    intro s hs u hu
    have h1 := hconv.slope_mono_adjacent (x := s) (y := θ) (z := u)
      ⟨hs.1, hs.2.le.trans hθ.2.le⟩ ⟨hθ.1.le.trans hu.1.le, hu.2⟩ hs.2 hu.1
    simpa [slope_def_field] using h1
  have hS_bdd : BddAbove S := by
    refine ⟨(psiEnv φ 1 - psiEnv φ θ) / (1 - θ), ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hslope_le s hs 1 ⟨hθ.2, le_refl _⟩
  let v : ℝ := sSup S
  have hsupp : ∀ u ∈ Set.Icc (0 : ℝ) 1, psiEnv φ θ + v * (u - θ) ≤ psiEnv φ u := by
    intro u hu
    rcases lt_trichotomy u θ with hlt | rfl | hgt
    · have hv_ge : (psiEnv φ θ - psiEnv φ u) / (θ - u) ≤ v :=
        le_csSup hS_bdd ⟨u, ⟨hu.1, hlt⟩, rfl⟩
      have hmul := mul_le_mul_of_nonneg_right hv_ge (sub_nonneg.mpr hlt.le)
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hlt))] at hmul
      linarith
    · linarith
    · have hv_le : v ≤ (psiEnv φ u - psiEnv φ θ) / (u - θ) := by
        refine csSup_le hS_ne ?_
        rintro _ ⟨s, hs, rfl⟩
        exact hslope_le s hs u ⟨hgt, hu.2⟩
      have hmul := mul_le_mul_of_nonneg_right hv_le (sub_nonneg.mpr hgt.le)
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hgt))] at hmul
      linarith
  have hstar_le : psiStar φ v ≤ θ * v - psiEnv φ θ := by
    refine csSup_le ⟨0 * v - psiTilde φ 0, 0, by norm_num, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    have h1 := hsupp u hu
    have h2 := psiEnv_le_psiTilde hφ hu
    linarith
  have hge := psiTransform_ge hφ hθ_icc v
  linarith

theorem biconj_approx_convex_comb {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α) {θ δ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 < δ) :
    ∃ γ ∈ Set.Icc (0 : ℝ) 1, ∃ α₁ ∈ Set.Icc (0 : ℝ) 1, ∃ α₂ ∈ Set.Icc (0 : ℝ) 1,
      γ * α₁ + (1 - γ) * α₂ = θ ∧
      γ * psiTilde φ α₁ + (1 - γ) * psiTilde φ α₂ ≤ psiTransform φ θ + δ := by
  by_cases h0 : θ = 0
  · subst h0
    refine ⟨1, by norm_num, 0, by norm_num, 0, by norm_num, by ring, ?_⟩
    rw [psiTilde_zero, psiTransform_zero hφ]; linarith
  · by_cases h1 : θ = 1
    · subst h1
      refine ⟨1, by norm_num, 1, by norm_num, 1, by norm_num, by ring, ?_⟩
      rw [psiTransform_one_eq_psiTilde_one hφ]; linarith
    · have hioo : θ ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hθ.1 (Ne.symm h0), lt_of_le_of_ne hθ.2 h1⟩
      have hlt : psiEnv φ θ < psiTransform φ θ + δ :=
        (psiEnv_le_psiTransform_ioo hφ hioo).trans_lt (by linarith)
      obtain ⟨y, ⟨γ, hγ, α₁, hα₁, α₂, hα₂, hcomb, rfl⟩, hy⟩ :=
        exists_lt_of_csInf_lt (psiEnv_nonempty hθ) hlt
      exact ⟨γ, hγ, α₁, hα₁, α₂, hα₂, hcomb, hy.le⟩

theorem exists_neg_approx_optCondRiskMinus {φ : ℝ → ℝ} (hφ : ∀ α, 0 ≤ φ α)
    (hcont0 : ContinuousAt φ 0) {η δ : ℝ} (hη : η ∈ Set.Icc (1 / 2 : ℝ) 1) (hδ : 0 < δ) :
    ∃ a : ℝ, a < 0 ∧ condPhiRisk φ η a ≤ optCondRiskMinus φ η + δ := by
  obtain ⟨r, ⟨α, hα, rfl⟩, hα_lt⟩ := exists_lt_of_csInf_lt (optCondRiskMinus_nonempty φ η)
    (show optCondRiskMinus φ η < optCondRiskMinus φ η + δ / 2 by linarith)
  let α' : ℝ := if η = 1 / 2 then -|α| else α
  have hα'_le : α' ≤ 0 := by
    dsimp [α']; split_ifs with heq
    · exact neg_nonpos.mpr (abs_nonneg _)
    · change α * (2 * η - 1) ≤ 0 at hα
      have hpos : 0 < 2 * η - 1 := by
        have : 1 / 2 < η := lt_of_le_of_ne hη.1 (Ne.symm heq); linarith
      nlinarith
  have hα'_val : condPhiRisk φ η α' = condPhiRisk φ η α := by
    dsimp [α']; split_ifs with heq
    · subst heq
      by_cases h0 : 0 ≤ α
      · rw [abs_of_nonneg h0]
        have hsym := condPhiRisk_symm φ (1 / 2) α
        have : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
        rw [this] at hsym; exact hsym.symm
      · rw [abs_of_neg (lt_of_not_ge h0), neg_neg]
    · rfl
  rcases lt_or_eq_of_le hα'_le with hneg | hzero
  · exact ⟨α', hneg, by linarith⟩
  · have hC0 : condPhiRisk φ η 0 < optCondRiskMinus φ η + δ / 2 := by linarith [hzero ▸ hα'_val]
    have hC_cont : ContinuousAt (condPhiRisk φ η) 0 := by
      unfold condPhiRisk
      have hneg0 : ContinuousAt (fun x : ℝ => φ (-x)) 0 :=
        (show ContinuousAt φ (-0) by simpa using hcont0).comp continuous_neg.continuousAt
      exact (continuousAt_const.mul hcont0).add (continuousAt_const.mul hneg0)
    rw [Metric.continuousAt_iff] at hC_cont
    obtain ⟨r, hr, hclose⟩ := hC_cont (δ / 2) (by linarith)
    refine ⟨-(r / 2), by linarith, ?_⟩
    have hd : dist (-(r / 2)) 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith
    have hc := hclose hd
    rw [Real.dist_eq, abs_lt] at hc
    linarith

theorem fourDirac_integrable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {w₁ w₂ w₃ w₄ : ℝ} {p₁ p₂ p₃ p₄ : α} (h : α → ℝ) :
    Integrable h (ENNReal.ofReal w₁ • Measure.dirac p₁ + ENNReal.ofReal w₂ • Measure.dirac p₂ +
      ENNReal.ofReal w₃ • Measure.dirac p₃ + ENNReal.ofReal w₄ • Measure.dirac p₄) := by
  have h1 : Integrable h (ENNReal.ofReal w₁ • Measure.dirac p₁) :=
    (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable h (ENNReal.ofReal w₂ • Measure.dirac p₂) :=
    (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
  have h3 : Integrable h (ENNReal.ofReal w₃ • Measure.dirac p₃) :=
    (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
  have h4 : Integrable h (ENNReal.ofReal w₄ • Measure.dirac p₄) :=
    (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
  exact ((h1.add_measure h2).add_measure h3).add_measure h4

theorem fourDirac_integral {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {w₁ w₂ w₃ w₄ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hw₄ : 0 ≤ w₄)
    {p₁ p₂ p₃ p₄ : α} (h : α → ℝ) :
    ∫ p, h p ∂(ENNReal.ofReal w₁ • Measure.dirac p₁ + ENNReal.ofReal w₂ • Measure.dirac p₂ +
      ENNReal.ofReal w₃ • Measure.dirac p₃ + ENNReal.ofReal w₄ • Measure.dirac p₄) =
    w₁ * h p₁ + w₂ * h p₂ + w₃ * h p₃ + w₄ * h p₄ := by
  have h1 : Integrable h (ENNReal.ofReal w₁ • Measure.dirac p₁) :=
    (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable h (ENNReal.ofReal w₂ • Measure.dirac p₂) :=
    (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
  have h3 : Integrable h (ENNReal.ofReal w₃ • Measure.dirac p₃) :=
    (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
  have h4 : Integrable h (ENNReal.ofReal w₄ • Measure.dirac p₄) :=
    (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure ((h1.add_measure h2).add_measure h3) h4,
    integral_add_measure (h1.add_measure h2) h3,
    integral_add_measure h1 h2,
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal hw₁, ENNReal.toReal_ofReal hw₂,
    ENNReal.toReal_ofReal hw₃, ENNReal.toReal_ofReal hw₄]

theorem fourDirac_measureReal {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {w₁ w₂ w₃ w₄ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hw₄ : 0 ≤ w₄)
    {p₁ p₂ p₃ p₄ : α} (S : Set α) :
    (ENNReal.ofReal w₁ • Measure.dirac p₁ + ENNReal.ofReal w₂ • Measure.dirac p₂ +
      ENNReal.ofReal w₃ • Measure.dirac p₃ + ENNReal.ofReal w₄ • Measure.dirac p₄).real S =
    w₁ * (if p₁ ∈ S then 1 else 0) + w₂ * (if p₂ ∈ S then 1 else 0) +
    w₃ * (if p₃ ∈ S then 1 else 0) + w₄ * (if p₄ ∈ S then 1 else 0) := by
  have hd : ∀ (p : α), Measure.dirac p S = if p ∈ S then 1 else 0 := by
    intro p
    by_cases hp : p ∈ S
    · rw [Measure.dirac_apply_of_mem hp, if_pos hp]
    · rw [if_neg hp]
      have hsub : S ⊆ ({p}ᶜ : Set α) := fun q hq hqp => hp (hqp ▸ hq)
      have h0 : Measure.dirac p ({p}ᶜ : Set α) = 0 := by
        rw [Measure.dirac_apply' p (measurableSet_singleton p).compl]; simp
      exact le_antisymm ((measure_mono hsub).trans h0.le) zero_le
  rw [Measure.real, Measure.coe_add, Measure.coe_add, Measure.coe_add,
    Pi.add_apply, Pi.add_apply, Pi.add_apply,
    Measure.coe_smul, Measure.coe_smul, Measure.coe_smul, Measure.coe_smul,
    Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    hd p₁, hd p₂, hd p₃, hd p₄]
  have hterm : ∀ (w : ℝ) (hw : 0 ≤ w) (P : Prop),
      (ENNReal.ofReal w • (if P then (1 : ℝ≥0∞) else 0)) =
        ENNReal.ofReal (w * if P then 1 else 0) := by
    intro w hw P; by_cases hP : P
    · simp [hP]
    · simp [hP]
  rw [hterm w₁ hw₁, hterm w₂ hw₂, hterm w₃ hw₃, hterm w₄ hw₄]
  have hn1 : 0 ≤ w₁ * (if p₁ ∈ S then (1 : ℝ) else 0) := by split_ifs <;> linarith
  have hn2 : 0 ≤ w₂ * (if p₂ ∈ S then (1 : ℝ) else 0) := by split_ifs <;> linarith
  have hn3 : 0 ≤ w₃ * (if p₃ ∈ S then (1 : ℝ) else 0) := by split_ifs <;> linarith
  have hn4 : 0 ≤ w₄ * (if p₄ ∈ S then (1 : ℝ) else 0) := by split_ifs <;> linarith
  rw [← ENNReal.ofReal_add hn1 hn2, ← ENNReal.ofReal_add (add_nonneg hn1 hn2) hn3,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg hn1 hn2) hn3) hn4,
    ENNReal.toReal_ofReal (add_nonneg (add_nonneg (add_nonneg hn1 hn2) hn3) hn4)]

theorem prove_claim_5 : claim_5 := by
  intro d X ε hd hX2 hε φ hφ hcal hcont0 htend0 ξ θ hξ hθ
  rcases hX2 with ⟨x₁, hx₁, x₂, hx₂, hxne⟩
  have hθ_icc : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2⟩
  obtain ⟨γ, hγ, α₁, hα₁, α₂, hα₂, hcomb, hpsi_comb⟩ :=
    biconj_approx_convex_comb hφ hθ_icc (show 0 < ξ / 3 by linarith)
  let η₁ : ℝ := (1 + α₁) / 2
  let η₂ : ℝ := (1 + α₂) / 2
  have hη₁_half : η₁ ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by dsimp [η₁]; linarith [hα₁.1], by dsimp [η₁]; linarith [hα₁.2]⟩
  have hη₂_half : η₂ ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by dsimp [η₂]; linarith [hα₂.1], by dsimp [η₂]; linarith [hα₂.2]⟩
  have hη₁_icc : η₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hη₁_half.1], hη₁_half.2⟩
  have hη₂_icc : η₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hη₂_half.1], hη₂_half.2⟩
  obtain ⟨a₁, ha₁_neg, ha₁_bound⟩ := exists_neg_approx_optCondRiskMinus hφ hcont0 hη₁_half (show 0 < ξ / 3 by linarith)
  obtain ⟨a₂, ha₂_neg, ha₂_bound⟩ := exists_neg_approx_optCondRiskMinus hφ hcont0 hη₂_half (show 0 < ξ / 3 by linarith)
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x => if x = x₁ then a₁ else if x = x₂ then a₂ else -1
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_singleton x₁) measurable_const
      (Measurable.ite (measurableSet_singleton x₂) measurable_const measurable_const)
  have hf_x1 : f x₁ = a₁ := by dsimp [f]; simp
  have hf_x2 : f x₂ = a₂ := by dsimp [f]; simp [hxne.symm]
  let c : ℝ := min (min (-a₁) (-a₂)) 1
  have hc_pos : 0 < c := by dsimp [c]; exact lt_min (lt_min (neg_pos.mpr ha₁_neg) (neg_pos.mpr ha₂_neg)) (by norm_num : (0 : ℝ) < 1)
  have hf_le_neg_c : ∀ x : EuclideanSpace ℝ (Fin d), f x ≤ -c := by
    intro x; dsimp [f, c]
    split_ifs
    · linarith [(min_le_left (min (-a₁) (-a₂)) 1).trans (min_le_left (-a₁) (-a₂))]
    · linarith [(min_le_left (min (-a₁) (-a₂)) 1).trans (min_le_right (-a₁) (-a₂))]
    · linarith [min_le_right (min (-a₁) (-a₂)) 1]
  have hf_neg : ∀ x : EuclideanSpace ℝ (Fin d), f x < 0 := fun x => by linarith [hf_le_neg_c x]
  have hf_prod_ge : ∀ x x' : EuclideanSpace ℝ (Fin d), c * c ≤ f x' * f x := by
    intro x x'
    have h1 : c ≤ -f x' := by linarith [hf_le_neg_c x']
    have h2 : c ≤ -f x := by linarith [hf_le_neg_c x]
    nlinarith
  -- Continuity of psiTransform φ at θ ∈ (0, 1]
  have hpsi_cont := (psiTransform_continuousOn hφ) θ hθ_icc
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds] at hpsi_cont
  obtain ⟨δψ, hδψ, hpsi_close⟩ := hpsi_cont (ξ / 3) (by linarith)
  let τ : ℝ := min (θ / 2) (δψ / 2)
  have hτ_pos : 0 < τ := by dsimp [τ]; exact lt_min (half_pos hθ.1) (half_pos hδψ)
  -- Use Tendsto φ atTop (nhds 0)
  rw [Metric.tendsto_atTop] at htend0
  obtain ⟨M, hM⟩ := htend0 τ hτ_pos
  let lam : ℝ := c * c / max M 1
  have hlam : 0 < lam := div_pos (mul_pos hc_pos hc_pos) (lt_of_lt_of_le (by norm_num) (le_max_right M 1))
  have hphi_small : ∀ x x' : EuclideanSpace ℝ (Fin d), φ (f x' * f x / lam) ≤ τ := by
    intro x x'
    have harg : M ≤ f x' * f x / lam := by
      have h1 : c * c / lam ≤ f x' * f x / lam := div_le_div_of_nonneg_right (hf_prod_ge x x') hlam.le
      have h2 : c * c / lam = max M 1 := by
        dsimp [lam]
        have hcc : c * c ≠ 0 := ne_of_gt (mul_pos hc_pos hc_pos)
        have hm1 : max M 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right M 1))
        field_simp
      linarith [le_max_left M 1]
    have hdist := hM (f x' * f x / lam) harg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hφ _)] at hdist
    exact hdist.le
  -- Construct 4-point measure μ
  let w11 : ℝ := γ * η₁
  let w10 : ℝ := γ * (1 - η₁)
  let w21 : ℝ := (1 - γ) * η₂
  let w20 : ℝ := (1 - γ) * (1 - η₂)
  have hw11 : 0 ≤ w11 := mul_nonneg hγ.1 hη₁_icc.1
  have hw10 : 0 ≤ w10 := mul_nonneg hγ.1 (sub_nonneg.mpr hη₁_icc.2)
  have hw21 : 0 ≤ w21 := mul_nonneg (sub_nonneg.mpr hγ.2) hη₂_icc.1
  have hw20 : 0 ≤ w20 := mul_nonneg (sub_nonneg.mpr hγ.2) (sub_nonneg.mpr hη₂_icc.2)
  have hw_sum : w11 + w10 + w21 + w20 = 1 := by dsimp [w11, w10, w21, w20]; ring
  let μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
    ENNReal.ofReal w11 • Measure.dirac (x₁, (1 : ℝ)) +
    ENNReal.ofReal w10 • Measure.dirac (x₁, (-1 : ℝ)) +
    ENNReal.ofReal w21 • Measure.dirac (x₂, (1 : ℝ)) +
    ENNReal.ofReal w20 • Measure.dirac (x₂, (-1 : ℝ))
  have hprob : IsProbabilityMeasure μ := ⟨by
    have hreal := fourDirac_measureReal hw11 hw10 hw21 hw20 (p₁ := (x₁, (1 : ℝ)))
      (p₂ := (x₁, (-1 : ℝ))) (p₃ := (x₂, (1 : ℝ))) (p₄ := (x₂, (-1 : ℝ))) Set.univ
    simp only [Set.mem_univ, ite_true, mul_one] at hreal
    have hne_top : μ Set.univ ≠ ⊤ := by
      dsimp [μ]
      simp only [Measure.coe_add, Pi.add_apply, Measure.coe_smul, Pi.smul_apply,
        Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
        ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩, ENNReal.ofReal_ne_top⟩, ENNReal.ofReal_ne_top⟩
    rw [← ENNReal.ofReal_toReal hne_top]
    change ENNReal.ofReal (μ.real Set.univ) = 1
    rw [hreal, hw_sum, ENNReal.ofReal_one]⟩
  have hsupp : IsSupportedOn X μ := by
    unfold IsSupportedOn
    have hreal := fourDirac_measureReal hw11 hw10 hw21 hw20 (p₁ := (x₁, (1 : ℝ)))
      (p₂ := (x₁, (-1 : ℝ))) (p₃ := (x₂, (1 : ℝ))) (p₄ := (x₂, (-1 : ℝ)))
      ((X ×ˢ ({(-1 : ℝ), 1} : Set ℝ))ᶜ)
    have hm1 : (x₁, (1 : ℝ)) ∉ ((X ×ˢ ({(-1 : ℝ), 1} : Set ℝ))ᶜ) := fun h => h ⟨hx₁, by simp⟩
    have hm2 : (x₁, (-1 : ℝ)) ∉ ((X ×ˢ ({(-1 : ℝ), 1} : Set ℝ))ᶜ) := fun h => h ⟨hx₁, by simp⟩
    have hm3 : (x₂, (1 : ℝ)) ∉ ((X ×ˢ ({(-1 : ℝ), 1} : Set ℝ))ᶜ) := fun h => h ⟨hx₂, by simp⟩
    have hm4 : (x₂, (-1 : ℝ)) ∉ ((X ×ˢ ({(-1 : ℝ), 1} : Set ℝ))ᶜ) := fun h => h ⟨hx₂, by simp⟩
    simp only [hm1, hm2, hm3, hm4, ite_false, mul_zero, add_zero] at hreal
    have hne_top : μ ((X ×ˢ ({(-1 : ℝ), 1} : Set ℝ))ᶜ) ≠ ⊤ := measure_ne_top μ _
    rw [← ENNReal.ofReal_toReal hne_top]
    change ENNReal.ofReal (μ.real _) = 0
    rw [hreal, ENNReal.ofReal_zero]
  have hint_phi : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ => φ (f p.1 * p.2)) μ :=
    fourDirac_integrable _
  have hbdd_sup : ∀ x ∈ X, BddAbove ((fun x' => φ (f x' * f x / lam)) '' ballIn X ε x) := by
    intro x _
    refine ⟨τ, ?_⟩
    rintro _ ⟨x', _, rfl⟩
    exact hphi_small x x'
  have hint_sup : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ => supBdyPhi X ε φ f lam p.1) μ :=
    fourDirac_integrable _
  have hrob_eq : robRisk X ε μ f = w11 + w21 := by
    unfold robRisk
    rw [fourDirac_measureReal hw11 hw10 hw21 hw20]
    have h11 : (x₁, (1 : ℝ)) ∈ {p : EuclideanSpace ℝ (Fin d) × ℝ | ∃ x' ∈ ballIn X ε p.1, f x' * p.2 ≤ 0} :=
      ⟨x₁, ⟨hx₁, by simp [hε]⟩, by rw [mul_one]; exact (hf_neg x₁).le⟩
    have h10 : (x₁, (-1 : ℝ)) ∉ {p : EuclideanSpace ℝ (Fin d) × ℝ | ∃ x' ∈ ballIn X ε p.1, f x' * p.2 ≤ 0} := by
      rintro ⟨x', _, hle⟩; linarith [hf_neg x']
    have h21 : (x₂, (1 : ℝ)) ∈ {p : EuclideanSpace ℝ (Fin d) × ℝ | ∃ x' ∈ ballIn X ε p.1, f x' * p.2 ≤ 0} :=
      ⟨x₂, ⟨hx₂, by simp [hε]⟩, by rw [mul_one]; exact (hf_neg x₂).le⟩
    have h20 : (x₂, (-1 : ℝ)) ∉ {p : EuclideanSpace ℝ (Fin d) × ℝ | ∃ x' ∈ ballIn X ε p.1, f x' * p.2 ≤ 0} := by
      rintro ⟨x', _, hle⟩; linarith [hf_neg x']
    simp only [h11, h10, h21, h20, ite_true, ite_false, mul_one, mul_zero, add_zero]
  have hnat_star_eq : natRiskStar μ = w10 + w20 := by
    have hconst1 : natRisk μ (fun _ => (1 : ℝ)) = w10 + w20 := by
      unfold natRisk
      rw [fourDirac_measureReal hw11 hw10 hw21 hw20]
      simp only [Set.mem_ofPred_eq]
      norm_num
    apply le_antisymm
    · rw [← hconst1]
      exact csInf_le ⟨0, by rintro _ ⟨g, _, rfl⟩; exact measureReal_nonneg⟩
        ⟨fun _ => 1, measurable_const, rfl⟩
    · refine le_csInf ⟨natRisk μ (fun _ => 1), fun _ => 1, measurable_const, rfl⟩ ?_
      rintro _ ⟨g, _, rfl⟩
      unfold natRisk
      rw [fourDirac_measureReal hw11 hw10 hw21 hw20]
      simp only [Set.mem_ofPred_eq]
      have hpair : ∀ (z η γ' : ℝ), 0 ≤ γ' → (1 / 2 : ℝ) ≤ η → η ≤ 1 →
          γ' * (1 - η) ≤ γ' * η * (if z * 1 ≤ 0 then 1 else 0) +
            γ' * (1 - η) * (if z * (-1) ≤ 0 then 1 else 0) := by
        intro z η γ' hγ' hη hη1
        by_cases hz : 0 < z
        · have h1 : ¬ (z * 1 ≤ 0) := by linarith
          have h2 : z * (-1) ≤ 0 := by linarith
          rw [if_neg h1, if_pos h2]; linarith
        · have h1 : z * 1 ≤ 0 := by linarith
          rw [if_pos h1]
          have hnonneg : 0 ≤ γ' * (1 - η) * (if z * (-1) ≤ 0 then (1 : ℝ) else 0) := by
            by_cases h2 : z * (-1) ≤ 0
            · rw [if_pos h2]; nlinarith
            · rw [if_neg h2]; linarith
          nlinarith
      have h1 := hpair (g x₁) η₁ γ hγ.1 hη₁_half.1 hη₁_half.2
      have h2 := hpair (g x₂) η₂ (1 - γ) (sub_nonneg.mpr hγ.2) hη₂_half.1 hη₂_half.2
      dsimp [w11, w10, w21, w20]
      linarith
  have hθ_exact : robRisk X ε μ f - natRiskStar μ = θ := by
    rw [hrob_eq, hnat_star_eq]
    dsimp [w11, w10, w21, w20, η₁, η₂]
    linarith [hcomb]
  have hphi_f_eq : phiRisk μ φ f = γ * condPhiRisk φ η₁ a₁ + (1 - γ) * condPhiRisk φ η₂ a₂ := by
    unfold phiRisk
    rw [fourDirac_integral hw11 hw10 hw21 hw20]
    rw [hf_x1, hf_x2]
    unfold condPhiRisk
    dsimp [w11, w10, w21, w20]
    ring
  have hphi_star_eq : phiRiskStar μ φ = γ * optCondRisk φ η₁ + (1 - γ) * optCondRisk φ η₂ := by
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun δ hδ => ?_
      obtain ⟨r₁, ⟨b₁, rfl⟩, hb₁⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _)
        (show optCondRisk φ η₁ < optCondRisk φ η₁ + δ by linarith)
      obtain ⟨r₂, ⟨b₂, rfl⟩, hb₂⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _)
        (show optCondRisk φ η₂ < optCondRisk φ η₂ + δ by linarith)
      let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x => if x = x₁ then b₁ else b₂
      have hg_meas : Measurable g :=
        Measurable.ite (measurableSet_singleton x₁) measurable_const measurable_const
      have hle_star : phiRiskStar μ φ ≤ phiRisk μ φ g :=
        csInf_le ⟨0, by rintro _ ⟨g', _, _, rfl⟩; exact integral_nonneg fun p => hφ _⟩
          ⟨g, hg_meas, fourDirac_integrable _, rfl⟩
      have hphi_g : phiRisk μ φ g = γ * condPhiRisk φ η₁ b₁ + (1 - γ) * condPhiRisk φ η₂ b₂ := by
        unfold phiRisk
        rw [fourDirac_integral hw11 hw10 hw21 hw20]
        have hg1 : g x₁ = b₁ := by dsimp [g]; simp
        have hg2 : g x₂ = b₂ := by dsimp [g]; simp [hxne.symm]
        rw [hg1, hg2]
        unfold condPhiRisk
        dsimp [w11, w10, w21, w20]
        ring
      have hbound : γ * condPhiRisk φ η₁ b₁ + (1 - γ) * condPhiRisk φ η₂ b₂ ≤
          γ * optCondRisk φ η₁ + (1 - γ) * optCondRisk φ η₂ + δ := by
        nlinarith [hγ.1, hγ.2]
      linarith
    · refine le_csInf ⟨phiRisk μ φ (fun _ => 0), fun _ => 0, measurable_const,
        fourDirac_integrable _, rfl⟩ ?_
      rintro _ ⟨g, _, _, rfl⟩
      unfold phiRisk
      rw [fourDirac_integral hw11 hw10 hw21 hw20]
      have h1 := optCondRisk_le hφ hη₁_icc (g x₁)
      have h2 := optCondRisk_le hφ hη₂_icc (g x₂)
      unfold condPhiRisk at h1 h2
      dsimp [w11, w10, w21, w20]
      have hrew : γ * η₁ * φ (g x₁ * 1) + γ * (1 - η₁) * φ (g x₁ * (-1)) +
          (1 - γ) * η₂ * φ (g x₂ * 1) + (1 - γ) * (1 - η₂) * φ (g x₂ * (-1)) =
          γ * (η₁ * φ (g x₁) + (1 - η₁) * φ (-g x₁)) +
          (1 - γ) * (η₂ * φ (g x₂) + (1 - η₂) * φ (-g x₂)) := by
        simp only [mul_one, mul_neg_one]; ring
      rw [hrew]
      nlinarith [hγ.1, hγ.2]
  let E_sup : ℝ := ∫ p, supBdyPhi X ε φ f lam p.1 ∂μ
  have hsup_range : ∀ x ∈ X, 0 ≤ supBdyPhi X ε φ f lam x ∧ supBdyPhi X ε φ f lam x ≤ τ := by
    intro x hx
    have hself : x ∈ ballIn X ε x := ⟨hx, by simp [hε]⟩
    refine ⟨(hφ _).trans (le_csSup (hbdd_sup x hx) ⟨x, hself, rfl⟩), ?_⟩
    refine csSup_le ⟨φ (f x * f x / lam), x, hself, rfl⟩ ?_
    rintro _ ⟨x', _, rfl⟩
    exact hphi_small x x'
  have hE_nonneg : 0 ≤ E_sup := by
    dsimp [E_sup]
    rw [fourDirac_integral hw11 hw10 hw21 hw20]
    nlinarith [(hsup_range x₁ hx₁).1, (hsup_range x₂ hx₂).1]
  have hE_le_tau : E_sup ≤ τ := by
    dsimp [E_sup]
    rw [fourDirac_integral hw11 hw10 hw21 hw20]
    have h1 := (hsup_range x₁ hx₁).2
    have h2 := (hsup_range x₂ hx₂).2
    calc w11 * supBdyPhi X ε φ f lam x₁ + w10 * supBdyPhi X ε φ f lam x₁ +
          w21 * supBdyPhi X ε φ f lam x₂ + w20 * supBdyPhi X ε φ f lam x₂
        ≤ (w11 + w10 + w21 + w20) * τ := by nlinarith
      _ = τ := by rw [hw_sum, one_mul]
  have harg_icc : θ - E_sup ∈ Set.Icc (0 : ℝ) 1 := by
    have htau1 : τ ≤ θ / 2 := min_le_left _ _
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hpsi_close_val : psiTransform φ θ ≤ psiTransform φ (θ - E_sup) + ξ / 3 := by
    have hdist : dist (θ - E_sup) θ < δψ := by
      rw [Real.dist_eq]
      have : θ - E_sup - θ = -E_sup := by ring
      rw [this, abs_neg, abs_of_nonneg hE_nonneg]
      have htau2 : τ ≤ δψ / 2 := min_le_right _ _
      linarith
    have hc := hpsi_close harg_icc hdist
    rw [Real.dist_eq, abs_lt] at hc
    linarith [hc.1]
  have hleft : psiTransform φ (θ - E_sup) ≤ phiRisk μ φ f - phiRiskStar μ φ := by
    have hmono : psiTransform φ (θ - E_sup) ≤ psiTransform φ θ :=
      psiTransform_monotoneOn hφ harg_icc hθ_icc (by linarith)
    have hconv := (psiTransform_convexOn hφ).2 hα₁ hα₂ hγ.1 (sub_nonneg.mpr hγ.2) (by ring)
    simp only [smul_eq_mul] at hconv
    rw [hcomb] at hconv
    have h1 : psiTransform φ α₁ ≤ optCondRiskMinus φ η₁ - optCondRisk φ η₁ :=
      psiTransform_le_psiTilde hφ hα₁
    have h2 : psiTransform φ α₂ ≤ optCondRiskMinus φ η₂ - optCondRisk φ η₂ :=
      psiTransform_le_psiTilde hφ hα₂
    have ha1_feas : a₁ * (2 * η₁ - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha₁_neg.le (by linarith [hη₁_half.1])
    have ha2_feas : a₂ * (2 * η₂ - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha₂_neg.le (by linarith [hη₂_half.1])
    have hge1 : optCondRiskMinus φ η₁ ≤ condPhiRisk φ η₁ a₁ := optCondRiskMinus_le hφ hη₁_icc ha1_feas
    have hge2 : optCondRiskMinus φ η₂ ≤ condPhiRisk φ η₂ a₂ := optCondRiskMinus_le hφ hη₂_icc ha2_feas
    rw [hphi_f_eq, hphi_star_eq]
    nlinarith [hγ.1, hγ.2]
  have hright : phiRisk μ φ f - phiRiskStar μ φ ≤ psiTransform φ (θ - E_sup) + ξ := by
    rw [hphi_f_eq, hphi_star_eq]
    have hstep1 : γ * condPhiRisk φ η₁ a₁ + (1 - γ) * condPhiRisk φ η₂ a₂ -
        (γ * optCondRisk φ η₁ + (1 - γ) * optCondRisk φ η₂) ≤
        γ * psiTilde φ α₁ + (1 - γ) * psiTilde φ α₂ + ξ / 3 := by
      unfold psiTilde
      dsimp only [η₁, η₂] at ha₁_bound ha₂_bound ⊢
      nlinarith [hγ.1, hγ.2]
    linarith
  exact ⟨μ, f, lam, hprob, hsupp, hf_meas, hlam, hint_phi, hbdd_sup, hint_sup,
    hθ_exact, hleft, hright⟩

end Audit.A3471

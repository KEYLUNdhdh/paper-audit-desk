import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s19

noncomputable def eChar (t : ZMod 3) : ℂ :=
  if t = 0 then 1
  else if t = 1 then (-1 / 2 + (Real.sqrt 3 / 2) * Complex.I)
  else (-1 / 2 - (Real.sqrt 3 / 2) * Complex.I)

noncomputable def dot3 {N : ℕ} (a x : Fin N → ZMod 3) : ZMod 3 :=
  ∑ i, a i * x i

noncomputable def fourierA {N : ℕ} (A : Finset (Fin N → ZMod 3)) (x : Fin N → ZMod 3) : ℂ :=
  ((3 : ℂ) ^ N)⁻¹ * ∑ a ∈ A, eChar (dot3 a x)

noncomputable def rhoOf {N : ℕ} (A : Finset (Fin N → ZMod 3)) : ℝ :=
  (A.card : ℝ) / (3 : ℝ) ^ N

noncomputable def IsCapSet {N : ℕ} (A : Finset (Fin N → ZMod 3)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → a ≠ c → b ≠ c → a + b + c ≠ 0

noncomputable def IsLargeCapSet {N : ℕ} (ε : ℝ) (A : Finset (Fin N → ZMod 3)) : Prop :=
  (3 : ℝ) ^ N / (N : ℝ) ^ (1 + ε) < (A.card : ℝ)

noncomputable def spectrumOf {N : ℕ} (A : Finset (Fin N → ZMod 3)) : Finset (Fin N → ZMod 3) :=
  Finset.univ.filter (fun x => x ≠ 0 ∧ (rhoOf A) ^ 2 ≤ ‖fourierA A x‖)

noncomputable def codim3 {N : ℕ} (V : Submodule (ZMod 3) (Fin N → ZMod 3)) : ℕ :=
  Module.finrank (ZMod 3) (Fin N → ZMod 3) - Module.finrank (ZMod 3) V

noncomputable def dim3 {N : ℕ} (V : Submodule (ZMod 3) (Fin N → ZMod 3)) : ℕ :=
  Module.finrank (ZMod 3) V

noncomputable def hasNoStrongIncrements {N : ℕ} (A : Finset (Fin N → ZMod 3)) : Prop :=
  ∀ V : Submodule (ZMod 3) (Fin N → ZMod 3),
    ((codim3 V : ℕ) : ℝ) ≤ (N : ℝ) / 2 →
    ((({a | a ∈ A ∧ a ∈ V} : Set (Fin N → ZMod 3)).ncard : ℝ) / ((3 : ℝ) ^ (dim3 V)) ≤
      rhoOf A + 20 * ((codim3 V : ℕ) : ℝ) * rhoOf A / (N : ℝ))

noncomputable def E4count {N : ℕ} (S : Finset (Fin N → ZMod 3)) : ℕ :=
  ∑ x1 ∈ S, ∑ x2 ∈ S, ∑ x3 ∈ S, ∑ x4 ∈ S,
    if x1 + x2 = x3 + x4 then 1 else 0

noncomputable def E8count {N : ℕ} (S : Finset (Fin N → ZMod 3)) : ℕ :=
  ∑ x1 ∈ S, ∑ x2 ∈ S, ∑ x3 ∈ S, ∑ x4 ∈ S,
  ∑ x5 ∈ S, ∑ x6 ∈ S, ∑ x7 ∈ S, ∑ x8 ∈ S,
    if x1 + x2 + x3 + x4 = x5 + x6 + x7 + x8 then 1 else 0

noncomputable def sgn3 {N : ℕ} (s : Bool) (x : Fin N → ZMod 3) : Fin N → ZMod 3 :=
  if s then x else -x

noncomputable def signedQuadCount {N : ℕ} (a : Fin N → ZMod 3) (S : Finset (Fin N → ZMod 3)) : ℕ :=
  ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
  ∑ s1 : Bool, ∑ s2 : Bool, ∑ s3 : Bool, ∑ s4 : Bool,
    if sgn3 s1 a + sgn3 s2 b = sgn3 s3 c + sgn3 s4 d then 1 else 0

noncomputable def IsRobustAdditivelyNonSmoothing {N : ℕ} (δ : ℝ) (Δ : Finset (Fin N → ZMod 3)) : Prop :=
  (∀ x ∈ Δ, -x ∈ Δ) ∧
  ∃ C : ℝ, 0 < C ∧
    (N : ℝ) ^ (3 : ℝ) ≤ C * (Δ.card : ℝ) ∧
    (Δ.card : ℝ) ≤ C * (N : ℝ) ^ (3 + δ) ∧
    (∀ S : Finset (Fin N → ZMod 3), S ⊆ Δ → (∀ x ∈ S, -x ∈ S) →
      3 / 5 * (Δ.card : ℝ) ≤ (S.card : ℝ) →
      (N : ℝ) ^ (7 - δ) ≤ C * (E4count S : ℝ)) ∧
    (E8count Δ : ℝ) ≤ C * (N : ℝ) ^ (15 + δ) ∧
    (∀ a ∈ Δ, (signedQuadCount a Δ : ℝ) ≤ C * (N : ℝ) ^ (4 + δ))

noncomputable def claim_1 : Prop :=
  ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε →
  ∀ A : Finset (Fin N → ZMod 3),
    IsCapSet A → IsLargeCapSet ε A → hasNoStrongIncrements A →
    ∃ Δ' : Finset (Fin N → ZMod 3), Δ' ⊆ spectrumOf A ∧
      ∃ δ : ℝ, 0 ≤ δ ∧ (∃ C : ℝ, 0 ≤ C ∧ δ ≤ C * ε) ∧
        IsRobustAdditivelyNonSmoothing δ Δ'

end Audit.A3490s19

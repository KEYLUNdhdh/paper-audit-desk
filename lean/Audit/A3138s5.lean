import Mathlib

set_option autoImplicit false

namespace Audit.A3138s5

noncomputable def avgE {ι : Type*} [Fintype ι] (F : ι → ℝ) : ℝ :=
  (∑ i, F i) / (Fintype.card ι : ℝ)

noncomputable def cubePt {X A : Type*} (m0 m1 : A → X) (ω : A → Fin 2) : A → X :=
  fun α => if ω α = 0 then m0 α else m1 α

noncomputable def boxPow {X B : Type*} [Fintype X] [Fintype B] [DecidableEq B] (g : (B → X) → ℝ) : ℝ :=
  avgE (fun p : (B → X) × (B → X) => ∏ ω : B → Fin 2, g (cubePt p.1 p.2 ω))

noncomputable def boxNorm {X B : Type*} [Fintype X] [Fintype B] [DecidableEq B] (g : (B → X) → ℝ) : ℝ :=
  (boxPow g) ^ ((1 : ℝ) / (2 : ℝ) ^ (Fintype.card B))

noncomputable def weightedBoxPow {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]
    (f : (A → X) → ℝ)
    (ν : ∀ α : A, ({β // β ≠ α} → X) → ℝ) : ℝ :=
  avgE (fun p : (A → X) × (A → X) =>
    (∏ ω : A → Fin 2, f (cubePt p.1 p.2 ω)) *
    ∏ α : A, ∏ ω : ({β // β ≠ α} → Fin 2),
      ν α (fun β => if ω β = 0 then p.1 β.1 else p.2 β.1))

noncomputable def weightedBoxNorm {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]
    (f : (A → X) → ℝ)
    (ν : ∀ α : A, ({β // β ≠ α} → X) → ℝ) : ℝ :=
  (weightedBoxPow f ν) ^ ((1 : ℝ) / (2 : ℝ) ^ (Fintype.card A))

def claim_1 : Prop :=
  ∀ (X A : Type*) [Fintype X] [Nonempty X] [Fintype A] [Nonempty A] [DecidableEq A]
    (f : (A → X) → ℝ)
    (fα : ∀ α : A, ({β // β ≠ α} → X) → ℝ)
    (να : ∀ α : A, ({β // β ≠ α} → X) → ℝ),
    (∀ (α : A) (y : {β // β ≠ α} → X), |fα α y| ≤ να α y) →
    (∀ (α : A) (y : {β // β ≠ α} → X), 0 ≤ να α y) →
    |(avgE (fun m : A → X => f m * ∏ α : A, fα α (fun β => m β.1)))| ≤
      |weightedBoxNorm f να| *
        ∏ α : A, (boxNorm (να α)) ^ ((1 : ℝ) / 2)

end Audit.A3138s5

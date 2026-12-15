import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3804s6

def gaussCoeff (q n l : ℕ) : ℚ :=
  ∏ i ∈ Finset.range l, (((q : ℚ) ^ (n - i) - 1) / ((q : ℚ) ^ (l - i) - 1))

noncomputable def subspaceDist {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (A B : Submodule K W) : ℕ :=
  Module.finrank K ↥(A ⊔ B) - Module.finrank K ↥(A ⊓ B)

noncomputable def minDistance {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (C : Set (Submodule K W)) : ℕ :=
  sInf {d | ∃ X ∈ C, ∃ Y ∈ C, X ≠ Y ∧ d = subspaceDist X Y}

noncomputable def grassmannianSet {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (l : ℕ) : Set (Submodule K W) :=
  {U | Module.finrank K ↥U = l}

noncomputable def sphereSet {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (V : Submodule K W) (l t : ℕ) : Set (Submodule K W) :=
  {U | Module.finrank K ↥U = l ∧ subspaceDist U V ≤ 2 * t}

def claim_1 : Prop :=
  ∀ (K W : Type) [Field K] [Fintype K] [DecidableEq K] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] (N l t s : ℕ),
    Module.finrank K W = N → l ≤ N → 0 < t → t ≤ l → t - 1 ≤ N - l →
    s = (t - 1) / 2 → s ≤ l → s ≤ N - l →
    ∀ C : Set (Submodule K W), C ⊆ grassmannianSet l →
      minDistance C ≥ 2 * t →
      (∀ V : Submodule K W, Module.finrank K ↥V = l →
        ((C.ncard : ℚ) ≤ (grassmannianSet (K := K) (W := W) l).ncard /
            (sphereSet V l s).ncard ∧
        (grassmannianSet (K := K) (W := W) l).ncard /
            (sphereSet V l s).ncard =
          gaussCoeff (Fintype.card K) N l / (sphereSet V l s).ncard ∧
        gaussCoeff (Fintype.card K) N l / (sphereSet V l s).ncard <
          gaussCoeff (Fintype.card K) N l /
            ((Fintype.card K : ℚ) ^ (s ^ 2) * gaussCoeff (Fintype.card K) l s *
              gaussCoeff (Fintype.card K) (N - l) s) ∧
        gaussCoeff (Fintype.card K) N l /
            ((Fintype.card K : ℚ) ^ (s ^ 2) * gaussCoeff (Fintype.card K) l s *
              gaussCoeff (Fintype.card K) (N - l) s) <
          4 * (Fintype.card K : ℚ) ^ ((l - s) * (N - s - l)))) ∧
      (∃ C' : Set (Submodule K W), C' ⊆ grassmannianSet l ∧
        minDistance C' ≥ 2 * t ∧
        ∀ V : Submodule K W, Module.finrank K ↥V = l →
        ((C.ncard : ℚ) ≥ (grassmannianSet (K := K) (W := W) l).ncard /
            (sphereSet V l (t - 1)).ncard ∧
        (grassmannianSet (K := K) (W := W) l).ncard /
            (sphereSet V l (t - 1)).ncard =
          gaussCoeff (Fintype.card K) N l / (sphereSet V l (t - 1)).ncard ∧
        gaussCoeff (Fintype.card K) N l / (sphereSet V l (t - 1)).ncard >
          gaussCoeff (Fintype.card K) N l /
            (((t - 1 : ℕ) : ℚ) * (Fintype.card K : ℚ) ^ ((t - 1) ^ 2) *
              gaussCoeff (Fintype.card K) l t *
              gaussCoeff (Fintype.card K) (N - l) (t - 1)) ∧
        gaussCoeff (Fintype.card K) N l /
            (((t - 1 : ℕ) : ℚ) * (Fintype.card K : ℚ) ^ ((t - 1) ^ 2) *
              gaussCoeff (Fintype.card K) l t *
              gaussCoeff (Fintype.card K) (N - l) (t - 1)) >
          (1 / (16 * (t : ℚ))) *
            (Fintype.card K : ℚ) ^ ((l - t + 1) * (N - t - l + 1))))

end Audit.A3804s6

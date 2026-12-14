import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s18

def cDiffUniform {K : Type} [Fintype K] [Field K] [DecidableEq K]
    (c : K) (F : K → K) : Prop :=
  (∀ a b : K, (Finset.univ.filter fun x => F (x + a) - c * F x = b).card ≤ 2) ∧
    (∃ a b : K, (Finset.univ.filter fun x => F (x + a) - c * F x = b).card = 2)

def cDiffUniformOne {K : Type} [Fintype K] [Field K] [DecidableEq K]
    (c : K) (F : K → K) : Prop :=
  ∀ a : K, Function.Bijective (fun x => F (x + a) - c * F x)

def inD0 {K : Type} [Fintype K] [Field K] [DecidableEq K]
    (ω : K) (y : K) : Prop := y ≠ 0 ∧ y ^ 85 = 1

def cyclotomicF {K : Type} [Field K] (ω : K) (x : K) : K :=
  x * (x ^ 85 + x ^ 170 + ω)

def claim_1 : Prop :=
  ∀ (K : Type) [Fintype K] [Field K] [DecidableEq K],
    Fintype.card K = 256 →
    ∀ (ω : K),
      orderOf ω = 255 →
      ∀ (c : K),
        c ≠ 1 →
        ((inD0 ω (1 - (3 : K) / ((1 - c) * (ω + (3 : K) - 1))) ∧
          inD0 ω (1 + (3 : K) / ((1 - c) * (ω - 1)))) ∨
          (inD0 ω (1 + (c * 3) / ((1 - c) * (ω + (3 : K) - 1))) ∧
            inD0 ω (1 - (c * 3) / ((1 - c) * (ω - 1))))) →
        if c = 0 then
          cDiffUniformOne c (cyclotomicF ω)
        else
          cDiffUniform c (cyclotomicF ω)

end Audit.A3475s18

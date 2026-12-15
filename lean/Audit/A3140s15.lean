import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s15

noncomputable def trK {K : Type} [Field K] [Algebra (ZMod 3) K] [Module.Finite (ZMod 3) K] [Module.Free (ZMod 3) K] (x : K) : ZMod 3 :=
  Algebra.trace (ZMod 3) K x

noncomputable def HK {K : Type} [Field K] [Algebra (ZMod 3) K] [Module.Finite (ZMod 3) K] [Module.Free (ZMod 3) K] (x : K) : ZMod 3 :=
  trK (2 * x + 2 * x ^ 5 + x ^ 41)

noncomputable def QK {K : Type} [Field K] [Algebra (ZMod 3) K] [Module.Finite (ZMod 3) K] [Module.Free (ZMod 3) K] (x : K) : ZMod 3 :=
  trK (2 * x ^ 2 + 2 * x ^ 10 + x ^ 82)

noncomputable def DQK {K : Type} [Field K] [DecidableEq K] [Fintype K] [Algebra (ZMod 3) K] [Module.Finite (ZMod 3) K] [Module.Free (ZMod 3) K] : Finset K :=
  Finset.univ.filter fun x => x ≠ 0 ∧ QK x = 0

noncomputable def codewordK {K : Type} [Field K] [DecidableEq K] [Fintype K] [Algebra (ZMod 3) K] [Module.Finite (ZMod 3) K] [Module.Free (ZMod 3) K] (b : K) : DQK (K := K) → ZMod 3 :=
  fun d => trK (b * d.1)

noncomputable def weightK {K : Type} [Field K] [DecidableEq K] [Fintype K] [Algebra (ZMod 3) K] [Module.Finite (ZMod 3) K] [Module.Free (ZMod 3) K] (b : K) : ℕ :=
  (Finset.univ.filter fun d => codewordK (K := K) b d ≠ 0).card

noncomputable def codeK {K : Type} [Field K] [DecidableEq K] [Fintype K] [Algebra (ZMod 3) K] [Module.Finite (ZMod 3) K] [Module.Free (ZMod 3) K] : Submodule (ZMod 3) (DQK (K := K) → ZMod 3) :=
  Submodule.span (ZMod 3) (Set.range (codewordK (K := K)))

noncomputable def enumeratorK {K : Type} [Field K] [DecidableEq K] [Fintype K] [Algebra (ZMod 3) K] [Module.Finite (ZMod 3) K] [Module.Free (ZMod 3) K] : Polynomial ℕ :=
  ∑ b : K, Polynomial.X ^ (weightK (K := K) b)

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] [Fintype K] [Algebra (ZMod 3) K] [Module.Finite (ZMod 3) K] [Module.Free (ZMod 3) K],
    Fintype.card K = 3 ^ 5 →
    Module.finrank (ZMod 3) K = 5 →
    (∀ x : K, HK x = trK (2 * x + 2 * x ^ 5 + x ^ 41)) ∧
    (∀ x : K, QK x = trK (2 * x ^ 2 + 2 * x ^ 10 + x ^ 82)) ∧
    (∀ x : K, QK x = HK (x ^ 2)) ∧
    (DQK (K := K)).card = 80 ∧
    Module.finrank (ZMod 3) (codeK (K := K)) = 5 ∧
    (∀ b : K, weightK (K := K) b ≠ 0 → 48 ≤ weightK (K := K) b) ∧
    (∃ b : K, weightK (K := K) b = 48) ∧
    enumeratorK (K := K) =
      1 + 90 * Polynomial.X ^ 48 + 80 * Polynomial.X ^ 54 +
        72 * Polynomial.X ^ 60

end Audit.A3140s15

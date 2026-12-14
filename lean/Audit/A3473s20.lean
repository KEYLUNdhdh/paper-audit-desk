import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s20

def hammingWeight {n : ℕ} (v : Fin n -> ZMod 3) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card

noncomputable def minDistance {n : ℕ} (C : Submodule (ZMod 3) (Fin n -> ZMod 3)) : ℕ :=
  sInf {w | ∃ v, v ∈ C ∧ v ≠ 0 ∧ hammingWeight v = w}

noncomputable def orthCode {n : ℕ} (C : Submodule (ZMod 3) (Fin n -> ZMod 3)) :
    Submodule (ZMod 3) (Fin n -> ZMod 3) where
  carrier := {v | ∀ u ∈ C, ∑ i, u i * v i = 0}
  add_mem' := by
    intro a b ha hb u hu
    calc ∑ i, u i * (a i + b i)
        = ∑ i, (u i * a i + u i * b i) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = 0 := by
          rw [Finset.sum_add_distrib, ha u hu, hb u hu, add_zero]
  zero_mem' := by
    intro u hu
    simp
  smul_mem' := by
    intro c a ha u hu
    calc ∑ i, u i * (c • a) i
        = c * ∑ i, u i * a i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp
          ring
      _ = 0 := by
          rw [ha u hu, mul_zero]

def cyclicShift2186 (v : Fin 2186 -> ZMod 3) : Fin 2186 -> ZMod 3 :=
  fun i => if i.val = 0 then v ⟨2185, by norm_num⟩
    else v ⟨i.val - 1, by have h := i.isLt; omega⟩

def isCyclic2186 (C : Submodule (ZMod 3) (Fin 2186 -> ZMod 3)) : Prop :=
  ∀ v ∈ C, cyclicShift2186 v ∈ C

def isOptimal2186 (C : Submodule (ZMod 3) (Fin 2186 -> ZMod 3)) : Prop :=
  ∀ D : Submodule (ZMod 3) (Fin 2186 -> ZMod 3),
    Module.finrank (ZMod 3) D = Module.finrank (ZMod 3) C ->
    minDistance D ≤ minDistance C

noncomputable def paperCode2186 {K : Type} [Field K] [Algebra (ZMod 3) K]
    [Module.Finite (ZMod 3) K] [Module.Free (ZMod 3) K] (π : K) :
    Submodule (ZMod 3) (Fin 2186 -> ZMod 3) :=
  Submodule.span (ZMod 3)
    {v | ∃ a b : K, ∀ t : Fin 2186,
      v t = Algebra.trace (ZMod 3) K
        (a * (-π) ^ t.val + b * π ^ (((3 ^ 6 + 1) * t.val) / 2))}

noncomputable def genPoly2186 : Polynomial (ZMod 3) :=
  Polynomial.X ^ 14 + 2 * Polynomial.X ^ 13 + Polynomial.X ^ 11 +
    2 * Polynomial.X ^ 10 + Polynomial.X ^ 6 + Polynomial.X ^ 5 + 2

noncomputable def polyOfVec2186 (v : Fin 2186 -> ZMod 3) : Polynomial (ZMod 3) :=
  ∑ i : Fin 2186, Polynomial.C (v i) * Polynomial.X ^ i.val

def hasGenPoly2186 (C : Submodule (ZMod 3) (Fin 2186 -> ZMod 3))
    (g : Polynomial (ZMod 3)) : Prop :=
  ∀ v : Fin 2186 -> ZMod 3, v ∈ C ↔ g ∣ polyOfVec2186 v

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Algebra (ZMod 3) K] [Fintype K]
      [Module.Finite (ZMod 3) K] [Module.Free (ZMod 3) K],
    Fintype.card K = 2187 ->
    ∀ π : K, π ≠ 0 -> (∀ x : K, x ≠ 0 -> ∃ i : ℕ, π ^ i = x) ->
      0 < 7 ∧ 0 < 6 ∧ Nat.gcd 7 6 = 1 ∧
      Odd (7 / Nat.gcd 7 6) ∧ 3 ≤ 7 / Nat.gcd 7 6 ∧
      Nat.Prime 3 ∧ Odd 3 ∧ (3 : ℕ) ^ Nat.gcd 7 6 = 3 ∧
      Even 6 ∧ Odd (Nat.gcd 7 6) ∧
      (∃ lam : K, (∃ c : ZMod 3, algebraMap (ZMod 3) K c = lam) ∧
        ¬ ∃ x : K, x * x = lam) ∧
      ∃ Cperp : Submodule (ZMod 3) (Fin 2186 -> ZMod 3),
        Cperp = orthCode (paperCode2186 π) ∧
        Module.finrank (ZMod 3) Cperp = 14 ∧
        minDistance Cperp = 4 ∧
        isCyclic2186 Cperp ∧
        isOptimal2186 Cperp ∧
        hasGenPoly2186 Cperp genPoly2186 ∧
        genPoly2186 =
          Polynomial.X ^ 14 + 2 * Polynomial.X ^ 13 + Polynomial.X ^ 11 +
            2 * Polynomial.X ^ 10 + Polynomial.X ^ 6 + Polynomial.X ^ 5 + 2

end Audit.A3473s20

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s17

instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

noncomputable def primU (m : ℕ) : (GaloisField 3 m)ˣ :=
  Classical.choose (IsCyclic.exists_generator (α := (GaloisField 3 m)ˣ))

noncomputable def prim3 (m : ℕ) : GaloisField 3 m :=
  (primU m : GaloisField 3 m)

noncomputable def vecC (m k : ℕ) (a b : GaloisField 3 m) : Fin (3 ^ m - 1) → ZMod 3 :=
  fun t => Algebra.trace (ZMod 3) (GaloisField 3 m)
    (a * (- prim3 m) ^ t.val + b * prim3 m ^ (((3 ^ k + 1) * t.val) / 2))

noncomputable def codeC (m k : ℕ) : Submodule (ZMod 3) (Fin (3 ^ m - 1) → ZMod 3) :=
  Submodule.span (ZMod 3) (Set.range fun ab : GaloisField 3 m × GaloisField 3 m =>
    vecC m k ab.1 ab.2)

noncomputable def dualCode (m k : ℕ) : Submodule (ZMod 3) (Fin (3 ^ m - 1) → ZMod 3) where
  carrier := {v | ∀ u ∈ codeC m k, ∑ i, u i * v i = 0}
  add_mem' := by
    intro a b ha hb u hu
    simp [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha u hu, hb u hu]
  zero_mem' := by
    intro u hu
    simp
  smul_mem' := by
    intro c a ha u hu
    have h := ha u hu
    have heq : (∑ i, u i * (c • a) i) = c * (∑ i, u i * a i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_left_comm, mul_comm]
    rw [heq, h, mul_zero]

def hamWt {n : ℕ} (v : Fin n → ZMod 3) : ℕ :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

noncomputable def minDist {n : ℕ} (C : Submodule (ZMod 3) (Fin n → ZMod 3)) : ℕ :=
  sInf {w | ∃ v ∈ C, v ≠ 0 ∧ hamWt v = w}

def IsOptimalCode {n : ℕ} (C : Submodule (ZMod 3) (Fin n → ZMod 3)) (d dim : ℕ) : Prop :=
  Module.finrank (ZMod 3) C = dim ∧ minDist C = d ∧
    ∀ D : Submodule (ZMod 3) (Fin n → ZMod 3),
      Module.finrank (ZMod 3) D = dim → minDist D ≤ d

def claim_1 : Prop :=
  ∀ m k : ℕ, 0 < m → 0 < k → Odd (Nat.gcd m k) → Even k →
    Odd (m / Nat.gcd m k) → 3 ≤ m / Nat.gcd m k →
    IsOptimalCode (dualCode m k) 4 (3 ^ m - 1 - 2 * m)

end Audit.A3473s17

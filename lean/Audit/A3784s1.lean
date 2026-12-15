import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3784s1

noncomputable def hammingWeight {F : Type} [Field F] {ι : Type} [Fintype ι] (c : ι → F) : ℕ :=
  Nat.card {i : ι // c i ≠ 0}

noncomputable def singletonDefectEq {F : Type} [Field F] {ι : Type} [Fintype ι]
    (C : Submodule F (ι → F)) (mm : ℕ) : Prop :=
  ∃ d : ℕ, (∀ c : ι → F, c ∈ C → c ≠ 0 → d ≤ hammingWeight c) ∧
    (∃ c : ι → F, c ∈ C ∧ c ≠ 0 ∧ hammingWeight c = d) ∧
    Fintype.card ι + 1 = Module.finrank F C + d + mm

def dualCode {F : Type} [Field F] {ι : Type} [Fintype ι]
    (C : Submodule F (ι → F)) : Submodule F (ι → F) where
  carrier := {c : ι → F | ∀ d : ι → F, d ∈ C → ∑ i : ι, c i * d i = 0}
  add_mem' := by
    intro x y hx hy d hd
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx d hd, hy d hd, add_zero]
  zero_mem' := by
    intro d hd
    simp
  smul_mem' := by
    intro r x hx d hd
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx d hd, mul_zero]

noncomputable def isMMDS {F : Type} [Field F] {ι : Type} [Fintype ι]
    (C : Submodule F (ι → F)) (mm : ℕ) : Prop :=
  singletonDefectEq C mm ∧ singletonDefectEq (dualCode C) mm

def twistedMatrix {F : Type} [Field F] {N k h t : ℕ}
    (η : F) (α : Fin N → F) (v : Fin N → F) : Matrix (Fin N) (Fin k) F :=
  fun i j => if j.val = h then v i * (α i ^ j.val + η * α i ^ (k - 1 + t)) else v i * α i ^ j.val

def twistedCode {F : Type} [Field F] {N k h t : ℕ}
    (η : F) (α : Fin N → F) (v : Fin N → F) : Submodule F (Fin N → F) :=
  LinearMap.range (Matrix.mulVecLin (twistedMatrix (N := N) (k := k) (h := h) (t := t) η α v))

def claim_1 : Prop :=
  ∀ (t k s m : ℕ), 0 < t → 0 < k → 0 < s → 0 < m → s ∣ m → t ≤ 2 ^ (s - 1) - 2 →
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 2 ^ m →
      ∀ (S : Subfield F), Nat.card S = 2 ^ s →
        ∀ (α : Fin (2 ^ s) → F), Function.Injective α → Set.range α = (S : Set F) →
          ∀ (η : F), η ≠ 0 →
            ∀ (v : Fin (2 ^ s) → F),
              (∀ i : Fin (2 ^ s), v i = ∑ j ∈ Finset.univ.erase i, ((α i - α j) ^ (2 ^ (m - 1)))⁻¹) →
                ∃ mm : ℕ, mm ≤ t ∧
                  twistedCode (N := 2 ^ s) (k := 2 ^ (s - 1)) (h := 2 ^ (s - 1) - t) (t := t) η α v =
                    dualCode (twistedCode (N := 2 ^ s) (k := 2 ^ (s - 1)) (h := 2 ^ (s - 1) - t) (t := t) η α v) ∧
                  isMMDS (twistedCode (N := 2 ^ s) (k := 2 ^ (s - 1)) (h := 2 ^ (s - 1) - t) (t := t) η α v) mm

end Audit.A3784s1

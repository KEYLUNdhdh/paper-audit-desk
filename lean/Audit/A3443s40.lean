import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s40

def wt {F : Type*} [Zero F] [DecidableEq F] {n : ℕ} (v : Fin n → F) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card

def cnt {F : Type*} [Zero F] [DecidableEq F] {n : ℕ} (C : Finset (Fin n → F)) (i : ℕ) : ℕ :=
  (C.filter fun v => wt v = i).card

def codeSet {K F : Type*} [Field K] [Field F] [Fintype K] [DecidableEq F]
    (tr : K → F) (a : K) (N n : ℕ) : Finset (Fin n → F) :=
  Finset.univ.image fun β i => tr (β * a ^ (N * i.val))

def claim_1 : Prop :=
  Nat.Prime 2 ∧ Nat.Prime 3 ∧ (4 : ℕ) = 2 ^ 2 ∧ 3 ^ 3 = 27 ∧
  (∃ u : (ZMod (3 ^ 3))ˣ, (u : ZMod (3 ^ 3)) = 4 ∧ orderOf u = 3 ^ 2) ∧
  0 ≤ 2 ∧ 2 < 3 ∧ 1 ≤ 2 ∧ 2 ≤ 3 ∧ (4 ^ 9 : ℕ) = 4 ^ (3 ^ 2) ∧
  9 = 3 ^ 2 ∧ ((4 ^ 9 - 1) / 3 ^ 2) * 9 = 4 ^ 9 - 1 ∧
  ∀ (K F : Type) [Field K] [Field F] [Fintype K] [Fintype F]
      [DecidableEq K] [DecidableEq F] (tr : K → F) (α : Kˣ),
    Fintype.card F = 4 → Fintype.card K = 4 ^ 9 → orderOf α = 4 ^ 9 - 1 →
    Function.Surjective tr → (∀ x y : K, tr (x + y) = tr x + tr y) →
    let C := codeSet tr (α : K) ((4 ^ 9 - 1) / 3 ^ 2) 9
    C.card = 4 ^ 3 ∧ cnt C 0 = 1 ∧ cnt C 3 = 9 ∧ cnt C 6 = 27 ∧ cnt C 9 = 27 ∧
    (∀ i : ℕ, i ≠ 0 → i ≠ 3 → i ≠ 6 → i ≠ 9 → cnt C i = 0) ∧
    (∀ v : Fin 9 → F, v ∈ C → v ≠ 0 → 3 ≤ wt v) ∧
    (∃ v : Fin 9 → F, v ∈ C ∧ wt v = 3)

end Audit.A3443s40

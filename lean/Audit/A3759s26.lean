import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s26

def suppFinset {k : ℕ} {F : Type*} [Zero F] [DecidableEq F] (v : Fin k → F) : Finset (Fin k) :=
  Finset.univ.filter (fun i => v i ≠ 0)

def unionGamma {k h : ℕ} (Γ : Fin h → Finset (Fin k)) (J : Finset (Fin h)) : Finset (Fin k) :=
  J.biUnion Γ

def comboVec {k h : ℕ} {F : Type*} [Zero F] [AddCommMonoid F] [Mul F]
    (cvec : Fin h → Fin k → F) (J : Finset (Fin h)) (μ : Fin h → F) : Fin k → F :=
  fun i => ∑ j ∈ J, μ j * cvec j i

def supportsMatching {k h : ℕ} {F : Type*} [Zero F] [DecidableEq F]
    (Γ : Fin h → Finset (Fin k)) (cvec : Fin h → Fin k → F) : Prop :=
  ∀ j, suppFinset (cvec j) = Γ j

def hasPerfectMatching {k h : ℕ}
    (Γ : Fin h → Finset (Fin k)) (A : Finset (Fin h)) (B : Finset (Fin k)) : Prop :=
  ∃ f : Fin h → Fin k,
    (∀ j ∈ A, f j ∈ B) ∧
    (∀ a ∈ A, ∀ b ∈ A, f a = f b → a = b) ∧
    (∀ i ∈ B, ∃ j ∈ A, f j = i)

def inGeneralPosition {k h : ℕ} {F : Type*} [Field F]
    (Γ : Fin h → Finset (Fin k)) (cvec : Fin h → Fin k → F) : Prop :=
  ∀ (A : Finset (Fin h)) (B : Finset (Fin k)),
    hasPerfectMatching Γ A B →
    LinearIndependent F
      (fun (a : {j // j ∈ A}) (i : {x // x ∈ B}) => cvec a.1 i.1)

def eliminatedSet {k h : ℕ} {F : Type*} [Zero F] [AddCommMonoid F] [Mul F] [DecidableEq F]
    (Γ : Fin h → Finset (Fin k)) (cvec : Fin h → Fin k → F)
    (J : Finset (Fin h)) (I : Finset (Fin k)) : Prop :=
  ∃ μ : Fin h → F,
    (∀ j ∈ J, μ j ≠ 0) ∧
    I = unionGamma Γ J \ suppFinset (comboVec cvec J μ)

def claim_1 : Prop :=
  ∀ (k h : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (Γ : Fin h → Finset (Fin k)) (cvec : Fin h → Fin k → F)
    (J : Finset (Fin h)) (I : Finset (Fin k)),
    (∃ p e : ℕ, Nat.Prime p ∧ 0 < e ∧ Fintype.card F = p ^ e) →
    supportsMatching Γ cvec →
    inGeneralPosition Γ cvec →
    eliminatedSet Γ cvec J I →
    (I.card : ℤ) ≤ (J.card : ℤ) - 1

end Audit.A3759s26

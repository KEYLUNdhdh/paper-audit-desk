import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s28

def suppOf {m : ℕ} {F : Type} [DecidableEq F] [Zero F] (v : Fin m → F) : Finset (Fin m) :=
  Finset.univ.filter (fun i => v i ≠ 0)

def HasLocAt {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {F : Type} [Field F]
    (pts : ι → Fin k → F) (i : ι) (r : ℕ) : Prop :=
  ∃ R : Finset ι, ∃ coeff : ι → F,
    R.card = r ∧ i ∉ R ∧ pts i = ∑ j ∈ R, coeff j • pts j

def LocEquals {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {F : Type} [Field F]
    (pts : ι → Fin k → F) (i : ι) (r : ℕ) : Prop :=
  HasLocAt pts i r ∧ ∀ s : ℕ, s < r → ¬ HasLocAt pts i s

def basisVec {k : ℕ} {F : Type} [Field F] [DecidableEq F] (i : Fin k) : Fin k → F :=
  fun j => if j = i then 1 else 0

def allPts {k h : ℕ} {F : Type} [Field F] [DecidableEq F]
    (cpar : Fin h → Fin k → F) : Fin k ⊕ Fin h → Fin k → F :=
  fun x => match x with
    | Sum.inl i => basisVec i
    | Sum.inr j => cpar j

def dotVec {k : ℕ} {F : Type} [Field F] (a x : Fin k → F) : F :=
  ∑ i, a i * x i

def HallCondition {k h : ℕ} (Gamma : Fin h → Finset (Fin k))
    (S : Finset (Fin k)) (T : Finset (Fin h)) : Prop :=
  ∀ S' : Finset (Fin k), S' ⊆ S →
    S'.card ≤ (Finset.univ.filter (fun j => j ∉ T ∧ ∃ i ∈ S', i ∈ Gamma j)).card

def Correctable {k h : ℕ} {F : Type} [Field F]
    (cpar : Fin h → Fin k → F) (S : Finset (Fin k)) (T : Finset (Fin h)) : Prop :=
  ∃ rec : (({i // i ∉ S} → F) → ({j // j ∉ T} → F) → ({i // i ∈ S} → F)),
    ∀ x : Fin k → F, ∀ i : {i // i ∈ S},
      rec (fun a => x a.1) (fun b => dotVec (cpar b.1) x) i = x i.1

def IsGenPyr {k h : ℕ} {F : Type} [Field F] [DecidableEq F]
    (cpar : Fin h → Fin k → F) (Gamma : Fin h → Finset (Fin k)) : Prop :=
  ∀ S : Finset (Fin k), ∀ T : Finset (Fin h),
    HallCondition Gamma S T → Correctable cpar S T

def claim_1 : Prop :=
  ∀ (k h : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (cpar : Fin h → Fin k → F) (Gamma : Fin h → Finset (Fin k)),
    (∀ j : Fin h, suppOf (cpar j) = Gamma j) →
    IsGenPyr cpar Gamma →
    ∀ j : Fin h, LocEquals (allPts cpar) (Sum.inr j) (Gamma j).card

end Audit.A3759s28

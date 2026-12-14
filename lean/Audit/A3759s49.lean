import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s49

def enc {F : Type} [Field F] {n k : ℕ} (c : Fin n → Fin k → F) (x : Fin k → F) : Fin n → F :=
  fun i => ∑ j, c i j * x j

def Recoverable {F : Type} [Field F] {n k : ℕ} (c : Fin n → Fin k → F) (r : ℕ) (i : Fin n) : Prop :=
  ∃ R : Finset (Fin n), i ∉ R ∧ R.card ≤ r ∧ c i ∈ Submodule.span F (c '' ↑R)

def IsInfoSet {F : Type} [Field F] {n k : ℕ} (c : Fin n → Fin k → F) (I : Finset (Fin n)) (r : ℕ) : Prop :=
  Submodule.span F (c '' ↑I) = ⊤ ∧ ∀ i ∈ I, Recoverable c r i

def HasInfoLocality {F : Type} [Field F] {n k : ℕ} (c : Fin n → Fin k → F) (r : ℕ) : Prop :=
  ∃ I : Finset (Fin n), IsInfoSet c I r

def HasDistance {F : Type} [Field F] {n k : ℕ} (c : Fin n → Fin k → F) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n), Module.finrank F (Submodule.span F (c '' ↑S)) ≤ k - 1 → S.card ≤ n - d

def IsRDCode {F : Type} [Field F] {n k : ℕ} (c : Fin n → Fin k → F) (r d : ℕ) : Prop :=
  Submodule.span F (Set.range c) = ⊤ ∧ HasInfoLocality c r ∧ HasDistance c d

def NoLossUpTo {F : Type} [Field F] {n k : ℕ} (c : Fin n → Fin k → F) (d : ℕ) : Prop :=
  ∀ T : Finset (Fin n), T.card ≤ d - 1 → ∀ x y : Fin k → F,
    (∀ i, i ∉ T → enc c x i = enc c y i) → x = y

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k r d : ℕ) (c : Fin n → Fin k → F),
    k ≤ n → IsRDCode c r d →
    ((∃ I : Finset (Fin n), IsInfoSet c I r ∧ ∀ i ∈ I, Recoverable c r i) ∧ NoLossUpTo c d)

end Audit.A3759s49

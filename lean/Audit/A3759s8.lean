import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s8

def LocLE {F : Type} [Field F] {k n : ℕ} (r : ℕ) (C : Fin n → Fin k → F) (i : Fin n) : Prop :=
  ∃ R : Finset (Fin n), R.card ≤ r ∧ i ∉ R ∧ C i ∈ Submodule.span F (C '' (R : Set (Fin n)))

def HasInfoLoc {F : Type} [Field F] {k n : ℕ} (r : ℕ) (C : Fin n → Fin k → F) : Prop :=
  ∃ I : Finset (Fin n),
    Module.finrank F (Submodule.span F (C '' (I : Set (Fin n)))) = k ∧
    ∀ i ∈ I, LocLE r C i

def IsSystematic {F : Type} [Field F] {k n : ℕ} (C : Fin n → Fin k → F) : Prop :=
  ∀ j : Fin k, ∃ i : Fin n, C i = Pi.single j 1

def HasDistance {F : Type} [Field F] {k n : ℕ} (d : ℕ) (C : Fin n → Fin k → F) : Prop :=
  ∀ S : Finset (Fin n),
    Module.finrank F (Submodule.span F (C '' (S : Set (Fin n)))) ≤ k - 1 → S.card ≤ n - d

def EdgeSet {F : Type} [Field F] {k n : ℕ} (r : ℕ) (C : Fin n → Fin k → F) :
    Set (Finset (Fin n)) :=
  {S | S.card ≤ r + 1 ∧ ∃ lam : Fin n → F,
    (∀ i ∈ S, lam i ≠ 0) ∧ ∑ i ∈ S, lam i • C i = 0}

def IsolatedSet {F : Type} [Field F] {k n : ℕ} (r : ℕ) (C : Fin n → Fin k → F) :
    Set (Fin n) :=
  {i | ∀ S ∈ EdgeSet r C, i ∉ S}

def HasLocality {F : Type} [Field F] {k n : ℕ} (r : ℕ) (C : Fin n → Fin k → F) : Prop :=
  IsolatedSet r C = ∅

def claim_1 : Prop :=
  (∀ (F : Type) [Field F] (n k d r : ℕ) (C : Fin n → Fin k → F),
    d < r + 3 → r < k → r ∣ k → n = k + k / r + d - 2 →
    IsSystematic C → HasInfoLoc r C → HasDistance d C →
    (EdgeSet r C).ncard = k / r ∧
    (IsolatedSet r C).ncard = d - 2 ∧
    n - (k / r) * (r + 1) = d - 2 ∧
    ∀ i ∈ IsolatedSet r C, ∀ S ∈ EdgeSet r C, i ∉ S) ∧
  (∀ (F : Type) [Field F] (n k d r : ℕ),
    2 < d → d < r + 3 → r ∣ k → n = k + k / r + d - 2 →
    ¬ ∃ C : Fin n → Fin k → F,
      IsSystematic C ∧ HasInfoLoc r C ∧ HasDistance d C ∧ HasLocality r C)

end Audit.A3759s8

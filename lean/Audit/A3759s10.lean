import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s10

def SuppFinset {k : ℕ} {F : Type*} [Field F] [DecidableEq F] (v : Fin k → F) : Finset (Fin k) :=
  Finset.univ.filter fun i => v i ≠ 0

def HamWt {k : ℕ} {F : Type*} [Field F] [DecidableEq F] (v : Fin k → F) : ℕ :=
  (SuppFinset v).card

def EncodedWeight {n k : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (c : Fin n → Fin k → F) (x : Fin k → F) : ℕ :=
  (Finset.univ.filter fun i => (∑ j, c i j * x j) ≠ 0).card

def HasDistance (d : ℕ) {n k : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (c : Fin n → Fin k → F) : Prop :=
  (∀ x : Fin k → F, x ≠ 0 → d ≤ EncodedWeight c x) ∧
  (∃ x : Fin k → F, x ≠ 0 ∧ EncodedWeight c x = d) ∧
  Submodule.span F (Set.range c) = ⊤

def IsSystematic {n k : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (c : Fin n → Fin k → F) : Prop :=
  ∀ i : Fin k, ∀ hi : i.val < n, c ⟨i.val, hi⟩ = Pi.single i 1

def HasInformationLocality (r : ℕ) {n k : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (c : Fin n → Fin k → F) : Prop :=
  ∃ I : Finset (Fin n),
    Submodule.span F {v | ∃ i ∈ I, c i = v} = ⊤ ∧
    ∀ i ∈ I, ∃ R : Finset (Fin n), ∃ coeff : Fin n → F,
      R.card ≤ r ∧ c i = ∑ j ∈ R, coeff j • c j

def IsCanonical (r d : ℕ) {n k : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (c : Fin n → Fin k → F) : Prop :=
  ∃ I : Finset (Fin n), ∃ Cp : Finset (Fin n), ∃ Cpp : Finset (Fin n),
    Disjoint I Cp ∧ Disjoint I Cpp ∧ Disjoint Cp Cpp ∧
    I ∪ Cp ∪ Cpp = Finset.univ ∧
    I.card = k ∧ Cp.card = k / r ∧ Cpp.card = d - 2 ∧
    (∃ e : Fin k → Fin n, Function.Injective e ∧
      (∀ j, e j ∈ I) ∧ (∀ i ∈ I, ∃ j, e j = i) ∧
      ∀ j, c (e j) = Pi.single j 1) ∧
    (∃ cp : Fin (k / r) → Fin n, Function.Injective cp ∧
      (∀ a, cp a ∈ Cp) ∧ (∀ a, HamWt (c (cp a)) = r) ∧
      (∀ a b, a ≠ b → Disjoint (SuppFinset (c (cp a))) (SuppFinset (c (cp b)))) ∧
      ∀ i : Fin k, ∃ a, i ∈ SuppFinset (c (cp a))) ∧
    (∃ cpp : Fin (d - 2) → Fin n, Function.Injective cpp ∧
      (∀ a, cpp a ∈ Cpp) ∧ ∀ a, HamWt (c (cpp a)) = k)

def claim_1 : Prop :=
  ∀ (n k d r : ℕ) (F : Type*) [Field F] [DecidableEq F],
    d < r + 3 → r < k → r ∣ k →
    n = k + k / r + d - 2 →
    ∀ c : Fin n → Fin k → F,
      HasDistance d c → IsSystematic c → HasInformationLocality r c →
      IsCanonical r d c

end Audit.A3759s10

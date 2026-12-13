import Mathlib

set_option autoImplicit false

namespace Audit.A2573s7

def inTriple (v : ℕ) (t : ℕ × ℕ × ℕ) : Bool := (v == t.1) || (v == t.2.1) || (v == t.2.2)
def occursIn (v : ℕ) (t : ℕ × ℕ × ℕ) : Prop := inTriple v t = true
def occCount (S : Finset (ℕ × ℕ × ℕ)) (v : ℕ) : ℕ := (S.filter fun t => inTriple v t).card
def constraintsOf (n : ℕ) : Finset (ℕ × ℕ × ℕ) := ((Finset.Icc 1 n).product ((Finset.Icc 1 n).product (Finset.Icc 1 n))).filter fun t => t.1 < t.2.1 ∧ t.1 ^ 2 + t.2.1 ^ 2 = t.2.2
def variablesOf (S : Finset (ℕ × ℕ × ℕ)) : Finset ℕ := S.biUnion fun t => {t.1, t.2.1, t.2.2}
def fixpointSet (S : Finset (ℕ × ℕ × ℕ)) : Prop := ∀ t ∈ S, ∀ v, occursIn v t → ∃ u ∈ S, u ≠ t ∧ occursIn v u
def satisfiesSet (x : ℕ → Bool) (S : Finset (ℕ × ℕ × ℕ)) : Prop := ∀ t ∈ S, ¬ (x t.1 = x t.2.1 ∧ x t.1 = x t.2.2)
def isBCEresult (n : ℕ) (R : Finset (ℕ × ℕ × ℕ)) : Prop := R ⊆ constraintsOf n ∧ fixpointSet R ∧ ∀ S ⊆ constraintsOf n, fixpointSet S → S ⊆ R
def claim_1 : Prop :=
  ∃ R24 : Finset (ℕ × ℕ × ℕ), ∃ R25 : Finset (ℕ × ℕ × ℕ),
    isBCEresult 7824 R24 ∧
    isBCEresult 7825 R25 ∧
    (variablesOf (constraintsOf 7824)).card = 6492 ∧
    2 * (constraintsOf 7824).card = 18930 ∧
    (variablesOf (constraintsOf 7825)).card = 6494 ∧
    2 * (constraintsOf 7825).card = 18944 ∧
    (variablesOf R24).card = 3740 ∧
    2 * R24.card = 14652 ∧
    (variablesOf R25).card = 3745 ∧
    2 * R25.card = 14672 ∧
    (∀ (a b c : ℕ) (S : Finset (ℕ × ℕ × ℕ)), (a, b, c) ∈ S → occCount S a = 1 →
      occCount (S.erase (a, b, c)) b + 1 = occCount S b ∧
      occCount (S.erase (a, b, c)) c + 1 = occCount S c) ∧
    (∀ (S : Finset (ℕ × ℕ × ℕ)) (t : ℕ × ℕ × ℕ), t ∈ S → ∀ v, occursIn v t →
      occCount (S.erase t) v + 1 = occCount S v) ∧
    (∀ (S : Finset (ℕ × ℕ × ℕ)) (t : ℕ × ℕ × ℕ) (v : ℕ), t ∈ S → occursIn v t →
      occCount (S.erase t) v = 1 →
      ∃ u ∈ S.erase t, occursIn v u ∧ ∀ w ∈ S.erase t, occursIn v w → w = u) ∧
    (∀ x : ℕ → Bool, satisfiesSet x R24 →
      ∃ y : ℕ → Bool, satisfiesSet y (constraintsOf 7824) ∧ ∀ v ∈ variablesOf R24, y v = x v) ∧
    (∀ x : ℕ → Bool, satisfiesSet x R25 →
      ∃ y : ℕ → Bool, satisfiesSet y (constraintsOf 7825) ∧ ∀ v ∈ variablesOf R25, y v = x v)

end Audit.A2573s7

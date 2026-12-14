import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1984s2

def nCount {V : Type} [Fintype V] (deg : V → ℕ) (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun v => deg v = i)).card

def mCount {V : Type} [DecidableEq V] (deg : V → ℕ) (E : Finset (V × V)) (i j : ℕ) : ℕ :=
  (E.filter (fun e => (deg e.1 = i ∧ deg e.2 = j) ∨ (deg e.1 = j ∧ deg e.2 = i))).card

noncomputable def somborIndex {V : Type} (deg : V → ℕ) (E : Finset (V × V)) : ℝ :=
  ∑ e ∈ E, Real.sqrt ((deg e.1 : ℝ) ^ 2 + (deg e.2 : ℝ) ^ 2)

noncomputable def reducedSomborIndex {V : Type} (deg : V → ℕ) (E : Finset (V × V)) : ℝ :=
  ∑ e ∈ E, Real.sqrt (((deg e.1 : ℝ) - 1) ^ 2 + ((deg e.2 : ℝ) - 1) ^ 2)

def claim_1 : Prop :=
  ∀ (n : ℕ), 9 ≤ n → ∃ (deg : Fin n → ℕ) (E : Finset (Fin n × Fin n)),
    (∀ v, deg v ≤ 4) ∧
    (∀ e ∈ E, e.1 ≠ e.2) ∧
    (∀ v, deg v = (E.filter (fun e => e.1 = v ∨ e.2 = v)).card) ∧
    (∀ a b, Relation.ReflTransGen (fun x y => (x, y) ∈ E ∨ (y, x) ∈ E) a b) ∧
    nCount deg 1 = 1 ∧
    nCount deg 2 = n - 5 ∧
    nCount deg 3 = 3 ∧
    nCount deg 4 = 1 ∧
    mCount deg E 1 2 = 1 ∧
    mCount deg E 1 3 = 0 ∧
    mCount deg E 1 4 = 0 ∧
    mCount deg E 2 3 = 4 ∧
    mCount deg E 2 4 = 3 ∧
    mCount deg E 3 3 = 2 ∧
    mCount deg E 3 4 = 1 ∧
    mCount deg E 4 4 = 1 ∧
    mCount deg E 2 2 = n - 9 ∧
    somborIndex deg E = 2 * Real.sqrt 2 * (n : ℝ) + 18.104 ∧
    reducedSomborIndex deg E = Real.sqrt 2 * (n : ℝ) + 15.965

end Audit.A1984s2

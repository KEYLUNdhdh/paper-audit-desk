import Mathlib

set_option autoImplicit false

namespace Audit.A2755s5

noncomputable def IsKPlex {V : Type*} (G : SimpleGraph V) (k : ℕ) (P : Set V) : Prop :=
  ∀ u ∈ P, (P \ G.neighborSet u).ncard ≤ k

noncomputable def Nsucc {V : Type*} (G : SimpleGraph V) (pos : V → ℕ) (v : V) : Set V :=
  {w | G.Adj v w ∧ pos v < pos w}

noncomputable def N2succ {V : Type*} (G : SimpleGraph V) (pos : V → ℕ) (v : V) : Set V :=
  {w | G.dist v w = 2 ∧ pos v < pos w}

noncomputable def IsMaximalLeadedKPlex {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (pos : V → ℕ) (vi : V) (Vi P : Set V) : Prop :=
  IsKPlex G k P ∧ vi ∈ P ∧
    (∀ w ∈ P, w = vi ∨ pos vi < pos w) ∧
    (∀ w ∈ Vi, w ∉ P → ¬ IsKPlex G k (insert w P))

noncomputable def claim_1 : Prop :=
  ∀ (k l : ℕ), 0 < k → 2 * k - 1 ≤ l →
  ∀ {V : Type*} (G : SimpleGraph V) (pos : V → ℕ) (vi u : V) (Vi : Set V),
    u ∈ Vi →
    ((u ∈ Nsucc G pos vi ∧
      ((G.neighborSet u ∩ G.neighborSet vi ∩ Vi).ncard : ℤ) < (l : ℤ) - 2 * (k : ℤ)) ∨
     (u ∈ N2succ G pos vi ∧
      ((G.neighborSet u ∩ G.neighborSet vi ∩ Vi).ncard : ℤ) < (l : ℤ) - 2 * (k : ℤ) + 2)) →
    ∀ P : Set V,
      IsMaximalLeadedKPlex G k pos vi Vi P → l ≤ P.ncard → u ∉ P

end Audit.A2755s5

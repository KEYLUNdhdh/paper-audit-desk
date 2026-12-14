import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s8

open Classical

noncomputable def adjMat {V : Type*} [Fintype V] (G : SimpleGraph V) : Matrix V V ℂ :=
  Matrix.of (fun u v => if G.Adj u v then 1 else 0)

noncomputable def transitionMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (t : ℝ) : Matrix V V ℂ :=
  ∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • ((Complex.I * (t : ℂ)) • adjMat G) ^ k

noncomputable def eVec {V : Type*} [DecidableEq V] (u : V) : V → ℂ :=
  fun x => if x = u then 1 else 0

noncomputable def admitsPSTAt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (t : ℝ) : Prop :=
  ∃ u v : V, u ≠ v ∧ ∃ lam : ℂ,
    (transitionMatrix G t).mulVec (eVec u) = lam • eVec v

noncomputable def isDistRegCover {V : Type*} [Fintype V]
    (X : SimpleGraph V) (n r c : ℕ) : Prop :=
  X.Connected ∧
  Fintype.card V = r * n ∧
  (∀ u v : V, X.dist u v ≤ 3) ∧
  (∃ u v : V, X.dist u v = 3) ∧
  (∀ u v : V, X.dist u v = 0 →
    (Finset.univ.filter (fun w => X.Adj v w ∧ X.dist u w = 1)).card = n - 1) ∧
  (∀ u v : V, X.dist u v = 1 →
    (Finset.univ.filter (fun w => X.Adj v w ∧ X.dist u w = 0)).card = 1 ∧
    (Finset.univ.filter (fun w => X.Adj v w ∧ X.dist u w = 2)).card = (r - 1) * c) ∧
  (∀ u v : V, X.dist u v = 2 →
    (Finset.univ.filter (fun w => X.Adj v w ∧ X.dist u w = 1)).card = c ∧
    (Finset.univ.filter (fun w => X.Adj v w ∧ X.dist u w = 3)).card = 1) ∧
  (∀ u v : V, X.dist u v = 3 →
    (Finset.univ.filter (fun w => X.Adj v w ∧ X.dist u w = 2)).card = n - 1)

noncomputable def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V]
    (X X2 : SimpleGraph V) (n c : ℕ),
    isDistRegCover X n 2 c →
    (∀ u v : V, X2.Adj u v ↔ X.dist u v = 2) →
    isDistRegCover X2 n 2 (n - 2 - c) →
    let delta : ℤ := (n : ℤ) - 2 * (c : ℤ) - 2
    delta ∉ ({0, -2, 2} : Set ℤ) →
    ((delta % 4 = 2 →
      ∃ a : ℤ, Odd a ∧ (admitsPSTAt X (Real.pi / (2 * (a : ℝ))) ∨
        admitsPSTAt X2 (Real.pi / (2 * (a : ℝ))))) ∧
     ((Odd delta ∨ 4 ∣ delta) →
      (∀ t : ℝ, ¬ admitsPSTAt X t) ∧ (∀ t : ℝ, ¬ admitsPSTAt X2 t)))

end Audit.A3528s8

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3262s4

noncomputable def ind (p : Prop) : ℤ := @ite ℤ p (Classical.propDecidable p) 1 0

structure Qvr where
  V : Type
  A : Type
  s : A → V
  e : A → V

inductive UWalk (Q : Qvr) : Type
  | nil (x : Q.V) : UWalk Q
  | step (a : Q.A) (dir : Bool) (w : UWalk Q) : UWalk Q

def wStart {Q : Qvr} : UWalk Q → Q.V
  | .nil x => x
  | .step a dir _ => if dir then Q.s a else Q.e a

def wEnd {Q : Qvr} : UWalk Q → Q.V
  | .nil x => x
  | .step _ _ w => wEnd w

def wValid {Q : Qvr} : UWalk Q → Prop
  | .nil _ => True
  | .step a dir w => wValid w ∧ ((if dir then Q.e a else Q.s a) = wStart w)

noncomputable def wGrade {Q : Qvr} (C : Q.A → Prop) : UWalk Q → ℤ
  | .nil _ => 0
  | .step a dir w => (if dir then ind (C a) else -ind (C a)) + wGrade C w

def Compatible (Q : Qvr) (C C' : Q.A → Prop) : Prop :=
  ∀ w : UWalk Q, wValid w → wStart w = wEnd w → wGrade C w = wGrade C' w

noncomputable def IsSlice (Q : Qvr) (C : Q.A → Prop) (S : Q.V × ℤ → Prop) : Prop :=
  (∀ x : Q.V, ∃! l : ℤ, S (x, l)) ∧
  ∀ (a : Q.A) (l : ℤ), S (Q.s a, l) →
    S (Q.e a, l - ind (C a)) ∨ S (Q.e a, l - ind (C a) + 1)

noncomputable def SliceOf (Q : Qvr) (C : Q.A → Prop) : Type :=
  {S : Q.V × ℤ → Prop // IsSlice Q C S}

def sliceRel (Q : Qvr) (C : Q.A → Prop) (S T : SliceOf Q C) : Prop :=
  ∃ k : ℤ, ∀ (x : Q.V) (l : ℤ), T.1 (x, l) ↔ S.1 (x, l - k)

def sliceSetoid (Q : Qvr) (C : Q.A → Prop) : Setoid (SliceOf Q C) where
  r := sliceRel Q C
  iseqv :=
    { refl := by
        intro S
        exact ⟨0, fun x l => by simp⟩
      symm := by
        intro S T h
        obtain ⟨k, hk⟩ := h
        refine ⟨-k, fun x l => ?_⟩
        have h1 := hk x (l + k)
        have e1 : l + k - k = l := by ring
        rw [e1] at h1
        have e2 : l - -k = l + k := by ring
        rw [e2]
        exact h1.symm
      trans := by
        intro S T U h1 h2
        obtain ⟨k1, hk1⟩ := h1
        obtain ⟨k2, hk2⟩ := h2
        refine ⟨k1 + k2, fun x l => ?_⟩
        have ha := hk2 x l
        have hb := hk1 x (l - k2)
        have e1 : l - k2 - k1 = l - (k1 + k2) := by ring
        rw [e1] at hb
        exact ha.trans hb }

noncomputable def cutOfSlice (Q : Qvr) (C : Q.A → Prop) (S : SliceOf Q C) : Q.A → Prop :=
  fun a => ¬ ∃ l : ℤ, S.1 (Q.s a, l) ∧ S.1 (Q.e a, l - ind (C a))

noncomputable def sliceQuot (Q : Qvr) (C : Q.A → Prop) : Type :=
  @Quotient (SliceOf Q C) (sliceSetoid Q C)

def claim_1 : Prop :=
  ∀ (Q : Qvr) (C : Q.A → Prop),
    (∀ x y : Q.V, ∃ w : UWalk Q, wValid w ∧ wStart w = x ∧ wEnd w = y) →
    ∃ f : sliceQuot Q C → {C' : Q.A → Prop // Compatible Q C C'},
      Function.Bijective f ∧
      (∀ (S : SliceOf Q C) (a : Q.A), (f (@Quotient.mk (SliceOf Q C) (sliceSetoid Q C) S)).1 a ↔ cutOfSlice Q C S a) ∧
      ∀ S : SliceOf Q C,
        ∃ (vf : {v : Q.V × ℤ // S.1 v} → Q.V)
          (af : {p : Q.A × ℤ // S.1 (Q.s p.1, p.2) ∧ S.1 (Q.e p.1, p.2 - ind (C p.1))} →
            {a : Q.A // ¬ cutOfSlice Q C S a}),
          Function.Bijective vf ∧ Function.Bijective af ∧
          (∀ v : {v : Q.V × ℤ // S.1 v}, vf v = v.1.1) ∧
          (∀ p : {p : Q.A × ℤ // S.1 (Q.s p.1, p.2) ∧ S.1 (Q.e p.1, p.2 - ind (C p.1))},
            (af p).1 = p.1.1) ∧
          (∀ p : {p : Q.A × ℤ // S.1 (Q.s p.1, p.2) ∧ S.1 (Q.e p.1, p.2 - ind (C p.1))},
            vf ⟨(Q.s p.1.1, p.1.2), p.2.1⟩ = Q.s (af p).1) ∧
          (∀ p : {p : Q.A × ℤ // S.1 (Q.s p.1, p.2) ∧ S.1 (Q.e p.1, p.2 - ind (C p.1))},
            vf ⟨(Q.e p.1.1, p.1.2 - ind (C p.1.1)), p.2.2⟩ = Q.e (af p).1)

end Audit.A3262s4

import Mathlib

set_option autoImplicit false

namespace Audit.A3262

-- Combinatorial definitions for Section 6 (Covering theory of truncated quivers) of arXiv:1006.1917v2

structure QuiverData where
  V : Type
  A : Type
  s : A → V
  e : A → V

def stepStart (Q : QuiverData) (st : Q.A × Bool) : Q.V :=
  if st.2 then Q.s st.1 else Q.e st.1

def stepEnd (Q : QuiverData) (st : Q.A × Bool) : Q.V :=
  if st.2 then Q.e st.1 else Q.s st.1

def IsWalk (Q : QuiverData) : Q.V → Q.V → List (Q.A × Bool) → Prop
  | x, y, [] => x = y
  | x, y, st :: rest => stepStart Q st = x ∧ IsWalk Q (stepEnd Q st) y rest

def IsDPath (Q : QuiverData) : Q.V → Q.V → List Q.A → Prop
  | x, y, [] => x = y
  | x, y, a :: rest => Q.s a = x ∧ IsDPath Q (Q.e a) y rest

def IsAcyclic (Q : QuiverData) : Prop :=
  ∀ (x : Q.V) (p : List Q.A), p ≠ [] → ¬ IsDPath Q x x p

def Connected (Q : QuiverData) : Prop :=
  ∀ x y : Q.V, ∃ w : List (Q.A × Bool), IsWalk Q x y w

def revWalk {Q : QuiverData} (w : List (Q.A × Bool)) : List (Q.A × Bool) :=
  (w.map (fun st => (st.1, !st.2))).reverse

noncomputable def arrowGrade (Q : QuiverData) (C : Set Q.A) (a : Q.A) : ℤ :=
  by classical exact if a ∈ C then 1 else 0

noncomputable def walkGrade (Q : QuiverData) (C : Set Q.A) (w : List (Q.A × Bool)) : ℤ :=
  (w.map (fun st => if st.2 then arrowGrade Q C st.1 else -arrowGrade Q C st.1)).sum

noncomputable def pathGrade (Q : QuiverData) (C : Set Q.A) (p : List Q.A) : ℕ :=
  by classical exact (p.map (fun a => if a ∈ C then 1 else 0)).sum

def truncatedQuiver (Q : QuiverData) (C : Set Q.A) : QuiverData where
  V := Q.V
  A := {a : Q.A // a ∉ C}
  s := fun a => Q.s a.1
  e := fun a => Q.e a.1

structure QuiverHom (Q₁ Q₂ : QuiverData) where
  onV : Q₁.V → Q₂.V
  onA : Q₁.A → Q₂.A
  map_s : ∀ a, Q₂.s (onA a) = onV (Q₁.s a)
  map_e : ∀ a, Q₂.e (onA a) = onV (Q₁.e a)

structure QuiverIso (Q₁ Q₂ : QuiverData) extends QuiverHom Q₁ Q₂ where
  invV : Q₂.V → Q₁.V
  invA : Q₂.A → Q₁.A
  left_invV : Function.LeftInverse invV onV
  right_invV : Function.RightInverse invV onV
  left_invA : Function.LeftInverse invA onA
  right_invA : Function.RightInverse invA onA

def mapWalkList {Q₁ Q₂ : QuiverData} (f : QuiverHom Q₁ Q₂) (w : List (Q₁.A × Bool)) :
    List (Q₂.A × Bool) :=
  w.map (fun st => (f.onA st.1, st.2))

noncomputable def coverQuiver (Q : QuiverData) (C : Set Q.A) : QuiverData where
  V := Q.V × ℤ
  A := Q.A × ℤ
  s := fun al => (Q.s al.1, al.2)
  e := fun al => (Q.e al.1, al.2 - arrowGrade Q C al.1)

noncomputable def piHom (Q : QuiverData) (C : Set Q.A) : QuiverHom (coverQuiver Q C) Q where
  onV := Prod.fst
  onA := Prod.fst
  map_s := fun _ => rfl
  map_e := fun _ => rfl

def tauPowV {Q : QuiverData} (k : ℤ) (xl : Q.V × ℤ) : Q.V × ℤ :=
  (xl.1, xl.2 + k)

noncomputable def tauHom (Q : QuiverData) (C : Set Q.A) :
    QuiverHom (coverQuiver Q C) (coverQuiver Q C) where
  onV := fun xl => (xl.1, xl.2 + 1)
  onA := fun al => (al.1, al.2 + 1)
  map_s := fun _ => rfl
  map_e := fun al => by
    change (Q.e al.1, al.2 + 1 - arrowGrade Q C al.1) = (Q.e al.1, al.2 - arrowGrade Q C al.1 + 1)
    congr 1
    ring

def Compatible (Q : QuiverData) (C C' : Set Q.A) : Prop :=
  ∀ (x : Q.V) (w : List (Q.A × Bool)), IsWalk Q x x w → walkGrade Q C w = walkGrade Q C' w

def fullSubquiver (Q : QuiverData) (S : Set Q.V) : QuiverData where
  V := {x : Q.V // x ∈ S}
  A := {a : Q.A // Q.s a ∈ S ∧ Q.e a ∈ S}
  s := fun a => ⟨Q.s a.1, a.2.1⟩
  e := fun a => ⟨Q.e a.1, a.2.2⟩

def IsSlice (Q : QuiverData) (C : Set Q.A) (S : Set (Q.V × ℤ)) : Prop :=
  (∀ x : Q.V, ∃! l : ℤ, (x, l) ∈ S) ∧
  (∀ al : (coverQuiver Q C).A, (coverQuiver Q C).s al ∈ S →
    (coverQuiver Q C).e al ∈ S ∨ tauPowV 1 ((coverQuiver Q C).e al) ∈ S)

def shiftSlice {Q : QuiverData} (k : ℤ) (S : Set (Q.V × ℤ)) : Set (Q.V × ℤ) :=
  {xl : Q.V × ℤ | (xl.1, xl.2 - k) ∈ S}

def SliceRel (Q : QuiverData) (C : Set Q.A)
    (S₁ S₂ : {S : Set (Q.V × ℤ) // IsSlice Q C S}) : Prop :=
  ∃ k : ℤ, S₂.1 = shiftSlice k S₁.1

def cutOfSlice (Q : QuiverData) (C : Set Q.A) (S : Set (Q.V × ℤ)) : Set Q.A :=
  {a : Q.A | ¬ ∃ l : ℤ, (Q.s a, l) ∈ S ∧ (Q.e a, l - arrowGrade Q C a) ∈ S}

def IsStrictSource (Q : QuiverData) (C : Set Q.A) (x : Q.V) : Prop :=
  (∀ a : Q.A, Q.e a = x → a ∈ C) ∧ (∀ a : Q.A, Q.s a = x → a ∉ C)

def IsStrictSink (Q : QuiverData) (C : Set Q.A) (x : Q.V) : Prop :=
  (∀ a : Q.A, Q.s a = x → a ∈ C) ∧ (∀ a : Q.A, Q.e a = x → a ∉ C)

def cutMutPlus (Q : QuiverData) (x : Q.V) (C : Set Q.A) : Set Q.A :=
  (C \ {a : Q.A | Q.e a = x}) ∪ {a : Q.A | Q.s a = x}

def cutMutMinus (Q : QuiverData) (x : Q.V) (C : Set Q.A) : Set Q.A :=
  (C \ {a : Q.A | Q.s a = x}) ∪ {a : Q.A | Q.e a = x}

def IsSliceStrictSource (Q : QuiverData) (C : Set Q.A) (S : Set (Q.V × ℤ)) (x : Q.V × ℤ) : Prop :=
  x ∈ S ∧
  (∀ al : (coverQuiver Q C).A, (coverQuiver Q C).e al = x → (coverQuiver Q C).s al ∉ S) ∧
  (∀ al : (coverQuiver Q C).A, (coverQuiver Q C).s al = x → (coverQuiver Q C).e al ∈ S)

def IsSliceStrictSink (Q : QuiverData) (C : Set Q.A) (S : Set (Q.V × ℤ)) (x : Q.V × ℤ) : Prop :=
  x ∈ S ∧
  (∀ al : (coverQuiver Q C).A, (coverQuiver Q C).s al = x → (coverQuiver Q C).e al ∉ S) ∧
  (∀ al : (coverQuiver Q C).A, (coverQuiver Q C).e al = x → (coverQuiver Q C).s al ∈ S)

def sliceMutPlus {Q : QuiverData} (x : Q.V × ℤ) (S : Set (Q.V × ℤ)) : Set (Q.V × ℤ) :=
  (S \ {x}) ∪ {tauPowV (-1) x}

def sliceMutMinus {Q : QuiverData} (x : Q.V × ℤ) (S : Set (Q.V × ℤ)) : Set (Q.V × ℤ) :=
  (S \ {x}) ∪ {tauPowV 1 x}

def HasEnoughCompatibles (Q : QuiverData) (C : Set Q.A) : Prop :=
  ∀ a : Q.A, ∃ C' : Set Q.A, Compatible Q C' C ∧ a ∈ C'

def SufficientlyCyclic (Q : QuiverData) (C : Set Q.A) : Prop :=
  ∀ a : Q.A, ∃ (x : Q.V) (p : List Q.A), 2 ≤ p.length ∧ IsDPath Q x x p ∧ a ∈ p ∧ pathGrade Q C p ≤ 1

def IsSourceInTrunc (Q : QuiverData) (C : Set Q.A) (x : Q.V) : Prop :=
  ∀ a : Q.A, Q.e a = x → a ∈ C

def IsSinkInTrunc (Q : QuiverData) (C : Set Q.A) (x : Q.V) : Prop :=
  ∀ a : Q.A, Q.s a = x → a ∈ C

def iterCutMutPlus (Q : QuiverData) : List Q.V → Set Q.A → Set Q.A
  | [], C => C
  | x :: xs, C => iterCutMutPlus Q xs (cutMutPlus Q x C)

def iterCutMutMinus (Q : QuiverData) : List Q.V → Set Q.A → Set Q.A
  | [], C => C
  | x :: xs, C => iterCutMutMinus Q xs (cutMutMinus Q x C)

def IsSourceSeq (Q : QuiverData) (C : Set Q.A) (N : ℕ) (ord : Fin N ≃ Q.V) : Prop :=
  ∀ i : Fin N, IsSourceInTrunc Q (iterCutMutPlus Q ((List.ofFn ord).take i.1) C) (ord i)

def IsStrictSourceSeq (Q : QuiverData) (C : Set Q.A) (N : ℕ) (ord : Fin N ≃ Q.V) : Prop :=
  ∀ i : Fin N, IsStrictSource Q (iterCutMutPlus Q ((List.ofFn ord).take i.1) C) (ord i)

def IsSinkSeq (Q : QuiverData) (C : Set Q.A) (N : ℕ) (ord : Fin N ≃ Q.V) : Prop :=
  ∀ i : Fin N, IsSinkInTrunc Q (iterCutMutMinus Q ((List.ofFn ord).take i.1) C) (ord i)

def IsStrictSinkSeq (Q : QuiverData) (C : Set Q.A) (N : ℕ) (ord : Fin N ≃ Q.V) : Prop :=
  ∀ i : Fin N, IsStrictSink Q (iterCutMutMinus Q ((List.ofFn ord).take i.1) C) (ord i)

def CutMutStep (Q : QuiverData) (C₁ C₂ : Set Q.A) : Prop :=
  (∃ x : Q.V, IsStrictSource Q C₁ x ∧ C₂ = cutMutPlus Q x C₁) ∨
  (∃ x : Q.V, IsStrictSink Q C₁ x ∧ C₂ = cutMutMinus Q x C₁)

def SliceMutStep (Q : QuiverData) (C : Set Q.A) (S₁ S₂ : Set (Q.V × ℤ)) : Prop :=
  (∃ x : Q.V × ℤ, IsSliceStrictSource Q C S₁ x ∧ S₂ = sliceMutPlus x S₁) ∨
  (∃ x : Q.V × ℤ, IsSliceStrictSink Q C S₁ x ∧ S₂ = sliceMutMinus x S₁)

-- Claims (faithful as printed from Section 6 of arXiv:1006.1917v2)

-- Lemma 6.3
def claim_1 : Prop :=
  ∀ (Q : QuiverData) (C : Set Q.A) (x : Q.V) (xt : (coverQuiver Q C).V)
    (hxt : (piHom Q C).onV xt = x),
    Function.Bijective
      (fun a : {al : (coverQuiver Q C).A // (coverQuiver Q C).s al = xt} =>
        (⟨(piHom Q C).onA a.1, by rw [(piHom Q C).map_s, a.2]; exact hxt⟩ :
          {a : Q.A // Q.s a = x})) ∧
    Function.Bijective
      (fun a : {al : (coverQuiver Q C).A // (coverQuiver Q C).e al = xt} =>
        (⟨(piHom Q C).onA a.1, by rw [(piHom Q C).map_e, a.2]; exact hxt⟩ :
          {a : Q.A // Q.e a = x}))

-- Lemma 6.4
def claim_2 : Prop :=
  ∀ (Q : QuiverData) (C : Set Q.A) (x0 y0 : Q.V) (p : List (Q.A × Bool)),
    IsWalk Q x0 y0 p →
    ∀ xt0 : (coverQuiver Q C).V, (piHom Q C).onV xt0 = x0 →
      (∃! q : (coverQuiver Q C).V × List ((coverQuiver Q C).A × Bool),
          IsWalk (coverQuiver Q C) xt0 q.1 q.2 ∧ mapWalkList (piHom Q C) q.2 = p) ∧
      (∀ (yt : (coverQuiver Q C).V) (pt : List ((coverQuiver Q C).A × Bool)),
        x0 = y0 → IsWalk (coverQuiver Q C) xt0 yt pt → mapWalkList (piHom Q C) pt = p →
        yt = tauPowV (-walkGrade Q C p) xt0)

-- Proposition 6.6
def claim_3 : Prop :=
  ∀ (Q : QuiverData) (C C' : Set Q.A),
    Compatible Q C C' ↔
    ∃ f : QuiverIso (coverQuiver Q C) (coverQuiver Q C'),
      (∀ v, (piHom Q C').onV (f.onV v) = (piHom Q C).onV v) ∧
      (∀ a, (piHom Q C').onA (f.onA a) = (piHom Q C).onA a) ∧
      (∀ v, f.onV ((tauHom Q C).onV v) = (tauHom Q C').onV (f.onV v)) ∧
      (∀ a, f.onA ((tauHom Q C).onA a) = (tauHom Q C').onA (f.onA a))

-- Theorem 6.8 (cut-slice correspondence)
def claim_4 : Prop :=
  ∀ (Q : QuiverData) (C : Set Q.A), Connected Q →
    (∃ Φ : Quot (SliceRel Q C) → {C' : Set Q.A // Compatible Q C' C},
      (∀ S : {S : Set (Q.V × ℤ) // IsSlice Q C S}, (Φ (Quot.mk (SliceRel Q C) S)).1 = cutOfSlice Q C S.1) ∧
      Function.Bijective Φ) ∧
    (∀ S : Set (Q.V × ℤ), IsSlice Q C S →
      ∃ g : QuiverIso (fullSubquiver (coverQuiver Q C) S) (truncatedQuiver Q (cutOfSlice Q C S)),
        (∀ v, g.onV v = (piHom Q C).onV v.1) ∧
        (∀ a, (g.onA a).1 = (piHom Q C).onA a.1))

-- Lemma 6.11
def claim_5 : Prop :=
  ∀ (Q : QuiverData) (C : Set Q.A) (x : Q.V),
    (IsStrictSource Q C x →
      Compatible Q (cutMutPlus Q x C) C ∧
      IsStrictSink Q (cutMutPlus Q x C) x ∧
      cutMutMinus Q x (cutMutPlus Q x C) = C) ∧
    (IsStrictSink Q C x →
      Compatible Q (cutMutMinus Q x C) C ∧
      IsStrictSource Q (cutMutMinus Q x C) x ∧
      cutMutPlus Q x (cutMutMinus Q x C) = C)

-- Lemma 6.13
def claim_6 : Prop :=
  ∀ (Q : QuiverData) (C : Set Q.A) (S : Set (Q.V × ℤ)) (x : Q.V × ℤ),
    IsSlice Q C S →
    (IsSliceStrictSource Q C S x →
      IsSlice Q C (sliceMutPlus x S) ∧
      IsSliceStrictSink Q C (sliceMutPlus x S) (tauPowV (-1) x) ∧
      sliceMutMinus (tauPowV (-1) x) (sliceMutPlus x S) = S) ∧
    (IsSliceStrictSink Q C S x →
      IsSlice Q C (sliceMutMinus x S) ∧
      IsSliceStrictSource Q C (sliceMutMinus x S) (tauPowV 1 x) ∧
      sliceMutPlus (tauPowV 1 x) (sliceMutMinus x S) = S)

-- Proposition 6.14
def claim_7 : Prop :=
  ∀ (Q : QuiverData) (C : Set Q.A), Connected Q →
    ∀ (S : Set (Q.V × ℤ)) (x : Q.V × ℤ), IsSlice Q C S → x ∈ S →
      ((IsSliceStrictSource Q C S x ↔ IsStrictSource Q (cutOfSlice Q C S) ((piHom Q C).onV x)) ∧
       (IsSliceStrictSink Q C S x ↔ IsStrictSink Q (cutOfSlice Q C S) ((piHom Q C).onV x))) ∧
      (IsSliceStrictSource Q C S x →
        cutMutPlus Q ((piHom Q C).onV x) (cutOfSlice Q C S) = cutOfSlice Q C (sliceMutPlus x S)) ∧
      (IsSliceStrictSink Q C S x →
        cutMutMinus Q ((piHom Q C).onV x) (cutOfSlice Q C S) = cutOfSlice Q C (sliceMutMinus x S))

-- Proposition 6.16
def claim_8 : Prop :=
  ∀ (Q : QuiverData) (C : Set Q.A),
    let a := HasEnoughCompatibles Q C
    let a' := ∀ (x : Q.V) (p : List Q.A), p ≠ [] → IsDPath Q x x p →
      ∃ arr ∈ p, ∃ C' : Set Q.A, Compatible Q C' C ∧ arr ∈ C'
    let b := ∀ C' : Set Q.A, Compatible Q C' C → IsAcyclic (truncatedQuiver Q C')
    let b' := IsAcyclic (truncatedQuiver Q C)
    let c := ∀ C' : Set Q.A, Compatible Q C' C → ∃ (N : ℕ) (ord : Fin N ≃ Q.V), IsSourceSeq Q C' N ord
    let c' := ∃ (N : ℕ) (ord : Fin N ≃ Q.V), IsSourceSeq Q C N ord
    let d := ∀ C' : Set Q.A, Compatible Q C' C → ∃ (N : ℕ) (ord : Fin N ≃ Q.V), IsSinkSeq Q C' N ord
    let d' := ∃ (N : ℕ) (ord : Fin N ≃ Q.V), IsSinkSeq Q C N ord
    ((a ↔ a') ∧ (a' ↔ b) ∧ (b ↔ b') ∧ (b' ↔ c) ∧ (c ↔ c') ∧ (c' ↔ d) ∧ (d ↔ d')) ∧
    (SufficientlyCyclic Q C →
      let cs := ∀ C' : Set Q.A, Compatible Q C' C → ∃ (N : ℕ) (ord : Fin N ≃ Q.V), IsStrictSourceSeq Q C' N ord
      let cs' := ∃ (N : ℕ) (ord : Fin N ≃ Q.V), IsStrictSourceSeq Q C N ord
      let ds := ∀ C' : Set Q.A, Compatible Q C' C → ∃ (N : ℕ) (ord : Fin N ≃ Q.V), IsStrictSinkSeq Q C' N ord
      let ds' := ∃ (N : ℕ) (ord : Fin N ≃ Q.V), IsStrictSinkSeq Q C N ord
      (a ↔ cs) ∧ (cs ↔ cs') ∧ (cs' ↔ ds) ∧ (ds ↔ ds'))

-- Lemma 6.17
def claim_9 : Prop :=
  ∀ (Q : QuiverData) (C : Set Q.A), SufficientlyCyclic Q C →
    ∀ x : Q.V,
      (IsSourceInTrunc Q C x → IsStrictSource Q C x) ∧
      (IsSinkInTrunc Q C x → IsStrictSink Q C x)

-- Theorem 6.18 (transitivity)
def claim_10 : Prop :=
  ∀ (Q : QuiverData) (C : Set Q.A),
    HasEnoughCompatibles Q C → SufficientlyCyclic Q C →
    (∀ C₁ C₂ : Set Q.A, Compatible Q C₁ C → Compatible Q C₂ C →
      Relation.ReflTransGen (CutMutStep Q) C₁ C₂) ∧
    (∀ S₁ S₂ : Set (Q.V × ℤ), IsSlice Q C S₁ → IsSlice Q C S₂ →
      Relation.ReflTransGen (SliceMutStep Q C) S₁ S₂)

-- Shared helper lemmas for walks, lifts, slices, and compatibility

theorem isWalk_append {Q : QuiverData} {x y z : Q.V} {w₁ w₂ : List (Q.A × Bool)}
    (h₁ : IsWalk Q x y w₁) (h₂ : IsWalk Q y z w₂) : IsWalk Q x z (w₁ ++ w₂) := by
  induction w₁ generalizing x with
  | nil =>
    cases h₁
    exact h₂
  | cons st rest ih =>
    exact ⟨h₁.1, ih h₁.2⟩

theorem isWalk_rev {Q : QuiverData} {x y : Q.V} {w : List (Q.A × Bool)}
    (h : IsWalk Q x y w) : IsWalk Q y x (revWalk w) := by
  induction w generalizing x with
  | nil =>
    cases h
    rfl
  | cons st rest ih =>
    have h1 : IsWalk Q y (stepEnd Q st) (revWalk rest) := ih h.2
    have hstep : IsWalk Q (stepEnd Q st) x [(st.1, !st.2)] := by
      cases st with
      | mk a dir =>
        cases dir <;> simp [IsWalk, stepStart, stepEnd] at h ⊢ <;> exact h.1
    have hrev : revWalk (st :: rest) = revWalk rest ++ [(st.1, !st.2)] := by
      simp [revWalk]
    rw [hrev]
    exact isWalk_append h1 hstep

theorem walkGrade_append (Q : QuiverData) (C : Set Q.A) (w₁ w₂ : List (Q.A × Bool)) :
    walkGrade Q C (w₁ ++ w₂) = walkGrade Q C w₁ + walkGrade Q C w₂ := by
  simp [walkGrade]

theorem walkGrade_rev (Q : QuiverData) (C : Set Q.A) (w : List (Q.A × Bool)) :
    walkGrade Q C (revWalk w) = -walkGrade Q C w := by
  induction w with
  | nil => simp [walkGrade, revWalk]
  | cons st rest ih =>
    have hrev : revWalk (st :: rest) = revWalk rest ++ [(st.1, !st.2)] := by
      simp [revWalk]
    rw [hrev, walkGrade_append, ih]
    cases st with
    | mk a dir =>
      cases dir <;> simp [walkGrade]

noncomputable def liftWalk (Q : QuiverData) (C : Set Q.A) :
    ℤ → List (Q.A × Bool) → List ((coverQuiver Q C).A × Bool)
  | _, [] => []
  | l, (a, true) :: rest => ((a, l), true) :: liftWalk Q C (l - arrowGrade Q C a) rest
  | l, (a, false) :: rest =>
      ((a, l + arrowGrade Q C a), false) :: liftWalk Q C (l + arrowGrade Q C a) rest

theorem liftWalk_spec (Q : QuiverData) (C : Set Q.A) (x y : Q.V) (l : ℤ)
    (w : List (Q.A × Bool)) (hw : IsWalk Q x y w) :
    IsWalk (coverQuiver Q C) (x, l) (y, l - walkGrade Q C w) (liftWalk Q C l w) ∧
    mapWalkList (piHom Q C) (liftWalk Q C l w) = w := by
  induction w generalizing x l with
  | nil =>
    cases hw
    exact ⟨by simp [liftWalk, IsWalk, walkGrade]; rfl, rfl⟩
  | cons st rest ih =>
    cases st with
    | mk a dir =>
      cases dir with
      | true =>
        rcases hw with ⟨hs, hrest⟩
        simp only [stepStart, stepEnd, ↓reduceIte] at hs hrest
        obtain ⟨hw', hmap⟩ := ih (Q.e a) (l - arrowGrade Q C a) hrest
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · simp [coverQuiver, stepStart, hs]
        · have hsub : l - walkGrade Q C ((a, true) :: rest) =
              l - arrowGrade Q C a - walkGrade Q C rest := by
            simp only [walkGrade, List.map_cons, ↓reduceIte, List.sum_cons]
            ring
          rw [hsub]
          simpa [coverQuiver, stepEnd] using hw'
        · simp [liftWalk, mapWalkList, piHom] at hmap ⊢
          exact hmap
      | false =>
        rcases hw with ⟨he, hrest⟩
        simp only [stepStart, stepEnd, Bool.false_eq_true, ↓reduceIte] at he hrest
        obtain ⟨hw', hmap⟩ := ih (Q.s a) (l + arrowGrade Q C a) hrest
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · simp [coverQuiver, stepStart, he]
        · have hsub : l - walkGrade Q C ((a, false) :: rest) =
              l + arrowGrade Q C a - walkGrade Q C rest := by
            simp only [walkGrade, List.map_cons, Bool.false_eq_true, ↓reduceIte, List.sum_cons]
            ring
          rw [hsub]
          simpa [coverQuiver, stepEnd] using hw'
        · simp [liftWalk, mapWalkList, piHom] at hmap ⊢
          exact hmap

theorem liftWalk_unique (Q : QuiverData) (C : Set Q.A) (x : Q.V) (l : ℤ)
    (w : List (Q.A × Bool)) (yt : (coverQuiver Q C).V) (pt : List ((coverQuiver Q C).A × Bool))
    (hwalk : IsWalk (coverQuiver Q C) (x, l) yt pt)
    (hmap : mapWalkList (piHom Q C) pt = w) :
    pt = liftWalk Q C l w ∧ yt.2 = l - walkGrade Q C w := by
  induction pt generalizing x l w with
  | nil =>
    cases hmap
    cases hwalk
    exact ⟨rfl, by simp [walkGrade, mapWalkList]⟩
  | cons st rest ih =>
    cases w with
    | nil => simp [mapWalkList] at hmap
    | cons st0 rest0 =>
      simp only [mapWalkList, List.map_cons, List.cons.injEq] at hmap
      rcases hmap with ⟨hst, hrest_map⟩
      rcases st with ⟨⟨a, la⟩, dir⟩
      rcases st0 with ⟨a0, dir0⟩
      simp only [piHom, Prod.mk.injEq] at hst
      rcases hst with ⟨rfl, rfl⟩
      rcases hwalk with ⟨hstart, hrest_walk⟩
      cases dir with
      | true =>
        simp only [stepStart, stepEnd, ↓reduceIte, coverQuiver, Prod.mk.injEq] at hstart hrest_walk
        rcases hstart with ⟨_, rfl⟩
        obtain ⟨hpt, hyt⟩ := ih (Q.e a) (la - arrowGrade Q C a) rest0 hrest_walk hrest_map
        refine ⟨?_, ?_⟩
        · simp [liftWalk, hpt]
        · rw [hyt]
          simp only [walkGrade, List.map_cons, ↓reduceIte, List.sum_cons]
          ring
      | false =>
        simp only [stepStart, stepEnd, Bool.false_eq_true, ↓reduceIte, coverQuiver, Prod.mk.injEq] at hstart hrest_walk
        rcases hstart with ⟨_, hla⟩
        have hla' : la = l + arrowGrade Q C a := by linarith
        subst hla'
        obtain ⟨hpt, hyt⟩ := ih (Q.s a) (l + arrowGrade Q C a) rest0 hrest_walk hrest_map
        refine ⟨?_, ?_⟩
        · simp [liftWalk, hpt]
        · rw [hyt]
          simp only [walkGrade, List.map_cons, Bool.false_eq_true, ↓reduceIte, List.sum_cons]
          ring

theorem walk_endpoint_pi (Q : QuiverData) (C : Set Q.A) (xt yt : (coverQuiver Q C).V)
    (pt : List ((coverQuiver Q C).A × Bool)) (hwalk : IsWalk (coverQuiver Q C) xt yt pt) :
    IsWalk Q xt.1 yt.1 (mapWalkList (piHom Q C) pt) := by
  induction pt generalizing xt with
  | nil =>
    cases hwalk
    rfl
  | cons st rest ih =>
    rcases st with ⟨⟨a, la⟩, dir⟩
    rcases hwalk with ⟨hstart, hrest⟩
    cases dir with
    | true =>
      simp only [stepStart, stepEnd, ↓reduceIte, coverQuiver] at hstart hrest
      have hs : Q.s a = xt.1 := congrArg Prod.fst hstart
      exact ⟨by simpa [stepStart, piHom] using hs, ih (Q.e a, la - arrowGrade Q C a) hrest⟩
    | false =>
      simp only [stepStart, stepEnd, Bool.false_eq_true, ↓reduceIte, coverQuiver] at hstart hrest
      have he : Q.e a = xt.1 := congrArg Prod.fst hstart
      exact ⟨by simpa [stepStart, piHom] using he, ih (Q.s a, la) hrest⟩

theorem isWalk_unique_end {Q : QuiverData} {x y₁ y₂ : Q.V} {w : List (Q.A × Bool)}
    (h₁ : IsWalk Q x y₁ w) (h₂ : IsWalk Q x y₂ w) : y₁ = y₂ := by
  induction w generalizing x with
  | nil => exact h₁.symm.trans h₂
  | cons st rest ih => exact ih h₁.2 h₂.2

theorem compatible_symm {Q : QuiverData} {C C' : Set Q.A} (h : Compatible Q C C') :
    Compatible Q C' C := fun x w hw => (h x w hw).symm

theorem compatible_trans {Q : QuiverData} {C₁ C₂ C₃ : Set Q.A}
    (h₁ : Compatible Q C₁ C₂) (h₂ : Compatible Q C₂ C₃) : Compatible Q C₁ C₃ :=
  fun x w hw => (h₁ x w hw).trans (h₂ x w hw)

-- Height function of a slice
noncomputable def sliceHeight {Q : QuiverData} {C : Set Q.A} {S : Set (Q.V × ℤ)}
    (hS : IsSlice Q C S) (x : Q.V) : ℤ :=
  Classical.choose (hS.1 x)

theorem sliceHeight_mem {Q : QuiverData} {C : Set Q.A} {S : Set (Q.V × ℤ)}
    (hS : IsSlice Q C S) (x : Q.V) : (x, sliceHeight hS x) ∈ S :=
  (Classical.choose_spec (hS.1 x)).1

theorem sliceHeight_eq_iff {Q : QuiverData} {C : Set Q.A} {S : Set (Q.V × ℤ)}
    (hS : IsSlice Q C S) (x : Q.V) (l : ℤ) : (x, l) ∈ S ↔ l = sliceHeight hS x := by
  constructor
  · intro hl
    exact (Classical.choose_spec (hS.1 x)).2 l hl
  · intro hl
    rw [hl]
    exact sliceHeight_mem hS x

theorem sliceHeight_arrow_diff {Q : QuiverData} {C : Set Q.A} {S : Set (Q.V × ℤ)}
    (hS : IsSlice Q C S) (a : Q.A) :
    sliceHeight hS (Q.e a) - sliceHeight hS (Q.s a) + arrowGrade Q C a = 0 ∨
    sliceHeight hS (Q.e a) - sliceHeight hS (Q.s a) + arrowGrade Q C a = 1 := by
  have hs : (coverQuiver Q C).s (a, sliceHeight hS (Q.s a)) ∈ S := by
    simpa [coverQuiver] using sliceHeight_mem hS (Q.s a)
  have h := hS.2 (a, sliceHeight hS (Q.s a)) hs
  simp only [coverQuiver, tauPowV] at h
  rcases h with h1 | h2
  · left
    have heq := (sliceHeight_eq_iff hS (Q.e a) _).mp h1
    linarith
  · right
    have heq := (sliceHeight_eq_iff hS (Q.e a) _).mp h2
    linarith

theorem arrowGrade_cutOfSlice {Q : QuiverData} {C : Set Q.A} {S : Set (Q.V × ℤ)}
    (hS : IsSlice Q C S) (a : Q.A) :
    arrowGrade Q (cutOfSlice Q C S) a =
      sliceHeight hS (Q.e a) - sliceHeight hS (Q.s a) + arrowGrade Q C a := by
  have hmem : a ∈ cutOfSlice Q C S ↔
      sliceHeight hS (Q.e a) ≠ sliceHeight hS (Q.s a) - arrowGrade Q C a := by
    simp only [cutOfSlice, Set.mem_setOf_eq]
    constructor
    · intro hne heq
      apply hne
      refine ⟨sliceHeight hS (Q.s a), sliceHeight_mem hS (Q.s a), ?_⟩
      rw [← heq]
      exact sliceHeight_mem hS (Q.e a)
    · rintro hne ⟨l, hl1, hl2⟩
      have h1 := (sliceHeight_eq_iff hS (Q.s a) l).mp hl1
      have h2 := (sliceHeight_eq_iff hS (Q.e a) _).mp hl2
      subst h1
      exact hne h2.symm
  have hdiff := sliceHeight_arrow_diff hS a
  change (by classical exact if a ∈ cutOfSlice Q C S then (1 : ℤ) else 0) =
    sliceHeight hS (Q.e a) - sliceHeight hS (Q.s a) + arrowGrade Q C a
  classical
  split_ifs with ha
  · have hne := hmem.mp ha
    rcases hdiff with h0 | h1
    · exfalso; apply hne; linarith
    · exact h1.symm
  · have heq : sliceHeight hS (Q.e a) = sliceHeight hS (Q.s a) - arrowGrade Q C a := by
      by_contra hne
      exact ha (hmem.mpr hne)
    linarith

theorem walkGrade_coboundary (Q : QuiverData) (C C' : Set Q.A) (h : Q.V → ℤ)
    (harr : ∀ a : Q.A, arrowGrade Q C' a = h (Q.e a) - h (Q.s a) + arrowGrade Q C a)
    {x y : Q.V} (w : List (Q.A × Bool)) (hw : IsWalk Q x y w) :
    walkGrade Q C' w = h y - h x + walkGrade Q C w := by
  induction w generalizing x with
  | nil =>
    cases hw
    simp [walkGrade]
  | cons st rest ih =>
    rcases st with ⟨a, dir⟩
    rcases hw with ⟨hs, hrest⟩
    cases dir with
    | true =>
      simp only [stepStart, stepEnd, ↓reduceIte] at hs hrest
      have hih := ih hrest
      simp only [walkGrade, List.map_cons, ↓reduceIte, List.sum_cons] at hih ⊢
      rw [harr a, hs]
      linarith
    | false =>
      simp only [stepStart, stepEnd, Bool.false_eq_true, ↓reduceIte] at hs hrest
      have hih := ih hrest
      simp only [walkGrade, List.map_cons, Bool.false_eq_true, ↓reduceIte, List.sum_cons] at hih ⊢
      rw [harr a, hs]
      linarith

theorem slice_of_height {Q : QuiverData} {C : Set Q.A} (h : Q.V → ℤ)
    (hdiff : ∀ a : Q.A, h (Q.e a) - h (Q.s a) + arrowGrade Q C a = 0 ∨
      h (Q.e a) - h (Q.s a) + arrowGrade Q C a = 1) :
    IsSlice Q C {xl : Q.V × ℤ | xl.2 = h xl.1} := by
  refine ⟨fun x => ⟨h x, rfl, fun l hl => hl⟩, ?_⟩
  rintro ⟨a, l⟩ hs
  simp only [coverQuiver, Set.mem_setOf_eq, tauPowV] at hs ⊢
  rcases hdiff a with h0 | h1
  · left; linarith
  · right; linarith

theorem arrowGrade_bounds (Q : QuiverData) (C : Set Q.A) (a : Q.A) :
    arrowGrade Q C a = 0 ∨ arrowGrade Q C a = 1 := by
  unfold arrowGrade
  classical
  split_ifs <;> simp

-- Proofs and Refutations of claim_1 .. claim_10

theorem prove_claim_1 : claim_1 := by
  intro Q C x xt hxt
  rcases xt with ⟨x', l⟩
  simp only [piHom] at hxt
  subst hxt
  constructor
  · constructor
    · rintro ⟨⟨a₁, l₁⟩, h₁⟩ ⟨⟨a₂, l₂⟩, h₂⟩ heq
      simp only [Subtype.mk.injEq, piHom] at heq
      simp only [coverQuiver, Prod.mk.injEq] at h₁ h₂
      apply Subtype.ext
      exact Prod.ext heq (h₁.2.trans h₂.2.symm)
    · rintro ⟨a, ha⟩
      refine ⟨⟨(a, l), ?_⟩, ?_⟩
      · simp [coverQuiver, ha]
      · simp [piHom]
  · constructor
    · rintro ⟨⟨a₁, l₁⟩, h₁⟩ ⟨⟨a₂, l₂⟩, h₂⟩ heq
      simp only [Subtype.mk.injEq, piHom] at heq
      subst heq
      simp only [coverQuiver, Prod.mk.injEq] at h₁ h₂
      apply Subtype.ext
      exact Prod.ext rfl (by linarith)
    · rintro ⟨a, ha⟩
      refine ⟨⟨(a, l + arrowGrade Q C a), ?_⟩, ?_⟩
      · simp [coverQuiver, ha]
      · simp [piHom]

theorem prove_claim_2 : claim_2 := by
  intro Q C x0 y0 p hp xt0 hxt0
  rcases xt0 with ⟨x', l0⟩
  change x' = x0 at hxt0
  subst x'
  constructor
  · obtain ⟨hwalk, hmap⟩ := liftWalk_spec Q C x0 y0 l0 p hp
    refine ⟨((y0, l0 - walkGrade Q C p), liftWalk Q C l0 p), ⟨hwalk, hmap⟩, ?_⟩
    rintro ⟨yt, pt⟩ ⟨hpt_walk, hpt_map⟩
    obtain ⟨hpt_eq, hyt2⟩ := liftWalk_unique Q C x0 l0 p yt pt hpt_walk hpt_map
    have hyt1 : yt.1 = y0 := by
      have hw := walk_endpoint_pi Q C (x0, l0) yt pt hpt_walk
      rw [hpt_map] at hw
      exact isWalk_unique_end hw hp
    exact Prod.ext (Prod.ext hyt1 hyt2) hpt_eq
  · intro yt pt hxy hwalk hmap
    subst hxy
    obtain ⟨_, hyt2⟩ := liftWalk_unique Q C x0 l0 p yt pt hwalk hmap
    have hyt1 : yt.1 = x0 := by
      have hw := walk_endpoint_pi Q C (x0, l0) yt pt hwalk
      rw [hmap] at hw
      exact isWalk_unique_end hw hp
    exact Prod.ext hyt1 (by simp [tauPowV, hyt2]; ring)

theorem prove_claim_3 : claim_3 := by
  intro Q C C'
  constructor
  · intro hcomp
    -- Choose a shift h : Q.V → ℤ on each connected component using equivalence classes of reachability
    let R : Q.V → Q.V → Prop := fun u v => ∃ w : List (Q.A × Bool), IsWalk Q u v w
    have hR_refl : ∀ u, R u u := fun u => ⟨[], rfl⟩
    have hR_symm : ∀ {u v}, R u v → R v u := fun ⟨w, hw⟩ => ⟨revWalk w, isWalk_rev hw⟩
    have hR_trans : ∀ {u v z}, R u v → R v z → R u z :=
      fun ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ => ⟨w₁ ++ w₂, isWalk_append h₁ h₂⟩
    let S : Setoid Q.V := ⟨R, ⟨hR_refl, fun h => hR_symm h, fun h₁ h₂ => hR_trans h₁ h₂⟩⟩
    let base : Q.V → Q.V := fun v => Quotient.out (Quotient.mk S v)
    have hbase_reach : ∀ v : Q.V, R (base v) v := fun v =>
      Quotient.exact (Quotient.out_eq (Quotient.mk S v))
    have hbase_eq : ∀ {u v : Q.V}, R u v → base u = base v := by
      intro u v huv
      dsimp [base]
      rw [Quotient.sound huv]
    let pathFromBase : ∀ v : Q.V, {w : List (Q.A × Bool) // IsWalk Q (base v) v w} :=
      fun v => ⟨Classical.choose (hbase_reach v), Classical.choose_spec (hbase_reach v)⟩
    let h : Q.V → ℤ := fun v => walkGrade Q C (pathFromBase v).1 - walkGrade Q C' (pathFromBase v).1
    have hdiff : ∀ a : Q.A, h (Q.e a) - h (Q.s a) = arrowGrade Q C a - arrowGrade Q C' a := by
      intro a
      have hab : R (Q.s a) (Q.e a) := ⟨[(a, true)], ⟨rfl, rfl⟩⟩
      have hb : base (Q.s a) = base (Q.e a) := hbase_eq hab
      let w1 := (pathFromBase (Q.s a)).1
      let w2 := (pathFromBase (Q.e a)).1
      have hw1 : IsWalk Q (base (Q.e a)) (Q.s a) w1 := hb ▸ (pathFromBase (Q.s a)).2
      have hw2 : IsWalk Q (base (Q.e a)) (Q.e a) w2 := (pathFromBase (Q.e a)).2
      have hcyc : IsWalk Q (base (Q.e a)) (base (Q.e a)) ((w1 ++ [(a, true)]) ++ revWalk w2) :=
        isWalk_append (isWalk_append hw1 ⟨rfl, rfl⟩) (isWalk_rev hw2)
      have heq := hcomp (base (Q.e a)) _ hcyc
      rw [walkGrade_append, walkGrade_append, walkGrade_rev,
        walkGrade_append, walkGrade_append, walkGrade_rev] at heq
      have hgC : walkGrade Q C [(a, true)] = arrowGrade Q C a := by simp [walkGrade]
      have hgC' : walkGrade Q C' [(a, true)] = arrowGrade Q C' a := by simp [walkGrade]
      rw [hgC, hgC'] at heq
      dsimp only [h, w1, w2] at heq ⊢
      linarith
    refine ⟨{
      onV := fun xl => (xl.1, xl.2 + h xl.1)
      onA := fun al => (al.1, al.2 + h (Q.s al.1))
      map_s := fun al => rfl
      map_e := fun al => by
        simp only [coverQuiver, Prod.mk.injEq, true_and]
        linarith [hdiff al.1]
      invV := fun xl => (xl.1, xl.2 - h xl.1)
      invA := fun al => (al.1, al.2 - h (Q.s al.1))
      left_invV := fun ⟨_, _⟩ => Prod.ext rfl (by ring)
      right_invV := fun ⟨_, _⟩ => Prod.ext rfl (by ring)
      left_invA := fun ⟨_, _⟩ => Prod.ext rfl (by ring)
      right_invA := fun ⟨_, _⟩ => Prod.ext rfl (by ring)
    }, ?_, ?_, ?_, ?_⟩
    · intro v; rfl
    · intro a; rfl
    · rintro ⟨x, l⟩; exact Prod.ext rfl (by dsimp [tauHom]; ring)
    · rintro ⟨a, l⟩; exact Prod.ext rfl (by dsimp [tauHom]; ring)
  · rintro ⟨f, hpiV, hpiA, htauV, _⟩ x w hw
    have htauV' : ∀ u : Q.V × ℤ, f.onV (u.1, u.2 + 1) = ((f.onV u).1, (f.onV u).2 + 1) :=
      fun u => htauV u
    have htau_pow : ∀ (k : ℤ) (v : Q.V × ℤ),
        f.onV (v.1, v.2 + k) = ((f.onV v).1, (f.onV v).2 + k) := by
      intro k v
      induction k using Int.induction_on with
      | zero =>
        exact Prod.ext (by simp) (by simp)
      | succ n ih =>
        have h1 : (v.1, v.2 + ((n : ℤ) + 1)) = ((v.1, v.2 + (n : ℤ)).1, (v.1, v.2 + (n : ℤ)).2 + 1) :=
          Prod.ext rfl (by ring)
        rw [h1, htauV', ih]
        exact Prod.ext rfl (by ring)
      | pred n ih =>
        have h1 : ((v.1, v.2 + (-(n : ℤ) - 1)).1, (v.1, v.2 + (-(n : ℤ) - 1)).2 + 1) =
            (v.1, v.2 + -(n : ℤ)) := Prod.ext rfl (by ring)
        have h2 := congrArg f.onV h1
        rw [htauV', ih] at h2
        have h2' : ((f.onV (v.1, v.2 + (-(n : ℤ) - 1))).1,
            (f.onV (v.1, v.2 + (-(n : ℤ) - 1))).2 + 1) =
            ((f.onV v).1, (f.onV v).2 + -(n : ℤ)) := h2
        have h2a := (Prod.mk.inj h2').1
        have h2b := (Prod.mk.inj h2').2
        exact Prod.ext h2a (by linarith)
    obtain ⟨hwalk, hmap⟩ := liftWalk_spec Q C x x 0 w hw
    have hf_walk : ∀ (u v : (coverQuiver Q C).V) (pt : List ((coverQuiver Q C).A × Bool)),
        IsWalk (coverQuiver Q C) u v pt →
        IsWalk (coverQuiver Q C') (f.onV u) (f.onV v) (mapWalkList f.toQuiverHom pt) := by
      intro u v pt hpt
      induction pt generalizing u with
      | nil => cases hpt; rfl
      | cons st rest ih =>
        rcases st with ⟨a, dir⟩
        rcases hpt with ⟨hs, hr⟩
        cases dir with
        | true =>
          simp only [stepStart, stepEnd, ↓reduceIte] at hs hr
          exact ⟨by simp [stepStart, f.map_s, hs], by simpa [mapWalkList, stepEnd, f.map_e] using ih _ hr⟩
        | false =>
          simp only [stepStart, stepEnd, Bool.false_eq_true, ↓reduceIte] at hs hr
          exact ⟨by simp [stepStart, f.map_e, hs], by simpa [mapWalkList, stepEnd, f.map_s] using ih _ hr⟩
    have hf_w := hf_walk (x, 0) (x, 0 - walkGrade Q C w) (liftWalk Q C 0 w) hwalk
    have hf_pi : mapWalkList (piHom Q C') (mapWalkList f.toQuiverHom (liftWalk Q C 0 w)) = w := by
      have hcomp_map : mapWalkList (piHom Q C') (mapWalkList f.toQuiverHom (liftWalk Q C 0 w)) =
          mapWalkList (piHom Q C) (liftWalk Q C 0 w) := by
        simp only [mapWalkList, List.map_map]
        refine List.map_congr_left fun st _ => ?_
        exact Prod.ext (hpiA st.1) rfl
      rw [hcomp_map, hmap]
    have hx_pi : (f.onV (x, 0)).1 = x := hpiV (x, 0)
    have hfx : f.onV (x, 0) = (x, (f.onV (x, 0)).2) := Prod.ext hx_pi rfl
    rw [hfx] at hf_w
    obtain ⟨_, hyt2⟩ := liftWalk_unique Q C' x (f.onV (x, 0)).2 w
      (f.onV (x, 0 - walkGrade Q C w)) (mapWalkList f.toQuiverHom (liftWalk Q C 0 w)) hf_w hf_pi
    have hshift : f.onV (x, 0 - walkGrade Q C w) =
        ((f.onV (x, 0)).1, (f.onV (x, 0)).2 + -walkGrade Q C w) := by
      simpa [sub_eq_add_neg] using htau_pow (-walkGrade Q C w) (x, 0)
    rw [hshift] at hyt2
    linarith

theorem prove_claim_4 : claim_4 := by
  intro Q C hconn
  constructor
  · have hcompat : ∀ S : {S : Set (Q.V × ℤ) // IsSlice Q C S}, Compatible Q (cutOfSlice Q C S.1) C := by
      intro S x w hw
      have h := walkGrade_coboundary Q C (cutOfSlice Q C S.1) (sliceHeight S.2)
        (arrowGrade_cutOfSlice S.2) w hw
      linarith
    have hwelldef : ∀ S₁ S₂ : {S : Set (Q.V × ℤ) // IsSlice Q C S},
        SliceRel Q C S₁ S₂ → cutOfSlice Q C S₁.1 = cutOfSlice Q C S₂.1 := by
      rintro ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩ ⟨k, hk⟩
      change S₂ = shiftSlice k S₁ at hk
      change cutOfSlice Q C S₁ = cutOfSlice Q C S₂
      rw [hk]
      ext a
      simp only [cutOfSlice, Set.mem_setOf_eq, shiftSlice]
      constructor
      · rintro h ⟨l, h1, h2⟩
        apply h
        refine ⟨l - k, h1, ?_⟩
        have heq : l - arrowGrade Q C a - k = l - k - arrowGrade Q C a := by ring
        rw [← heq]
        exact h2
      · rintro h ⟨l, h1, h2⟩
        apply h
        refine ⟨l + k, ?_, ?_⟩
        · simpa using h1
        · have heq : l + k - arrowGrade Q C a - k = l - arrowGrade Q C a := by ring
          rw [heq]
          exact h2
    let Φ : Quot (SliceRel Q C) → {C' : Set Q.A // Compatible Q C' C} :=
      Quot.lift (fun S => ⟨cutOfSlice Q C S.1, hcompat S⟩) (fun S₁ S₂ hrel => Subtype.ext (hwelldef S₁ S₂ hrel))
    refine ⟨Φ, fun _ => rfl, ?_, ?_⟩
    · -- Injectivity of Φ
      intro q₁ q₂
      induction q₁ using Quot.ind with
      | _ S₁ =>
        induction q₂ using Quot.ind with
        | _ S₂ =>
          intro hEq
          have hcut : cutOfSlice Q C S₁.1 = cutOfSlice Q C S₂.1 := congrArg Subtype.val hEq
          apply Quot.sound
          by_cases hne : Nonempty Q.V
          · obtain ⟨x0⟩ := hne
            let k : ℤ := sliceHeight S₂.2 x0 - sliceHeight S₁.2 x0
            refine ⟨k, ?_⟩
            have hconst : ∀ y : Q.V, sliceHeight S₂.2 y - sliceHeight S₁.2 y = k := by
              intro y
              obtain ⟨w, hw⟩ := hconn x0 y
              have h1 := walkGrade_coboundary Q C (cutOfSlice Q C S₁.1) (sliceHeight S₁.2)
                (arrowGrade_cutOfSlice S₁.2) w hw
              have h2 := walkGrade_coboundary Q C (cutOfSlice Q C S₂.1) (sliceHeight S₂.2)
                (arrowGrade_cutOfSlice S₂.2) w hw
              rw [hcut] at h1
              linarith
            ext ⟨y, l⟩
            simp only [shiftSlice, Set.mem_setOf_eq, sliceHeight_eq_iff S₂.2, sliceHeight_eq_iff S₁.2]
            have hy := hconst y
            constructor <;> intro hl <;> linarith
          · refine ⟨0, ?_⟩
            ext ⟨y, _⟩
            exact False.elim (hne ⟨y⟩)
    · -- Surjectivity of Φ
      rintro ⟨C', hC'⟩
      by_cases hne : Nonempty Q.V
      · obtain ⟨x0⟩ := hne
        let h : Q.V → ℤ := fun y =>
          let w := Classical.choose (hconn x0 y)
          walkGrade Q C' w - walkGrade Q C w
        have harr : ∀ a : Q.A, arrowGrade Q C' a = h (Q.e a) - h (Q.s a) + arrowGrade Q C a := by
          intro a
          let w1 := Classical.choose (hconn x0 (Q.s a))
          let w2 := Classical.choose (hconn x0 (Q.e a))
          have hw1 : IsWalk Q x0 (Q.s a) w1 := Classical.choose_spec (hconn x0 (Q.s a))
          have hw2 : IsWalk Q x0 (Q.e a) w2 := Classical.choose_spec (hconn x0 (Q.e a))
          have hcyc : IsWalk Q x0 x0 ((w1 ++ [(a, true)]) ++ revWalk w2) :=
            isWalk_append (isWalk_append hw1 ⟨rfl, rfl⟩) (isWalk_rev hw2)
          have heq := hC' x0 _ hcyc
          rw [walkGrade_append, walkGrade_append, walkGrade_rev,
            walkGrade_append, walkGrade_append, walkGrade_rev] at heq
          have hgC : walkGrade Q C [(a, true)] = arrowGrade Q C a := by simp [walkGrade]
          have hgC' : walkGrade Q C' [(a, true)] = arrowGrade Q C' a := by simp [walkGrade]
          rw [hgC, hgC'] at heq
          dsimp only [h, w1, w2] at heq ⊢
          linarith
        have hS : IsSlice Q C {xl : Q.V × ℤ | xl.2 = h xl.1} :=
          slice_of_height h (fun a => by rw [← harr a]; exact arrowGrade_bounds Q C' a)
        refine ⟨Quot.mk (SliceRel Q C) ⟨{xl | xl.2 = h xl.1}, hS⟩, ?_⟩
        apply Subtype.ext
        change cutOfSlice Q C {xl | xl.2 = h xl.1} = C'
        ext a
        have hh : ∀ v, sliceHeight hS v = h v := fun v =>
          (sliceHeight_eq_iff hS v (h v)).mp rfl |>.symm
        have hgrade := arrowGrade_cutOfSlice hS a
        rw [hh (Q.e a), hh (Q.s a), ← harr a] at hgrade
        unfold arrowGrade at hgrade
        classical
        split_ifs at hgrade with h1 h2 <;> simp_all
      · have hS : IsSlice Q C ∅ := ⟨fun x => False.elim (hne ⟨x⟩), fun al => False.elim (hne ⟨Q.s al.1⟩)⟩
        refine ⟨Quot.mk (SliceRel Q C) ⟨∅, hS⟩, ?_⟩
        apply Subtype.ext
        ext a
        exact False.elim (hne ⟨Q.s a⟩)
  · -- QuiverIso S ≃ Q_{C_S}
    intro S hS
    have hnotcut : ∀ a : Q.A, a ∉ cutOfSlice Q C S ↔
        (Q.s a, sliceHeight hS (Q.s a)) ∈ S ∧
        (Q.e a, sliceHeight hS (Q.s a) - arrowGrade Q C a) ∈ S := by
      intro a
      simp only [cutOfSlice, Set.mem_setOf_eq, not_not]
      constructor
      · rintro ⟨l, h1, h2⟩
        have hl := (sliceHeight_eq_iff hS (Q.s a) l).mp h1
        subst hl
        exact ⟨h1, h2⟩
      · intro h
        exact ⟨sliceHeight hS (Q.s a), h.1, h.2⟩
    refine ⟨{
      onV := fun v => v.1.1
      onA := fun al => ⟨al.1.1, by
        simp only [cutOfSlice, Set.mem_setOf_eq, not_not]
        exact ⟨al.1.2, al.2.1, al.2.2⟩⟩
      map_s := fun _ => rfl
      map_e := fun _ => rfl
      invV := fun x => ⟨(x, sliceHeight hS x), sliceHeight_mem hS x⟩
      invA := fun a => ⟨(a.1, sliceHeight hS (Q.s a.1)), (hnotcut a.1).mp a.2⟩
      left_invV := fun ⟨⟨x, l⟩, hl⟩ => by
        apply Subtype.ext
        exact Prod.ext rfl ((sliceHeight_eq_iff hS x l).mp hl).symm
      right_invV := fun _ => rfl
      left_invA := fun ⟨⟨a, l⟩, ha⟩ => by
        apply Subtype.ext
        exact Prod.ext rfl ((sliceHeight_eq_iff hS (Q.s a) l).mp ha.1).symm
      right_invA := fun ⟨a, ha⟩ => rfl
    }, fun _ => rfl, fun _ => rfl⟩

theorem prove_claim_5 : claim_5 := by
  intro Q C x
  constructor
  · intro hsrc
    have hnoloop : ∀ a : Q.A, Q.s a = x → Q.e a ≠ x := by
      intro a hs he
      exact hsrc.2 a hs (hsrc.1 a he)
    let h : Q.V → ℤ := fun v => by classical exact if v = x then -1 else 0
    have harr : ∀ a : Q.A, arrowGrade Q (cutMutPlus Q x C) a =
        h (Q.e a) - h (Q.s a) + arrowGrade Q C a := by
      intro a
      by_cases hs : Q.s a = x
      · have he : Q.e a ≠ x := hnoloop a hs
        have haC : a ∉ C := hsrc.2 a hs
        have haM : a ∈ cutMutPlus Q x C := Or.inr hs
        unfold arrowGrade
        dsimp only [h]
        classical
        simp [haC, haM, hs, he]
      · by_cases he : Q.e a = x
        · have haC : a ∈ C := hsrc.1 a he
          have haM : a ∉ cutMutPlus Q x C := by
            rintro (⟨_, hne⟩ | hs')
            · exact hne he
            · exact hs hs'
          unfold arrowGrade
          dsimp only [h]
          classical
          simp [haC, haM, hs, he]
        · have hmem : a ∈ cutMutPlus Q x C ↔ a ∈ C := by
            simp [cutMutPlus, hs, he]
          unfold arrowGrade
          dsimp only [h]
          classical
          simp [hmem, hs, he]
    refine ⟨?_, ?_, ?_⟩
    · intro u w hw
      have hcb := walkGrade_coboundary Q C (cutMutPlus Q x C) h harr w hw
      linarith
    · refine ⟨fun a hs => Or.inr hs, fun a he => ?_⟩
      rintro (⟨_, hne⟩ | hs)
      · exact hne he
      · exact hnoloop a hs he
    · ext a
      simp only [cutMutMinus, cutMutPlus, Set.mem_union, Set.mem_diff, Set.mem_setOf_eq]
      constructor
      · rintro (⟨⟨haC, _⟩ | hs, hns⟩ | he)
        · exact haC
        · exact False.elim (hns hs)
        · exact hsrc.1 a he
      · intro haC
        by_cases he : Q.e a = x
        · exact Or.inr he
        · refine Or.inl ⟨Or.inl ⟨haC, he⟩, ?_⟩
          intro hs
          exact hsrc.2 a hs haC
  · intro hsnk
    have hnoloop : ∀ a : Q.A, Q.s a = x → Q.e a ≠ x := by
      intro a hs he
      exact hsnk.2 a he (hsnk.1 a hs)
    let h : Q.V → ℤ := fun v => by classical exact if v = x then 1 else 0
    have harr : ∀ a : Q.A, arrowGrade Q (cutMutMinus Q x C) a =
        h (Q.e a) - h (Q.s a) + arrowGrade Q C a := by
      intro a
      by_cases hs : Q.s a = x
      · have he : Q.e a ≠ x := hnoloop a hs
        have haC : a ∈ C := hsnk.1 a hs
        have haM : a ∉ cutMutMinus Q x C := by
          rintro (⟨_, hns⟩ | he')
          · exact hns hs
          · exact he he'
        unfold arrowGrade
        dsimp only [h]
        classical
        simp [haC, haM, hs, he]
      · by_cases he : Q.e a = x
        · have haC : a ∉ C := hsnk.2 a he
          have haM : a ∈ cutMutMinus Q x C := Or.inr he
          unfold arrowGrade
          dsimp only [h]
          classical
          simp [haC, haM, hs, he]
        · have hmem : a ∈ cutMutMinus Q x C ↔ a ∈ C := by
            simp [cutMutMinus, hs, he]
          unfold arrowGrade
          dsimp only [h]
          classical
          simp [hmem, hs, he]
    refine ⟨?_, ?_, ?_⟩
    · intro u w hw
      have hcb := walkGrade_coboundary Q C (cutMutMinus Q x C) h harr w hw
      linarith
    · refine ⟨fun a he => Or.inr he, fun a hs => ?_⟩
      rintro (⟨_, hns⟩ | he)
      · exact hns hs
      · exact hnoloop a hs he
    · ext a
      simp only [cutMutPlus, cutMutMinus, Set.mem_union, Set.mem_diff, Set.mem_setOf_eq]
      constructor
      · rintro (⟨⟨haC, _⟩ | he, hne⟩ | hs)
        · exact haC
        · exact False.elim (hne he)
        · exact hsnk.1 a hs
      · intro haC
        by_cases hs : Q.s a = x
        · exact Or.inr hs
        · refine Or.inl ⟨Or.inl ⟨haC, hs⟩, ?_⟩
          intro he
          exact hsnk.2 a he haC

theorem prove_claim_6 : claim_6 := by
  intro Q C S x hS
  rcases x with ⟨v0, l0⟩
  constructor
  · intro hsrc
    have hl0 : l0 = sliceHeight hS v0 := (sliceHeight_eq_iff hS v0 l0).mp hsrc.1
    subst hl0
    have hnoloop : ∀ a : Q.A, Q.s a = v0 → Q.e a ≠ v0 := by
      intro a hs he
      have h1 : (coverQuiver Q C).e (a, sliceHeight hS v0) ∈ S :=
        hsrc.2.2 (a, sliceHeight hS v0) (by simp [coverQuiver, hs])
      have h2 : (coverQuiver Q C).e (a, sliceHeight hS v0) = (v0, sliceHeight hS v0) := by
        simp only [coverQuiver, he, Prod.mk.injEq, true_and]
        exact (sliceHeight_eq_iff hS v0 _).mp (by simpa [coverQuiver, he] using h1)
      have h3 : (coverQuiver Q C).s (a, sliceHeight hS v0) ∉ S :=
        hsrc.2.1 (a, sliceHeight hS v0) h2
      exact h3 (by simp [coverQuiver, hs, sliceHeight_mem hS v0])
    have hmem_mut : ∀ u l, (u, l) ∈ sliceMutPlus (v0, sliceHeight hS v0) S ↔
        l = (by classical exact if u = v0 then sliceHeight hS v0 - 1 else sliceHeight hS u) := by
      intro u l
      simp only [sliceMutPlus, tauPowV, Set.mem_union, Set.mem_diff, Set.mem_singleton_iff,
        Prod.mk.injEq, sliceHeight_eq_iff hS]
      classical
      by_cases hu : u = v0
      · subst hu
        simp only [↓reduceIte, true_and]
        constructor
        · rintro (⟨h1, h2⟩ | h3)
          · exact False.elim (h2 h1)
          · linarith
        · intro hl
          right; linarith
      · simp [hu]
    have hmut_slice : IsSlice Q C (sliceMutPlus (v0, sliceHeight hS v0) S) := by
      have hS' : sliceMutPlus (v0, sliceHeight hS v0) S =
          {xl : Q.V × ℤ | xl.2 = (by classical exact if xl.1 = v0 then sliceHeight hS v0 - 1 else sliceHeight hS xl.1)} := by
        ext ⟨u, l⟩; exact hmem_mut u l
      rw [hS']
      refine slice_of_height (fun u => by classical exact if u = v0 then sliceHeight hS v0 - 1 else sliceHeight hS u) ?_
      intro a
      classical
      by_cases hs : Q.s a = v0
      · have he : Q.e a ≠ v0 := hnoloop a hs
        have hin : (coverQuiver Q C).e (a, sliceHeight hS v0) ∈ S :=
          hsrc.2.2 (a, sliceHeight hS v0) (by simp [coverQuiver, hs])
        have hhe : sliceHeight hS (Q.e a) = sliceHeight hS v0 - arrowGrade Q C a :=
          ((sliceHeight_eq_iff hS (Q.e a) _).mp (by simpa [coverQuiver] using hin)).symm
        simp only [hs, he, ↓reduceIte]
        right; linarith
      · by_cases he : Q.e a = v0
        · have hnot : (coverQuiver Q C).s (a, sliceHeight hS v0 + arrowGrade Q C a) ∉ S :=
            hsrc.2.1 (a, sliceHeight hS v0 + arrowGrade Q C a) (by simp [coverQuiver, he])
          have hne : sliceHeight hS v0 + arrowGrade Q C a ≠ sliceHeight hS (Q.s a) := by
            intro h'
            apply hnot
            simp [coverQuiver, h', sliceHeight_mem hS (Q.s a)]
          have hdiff := sliceHeight_arrow_diff hS a
          rw [he] at hdiff
          simp only [hs, he, ↓reduceIte]
          rcases hdiff with h0 | h1
          · exfalso; apply hne; linarith
          · left; linarith
        · simp only [hs, he, ↓reduceIte]
          exact sliceHeight_arrow_diff hS a
    refine ⟨hmut_slice, ?_, ?_⟩
    · refine ⟨Or.inr rfl, ?_, ?_⟩
      · rintro ⟨a, la⟩ hs
        simp only [coverQuiver, tauPowV, Prod.mk.injEq] at hs
        rcases hs with ⟨hsa, rfl⟩
        have he : Q.e a ≠ v0 := hnoloop a hsa
        have hin : (coverQuiver Q C).e (a, sliceHeight hS v0) ∈ S :=
          hsrc.2.2 (a, sliceHeight hS v0) (by simp [coverQuiver, hsa])
        have hhe : sliceHeight hS (Q.e a) = sliceHeight hS v0 - arrowGrade Q C a :=
          ((sliceHeight_eq_iff hS (Q.e a) _).mp (by simpa [coverQuiver] using hin)).symm
        intro hmem
        have hm := (hmem_mut (Q.e a) _).mp (by simpa [coverQuiver] using hmem)
        classical
        simp only [he, ↓reduceIte] at hm
        linarith
      · rintro ⟨a, la⟩ he
        simp only [coverQuiver, tauPowV, Prod.mk.injEq] at he
        rcases he with ⟨hea, hla⟩
        have hs : Q.s a ≠ v0 := fun h' => hnoloop a h' hea
        have hnot : (coverQuiver Q C).s (a, sliceHeight hS v0 + arrowGrade Q C a) ∉ S :=
          hsrc.2.1 (a, sliceHeight hS v0 + arrowGrade Q C a) (by simp [coverQuiver, hea])
        have hne : sliceHeight hS v0 + arrowGrade Q C a ≠ sliceHeight hS (Q.s a) := by
          intro h'
          apply hnot
          simp [coverQuiver, h', sliceHeight_mem hS (Q.s a)]
        have hdiff := sliceHeight_arrow_diff hS a
        rw [hea] at hdiff
        have h1 : sliceHeight hS v0 - sliceHeight hS (Q.s a) + arrowGrade Q C a = 1 := by
          rcases hdiff with h0 | h1
          · exfalso; apply hne; linarith
          · exact h1
        have hm := (hmem_mut (Q.s a) la).mpr (by classical simp only [hs, ↓reduceIte]; linarith)
        simpa [coverQuiver] using hm
    · ext ⟨u, l⟩
      simp only [sliceMutMinus, sliceMutPlus, tauPowV, Set.mem_union, Set.mem_diff,
        Set.mem_singleton_iff, Prod.mk.injEq, sliceHeight_eq_iff hS]
      by_cases hu : u = v0
      · subst hu
        constructor
        · rintro (⟨⟨h1, _⟩ | h3, h4⟩ | ⟨_, h5⟩)
          · exact h1
          · exact False.elim (h4 h3)
          · linarith
        · intro hl
          right
          exact ⟨rfl, by linarith⟩
      · simp [hu]
  · intro hsnk
    have hl0 : l0 = sliceHeight hS v0 := (sliceHeight_eq_iff hS v0 l0).mp hsnk.1
    subst hl0
    have hnoloop : ∀ a : Q.A, Q.s a = v0 → Q.e a ≠ v0 := by
      intro a hs he
      have h1 : (coverQuiver Q C).s (a, sliceHeight hS v0 + arrowGrade Q C a) ∈ S :=
        hsnk.2.2 (a, sliceHeight hS v0 + arrowGrade Q C a) (by simp [coverQuiver, he])
      have hga : arrowGrade Q C a = 0 := by
        have h2 := (sliceHeight_eq_iff hS v0 _).mp (by simpa [coverQuiver, hs] using h1)
        linarith
      have h3 : (coverQuiver Q C).e (a, sliceHeight hS v0) ∉ S :=
        hsnk.2.1 (a, sliceHeight hS v0) (by simp [coverQuiver, hs])
      exact h3 (by simp [coverQuiver, he, hga, sliceHeight_mem hS v0])
    have hmem_mut : ∀ u l, (u, l) ∈ sliceMutMinus (v0, sliceHeight hS v0) S ↔
        l = (by classical exact if u = v0 then sliceHeight hS v0 + 1 else sliceHeight hS u) := by
      intro u l
      simp only [sliceMutMinus, tauPowV, Set.mem_union, Set.mem_diff, Set.mem_singleton_iff,
        Prod.mk.injEq, sliceHeight_eq_iff hS]
      classical
      by_cases hu : u = v0
      · subst hu
        simp only [↓reduceIte, true_and]
        constructor
        · rintro (⟨h1, h2⟩ | h3)
          · exact False.elim (h2 h1)
          · linarith
        · intro hl
          right; linarith
      · simp [hu]
    have hmut_slice : IsSlice Q C (sliceMutMinus (v0, sliceHeight hS v0) S) := by
      have hS' : sliceMutMinus (v0, sliceHeight hS v0) S =
          {xl : Q.V × ℤ | xl.2 = (by classical exact if xl.1 = v0 then sliceHeight hS v0 + 1 else sliceHeight hS xl.1)} := by
        ext ⟨u, l⟩; exact hmem_mut u l
      rw [hS']
      refine slice_of_height (fun u => by classical exact if u = v0 then sliceHeight hS v0 + 1 else sliceHeight hS u) ?_
      intro a
      classical
      by_cases hs : Q.s a = v0
      · have he : Q.e a ≠ v0 := hnoloop a hs
        have hnot : (coverQuiver Q C).e (a, sliceHeight hS v0) ∉ S :=
          hsnk.2.1 (a, sliceHeight hS v0) (by simp [coverQuiver, hs])
        have hne : sliceHeight hS v0 - arrowGrade Q C a ≠ sliceHeight hS (Q.e a) := by
          intro h'
          apply hnot
          simp [coverQuiver, h', sliceHeight_mem hS (Q.e a)]
        have hdiff := sliceHeight_arrow_diff hS a
        rw [hs] at hdiff
        simp only [hs, he, ↓reduceIte]
        rcases hdiff with h0 | h1
        · exfalso; apply hne; linarith
        · left; linarith
      · by_cases he : Q.e a = v0
        · have hin : (coverQuiver Q C).s (a, sliceHeight hS v0 + arrowGrade Q C a) ∈ S :=
            hsnk.2.2 (a, sliceHeight hS v0 + arrowGrade Q C a) (by simp [coverQuiver, he])
          have hhs : sliceHeight hS (Q.s a) = sliceHeight hS v0 + arrowGrade Q C a :=
            ((sliceHeight_eq_iff hS (Q.s a) _).mp (by simpa [coverQuiver] using hin)).symm
          simp only [hs, he, ↓reduceIte]
          right; linarith
        · simp only [hs, he, ↓reduceIte]
          exact sliceHeight_arrow_diff hS a
    refine ⟨hmut_slice, ?_, ?_⟩
    · refine ⟨Or.inr rfl, ?_, ?_⟩
      · rintro ⟨a, la⟩ he
        simp only [coverQuiver, tauPowV, Prod.mk.injEq] at he
        rcases he with ⟨hea, hla⟩
        have hs : Q.s a ≠ v0 := fun h' => hnoloop a h' hea
        have hin : (coverQuiver Q C).s (a, sliceHeight hS v0 + arrowGrade Q C a) ∈ S :=
          hsnk.2.2 (a, sliceHeight hS v0 + arrowGrade Q C a) (by simp [coverQuiver, hea])
        have hhs : sliceHeight hS (Q.s a) = sliceHeight hS v0 + arrowGrade Q C a :=
          ((sliceHeight_eq_iff hS (Q.s a) _).mp (by simpa [coverQuiver] using hin)).symm
        intro hmem
        have hm := (hmem_mut (Q.s a) la).mp (by simpa [coverQuiver] using hmem)
        classical
        simp only [hs, ↓reduceIte] at hm
        linarith
      · rintro ⟨a, la⟩ hs
        simp only [coverQuiver, tauPowV, Prod.mk.injEq] at hs
        rcases hs with ⟨hsa, rfl⟩
        have he : Q.e a ≠ v0 := hnoloop a hsa
        have hnot : (coverQuiver Q C).e (a, sliceHeight hS v0) ∉ S :=
          hsnk.2.1 (a, sliceHeight hS v0) (by simp [coverQuiver, hsa])
        have hne : sliceHeight hS v0 - arrowGrade Q C a ≠ sliceHeight hS (Q.e a) := by
          intro h'
          apply hnot
          simp [coverQuiver, h', sliceHeight_mem hS (Q.e a)]
        have hdiff := sliceHeight_arrow_diff hS a
        rw [hsa] at hdiff
        have h1 : sliceHeight hS (Q.e a) - sliceHeight hS v0 + arrowGrade Q C a = 1 := by
          rcases hdiff with h0 | h1
          · exfalso; apply hne; linarith
          · exact h1
        have hm := (hmem_mut (Q.e a) ((sliceHeight hS v0 + 1) - arrowGrade Q C a)).mpr
          (by classical simp only [he, ↓reduceIte]; linarith)
        simpa [coverQuiver] using hm
    · ext ⟨u, l⟩
      simp only [sliceMutPlus, sliceMutMinus, tauPowV, Set.mem_union, Set.mem_diff,
        Set.mem_singleton_iff, Prod.mk.injEq, sliceHeight_eq_iff hS]
      by_cases hu : u = v0
      · subst hu
        constructor
        · rintro (⟨⟨h1, _⟩ | h3, h4⟩ | ⟨_, h5⟩)
          · exact h1
          · exact False.elim (h4 h3)
          · linarith
        · intro hl
          right
          exact ⟨rfl, by linarith⟩
      · simp [hu]

theorem prove_claim_7 : claim_7 := by
  intro Q C _ S x hS hx
  rcases x with ⟨v0, l0⟩
  have hl0 : l0 = sliceHeight hS v0 := (sliceHeight_eq_iff hS v0 l0).mp hx
  subst hl0
  have hcut_iff : ∀ a : Q.A, a ∈ cutOfSlice Q C S ↔
      sliceHeight hS (Q.e a) ≠ sliceHeight hS (Q.s a) - arrowGrade Q C a := by
    intro a
    simp only [cutOfSlice, Set.mem_setOf_eq]
    constructor
    · intro hne heq
      apply hne
      exact ⟨sliceHeight hS (Q.s a), sliceHeight_mem hS (Q.s a), by rw [← heq]; exact sliceHeight_mem hS (Q.e a)⟩
    · rintro hne ⟨l, h1, h2⟩
      have hl1 := (sliceHeight_eq_iff hS (Q.s a) l).mp h1
      have hl2 := (sliceHeight_eq_iff hS (Q.e a) _).mp h2
      subst hl1
      exact hne hl2.symm
  have hsrc_iff : IsSliceStrictSource Q C S (v0, sliceHeight hS v0) ↔
      IsStrictSource Q (cutOfSlice Q C S) v0 := by
    constructor
    · intro hsrc
      refine ⟨fun a ha => ?_, fun a ha => ?_⟩
      · rw [hcut_iff]
        intro heq
        have hnot := hsrc.2.1 (a, sliceHeight hS (Q.s a)) (by simp [coverQuiver, ha, ← heq])
        exact hnot (by simp [coverQuiver, sliceHeight_mem hS (Q.s a)])
      · rw [hcut_iff, not_not]
        have hin := hsrc.2.2 (a, sliceHeight hS v0) (by simp [coverQuiver, ha])
        rw [ha]
        exact ((sliceHeight_eq_iff hS (Q.e a) _).mp (by simpa [coverQuiver] using hin)).symm
    · intro hsrc
      refine ⟨hx, ?_, ?_⟩
      · rintro ⟨a, la⟩ he
        simp only [coverQuiver, Prod.mk.injEq] at he
        rcases he with ⟨hea, hla⟩
        have hmem := (hcut_iff a).mp (hsrc.1 a hea)
        intro hin
        have h1 := (sliceHeight_eq_iff hS (Q.s a) la).mp (by simpa [coverQuiver] using hin)
        apply hmem
        rw [hea, ← h1, ← hla]
      · rintro ⟨a, la⟩ hs
        simp only [coverQuiver, Prod.mk.injEq] at hs
        rcases hs with ⟨hsa, rfl⟩
        have hnot := (hcut_iff a).not.mp (hsrc.2 a hsa)
        push_neg at hnot
        rw [hsa] at hnot
        simp only [coverQuiver, ← hnot, sliceHeight_mem hS (Q.e a)]
  have hsnk_iff : IsSliceStrictSink Q C S (v0, sliceHeight hS v0) ↔
      IsStrictSink Q (cutOfSlice Q C S) v0 := by
    constructor
    · intro hsnk
      refine ⟨fun a ha => ?_, fun a ha => ?_⟩
      · rw [hcut_iff]
        intro heq
        have hnot := hsnk.2.1 (a, sliceHeight hS v0) (by simp [coverQuiver, ha])
        apply hnot
        rw [ha] at heq
        simp only [coverQuiver, ← heq, sliceHeight_mem hS (Q.e a)]
      · rw [hcut_iff, not_not]
        have hin := hsnk.2.2 (a, sliceHeight hS v0 + arrowGrade Q C a) (by simp [coverQuiver, ha])
        have hhs := (sliceHeight_eq_iff hS (Q.s a) _).mp (by simpa [coverQuiver] using hin)
        rw [ha]; linarith
    · intro hsnk
      refine ⟨hx, ?_, ?_⟩
      · rintro ⟨a, la⟩ hs
        simp only [coverQuiver, Prod.mk.injEq] at hs
        rcases hs with ⟨hsa, rfl⟩
        have hmem := (hcut_iff a).mp (hsnk.1 a hsa)
        intro hin
        have h1 := (sliceHeight_eq_iff hS (Q.e a) _).mp (by simpa [coverQuiver] using hin)
        apply hmem
        rw [hsa, h1]
      · rintro ⟨a, la⟩ he
        simp only [coverQuiver, Prod.mk.injEq] at he
        rcases he with ⟨hea, hla⟩
        have hnot := (hcut_iff a).not.mp (hsnk.2 a hea)
        push_neg at hnot
        rw [hea] at hnot
        have hla' : la = sliceHeight hS (Q.s a) := by linarith
        simp only [coverQuiver, hla', sliceHeight_mem hS (Q.s a)]
  refine ⟨⟨hsrc_iff, hsnk_iff⟩, ?_, ?_⟩
  · intro hsrc
    simp only [piHom]
    have hmutS := ((prove_claim_6 Q C S (v0, sliceHeight hS v0) hS).1 hsrc).1
    have hmut_mem : ∀ u, sliceHeight hmutS u =
        (by classical exact if u = v0 then sliceHeight hS v0 - 1 else sliceHeight hS u) := by
      intro u
      have h1 : (u, by classical exact if u = v0 then sliceHeight hS v0 - 1 else sliceHeight hS u) ∈
          sliceMutPlus (v0, sliceHeight hS v0) S := by
        simp only [sliceMutPlus, tauPowV, Set.mem_union, Set.mem_diff, Set.mem_singleton_iff,
          Prod.mk.injEq]
        classical
        by_cases hu : u = v0
        · subst hu; right; simp only [↓reduceIte, true_and]; ring
        · left; simp [hu, sliceHeight_mem hS u]
      exact ((sliceHeight_eq_iff hmutS u _).mp h1).symm
    have hsrcQ := hsrc_iff.mp hsrc
    have hnoloop : ∀ a : Q.A, Q.s a = v0 → Q.e a ≠ v0 := fun a hs he => hsrcQ.2 a hs (hsrcQ.1 a he)
    ext a
    have hgrade_eq : arrowGrade Q (cutMutPlus Q v0 (cutOfSlice Q C S)) a =
        arrowGrade Q (cutOfSlice Q C (sliceMutPlus (v0, sliceHeight hS v0) S)) a := by
      rw [arrowGrade_cutOfSlice hmutS a, hmut_mem (Q.e a), hmut_mem (Q.s a)]
      have horig := arrowGrade_cutOfSlice hS a
      by_cases hs : Q.s a = v0
      · have he : Q.e a ≠ v0 := hnoloop a hs
        have hna : a ∉ cutOfSlice Q C S := hsrcQ.2 a hs
        have hma : a ∈ cutMutPlus Q v0 (cutOfSlice Q C S) := Or.inr hs
        unfold arrowGrade at horig ⊢
        classical
        simp only [hna, ↓reduceIte, hma, hs, he] at horig ⊢
        linarith
      · by_cases he : Q.e a = v0
        · have ha : a ∈ cutOfSlice Q C S := hsrcQ.1 a he
          have hma : a ∉ cutMutPlus Q v0 (cutOfSlice Q C S) := by
            rintro (⟨_, hne⟩ | hs'); exact hne he; exact hs hs'
          unfold arrowGrade at horig ⊢
          classical
          simp only [ha, ↓reduceIte, hma, hs, he] at horig ⊢
          linarith
        · have hiff : a ∈ cutMutPlus Q v0 (cutOfSlice Q C S) ↔ a ∈ cutOfSlice Q C S := by
            simp [cutMutPlus, hs, he]
          unfold arrowGrade at horig ⊢
          classical
          simp only [hiff, hs, he, ↓reduceIte] at horig ⊢
          exact horig
    unfold arrowGrade at hgrade_eq
    classical
    split_ifs at hgrade_eq with h1 h2 <;> simp_all
  · intro hsnk
    simp only [piHom]
    have hmutS := ((prove_claim_6 Q C S (v0, sliceHeight hS v0) hS).2 hsnk).1
    have hmut_mem : ∀ u, sliceHeight hmutS u =
        (by classical exact if u = v0 then sliceHeight hS v0 + 1 else sliceHeight hS u) := by
      intro u
      have h1 : (u, by classical exact if u = v0 then sliceHeight hS v0 + 1 else sliceHeight hS u) ∈
          sliceMutMinus (v0, sliceHeight hS v0) S := by
        simp only [sliceMutMinus, tauPowV, Set.mem_union, Set.mem_diff, Set.mem_singleton_iff,
          Prod.mk.injEq]
        classical
        by_cases hu : u = v0
        · subst hu; right; simp only [↓reduceIte, true_and]
        · left; simp [hu, sliceHeight_mem hS u]
      exact ((sliceHeight_eq_iff hmutS u _).mp h1).symm
    have hsnkQ := hsnk_iff.mp hsnk
    have hnoloop : ∀ a : Q.A, Q.s a = v0 → Q.e a ≠ v0 := fun a hs he => hsnkQ.2 a he (hsnkQ.1 a hs)
    ext a
    have hgrade_eq : arrowGrade Q (cutMutMinus Q v0 (cutOfSlice Q C S)) a =
        arrowGrade Q (cutOfSlice Q C (sliceMutMinus (v0, sliceHeight hS v0) S)) a := by
      rw [arrowGrade_cutOfSlice hmutS a, hmut_mem (Q.e a), hmut_mem (Q.s a)]
      have horig := arrowGrade_cutOfSlice hS a
      by_cases hs : Q.s a = v0
      · have he : Q.e a ≠ v0 := hnoloop a hs
        have ha : a ∈ cutOfSlice Q C S := hsnkQ.1 a hs
        have hma : a ∉ cutMutMinus Q v0 (cutOfSlice Q C S) := by
          rintro (⟨_, hns⟩ | he'); exact hns hs; exact he he'
        unfold arrowGrade at horig ⊢
        classical
        simp only [ha, ↓reduceIte, hma, hs, he] at horig ⊢
        linarith
      · by_cases he : Q.e a = v0
        · have hna : a ∉ cutOfSlice Q C S := hsnkQ.2 a he
          have hma : a ∈ cutMutMinus Q v0 (cutOfSlice Q C S) := Or.inr he
          unfold arrowGrade at horig ⊢
          classical
          simp only [hna, ↓reduceIte, hma, hs, he] at horig ⊢
          linarith
        · have hiff : a ∈ cutMutMinus Q v0 (cutOfSlice Q C S) ↔ a ∈ cutOfSlice Q C S := by
            simp [cutMutMinus, hs, he]
          unfold arrowGrade at horig ⊢
          classical
          simp only [hiff, hs, he, ↓reduceIte] at horig ⊢
          exact horig
    unfold arrowGrade at hgrade_eq
    classical
    split_ifs at hgrade_eq with h1 h2 <;> simp_all

-- Refutation of Proposition 6.16 via the Kronecker quiver (2 vertices, 2 parallel arrows, C = {b})
theorem refute_claim_8 : ¬ claim_8 := by
  intro h
  let Q : QuiverData := {
    V := Fin 2
    A := Fin 2
    s := fun _ => (0 : Fin 2)
    e := fun _ => (1 : Fin 2)
  }
  let C : Set Q.A := {(1 : Fin 2)}
  have hQ := h Q C
  have hab' : HasEnoughCompatibles Q C ↔ IsAcyclic (truncatedQuiver Q C) :=
    hQ.1.1.trans (hQ.1.2.1.trans hQ.1.2.2.1)
  have hacyc : IsAcyclic (truncatedQuiver Q C) := by
    intro x p hne hp
    cases p with
    | nil => exact hne rfl
    | cons a rest =>
      rcases hp with ⟨hs, hrest⟩
      have hx0 : x = (0 : Fin 2) := hs.symm
      subst hx0
      cases rest with
      | nil =>
        have h10 : (1 : Fin 2) = (0 : Fin 2) := hrest
        exact absurd h10 (by decide)
      | cons a' rest' =>
        have h01 : (0 : Fin 2) = (1 : Fin 2) := hrest.1
        exact absurd h01 (by decide)
  have henough : HasEnoughCompatibles Q C := hab'.mpr hacyc
  obtain ⟨C', hcomp, ha0⟩ := henough (0 : Fin 2)
  have hcyc : IsWalk Q (0 : Fin 2) (0 : Fin 2) [((1 : Fin 2), true), ((0 : Fin 2), false)] := by
    simp [IsWalk, stepStart, stepEnd, Q]
  have hgrade := hcomp (0 : Fin 2) [((1 : Fin 2), true), ((0 : Fin 2), false)] hcyc
  simp only [walkGrade, List.map_cons, List.map_nil, ↓reduceIte, Bool.false_eq_true, List.sum_cons,
    List.sum_nil, add_zero] at hgrade
  have hg1C : arrowGrade Q C (1 : Fin 2) = 1 := by
    unfold arrowGrade; classical simp [C]
  have hg0C : arrowGrade Q C (0 : Fin 2) = 0 := by
    unfold arrowGrade; classical simp [C]
  have hg0C' : arrowGrade Q C' (0 : Fin 2) = 1 := by
    unfold arrowGrade; classical simp [ha0]
  have hg1C' : arrowGrade Q C' (1 : Fin 2) = 0 ∨ arrowGrade Q C' (1 : Fin 2) = 1 :=
    arrowGrade_bounds Q C' (1 : Fin 2)
  rw [hg1C, hg0C, hg0C'] at hgrade
  rcases hg1C' with h0 | h1 <;> linarith

-- Proof of Lemma 6.17 (with cycles of length >= 2 in SufficientlyCyclic)
private theorem isDPath_append {Q : QuiverData} {x y z : Q.V} {p₁ p₂ : List Q.A}
    (h₁ : IsDPath Q x y p₁) (h₂ : IsDPath Q y z p₂) : IsDPath Q x z (p₁ ++ p₂) := by
  induction p₁ generalizing x with
  | nil => cases h₁; exact h₂
  | cons a rest ih => exact ⟨h₁.1, ih h₁.2⟩

private theorem isDPath_split_cons {Q : QuiverData} {x z : Q.V} {p₁ p₂ : List Q.A} {a : Q.A}
    (h : IsDPath Q x z (p₁ ++ a :: p₂)) :
    IsDPath Q x (Q.s a) p₁ ∧ IsDPath Q (Q.e a) z p₂ := by
  induction p₁ generalizing x with
  | nil =>
    exact ⟨h.1.symm, h.2⟩
  | cons b rest ih =>
    obtain ⟨h1, h2⟩ := ih h.2
    exact ⟨⟨h.1, h1⟩, h2⟩

private theorem isDPath_last_end {Q : QuiverData} {x y : Q.V} {r : List Q.A} {b : Q.A}
    (h : IsDPath Q x y (r ++ [b])) : Q.e b = y := by
  induction r generalizing x with
  | nil => exact h.2
  | cons a rest ih => exact ih h.2

private theorem pathGrade_append (Q : QuiverData) (C : Set Q.A) (p₁ p₂ : List Q.A) :
    pathGrade Q C (p₁ ++ p₂) = pathGrade Q C p₁ + pathGrade Q C p₂ := by
  unfold pathGrade
  classical
  simp

private theorem pathGrade_cons (Q : QuiverData) (C : Set Q.A) (a : Q.A) (p : List Q.A) :
    pathGrade Q C (a :: p) = (by classical exact if a ∈ C then 1 else 0) + pathGrade Q C p := by
  unfold pathGrade
  classical
  simp

theorem prove_claim_9 : claim_9 := by
  intro Q C hsc x
  constructor
  · intro hsrc
    refine ⟨hsrc, fun a hsa haC => ?_⟩
    obtain ⟨y, p, hlen, hp, ha_mem, hgrade⟩ := hsc a
    obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem ha_mem
    obtain ⟨hp₁, hp₂⟩ := isDPath_split_cons hp
    have hr_path : IsDPath Q (Q.e a) x (p₂ ++ p₁) := by
      rw [← hsa]
      exact isDPath_append hp₂ hp₁
    have hr_ne : p₂ ++ p₁ ≠ [] := by
      intro hnil
      have hlen0 : (p₂ ++ p₁).length = 0 := by simp [hnil]
      simp only [List.length_append, List.length_cons] at hlen hlen0
      omega
    rcases List.eq_nil_or_concat (p₂ ++ p₁) with hnil | ⟨r', b, hr_eq⟩
    · exact hr_ne hnil
    · rw [List.concat_eq_append] at hr_eq
      rw [hr_eq] at hr_path
      have hb_end : Q.e b = x := isDPath_last_end hr_path
      have hbC : b ∈ C := hsrc b hb_end
      have hsum : pathGrade Q C (p₁ ++ a :: p₂) =
          (by classical exact if a ∈ C then 1 else 0) + pathGrade Q C (p₂ ++ p₁) := by
        rw [pathGrade_append, pathGrade_cons, pathGrade_append]
        omega
      rw [hsum, hr_eq, pathGrade_append, pathGrade_cons] at hgrade
      have ha1 : (by classical exact if a ∈ C then 1 else 0) = 1 := by classical simp [haC]
      have hb1 : (by classical exact if b ∈ C then 1 else 0) = 1 := by classical simp [hbC]
      rw [ha1, hb1] at hgrade
      omega
  · intro hsnk
    refine ⟨hsnk, fun a hea haC => ?_⟩
    obtain ⟨y, p, hlen, hp, ha_mem, hgrade⟩ := hsc a
    obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem ha_mem
    obtain ⟨hp₁, hp₂⟩ := isDPath_split_cons hp
    have hr_path : IsDPath Q x (Q.s a) (p₂ ++ p₁) := by
      rw [← hea]
      exact isDPath_append hp₂ hp₁
    cases hr_eq : p₂ ++ p₁ with
    | nil =>
      have hlen0 : (p₂ ++ p₁).length = 0 := by simp [hr_eq]
      simp only [List.length_append, List.length_cons] at hlen hlen0
      omega
    | cons b r' =>
      rw [hr_eq] at hr_path
      have hb_start : Q.s b = x := hr_path.1
      have hbC : b ∈ C := hsnk b hb_start
      have hsum : pathGrade Q C (p₁ ++ a :: p₂) =
          (by classical exact if a ∈ C then 1 else 0) + pathGrade Q C (p₂ ++ p₁) := by
        rw [pathGrade_append, pathGrade_cons, pathGrade_append]
        omega
      rw [hsum, hr_eq, pathGrade_cons] at hgrade
      have ha1 : (by classical exact if a ∈ C then 1 else 0) = 1 := by classical simp [haC]
      have hb1 : (by classical exact if b ∈ C then 1 else 0) = 1 := by classical simp [hbC]
      rw [ha1, hb1] at hgrade
      omega

-- Refutation of Theorem 6.18 via the loop-free connected infinite bidirectional chain on Z
theorem refute_claim_10 : ¬ claim_10 := by
  intro h
  let Q : QuiverData := {
    V := ℤ
    A := ℤ × Bool
    s := fun ar => if ar.2 then ar.1 else ar.1 + 1
    e := fun ar => if ar.2 then ar.1 + 1 else ar.1
  }
  let C : Set Q.A := {ar | ar.2 = false}
  have henough : HasEnoughCompatibles Q C := by
    rintro ⟨n0, dir⟩
    cases dir with
    | false =>
      exact ⟨C, fun _ _ _ => rfl, rfl⟩
    | true =>
      let C' : Set Q.A := (C \ {(n0, false)}) ∪ {(n0, true)}
      let hf : ℤ → ℤ := fun m => if m ≤ n0 then 0 else 1
      have harr : ∀ a : Q.A, arrowGrade Q C' a = hf (Q.e a) - hf (Q.s a) + arrowGrade Q C a := by
        rintro ⟨n, d⟩
        cases d with
        | true =>
          change arrowGrade Q C' (n, true) = hf (n + 1) - hf n + arrowGrade Q C (n, true)
          have hC0 : arrowGrade Q C (n, true) = 0 := by
            unfold arrowGrade; classical rw [if_neg]; simp [C]
          rw [hC0]
          by_cases hne : n = n0
          · subst hne
            have hC'1 : arrowGrade Q C' (n, true) = 1 := by
              unfold arrowGrade; classical rw [if_pos]; exact Or.inr rfl
            have h1 : hf n = 0 := by dsimp [hf]; split_ifs <;> omega
            have h2 : hf (n + 1) = 1 := by dsimp [hf]; split_ifs <;> omega
            rw [hC'1, h1, h2]; ring
          · have hC'0 : arrowGrade Q C' (n, true) = 0 := by
              unfold arrowGrade; classical rw [if_neg]
              rintro (⟨hmem, _⟩ | hmem)
              · exact absurd hmem (by simp [C])
              · exact hne (congrArg Prod.fst (Set.mem_singleton_iff.mp hmem))
            rw [hC'0]
            by_cases hlt : n < n0
            · have h1 : hf n = 0 := by dsimp [hf]; split_ifs <;> omega
              have h2 : hf (n + 1) = 0 := by dsimp [hf]; split_ifs <;> omega
              rw [h1, h2]; ring
            · have h1 : hf n = 1 := by dsimp [hf]; split_ifs <;> omega
              have h2 : hf (n + 1) = 1 := by dsimp [hf]; split_ifs <;> omega
              rw [h1, h2]; ring
        | false =>
          change arrowGrade Q C' (n, false) = hf n - hf (n + 1) + arrowGrade Q C (n, false)
          have hC1 : arrowGrade Q C (n, false) = 1 := by
            unfold arrowGrade; classical rw [if_pos]; rfl
          rw [hC1]
          by_cases hne : n = n0
          · subst hne
            have hC'0 : arrowGrade Q C' (n, false) = 0 := by
              unfold arrowGrade; classical rw [if_neg]
              rintro (⟨_, hnot⟩ | hmem)
              · exact hnot rfl
              · exact Bool.noConfusion (congrArg Prod.snd (Set.mem_singleton_iff.mp hmem))
            have h1 : hf n = 0 := by dsimp [hf]; split_ifs <;> omega
            have h2 : hf (n + 1) = 1 := by dsimp [hf]; split_ifs <;> omega
            rw [hC'0, h1, h2]; ring
          · have hC'1 : arrowGrade Q C' (n, false) = 1 := by
              unfold arrowGrade; classical rw [if_pos]
              refine Or.inl ⟨rfl, fun hmem => hne (congrArg Prod.fst (Set.mem_singleton_iff.mp hmem))⟩
            rw [hC'1]
            by_cases hlt : n < n0
            · have h1 : hf n = 0 := by dsimp [hf]; split_ifs <;> omega
              have h2 : hf (n + 1) = 0 := by dsimp [hf]; split_ifs <;> omega
              rw [h1, h2]; ring
            · have h1 : hf n = 1 := by dsimp [hf]; split_ifs <;> omega
              have h2 : hf (n + 1) = 1 := by dsimp [hf]; split_ifs <;> omega
              rw [h1, h2]; ring
      refine ⟨C', fun x w hw => ?_, Or.inr rfl⟩
      have hcb := walkGrade_coboundary Q C C' hf harr w hw
      linarith
  have hsc : SufficientlyCyclic Q C := by
    rintro ⟨n, dir⟩
    refine ⟨n, [(n, true), (n, false)], by simp, ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
    · cases dir <;> simp
    · unfold pathGrade
      classical
      simp [C]
  let C2 : Set Q.A := {ar | ar.2 = true}
  have hC2_compat : Compatible Q C2 C := by
    have harr : ∀ a : Q.A, arrowGrade Q C2 a = (Q.e a) - (Q.s a) + arrowGrade Q C a := by
      rintro ⟨n, d⟩
      cases d with
      | true =>
        change arrowGrade Q C2 (n, true) = (n + 1) - n + arrowGrade Q C (n, true)
        have h1 : arrowGrade Q C2 (n, true) = 1 := by unfold arrowGrade; classical simp [C2]
        have h0 : arrowGrade Q C (n, true) = 0 := by unfold arrowGrade; classical simp [C]
        rw [h1, h0]; ring
      | false =>
        change arrowGrade Q C2 (n, false) = n - (n + 1) + arrowGrade Q C (n, false)
        have h0 : arrowGrade Q C2 (n, false) = 0 := by unfold arrowGrade; classical simp [C2]
        have h1 : arrowGrade Q C (n, false) = 1 := by unfold arrowGrade; classical simp [C]
        rw [h0, h1]; ring
    intro x w hw
    have hcb := walkGrade_coboundary Q C C2 id harr w hw
    linarith
  have hreach := (h Q C henough hsc).1 C C2 (fun _ _ _ => rfl) hC2_compat
  have hno_step : ∀ C' : Set Q.A, ¬ CutMutStep Q C C' := by
    rintro C' (⟨x, hsrc, _⟩ | ⟨x, hsnk, _⟩)
    · have hmem : (x - 1, true) ∈ C := hsrc.1 (x - 1, true) (by change (x - 1) + 1 = x; ring)
      exact Bool.noConfusion hmem
    · have hmem : (x, true) ∈ C := hsnk.1 (x, true) rfl
      exact Bool.noConfusion hmem
  have hstay : ∀ T, Relation.ReflTransGen (CutMutStep Q) C T → T = C := by
    intro T hr
    induction hr with
    | refl => rfl
    | tail _ hst ih =>
      subst ih
      exact False.elim (hno_step _ hst)
  have hEq : C2 = C := hstay C2 hreach
  have hmem : ((0 : ℤ), true) ∈ C := hEq ▸ (rfl : ((0 : ℤ), true) ∈ C2)
  exact Bool.noConfusion hmem

end Audit.A3262

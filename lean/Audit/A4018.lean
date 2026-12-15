import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4018

open Finset

abbrev Bits (X : Type*) := X → Bool
abbrev BooleanFn (X : Type*) := Bits X → Bool

def flipBits {X : Type*} [DecidableEq X] (w : Bits X) (B : Finset X) : Bits X :=
  fun x => if x ∈ B then !(w x) else w x

def sensitive {X : Type*} [DecidableEq X] (f : BooleanFn X) (w : Bits X) (B : Finset X) : Prop :=
  f (flipBits w B) ≠ f w

def singles {X : Type*} [Fintype X] [DecidableEq X] (f : BooleanFn X) (w : Bits X) : Finset X :=
  univ.filter fun i => f (flipBits w {i}) ≠ f w

def sMax {X : Type*} [Fintype X] [DecidableEq X] (f : BooleanFn X) : ℕ :=
  univ.sup fun w => (singles f w).card

def packing {X : Type*} [DecidableEq X] (f : BooleanFn X) (w : Bits X)
    (D : Finset (Finset X)) : Prop :=
  (∀ B ∈ D, sensitive f w B) ∧ (D : Set (Finset X)).PairwiseDisjoint id

noncomputable def bAt {X : Type*} [Fintype X] [DecidableEq X] (f : BooleanFn X) (w : Bits X) :
    ℕ := by
  classical
  exact univ.sup fun D => if packing f w D then D.card else 0

noncomputable def bMax {X : Type*} [Fintype X] [DecidableEq X] (f : BooleanFn X) : ℕ :=
  univ.sup (bAt f)

theorem mem_singles {X : Type*} [Fintype X] [DecidableEq X] {f : BooleanFn X} {w : Bits X}
    {i : X} : i ∈ singles f w ↔ sensitive f w {i} := by
  simp [singles, sensitive]

theorem sLe {X : Type*} [Fintype X] [DecidableEq X] {f : BooleanFn X} {s : ℕ} :
    sMax f ≤ s ↔ ∀ w, (singles f w).card ≤ s := by
  simp [sMax, Finset.sup_le_iff]

theorem bAtLe {X : Type*} [Fintype X] [DecidableEq X] {f : BooleanFn X} {w : Bits X} {s : ℕ} :
    bAt f w ≤ s ↔ ∀ D, packing f w D → D.card ≤ s := by
  classical
  simp only [bAt, Finset.sup_le_iff, mem_univ, forall_const]
  apply forall_congr'
  intro D
  by_cases h : packing f w D <;> simp [h]

theorem bLe {X : Type*} [Fintype X] [DecidableEq X] {f : BooleanFn X} {s : ℕ} :
    bMax f ≤ s ↔ ∀ w D, packing f w D → D.card ≤ s := by
  simp [bMax, Finset.sup_le_iff, bAtLe]

theorem sAtBound {X : Type*} [Fintype X] [DecidableEq X] (f : BooleanFn X) (w : Bits X) :
    (singles f w).card ≤ sMax f := sLe.mp le_rfl w

theorem bAtBound {X : Type*} [Fintype X] [DecidableEq X] (f : BooleanFn X) (w : Bits X) :
    bAt f w ≤ bMax f := by
  apply bAtLe.mpr
  exact bLe.mp le_rfl w

theorem attainB {X : Type*} [Fintype X] [DecidableEq X] (f : BooleanFn X) :
    ∃ w D, packing f w D ∧ D.card = bMax f := by
  classical
  obtain ⟨w,_,hw⟩ := exists_mem_eq_sup univ univ_nonempty (bAt f)
  change bMax f = bAt f w at hw
  obtain ⟨D,_,hD⟩ := exists_mem_eq_sup univ univ_nonempty
    (fun D => if packing f w D then D.card else 0)
  refine ⟨w, ?_⟩
  rw [hw, bAt, hD]
  split
  · next h => exact ⟨D,h,rfl⟩
  · exact ⟨∅, by simp [packing],rfl⟩

theorem flip_same {X : Type*} [DecidableEq X] (w : Bits X) (B : Finset X) (x : X)
    (h : x ∉ B) : flipBits w B x = w x := ite_eq_right h

theorem flip_member {X : Type*} [DecidableEq X] (w : Bits X) (B : Finset X) (x : X)
    (h : x ∈ B) : flipBits w B x ≠ w x := by
  simp [flipBits, h]

theorem block_pos {X : Type*} [DecidableEq X] {f : BooleanFn X} {w : Bits X} {B : Finset X}
    (h : sensitive f w B) : 0 < B.card := by
  apply card_pos.mpr
  by_contra hn
  rw [not_nonempty_iff_eq_empty.mp hn] at h
  exact h (congrArg f (by funext x; simp [flipBits]))

theorem pack_count {X : Type*} [Fintype X] [DecidableEq X] {f : BooleanFn X} {w : Bits X}
    {D : Finset (Finset X)} (h : packing f w D) :
    2 * D.card ≤ (singles f w).card + Fintype.card X := by
  let T := D.filter (fun B => B.card = 1)
  have hT : T ⊆ (singles f w).image (fun x => {x}) := by
    intro B hB
    obtain ⟨hb,hc⟩ := mem_filter.mp hB
    obtain ⟨x,rfl⟩ := card_eq_one.mp hc
    exact mem_image.mpr ⟨x,mem_singles.mpr (h.1 _ hb),rfl⟩
  have h₁ : T.card ≤ (singles f w).card := (card_le_card hT).trans card_image_le
  have h₂ : ∑ B ∈ D, B.card ≤ Fintype.card X := by
    simpa only [card_biUnion h.2, id] using card_le_univ (D.biUnion id)
  have hv : 2 * D.card ≤ T.card + ∑ B ∈ D, B.card := by
    have h₃ : T.card = ∑ B ∈ D, if B.card = 1 then (1 : ℕ) else 0 := by
      rw [← sum_filter]
      simp [T]
    have h₄ : 2 * D.card = ∑ _B ∈ D, (2 : ℕ) := by simp [mul_comm]
    rw [h₃, h₄, ← sum_add_distrib]
    apply sum_le_sum
    intro B hb
    have hp := block_pos (h.1 _ hb)
    split <;> omega
  omega

abbrev Grid (m : ℕ) := Fin m × Fin m
abbrev Target (m : ℕ) := Fin ((m + 1) / 2)

/-- The last fibre has size one when m is odd. -/
def slot {m : ℕ} (j : Fin m) : Target m := ⟨j.val / 2, by omega⟩

def headBit {m : ℕ} (p : Target m) : Fin m := ⟨2 * p.val, by omega⟩

theorem slot_head {m : ℕ} (p : Target m) : slot (headBit p) = p := by
  apply Fin.ext
  simp only [slot, headBit]
  omega

def fits {m : ℕ} (w : Bits (Grid m)) (r : Fin m) (p : Target m) : Prop :=
  ∀ j, w (r,j) = true ↔ slot j = p

def goodRow {m : ℕ} (w : Bits (Grid m)) (r : Fin m) : Prop := ∃ p, fits w r p

noncomputable def anyRow (m : ℕ) : BooleanFn (Grid m) := by
  classical
  exact fun w => decide (∃ r, goodRow w r)

noncomputable def allRows (m : ℕ) : BooleanFn (Grid m) := by
  classical
  exact fun w => decide (∀ r, goodRow w r)

theorem any_true {m : ℕ} (w : Bits (Grid m)) : anyRow m w = true ↔ ∃ r, goodRow w r := by
  simp [anyRow]

theorem all_true {m : ℕ} (w : Bits (Grid m)) : allRows m w = true ↔ ∀ r, goodRow w r := by
  simp [allRows]

theorem fits_eq {m : ℕ} {u v : Bits (Grid m)} {r : Fin m} {p : Target m}
    (hu : fits u r p) (hv : fits v r p) (j : Fin m) : u (r,j) = v (r,j) := by
  exact Bool.eq_iff_iff.mpr ((hu j).trans (hv j).symm)

theorem fits_diff {m : ℕ} {u v : Bits (Grid m)} {r : Fin m} {p q : Target m}
    (hu : fits u r p) (hv : fits v r q) (hpq : p ≠ q) (j : Fin m)
    (hj : slot j = p ∨ slot j = q) : u (r,j) ≠ v (r,j) := by
  intro h
  have ht := hu j
  rw [h, hv j] at ht
  rcases hj with h'|h'
  · exact hpq (h'.symm.trans (ht.mpr h'))
  · exact hpq ((ht.mp h').symm.trans h')

theorem outside_pair {m : ℕ} {p q : Target m} (hpq : p ≠ q) (a b : Fin m) :
    ∃ j : Fin m, (slot j = p ∨ slot j = q) ∧ j ≠ a ∧ j ≠ b := by
  have help (x y : Target m) (h : x.val < y.val) :
      ∃ j : Fin m, (slot j = x ∨ slot j = y) ∧ j ≠ a ∧ j ≠ b := by
    let z : Fin m := ⟨2*x.val + 1, by omega⟩
    have hz : slot z = x := Fin.ext (by simp only [slot,z]; omega)
    by_cases ha : headBit x ≠ a ∧ headBit x ≠ b
    · exact ⟨_, Or.inl (slot_head x), ha⟩
    by_cases hb : headBit y ≠ a ∧ headBit y ≠ b
    · exact ⟨_, Or.inr (slot_head y), hb⟩
    refine ⟨z, Or.inl hz, ?_⟩
    simp only [headBit, z, ne_eq, Fin.ext_iff] at ha hb ⊢
    omega
  rcases lt_or_gt_of_ne hpq with h|h
  · exact help p q h
  · obtain ⟨j,hj,ht⟩ := help q p h
    exact ⟨j,hj.symm,ht⟩

theorem noHit {m : ℕ} (w : Bits (Grid m)) (B : Finset (Grid m)) (r : Fin m)
    (h : ∀ j, (r,j) ∉ B) : goodRow (flipBits w B) r ↔ goodRow w r := by
  simp only [goodRow, fits, flip_same w B _ (h _)]

theorem mustChange {m : ℕ} {w : Bits (Grid m)} {B : Finset (Grid m)}
    (hs : sensitive (anyRow m) w B) (r : Fin m) (hr : goodRow w r) :
    ∃ j, (r,j) ∈ B := by
  by_contra! h
  have ht := (noHit w B r h).mpr hr
  exact hs (((any_true _).mpr ⟨r,ht⟩).trans ((any_true _).mpr ⟨r,hr⟩).symm)

theorem becomes {m : ℕ} {w : Bits (Grid m)} {B : Finset (Grid m)}
    (hw : anyRow m w = false) (hs : sensitive (anyRow m) w B) :
    ∃ r p, fits (flipBits w B) r p := by
  apply (any_true _).mp
  unfold sensitive at hs
  rw [hw] at hs
  exact Bool.eq_true_of_not_eq_false hs

theorem newRow {m : ℕ} {w : Bits (Grid m)} (hw : anyRow m w = false)
    {r j : Fin m} (h : (r,j) ∈ singles (anyRow m) w) :
    goodRow (flipBits w {(r,j)}) r := by
  obtain ⟨a,p,hp⟩ := becomes hw (mem_singles.mp h)
  by_cases ha : a = r
  · subst a
    exact ⟨p,hp⟩
  have he := (noHit w {(r,j)} a (by intro b; simp [ha])).mp ⟨p,hp⟩
  have := (any_true _).mpr ⟨a,he⟩
  simp [hw] at this

theorem oneChoice {m : ℕ} {w : Bits (Grid m)} (hw : anyRow m w = false)
    {r a b : Fin m} (ha : (r,a) ∈ singles (anyRow m) w)
    (hb : (r,b) ∈ singles (anyRow m) w) : a = b := by
  obtain ⟨p,hp⟩ := newRow hw ha
  obtain ⟨q,hq⟩ := newRow hw hb
  by_cases he : p = q
  · subst q
    by_contra hn
    have ht := fits_eq hp hq a
    rw [flip_same _ {(r,b)} _ (by simp [hn])] at ht
    exact flip_member _ _ _ (mem_singleton_self _) ht
  obtain ⟨j,hj,hja,hjb⟩ := outside_pair he a b
  have ht := fits_diff hp hq he j hj
  simp [flipBits,hja,hjb] at ht

theorem sensitive_bound (m : ℕ) (w : Bits (Grid m)) :
    (singles (anyRow m) w).card ≤ m := by
  let D := singles (anyRow m) w
  have hi (g : Grid m → Fin m) (hg : Set.InjOn g (D : Set (Grid m))) : D.card ≤ m := by
    simpa only [card_univ,Fintype.card_fin] using
      (card_le_card_of_injOn (t := univ) g (fun _ _ => mem_univ _) hg)
  cases hw : anyRow m w with
  | false =>
    apply hi Prod.fst
    rintro ⟨r,a⟩ ha ⟨s,b⟩ hb he
    change r = s at he
    subst s
    rw [oneChoice hw ha hb]
  | true =>
    obtain ⟨r,hr⟩ := (any_true _).mp hw
    have hh (x : Grid m) (hx : x ∈ D) : x.1 = r := by
      obtain ⟨j,hj⟩ := mustChange (mem_singles.mp hx) r hr
      rw [← mem_singleton.mp hj]
    apply hi Prod.snd
    exact fun x hx y hy h => Prod.ext ((hh x hx).trans (hh y hy).symm) h

theorem packTrue {m : ℕ} {w : Bits (Grid m)} {D : Finset (Finset (Grid m))}
    (hw : anyRow m w = true) (hd : packing (anyRow m) w D) : D.card ≤ m := by
  obtain ⟨r,hr⟩ := (any_true _).mp hw
  choose j hj using fun B : ↥D => mustChange (hd.1 B.val B.property) r hr
  have hinj : Function.Injective j := by
    intro B C h
    apply Subtype.ext
    by_contra hn
    have hC := hj C
    rw [← h] at hC
    exact disjoint_left.mp (hd.2 B.property C.property hn) (hj B) hC
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective j hinj

theorem packFalse {m : ℕ} {w : Bits (Grid m)} {D : Finset (Finset (Grid m))}
    (hw : anyRow m w = false) (hd : packing (anyRow m) w D) : D.card ≤ m * ((m + 1) / 2) := by
  choose r p hp using fun B : ↥D => becomes hw (hd.1 B.val B.property)
  let f := fun B : ↥D => (r B, p B)
  have hinj : Function.Injective f := by
    intro B C h
    apply Subtype.ext
    by_contra hn
    have hr : r B = r C := congrArg Prod.fst h
    have he : p B = p C := congrArg Prod.snd h
    have hC := hp C
    rw [← hr, ← he] at hC
    have no (j : Fin m) : (r B,j) ∉ B.val := by
      intro hj
      have ht := fits_eq (hp B) hC j
      rw [flip_same w C.val _ (disjoint_left.mp (hd.2 B.property C.property hn) hj)] at ht
      exact flip_member w _ _ hj ht
    have hh := (noHit w B.val (r B) no).mp ⟨_,hp B⟩
    have := (any_true _).mpr ⟨r B,hh⟩
    simp [hw] at this
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin,Target] using
    Fintype.card_le_of_injective f hinj

theorem blockUpper (m : ℕ) : bMax (anyRow m) ≤ m * ((m + 1) / 2) := by
  apply bLe.mpr
  intro w D hd
  by_cases ho : Odd m
  · have hp := pack_count hd
    simp only [Grid, Fintype.card_prod, Fintype.card_fin] at hp
    have hs := sensitive_bound m w
    have he : 2 * (m * ((m + 1) / 2)) = m + m * m := by
      obtain ⟨k,rfl⟩ := ho
      rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega]
      ring
    omega
  cases hw : anyRow m w with
  | false => exact packFalse hw hd
  | true =>
    apply le_trans (packTrue hw hd)
    by_cases h : m = 0
    · simp [h]
    exact Nat.le_mul_of_pos_right _ (by omega)

def blank (m : ℕ) : Bits (Grid m) := fun _ => false

def tile {m : ℕ} (a : Fin m × Target m) : Finset (Grid m) :=
  univ.filter fun x => x.1 = a.1 ∧ slot x.2 = a.2

theorem in_tile {m : ℕ} (a : Fin m × Target m) (x : Grid m) :
    x ∈ tile a ↔ x.1 = a.1 ∧ slot x.2 = a.2 := by
  simp [tile]

theorem tileWitness {m : ℕ} (a : Fin m × Target m) : (a.1,headBit a.2) ∈ tile a :=
  (in_tile a _).mpr ⟨rfl,slot_head _⟩

theorem tileUnique {m : ℕ} {a b : Fin m × Target m} {x : Grid m}
    (ha : x ∈ tile a) (hb : x ∈ tile b) : a = b := by
  rw [in_tile] at ha hb
  exact Prod.ext (ha.1.symm.trans hb.1) (ha.2.symm.trans hb.2)

theorem empty_bad {m : ℕ} (r : Fin m) : ¬goodRow (blank m) r := by
  rintro ⟨p,hp⟩
  exact Bool.false_ne_true ((hp (headBit p)).mpr (slot_head p))

theorem empty_value (m : ℕ) : anyRow m (blank m) = false := by
  rw [Bool.eq_false_iff, ne_eq, any_true]
  rintro ⟨r,hr⟩
  exact empty_bad r hr

theorem tile_fit {m : ℕ} (a : Fin m × Target m) :
    fits (flipBits (blank m) (tile a)) a.1 a.2 := by
  intro j
  simp [flipBits, blank, in_tile]

theorem tileSens {m : ℕ} (a : Fin m × Target m) : sensitive (anyRow m) (blank m) (tile a) := by
  unfold sensitive
  rw [empty_value, (any_true _).mpr ⟨_,_,tile_fit a⟩]
  decide

theorem blockLower (m : ℕ) : m * ((m + 1) / 2) ≤ bAt (anyRow m) (blank m) := by
  have hi : Function.Injective (@tile m) := by
    intro a b he
    exact tileUnique (tileWitness a) (by rw [← he]; exact tileWitness a)
  have hpack : packing (anyRow m) (blank m) (univ.image (@tile m)) := by
    constructor
    · intro B hB
      obtain ⟨a,_,rfl⟩ := mem_image.mp hB
      exact tileSens a
    · intro B hB C hC hne
      obtain ⟨a,_,rfl⟩ := mem_image.mp hB
      obtain ⟨b,_,rfl⟩ := mem_image.mp hC
      exact disjoint_left.mpr fun _ h h' => hne (congrArg tile (tileUnique h h'))
  have hh := bAtLe.mp (le_refl (bAt (anyRow m) (blank m))) _ hpack
  simpa only [card_image_of_injective _ hi, card_univ, Fintype.card_prod,
    Fintype.card_fin,Target] using hh

theorem blockMax (m : ℕ) : bMax (anyRow m) = m * ((m + 1) / 2) :=
  le_antisymm (blockUpper m) ((blockLower m).trans (bAtBound _ _))

theorem rowLoss {m : ℕ} {w : Bits (Grid m)} {r : Fin m} {p : Target m}
    (hp : fits w r p) (a : Fin m) : ¬ goodRow (flipBits w {(r,a)}) r := by
  rintro ⟨q,hq⟩
  by_cases h : p = q
  · subst q
    exact flip_member w {(r,a)} (r,a) (mem_singleton_self _) (fits_eq hq hp a)
  obtain ⟨j,hj,hja,_⟩ := outside_pair h a a
  have ht := fits_diff hp hq h j hj
  simp [flipBits,hja] at ht

theorem singleRow {m : ℕ} (a : Fin m × Target m) (j : Fin m) :
    (a.1,j) ∈ singles (anyRow m) (flipBits (blank m) (tile a)) := by
  rw [mem_singles, sensitive, (any_true _).mpr ⟨_,_,tile_fit a⟩, ne_eq, any_true]
  rintro ⟨r,hr⟩
  by_cases h : r = a.1
  · subst r
    exact rowLoss (tile_fit a) j hr
  rw [noHit _ _ r (by intro b; simp [h]), noHit _ _ r (by intro b; simp [in_tile,h])] at hr
  exact empty_bad r hr

theorem sensMax (m : ℕ) : sMax (anyRow m) = m := by
  refine le_antisymm (sLe.mpr (sensitive_bound m)) ?_
  by_cases h : m = 0
  · omega
  let a : Fin m × Target m := (⟨0,by omega⟩,⟨0,by omega⟩)
  let f : Fin m → Grid m := fun j => (a.1,j)
  have hi : Function.Injective f := fun _ _ h' => congrArg Prod.snd h'
  have hs : univ.image f ⊆ singles (anyRow m) (flipBits (blank m) (tile a)) := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact singleRow a j
  have := (card_le_card hs).trans (sAtBound _ _)
  simpa only [card_image_of_injective _ hi, card_univ, Fintype.card_fin] using this

theorem oddBlank (k : ℕ) :
    (singles (anyRow (2*k+1)) (blank (2*k+1))).card = 2*k+1 := by
  refine le_antisymm (sensitive_bound _ _) ?_
  let last : Fin (2*k+1) := ⟨2*k,by omega⟩
  let f := fun r : Fin (2*k+1) => (r,last)
  have hi : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  have hs : univ.image f ⊆ singles (anyRow (2*k+1)) (blank (2*k+1)) := by
    intro x hx
    obtain ⟨r,_,rfl⟩ := mem_image.mp hx
    have ht : tile (r,slot last) = {f r} := by
      ext ⟨i,j⟩
      simp only [in_tile, mem_singleton, f, Prod.mk.injEq, slot, Fin.ext_iff, last]
      omega
    rw [mem_singles, ← ht]
    exact tileSens _
  simpa only [card_image_of_injective _ hi, card_univ, Fintype.card_fin] using card_le_card hs

def renamed {X Y : Type*} (e : X ≃ Y) (f : BooleanFn X) : BooleanFn Y := fun w => f (w ∘ e)

theorem rename_sens {X Y : Type*} [DecidableEq X] [DecidableEq Y] (e : X ≃ Y)
    (f : BooleanFn X) (w : Bits Y) (B : Finset Y) :
    sensitive (renamed e f) w B ↔ sensitive f (w ∘ e) (B.map e.symm.toEmbedding) := by
  have hh : flipBits w B ∘ e = flipBits (w ∘ e) (B.map e.symm.toEmbedding) := by
    funext x
    simp [flipBits, mem_map_equiv]
  unfold sensitive renamed
  rw [hh]

theorem rename_le {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (e : X ≃ Y) (f : BooleanFn X) :
    sMax (renamed e f) ≤ sMax f ∧ bMax (renamed e f) ≤ bMax f := by
  constructor
  · apply sLe.mpr
    intro w
    refine le_trans (card_le_card_of_injOn e.symm ?_ e.symm.injective.injOn) (sAtBound f (w ∘ e))
    intro y hy
    have h := (rename_sens e f w {y}).mp (mem_singles.mp hy)
    rw [map_singleton] at h
    exact mem_singles.mpr h
  · apply bLe.mpr
    intro w D hd
    let g := Finset.map e.symm.toEmbedding
    have hp : packing f (w ∘ e) (D.image g) := by
      constructor
      · intro B hB
        obtain ⟨C,hc,rfl⟩ := mem_image.mp hB
        exact (rename_sens e _ _ _).mp (hd.1 C hc)
      · intro B hB C hC hn
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hB
        obtain ⟨c,hc,rfl⟩ := mem_image.mp hC
        exact (disjoint_map _).mpr (hd.2 hb hc (fun h => hn (congrArg g h)))
    have h := bLe.mp (le_refl (bMax f)) _ _ hp
    rwa [card_image_of_injective _ (show Function.Injective g from map_injective _)] at h

theorem rename_eq {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (e : X ≃ Y) (f : BooleanFn X) :
    sMax (renamed e f) = sMax f ∧ bMax (renamed e f) = bMax f := by
  have h := rename_le e f
  have h' := rename_le e.symm (renamed e f)
  have hh : renamed e.symm (renamed e f) = f := by
    funext w
    unfold renamed
    rw [Function.comp_assoc, e.symm_comp_self, Function.comp_id]
  rw [hh] at h'
  exact ⟨le_antisymm h.1 h'.1, le_antisymm h.2 h'.2⟩

def claim_1 : Prop := ∀ n : ℕ, Even n → IsSquare n →
  ∃ f : BooleanFn (Fin n), 2 * bMax f = sMax f ^ 2 ∧ sMax f ^ 2 = n

def claim_2 : Prop := ∀ k : ℕ,
  ∃ f : BooleanFn (Fin ((2*k+1)^2)), sMax f = 2*k+1 ∧ bMax f = (2*k+1)*(k+1)

def rowsEvenB : Prop := ∀ k : ℕ, let f := allRows (2*k)
  2 * bMax f = sMax f ^ 2 ∧ sMax f ^ 2 = (2*k)^2

def reading_4 : Prop := ∀ k : ℕ, let f := anyRow (2*k)
  2 * bMax f = sMax f ^ 2 ∧ sMax f ^ 2 = (2*k)^2

def claim_5 : Prop := ∀ k : ℕ, let m := 2*k+1
  let f := anyRow m
  (singles f (blank m)).card = m ∧ bAt f (blank m) = m*(k+1) ∧
  sMax f = m ∧ bMax f = m*(k+1) ∧ 2 * bMax f = sMax f ^ 2 + sMax f

theorem prove_reading_4 : reading_4 := by
  intro k
  dsimp only
  rw [sensMax, blockMax, show (2*k+1) / 2 = k by omega]
  exact ⟨by ring,rfl⟩

theorem prove_claim_1 : claim_1 := by
  rintro n he ⟨m,rfl⟩
  have hm := or_self_iff.mp (Nat.even_mul.mp he)
  obtain ⟨k,hk⟩ := hm
  rw [← two_mul] at hk
  subst m
  let e := Fintype.equivFinOfCardEq (α := Grid (2*k))
    (show Fintype.card (Grid (2*k)) = 2*k * (2*k) by simp [Grid])
  obtain ⟨hs,hb⟩ := rename_eq e (anyRow (2*k))
  refine ⟨renamed e (anyRow (2*k)), ?_⟩
  rw [hs, hb, ← sq]
  exact prove_reading_4 k

theorem prove_claim_5 : claim_5 := by
  intro k
  dsimp only
  have hb : bAt (anyRow (2*k+1)) (blank (2*k+1)) = (2*k+1)*((2*k+1+1)/2) :=
    le_antisymm ((bAtBound _ _).trans (blockUpper _)) (blockLower _)
  rw [oddBlank, hb, sensMax, blockMax, show (2*k+1+1)/2 = k+1 by omega]
  exact ⟨rfl,rfl,rfl,rfl,by ring⟩

theorem prove_claim_2 : claim_2 := by
  intro k
  let m := 2*k+1
  let e := Fintype.equivFinOfCardEq (show Fintype.card (Grid m) = m^2 by simp [Grid,sq])
  obtain ⟨hs,hb⟩ := rename_eq e (anyRow m)
  refine ⟨renamed e (anyRow m), ?_⟩
  rw [hs, hb]
  exact ⟨(prove_claim_5 k).2.2.1, (prove_claim_5 k).2.2.2.1⟩

/-- On the printed conjunction, the all-ones word of length four
    has four sensitive singletons. The existential theorem is separate. -/
theorem refute_rowsEvenB : ¬ rowsEvenB := by
  intro h
  have hs : sMax (allRows 2) ^ 2 = 4 := (h 1).2
  let w : Bits (Grid 2) := fun _ => true
  have hh : ∀ r : Fin 2, fits w r 0 := by
    intro r j
    fin_cases j <;> decide
  have hw : allRows 2 w = true := (all_true w).mpr fun r => ⟨0,hh r⟩
  have hu : singles (allRows 2) w = univ := by
    apply eq_univ_of_forall
    rintro ⟨r,j⟩
    rw [mem_singles, sensitive, hw, ne_eq, all_true]
    exact fun hf => rowLoss (hh r) j (hf r)
  have hle := sAtBound (allRows 2) w
  rw [hu, card_univ, Fintype.card_prod, Fintype.card_fin] at hle
  nlinarith

def claim_6 : Prop := ∀ k : ℕ, let m := 2*k+1
  let f := anyRow m
  ∀ w D, packing f w D → D.card = bMax f →
    let u := (D.filter fun B => B.card = 1).card
    let v := (D.filter fun B => 2 ≤ B.card).card
    u ≤ m ∧ (∑ B ∈ D, B.card) ≤ u + 2*v ∧ u + 2*v ≤ m^2

theorem prove_claim_6 : claim_6 := by
  intro k
  dsimp only
  intro w D hd he
  let m := 2*k+1
  let T := D.filter fun B => B.card = 1
  let V := D.filter fun B => 2 ≤ B.card
  have hT : T ⊆ (singles (anyRow m) w).image (fun x => {x}) := by
    intro B hB
    obtain ⟨hb,hc⟩ := mem_filter.mp hB
    obtain ⟨x,rfl⟩ := card_eq_one.mp hc
    exact mem_image.mpr ⟨x,mem_singles.mpr (hd.1 _ hb),rfl⟩
  have hu : T.card ≤ m := (card_le_card hT).trans (card_image_le.trans (sensitive_bound _ _))
  have hnp : D.filter (fun B => ¬ B.card = 1) = V := by
    ext B
    simp only [V,mem_filter]
    exact and_congr_right fun h => by have := block_pos (hd.1 B h); omega
  have huv := card_filter_add_card_filter_not (s := D) fun B => B.card = 1
  rw [hnp] at huv
  change T.card + V.card = D.card at huv
  have hcap : (∑ B ∈ D, B.card) ≤ m^2 := by
    simpa only [card_biUnion hd.2, id, Grid, Fintype.card_prod, Fintype.card_fin, sq, m] using
      card_le_univ (D.biUnion id)
  have hlo : T.card + 2 * V.card ≤ ∑ B ∈ D, B.card := by
    have h₁ : T.card = ∑ B ∈ D, if B.card = 1 then (1 : ℕ) else 0 := by
      rw [← sum_filter]
      simp [T]
    have h₂ : 2 * V.card = ∑ B ∈ D, if 2 ≤ B.card then (2 : ℕ) else 0 := by
      rw [← sum_filter]
      simp [V, mul_comm]
    rw [h₁,h₂,← sum_add_distrib]
    exact sum_le_sum fun B _ => by split <;> split <;> omega
  rw [(prove_claim_5 k).2.2.2.1] at he
  have hm : 2 * D.card = m^2 + m := by rw [he]; unfold m; ring
  change T.card ≤ m ∧ (∑ B ∈ D, B.card) ≤ T.card + 2 * V.card ∧ T.card + 2 * V.card ≤ m^2
  omega

variable {X : Type} [DecidableEq X] [Fintype X]

/-- A largest family, with its total size minimized as a tie breaker. -/
theorem thinFamily (f : BooleanFn X) :
    ∃ w D, packing f w D ∧ D.card = bMax f ∧
      ∀ B ∈ D, ∀ C ⊆ B, C.card < B.card → ¬ sensitive f w C := by
  classical
  obtain ⟨w,D,hd,hc⟩ := attainB f
  let P := fun m : ℕ => ∃ E, packing f w E ∧ E.card = bMax f ∧ (∑ B ∈ E, B.card) = m
  have hp : ∃ m, P m := ⟨_,D,hd,hc,rfl⟩
  obtain ⟨E,he,hec,ht⟩ := Nat.find_spec hp
  refine ⟨w,E,he,hec,?_⟩
  intro B hb C hcb hlt hs
  let R := E.erase B
  have hdis : ∀ A ∈ R, Disjoint C A := by
    intro A ha
    obtain ⟨hn,ha⟩ := mem_erase.mp ha
    exact disjoint_of_subset_left hcb (he.2 hb ha (Ne.symm hn))
  have hn : C ∉ R := by
    intro h
    have hz : C = ∅ := disjoint_self.mp (hdis _ h)
    have := block_pos hs
    simp [hz] at this
  have hr : packing f w (insert C R) := by
    constructor
    · intro A ha
      rcases mem_insert.mp ha with rfl | h
      · exact hs
      · exact he.1 A (mem_erase.mp h).2
    · rw [coe_insert]
      have hpr : (R : Set (Finset X)).PairwiseDisjoint id :=
        fun _ ha _ hb' hn' => he.2 (mem_erase.mp ha).2 (mem_erase.mp hb').2 hn'
      exact hpr.insert fun A hA _ => hdis A hA
  have hrc : (insert C R).card = bMax f := by
    rw [card_insert_of_notMem hn, show R.card = E.card - 1 from card_erase_of_mem hb]
    have := card_pos.mpr (show E.Nonempty from ⟨B,hb⟩)
    omega
  have hh : Nat.find hp ≤ ∑ A ∈ insert C R, A.card := Nat.find_min' hp ⟨_,hr,hrc,rfl⟩
  rw [sum_insert hn, ← ht, ← sum_erase_add _ _ hb] at hh
  change (∑ A ∈ R, A.card) + B.card ≤ C.card + ∑ A ∈ R, A.card at hh
  omega

abbrev Cube (Y : Type) := Finset Y → Bool

def edgeSet (F : Cube X) (B : Finset X) : Finset X :=
  univ.filter (fun x => F (insert x B) ≠ F (B.erase x))

def degreeLe (F : Cube X) (k : ℕ) : Prop := ∀ B, (edgeSet F B).card ≤ k

def relativeFn (f : BooleanFn X) (w : Bits X) : Cube X :=
  fun B => decide (f (flipBits w B) ≠ f w)

omit [Fintype X] in
theorem relative_on {f : BooleanFn X} {w : Bits X} {B : Finset X} :
    relativeFn f w B = true ↔ sensitive f w B := by simp [relativeFn,sensitive]

omit [Fintype X] in
theorem relative_off {f : BooleanFn X} {w : Bits X} {B : Finset X} :
    relativeFn f w B = false ↔ ¬ sensitive f w B := by simp [relativeFn,sensitive]

theorem diff_bool (a b c : Bool) :
    decide (a ≠ c) ≠ decide (b ≠ c) ↔ a ≠ b := by cases a <;> cases b <;> cases c <;> decide

theorem relDeg (f : BooleanFn X) (w : Bits X) : degreeLe (relativeFn f w) (sMax f) := by
  intro B
  refine le_trans (card_le_card ?_) (sAtBound f (flipBits w B))
  intro x hx
  rw [mem_singles, sensitive]
  have h := (mem_filter.mp hx).2
  simp only [relativeFn,diff_bool] at h
  by_cases he : x ∈ B
  · rw [insert_eq_of_mem he] at h
    have heq : flipBits (flipBits w B) {x} = flipBits w (B.erase x) := by
      funext i
      by_cases hi : i = x
      · subst i; simp [flipBits,he]
      · simp [flipBits,hi]
    rw [heq]; exact Ne.symm h
  · rw [erase_eq_of_notMem he] at h
    have heq : flipBits (flipBits w B) {x} = flipBits w (insert x B) := by
      funext i
      by_cases hi : i = x
      · subst i; simp [flipBits,he]
      · simp [flipBits,hi]
    rw [heq]; exact h

variable {F : Cube X} {A B U V T : Finset X} {x y z : X} {k : ℕ}

theorem edge_up (h : x ∉ A) : x ∈ edgeSet F A ↔ F (insert x A) ≠ F A := by
  simp [edgeSet,erase_eq_of_notMem h]

theorem edge_down (h : x ∈ A) : x ∈ edgeSet F A ↔ F A ≠ F (A.erase x) := by
  simp [edgeSet,insert_eq_of_mem h]

theorem edge_add (h : x ∉ A) : x ∈ edgeSet F (insert x A) ↔ F (insert x A) ≠ F A := by
  simp [edgeSet,erase_insert h]

def minimalOne (F : Cube X) (B : Finset X) : Prop :=
  F B = true ∧ ∀ C ⊆ B, C.card < B.card → F C = false

theorem all_erase (hb : minimalOne F B) : B ⊆ edgeSet F B := by
  intro x hx
  rw [edge_down hx,hb.1,hb.2 _ (erase_subset x B) (card_erase_lt_of_mem hx)]
  decide

omit [Fintype X] in
theorem rootZero (f : BooleanFn X) (w : Bits X) : relativeFn f w ∅ = false := by
  rw [relative_off]
  exact fun h => h (congrArg f (by funext i; simp [flipBits]))

/-- Directions of one-element blocks, and the paired directions of two-element blocks. -/
structure Slice (F : Cube X) (U V : Finset X) (p : X → X) : Prop where
  zero : F ∅ = false
  yes : ∀ a ∈ U, F {a} = true
  no : ∀ x ∈ V, F {x} = false
  sep : Disjoint U V
  mate : ∀ x ∈ V, p x ∈ V
  ne : ∀ x ∈ V, x ≠ p x
  inv : ∀ x ∈ V, p (p x) = x
  pair : ∀ x ∈ V, F {x, p x} = true

variable {p : X → X} {D : Finset (Finset X)}

def membersOfSize (D : Finset (Finset X)) (n : ℕ) : Finset X :=
  (D.filter fun B => B.card = n).biUnion id

omit [Fintype X] in
theorem mos_mem {n : ℕ} : x ∈ membersOfSize D n ↔ ∃ B ∈ D, B.card = n ∧ x ∈ B := by
  simp [membersOfSize, and_assoc]

omit [Fintype X] in
theorem mos_size (hd : (D : Set (Finset X)).PairwiseDisjoint id) (n : ℕ) :
    (membersOfSize D n).card = n * (D.filter fun A => A.card = n).card := by
  have hp : (↑(D.filter fun A => A.card = n) : Set (Finset X)).PairwiseDisjoint id :=
    fun _ h _ g he => hd (mem_filter.mp h).1 (mem_filter.mp g).1 he
  rw [membersOfSize, card_biUnion hp]
  calc
    _ = ∑ _ ∈ D.filter (fun A => A.card = n), n := sum_congr rfl fun _ h => (mem_filter.mp h).2
    _ = _ := by simp [mul_comm]

omit [Fintype X] in
theorem mos_disj (hd : (D : Set (Finset X)).PairwiseDisjoint id) (h : B ∈ D)
    {n : ℕ} (hn : B.card ≠ n) : Disjoint B (membersOfSize D n) := by
  apply disjoint_left.mpr
  intro x hx h'
  obtain ⟨C,hc,he,hy⟩ := mos_mem.mp h'
  exact disjoint_left.mp (show Disjoint B C from hd h hc (by rintro rfl; contradiction)) hx hy

omit [Fintype X] in
theorem pairAt (hx : x ∈ membersOfSize D 2) :
    ∃ y, x ≠ y ∧ {x,y} ∈ D := by
  obtain ⟨B,hb,ht,hx⟩ := mos_mem.mp hx
  obtain ⟨a,b,hn,rfl⟩ := card_eq_two.mp ht
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨b,hn,hb⟩
  · exact ⟨a,Ne.symm hn,by rw [pair_comm]; exact hb⟩

omit [Fintype X] in
theorem getSlice (hd : (D : Set (Finset X)).PairwiseDisjoint id)
    (he : F ∅ = false) (hm : ∀ B ∈ D, minimalOne F B) :
    ∃ p, Slice F (membersOfSize D 1) (membersOfSize D 2) p := by
  let V := membersOfSize D 2
  let p := fun x => if h : x ∈ V then (pairAt h).choose else x
  have hp : ∀ x ∈ V, x ≠ p x ∧ {x,p x} ∈ D := by
    intro x hx; simp only [p,dite_eq_left hx]; exact (pairAt hx).choose_spec
  have hv : ∀ x ∈ V, p x ∈ V :=
    fun x hx => mos_mem.mpr ⟨_,(hp x hx).2,card_pair (hp x hx).1,by simp⟩
  refine ⟨p,he,?_,?_,?_,hv,fun x hx => (hp x hx).1,?_,fun x hx => (hm _ (hp x hx).2).1⟩
  · intro a ha
    obtain ⟨B,hb,ht,ha⟩ := mos_mem.mp ha
    obtain ⟨x,rfl⟩ := card_eq_one.mp ht
    rw [mem_singleton.mp ha]
    exact (hm _ hb).1
  · intro x hx
    obtain ⟨hn,hb⟩ := hp x hx
    exact (hm _ hb).2 _ (by simp) (by rw [card_pair hn,card_singleton]; decide)
  · apply disjoint_left.mpr
    intro a ha ha'
    obtain ⟨B,hb,ht,ha⟩ := mos_mem.mp ha
    exact disjoint_left.mp (mos_disj hd hb (show B.card ≠ 2 by omega)) ha ha'
  · intro x hx
    have hd' : {x,p x} = ({p x,p (p x)} : Finset X) :=
      hd.elim (hp x hx).2 (hp _ (hv x hx)).2
        (fun h => disjoint_left.mp (show Disjoint ({x,p x} : Finset X) {p x,p (p x)} from h)
          (by simp : p x ∈ ({x,p x} : Finset X)) (by simp))
    have hy : x ∈ ({p x,p (p x)} : Finset X) := hd' ▸ (by simp : x ∈ ({x,p x} : Finset X))
    exact (mem_singleton.mp ((mem_insert.mp hy).resolve_left (hp x hx).1)).symm

theorem Slice.bound (g : Slice F U V p) (d : degreeLe F k) : U.card ≤ k := by
  refine (card_le_card ?_).trans (d ∅)
  intro a ha
  simp [edgeSet,g.yes a ha,g.zero]

omit [Fintype X] in
theorem Slice.diff (g : Slice F U V p) (hx : x ∈ U) (hy : y ∈ V) : x ≠ y := by
  rintro rfl
  exact disjoint_left.mp g.sep hx hy

def lit (b : Bool) : ℕ := if b then 1 else 0
def dark (b : Bool) : ℕ := if b then 0 else 1

theorem altColor (b : Bool) : lit b + dark b = 1 := by cases b <;> rfl

omit [DecidableEq X] [Fintype X] in
theorem tally {r : X → ℕ} {m : ℕ} (h : ∀ i ∈ A, r i ≤ m) :
    (∑ i ∈ A, r i) ≤ A.card * m :=
  (sum_le_sum h).trans_eq (sum_const_nat fun _ _ => rfl)

omit [DecidableEq X] [Fintype X] in
theorem floorSum {r : X → ℕ} {m : ℕ} (h : ∀ i ∈ A, m ≤ r i) :
    A.card * m ≤ ∑ i ∈ A, r i :=
  le_trans (le_of_eq (sum_const_nat (s := A) (m := m) (f := fun _ => m)
    (fun _ _ => rfl)).symm) (sum_le_sum h)

omit [DecidableEq X] [Fintype X] in
theorem tightSum {r : X → ℕ} {m : ℕ} (h : ∀ i ∈ A, r i ≤ m)
    (he : A.card * m ≤ ∑ i ∈ A, r i) : ∀ i ∈ A, r i = m :=
  (sum_eq_sum_iff_of_le h).mp ((le_antisymm (tally h) he).trans
    (sum_const_nat fun _ _ => rfl).symm)

omit [DecidableEq X] [Fintype X] in
theorem tightLow {r : X → ℕ} {m : ℕ} (h : ∀ i ∈ A, m ≤ r i)
    (he : (∑ i ∈ A, r i) ≤ A.card * m) : ∀ i ∈ A, r i = m := by
  intro i hi
  exact ((sum_eq_sum_iff_of_le h).mp ((sum_const_nat fun _ _ => rfl).trans
    (le_antisymm (floorSum h) he)) i hi).symm

omit [DecidableEq X] [Fintype X] in
theorem complementSum (W : Finset X) (v : X → Bool) :
    (∑ i ∈ W, lit (v i)) + (∑ i ∈ W, dark (v i)) = W.card := by
  rw [← sum_add_distrib]
  simp [altColor]

omit [DecidableEq X] [Fintype X] in
theorem cellLe (r : X → ℕ) (h : x ∈ A) : r x ≤ ∑ i ∈ A, r i :=
  single_le_sum (f := r) (fun _ _ => Nat.zero_le _) h

/-- Pay for fixed directions separately, counting upward changes over W. -/
theorem charge (d : degreeLe F k) (W : Finset X) (h : B ⊆ edgeSet F A)
    (hd : ∀ i ∈ B, i ∉ W ∨ i ∈ A) :
    (∑ i ∈ W, if F (insert i A) ≠ F A then 1 else 0) + B.card ≤ k := by
  let Z := W.filter fun i => F (insert i A) ≠ F A
  have he : ∀ i ∈ Z, i ∉ A := by
    intro i hi ha
    exact (mem_filter.mp hi).2 (by rw [insert_eq_of_mem ha])
  have hZ : Z ⊆ edgeSet F A := by
    intro i hi
    exact (edge_up (he i hi)).mpr (mem_filter.mp hi).2
  have hdis : Disjoint Z B := by
    apply disjoint_left.mpr
    intro i hi hb
    exact ((hd i hb).resolve_right (he i hi)) (mem_filter.mp hi).1
  have hh := (card_le_card (union_subset hZ h)).trans (d A)
  rw [card_union_of_disjoint hdis] at hh
  rw [← sum_filter]
  simpa [Z] using hh

theorem payDark (d : degreeLe F k) (W : Finset X) (ha : F A = true)
    (h : B ⊆ edgeSet F A) (hd : ∀ i ∈ B, i ∉ W ∨ i ∈ A) :
    (∑ i ∈ W, dark (F (insert i A))) + B.card ≤ k := by
  have hh := charge d W h hd
  rw [ha] at hh
  simpa only [dark, ite_not] using hh

theorem payLit (d : degreeLe F k) (W : Finset X) (ha : F A = false)
    (h : B ⊆ edgeSet F A) (hd : ∀ i ∈ B, i ∉ W ∨ i ∈ A) :
    (∑ i ∈ W, lit (F (insert i A))) + B.card ≤ k := by
  have hh := charge d W h hd
  rw [ha] at hh
  simpa only [lit,Bool.not_eq_false] using hh

theorem pairBudget (d : degreeLe F k) (W : Finset X)
    (hx : F {x} = false) (hy : F {y} = false) (hn : x ≠ y) (h : F {x,y} = true) :
    (∑ z ∈ W, dark (F {z,x,y})) + 2 ≤ k := by
  have hs : ({x,y} : Finset X) ⊆ edgeSet F {x,y} := by
    rw [insert_subset_iff, singleton_subset_iff]
    constructor
    · rw [edge_add (by simp [hn]), h, hy]; decide
    · rw [pair_comm, edge_add (by simp [hn.symm]),pair_comm, h,hx]; decide
  simpa only [card_pair hn] using payDark d W h hs (fun _ hi => Or.inr hi)

theorem Slice.gaps (g : Slice F U V p) (d : degreeLe F k) (W : Finset X)
    {a : X} (ha : a ∈ U) : (∑ x ∈ W, dark (F {a,x})) ≤ k-1 := by
  have hh : ({a} : Finset X) ⊆ edgeSet F {a} := by
    simp [edgeSet,g.yes a ha,g.zero]
  have h := payDark d W (g.yes a ha) hh (fun _ hi => Or.inr hi)
  rw [card_singleton] at h
  have ht : (∑ x ∈ W, dark (F {a,x})) = ∑ x ∈ W, dark (F {x,a}) :=
    sum_congr rfl fun x _ => by rw [pair_comm]
  omega

theorem Slice.bright (g : Slice F U V p) (d : degreeLe F k)
    (W : Finset X) (hx : x ∈ V) (hn : p x ∉ W) :
    (∑ a ∈ W, lit (F {a,x})) + 1 ≤ k := by
  have hh : ({p x} : Finset X) ⊆ edgeSet F {x} := by
    rw [singleton_subset_iff, edge_up (by simp [(g.ne x hx).symm]),pair_comm,g.pair x hx,g.no x hx]
    decide
  simpa only [card_singleton] using payLit d W (g.no x hx) hh (by simp [hn])

theorem Slice.missing (g : Slice F U V p) (d : degreeLe F k) (hu : U.card = k)
    (hx : x ∈ V) : 1 ≤ ∑ a ∈ U, dark (F {a,x}) := by
  have hh := g.bright d U hx (disjoint_right.mp g.sep (g.mate x hx))
  have hp := complementSum U (fun a => F {a,x})
  omega

theorem Slice.gapCap (g : Slice F U V p) (d : degreeLe F k) (hu : U.card = k) :
    V.card ≤ U.card * (k-1) := by
  have hl := floorSum (fun x (hx : x ∈ V) => g.missing d hu hx)
  rw [mul_one,sum_comm] at hl
  exact hl.trans (tally fun _ ha => g.gaps d V ha)

omit [Fintype X] in
theorem Slice.distinct (g : Slice F U V p) (hx : x ∈ V) (hy : y ∈ V)
    (hn : x ≠ y) : p x ≠ p y := fun h => hn (by rw [← g.inv _ hx, h, g.inv _ hy])

omit [Fintype X] in
theorem Slice.other (g : Slice F U V p) (hx : x ∈ V) (_hy : y ∈ V)
    (hn : x ≠ p y) : y ≠ p x := by
  intro h
  exact hn (by rw [h,g.inv _ hx])

theorem closeTwo (d : degreeLe F 2) (ha : x ∈ edgeSet F A) (hb : y ∈ edgeSet F A)
    (hn : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) : F (insert z A) = F A := by
  by_cases h : z ∈ A
  · rw [insert_eq_of_mem h]
  have he := eq_of_subset_of_card_le (show ({x,y} : Finset X) ⊆ edgeSet F A by rw [insert_subset_iff,singleton_subset_iff]; exact ⟨ha,hb⟩)
    ((d A).trans_eq (card_pair hn).symm)
  by_contra hh
  have h' := (edge_up h).mpr hh
  rw [← he] at h'
  simp [hzx,hzy] at h'

theorem extendTwo (d : degreeLe F 2) (hn : x ≠ y) (hx : x ∉ A) (hy : y ∉ A)
    (he : F (insert x (insert y A)) = true) (h₁ : F (insert x A) = false)
    (h₂ : F (insert y A) = false) (b : X) :
    F (insert b (insert x (insert y A))) = true := by
  have hb : ({x,y} : Finset X) ⊆ edgeSet F (insert x (insert y A)) := by
    rw [insert_subset_iff,singleton_subset_iff]
    constructor
    · rw [edge_add (by simp [hn,hx]),he,h₂]; decide
    · rw [insert_comm,edge_add (by simp [hn.symm,hy]),insert_comm,he,h₁]; decide
  have hh := payDark d {b} he hb (fun i hi => Or.inr ((show ({x,y} : Finset X) ⊆
    insert x (insert y A) by simp) hi))
  rw [sum_singleton,card_pair hn] at hh
  cases h : F (insert b (insert x (insert y A))) <;> simp [h,dark] at *

theorem filled (d : degreeLe F 2) (hn : x ≠ y)
    (hx : F {x} = false) (hy : F {y} = false) (h : F {x,y} = true) (z : X) :
    F {z,x,y} = true := by
  have hh := pairBudget d {z} hx hy hn h
  rw [sum_singleton] at hh
  cases he : F {z,x,y} <;> simp [he,dark] at *

theorem Slice.fullTwo (g : Slice F U V p) (d : degreeLe F 2) (hx : x ∈ V) (a : X) :
    F {a,x,p x} = true :=
  filled d (g.ne x hx) (g.no x hx) (g.no _ (g.mate x hx)) (g.pair x hx) a

omit [Fintype X] in
theorem Slice.outside (_g : Slice F U V p) (hv : 6 ≤ V.card) (x y : X) :
    ∃ z ∈ V, z ≠ x ∧ z ≠ p x ∧ z ≠ y ∧ z ≠ p y := by
  have hl : ({x,p x,y,p y} : Finset X).card < V.card := by
    have h₁ := card_insert_le x ({p x,y,p y} : Finset X)
    have h₂ := card_insert_le (p x) ({y,p y} : Finset X)
    have h₃ := card_insert_le y ({p y} : Finset X)
    rw [card_singleton] at h₃
    omega
  obtain ⟨z,hz,hn⟩ := exists_mem_notMem_of_card_lt_card hl
  exact ⟨z,hz,by simpa using hn⟩

theorem addLight (hf : F A = false) (hx : F (insert x A) = true) :
    x ∈ edgeSet F A := by
  have hn : x ∉ A := by intro h; rw [insert_eq_of_mem h,hf] at hx; contradiction
  rw [edge_up hn,hx,hf]
  decide

theorem Slice.noCross (g : Slice F U V p) (d : degreeLe F 2) (hv : 6 ≤ V.card)
    (hx : x ∈ V) (hy : y ∈ V) (hxy : x ≠ y) (hn : x ≠ p y) : F {x,y} = false := by
  by_contra h
  have ht : F {x,y} = true := by simpa using h
  obtain ⟨z,hz,hzx,hzp,hzy,hzq⟩ := g.outside hv x y
  have h₁ := addLight (g.no y hy) (show F {p y,y} = true by rw [pair_comm,g.pair _ hy])
  have h₂ := addLight (g.no y hy) ht
  have hf : F {z,y} = false := (closeTwo d h₂ h₁ hn hzx hzq).trans (g.no _ hy)
  have h₃ := addLight hf (show F {p z,z,y} = true by
    rw [pair_comm z y,insert_comm,pair_comm (p z) z,g.fullTwo d hz y])
  have h₄ := addLight hf (show F {p y,z,y} = true by
    rw [insert_comm,pair_comm (p y) y,g.fullTwo d hy z])
  have h₅ : F {x,z,y} = false := (closeTwo d h₃ h₄ (g.distinct hz hy hzy)
    (g.other hz hx hzp) hn).trans hf
  rw [insert_comm,filled d hxy (g.no _ hx) (g.no _ hy) ht z] at h₅
  contradiction

theorem Slice.tower (g : Slice F U V p) (d : degreeLe F 2) (hv : 6 ≤ V.card)
    (hx : x ∈ V) (hy : y ∈ V) (hxy : x ≠ y) (hn : x ≠ p y) (z : X) :
    F {p x,x,y,z} = true := by
  have h₀ := g.other hx hy hn
  have h₁ : p x ≠ p y := g.distinct hx hy hxy
  have ht : F {x,p x,y} = true := by
    rw [pair_comm (p x) y,insert_comm,g.fullTwo d hx y]
  have he := extendTwo (A := {y}) d (g.ne x hx) (by simp [hxy]) (by simp [h₀.symm])
    ht (g.noCross d hv hx hy hxy hn) (g.noCross d hv (g.mate _ hx) hy h₀.symm h₁) z
  rw [insert_comm (p x) x,pair_comm y z,insert_comm (p x) z, insert_comm x z]
  exact he

theorem Slice.no3pairs (g : Slice F U V p) (d : degreeLe F 2) : V.card < 6 := by
  by_contra! hv
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < V.card by omega)
  obtain ⟨y,hy,hyx,hyp,_,_⟩ := g.outside hv x x
  obtain ⟨z,hz,hzx,hzp,hzy,hzq⟩ := g.outside hv x y
  have hf := g.noCross d hv hy hx hyx hyp
  have h₁ := addLight hf (show F {p x,y,x} = true by
    rw [insert_comm,pair_comm (p x) x,g.fullTwo d hx y])
  have h₂ := addLight hf (show F {p y,y,x} = true by
    rw [pair_comm y x,insert_comm,pair_comm (p y) y,g.fullTwo d hy x])
  have h₃ : F {z,y,x} = false :=
    (closeTwo d h₁ h₂ (g.distinct hx hy hyx.symm) hzp hzq).trans hf
  have h₄ := addLight h₃ (g.tower d hv hz hy hzy hzq x)
  have h₅ := addLight h₃ (show F {p y,z,y,x} = true by
    rw [insert_comm z y,g.tower d hv hy hz hzy.symm (g.other hz hy hzq) x])
  have h₆ : F {p x,z,y,x} = false :=
    (closeTwo d h₄ h₅ (g.distinct hz hy hzy)
      (g.distinct hx hz hzx.symm) (g.distinct hx hy hyx.symm)).trans h₃
  rw [pair_comm y x,insert_comm z x,g.tower d hv hx hz hzx.symm (g.other hz hx hzp) y] at h₆
  contradiction

/-- The rows of the matrix of missing extensions at singleton blocks. -/
def holes (F : Cube X) (V : Finset X) (a : X) : Finset X := V.filter fun x => F {a,x} = false

def core (F : Cube X) (U V : Finset X) := V \ U.biUnion (holes F V)

omit [Fintype X] in
theorem holeCount (F : Cube X) (V : Finset X) (a : X) :
    (holes F V a).card = ∑ x ∈ V, dark (F {a,x}) := by
  rw [holes,card_eq_sum_ones,sum_filter]
  apply sum_congr rfl
  intro x _
  cases F {a,x} <;> rfl

omit [Fintype X] in
theorem inCore (h : x ∈ core F U V) : x ∈ V ∧ ∀ a ∈ U, F {a,x} = true := by
  obtain ⟨hx,hn⟩ := mem_sdiff.mp h
  refine ⟨hx,fun a ha => ?_⟩
  by_contra! hh
  exact hn (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hx,by simpa using hh⟩⟩)

theorem darkDemand (d : degreeLe F k) (W : Finset X) (ha : F A = false) :
    W.card ≤ k + ∑ i ∈ W, dark (F (insert i A)) := by
  have h := payLit (B := ∅) d W ha (empty_subset _) (by simp)
  have ht := complementSum W (fun i => F (insert i A))
  omega

theorem oneDown (d : degreeLe F 3) (W : Finset X) (h : F {x,y} = true)
    (hy : F {y} = false) (hn : x ≠ y) : (∑ z ∈ W, dark (F {z,x,y})) ≤ 2 := by
  have he : ({x} : Finset X) ⊆ edgeSet F {x,y} := by
    rw [singleton_subset_iff,edge_add (by simp [hn]),h,hy]
    decide
  have hi := payDark d W h he (by simp)
  rw [card_singleton] at hi
  omega

theorem oneUp (d : degreeLe F 3) (W : Finset X) (h : F {x,y} = false)
    (hx : F {x} = true) (hn : x ≠ y) : (∑ z ∈ W, lit (F {z,x,y})) ≤ 2 := by
  have he : ({y} : Finset X) ⊆ edgeSet F {x,y} := by
    rw [singleton_subset_iff,pair_comm,edge_add (by simp [hn.symm]),pair_comm,h,hx]
    decide
  have hi := payLit d W h he (by simp)
  rw [card_singleton] at hi
  omega

omit [Fintype X] in
theorem turn3 (F : Cube X) (a x y : X) : F {y,a,x} = F {x,a,y} := by
  rw [insert_comm y a,pair_comm y x,insert_comm a x]

theorem Slice.row (g : Slice F U V p) (d : degreeLe F 3) {a : X} (ha : a ∈ U) :
    let C := core F U V
    (∑ x ∈ C, ∑ y ∈ C, dark (F {y,a,x})) +
      (holes F V a).card * (C.card - 2) ≤ C.card * 2 := by
  let C := core F U V
  let H := holes F V a
  have hs : Disjoint C H := by
    apply disjoint_left.mpr
    intro x hx h'
    exact Bool.noConfusion (((inCore hx).2 a ha).symm.trans (mem_filter.mp h').2)
  have h₁ : ∀ x ∈ C, (∑ y ∈ C ∪ H, dark (F {y,a,x})) ≤ 2 :=
    fun x hx => oneDown d _ ((inCore hx).2 _ ha) (g.no _ (inCore hx).1)
      (g.diff ha (inCore hx).1)
  have h₂ : ∀ y ∈ H, C.card - 2 ≤ ∑ x ∈ C, dark (F {y,a,x}) := by
    intro y hy
    obtain ⟨hv,hh⟩ := mem_filter.mp hy
    have h₃ := oneUp d C hh (g.yes a ha) (g.diff ha hv)
    have h₄ := complementSum C (fun x => F {x,a,y})
    have ht : (∑ x ∈ C, dark (F {y,a,x})) = ∑ x ∈ C, dark (F {x,a,y}) :=
      sum_congr rfl fun x _ => by rw [turn3 F a x y]
    omega
  have ht := tally h₁
  simp only [sum_union hs,sum_add_distrib] at ht
  have hb := floorSum h₂
  rw [sum_comm] at hb
  exact (Nat.add_le_add_left hb _).trans ht

theorem Slice.coreZero (g : Slice F U V p) (d : degreeLe F 3) (hu : U.card = 2)
    (hx : x ∈ core F U V) (hy : y ∈ V) (h : y ≠ p x) : F {y,x} = false := by
  have hv := (inCore hx).1
  have h' := g.bright d (insert y U) hv (by
    simp [h.symm, disjoint_right.mp g.sep (g.mate _ hv)])
  have hh : (∑ a ∈ U, lit (F {a,x})) = U.card * 1 :=
    sum_const_nat fun a ha => by rw [(inCore hx).2 _ ha]; rfl
  rw [sum_insert (disjoint_right.mp g.sep hy),hh,hu] at h'
  cases ht : F {y,x} <;> simp [ht,lit] at *

theorem Slice.pairNeed (g : Slice F U V p) (d : degreeLe F 3) (hu : U.card = 2)
    (hx : x ∈ core F U V) (hy : y ∈ core F U V) (hn : y ≠ x) (h : y ≠ p x) :
    1 ≤ (∑ a ∈ U, dark (F {y,a,x})) + dark (F {y,x,p x}) + dark (F {x,y,p y}) := by
  have vx := (inCore hx).1
  have vy := (inCore hy).1
  have ha := disjoint_right.mp g.sep (g.mate _ vx)
  have hb := disjoint_right.mp g.sep (g.mate _ vy)
  have hc : p y ∉ insert (p x) U := by simp [g.distinct vy vx hn, hb]
  have hi := darkDemand d (insert (p y) (insert (p x) U)) (g.coreZero d hu hx vy h)
  rw [card_insert_of_notMem hc,card_insert_of_notMem ha,hu,sum_insert hc,sum_insert ha] at hi
  have ht : (∑ a ∈ U, dark (F {a,y,x})) = ∑ a ∈ U, dark (F {y,a,x}) :=
    sum_congr rfl fun a _ => by rw [insert_comm]
  rw [ht,insert_comm (p x) y,pair_comm (p x) x,turn3 F y x (p y)] at hi
  omega

omit [Fintype X] in
theorem sumTimes (S : Finset X) (r : X → ℕ) (u : ℕ) :
    (∑ x ∈ S, r x) * u = ∑ x ∈ S, r x * u := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hn ih => rw [sum_insert hn,sum_insert hn,Nat.add_mul,ih]

theorem Slice.noFive (g : Slice F U V p) (d : degreeLe F 3) (hu : U.card = 2) :
    V.card < 10 := by
  by_contra! hv
  let C := core F U V
  let H := holes F V
  let J := fun x y => dark (F {y,x,p x})
  let R := fun a x y => dark (F {y,a,x})
  let L := fun x y => (∑ a ∈ U, R a x y) + J x y + J y x
  have hg : (∑ a ∈ U, (H a).card) ≤ 4 := by
    have ht := tally (fun a (ha : a ∈ U) => g.gaps d V ha)
    simpa only [H,holeCount,hu] using ht
  have hc : 10 ≤ C.card + ∑ a ∈ U, (H a).card :=
    hv.trans (card_le_card_sdiff_add_card.trans (Nat.add_le_add_left card_biUnion_le _))
  have h₀ : 6 ≤ C.card := by omega
  have h₁ : ∀ x ∈ C, C.card-2 ≤ ∑ y ∈ C, L x y := by
    intro x hx
    have ht := le_card_sdiff ({x,p x} : Finset X) C
    rw [card_pair (g.ne _ (inCore hx).1)] at ht
    refine ht.trans (le_trans ?_ (sum_le_sum_of_subset (f := L x) (sdiff_subset (t := {x,p x}))))
    rw [card_eq_sum_ones]
    apply sum_le_sum
    intro y hy
    obtain ⟨hcy,hn⟩ := mem_sdiff.mp hy
    simp only [mem_insert,mem_singleton,not_or] at hn
    exact g.pairNeed d hu hx hcy hn.1 hn.2
  have hj : (∑ x ∈ C, ∑ y ∈ C, J x y) ≤ C.card * 1 := by
    apply tally
    intro x hx
    have hvx := (inCore hx).1
    have hh := pairBudget d C (g.no _ hvx) (g.no _ (g.mate _ hvx)) (g.ne _ hvx) (g.pair _ hvx)
    unfold J
    omega
  have hr : ∀ a ∈ U, (∑ x ∈ C, ∑ y ∈ C, R a x y) + (H a).card * (C.card-2) ≤ C.card*2 :=
    fun a ha => g.row d ha
  have hh := tally hr
  rw [sum_add_distrib, ← sumTimes, hu] at hh
  have hs := floorSum h₁
  simp only [L,sum_add_distrib] at hs
  have heq : (∑ x ∈ C, ∑ y ∈ C, ∑ a ∈ U, R a x y) = ∑ a ∈ U, ∑ x ∈ C, ∑ y ∈ C, R a x y := by
    rw [sum_comm (s := U)]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [heq,sum_comm (f := fun x y => J y x)] at hs
  have he := Nat.mul_le_mul_right (C.card-2) hc
  rw [Nat.add_mul] at he
  omega

/-- If the singleton directions use the entire degree and there are
    six paired directions, the matrix of gaps has row sums two and column sums one. -/
structure Full (F : Cube X) (U V : Finset X) (p : X → X) : Prop extends Slice F U V p where
  deg : degreeLe F 3
  three : U.card = 3
  six : V.card = 6

theorem Full.rows (g : Full F U V p) {a : X} (ha : a ∈ U) :
    (holes F V a).card = 2 := by
  rw [holeCount]
  have ht := floorSum (fun x (hx : x ∈ V) => g.missing g.deg g.three hx)
  rw [sum_comm,g.six] at ht
  exact tightSum (fun b (hb : b ∈ U) => g.gaps g.deg V hb) (by rw [g.three]; exact ht) a ha

theorem Full.cols (g : Full F U V p) (hx : x ∈ V) :
    (∑ a ∈ U, dark (F {a,x})) = 1 := by
  have ht := tally (fun a (ha : a ∈ U) => g.gaps g.deg V ha)
  rw [sum_comm,g.three] at ht
  exact tightLow (fun y (hy : y ∈ V) => g.missing g.deg g.three hy) (by rw [g.six]; exact ht) x hx

theorem Full.unique (g : Full F U V p) {a b : X} (ha : a ∈ U) (hb : b ∈ U) (hn : a ≠ b) :
    Disjoint (holes F V a) (holes F V b) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨hv,ha'⟩ := mem_filter.mp hx
  have hb' := (mem_filter.mp hy).2
  have ht : (∑ i ∈ ({a,b} : Finset X), dark (F {i,x})) ≤ ∑ i ∈ U, dark (F {i,x}) :=
    sum_le_sum_of_subset (by rw [insert_subset_iff,singleton_subset_iff]; exact ⟨ha,hb⟩)
  rw [g.cols hv] at ht
  simp [hn,ha',hb',dark] at ht

theorem Full.out (g : Full F U V p) {a : X} (ha : a ∈ U) (hx : x ∉ V) : F {a,x} = true := by
  have h := g.gaps g.deg (insert x V) ha
  rw [sum_insert hx,← holeCount,g.rows ha] at h
  cases he : F {a,x} <;> simp [he,dark] at *

theorem Full.auxZero (g : Full F U V p) {t : X} (hn : t ∉ V) (ht : F {t} = false)
    (hx : x ∈ V) : F {x,t} = false := by
  have hh := darkDemand g.deg (insert x U) ht
  have he : (∑ i ∈ U, dark (F {i,t})) = U.card * 0 :=
    sum_const_nat fun i hi => by rw [g.out hi hn]; rfl
  rw [card_insert_of_notMem (disjoint_right.mp g.sep hx),sum_insert (disjoint_right.mp g.sep hx),
    he,g.three] at hh
  cases hv : F {x,t} <;> simp [hv,dark] at *

theorem addThree (d : degreeLe F 3) (U : Finset X) (hu : U.card = 3)
    (hf : F A = false) (hz : F (insert z A) = true) (hn : z ∉ U) :
    1 ≤ ∑ a ∈ U, dark (F (insert a A)) := by
  have ht := darkDemand d (insert z U) hf
  rw [card_insert_of_notMem hn,sum_insert hn,hu,hz,show dark true = 0 from rfl] at ht
  omega

structure Triple (F : Cube X) (U V T : Finset X) : Prop where
  min : minimalOne F T
  len : T.card = 3
  offU : Disjoint T U
  offV : Disjoint T V

omit [DecidableEq X] [Fintype X] in
theorem Triple.zero (q : Triple F U V T) {t : X} (ht : t ∈ T) : F {t} = false :=
  q.min.2 _ (singleton_subset_iff.mpr ht) (by rw [card_singleton,q.len]; decide)

theorem Triple.need (q : Triple F U V T) (g : Full F U V p)
    {t r : X} (ht : t ∈ T) (hr : r ∈ T.erase t) :
    1 ≤ ∑ a ∈ U, dark (F {r,a,t}) := by
  obtain ⟨hn,hr⟩ := mem_erase.mp hr
  have hh : ({r,t} : Finset X) ⊆ T := by
    rw [insert_subset_iff,singleton_subset_iff]; exact ⟨hr,ht⟩
  have hc : ({r,t} : Finset X).card < T.card := by rw [card_pair hn,q.len]; decide
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card hc
  have he : insert z ({r,t} : Finset X) = T :=
    eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hz,hh⟩)
      (by rw [card_insert_of_notMem hz',card_pair hn,q.len])
  have hi := addThree g.deg U g.three (q.min.2 _ hh hc)
    (show F (insert z {r,t}) = true by rw [he,q.min.1]) (disjoint_left.mp q.offU hz)
  exact hi.trans_eq (sum_congr rfl fun a _ => by rw [insert_comm a r])

theorem Triple.limit (q : Triple F U V T) (g : Full F U V p) {t : X} (ht : t ∈ T) :
    (∑ a ∈ U, ∑ x ∈ V, dark (F {t,a,x})) ≤ 4 := by
  have hn := disjoint_left.mp q.offV ht
  have h₁ : ∀ a ∈ U, (∑ x ∈ V ∪ T.erase t, dark (F {x,a,t})) ≤ 2 := by
    intro a ha
    exact oneDown g.deg _ (g.out ha hn) (q.zero ht)
      (fun h => disjoint_left.mp q.offU ht (h ▸ ha))
  have h₂ := floorSum (fun r (hr : r ∈ T.erase t) => q.need g ht hr)
  rw [sum_comm, card_erase_of_mem ht,q.len] at h₂
  have hh := tally h₁
  have hd := disjoint_of_subset_right (erase_subset t T) q.offV.symm
  simp only [sum_union hd,sum_add_distrib,g.three] at hh
  have heq : (∑ a ∈ U, ∑ x ∈ V, dark (F {t,a,x})) = ∑ a ∈ U, ∑ x ∈ V, dark (F {x,a,t}) :=
    sum_congr rfl fun a _ => sum_congr rfl fun x _ => by rw [turn3 F a x t]
  omega

theorem Triple.pairLoss (q : Triple F U V T) (g : Full F U V p) {t : X} (ht : t ∈ T) :
    2 ≤ ∑ x ∈ V, dark (F {t,x,p x}) := by
  have h₁ : ∀ x ∈ V, 1 ≤ (∑ a ∈ U, dark (F {t,a,x})) + dark (F {t,x,p x}) := by
    intro x hx
    have hn := disjoint_right.mp g.sep (g.mate _ hx)
    have hz := g.auxZero (disjoint_left.mp q.offV ht) (q.zero ht) hx
    have h := darkDemand g.deg (insert (p x) U) hz
    rw [sum_insert hn,card_insert_of_notMem hn,g.three,turn3 F x t (p x)] at h
    have heq : (∑ a ∈ U, dark (F {a,x,t})) = ∑ a ∈ U, dark (F {t,a,x}) :=
      sum_congr rfl fun a _ => by rw [pair_comm x t,insert_comm a t]
    omega
  have h₂ := floorSum h₁
  rw [sum_add_distrib,sum_comm (s := V) (t := U),g.six] at h₂
  have h₃ := q.limit g ht
  omega

theorem Slice.partnerBudget (g : Slice F U V p) (d : degreeLe F 3)
    (W : Finset X) (hx : x ∈ V) : (∑ t ∈ W, dark (F {t,x,p x})) ≤ 1 := by
  have hh := pairBudget d W (g.no _ hx) (g.no _ (g.mate _ hx)) (g.ne _ hx) (g.pair _ hx)
  omega

theorem Triple.partnerFull (q : Triple F U V T) (g : Full F U V p)
    {a : X} (ha : a ∈ U) (hx : x ∈ V) : F {a,x,p x} = true := by
  have hl := floorSum (fun t (ht : t ∈ T) => q.pairLoss g ht)
  rw [sum_comm,q.len] at hl
  have h := tightSum (fun y (hy : y ∈ V) => g.partnerBudget g.deg T hy)
    (by rw [g.six]; exact hl) x hx
  have hh := g.partnerBudget g.deg (insert a T) hx
  rw [sum_insert (disjoint_right.mp q.offU ha),h] at hh
  cases he : F {a,x,p x} <;> simp [he,dark] at *

theorem Triple.lightCost (q : Triple F U V T) (g : Full F U V p)
    {a : X} (ha : a ∈ U) (hx : x ∈ holes F V a) (W : Finset X) (hn : p x ∉ W) :
    (∑ t ∈ W, lit (F {t,a,x})) ≤ 1 := by
  obtain ⟨hv,hf⟩ := mem_filter.mp hx
  have hh := oneUp g.deg (insert (p x) W) hf (g.yes _ ha) (g.diff ha hv)
  rw [sum_insert hn,insert_comm (p x) a,pair_comm (p x) x,
      q.partnerFull g ha hv,show lit true = 1 from rfl] at hh
  omega

theorem Triple.lightNeed (q : Triple F U V T) (g : Full F U V p)
    {t : X} (ht : t ∈ T) : 2 ≤ ∑ a ∈ U, ∑ x ∈ holes F V a, lit (F {t,a,x}) := by
  have hl : (∑ a ∈ U, ∑ x ∈ holes F V a, dark (F {t,a,x})) ≤ 4 :=
    le_trans (sum_le_sum fun _ _ => sum_le_sum_of_subset (filter_subset _ V)) (q.limit g ht)
  have h₁ : (∑ a ∈ U, ∑ x ∈ holes F V a, lit (F {t,a,x})) +
      (∑ a ∈ U, ∑ x ∈ holes F V a, dark (F {t,a,x})) = U.card * 2 := by
    rw [← sum_add_distrib]
    exact sum_const_nat fun a ha => (complementSum (holes F V a)
      (fun x => F {t,a,x})).trans (g.rows ha)
  rw [g.three] at h₁
  omega

theorem Triple.blocked (q : Triple F U V T) (g : Full F U V p)
    {a b : X} (ha : a ∈ U) (hb : b ∈ U) (hx : x ∈ holes F V a) : F {b,a,x} = false := by
  have ht : ∀ a ∈ U, ∀ x ∈ holes F V a, (∑ t ∈ T, lit (F {t,a,x})) ≤ 1 :=
    fun _ ha _ h => q.lightCost g ha h T (disjoint_right.mp q.offV
      (g.mate _ (mem_filter.mp h).1))
  have hu : ∀ a ∈ U, (∑ x ∈ holes F V a, ∑ t ∈ T, lit (F {t,a,x})) ≤ 2 := by
    intro a ha
    simpa only [g.rows ha,mul_one] using tally (ht a ha)
  have h := floorSum (fun t (ht : t ∈ T) => q.lightNeed g ht)
  rw [sum_comm,q.len] at h
  have hh : U.card * 2 ≤ ∑ a ∈ U, ∑ x ∈ holes F V a, ∑ t ∈ T, lit (F {t,a,x}) := by
    rw [g.three]
    exact h.trans_eq (sum_congr rfl fun _ _ => sum_comm)
  have hh' := tightSum hu hh a ha
  have he := tightSum (ht a ha) (by rw [g.rows ha,hh']) x hx
  have hv := g.mate x (mem_filter.mp hx).1
  have hp : p x ∉ insert b T := by simp [(g.diff hb hv).symm,disjoint_right.mp q.offV hv]
  have hi := q.lightCost g ha hx (insert b T) hp
  rw [sum_insert (disjoint_right.mp q.offU hb),he] at hi
  cases hy : F {b,a,x} <;> simp [hy,lit] at *

theorem noTriple (g : Full F U V p) (q : Triple F U V T) : False := by
  obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp (show 1 < U.card by rw [g.three]; decide)
  have he := g.out ha (disjoint_left.mp g.sep hb)
  let W := holes F V a ∪ holes F V b
  have hl : W.card = 4 := by rw [show W = _ from rfl,card_union_of_disjoint (g.unique ha hb hn),
    g.rows ha,g.rows hb]
  have hv : ∀ x ∈ W, dark (F {x,a,b}) = 1 := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · rw [turn3 F a b x,q.blocked g ha hb h]; rfl
    · rw [pair_comm a b,turn3 F b a x,q.blocked g hb ha h]; rfl
  have ht := payDark (B := ∅) g.deg W he (empty_subset _) (by simp)
  rw [sum_const_nat hv,hl] at ht
  omega

theorem decomposeSmall (d : degreeLe F k) (hm : ∀ B ∈ D, minimalOne F B)
    (hz : F ∅ = false) (hd : (D : Set (Finset X)).PairwiseDisjoint id) :
    let u := (membersOfSize D 1).card
    let v := (membersOfSize D 2).card
    2 * D.card ≤ u + Fintype.card X ∧
    3 * D.card ≤ 2 * u + (D.filter fun B => B.card = 2).card + Fintype.card X ∧
    (k ≤ 1 → D.card = u) ∧
    (k ≤ 3 → (∀ B ∈ D, B.card ≠ 3) → 2 * D.card = 2 * u + v) := by
  have hc : ∀ B ∈ D, 0 < B.card ∧ B.card ≤ k := by
    intro B hb
    have h := hm B hb
    refine ⟨?_,(card_le_card (all_erase h)).trans (d B)⟩
    by_contra! hn
    have hh := h.1
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hn),hz] at hh
    contradiction
  have hlo : (∑ B ∈ D, B.card) ≤ Fintype.card X := by
    simpa only [card_biUnion hd, id] using card_le_univ (D.biUnion id)
  let a := fun B : Finset X => if B.card = 1 then (1 : ℕ) else 0
  let b := fun B : Finset X => if B.card = 2 then (1 : ℕ) else 0
  have h₁ : (D.filter fun B => B.card = 1).card = ∑ B ∈ D, a B := by
    rw [card_eq_sum_ones,sum_filter]
  have h₂ : (D.filter fun B => B.card = 2).card = ∑ B ∈ D, b B := by
    rw [card_eq_sum_ones,sum_filter]
  have lt₂ : D.card * 2 ≤ ∑ B ∈ D, (a B + B.card) := by
    apply floorSum
    intro B hb
    have := (hc _ hb).1
    unfold a; split <;> omega
  have lt₃ : D.card * 3 ≤ ∑ B ∈ D, (a B + a B + b B + B.card) := by
    apply floorSum
    intro B hb
    have := (hc _ hb).1
    unfold a b; split <;> split <;> omega
  simp only [sum_add_distrib] at lt₂ lt₃
  dsimp only
  rw [mos_size hd 1,mos_size hd 2,h₁,h₂]
  refine ⟨by omega,by omega,?_,?_⟩
  · intro hk
    have h : (∑ B ∈ D, a B) = D.card * 1 := by
      apply sum_const_nat
      intro B hb
      have h := hc _ hb
      simp [a,show B.card = 1 by omega]
    omega
  · intro hk hn
    have hh : (∑ B ∈ D, (a B + b B)) = D.card * 1 := by
      apply sum_const_nat
      intro B hb
      have h := hc _ hb
      have ht := hn B hb
      unfold a b; split <;> split <;> omega
    rw [sum_add_distrib] at hh
    omega

/-- Certificate for the negative search instances. Only the two small
    degrees 2 and 3 need more than the disjointness count. -/
theorem smallBound (f : BooleanFn X) (hn : Fintype.card X ≤ 12) :
    2 * bMax f ≤ sMax f ^ 2 + sMax f := by
  obtain ⟨w,D,hp,he,hmin⟩ := thinFamily f
  let F := relativeFn f w
  let U := membersOfSize D 1
  let V := membersOfSize D 2
  have hz := rootZero f w
  have hm : ∀ B ∈ D, minimalOne F B :=
    fun B hb => ⟨relative_on.mpr (hp.1 _ hb),fun C h ht => relative_off.mpr (hmin _ hb _ h ht)⟩
  obtain ⟨p,g⟩ := getSlice hp.2 hz hm
  change Slice F U V p at g
  have d : degreeLe F (sMax f) := relDeg f w
  have hu := g.bound d
  have hv : V.card = 2 * (D.filter fun B => B.card = 2).card := mos_size hp.2 2
  obtain ⟨ha,hb,hc,hd⟩ := decomposeSmall d hm hz hp.2
  change 2 * D.card ≤ U.card + _ at ha
  change 3 * D.card ≤ 2 * U.card + _ + _ at hb
  change sMax f ≤ 1 → D.card = U.card at hc
  change sMax f ≤ 3 → (∀ B ∈ D, B.card ≠ 3) → 2 * D.card = 2 * U.card + V.card at hd
  by_cases hbig : 4 ≤ sMax f
  · nlinarith
  by_cases hsmall : sMax f ≤ 1
  · have := hc hsmall
    nlinarith [Nat.mul_le_mul_left (sMax f) (show 1 ≤ sMax f + 1 by omega)]
  rcases (show sMax f = 2 ∨ sMax f = 3 by omega) with hs | hs
  · have hx := hd (by omega) (fun B hB => by
      have h := (card_le_card (all_erase (hm B hB))).trans (d B)
      omega)
    rw [hs] at d ⊢
    have ht := g.no3pairs d
    by_cases h : U.card = 2
    · have := g.gapCap d h
      omega
    omega
  · rw [hs] at d ⊢
    by_contra! hn'
    have h : U.card = 3 := by
      by_contra h'
      have := g.noFive d (by omega)
      omega
    have hl := g.gapCap d h
    have hv' : V.card = 6 := by omega
    have hfull : Full F U V p := ⟨g,d,h,hv'⟩
    by_cases ht : ∀ B ∈ D, B.card ≠ 3
    · have := hd (by omega) ht
      omega
    push Not at ht
    obtain ⟨T,ht,hT⟩ := ht
    exact noTriple hfull ⟨hm T ht,hT,mos_disj hp.2 ht (by omega),mos_disj hp.2 ht (by omega)⟩

def claim_7 : Prop := ∀ n : ℕ, n ≤ 12 → ∀ f : BooleanFn (Fin n),
    2 * bMax f ≤ sMax f ^ 2 + sMax f

theorem prove_claim_7 : claim_7 := fun n hn f => smallBound f (by simpa using hn)

variable {Y : Type} [DecidableEq Y] [Fintype Y]

def zeros (Z : Type) : Bits Z := fun _ => false

def eitherFn (f : BooleanFn X) (h : BooleanFn Y) : BooleanFn (X ⊕ Y) :=
  fun w => f (w ∘ Sum.inl) || h (w ∘ Sum.inr)

omit [Fintype X] [Fintype Y] in
theorem splitFlip (f : BooleanFn X) (h : BooleanFn Y) (w : Bits (X ⊕ Y)) (B : Finset (X ⊕ Y)) :
    eitherFn f h (flipBits w B) =
      (f (flipBits (w ∘ Sum.inl) B.toLeft) || h (flipBits (w ∘ Sum.inr) B.toRight)) := by
  have h₁ : flipBits w B ∘ Sum.inl = flipBits (w ∘ Sum.inl) B.toLeft := by
    funext i; simp [flipBits]
  have h₂ : flipBits w B ∘ Sum.inr = flipBits (w ∘ Sum.inr) B.toRight := by
    funext i; simp [flipBits]
  rw [eitherFn,h₁,h₂]

omit [Fintype X] in
theorem flipEmpty (w : Bits X) : flipBits w ∅ = w := by funext i; simp [flipBits]

theorem splitSingles (f : BooleanFn X) (h : BooleanFn Y) (w : Bits (X ⊕ Y)) :
    let v : Bits X := w ∘ Sum.inl
    let u : Bits Y := w ∘ Sum.inr
    singles (eitherFn f h) w =
      (if h u then ∅ else singles f v).disjSum (if f v then ∅ else singles h u) := by
  dsimp only
  ext i
  cases i with
  | inl x =>
    rw [mem_singles,sensitive,splitFlip,inl_mem_disjSum,
      show ({Sum.inl x} : Finset (X ⊕ Y)).toLeft = {x} by ext; simp,
      show ({Sum.inl x} : Finset (X ⊕ Y)).toRight = ∅ by ext; simp]
    cases he : h (w ∘ Sum.inr) <;> simp [eitherFn,flipEmpty,he,mem_singles,sensitive]
  | inr y =>
    rw [mem_singles,sensitive,splitFlip,inr_mem_disjSum,
      show ({Sum.inr y} : Finset (X ⊕ Y)).toLeft = ∅ by ext; simp,
      show ({Sum.inr y} : Finset (X ⊕ Y)).toRight = {y} by ext; simp]
    cases he : f (w ∘ Sum.inl) <;> simp [eitherFn,flipEmpty,he,mem_singles,sensitive]

omit [DecidableEq X] [Fintype X] [Fintype Y] in
theorem pairwiseMap {D : Finset (Finset X)} (e : X ↪ Y)
    (hd : (D : Set (Finset X)).PairwiseDisjoint id) :
    (↑(D.image (Finset.map e)) : Set (Finset Y)).PairwiseDisjoint id := by
  intro _ h₁ _ h₂ hn
  obtain ⟨B,hb,rfl⟩ := mem_image.mp h₁
  obtain ⟨C,hc,rfl⟩ := mem_image.mp h₂
  exact (disjoint_map _).mpr (hd hb hc (fun h => hn (congrArg _ h)))

omit [Fintype X] [Fintype Y] in
theorem joinPack {f : BooleanFn X} {h : BooleanFn Y}
    (hf : f (zeros X) = false) (hh : h (zeros Y) = false)
    {D : Finset (Finset X)} {E : Finset (Finset Y)} (hd : packing f (zeros X) D)
    (he : packing h (zeros Y) E) :
    ∃ G, packing (eitherFn f h) (zeros (X ⊕ Y)) G ∧ G.card = D.card + E.card := by
  let l : X ↪ X ⊕ Y := Function.Embedding.inl
  let r : Y ↪ X ⊕ Y := Function.Embedding.inr
  let L := D.image (Finset.map l)
  let R := E.image (Finset.map r)
  have hsep : ∀ A ∈ L, ∀ B ∈ R, Disjoint A B := by
    intro A ha B hb
    obtain ⟨a,_,rfl⟩ := mem_image.mp ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp hb
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    obtain ⟨j,_,hj⟩ := mem_map.mp hy
    cases (show Sum.inr j = Sum.inl i from hj)
  have hlr : Disjoint L R := by
    apply disjoint_left.mpr
    intro A ha hb
    have hz : A = ∅ := disjoint_self.mp (hsep A ha A hb)
    obtain ⟨a,ha',rfl⟩ := mem_image.mp ha
    have hh' := block_pos (hd.1 _ ha')
    have := congrArg Finset.card hz
    simp only [card_map,card_empty] at this
    omega
  refine ⟨L ∪ R,⟨?_,?_⟩,?_⟩
  · intro A ha
    rw [sensitive,splitFlip]
    change (f (flipBits (zeros X) A.toLeft) || h (flipBits (zeros Y) A.toRight)) ≠
      (f (zeros X) || h (zeros Y))
    rw [hf,hh]
    rcases mem_union.mp ha with ha | ha
    · obtain ⟨a,ha',rfl⟩ := mem_image.mp ha
      have h₁ : (a.map l).toLeft = a := by ext; simp [l]
      have h₂ := hd.1 _ ha'
      rw [sensitive,hf] at h₂
      simp [h₁,Bool.eq_true_of_not_eq_false h₂]
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      have h₁ : (b.map r).toRight = b := by ext; simp [r]
      have h₂ := he.1 _ hb
      rw [sensitive,hh] at h₂
      simp [h₁,Bool.eq_true_of_not_eq_false h₂]
  · rw [coe_union]
    exact (pairwiseMap l hd.2).union (pairwiseMap r he.2) (fun _ ha _ hb _ => hsep _ ha _ hb)
  · rw [card_union_of_disjoint hlr]
    exact congrArg₂ Nat.add (card_image_of_injective _ (map_injective l))
      (card_image_of_injective _ (map_injective r))

def sample (s r : ℕ) : Prop :=
  ∃ (X : Type) (_ : DecidableEq X) (_ : Fintype X) (f : BooleanFn X) (D : Finset (Finset X)),
    Fintype.card X = s + 2*r ∧ f (zeros X) = false ∧ packing f (zeros X) D ∧
    D.card = s + r ∧ ∀ w, (singles f w).card ≤ if f w then 3 else s

theorem combine {s r m n : ℕ} (a : sample s r) (b : sample m n) : sample (s+m) (r+n) := by
  obtain ⟨X,dx,fx,f,D,hx,hf,hd,hcd,hs⟩ := a
  obtain ⟨Y,dy,fy,g,E,hy,hg,he,hce,ht⟩ := b
  obtain ⟨W,hw,hcw⟩ := joinPack hf hg hd he
  refine ⟨X ⊕ Y,inferInstance,inferInstance,eitherFn f g,W,?_,?_,hw,by omega,?_⟩
  · rw [Fintype.card_sum,hx,hy]; omega
  · change (f (zeros X) || g (zeros Y)) = false
    rw [hf,hg]; rfl
  · intro w
    have hl := hs (w ∘ Sum.inl)
    have hr := ht (w ∘ Sum.inr)
    rw [splitSingles]
    dsimp only [eitherFn]
    rw [card_disjSum]
    by_cases h₁ : f (w ∘ Sum.inl) = true <;> by_cases h₂ : g (w ∘ Sum.inr) = true <;>
      simp [h₁,h₂] at hl hr ⊢ <;> omega

def tiny3 : BooleanFn (Fin 3) := fun w =>
  (w 0 && w 1 && !(w 2)) || (!(w 0) && !(w 1) && w 2)

theorem kitOne : sample 1 0 := by
  let f : BooleanFn (Fin 1) := fun w => w 0
  refine ⟨Fin 1,inferInstance,inferInstance,f,{{0}},by simp,rfl,?_,by simp,?_⟩
  · simp [packing,sensitive,f,flipBits,zeros]
  · intro w
    have h := card_le_univ (singles f w)
    rw [Fintype.card_fin] at h
    split <;> omega

theorem kitThree : sample 1 1 := by
  refine ⟨Fin 3,inferInstance,inferInstance,tiny3,{{0,1},{2}},by simp,rfl,?_,?_,?_⟩
  · constructor
    · intro B hb
      simp only [mem_insert,mem_singleton] at hb
      rcases hb with rfl|rfl <;> unfold sensitive <;> decide
    · intro B hb C hc hn
      simp only [mem_coe,mem_insert,mem_singleton] at hb hc
      rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> first | contradiction | decide
  · decide
  · decide +kernel

theorem kitZero : sample 0 0 :=
  ⟨Fin 0,inferInstance,inferInstance,fun _ => false,∅,by simp,rfl,
    by simp [packing],rfl,by simp [singles]⟩

theorem makeSample (s r : ℕ) (h : r ≤ s) : sample s r := by
  induction s generalizing r with
  | zero =>
    have : r = 0 := by omega
    subst r; exact kitZero
  | succ s ih =>
    cases r with
    | zero => exact combine (ih 0 (Nat.zero_le _)) kitOne
    | succ r => exact combine (ih r (by omega)) kitThree

theorem globalCount (f : BooleanFn X) : 2*bMax f ≤ sMax f + Fintype.card X := by
  obtain ⟨w,D,hp,he⟩ := attainB f
  rw [← he]
  exact (pack_count hp).trans (Nat.add_le_add_right (sAtBound f w) _)

theorem padBlock (f : BooleanFn X) (Z : Type) [Fintype Z] [DecidableEq Z] :
    bMax (eitherFn f (fun _ : Bits Z => false)) ≤ bMax f := by
  apply bLe.mpr
  intro w D hd
  have h₁ : ∀ B ∈ D, sensitive f (w ∘ Sum.inl) B.toLeft := by
    intro B hb
    have h := hd.1 _ hb
    rw [sensitive,splitFlip,eitherFn] at h
    simpa [sensitive] using h
  have h₂ : ∀ B ∈ D, ∀ C ∈ D, B ≠ C → Disjoint B.toLeft C.toLeft := by
    intro B hb C hc hn
    apply disjoint_left.mpr
    intro i hi hi'
    exact disjoint_left.mp (show Disjoint B C from hd.2 hb hc hn)
      (mem_toLeft.mp hi) (mem_toLeft.mp hi')
  have hi : Set.InjOn Finset.toLeft (D : Set (Finset (X ⊕ Z))) := by
    intro B hb C hc he
    by_contra hn
    have hh := h₂ B hb C hc hn
    rw [← he] at hh
    have hz : B.toLeft = ∅ := disjoint_self.mp hh
    have := block_pos (h₁ B hb)
    simp [hz] at this
  have hp : packing f (w ∘ Sum.inl) (D.image Finset.toLeft) := by
    constructor
    · intro A ha
      obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
      exact h₁ _ hb
    · intro A ha B hb hn
      obtain ⟨a,h₃,rfl⟩ := mem_image.mp ha
      obtain ⟨b,h₄,rfl⟩ := mem_image.mp hb
      exact h₂ _ h₃ _ h₄ (fun e => hn (congrArg _ e))
  rw [← card_image_iff.mpr hi]
  exact bLe.mp le_rfl _ _ hp

theorem realize {s d n : ℕ} (f : BooleanFn X) (hf : f (zeros X) = false)
    {D : Finset (Finset X)} (hd : packing f (zeros X) D) (hc : D.card = d)
    (hs : sMax f ≤ s) (he : 2*d = s + Fintype.card X) (hn : Fintype.card X ≤ n) :
    ∃ h : BooleanFn (Fin n), sMax h = s ∧ bMax h = d := by
  let Z := Fin (n - Fintype.card X)
  let c : BooleanFn Z := fun _ => false
  let g := eitherFn f c
  have hb : D.card ≤ bMax f := bLe.mp le_rfl _ _ hd
  have hu := globalCount f
  have h₁ : bMax g ≤ bMax f := padBlock f Z
  have hp : packing c (zeros Z) ∅ := by simp [packing]
  obtain ⟨E,hE,heE⟩ := joinPack hf (show c (zeros Z) = false from rfl) hd hp
  have h₂ : E.card ≤ bMax g := bLe.mp le_rfl _ _ hE
  have h₃ (w : Bits (X ⊕ Z)) :
      (singles g w).card = (singles f (w ∘ Sum.inl)).card := by
    have hem : singles c (w ∘ Sum.inr) = ∅ := by simp [singles,c]
    unfold g
    rw [splitSingles]
    rw [hem,card_disjSum]
    simp [c]
  have h₄ : sMax g ≤ sMax f := sLe.mpr fun w => (h₃ w).trans_le (sAtBound _ _)
  have h₅ : sMax f ≤ sMax g := by
    apply sLe.mpr
    intro w
    let u : Bits (X ⊕ Z) := Sum.elim w (zeros Z)
    have ht := sAtBound g u
    rw [h₃] at ht
    exact ht
  let e := Fintype.equivFinOfCardEq (show Fintype.card (X ⊕ Z) = n by
    simp only [Z,Fintype.card_sum,Fintype.card_fin]; omega)
  obtain ⟨h₆,h₇⟩ := rename_eq e g
  exact ⟨renamed e g,by omega,by omega⟩

def tiny4 : BooleanFn (Fin 4) := fun w =>
  decide ((w 0).toNat + 2 * (w 1).toNat + 4 * (w 2).toNat + 8 * (w 3).toNat ∈
    ([1,2,3,5,10,12,13,14] : List ℕ))

theorem tiny4pack : packing tiny4 (zeros (Fin 4)) {{0},{1},{2,3}} := by
  constructor
  · intro B hb
    simp only [mem_insert,mem_singleton] at hb
    rcases hb with rfl|rfl|rfl <;> unfold sensitive <;> decide
  · intro B hb C hc hn
    simp only [mem_coe,mem_insert,mem_singleton] at hb hc
    rcases hb with rfl|rfl|rfl <;> rcases hc with rfl|rfl|rfl <;> first | contradiction | decide

theorem tiny4sens : sMax tiny4 ≤ 2 := by
  apply sLe.mpr
  decide +kernel

def inTable (n s d : ℕ) : Prop :=
  (s = 2 ∧ d = 3 ∧ 4 ≤ n) ∨
  (s = 3 ∧ d = 4 ∧ 5 ≤ n) ∨
  (s = 4 ∧ d = 5 ∧ 6 ≤ n) ∨
  (s = 3 ∧ d = 5 ∧ 7 ≤ n) ∨
  (s = 5 ∧ d = 6 ∧ 7 ≤ n) ∨
  (s = 4 ∧ d = 6 ∧ 8 ≤ n) ∨
  (s = 6 ∧ d = 7 ∧ 8 ≤ n) ∨
  (s = 3 ∧ d = 6 ∧ 9 ≤ n) ∨
  (s = 5 ∧ d = 7 ∧ 9 ≤ n) ∨
  (s = 7 ∧ d = 8 ∧ 9 ≤ n) ∨
  (s = 4 ∧ d = 7 ∧ 10 ≤ n) ∨
  (s = 6 ∧ d = 8 ∧ 10 ≤ n) ∨
  (s = 8 ∧ d = 9 ∧ 10 ≤ n) ∨
  (s = 5 ∧ d = 8 ∧ 11 ≤ n) ∨
  (s = 7 ∧ d = 9 ∧ 11 ≤ n) ∨
  (s = 9 ∧ d = 10 ∧ 11 ≤ n) ∨
  (s = 4 ∧ d = 8 ∧ n = 12) ∨
  (s = 6 ∧ d = 9 ∧ n = 12) ∨
  (s = 8 ∧ d = 10 ∧ n = 12) ∨
  (s = 10 ∧ d = 11 ∧ n = 12)

theorem attainable {n s d : ℕ} (hs : s < d)
    (hc : 2*d ≤ n+s) (hp : 2*d ≤ s^2+s) (hn : n ≤ 12) :
    ∃ f : BooleanFn (Fin n), sMax f = s ∧ bMax f = d := by
  by_cases hl : s < 3
  · have hh : s = 2 ∧ d = 3 := by interval_cases s <;> norm_num at hp <;> omega
    obtain ⟨rfl,rfl⟩ := hh
    exact realize tiny4 rfl tiny4pack (by decide) tiny4sens (by simp) (by rw [Fintype.card_fin]; omega)
  have h : d-s ≤ s := by
    by_cases hh : s = 3
    · subst s; norm_num at hp; omega
    omega
  obtain ⟨X,dx,fx,f,D,hx,hz,hd,hcD,hu⟩ := makeSample s (d-s) h
  have h₁ : sMax f ≤ s := by
    apply sLe.mpr
    intro w
    exact (hu w).trans (by split <;> omega)
  exact realize f hz hd (by omega) h₁ (by omega) (by omega)

set_option maxHeartbeats 800000 in
theorem tableData {n s d : ℕ} (hn : n ≤ 12) :
    inTable n s d ↔ s < d ∧ 2*d ≤ n+s ∧ 2*d ≤ s^2+s := by
  by_cases h : s ≤ 10
  · interval_cases s <;> norm_num [inTable] <;> omega
  · unfold inTable; omega

def proofStep3913_8 : Prop := ∀ n s d : ℕ, n ≤ 12 →
  (inTable n s d ↔ ∃ f : BooleanFn (Fin n), sMax f = s ∧ bMax f = d)

def reading_9 : Prop := ∀ n s d : ℕ, n ≤ 12 →
  (inTable n s d ↔ s < d ∧ ∃ f : BooleanFn (Fin n), sMax f = s ∧ bMax f = d)

theorem refute_proofStep3913_8 : ¬ proofStep3913_8 := by
  intro h
  obtain ⟨X,dx,fx,f,D,hx,hz,hd,hc,_⟩ := kitOne
  have hs : sMax f ≤ 1 := sLe.mpr fun w => (card_le_univ _).trans (by omega)
  have hex : ∃ g : BooleanFn (Fin 1), sMax g = 1 ∧ bMax g = 1 :=
    realize f hz hd hc hs (by omega) (by omega)
  exact Nat.lt_irrefl 1 ((tableData (by decide : 1 ≤ 12)).mp ((h 1 1 1 (by decide)).mpr hex)).1

theorem prove_reading_9 : reading_9 := by
  intro n s d hn
  rw [tableData hn]
  constructor
  · rintro ⟨hs,hc,hp⟩
    exact ⟨hs,attainable hs hc hp hn⟩
  · rintro ⟨hs,f,rfl,rfl⟩
    have h := globalCount f
    rw [Fintype.card_fin] at h
    exact ⟨hs,by omega,prove_claim_7 n hn f⟩

def translate (f : BooleanFn X) (T : Finset X) (q : Bool) : BooleanFn X :=
  fun w => xor (f (flipBits w T)) q

omit [Fintype X] in
theorem flipBoth (w : Bits X) (A B : Finset X) :
    flipBits (flipBits w A) B = flipBits (flipBits w B) A := by
  funext i
  by_cases h : i ∈ A <;> by_cases g : i ∈ B <;> simp [flipBits,h,g]

omit [Fintype X] in
theorem flipAgain (w : Bits X) (T : Finset X) : flipBits (flipBits w T) T = w := by
  funext i
  by_cases h : i ∈ T <;> simp [flipBits,h]

omit [Fintype X] in
theorem translateEq (f : BooleanFn X) (T : Finset X) (q : Bool) (w : Bits X) (B : Finset X) :
    sensitive (translate f T q) w B ↔ sensitive f (flipBits w T) B := by
  unfold sensitive translate
  rw [flipBoth w B T]
  cases q <;> simp

theorem translateLe (f : BooleanFn X) (T : Finset X) (q : Bool) :
    sMax (translate f T q) ≤ sMax f ∧ bMax (translate f T q) ≤ bMax f := by
  constructor
  · apply sLe.mpr
    intro w
    refine le_trans (card_le_card ?_) (sAtBound f (flipBits w T))
    intro i hi
    exact mem_singles.mpr ((translateEq f T q w {i}).mp (mem_singles.mp hi))
  · apply bLe.mpr
    intro w D hd
    exact bLe.mp le_rfl (flipBits w T) D
      ⟨fun B hb => (translateEq f T q w B).mp (hd.1 B hb),hd.2⟩

theorem translateSame (f : BooleanFn X) (T : Finset X) (q : Bool) :
    sMax (translate f T q) = sMax f ∧ bMax (translate f T q) = bMax f := by
  have h := translateLe f T q
  have h' := translateLe (translate f T q) T q
  have heq : translate (translate f T q) T q = f := by
    funext w; simp [translate,flipAgain]
  rw [heq] at h'
  exact ⟨le_antisymm h.1 h'.1,le_antisymm h.2 h'.2⟩

def claim_10 : Prop := ∀ (n : ℕ) (f : BooleanFn (Fin n)) (T : Finset (Fin n)),
    let g := fun w => f (flipBits w T)
    sMax f = sMax g ∧ bMax f = bMax g

theorem prove_claim_10 : claim_10 := by
  intro n f T
  have h := translateSame f T false
  have he : translate f T false = fun w => f (flipBits w T) := by funext w; simp [translate]
  rw [he] at h
  exact ⟨h.1.symm,h.2.symm⟩

def claim_11 : Prop := ∀ (n : ℕ) (f : BooleanFn (Fin n)), ∃ T q,
    let g := translate f T q
    sMax g = sMax f ∧ bMax g = bMax f ∧ g (zeros _) = false ∧ bAt g (zeros _) = bMax g

theorem normalize (f : BooleanFn X) :
    ∃ T q D, let g := translate f T q
      sMax g = sMax f ∧ bMax g = bMax f ∧ g (zeros _) = false ∧
        packing g (zeros _) D ∧ D.card = bMax g := by
  obtain ⟨w,D,hd,he⟩ := attainB f
  let T := univ.filter fun i => w i = true
  have h₀ : flipBits (zeros X) T = w := by funext i; simp [T,zeros,flipBits]
  have h := translateSame f T (f w)
  refine ⟨T,f w,D,h.1,h.2,?_,⟨?_,hd.2⟩,he.trans h.2.symm⟩
  · simp [translate,h₀]
  · intro B hb
    rw [translateEq,h₀]
    exact hd.1 B hb

theorem prove_claim_11 : claim_11 := by
  intro n f
  obtain ⟨T,q,D,hs,hb,hz,hd,he⟩ := normalize f
  refine ⟨T,q,hs,hb,hz,le_antisymm (bAtBound _ _) ?_⟩
  exact he.symm.trans_le (bAtLe.mp le_rfl _ hd)

variable {n b s : ℕ}

def startAt (l : Fin b → ℕ) (i : Fin b) : ℕ := ∑ j ∈ univ.filter (· < i), l j

def part (n : ℕ) (l : Fin b → ℕ) (i : Fin b) : Finset (Fin n) :=
  univ.filter fun x => startAt l i ≤ x.val ∧ x.val < startAt l i + l i

def satBlocks (b : ℕ) (f : BooleanFn (Fin n)) : Prop :=
  ∃ l : Fin b → ℕ, (∀ i, 0 < l i) ∧ (∑ i, l i) = n ∧
    f (zeros _) = false ∧ ∀ i, f (flipBits (zeros _) (part n l i)) = true

theorem partSubset (l : Fin b → ℕ) (i : Fin b) {W : Finset (Fin b)}
    (h : ∀ j, j ≤ i → j ∈ W) : startAt l i + l i ≤ ∑ j ∈ W, l j := by
  have hi : i ∉ univ.filter (· < i) := by simp
  rw [Nat.add_comm,startAt,← sum_insert hi]
  apply sum_le_sum_of_subset
  intro j hj
  rcases mem_insert.mp hj with rfl|hj
  · exact h _ le_rfl
  · exact h _ (le_of_lt (mem_filter.mp hj).2)

theorem sepPart (n : ℕ) (l : Fin b → ℕ) {i j : Fin b} (hn : i ≠ j) :
    Disjoint (part n l i) (part n l j) := by
  have aux {i j : Fin b} (h : i < j) : startAt l i + l i ≤ startAt l j :=
    partSubset l i fun a ha => mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt ha h⟩
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨hi,hi'⟩ := (mem_filter.mp hx).2
  obtain ⟨hj,hj'⟩ := (mem_filter.mp hy).2
  rcases lt_or_gt_of_ne hn with h|h
  · have := aux h; omega
  · have := aux h; omega

theorem satGives {f : BooleanFn (Fin n)} (h : satBlocks b f) : b ≤ bMax f := by
  obtain ⟨l,_,_,hz,he⟩ := h
  have hh : ∀ i, sensitive f (zeros _) (part n l i) := by
    intro i
    rw [sensitive,he,hz]; decide
  have hi : Function.Injective (part n l) := by
    intro i j hij
    by_contra hn
    have hd := sepPart n l hn
    rw [← hij] at hd
    have hz' : part n l i = ∅ := disjoint_self.mp hd
    have := block_pos (hh i)
    simp [hz'] at this
  have hp : packing f (zeros _) (univ.image (part n l)) := by
    constructor
    · intro B hb
      obtain ⟨i,_,rfl⟩ := mem_image.mp hb
      exact hh i
    · intro B hb C hc hn
      obtain ⟨i,_,rfl⟩ := mem_image.mp hb
      obtain ⟨j,_,rfl⟩ := mem_image.mp hc
      exact sepPart _ _ fun e => hn (congrArg _ e)
  have ht := bLe.mp (le_refl (bMax f)) _ _ hp
  rwa [card_image_of_injective _ hi,card_univ,Fintype.card_fin] at ht

def claim_12 : Prop := ∀ (n b : ℕ) (f : BooleanFn (Fin n)), 0 < b →
    f (zeros _) = false → bAt f (zeros _) = bMax f → b ≤ bMax f →
      ∃ e : Equiv.Perm (Fin n), satBlocks b (renamed e f)

def parityTwo : BooleanFn (Fin 2) := fun w => xor (w 0) (w 1)

theorem refute_claim_12 : ¬ claim_12 := by
  intro h
  have hp : packing parityTwo (zeros _) {{0},{1}} := by
    constructor
    · intro B hb
      simp only [mem_insert,mem_singleton] at hb
      rcases hb with rfl|rfl <;> unfold sensitive <;> decide
    · intro B hb C hc hn
      simp only [mem_coe,mem_insert,mem_singleton] at hb hc
      rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> first | contradiction | decide
  have hs : sMax parityTwo ≤ 2 := sLe.mpr fun w => (card_le_univ _).trans_eq (Fintype.card_fin _)
  have hh := globalCount parityTwo
  rw [Fintype.card_fin] at hh
  have hl : 2 ≤ bAt parityTwo (zeros _) :=
    le_trans (by decide : 2 ≤ ({{0},{1}} : Finset (Finset (Fin 2))).card) (bAtLe.mp le_rfl _ hp)
  have ht := bAtBound parityTwo (zeros _)
  obtain ⟨e,l,_,he,_,hf⟩ := h 2 1 parityTwo (by decide) rfl (by omega) (by omega)
  have hm : l 0 = 2 := by simpa using he
  have h₀ : startAt l 0 = 0 := by simp [startAt]
  have h₁ : part 2 l 0 = univ := by
    apply eq_univ_of_forall
    intro i
    simp [part,h₀,hm]
  have := hf 0
  simp [h₁,renamed,parityTwo,flipBits,zeros] at this

def readFrom (A : Finset X) (e : X → X) (w : Bits X) : Bits X :=
    fun i => if i ∈ A then w (e i) else false

theorem restrictBound (f : BooleanFn X) (A : Finset X) (e : X → X)
    (he : Set.InjOn e A) : sMax (f ∘ readFrom A e) ≤ sMax f := by
  apply sLe.mpr
  intro w
  let W := singles f (readFrom A e w)
  refine le_trans (card_le_card (t := W.image e) ?_) (card_image_le.trans (sAtBound _ _))
  intro j hj
  rw [mem_singles,sensitive,Function.comp_apply,Function.comp_apply] at hj
  by_cases h : ∃ i ∈ A, e i = j
  · obtain ⟨i,hi,rfl⟩ := h
    have hw : readFrom A e (flipBits w {e i}) = flipBits (readFrom A e w) {i} := by
      funext x
      by_cases hx : x ∈ A
      · have heq : e x = e i ↔ x = i := ⟨fun hh => he hx hi hh,fun hh => congrArg _ hh⟩
        simp [readFrom,flipBits,hx,heq]
      · have hn : x ≠ i := by rintro rfl; contradiction
        simp [readFrom,flipBits,hx,hn]
    rw [hw] at hj
    exact mem_image.mpr ⟨i,mem_singles.mpr hj,rfl⟩
  · push Not at h
    have hw : readFrom A e (flipBits w {j}) = readFrom A e w := by
      funext i
      by_cases hi : i ∈ A
      · simp [readFrom,flipBits,hi,h i hi]
      · simp [readFrom,hi]
    exact (hj (congrArg _ hw)).elim

/-- Number a collection of sensitive blocks; no unused coordinate is assumed sensitive. -/
theorem selectBlocks {f : BooleanFn (Fin n)} {D : Finset (Finset (Fin n))}
    (hp : packing f (zeros _) D) (hb : b ≤ D.card) :
    ∃ B : Fin b → Finset (Fin n),
      (∀ i, sensitive f (zeros _) (B i)) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧ (∑ i, (B i).card) ≤ n := by
  obtain ⟨E,hsub,hc⟩ := exists_subset_card_eq hb
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe E).trans hc)).symm
  let B : Fin b → Finset (Fin n) := fun i => (e i).val
  have hd : ∀ i j, i ≠ j → Disjoint (B i) (B j) :=
    fun i j hn => hp.2 (hsub (e i).property) (hsub (e j).property)
      (fun h => hn (e.injective (Subtype.ext h)))
  refine ⟨B,fun i => hp.1 _ (hsub (e i).property),hd,?_⟩
  have hpair : (↑(univ : Finset (Fin b)) : Set (Fin b)).PairwiseDisjoint B :=
    fun i _ j _ hn => hd i j hn
  rw [← card_biUnion hpair]
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem chooseLengths (B : Fin b → Finset (Fin n)) (hb : 0 < b)
    (ht : (∑ i, (B i).card) ≤ n) :
    ∃ l : Fin b → ℕ, (∑ i, l i) = n ∧ ∀ i, (B i).card ≤ l i := by
  let j : Fin b := ⟨0,hb⟩
  let m := n - ∑ i, (B i).card
  refine ⟨fun i => (B i).card + if i = j then m else 0,?_,fun _ => Nat.le_add_right _ _⟩
  rw [sum_add_distrib,sum_eq_single_of_mem j (mem_univ _)
    (f := fun i => if i = j then m else 0) (by intro i _ hi; simp [hi]),ite_eq_left rfl]
  exact Nat.add_sub_of_le ht

theorem intoPart {l : Fin b → ℕ} (hl : (∑ j, l j) = n) (i : Fin b)
    (A : Finset (Fin n)) (ha : A.card ≤ l i) :
    ∃ e : A → Fin n, Function.Injective e ∧ ∀ x, e x ∈ part n l i := by
  let r := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  have hh := partSubset l i (W := univ) (by simp)
  let e : A → Fin n := fun x => ⟨startAt l i + (r x).val,by have := (r x).isLt; omega⟩
  refine ⟨e,?_,?_⟩
  · intro x y he
    apply r.injective
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val he)
  · intro x
    have := (r x).isLt
    exact mem_filter.mpr ⟨mem_univ _,Nat.le_add_right _ _,Nat.add_lt_add_left (lt_of_lt_of_le this ha) _⟩

theorem packIndexes {l : Fin b → ℕ} (hl : (∑ i, l i) = n)
    (B : Fin b → Finset (Fin n)) (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hs : ∀ i, (B i).card ≤ l i) :
    ∃ (A : Finset (Fin n)) (e : Fin n → Fin n), Set.InjOn e A ∧ ∀ i,
      readFrom A e (flipBits (zeros _) (part n l i)) = flipBits (zeros _) (B i) := by
  classical
  choose r hr ht using fun i => intoPart hl i (B i) (hs i)
  let A := univ.biUnion B
  have hA (x : Fin n) (h : x ∈ A) : ∃ i, x ∈ B i := by simpa [A] using h
  let e : Fin n → Fin n := fun x => if h : x ∈ A then
    r (hA x h).choose ⟨x,(hA x h).choose_spec⟩ else x
  have eB : ∀ i x, ∀ h : x ∈ B i, e x = r i ⟨x,h⟩ := by
    intro i x hx
    have hh : x ∈ A := mem_biUnion.mpr ⟨i,mem_univ _,hx⟩
    have he : (hA x hh).choose = i := by
      by_contra hn
      exact disjoint_left.mp (hd _ _ hn) (hA x hh).choose_spec hx
    simp only [e,dite_eq_left hh]
    subst i; rfl
  have eP (i : Fin b) (x : Fin n) (h : x ∈ B i) : e x ∈ part n l i := by
    rw [eB i x h]; exact ht _ _
  refine ⟨A,e,?_,?_⟩
  · intro x hx y hy he
    obtain ⟨i,hi⟩ := hA x hx
    obtain ⟨j,hj⟩ := hA y hy
    have hij : i = j := by
      by_contra hn
      exact disjoint_left.mp (sepPart n l hn) (eP i x hi) (he.symm ▸ eP j y hj)
    subst j
    rw [eB _ _ hi,eB _ _ hj] at he
    exact congrArg Subtype.val (hr i he)
  · intro i
    funext x
    by_cases hx : x ∈ B i
    · have ha : x ∈ A := mem_biUnion.mpr ⟨i,mem_univ _,hx⟩
      simp [readFrom,flipBits,ha,hx,eP i x hx,zeros]
    · by_cases ha : x ∈ A
      · obtain ⟨j,hj⟩ := hA x ha
        have hn : j ≠ i := by rintro rfl; contradiction
        have hh := disjoint_left.mp (sepPart n l hn) (eP j x hj)
        simp [readFrom,flipBits,ha,hx,hh,zeros]
      · simp [readFrom,flipBits,ha,hx,zeros]

theorem usePartition {f : BooleanFn (Fin n)} (hs : sMax f ≤ s) (hb : b ≤ bMax f)
    (h : 0 < b) : ∃ g : BooleanFn (Fin n), sMax g ≤ s ∧ satBlocks b g := by
  obtain ⟨T,q,D,hs',hb',hz,hp,hc⟩ := normalize f
  let v := translate f T q
  have hd : b ≤ D.card := by rw [hc,hb']; exact hb
  obtain ⟨B,hB,hsep,ht⟩ := selectBlocks hp hd
  obtain ⟨l,hl,hle⟩ := chooseLengths B h ht
  obtain ⟨A,e,hinj,hflip⟩ := packIndexes hl B hsep hle
  refine ⟨v ∘ readFrom A e,(restrictBound v A e hinj).trans (hs'.trans_le hs),
    l,fun i => (block_pos (hB i)).trans_le (hle i),hl,?_,?_⟩
  · have hh : readFrom A e (zeros _) = zeros _ := by funext i; simp [readFrom,zeros]
    rw [Function.comp_apply,hh]; exact hz
  · intro i
    rw [Function.comp_apply,hflip]
    have hh := hB i
    rw [sensitive,hz] at hh
    exact Bool.eq_true_of_not_eq_false hh

def claim_13 : Prop := ∀ n s b : ℕ, 0 < b →
    ((∃ f : BooleanFn (Fin n), sMax f ≤ s ∧ b ≤ bMax f) ↔
     ∃ g : BooleanFn (Fin n), sMax g ≤ s ∧ satBlocks b g)

theorem prove_claim_13 : claim_13 := by
  intro n s b h
  exact ⟨fun ⟨_,hs,hb⟩ => usePartition hs hb h,fun ⟨g,hs,hb⟩ => ⟨g,hs,satGives hb⟩⟩

def ones (w : Bits (Fin n)) : Finset (Fin n) := univ.filter fun i => w i = true
def firstBits (w : Bits (Fin n)) (i : ℕ) := (ones w).filter fun a => a.val < i
def entry (w : Bits (Fin n)) (i j : ℕ) : Prop := j ≤ (firstBits w i).card

def matrixRules (w : Bits (Fin n)) (c : ℕ → ℕ → Prop) : Prop :=
  (∀ i, i ≤ n → c i 0) ∧ (∀ i j, i < j → j ≤ n → ¬ c i j) ∧
  (∀ (i : Fin n) (j : ℕ), j ≤ i.val →
    (c (i.val+1) (j+1) ↔ (c i.val j ∧ w i = true) ∨ c i.val (j+1)))

theorem earlyLe (w : Bits (Fin n)) (i : ℕ) : (firstBits w i).card ≤ i := by
  by_cases h : i < n
  · let a : Fin n := ⟨i,h⟩
    have hh : firstBits w i ⊆ Iio a := fun _ hx => mem_Iio.mpr (mem_filter.mp hx).2
    exact (card_le_card hh).trans_eq (Fin.card_Iio a)
  · exact (card_le_univ _).trans ((Fintype.card_fin n).trans_le (by omega))

theorem throughLast (w : Bits (Fin n)) : firstBits w n = ones w :=
  filter_eq_self.mpr fun i _ => i.isLt

theorem stepCount (w : Bits (Fin n)) (i : Fin n) :
    (firstBits w (i.val+1)).card = (firstBits w i.val).card + if w i then 1 else 0 := by
  by_cases hw : w i = true
  · have he : firstBits w (i.val+1) = insert i (firstBits w i.val) := by
      ext j
      by_cases hj : j = i
      · subst j; simp [firstBits,ones,hw]
      · have hn : j.val ≠ i.val := fun h => hj (Fin.ext h)
        simp [firstBits,hj,show j.val < i.val + 1 ↔ j.val < i.val by omega]
    rw [he,card_insert_of_notMem (by simp [firstBits]),ite_eq_left hw]
  · have he : firstBits w (i.val+1) = firstBits w i.val := by
      ext j
      by_cases hj : j = i
      · subst j; simp [firstBits,ones,hw]
      · have hn : j.val ≠ i.val := fun h => hj (Fin.ext h)
        simp [firstBits,show j.val < i.val + 1 ↔ j.val < i.val by omega]
    rw [he,ite_eq_right hw,add_zero]

def claim_14 : Prop := ∀ (n : ℕ) (w : Bits (Fin n)),
  matrixRules w (entry w) ∧ ∀ c, matrixRules w c →
    ∀ i j, i ≤ n → j ≤ n → (c i j ↔ entry w i j)

theorem prove_claim_14 : claim_14 := by
  intro n w
  have h : matrixRules w (entry w) := by
    refine ⟨fun _ _ => Nat.zero_le _,?_,?_⟩
    · intro i j h _
      exact Nat.not_le_of_gt (lt_of_le_of_lt (earlyLe w i) h)
    · intro i j _
      unfold entry
      rw [stepCount]
      by_cases h : w i = true <;> simp [h]
      omega
  refine ⟨h,?_⟩
  intro c hc i
  induction i with
  | zero =>
    rintro (_|j) _ hj
    · exact iff_of_true (hc.1 _ (Nat.zero_le _)) (h.1 _ (Nat.zero_le _))
    · exact iff_of_false (hc.2.1 _ _ (by omega) hj) (h.2.1 _ _ (by omega) hj)
  | succ i ih =>
    intro j hi hj
    by_cases hj' : i+1 < j
    · exact iff_of_false (hc.2.1 _ _ hj' hj) (h.2.1 _ _ hj' hj)
    cases j with
    | zero => exact iff_of_true (hc.1 _ hi) (h.1 _ hi)
    | succ j =>
      let a : Fin n := ⟨i,hi⟩
      have h₁ := hc.2.2 a j (by dsimp [a]; omega)
      have h₂ := h.2.2 a j (by dsimp [a]; omega)
      dsimp only [a] at h₁ h₂
      rw [h₁,h₂,ih j (by omega) (by omega),ih (j+1) (by omega) hj]

def sortedBits (w a : Bits (Fin n)) : Prop :=
  (ones a).card = (ones w).card ∧ ∀ i j, i ≤ j → a j = true → a i = true

def unary (w : Bits (Fin n)) : Bits (Fin n) := fun i => decide (i.val < (ones w).card)

theorem unarySorted (w : Bits (Fin n)) : sortedBits w (unary w) := by
  constructor
  · by_cases h : (ones w).card < n
    · let i : Fin n := ⟨(ones w).card,h⟩
      have hh : ones (unary w) = Iio i := by
        ext j
        rw [ones,mem_filter,mem_Iio,unary,decide_eq_true_eq]
        exact and_iff_right (mem_univ j)
      rw [hh,Fin.card_Iio]
    · have hn : (ones w).card = n := le_antisymm ((card_le_univ _).trans_eq (Fintype.card_fin _))
        (Nat.le_of_not_lt h)
      have he : ones (unary w) = univ := by
        apply eq_univ_of_forall
        intro i
        rw [ones,mem_filter,unary,decide_eq_true_eq,hn]
        exact ⟨mem_univ _,i.isLt⟩
      rw [he,card_univ,Fintype.card_fin,hn]
  · intro i j hij hh
    simp only [unary,decide_eq_true_eq] at hh ⊢
    exact lt_of_le_of_lt hij hh

theorem position {w a : Bits (Fin n)} (h : sortedBits w a) (i : Fin n) :
    a i = true ↔ i.val + 1 ≤ (ones w).card := by
  rw [← h.1]
  constructor
  · intro hi
    have hs : Iic i ⊆ ones a :=
      fun j hj => mem_filter.mpr ⟨mem_univ _,h.2 j i (mem_Iic.mp hj) hi⟩
    exact (Fin.card_Iic i).symm.trans_le (card_le_card hs)
  · intro hh
    by_contra hi
    have hs : ones a ⊆ Iio i := by
      intro j hj
      exact mem_Iio.mpr (lt_of_not_ge fun h' => hi (h.2 _ _ h' (mem_filter.mp hj).2))
    have := (card_le_card hs).trans_eq (Fin.card_Iio i)
    omega

def claim_15 : Prop := ∀ (n : ℕ) (w a : Bits (Fin n)), sortedBits w a →
  ∀ i : Fin n, (a i = true ↔ entry w (i.val+1) n)

def reading_16 : Prop := ∀ (n : ℕ) (w : Bits (Fin n)) (c : ℕ → ℕ → Prop), matrixRules w c →
  (∃ a, sortedBits w a) ∧ ∀ a, sortedBits w a ↔ ∀ i : Fin n, (a i = true ↔ c n (i.val+1))

theorem refute_claim_15 : ¬ claim_15 := by
  intro h
  let w : Bits (Fin 2) := fun i => decide (i = 0)
  have ha : sortedBits w w := by
    refine ⟨rfl,?_⟩
    intro i j hij hj
    simp [w] at hj ⊢
    omega
  have ht := (h 2 w w ha 0).mp (by rfl)
  have h₁ := earlyLe w 1
  change 2 ≤ (firstBits w 1).card at ht
  omega

theorem prove_reading_16 : reading_16 := by
  intro n w c hc
  refine ⟨⟨unary w,unarySorted w⟩,?_⟩
  have hh (i : Fin n) : c n (i.val+1) ↔ i.val+1 ≤ (ones w).card := by
    rw [(prove_claim_14 n w).2 c hc n _ le_rfl i.isLt,entry,throughLast]
  intro a
  constructor
  · exact fun h i => (position h i).trans (hh i).symm
  · intro h
    have he : a = unary w := by
      funext i
      have ht := ((h i).trans (hh i)).trans (position (unarySorted w) i).symm
      exact Bool.eq_iff_iff.mpr ht
    rw [he]
    exact unarySorted w

def neighbours (f : BooleanFn (Fin n)) (w : Bits (Fin n)) : Bits (Fin n) :=
  fun i => f (flipBits w {i})

def testUnary (n s : ℕ) (hs : s < n) (v : Bool) (a : Bits (Fin n)) : Prop :=
  (v = false ∧ a ⟨s,hs⟩ = false) ∨ (v = true ∧ a ⟨n-s-1,by omega⟩ = true)

def claim_17 : Prop := ∀ (n s : ℕ) (hs : s < n) (f : BooleanFn (Fin n))
    (w a : Bits (Fin n)), sortedBits (neighbours f w) a →
    ((singles f w).card ≤ s ↔ testUnary n s hs (f w) a)

theorem prove_claim_17 : claim_17 := by
  intro n s hs f w a ha
  let b := neighbours f w
  have hi := position ha ⟨s,hs⟩
  have hj := position ha ⟨n-s-1,by omega⟩
  change a ⟨s,hs⟩ = true ↔ s+1 ≤ (ones b).card at hi
  change a ⟨n-s-1,by omega⟩ = true ↔ n-s-1+1 ≤ (ones b).card at hj
  cases hf : f w with
  | false =>
    have he : singles f w = ones b := by ext i; simp [singles,ones,b,neighbours,hf]
    rw [he]
    simp only [testUnary, Bool.false_eq_true, false_and, or_false, true_and]
    rw [← Bool.not_eq_true,hi]
    omega
  | true =>
    have he : singles f w = univ.filter (fun i => ¬ b i = true) := by
      ext i; simp [singles,b,neighbours,hf]
    have hc : (ones b).card + (singles f w).card = n := by
      rw [he,ones,card_filter_add_card_filter_not,card_univ,Fintype.card_fin]
    simp only [testUnary,Bool.true_eq_false,false_and,false_or,true_and,hj]
    omega

def proofStep3913_18 : Prop := ∀ (n s : ℕ) (f : BooleanFn (Fin n)),
    (sMax f ≤ s ↔ ∀ w, (singles f w).card ≤ s) ∧
    ∀ hs : s < n, (sMax f ≤ s ↔ ∀ w, ∃ (c : ℕ → ℕ → Prop) (a : Bits (Fin n)),
      matrixRules (neighbours f w) c ∧ (∀ i : Fin n, (a i = true ↔ c n (i.val+1))) ∧
      testUnary n s hs (f w) a)

theorem prove_proofStep3913_18 : proofStep3913_18 := by
  intro n s f
  refine ⟨sLe,?_⟩
  intro hs
  rw [sLe]
  apply forall_congr'
  intro w
  let b := neighbours f w
  constructor
  · intro h
    have hc := (prove_claim_14 n b).1
    have ha := unarySorted b
    exact ⟨entry b,unary b,hc,((prove_reading_16 n b _ hc).2 _).mp ha,
      (prove_claim_17 n s hs f w _ ha).mp h⟩
  · rintro ⟨c,a,hc,ha,ht⟩
    exact (prove_claim_17 n s hs f w a (((prove_reading_16 n b _ hc).2 a).mpr ha)).mpr ht

def claim_19 : Prop := Fintype.card (Bits (Fin 12)) = 2^12 ∧
    Fintype.card (BooleanFn (Fin 12)) = 2^4096

theorem prove_claim_19 : claim_19 := by
  have he : Fintype.card (Bits (Fin 12)) = 2^12 := by
    unfold Bits
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  refine ⟨he,?_⟩
  unfold BooleanFn
  rw [Fintype.card_fun,Fintype.card_bool,he]
  exact congrArg (fun m : ℕ => (2 : ℕ)^m) (by decide : (2 : ℕ)^12 = 4096)

def bitL {m : ℕ} (i : Fin m) : Fin (2*m+1) := ⟨2*i.val,by omega⟩
def bitR {m : ℕ} (i : Fin m) : Fin (2*m+1) := ⟨2*i.val+1,by omega⟩

def claim_20 : Prop := ∀ (m : ℕ) (w : Bits (Grid (2*m+1))),
    let f := anyRow (2*m+1)
    (f w = false → ∀ r,
      (univ.filter fun j => (r,j) ∈ singles f w).card ≤ 1 ∧
      ∀ j, (r,j) ∈ singles f w → ∀ i : Fin m,
        (w (r,bitL i) ≠ w (r,bitR i) ↔ j = bitL i ∨ j = bitR i)) ∧
    (f w = true → ∀ r, goodRow w r → ∀ a ∈ singles f w, a.1 = r)

theorem prove_claim_20 : claim_20 := by
  intro m w
  dsimp only
  constructor
  · intro hw r
    constructor
    · exact card_le_one.mpr fun _ ha _ hb => oneChoice hw (mem_filter.mp ha).2 (mem_filter.mp hb).2
    · intro j hj i
      obtain ⟨p,hp⟩ := newRow hw hj
      have he : slot (bitL i) = slot (bitR i) := by
        apply Fin.ext; simp only [slot,bitL,bitR]; omega
      have ht := Bool.eq_iff_iff.mpr ((hp (bitL i)).trans ((congrArg (· = p) he).to_iff.trans
        (hp (bitR i)).symm))
      have hn : bitL i ≠ bitR i := by simp [bitL,bitR]
      by_cases hl : j = bitL i
      · subst j
        simp [flipBits,hn.symm] at ht
        simp [ht]
      by_cases hr : j = bitR i
      · subst j
        simp [flipBits,hn] at ht
        simp [ht]
      simp [flipBits,Ne.symm hl,Ne.symm hr] at ht
      simp [hl,hr,ht]
  · intro _ r hr a ha
    obtain ⟨j,hj⟩ := mustChange (mem_singles.mp ha) r hr
    rw [← mem_singleton.mp hj]



def claim_3 : Prop := ∀ n : ℕ, Even n → ∀ m : ℕ, n = m^2 →
  let f := allRows m
  2 * bMax f = sMax f ^ 2 ∧ sMax f ^ 2 = n

theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  apply refute_rowsEvenB
  intro k
  exact h ((2*k)^2) ⟨2*k*k, by ring⟩ (2*k) rfl

def claim_8 : Prop := ∀ n s d : ℕ, n ≤ 12 →
  (inTable n s d ↔ s < d ∧ ∃ f : BooleanFn (Fin n), sMax f = s ∧ bMax f = d)

theorem prove_claim_8 : claim_8 := prove_reading_9

def claim_18 : Prop := ∀ (n s : ℕ) (f : BooleanFn (Fin n)),
    (sMax f ≤ s ↔ ∀ w, (singles f w).card ≤ s) ∧
    ∀ hs : s < n, (sMax f ≤ s ↔ ∀ w, ∃ (c : ℕ → ℕ → Prop) (a : Bits (Fin n)),
      matrixRules (neighbours f w) c ∧ (∀ i : Fin n, (a i = true ↔ c (i.val+1) n)) ∧
      testUnary n s hs (f w) a)

theorem refute_claim_18 : ¬ claim_18 := by
  intro h
  let f : BooleanFn (Fin 2) := fun _ => true
  have hs : sMax f ≤ 1 := sLe.mpr (by intro w; simp [singles, f])
  obtain ⟨c,a,hc,ha,ht⟩ := ((h 2 1 f).2 (by decide)).mp hs (fun _ => false)
  have hn : ¬ c 1 2 := hc.2.1 1 2 (by decide) le_rfl
  have hy : a 0 = true := ht.elim (fun e => (Bool.noConfusion e.1)) (fun e => e.2)
  exact hn ((ha 0).mp hy)

end Audit.A4018

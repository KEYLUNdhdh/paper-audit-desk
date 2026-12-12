import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Choose
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false

namespace Audit.A2694

open Finset
open scoped Classical
abbrev VecR (d : ℕ) := Fin d → ℝ
abbrev VecZ (d : ℕ) := Fin d → ℤ
variable {d : ℕ}
def boxAt (a : VecR d) : Set (VecR d) := {x | ∀ j, a j ≤ x j ∧ x j < a j + 1}
def tiles (T : Set (VecR d)) : Prop := ∀ x, ∃! t : VecR d, t ∈ T ∧ x ∈ boxAt t
def stepBy (i : Fin d) (b : ℝ) (x : VecR d) : VecR d := fun j => x j + if j = i then b else 0
def shares (x y : VecR d) : Prop :=
  ∃ i, |x i-y i|=1 ∧ ∀ j, j ≠ i → x j = y j
def freeT (T : Set (VecR d)) : Prop := ∀ a ∈ T, ∀ b ∈ T, ¬ shares a b
def kellerIn (d : ℕ) := ¬ ∃ T : Set (VecR d), tiles T ∧ freeT T
def liftZ (z : VecZ d) : VecR d := fun j => z j
def evenShift (z : VecZ d) (x : VecR d) : VecR d := fun j => x j + 2 * z j
def period2 (T : Set (VecR d)) := ∀ a ∈ T, ∀ z : VecZ d, evenShift z a ∈ T
def residueEq (r a : ℝ) := ∃ z : ℤ, r = a + z
def sDiscrete (s : ℕ) (T : Set (VecR d)) := ∀ j, ∃ U : Finset ℝ, U.card ≤ s ∧
  ∀ t ∈ T, ∃ a ∈ U, residueEq (t j) a
def crossing (T : Set (VecR d)) (i : Fin d) (x t : VecR d) :=
  t ∈ T ∧ ∀ j, j ≠ i → t j ≤ x j ∧ x j < t j+1
def lineGrid (T : Set (VecR d)) (i : Fin d) (x : VecR d) :=
  ∃ a : ℝ, (∀ t, crossing T i x t → residueEq (t i) a) ∧
    ∀ z : ℤ, ∃! t, crossing T i x t ∧ t i = a + z
def replaceT (T : Set (VecR d)) (i : Fin d) (a b : ℝ) : Set (VecR d) :=
  {t | t ∈ T ∧ ¬ residueEq (t i) a} ∪ stepBy i b '' {t | t ∈ T ∧ residueEq (t i) a}

def claim_2 : Prop := ∀ d : ℕ, 1 ≤ d → ∀ x y : VecR d,
    Disjoint (boxAt x) (boxAt y) ↔ ∃ i, 1 ≤ |x i-y i|
theorem prove_claim_2 : claim_2 := by
  intro d _ x y
  rw [Set.disjoint_left]
  constructor
  · intro h
    by_contra! hn
    apply h (a := fun j => max (x j) (y j))
    · intro i
      exact ⟨le_max_left _ _, max_lt (by linarith) (by linarith [(abs_lt.mp (hn i)).1])⟩
    · intro i
      exact ⟨le_max_right _ _, max_lt (by linarith [(abs_lt.mp (hn i)).2]) (by linarith)⟩
  · rintro ⟨i,h⟩ z h1 h2
    apply h.not_gt
    exact abs_lt.mpr ⟨by linarith [(h1 i).2,(h2 i).1],by linarith [(h1 i).1,(h2 i).2]⟩

def claim_3 : Prop := ∀ d : ℕ, 1 ≤ d → kellerIn d
def claim_4 : Prop := ∀ d : ℕ, 1 ≤ d → ∀ T : Set (VecR d), tiles T →
  ∀ (a b : ℝ) (i : Fin d), tiles (replaceT T i a b) ∧
    (freeT T → (∀ t ∈ T, ¬ residueEq (t i) (a+b)) → freeT (replaceT T i a b))
def claim_5 : Prop := ∀ d : ℕ, 1 ≤ d →
  (¬ ∃ T : Set (VecR d), tiles T ∧ period2 T ∧ freeT T) → kellerIn d
def claim_6 : Prop := ∀ d : ℕ, 1 ≤ d → ∀ T : Set (VecR d), tiles T → period2 T → sDiscrete (2^(d-1)) T
def claim_13 : Prop := ∀ d : ℕ, 1 ≤ d → ∀ (T : Set (VecR d)) (i : Fin d),
  tiles T ↔ ∀ x, lineGrid T i x
noncomputable def corner {T : Set (VecR d)} (h : tiles T) (x : VecR d) : VecR d :=
  Classical.choose (h x).exists
theorem atCorner {T : Set (VecR d)} (h : tiles T) (x : VecR d) :
    corner h x ∈ T ∧ x ∈ boxAt (corner h x) := Classical.choose_spec (h x).exists
theorem cornerAt {T : Set (VecR d)} (h : tiles T) {x t : VecR d} (ht : t ∈ T) (hx : x ∈ boxAt t) :
    corner h x = t := (h x).unique (atCorner h x) ⟨ht,hx⟩

theorem lineNext {T : Set (VecR d)} (h : tiles T) (x : VecR d) (i : Fin d) :
    corner h (stepBy i 1 x) i = corner h x i + 1 := by
  let a := corner h x
  let b := corner h (stepBy i 1 x)
  have ha : a ∈ T ∧ x ∈ boxAt a := atCorner h _
  have hb : b ∈ T ∧ stepBy i 1 x ∈ boxAt b := atCorner h _
  have ai := ha.2 i
  have bi := hb.2 i
  simp [stepBy] at bi
  have hstep (c : VecR d) (m : c ∈ T) (hc : ∀ j, j ≠ i → c j ≤ x j ∧ x j < c j + 1)
      (hl : c i ≤ a i+1) (hu : a i+1 < c i+1) :
      c i = a i+1 := by
    have hi : a i+1 ≤ c i := by
      by_contra! hlt
      have hc' : Function.update x i (c i) ∈ boxAt c := by
        intro j
        by_cases hj : j = i
        · subst j; simp
        · simpa [hj] using hc j hj
      have ha' : Function.update x i (c i) ∈ boxAt a := by
        intro j
        by_cases hj : j = i
        · subst j; simp only [Function.update_self]; constructor <;> linarith
        · simpa [hj] using ha.2 j
      have e := (h _).unique ⟨m,hc'⟩ ⟨ha.1,ha'⟩
      exact (ne_of_gt (show c i > a i by linarith)) (congrFun e i)
    exact le_antisymm hl hi
  let u := Function.update x i (a i+1)
  obtain ⟨c,⟨mt,ct⟩,_⟩ := h u
  have ci := ct i
  simp only [u,Function.update_self] at ci
  have off (j) (hj : j ≠ i) : c j ≤ x j ∧ x j < c j + 1 := by simpa [u,hj] using ct j
  have eq := hstep c mt off ci.1 ci.2
  have cu : stepBy i 1 x ∈ boxAt c := by
    intro j
    by_cases hj : j = i
    · subst j; simp [stepBy]; constructor <;> linarith
    · simpa [stepBy,hj] using off j hj
  rw [cornerAt h mt cu,eq]

def claim_14 : Prop := ∀ d : ℕ, 1 ≤ d → ∀ T : Set (VecR d), ∀ h : tiles T,
  ∀ (x : VecZ d) (i : Fin d), corner h (liftZ x) i + 1 = corner h (stepBy i 1 (liftZ x)) i
theorem prove_claim_14 : claim_14 := by
  intro d _ T h x i
  exact (lineNext h _ i).symm

def claim_15 : Prop := ∀ d : ℕ, 1 ≤ d → ∀ T : Set (VecR d), ∀ h : tiles T,
  (∀ (x : VecR d) (i : Fin d), ¬ shares (corner h x) (corner h (stepBy i 1 x))) → freeT T
def claim_20 : Prop := kellerIn 7

def claim_32 : Prop := ∀ d : ℕ, 1 ≤ d → ∀ x y : VecR d,
  shares x y ↔ (∃ i, x = stepBy i 1 y ∨ y = stepBy i 1 x)
theorem prove_claim_32 : claim_32 := by
  intro d _ x y
  constructor
  · rintro ⟨i,hi,h⟩
    refine ⟨i,?_⟩
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hi with h1|h2
    · left; funext j; by_cases hj : j = i
      · subst j; simp [stepBy]; linarith
      · simp [stepBy,hj,h j hj]
    · right; funext j; by_cases hj : j = i
      · subst j; simp [stepBy]; linarith
      · simp [stepBy,hj,h j hj]
  · rintro ⟨i,rfl|rfl⟩ <;> refine ⟨i,by simp [stepBy],?_⟩ <;> intro j hj <;> simp [stepBy,hj]

theorem prove_claim_15 : claim_15 := by
  intro d hd T h e a ha b hb s
  obtain ⟨i,hab|hba⟩ := (prove_claim_32 d hd a b).mp s
  · have hb' : corner h b = b := cornerAt h hb (fun _ => ⟨le_rfl, by linarith⟩)
    have z := e b i
    rw [hb', ← hab,cornerAt h ha (x:=a) (fun _ => ⟨le_rfl,by linarith⟩)] at z
    exact z ((prove_claim_32 d hd _ _).mpr ⟨i,Or.inr hab⟩)
  · have ha' : corner h a = a := cornerAt h ha (fun _ => ⟨le_rfl, by linarith⟩)
    have z := e a i
    rw [ha', ← hba,cornerAt h hb (x:=b) (fun _ => ⟨le_rfl,by linarith⟩)] at z
    exact z s



def integerT (d : ℕ) : Set (VecR d) := Set.range (liftZ (d:=d))
theorem intUnique {a b : ℤ} {x : ℝ} (ha : (a:ℝ) ≤ x ∧ x < a+1)
    (hb : (b:ℝ) ≤ x ∧ x < b+1) : a = b := by
  have h1 : a < b+1 := by exact_mod_cast (show (a:ℝ) < (b:ℝ)+1 from ha.1.trans_lt hb.2)
  have h2 : b < a+1 := by exact_mod_cast (show (b:ℝ) < (a:ℝ)+1 from hb.1.trans_lt ha.2)
  omega

theorem intTiles (d : ℕ) : tiles (integerT d) := by
  intro x
  let z : VecZ d := fun j => ⌊x j⌋
  have hz : x ∈ boxAt (liftZ z) := fun j => ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
  refine ⟨liftZ z, ⟨⟨z,rfl⟩,hz⟩,?_⟩
  rintro t ⟨⟨w,rfl⟩,hw⟩
  have : w = z := funext fun i => intUnique (a:=w i) (b:=z i) (hw i) (hz i)
  rw [this]

def claim_33 : Prop := ∀ d : ℕ, ∀ hd : 1 ≤ d, tiles (integerT d) ∧ period2 (integerT d) ∧
  shares (fun _ : Fin d => 0) (stepBy (d:=d) ⟨0,by omega⟩ 1 (fun _ => 0)) ∧ ¬ freeT (integerT d)
theorem prove_claim_33 : claim_33 := by
  intro d hd
  let i : Fin d := ⟨0,by omega⟩
  let o : VecR d := fun _ => 0
  have h : shares o (stepBy i 1 o) := (prove_claim_32 d hd _ _).mpr ⟨i,Or.inr rfl⟩
  refine ⟨intTiles d,?_,h,?_⟩
  · rintro a ⟨x,rfl⟩ z
    refine ⟨fun j => x j + 2*z j,?_⟩
    funext j
    simp [liftZ,evenShift]
  · intro hf
    apply hf o ⟨fun _ => 0, by ext; simp [liftZ,o]⟩ _ _ h
    refine ⟨fun j => if j = i then 1 else 0,?_⟩
    funext j
    simp [liftZ,stepBy,o]

def claim_34 : Prop := ∀ d : ℕ, 1 ≤ d → ∀ T : Set (VecR d), ∀ h : tiles T, period2 T →
  ∀ x y : VecZ d, corner h (evenShift y (liftZ x)) = evenShift y (corner h (liftZ x))
theorem cornerPeriod {T : Set (VecR d)} (h : tiles T) (hp : period2 T) (x : VecR d) (y : VecZ d) :
    corner h (evenShift y x) = evenShift y (corner h x) := by
  refine cornerAt h (hp _ (atCorner h x).1 y) ?_
  intro j
  have hz := (atCorner h x).2 j
  unfold evenShift
  constructor <;> linarith
theorem prove_claim_34 : claim_34 := by
  intro d _ T h hp x y
  exact cornerPeriod h hp _ _

noncomputable def ceilPt (a : VecR d) : VecZ d := fun j => ⌈a j⌉
theorem ceilIn (a : VecR d) : liftZ (ceilPt a) ∈ boxAt a := by
  intro i
  exact ⟨Int.le_ceil _,Int.ceil_lt_add_one _⟩
theorem ceilUnique (a : VecR d) (z : VecZ d) (hz : liftZ z ∈ boxAt a) : z = ceilPt a := by
  funext i
  have e : a i ≤ (z i : ℝ) ∧ (z i : ℝ) < a i+1 := hz i
  have he : a i ≤ (ceilPt a i : ℝ) ∧ (ceilPt a i : ℝ) < a i+1 := ceilIn a i
  have h1 : z i < ceilPt a i + 1 := by exact_mod_cast (show (z i : ℝ) < (ceilPt a i : ℝ)+1 by linarith)
  have h2 : ceilPt a i < z i + 1 := by exact_mod_cast (show (ceilPt a i : ℝ) < (z i : ℝ)+1 by linarith)
  omega

def claim_58 : Prop := ∀ d : ℕ, 1 ≤ d → ∀ T : Set (VecR d), tiles T →
  (∀ x : VecZ d, ∃! a, a ∈ T ∧ liftZ x ∈ boxAt a) ∧
  (∀ a ∈ T, liftZ (ceilPt a) ∈ boxAt a ∧ ∀ z, liftZ z ∈ boxAt a → z = ceilPt a)
theorem prove_claim_58 : claim_58 := by
  intro d _ T h
  exact ⟨fun x => h _,fun a _ => ⟨ceilIn a,ceilUnique a⟩⟩



theorem stepAdd (i : Fin d) (a b : ℝ) (x : VecR d) :
    stepBy i a (stepBy i b x) = stepBy i (b+a) x := by
  funext j; by_cases hj : j=i <;> simp [stepBy,hj,add_assoc]
theorem stepZero (i : Fin d) (x : VecR d) : stepBy i 0 x = x := by
  ext; simp [stepBy]

theorem lineAlong {T : Set (VecR d)} (h : tiles T) (i : Fin d) (x : VecR d) (n : ℤ) :
    corner h (stepBy i n x) i = corner h x i + n := by
  induction n using Int.induction_on with
  | zero => simp [stepZero]
  | succ k ih =>
    have e := lineNext h (stepBy i k x) i
    rw [stepAdd] at e
    push_cast at *
    rw [e,ih]; ring
  | pred k ih =>
    have e := lineNext h (stepBy i (-((k:ℝ)+1)) x) i
    rw [stepAdd,show -((k:ℝ)+1)+1 = -(k:ℝ) by ring] at e
    push_cast at *
    rw [show -(k:ℝ)-1 = -((k:ℝ)+1) by ring]
    linarith

theorem crossSame {T : Set (VecR d)} {x a b : VecR d} {i : Fin d} (h : tiles T)
    (ha : crossing T i x a) (hb : crossing T i x b)
    (hl : a i < b i + 1) (hu : b i < a i + 1) : a = b := by
  let y := Function.update x i (max (a i) (b i))
  apply (h y).unique
  · refine ⟨ha.1,?_⟩
    intro j
    by_cases hj : j = i
    · subst j; simp [y,hu]
    · simpa [y,hj] using ha.2 j hj
  · refine ⟨hb.1,?_⟩
    intro j
    by_cases hj : j = i
    · subst j; simp [y,hl]
    · simpa [y,hj] using hb.2 j hj

theorem gridAt {T : Set (VecR d)} (h : tiles T) (i : Fin d) (x : VecR d) :
    lineGrid T i x := by
  let a := corner h x i
  let c (n : ℤ) := corner h (stepBy i n x)
  have ch (n : ℤ) : crossing T i x (c n) := by
    refine ⟨(atCorner h _).1,?_⟩
    intro j hj
    have hj' := (atCorner h (stepBy i n x)).2 j
    rw [show stepBy i n x j = x j by simp [stepBy,hj]] at hj'
    exact hj'
  have ci (n : ℤ) : c n i = a+n := lineAlong h i x n
  refine ⟨a,?_,?_⟩
  · intro t ht
    let n : ℤ := ⌊t i-a⌋
    have hl : (n:ℝ) ≤ t i-a := Int.floor_le _
    have hu : t i-a < (n:ℝ)+1 := Int.lt_floor_add_one _
    exact ⟨n,(congrFun (crossSame h ht (ch n) (by linarith [ci n]) (by linarith [ci n])) i).trans (ci n)⟩
  · intro n
    refine ⟨c n,⟨ch n,ci n⟩,?_⟩
    rintro t ⟨ht,eq⟩
    exact crossSame h ht (ch n) (by linarith [ci n]) (by linarith [ci n])

theorem fromGrid {T : Set (VecR d)} (i : Fin d) (h : ∀ x, lineGrid T i x) : tiles T := by
  intro x
  obtain ⟨a,h1,h2⟩ := h x
  let n := ⌊x i - a⌋
  obtain ⟨t,⟨ht,he⟩,u⟩ := h2 n
  have hn : (n:ℝ) ≤ x i - a ∧ x i - a < (n:ℝ)+1 := ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
  refine ⟨t,⟨ht.1,?_⟩,?_⟩
  · intro j
    by_cases hj : j=i
    · subst j; constructor <;> linarith
    · exact ht.2 j hj
  · rintro w ⟨hw,hx⟩
    have hc : crossing T i x w := ⟨hw, fun j _ => hx j⟩
    obtain ⟨z,hz⟩ := h1 w hc
    have heq : z = n := intUnique (x:=x i - a) (by constructor <;> linarith [hx i]) hn
    exact u w ⟨hc,by rw [hz,heq]⟩

theorem prove_claim_13 : claim_13 := by
  intro d _ T i
  exact ⟨fun h => gridAt h i,fromGrid i⟩



theorem residueFlip {r a : ℝ} (h : residueEq r a) : residueEq a r := by
  obtain ⟨z,hz⟩ := h
  exact ⟨-z,by push_cast;linarith⟩
theorem residueTrans {r a b : ℝ} (h : residueEq r a) (g : residueEq a b) : residueEq r b := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨w,hw⟩ := g
  exact ⟨w+z,by push_cast;linarith⟩
theorem faceResidue {u v : VecR d} (h : shares u v) (i : Fin d) : residueEq (u i) (v i) := by
  obtain ⟨j,hj,e⟩ := h
  by_cases hij : i=j
  · subst j
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hj with hp|hp
    · exact ⟨1,by push_cast; linarith⟩
    · exact ⟨-1,by push_cast; linarith⟩
  · exact ⟨0,by simp [e i hij]⟩
theorem replaceFree {T : Set (VecR d)} {i : Fin d} {a b : ℝ} (h : freeT T)
    (ex : ∀ t ∈ T, ¬residueEq (t i) (a+b)) : freeT (replaceT T i a b) := by
  have r (x : VecR d) (hx : residueEq (x i) a) : residueEq (stepBy i b x i) (a+b) := by
    obtain ⟨z,hz⟩ := hx
    exact ⟨z,by simp [stepBy,hz];ring⟩
  intro x hx y hy fs
  rcases hx with ⟨mx,_⟩|⟨u,⟨mu,ru⟩,rfl⟩ <;> rcases hy with ⟨my,_⟩|⟨v,⟨mv,rv⟩,rfl⟩
  · exact h _ mx _ my fs
  · exact ex _ mx (residueTrans (faceResidue fs i) (r v rv))
  · exact ex _ my (residueTrans (residueFlip (faceResidue fs i)) (r u ru))
  · apply h _ mu _ mv
    simpa [shares,stepBy] using fs

theorem prove_claim_4 : claim_4 := by
  intro d _ T h a b i
  refine ⟨fromGrid i ?_,fun f g => replaceFree f g⟩
  intro x
  obtain ⟨c,hc,hu⟩ := gridAt h i x
  let r : ℝ := if residueEq c a then b else 0
  have ht (t : VecR d) (h1 : crossing T i x t) : residueEq (t i) a ↔ residueEq c a :=
    ⟨residueTrans (residueFlip (hc t h1)),residueTrans (hc t h1)⟩
  have fw (t : VecR d) (h1 : crossing T i x t) :
      crossing (replaceT T i a b) i x (stepBy i r t) := by
    constructor
    · by_cases ha : residueEq c a
      · rw [show r=b by simp [r,ha]]
        exact Or.inr ⟨t,⟨h1.1,(ht t h1).mpr ha⟩,rfl⟩
      · rw [show r=0 by simp [r,ha],stepZero]
        exact Or.inl ⟨h1.1,fun e => ha ((ht t h1).mp e)⟩
    · intro j hj
      simpa [stepBy,hj] using h1.2 j hj
  have bw (t : VecR d) (h1 : crossing (replaceT T i a b) i x t) :
      ∃ w, crossing T i x w ∧ t = stepBy i r w := by
    obtain ⟨m,hh⟩ := h1
    rcases m with ⟨hm,ha⟩|⟨w,⟨mw,hw⟩,rfl⟩
    · have e := mt (ht t ⟨hm,hh⟩).mpr ha
      exact ⟨t,⟨hm,hh⟩,by simp [r,e,stepZero]⟩
    · have e : crossing T i x w := ⟨mw,fun j hj => by simpa [stepBy,hj] using hh j hj⟩
      exact ⟨w,e,by simp [r,(ht w e).mp hw]⟩
  refine ⟨c+r,?_,?_⟩
  · intro t hx
    obtain ⟨w,hw,rfl⟩ := bw t hx
    obtain ⟨z,hz⟩ := hc w hw
    exact ⟨z,by simp [stepBy,hz];ring⟩
  · intro z
    obtain ⟨t,⟨ht',he⟩,unique⟩ := hu z
    refine ⟨stepBy i r t,⟨fw t ht',by simp [stepBy,he];ring⟩,?_⟩
    rintro y ⟨hy,eq⟩
    obtain ⟨w,hw,rfl⟩ := bw y hy
    simp [stepBy] at eq
    rw [unique w ⟨hw,by linarith⟩]



theorem prove_claim_6 : claim_6 := by
  intro d _ T h hp i
  let O := { j : Fin d // j ≠ i }
  let u (e : O → Fin 2) : VecR d := fun j => if hj : j ≠ i then ((e ⟨j,hj⟩).val : ℝ) else 0
  let r (e : O → Fin 2) := corner h (u e) i
  refine ⟨univ.image r,?_,?_⟩
  · have hc : Fintype.card O = d-1 := by
      dsimp [O]
      simpa using Fintype.card_subtype_compl (fun j : Fin d => j = i)
    refine (card_image_le).trans ?_
    rw [card_univ,Fintype.card_fun,hc,Fintype.card_fin]
  · intro t ht
    let z := ceilPt t
    let e : O → Fin 2 := fun j => ⟨(z j.val % 2).toNat,by omega⟩
    let y : VecZ d := fun j => z j / 2
    have off (j : Fin d) (hj : j ≠ i) : u e j + 2 * y j = (z j:ℝ) := by
      simp only [u,hj,ne_eq,not_false_eq_true,dif_pos,e,y]
      have hv : (((z j % 2).toNat:ℕ):ℤ)+2*(z j/2) = z j := by omega
      exact_mod_cast hv
    have eq : corner h (liftZ z) = t := cornerAt h ht (ceilIn t)
    refine ⟨r e,mem_image.mpr ⟨e,mem_univ _,rfl⟩,?_⟩
    have hmod : z i % 2 = 0 ∨ z i % 2 = 1 := by omega
    rcases hmod with he|he
    · have e0 : liftZ z = evenShift y (u e) := by
        funext j; by_cases hj : j=i
        · subst j; simp [liftZ,evenShift,u,y]
          exact_mod_cast (show z i = 2*(z i/2) by omega)
        · exact (off j hj).symm
      rw [e0,cornerPeriod h hp] at eq
      exact ⟨2*y i,by rw [← eq]; simp [evenShift,r]⟩
    · have e1 : liftZ z = evenShift y (stepBy i 1 (u e)) := by
        funext j; by_cases hj : j=i
        · subst j; simp [liftZ,evenShift,u,stepBy,y]
          exact_mod_cast (show z i = 1+2*(z i/2) by omega)
        · simpa [liftZ,evenShift,stepBy,hj] using (off j hj).symm
      rw [e1,cornerPeriod h hp] at eq
      exact ⟨1+2*y i,by rw [← eq];simp [evenShift,lineNext,r,add_assoc]⟩



def rowPt (g : ℤ → ℝ) (a b : ℤ) : VecR 2 := fun j => if j = 0 then a + g b else b
def stagger (g : ℤ → ℝ) : Set (VecR 2) := {t | ∃ a b : ℤ, rowPt g a b = t}
noncomputable def halfRows (b : ℤ) := (b:ℝ) / 2
noncomputable def thirdsRows (b : ℤ) := if b % 2 = 0 then halfRows b else halfRows b - 1/6

theorem staggerTiles (g : ℤ → ℝ) : tiles (stagger g) := by
  intro x
  let b := ⌊x 1⌋
  let a := ⌊x 0 - g b⌋
  have hb : (b : ℝ) ≤ x 1 ∧ x 1 < (b : ℝ)+1 := ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
  have ha : (a:ℝ) ≤ x 0 - g b ∧ x 0 - g b < (a:ℝ)+1 := ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
  refine ⟨rowPt g a b,⟨⟨a,b,rfl⟩,?_⟩,?_⟩
  · intro j
    by_cases h : j=0
    · subst j; simp [rowPt]; constructor <;> linarith
    · have e : j=1 := by omega
      simpa [e,rowPt] using hb
  · rintro t ⟨⟨u,v,rfl⟩,hx⟩
    have hv : v = b := intUnique (x:=x 1) (by simpa [rowPt] using hx 1) hb
    subst v
    have hx0 := hx 0
    simp [rowPt] at hx0
    have hu : u = a := intUnique (x:= x 0 - g b) (by constructor <;> linarith) ha
    rw [hu]

def claim_59 : Prop := tiles (stagger halfRows) ∧ ∀ x : VecR 2,
  (∀ t, crossing (stagger halfRows) 0 x t ↔ ∃ a : ℤ, rowPt halfRows a ⌊x 1⌋ = t) ∧
  (∀ b : ℤ, ∃! t, crossing (stagger halfRows) 1 x t ∧ t 1 = b) ∧
  ∀ (b : ℤ) (t u : VecR 2), crossing (stagger halfRows) 1 x t →
    crossing (stagger halfRows) 1 x u → t 1 = b → u 1 = b+1 → |u 0 - t 0| = 1/2
theorem prove_claim_59 : claim_59 := by
  refine ⟨staggerTiles _,?_⟩
  intro x
  have hj : (1 : Fin 2) ≠ 0 := by decide
  have h0 : (0 : Fin 2) ≠ 1 := by decide
  refine ⟨?_,?_,?_⟩
  · intro t
    constructor
    · rintro ⟨⟨a,b,rfl⟩,h⟩
      have hb : b = ⌊x 1⌋ := intUnique (x:=x 1) (by simpa [rowPt] using h 1 hj)
        ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
      exact ⟨a,by rw [hb]⟩
    · rintro ⟨a,rfl⟩
      refine ⟨⟨a,_,rfl⟩,?_⟩
      intro j hn
      have he : j = 1 := by omega
      simp [rowPt,he,Int.floor_le,Int.lt_floor_add_one]
  · intro b
    let y := Function.update x 1 (b:ℝ)
    let h := staggerTiles halfRows
    obtain ⟨t,⟨hm,hx⟩,_⟩ := h y
    have ht := hm
    obtain ⟨a,b',rfl⟩ := ht
    have hb : b'=b := intUnique (x:=b) (by simpa [y,rowPt] using hx 1) (by simp)
    subst b'
    have hc : crossing (stagger halfRows) 1 x (rowPt halfRows a b) :=
      ⟨hm,fun j hj' => by simpa [y,hj'] using hx j⟩
    refine ⟨_,⟨hc,by simp [rowPt]⟩,?_⟩
    rintro u ⟨hu,e⟩
    exact crossSame h hu hc (by simp [rowPt,e]) (by simp [rowPt,e])
  · rintro b t u ⟨⟨a,c,rfl⟩,ht⟩ ⟨⟨a',e,rfl⟩,hu⟩ et eu
    obtain ht0 := ht 0 h0
    obtain hu0 := hu 0 h0
    simp [rowPt,halfRows] at et eu ht0 hu0 ⊢
    subst c
    have l : a-1 ≤ a' := by
      have : (a:ℝ)-2 < a' := by linarith
      have : a-2 < a' := by exact_mod_cast this
      omega
    have r : a' ≤ a := by
      have : (a':ℝ) < a+1 := by linarith
      have : a' < a+1 := by exact_mod_cast this
      omega
    have hor : a'=a ∨ a'=a-1 := by omega
    rw [← one_div (2 : ℝ),abs_eq (by norm_num : (0:ℝ) ≤ 1/2)]
    rcases hor with g|g
    · subst a'; left; linarith
    · subst a'; right; push_cast; linarith

def claim_60 : Prop := tiles (stagger thirdsRows) ∧ ∀ a b c e : ℤ,
  shares (rowPt thirdsRows a b) (rowPt thirdsRows c e) →
  shares (rowPt halfRows a b) (rowPt halfRows c e)
theorem prove_claim_60 : claim_60 := by
  refine ⟨staggerTiles _,?_⟩
  rintro a b c e ⟨i,h,hh⟩
  by_cases hi : i=0
  · subst i
    have he : b=e := by simpa [rowPt] using hh 1 (by decide)
    subst e
    refine ⟨0,by simpa [rowPt] using h,?_⟩
    intro j hj; simp [rowPt,hj]
  · have i1 : i=1 := by omega
    subst i
    have hu := hh 0 (by decide)
    simp [rowPt,thirdsRows,halfRows] at h hu
    rw [abs_eq (by norm_num : (0:ℝ) ≤ 1)] at h
    have lim : -1 < (a:ℝ)-c ∧ (a:ℝ)-c < 1 := by
      split_ifs at hu <;> rcases h with h|h <;> constructor <;> linarith
    have lim' : -1 < a-c ∧ a-c < 1 := by exact_mod_cast lim
    have : a=c := by omega
    subst a
    split_ifs at hu <;> rcases h with h|h <;> exfalso <;> linarith

def claim_61 : Prop := period2 (stagger halfRows)
theorem prove_claim_61 : claim_61 := by
  rintro t ⟨a,b,rfl⟩ z
  refine ⟨a+2*z 0-z 1,b+2*z 1,?_⟩
  funext j
  have h : j = 0 ∨ j = 1 := by omega
  rcases h with rfl|rfl <;> simp [rowPt,halfRows,evenShift] <;> ring



def nearAt (T : Set (VecR d)) (x : VecR d) (i : Fin d) : Set ℝ :=
  {u | ∃ t ∈ T, t i = u ∧ t i ≤ x i ∧ ∃ y ∈ boxAt t, ∀ j, x j ≤ y j ∧ y j ≤ x j+1}
def claim_62 : Prop :=
  ∀ d s : ℕ, 1 ≤ d → 1 ≤ s → ∀ T : Set (VecR d), tiles T → period2 T →
    (sDiscrete s T ↔ ∀ (x : VecR d) (i : Fin d),
      ∃ A : Finset ℝ, A.card ≤ s ∧ nearAt T x i = (A : Set ℝ))

theorem shiftNear {T : Set (VecR d)} (h : tiles T) (hp : period2 T) (i : Fin d)
    {t : VecR d} (ht : t ∈ T) : ∃ a ∈ nearAt T (fun _ => 0) i, residueEq (t i) a := by
  have hpos : ∀ u : VecR d, u ∈ T → -1 < u i → u i ≤ 0 →
      (∀ j, j ≠ i → -1 < u j ∧ u j ≤ 1) → u i ∈ nearAt T (fun _ => 0) i := by
    intro u hu l r hx
    have all (j) : -1 < u j ∧ u j ≤ 1 := by
      by_cases hj : j=i
      · subst j; exact ⟨l,by linarith⟩
      · exact hx j hj
    refine ⟨u,hu,rfl,r,(fun j => max (u j) 0),?_,?_⟩
    · intro j;exact ⟨le_max_left _ _,max_lt (by linarith) (by linarith [(all j).1])⟩
    · intro j;exact ⟨le_max_right _ _,max_le (by simpa using (all j).2) (by norm_num)⟩
  let z : VecZ d := fun j => -⌈(t j-1)/2⌉
  let r := evenShift z t
  have hr := hp t ht z
  have bounds (j) : -1 < r j ∧ r j ≤ 1 := by
    have h1 := Int.ceil_lt_add_one ((t j-1)/2)
    have h2 := Int.le_ceil ((t j-1)/2)
    simp only [r,evenShift,z,Int.cast_neg];constructor <;> linarith
  have hr0 : residueEq (t i) (r i) := residueFlip ⟨2*z i,by simp [r,evenShift]⟩
  by_cases h0 : r i ≤ 0
  · exact ⟨r i,hpos r hr (bounds i).1 h0 (fun j _ => bounds j),hr0⟩
  let u := corner h (stepBy i (-1) r)
  have hu := (atCorner h (stepBy i (-1) r)).1
  have e : r i = u i + 1 := by
    have ee := lineNext h (stepBy i (-1) r) i
    rw [stepAdd,neg_add_cancel,stepZero,cornerAt h hr (x:=r) (fun _ => ⟨le_rfl,by linarith⟩)] at ee
    exact ee

  let k : VecZ d := fun j => if j=i then 0 else -⌈(u j-1)/2⌉
  have ki : evenShift k u i = u i := by simp [evenShift,k]
  have he : ∀ j, j ≠ i → -1 < evenShift k u j ∧ evenShift k u j ≤ 1 := by
    intro j hj
    have h1 := Int.ceil_lt_add_one ((u j-1)/2)
    have h2 := Int.le_ceil ((u j-1)/2)
    simp only [evenShift,k,if_neg hj,Int.cast_neg]
    constructor <;> linarith
  have m : u i ∈ nearAt T (fun _ => 0) i := by
    have eq : evenShift k u i ∈ nearAt T (fun _ => 0) i :=
      hpos _ (hp u hu k) (by rw [ki];linarith) (by rw [ki];linarith [(bounds i).2]) he
    rwa [ki] at eq
  exact ⟨_,m,residueTrans hr0 ⟨1,by push_cast;exact e⟩⟩

theorem prove_claim_62 : claim_62 := by
  intro d s _ _ T h hp
  constructor
  · intro hdis x i
    obtain ⟨A,hcard,hA⟩ := hdis i
    let f (a : ℝ) := a+⌊x i-a⌋
    refine ⟨(A.image f).filter (· ∈ nearAt T x i),
      (card_filter_le _ _).trans (card_image_le.trans hcard),?_⟩
    ext u
    constructor
    · intro hu
      refine mem_filter.mpr ⟨?_,hu⟩
      obtain ⟨t,ht,rfl,hl,y,hy,hx⟩ := hu
      obtain ⟨a,ha,z,hz⟩ := hA t ht
      have eq : ⌊x i-a⌋ = z := Int.floor_eq_iff.mpr ⟨by linarith,by linarith [(hx i).1,(hy i).2]⟩
      exact mem_image.mpr ⟨a,ha,by rw [hz];simp [f,eq]⟩
    · exact fun hu => (mem_filter.mp hu).2
  · intro hs i
    obtain ⟨A,ha,he⟩ := hs (fun _ => 0) i
    refine ⟨A,ha,?_⟩
    intro t ht
    obtain ⟨a,hm,hres⟩ := shiftNear h hp i ht
    exact ⟨a,show a ∈ (A:Set ℝ) by rw [← he]; exact hm,hres⟩

open Finset
open scoped Classical
-- Decode (b,r) as s*b+r, with b in {0,1}, 0 ≤ r < s.
abbrev Digit (s : ℕ) := Fin 2 × Fin s
abbrev KNode (n s : ℕ) := Fin n → Digit s
abbrev KWord (n : ℕ) := Fin n → Fin 2
variable {n s : ℕ}
def decode (x : Digit s) := s*x.1.val+x.2.val
def kEdge (x y : KNode n s) : Prop :=
  (∃ i, (x i).1 ≠ (y i).1 ∧ (x i).2 = (y i).2) ∧
  ∃ i j, i ≠ j ∧ x i ≠ y i ∧ x j ≠ y j
def isK (K : Finset (KNode n s)) := ∀ x ∈ K, ∀ y ∈ K, x ≠ y → kEdge x y
def kFull (n s : ℕ) := ∃ K : Finset (KNode n s), isK K ∧ K.card=2^n
def inScope (s : ℕ) := s=3 ∨ s=4 ∨ s=6
def claim_1 : Prop := ¬ kFull 7 3 ∧ ¬ kFull 7 4 ∧ ¬ kFull 7 6
def firstTwo {s : ℕ} (K : Finset (KNode 7 s)) : Prop :=
  (∃ x ∈ K, decode ∘ x = ![0,0,0,0,0,0,0]) ∧
  ∃ x ∈ K, decode ∘ x = ![s,1,0,0,0,0,0]
def claim_9 : Prop := ∀ s, inScope s → kFull 7 s →
  ∃ K : Finset (KNode 7 s), isK K ∧ K.card=128 ∧ firstTwo K
def claim_11 : Prop := ∀ s, inScope s → kFull 7 s →
  ∃ K : Finset (KNode 7 s), isK K ∧ K.card=128 ∧ firstTwo K ∧
    ∃ x ∈ K, ∃ a b : Fin 2, decode ∘ x = ![s,s+1,a.val,b.val,1,1,1]

theorem digitMeaning (x y : Digit s) :
    (decode x+s=decode y ∨ decode y+s=decode x) ↔ (x.1 ≠ y.1 ∧ x.2=y.2) := by
  have ha : x.1.val=0 ∨ x.1.val=1 := by omega
  have hb : y.1.val=0 ∨ y.1.val=1 := by omega
  rcases ha with a|a <;> rcases hb with b|b <;> simp only [decode,a,b,mul_zero,mul_one] <;> omega

theorem imageK {m t : ℕ} (K : Finset (KNode n s)) (f : KNode n s → KNode m t)
    (hc : isK K) (hi : Function.Injective f)
    (he : ∀ x y, kEdge x y → kEdge (f x) (f y)) :
    isK (K.image f) ∧ (K.image f).card=K.card := by
  refine ⟨?_,card_image_of_injective K hi⟩
  intro x hx y hy hne
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact he _ _ (hc a ha b hb (fun e => hne (congrArg _ e)))

def claim_21 : Prop := ∀ n s : ℕ, 1 ≤ n → 1 ≤ s → ∀ K : Finset (KNode n s), isK K →
    ∃ L : Finset (KNode n (s+1)), isK L ∧ K.card ≤ L.card
theorem prove_claim_21 : claim_21 := by
  intro n s _ _ K hc
  let v : Digit s → Digit (s+1) := fun x => (x.1,x.2.castSucc)
  have hv : Function.Injective v := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simp [v] at h
    simp [h]
  let f : KNode n s → KNode n (s+1) := fun x i => v (x i)
  have hi : Function.Injective f := fun x y h => funext fun i => hv (congrFun h i)
  have he : ∀ x y, kEdge x y → kEdge (f x) (f y) := by
    rintro x y ⟨⟨i,h1,h2⟩,⟨a,b,e,ha,hb⟩⟩
    exact ⟨⟨i,h1,congrArg Fin.castSucc h2⟩,a,b,e,hv.ne ha,hv.ne hb⟩
  obtain ⟨hl,eq⟩ := imageK K f hc hi he
  exact ⟨_,hl,le_of_eq eq.symm⟩

def bitsOf (x : KNode n s) : KWord n := fun j => (x j).1
def claim_25 : Prop := ∀ n s : ℕ, 1 ≤ n → 1 ≤ s →
  Fintype.card (KWord n) = 2^n ∧
  (∀ w : KWord n, ∃ x : KNode n s, bitsOf x = w) ∧
  (∀ x : KNode n s, ∃! w : KWord n, ∀ i, ∃ k : Fin s, decode (x i) = s*(w i).val+k.val) ∧
  (∀ x y : KNode n s, bitsOf x = bitsOf y → ¬ kEdge x y) ∧
  (∀ K : Finset (KNode n s), isK K → K.card ≤ 2^n)
theorem sameBlock (x y : KNode n s) (h : bitsOf x = bitsOf y) : ¬ kEdge x y := by
  rintro ⟨⟨i,hi,_⟩,_⟩
  exact hi (congrFun h i)
theorem injBits (K : Finset (KNode n s)) (h : isK K) : Set.InjOn bitsOf (K:Set (KNode n s)) := by
  intro a ha b hb e
  exact Classical.byContradiction fun hne => sameBlock _ _ e (h a ha b hb hne)
theorem prove_claim_25 : claim_25 := by
  intro n s _ hs
  have hcard : Fintype.card (KWord n) = 2^n := by simp [KWord,Fintype.card_fun]
  refine ⟨hcard,fun w => ⟨fun j => (w j,⟨0,hs⟩),rfl⟩,?_,sameBlock,?_⟩
  · intro x
    refine ⟨bitsOf x,fun i => ⟨(x i).2,rfl⟩,?_⟩
    intro w hw
    funext j
    obtain ⟨k,hk⟩ := hw j
    have hj : (w j).val = 0 ∨ (w j).val = 1 := by omega
    have hi : (x j).1.val = 0 ∨ (x j).1.val = 1 := by omega
    change w j = (x j).1
    rcases hj with h1|h1 <;> rcases hi with h2|h2 <;>
      simp only [decode,h1,h2,mul_zero,mul_one] at hk <;> omega
  · intro K h
    rw [← card_image_iff.mpr (injBits K h),← hcard]
    exact card_le_univ _

def transversalK (f : KWord n → KNode n s) : Prop :=
  (∀ w, bitsOf (f w) = w) ∧ (∀ a b, a ≠ b → kEdge (f a) (f b))
def claim_27 : Prop := ∀ n s : ℕ, 1 ≤ n → 1 ≤ s →
  (kFull n s ↔ ∃ f : KWord n → KNode n s, transversalK f)
theorem prove_claim_27 : claim_27 := by
  intro n s _ _
  have hn : Fintype.card (KWord n)=2^n := by simp [KWord,Fintype.card_fun]
  constructor
  · rintro ⟨K,hc,hu⟩
    have he : K.image bitsOf = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_image_iff.mpr (injBits K hc),card_univ,hn,hu]
    have ex : ∀ w : KWord n, ∃ x ∈ K, bitsOf x = w := fun w =>
      mem_image.mp (by rw [he];simp)
    choose f hf hi using ex
    refine ⟨f,hi,fun a b hab => hc _ (hf a) _ (hf b) ?_⟩
    intro eq
    exact hab ((hi a).symm.trans ((congrArg bitsOf eq).trans (hi b)))
  · rintro ⟨f,hi,he⟩
    have hinj : Function.Injective f := Function.LeftInverse.injective (g:=bitsOf) hi
    refine ⟨univ.image f,?_,by rw [card_image_of_injective _ hinj,card_univ,hn]⟩
    intro x hx y hy e
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact he a b (fun h => e (congrArg _ h))



def matched (t : Equiv.Perm (Digit s)) := ∃ f : Equiv.Perm (Fin s),
  ∀ x : Digit s, (t x).2 = f x.2
theorem matchOpp {t : Equiv.Perm (Digit s)} (h : matched t) (x y : Digit s) :
   ((t x).1 ≠ (t y).1 ∧ (t x).2 = (t y).2) ↔ (x.1 ≠ y.1 ∧ x.2=y.2) := by
  obtain ⟨f,hf⟩ := h
  have eq : (t x).2=(t y).2 ↔ x.2=y.2 := by rw [hf,hf,f.injective.eq_iff]
  constructor
  · rintro ⟨ne,e⟩
    exact ⟨fun k => ne (congrArg Prod.fst (congrArg t (Prod.ext k (eq.mp e)))),eq.mp e⟩
  · rintro ⟨ne,e⟩
    exact ⟨fun k => ne (congrArg Prod.fst (t.injective (Prod.ext k (eq.mpr e)))),eq.mpr e⟩

def claim_29 : Prop := ∀ n s : ℕ, 1 ≤ n → 1 ≤ s → ∀ σ : Equiv.Perm (Fin n),
  ∀ τ : Fin n → Equiv.Perm (Digit s), (∀ i, matched (τ i)) →
  let f := fun (x : KNode n s) (i : Fin n) => τ i (x (σ i))
  Function.Bijective f ∧ (∀ x y, kEdge (f x) (f y) ↔ kEdge x y) ∧
  ∀ K : Finset (KNode n s), isK K → isK (K.image f) ∧ (K.image f).card=K.card

theorem permBack {m : ℕ} (σ : Equiv.Perm (Fin m)) (τ : Fin m → Equiv.Perm (Digit s))
    (h : ∀ i, matched (τ i)) (x y : KNode m s)
    (e : kEdge (fun i => τ i (x (σ i))) (fun i => τ i (y (σ i)))) : kEdge x y := by
  obtain ⟨⟨i,hi⟩,a,b,ab,ha,hb⟩ := e
  exact ⟨⟨σ i,(matchOpp (h i) _ _).mp hi⟩,σ a,σ b,σ.injective.ne ab,
    fun eq => ha (congrArg (τ a) eq),fun eq => hb (congrArg (τ b) eq)⟩
theorem prove_claim_29 : claim_29 := by
  intro n s _ _ σ τ h f
  have hi : Function.Injective f := by
    intro a b e
    funext j
    obtain ⟨i,rfl⟩ := σ.surjective j
    exact (τ i).injective (congrFun e i)
  have fw : ∀ x y, kEdge x y → kEdge (f x) (f y) := by
    rintro x y ⟨⟨i,hi'⟩,a,b,ab,ha,hb⟩
    obtain ⟨i,rfl⟩ := σ.surjective i
    obtain ⟨a,rfl⟩ := σ.surjective a
    obtain ⟨b,rfl⟩ := σ.surjective b
    exact ⟨⟨i,(matchOpp (h i) _ _).mpr hi'⟩,a,b,fun e => ab (congrArg _ e),
      (τ a).injective.ne ha,(τ b).injective.ne hb⟩
  exact ⟨⟨hi,Finite.surjective_of_injective hi⟩,
    fun x y => ⟨permBack σ τ h x y,fw x y⟩,fun K hc => imageK K f hc hi fw⟩

def claim_28 : Prop :=
  let p : Fin 6 → Fin 6 := ![2,4,3,5,1,0]
  let rev : Fin 6 → Fin 6 := ![2,1,0,5,4,3]
  let swaps : Fin 6 → Fin 6 := ![3,4,2,0,1,5]
  (∀ i, p i = swaps (rev i)) ∧
    (∀ i j, p i = p j → i=j) ∧ (∀ i : Fin 3, (p ⟨i.val,by omega⟩).val + 3 = (p ⟨i.val+3,by omega⟩).val ∨ (p ⟨i.val+3,by omega⟩).val + 3 = (p ⟨i.val,by omega⟩).val)
theorem prove_claim_28 : claim_28 := by
  unfold claim_28
  decide +kernel



def claim_26 : Prop :=
  let coords (u : KWord 2) (a b : Fin 2) :=
    (decode (s:=2) (u 0,a),decode (s:=2) (u 1,b))
  let listing (u : KWord 2) := [coords u 0 0,coords u 0 1,coords u 1 0,coords u 1 1]
  listing ![0,0] = [(0,0),(0,1),(1,0),(1,1)] ∧
  listing ![0,1] = [(0,2),(0,3),(1,2),(1,3)] ∧
  listing ![1,0] = [(2,0),(2,1),(3,0),(3,1)] ∧
  listing ![1,1] = [(2,2),(2,3),(3,2),(3,3)]
theorem prove_claim_26 : claim_26 := by
  unfold claim_26
  decide +kernel


abbrev Lit := ℕ × Bool
abbrev Clause := Finset Lit
abbrev Formula := Finset Clause
def negLit (l : Lit) : Lit := (l.1,!l.2)
def sat (F : Formula) : Prop := ∃ f : ℕ → Bool, ∀ c ∈ F, ∃ a ∈ c, f a.1 = a.2
def claim_30 : Prop :=
  ∀ (n : ℕ) (F : ℕ → Formula) (C : ℕ → Clause), 1 ≤ n →
    (∀ j, j < n → F (j+1) = insert (C j) (F j) ∧ (sat (F j) ↔ sat (F (j+1)))) →
    C (n-1) = ∅ → ¬ sat (F 0)

def tautCls (C : Clause) : Prop := ∃ l ∈ C, negLit l ∈ C
def blockedAt (F : Formula) (C : Clause) (p : Lit) : Prop :=
  p ∈ C ∧ ∀ D ∈ F, negLit p ∈ D → tautCls ((C.erase p) ∪ D.erase (negLit p))
def reverseProtection : Prop :=
  ∀ (x y z : ℕ), x ≠ y → x ≠ z → y ≠ z →
  let xy : Clause := {(z,false),(x,true),(y,true)}
  let nn : Clause := {(z,false),(x,false),(y,false)}
  ∀ F : Formula, xy ∈ F → nn ∈ F →
    (∀ C ∈ F, (z,false) ∈ C → C = xy ∨ C = nn) →
    blockedAt F {(z,true),(x,true),(y,false)} (z,true) ∧
    blockedAt F {(z,true),(x,false),(y,true)} (z,true)

theorem prove_claim_30 : claim_30 := by
  intro n F C hn h he h0
  have reach (i : ℕ) (hi : i ≤ n) : sat (F i) := by
    induction i with
    | zero => exact h0
    | succ i ih => exact (h i hi).2.mp (ih (by omega))
  obtain ⟨a,ha⟩ := reach (n-1+1) (by omega)
  have hm : ∅ ∈ F (n-1+1) := by rw [(h (n-1) (by omega)).1,he];simp
  obtain ⟨l,hl,_⟩ := ha _ hm
  exact notMem_empty l hl

def oneHot (x : Fin s → Prop) := (∃ k, x k) ∧ ∀ k l, k<l → ¬x k ∨ ¬x l
def claim_35 : Prop := ∀ n s : ℕ, 1 ≤ n → 1 ≤ s →
   ∀ (x : KWord n → Fin n → Fin s → Prop) i j, oneHot (x i j) ↔ ∃! k, x i j k
theorem prove_claim_35 : claim_35 := by
  intro n s _ _ x i j
  constructor
  · rintro ⟨⟨k,hk⟩,h⟩
    refine ⟨k,hk,?_⟩
    intro l hl
    rcases lt_trichotomy l k with u|u|u
    · exact ((h l k u).resolve_left (not_not.mpr hl) hk).elim
    · exact u
    · exact ((h k l u).resolve_left (not_not.mpr hk) hl).elim
  · rintro ⟨k,hk,h⟩
    exact ⟨⟨k,hk⟩, fun a b e => or_iff_not_imp_left.mpr fun ha hb =>
      e.ne ((h a (not_not.mp ha)).trans (h b hb).symm)⟩

theorem reverseOk : reverseProtection := by
  intro x y z hxy hxz hyz xy nn F _ _ h
  constructor
  · refine ⟨by simp,?_⟩
    intro D hd hn
    rcases h D hd hn with rfl|rfl
    · exact ⟨(y,false),by simp [hyz],by simp [negLit,xy,hyz]⟩
    · exact ⟨(x,true),by simp [hxz],by simp [negLit,nn,hxz]⟩
  · refine ⟨by simp,?_⟩
    intro D hd hn
    rcases h D hd hn with rfl|rfl
    · exact ⟨(x,false),by simp [hxz],by simp [negLit,xy,hxz]⟩
    · exact ⟨(y,true),by simp [hyz],by simp [negLit,nn,hyz]⟩

abbrev KCoding (n s : ℕ) := KWord n → Fin n → Fin s
abbrev AuxY (n s : ℕ) := KWord n → KWord n → Fin n → Fin s → Prop
abbrev AuxZ (n : ℕ) := KWord n → KWord n → Fin n → Prop
def hmOne (u v : KWord n) (j : Fin n) := u j ≠ v j ∧ ∀ i, i ≠ j → u i=v i
def decodedRow (f : KCoding n s) (w : KWord n) : KNode n s := fun j => (w j,f w j)
def twoPlaces (f : KCoding n s) :=
  ∀ u v, u ≠ v → ∃ i j, i ≠ j ∧ decodedRow f u i ≠ decodedRow f v i ∧ decodedRow f u j ≠ decodedRow f v j
def yNeeded (f : KCoding n s) :=
  ∀ u v j, hmOne u v j → ∃ h, h ≠ j ∧ ∃ k, ¬ (f u h = k ↔ f v h = k)
def yForward (f : KCoding n s) (y : AuxY n s) := ∀ u v j, hmOne u v j →
  (∀ h, h ≠ j → ∀ k, (¬ y u v h k ∨ f u h = k ∨ f v h = k) ∧
    (¬ y u v h k ∨ f u h ≠ k ∨ f v h ≠ k)) ∧ (∃ h, h ≠ j ∧ ∃ k, y u v h k)
def yBackward (f : KCoding n s) (y : AuxY n s) := ∀ u v j, hmOne u v j →
  ∀ h, h ≠ j → ∀ k, (y u v h k ∨ f u h = k ∨ f v h ≠ k) ∧
    (y u v h k ∨ f u h ≠ k ∨ f v h = k)
def claim_36 : Prop := reverseProtection ∧
  (∀ x y z : Prop, ((¬ z ∨ x ∨ y) ∧ (¬ z ∨ ¬ x ∨ ¬ y)) ↔ (z → ¬ (x ↔ y))) ∧
  ∀ n s : ℕ, 1 ≤ n → 1 ≤ s → ∀ f : KCoding n s,
    (twoPlaces f ↔ yNeeded f) ∧ (yNeeded f ↔ ∃ y, yForward f y) ∧
    ((∃ y, yForward f y) ↔ ∃ y, yForward f y ∧ yBackward f y) ∧
    ∀ j : Fin n, ((univ.erase j) ×ˢ (univ : Finset (Fin s))).card = s*(n-1)

theorem twoIff (f : KCoding n s) : twoPlaces f ↔ yNeeded f := by
  constructor
  · intro t u v j e
    have ne : u ≠ v := fun eq => e.1 (congrFun eq j)
    obtain ⟨i,k,hik,hi,hk⟩ := t u v ne
    have aux (l) (hl : l ≠ j) (hd : decodedRow f u l ≠ decodedRow f v l) :
        ∃ r, ¬(f u l = r ↔ f v l = r) := by
      refine ⟨f u l,fun eq => hd (Prod.ext (e.2 l hl) (eq.mp rfl).symm)⟩
    by_cases he : i=j
    · subst i; exact ⟨k,Ne.symm hik,aux k (Ne.symm hik) hk⟩
    · exact ⟨i,he,aux i he hi⟩
  · intro y u v ne
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
    refine ⟨j,?_⟩
    have h1 : decodedRow f u j ≠ decodedRow f v j := fun eq => hj (congrArg Prod.fst eq)
    by_cases hh : ∀ k, k≠j → u k=v k
    · obtain ⟨l,hl,k,hk⟩ := y u v j ⟨hj,hh⟩
      refine ⟨l,Ne.symm hl,h1,fun eq => hk ?_⟩
      have eq' : f u l = f v l := congrArg Prod.snd eq
      rw [eq']
    · push Not at hh
      obtain ⟨l,hl,hd⟩ := hh
      exact ⟨l,Ne.symm hl,h1,fun e => hd (congrArg Prod.fst e)⟩

theorem prove_claim_36 : claim_36 := by
  refine ⟨reverseOk,by intros;tauto,?_⟩
  intro n s _ _ f
  have toY : yNeeded f → ∃ y, yForward f y ∧ yBackward f y := by
    intro e
    exact ⟨fun u v h k => ¬ (f u h=k ↔ f v h=k),
      fun u v j hh => ⟨fun _ _ _ => by tauto,e u v j hh⟩,fun _ _ _ _ _ _ _ => by tauto⟩
  have fromY : (∃ y, yForward f y) → yNeeded f := by
    rintro ⟨y,hy⟩ u v j e
    obtain ⟨hh,i,hi,k,hk⟩ := hy u v j e
    have := hh i hi k
    exact ⟨i,hi,k,by tauto⟩
  refine ⟨twoIff f,⟨fun e => (toY e).imp (fun _ v => v.1),fromY⟩,
    ⟨fun e => toY (fromY e),fun e => e.imp (fun _ v => v.1)⟩,?_⟩
  intro j
  simp [card_erase_of_mem,mul_comm]


def zFilled (f : KCoding n s) (z : AuxZ n) := ∀ u v, u ≠ v →
  (∀ j, decodedRow f u j ≠ decodedRow f v j → ∀ k,
    (¬ z u v j ∨ f u j = k ∨ f v j ≠ k) ∧ (¬ z u v j ∨ f u j ≠ k ∨ f v j=k)) ∧
  ∃ j, decodedRow f u j ≠ decodedRow f v j ∧ z u v j
def gapAt (f : KCoding n s) (u v : KWord n) (j : Fin n) :=
  decode (decodedRow f u j)+s = decode (decodedRow f v j) ∨
  decode (decodedRow f v j)+s = decode (decodedRow f u j)
def gaps (f : KCoding n s) := ∀ u v, u ≠ v → ∃ j, gapAt f u v j
def claim_37 : Prop :=
  (∀ x y z : Prop, ((¬ z ∨ x ∨ ¬ y) ∧ (¬ z ∨ ¬ x ∨ y)) ↔ (z → (x ↔ y))) ∧
  ∀ n s : ℕ, 1 ≤ n → 1 ≤ s → ∀ f : KCoding n s,
  (∀ u v j, gapAt f u v j → decodedRow f u j ≠ decodedRow f v j ∧
    ∀ k, f u j = k ↔ f v j = k) ∧ (gaps f ↔ ∃ z, zFilled f z)

theorem gapIff (f : KCoding n s) (u v : KWord n) (j : Fin n) :
    gapAt f u v j ↔ (u j ≠ v j ∧ f u j=f v j) := digitMeaning _ _
theorem gapImp (f : KCoding n s) (u v : KWord n) (j : Fin n) (e : gapAt f u v j) :
    decodedRow f u j ≠ decodedRow f v j ∧ ∀ k, f u j=k ↔ f v j=k := by
  obtain ⟨h,t⟩ := (gapIff f u v j).mp e
  exact ⟨fun eq => h (congrArg Prod.fst eq),fun k => by rw [t]⟩
theorem prove_claim_37 : claim_37 := by
  refine ⟨by intros;tauto,?_⟩
  intro n s _ _ f
  refine ⟨gapImp f,?_,?_⟩
  · intro h
    refine ⟨gapAt f,?_⟩
    intro u v hp
    obtain ⟨j,hj⟩ := h u v hp
    refine ⟨?_,j,(gapImp f u v j hj).1,hj⟩
    intro l _ k
    by_cases hl : gapAt f u v l
    · have := (gapImp f u v l hl).2 k
      tauto
    · tauto
  · rintro ⟨z,hz⟩ u v ne
    obtain ⟨h,j,hd,ht⟩ := hz u v ne
    have hu : f u j = f v j := by
      have := h j hd (f v j)
      exact ((this.1.resolve_left (not_not.mpr ht)).resolve_right (not_not.mpr rfl))
    exact ⟨j,(gapIff _ _ _ _).mpr ⟨fun e => hd (Prod.ext e hu),hu⟩⟩

def cliqueEncoding (n s : ℕ) := ∃ (X : KWord n → Fin n → Fin s → Prop)
    (f : KCoding n s) (y : AuxY n s) (z : AuxZ n),
  (∀ w j k, X w j k ↔ f w j = k) ∧ (∀ w j, oneHot (X w j)) ∧ yForward f y ∧ zFilled f z
def claim_38 : Prop := ∀ n s : ℕ, 1 ≤ n → 1 ≤ s → (kFull n s ↔ cliqueEncoding n s)
theorem prove_claim_38 : claim_38 := by
  intro n s hn hs
  rw [prove_claim_27 n s hn hs]
  constructor
  · rintro ⟨g,hw,he⟩
    let f : KCoding n s := fun w j => (g w j).2
    have eq : decodedRow f = g := by
      funext w j
      exact Prod.ext (congrFun (hw w).symm j) rfl
    have h2 : twoPlaces f := by
      intro u v ne; rw [eq]; exact (he u v ne).2
    have hg : gaps f := by
      intro u v ne
      obtain ⟨j,hj⟩ := (he u v ne).1
      refine ⟨j,?_⟩
      unfold gapAt; rw [eq];exact (digitMeaning _ _).mpr hj
    obtain ⟨y,hy⟩ := (prove_claim_36.2.2 n s hn hs f).2.1.mp ((twoIff f).mp h2)
    obtain ⟨z,hz⟩ := (prove_claim_37.2 n s hn hs f).2.mp hg
    refine ⟨fun w j k => f w j=k,f,y,z,fun _ _ _ => Iff.rfl,?_,hy,hz⟩
    intro w j
    exact (prove_claim_35 n s hn hs (fun w j k => f w j=k) w j).mpr
      ⟨f w j,rfl,fun _ h => h.symm⟩
  · rintro ⟨X,f,y,z,_,_,hy,hz⟩
    refine ⟨decodedRow f,fun _ => rfl,?_⟩
    intro u v ne
    have ht := (twoIff f).mpr ((prove_claim_36.2.2 n s hn hs f).2.1.mpr ⟨y,hy⟩)
    obtain ⟨j,hj⟩ := ((prove_claim_37.2 n s hn hs f).2.mpr ⟨z,hz⟩) u v ne
    exact ⟨⟨j,(gapIff f u v j).mp hj⟩,ht u v ne⟩

open Finset
-- Each consecutive pair of bits is a color, low pair first.
-- A complementary color changes the upper bit without changing the lower.
-- With 21845 = 0x5555, spreadDiff marks coordinates that differ at all.
def spreadDiff (m : ℕ) := (m ||| (m >>> 1)) &&& 21845
def hasComplement (m : ℕ) := (((m >>> 1) &&& (21845 ^^^ (m &&& 21845))) &&& 21845) != 0
def linkedDice (x y : ℕ) : Bool :=
  let m := x ^^^ y
  let u := spreadDiff m
  hasComplement m && (u &&& (u-1) != 0)
def diceList : List ℕ := [
  0, 6, 5448, 21534, 1381, 17767, 17772, 17470, 20865, 20611, 4568, 20874, 224, 230, 5624, 21678,
  513, 22083, 5912, 522, 18272, 18278, 1848, 18030, 4997, 21203, 21389, 21387, 737, 22259, 6056, 746,
  2112, 2118, 7512, 23566, 19809, 19555, 3384, 19818, 6613, 22999, 23004, 22670, 2288, 2294, 7608, 23790,
  2625, 24147, 7944, 2634, 3941, 20019, 20333, 20331, 23504, 23510, 7048, 23262, 2801, 24243, 8168, 2810,
  8208, 8214, 13576, 29790, 25905, 25651, 9576, 25914, 12677, 29063, 29068, 28894, 8352, 8358, 13800, 29886,
  8721, 30211, 14168, 8730, 10037, 26211, 26429, 26427, 29568, 29574, 13272, 29326, 8865, 30435, 14264, 8874,
  10320, 10326, 15640, 31822, 11573, 27959, 27964, 27758, 31185, 30931, 14728, 31194, 10416, 10422, 15784, 31998,
  10833, 32275, 16200, 10842, 28464, 28470, 12136, 28222, 15317, 31363, 31709, 31707, 10929, 32419, 16376, 10938,
  38165, 32775, 32780, 54350, 34101, 50275, 50541, 50539, 53632, 53638, 37256, 53470, 38309, 32999, 33004, 54526,
  38725, 54803, 33293, 33291, 51041, 50739, 34664, 51050, 37845, 54151, 54156, 53902, 38901, 54947, 33517, 33515,
  40197, 34887, 34892, 56414, 52576, 52582, 36200, 52286, 39301, 55507, 55773, 55771, 40421, 35063, 35068, 56510,
  40789, 56835, 35405, 35403, 36661, 53095, 53100, 52846, 56273, 55939, 39896, 56282, 40885, 57059, 35581, 35579,
  46421, 40983, 40988, 62478, 58672, 58678, 42296, 58478, 45525, 61571, 61837, 61835, 46517, 41127, 41132, 62702,
  46853, 63059, 41501, 41499, 42853, 59191, 59196, 58942, 62337, 62163, 45960, 62346, 47077, 63155, 41645, 41643,
  48453, 43095, 43100, 64542, 44389, 60467, 60733, 60731, 63952, 63958, 47576, 63630, 48629, 43191, 43196, 64686,
  48917, 65091, 43613, 43611, 61233, 61027, 44856, 61242, 48005, 64471, 64476, 64222, 49061, 65267, 43709, 43707
  ]

def claim_57 : Prop := diceList.length = 256 ∧ (∀ n ∈ diceList, n < 4^8) ∧
  diceList.Pairwise (fun x y => linkedDice x y = true)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem prove_claim_57 : claim_57 := by
  unfold claim_57
  decide +kernel

def fig2Edges : List (ℕ × ℕ × ℕ × ℕ) := [
  (2,0,3,2), (1,2,2,0), (0,1,2,3), (0,1,2,2), (1,3,2,1), (1,3,3,2), (2,3,3,1), (1,2,3,1), (0,3,2,2), (0,3,2,1), (0,0,2,3), (0,0,3,2), (0,0,2,2), (0,0,1,2), (0,0,2,1), (0,2,2,0), (0,1,3,3), (1,3,3,0), (1,0,3,1), (0,3,1,1), (0,1,2,0), (0,1,1,3), (1,3,3,1), (0,3,3,1), (0,3,2,0), (0,2,3,0), (1,1,3,0), (1,1,3,3), (1,0,3,3), (0,2,1,0), (0,2,2,3), (0,2,2,1), (2,1,3,3), (1,2,3,3), (1,2,3,0), (2,2,3,0), (1,0,2,2), (1,0,3,2), (1,1,3,2), (1,1,2,3)]
def claim_24 : Prop :=
  fig2Edges.length = 40 ∧ fig2Edges.Nodup ∧
  (∀ p ∈ fig2Edges, p.1 < 4 ∧ p.2.1 < 4 ∧ p.2.2.1 < 4 ∧ p.2.2.2 < 4 ∧
     (p.1 < p.2.2.1 ∨ (p.1 = p.2.2.1 ∧ p.2.1 < p.2.2.2))) ∧
  ∀ a b c d : Fin 4,
   ((a.val,b.val,c.val,d.val) ∈ fig2Edges ∨ (c.val,d.val,a.val,b.val) ∈ fig2Edges) ↔
     a ≠ c ∧ b ≠ d ∧ (a.val+2=c.val ∨ c.val+2=a.val ∨ b.val+2=d.val ∨ d.val+2=b.val)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5000 in
set_option synthInstance.maxSize 512 in
theorem prove_claim_24 : claim_24 := by
  unfold claim_24
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

open Finset
open scoped Classical

abbrev BitRow (n : ℕ) := Fin n → Fin 2
-- Unordered pairs at Hamming distance one: differing place and common remaining bits.
abbrev Neighbor (n : ℕ) := Fin n × BitRow (n-1)
-- At a fixed opposite-bit position order the pair by the bit 0 first, 1 second.
abbrev CrossBit (n : ℕ) := Fin n × BitRow (n-1) × BitRow (n-1)
noncomputable def xCount (n s : ℕ) := Fintype.card (BitRow n × Fin n × Fin s)
noncomputable def yCount (n s : ℕ) := Fintype.card (Neighbor n × Fin (n-1) × Fin s)
noncomputable def zCount (n : ℕ) := Fintype.card (CrossBit n)
noncomputable def oneCount (n s : ℕ) := Fintype.card (BitRow n × Fin n) *
    (1+((univ : Finset (Fin s)).powersetCard 2).card)
noncomputable def threeCount (n s : ℕ) := 2*yCount n s
noncomputable def fourCount (n : ℕ) := Fintype.card (Neighbor n)
noncomputable def fiveCount (n s : ℕ) := 2*s*zCount n
noncomputable def sixCount (n : ℕ) := ((univ : Finset (BitRow n)).powersetCard 2).card
noncomputable def variableTotal (n s : ℕ) := xCount n s + yCount n s + zCount n
noncomputable def clauseTotal (n s : ℕ) :=
  oneCount n s + threeCount n s + fourCount n + fiveCount n s + sixCount n

def claim_8 : Prop := ∀ n s : ℕ, 1 ≤ n → 1 ≤ s →
  xCount n s = 2^n*n*s ∧ oneCount n s = 2^n*n*(1 + Nat.choose s 2) ∧
  yCount n s = 2^(n-1)*n*s*(n-1) ∧ threeCount n s = 2^n*n*s*(n-1) ∧
  fourCount n = 2^(n-1)*n ∧ zCount n = 2^(2*n-2)*n ∧ fiveCount n s = 2^(2*n-1)*n*s ∧
  sixCount n = Nat.choose (2^n) 2 ∧ variableTotal n s = 2^(n-1)*n*(s*(n+1)+2^(n-1)) ∧
  (clauseTotal n s : ℚ) = 2^n*(n:ℚ)*(3/2 + Nat.choose s 2 + n*s - s)
    + 2^(2*n-1)*(n:ℚ)*s + Nat.choose (2^n) 2

set_option maxHeartbeats 600000 in
theorem prove_claim_8 : claim_8 := by
  rintro (_|n) s hn hs
  · omega
  simp only [clauseTotal,variableTotal,oneCount,threeCount,fourCount,fiveCount,sixCount,
    xCount,yCount,zCount,Neighbor,CrossBit,BitRow,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,card_powersetCard,card_univ,Nat.add_sub_cancel,
    show 2*(n+1)-2=n+n by omega,show 2*(n+1)-1=n+n+1 by omega,pow_add,pow_one]
  push_cast
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> first | trivial | ring

def claim_10 : Prop :=
  variableTotal 7 3 = 39424 ∧ clauseTotal 7 3 = 200320 ∧
  variableTotal 7 4 = 43008 ∧ clauseTotal 7 4 = 265728 ∧
  variableTotal 7 6 = 50176 ∧ clauseTotal 7 6 = 399232
theorem prove_claim_10 : claim_10 := by
  unfold claim_10
  simp only [clauseTotal,variableTotal,oneCount,threeCount,fourCount,fiveCount,sixCount,
    xCount,yCount,zCount,Neighbor,CrossBit,BitRow,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,card_powersetCard,card_univ,Nat.choose_two_right]
  decide

def claim_39 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ a b c k : ℝ, 0 < a ∧ 0 < k ∧
  ∀ s : ℕ, 1 ≤ s → (variableTotal n s : ℝ) + clauseTotal n s = a*s^2+b*s+c ∧
    (((2:ℝ)*s)^n)^2 = k * (s:ℝ)^(2*n)
set_option maxHeartbeats 600000 in
theorem prove_claim_39 : claim_39 := by
  intro n hn
  let N := (2:ℝ)^n
  let m := (n:ℝ)
  let M := (2:ℝ)^(n-1)
  have hm : 0 < m := by unfold m; exact_mod_cast (show 0 < n by omega)
  refine ⟨N*m/2, M*m*(m+1) + N*m*(m-1-1/2) + 2^(2*n-1)*m,
    M^2*m+N*m*(3/2)+(2^n:ℕ).choose 2,N^2,by unfold N; positivity,by unfold N; positivity,?_⟩
  intro s hs
  constructor
  · obtain ⟨_,_,_,_,_,_,_,_,v,c⟩ := prove_claim_8 n s hn hs
    have h := congrArg (fun q : ℚ => (q:ℝ)) c
    push_cast at h
    rw [v,h]
    push_cast
    rw [Nat.cast_choose_two]
    unfold M m N
    ring
  · unfold N
    rw [mul_pow,mul_pow,mul_comm 2 n,pow_mul]

open Finset
open scoped Classical
abbrev Node (n : ℕ) := Fin n → ℕ
variable {n : ℕ}
def tested (s : ℕ) := s = 3 ∨ s = 4 ∨ s = 6
def opposed (s a b : ℕ) : Prop := a+s=b ∨ b+s=a
def adjacent (s : ℕ) (v w : Node n) : Prop :=
  (∃ i, opposed s (v i) (w i)) ∧ (∃ i j, i ≠ j ∧ v i ≠ w i ∧ v j ≠ w j)
abbrev Candidate := Fin 128 → Node 7
def indexed (s : ℕ) (v : Candidate) : Prop :=
  (∀ i j, ∃ k < s, v i j = s*((i.val/2^j.val)%2) + k) ∧
  ∀ i l, i ≠ l → adjacent s (v i) (v l)
def initial (s : ℕ) (v : Candidate) : Prop :=
  v 0 = ![0,0,0,0,0,0,0] ∧ v 1 = ![s,1,0,0,0,0,0] ∧
    ∃ a b, a < s ∧ b < s ∧ v 3 = ![s,s+1,a,b,1,1,1]

def claim_40 : Prop := ∀ s, tested s →
  ∀ (A : Type) (f : Candidate → A) (r : A → A → Prop), Equivalence r →
    (∀ a b, r a b → ∃ σ : Equiv.Perm Candidate,
      (∀ v, (indexed s v ∧ initial s v) ↔ (indexed s (σ v) ∧ initial s (σ v))) ∧
      (∀ v, f v = a → f (σ v) = b)) →
    let extend := fun a => ∃ v, indexed s v ∧ initial s v ∧ f v = a
    (∀ a b, r a b → (extend a ↔ extend b)) ∧
      ∀ B : Set A, (∀ a, ∃! b, b ∈ B ∧ r a b) → (∀ b ∈ B, ¬ extend b) →
        ¬ ∃ v, indexed s v ∧ initial s v
def forced (s : ℕ) (v : Candidate) : Prop :=
  v 19 0 = s ∧ v 19 1 = s+1 ∧ v 19 4 = s+1 ∧
  v 35 0 = s ∧ v 35 1 = s+1 ∧ v 35 5 = s+1 ∧
  v 67 0 = s ∧ v 67 1 = s+1 ∧ v 67 6 = s+1
def offDiag (v : Candidate) : Node 6 :=
  ![v 19 5,v 19 6,v 35 4,v 35 6,v 67 4,v 67 5]
def goodSix (v : Node 6) : Prop :=
  (v 0 = 1 ∨ v 2 = 1) ∧ (v 3 = 1 ∨ v 5 = 1) ∧ (v 4 = 1 ∨ v 1 = 1)
-- Positive X entries implied using only the initial units, (1), (5), (6).
-- For u < v the bit-difference list is exactly the support of clause (6).
-- Two conflicting positive colors falsify Z by unit steps in (1),(5).
-- With every other Z false, (6) fixes the remaining Z; (5) copies the color.
abbrev PosUnit := ℕ → ℕ → ℕ → Prop
def differCols (u v : ℕ) : List ℕ :=
  (List.range 7).filter fun i => u.testBit i != v.testBit i
def unitSeed (X : PosUnit) : Prop :=
  (∀ i, i<7 → X 0 i 0) ∧ (∀ i, i<7 → X 1 i (if i=1 then 1 else 0)) ∧
  X 3 0 0 ∧ X 3 1 1 ∧ X 3 6 1 ∧ X 3 5 1 ∧ X 3 4 1
def unitLink (s : ℕ) (X : PosUnit) : Prop :=
  ∀ u v j k : ℕ, u < v → v < 128 → k < s → j ∈ differCols u v → X u j k →
    (∀ i ∈ differCols u v, i ≠ j → ∃ a < s, ∃ b < s, a ≠ b ∧ X u i a ∧ X v i b) →
    X v j k
def propagate9 : Prop :=
  ∀ s : ℕ, s = 3 ∨ s = 4 ∨ s = 6 → ∀ X : PosUnit, unitSeed X → unitLink s X →
    (X 19 0 0 ∧ X 19 1 1 ∧ X 19 4 1) ∧
    (X 35 0 0 ∧ X 35 1 1 ∧ X 35 5 1) ∧
    (X 67 0 0 ∧ X 67 1 1 ∧ X 67 6 1)
theorem unitThree (s r t : ℕ) (hs : 1 < s) (hr : 3 < r) (hb : r < 128) (ht : 4 ≤ t)
    (ht' : t < 7) (X : PosUnit) (h : unitSeed X) (hu : unitLink s X)
    (h3 : differCols 3 r = [t]) (h1 : differCols 1 r = [1,t])
    (h0 : differCols 0 r = [0,1,t]) :
    X r 0 0 ∧ X r 1 1 ∧ X r t 1 := by
  obtain ⟨z,w,_,_,a,b,c⟩ := h
  have u : X 3 t 1 := by
    have : t=4 ∨ t=5 ∨ t=6 := by omega
    rcases this with rfl|rfl|rfl <;> assumption
  have p := hu 3 r t 1 hr hb hs (by simp [h3]) u (by simp [h3])
  have q : X r 1 1 := by
    apply hu 1 r 1 1 (by omega) hb hs (by simp [h1]) (w 1 (by decide))
    intro i hi hn
    have it : i=t := by simpa [h1,hn] using hi
    subst i
    exact ⟨0, by omega, 1, hs, by decide, by simpa [show t ≠ 1 by omega] using w t ht', p⟩
  refine ⟨hu 0 r 0 0 (by omega) hb (by omega) (by simp [h0]) (z 0 (by decide)) ?_,q,p⟩
  intro i hi hn
  have e : i=1 ∨ i=t := by simpa [h0,hn] using hi
  rcases e with rfl|rfl <;> exact ⟨0,by omega,1,hs,by decide,z _ (by omega),by assumption⟩
theorem derivedNine : propagate9 := by
  intro s hs X h hu
  have g : 1 < s := by omega
  exact ⟨unitThree s 19 4 g (by decide) (by decide) (by decide) (by decide) X h hu
           (by decide) (by decide) (by decide),
         unitThree s 35 5 g (by decide) (by decide) (by decide) (by decide) X h hu
           (by decide) (by decide) (by decide),
         unitThree s 67 6 g (by decide) (by decide) (by decide) (by decide) X h hu
           (by decide) (by decide) (by decide)⟩


def claim_41 : Prop := propagate9 ∧
  ∀ s, tested s → ∀ v, indexed s v → initial s v → forced s v

def claim_42 : Prop :=
  (∀ s, tested s → ∀ v, indexed s v → initial s v → forced s v → goodSix (offDiag v)) ∧
  ∀ s : ℕ, 3 ≤ s →
    let W := (univ : Finset (Fin 6 → Fin s))
    let G := fun w : Fin 6 → Fin s => goodSix (fun j => (w j).val)
    W.card = s^6 ∧ (W.filter G).card = (2*s-1)^3 ∧
    ((W.filter (fun w => ¬ G w)).card : ℤ) =
      3*((s:ℤ)-1)^2*s^4 - 3*((s:ℤ)-1)^4*s^2 + ((s:ℤ)-1)^6
def matrix6 (s : ℕ) (u : Node 6) : Fin 3 → Fin 3 → ℕ :=
  ![![s+1,u 0,u 1],![u 2,s+1,u 3],![u 4,u 5,s+1]]
def rowCol (s : ℕ) (x y : Node 6) : Prop := ∃ p : Equiv.Perm (Fin 3),
  ∀ i j, matrix6 s y i j = matrix6 s x (p i) (p j)
def claim_44 : Prop := ∀ s : ℕ, tested s → rowCol s ![1,2,2,2,1,1] ![1,1,2,1,2,2]



-- In each of the three columns only two cells are off the diagonal.
-- A pair is classified by equality, zeros and ones. All other symbols are interchangeable.
abbrev SixEntry := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def pairClass (x y : ℕ) : ℕ :=
   min x 2 + 3 * min y 2 + (if x=y then 9 else 0)
def orderKey (a b c d e f : ℕ) := pairClass c e + 18 * pairClass a f + 324 * pairClass b d
def matrixKey (v : SixEntry) : ℕ :=
   let (a,b,c,d,e,f) := v
   min (orderKey a b c d e f) (min (orderKey b a e f c d)
    (min (orderKey c d a b f e) (min (orderKey d c f e a b)
    (min (orderKey e f b a d c) (orderKey f e d c b a)))))
def printSix : List SixEntry := [
  (0,1,1,0,0,1),
  (0,1,1,0,1,1),
  (0,1,1,0,2,1),
  (0,1,1,1,0,0),
  (0,1,1,1,0,2),
  (0,1,1,1,1,0),
  (0,1,1,1,1,1),
  (0,1,1,1,1,2),
  (0,1,1,1,2,0),
  (0,1,1,1,2,1),
  (0,1,1,1,2,2),
  (0,1,1,2,1,1),
  (0,1,1,2,2,1),
  (1,1,0,0,1,1),
  (1,1,0,0,2,1),
  (1,1,0,2,1,1),
  (1,1,0,2,2,1),
  (1,1,1,1,1,1),
  (1,1,1,1,1,2),
  (1,1,1,1,2,2),
  (1,1,1,2,2,1),
  (1,1,2,0,2,1),
  (1,1,2,1,2,1),
  (1,1,2,1,2,2),
  (2,1,1,2,2,1),
  (1,1,2,0,3,1),
  (1,1,2,1,3,1),
  (1,1,2,1,3,2)
  ]
def goodCodes (v : SixEntry) : Bool :=
  let (a,b,c,d,e,f) := v
  (a==1 || c==1) && (b==1 || e==1) && (d==1 || f==1)
def inAlphabet (m : ℕ) (v : SixEntry) : Bool :=
  let (a,b,c,d,e,f) := v
  decide (a<m ∧ b<m ∧ c<m ∧ d<m ∧ e<m ∧ f<m)
def fillSix (m : ℕ) (z : ℕ) : SixEntry :=
  (z%m,z/m%m,z/m/m%m,z/m/m/m%m,z/m/m/m/m%m,z/m/m/m/m/m%m)
def orbitTest (m k : ℕ) :=
  let R := printSix.take k
  (R.length == k) && (R.all (fun x => inAlphabet m x && goodCodes x && x.2.1==1)) &&
    ((R.map matrixKey).eraseDups.length == k) &&
    ((List.range (m^6)).all fun i =>
      let x := fillSix m i
      !goodCodes x || (R.map matrixKey).contains (matrixKey x))
def relabel (x y : ℕ) : ℕ := if y<2 then y else if x<2 ∨ x=y then 2 else 3
def squashSix (v : SixEntry) : SixEntry :=
  let (a,b,c,d,e,f) := v
  (min a 2,min b 2,min c 2,relabel b d,relabel c e,relabel a f)
def claim_45 : Prop := ∀ s : ℕ, 3 ≤ s →
  let m := if s = 3 then 3 else 4
  let k := if s = 3 then 25 else 28
  orbitTest m k = true ∧ ∀ x, inAlphabet s x = true →
    inAlphabet m (squashSix x) = true ∧ goodCodes (squashSix x) = goodCodes x ∧
      matrixKey (squashSix x) = matrixKey x
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem cases34 : orbitTest 3 25 = true ∧ orbitTest 4 28 = true := by
  decide +kernel
theorem squashPair (x y : ℕ) :
    pairClass (min x 2) (relabel x y) = pairClass x y ∧
    pairClass (relabel x y) (min x 2) = pairClass y x := by
  unfold pairClass relabel
  split_ifs <;> omega
theorem squashOne (x y : ℕ) : (relabel x y == 1) = (y == 1) := by
  unfold relabel
  apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq];split_ifs <;> omega
theorem miniOne (x : ℕ) : (min x 2 == 1) = (x == 1) := by
  apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
theorem belowSym (x y s : ℕ) (hs : 3 ≤ s) (hx : x<s) (hy : y<s) :
    relabel x y < if s = 3 then 3 else 4 := by
  unfold relabel;split_ifs <;> omega
theorem prove_claim_45 : claim_45 := by
  intro s hs m k
  constructor
  · by_cases h : s=3
    · simpa [m,k,h] using cases34.1
    · simpa [m,k,h] using cases34.2
  · rintro ⟨a,b,c,d,e,f⟩ hx
    simp [inAlphabet] at hx
    obtain ⟨ha,hb,hc,hd,he,hf⟩ := hx
    refine ⟨?_,?_,?_⟩
    · have hm : 3 ≤ m := by unfold m;split <;> omega
      unfold inAlphabet;apply decide_eq_true; change min a 2 < m ∧ min b 2 < m ∧ min c 2 < m ∧ relabel b d < m ∧ relabel c e < m ∧ relabel a f < m
      exact ⟨by omega,by omega,by omega,belowSym b d s hs hb hd,
        belowSym c e s hs hc he,belowSym a f s hs ha hf⟩
    · simp [goodCodes,squashSix,squashOne,miniOne]
    · simp only [matrixKey,squashSix,orderKey,(squashPair a f).1,(squashPair a f).2,
        (squashPair c e).1,(squashPair c e).2,(squashPair b d).1,(squashPair b d).2]

def claim_46 : Prop := ∀ s : ℕ, tested s → ∀ x : Node 6, (∀ i, x i < s) → goodSix x →
  let y : Node 6 := ![x 5,x 4,x 3,x 2,x 1,x 0]
  rowCol s x y ∧ goodSix y ∧ (x 1 = 1 ∨ y 1 = 1)
def claim_47 : Prop :=
  ∀ s, tested s → ∀ v, indexed s v → initial s v →
    ∃ w, indexed s w ∧ initial s w ∧ w 3 2 < 2 ∧ w 3 3 < 2 ∧
      ∀ i j, j ≠ 2 → j ≠ 3 → w i j = v i j

def bound4 (v : Candidate) : Prop :=
  v 3 2 < 2 ∧ v 3 3 < 2 ∧
  v 19 2 < 3 ∧ v 19 3 < 3 ∧ v 19 5 < 3 ∧ v 19 6 = 1 ∧
  v 35 2 < 4 ∧ v 35 3 < 4 ∧ v 35 4 < 3 ∧ v 35 6 < 3 ∧
  v 67 2 < 5 ∧ v 67 3 < 5 ∧ v 67 4 < 4 ∧ v 67 5 < 4

def claim_48 : Prop := ∀ s, tested s → (∃ v, indexed s v ∧ initial s v) →
  ∃ v, indexed s v ∧ initial s v ∧ forced s v ∧ bound4 v


-- Column-major order. Independent permutations fix one distinguished symbol in each column.
-- The signature has a distinguished-symbol mask and all six pairwise equality bits.
def colKey (s a b c d : ℕ) :=
  let m (p q : ℕ) := if p=q then 1 else 0
  let t := s-1
  m a t + 2*m b t + 4*m c t + 8*m d t +
    16*m a b + 32*m a c + 64*m a d + 128*m b c + 256*m b d + 512*m c d
def oneColumn (s : ℕ) : List ℕ :=
  ((List.range (s^4)).map fun i =>
    colKey s (i%s) (i/s%s) (i/s/s%s) (i/s/s/s%s)).eraseDups
def unorderedCols (s : ℕ) : List (ℕ × ℕ) :=
  (oneColumn s).flatMap fun x => (((oneColumn s).filter (x ≤ ·)).map fun y => (x,y))
def claim_49 : Prop :=
  (unorderedCols 3).length = 861 ∧ (unorderedCols 4).length = 1326 ∧
  (unorderedCols 6).length = 1378 ∧
  (25:ℕ)*861 = 21525 ∧ (28:ℕ)*1326 = 37128 ∧ (28:ℕ)*1378 = 38584
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16000 in
theorem prove_claim_49 : claim_49 := by
  unfold claim_49
  decide +kernel


def hardest (s : ℕ) (v : Candidate) : Prop :=
  v 0 = ![0,0,0,0,0,0,0] ∧ v 1 = ![s,1,0,0,0,0,0] ∧ v 3 = ![s,s+1,0,0,1,1,1] ∧
  v 19 = ![s,s+1,0,0,s+1,0,1] ∧ v 35 = ![s,s+1,0,0,1,s+1,0] ∧ v 67 = ![s,s+1,0,0,0,1,s+1]
def choice2 (u : Node 5) : Prop :=
  ((u 0 = 0 ∧ u 1 = 0) ∨ (u 0 = 0 ∧ u 1 = 1) ∨ (u 0 = 1 ∧ u 1 = 1)) ∧
    u 2 < 3 ∧ u 3 < 3 ∧ u 4 < 3
def turn (u : Node 5) : Node 5 := ![u 0,u 1,u 4,u 2,u 3]
def segment (v : Candidate) : Node 5 := ![v 2 2,v 2 3,v 2 4,v 2 5,v 2 6]
def claim_51 : Prop :=
  (∀ s : ℕ, 3 ≤ s →
    ((∃ v, indexed s v ∧ hardest s v) → ∃ v, indexed s v ∧ hardest s v ∧ choice2 (segment v)) ∧
    (∀ v, indexed s v → hardest s v → ∃ w, indexed s w ∧ hardest s w ∧ segment w = turn (segment v))) ∧
  (∃ R : Finset (Node 5), R.card = 33 ∧ (∀ u ∈ R, choice2 u) ∧
    ∀ u, choice2 u → ∃! v, v ∈ R ∧ (v = u ∨ v = turn u ∨ v = turn (turn u))) ∧
  (21525:ℕ)-1+33=21557 ∧ (37128:ℕ)-1+33=37160 ∧ (38584:ℕ)-1+33=38616



theorem prove_claim_40 : claim_40 := by
  intro s _ A f r hr h ext
  have fw (a b : A) (hab : r a b) : ext a → ext b := by
    obtain ⟨σ,u,w⟩ := h a b hab
    rintro ⟨v,hv,iv,ev⟩
    obtain ⟨j,k⟩ := (u v).mp ⟨hv,iv⟩
    exact ⟨σ v,j,k,w _ ev⟩
  refine ⟨fun a b ab => ⟨fw a b ab,fw b a (hr.symm ab)⟩,?_⟩
  rintro B rep bad ⟨v,hv,iv⟩
  obtain ⟨b,⟨hb,rab⟩,_⟩ := rep (f v)
  exact bad b hb (fw _ _ rab ⟨v,hv,iv,rfl⟩)

def cycleThree : Equiv.Perm (Fin 3) where
  toFun := ![2,0,1]
  invFun := ![1,2,0]
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

theorem prove_claim_44 : claim_44 := by
  intro s hs
  refine ⟨cycleThree,?_⟩
  simp only [cycleThree,Equiv.coe_fn_mk,matrix6,Fin.forall_fin_succ]
  <;> simp

def revThree : Equiv.Perm (Fin 3) where
  toFun := ![2,1,0]
  invFun := ![2,1,0]
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

theorem prove_claim_46 : claim_46 := by
  intro s hs x _ hx y
  refine ⟨⟨revThree,?_⟩,?_,?_⟩
  · simp only [revThree,Equiv.coe_fn_mk,matrix6,Fin.forall_fin_succ,y]
    <;> simp
  · simp [goodSix,y]
    unfold goodSix at hx
    tauto
  · exact hx.2.2.symm



set_option maxHeartbeats 1600000 in
theorem forcedOne (s : ℕ) (hs : 3 ≤ s) (v : Candidate) (hv : indexed s v)
    (hi : initial s v) (r : Fin 128) (hr : r=19 ∨ r=35 ∨ r=67) :
    v r 0 = s ∧ v r 1 = s+1 ∧ v r (if r=19 then 4 else if r=35 then 5 else 6) = s+1 := by
  obtain ⟨h0,h1,a,b,ha,hb,h3⟩ := hi
  have n0 : r≠0 := by omega
  have n1 : r≠1 := by omega
  have n3 : r≠3 := by omega
  have p0 := (hv.2 r 0 n0).1
  have p1 := (hv.2 r 1 n1).1
  have p3 := (hv.2 r 3 n3).1
  rw [h0] at p0
  rw [h1] at p1
  rw [h3] at p3
  have pos := hv.1 r
  rcases hr with rfl|rfl|rfl <;>
    norm_num [Fin.forall_fin_succ,Fin.exists_fin_succ,opposed] at pos p0 p1 p3 ⊢ <;>
    omega

theorem prove_claim_41 : claim_41 := by
  refine ⟨derivedNine, ?_⟩
  intro s hs v hv hi
  have hu : 3 ≤ s := by unfold tested at hs;omega
  obtain ⟨a,b,c⟩ := forcedOne s hu v hv hi 19 (by simp)
  obtain ⟨d,e,f⟩ := forcedOne s hu v hv hi 35 (by simp)
  obtain ⟨g,h,i⟩ := forcedOne s hu v hv hi 67 (by simp)
  exact ⟨a,b,c,d,e,f,g,h,i⟩



set_option maxHeartbeats 1600000 in
theorem sixGood (s : ℕ) (hs : tested s) (v : Candidate) (hv : indexed s v)
    (hf : forced s v) : goodSix (offDiag v) := by
  have hu : 3 ≤ s := by unfold tested at hs;omega
  obtain ⟨ha,hb,hc,hd,he,hf',hg,hh,hi⟩ := hf
  have a := hv.1 19
  have b := hv.1 35
  have c := hv.1 67
  have p := (hv.2 19 35 (by decide)).1
  have q := (hv.2 35 67 (by decide)).1
  have r := (hv.2 67 19 (by decide)).1
  norm_num [Fin.forall_fin_succ,Fin.exists_fin_succ,opposed,goodSix,offDiag] at a b c p q r ⊢
  refine ⟨?_,?_,?_⟩
  · clear q r c; omega
  · clear p r a; omega
  · clear p q b; omega

noncomputable def allowedPairs (s : ℕ) : Finset (Fin s × Fin s) :=
  univ.filter fun p => p.1.val=1 ∨ p.2.val=1
theorem allowedCount (s : ℕ) (hs : 3 ≤ s) : (allowedPairs s).card = 2*s-1 := by
  let a : Fin s := ⟨1,by omega⟩
  let P : Finset (Fin s × Fin s) := {a} ×ˢ univ
  let Q : Finset (Fin s × Fin s) := univ ×ˢ {a}
  have eq : allowedPairs s = P ∪ Q := by
    ext ⟨x,y⟩
    simp [P,Q,allowedPairs,Fin.ext_iff,a,eq_comm]
  have ei : P ∩ Q = {(a,a)} := by ext ⟨x,y⟩; simp [P,Q,eq_comm]
  have h := card_union_add_card_inter P Q
  rw [ei,card_singleton,show P.card=s by simp [P],show Q.card=s by simp [Q]] at h
  rw [eq];omega

theorem keepCard (s : ℕ) (hs : 3 ≤ s) :
    ((univ : Finset (Fin 6 → Fin s)).filter
      (fun w => goodSix (fun j => (w j).val))).card = (2*s-1)^3 := by
  let A := allowedPairs s
  let f (u : Fin 6 → Fin s) := ((u 0,u 2),(u 3,u 5),u 4,u 1)
  let g (p : (Fin s × Fin s) × (Fin s × Fin s) × Fin s × Fin s) : Fin 6 → Fin s :=
    ![p.1.1,p.2.2.2,p.1.2,p.2.1.1,p.2.2.1,p.2.1.2]
  have inj : Function.Injective f := by
    apply Function.LeftInverse.injective (g:=g)
    intro u; funext i
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have mem (u) : goodSix (fun j => (u j : Fin s).val) ↔ f u ∈ A ×ˢ A ×ˢ A := by
    simp [goodSix,f,A,allowedPairs]
  rw [← card_image_of_injective _ inj]
  have eq : (univ.filter (fun w : Fin 6 → Fin s => goodSix (fun j => (w j).val))).image f =
      A ×ˢ A ×ˢ A := by
    ext p
    constructor
    · intro hp
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
      exact (mem u).mp (mem_filter.mp hu).2
    · intro hp
      have e : f (g p) = p := rfl
      exact mem_image.mpr ⟨g p,mem_filter.mpr ⟨mem_univ _, (mem _).mpr (e.symm ▸ hp)⟩,e⟩
  rw [eq,card_product,card_product,show A.card = 2*s-1 from allowedCount s hs]
  ring

theorem prove_claim_42 : claim_42 := by
  refine ⟨fun s hs v hv _ hf => sixGood s hs v hv hf,?_⟩
  intro s hs W G
  have cw : W.card = s^6 := by simp [W,Fintype.card_fun]
  have ck : (W.filter G).card = (2*s-1)^3 := keepCard s hs
  refine ⟨cw,ck,?_⟩
  have h := card_filter_add_card_filter_not (s:=W) G
  rw [ck,cw] at h
  have e := congrArg (fun n : ℕ => (n:ℤ)) h
  push_cast [Nat.cast_sub (show 1 ≤ 2*s by omega)] at e
  rw [eq_sub_of_add_eq' e]; ring

def recolor (a k : ℕ) := if a=0 then k else if k=a then 1 else if k=1 then a else k
def retag (s a x : ℕ) := if x<s then recolor a x else s+recolor a (x-s)
theorem rcBound {a k s : ℕ} (hs : 3 ≤ s) (ha : a<s) (hk : k<s) :
    recolor a k < s := by unfold recolor; split_ifs <;> omega
theorem rcTwice (a k : ℕ) : recolor a (recolor a k) = k := by
  unfold recolor
  split_ifs <;> omega
theorem rcRow {s a k b : ℕ} (hk : k<s) (hb : b<2) :
    retag s a (s*b+k) = s*b+recolor a k := by
  have e : b=0 ∨ b=1 := by omega
  rcases e with rfl|rfl <;> simp [retag,hk]
theorem rcShift {s a x : ℕ} (hx : x<s) : retag s a (x+s) = retag s a x+s := by
  simp [retag,hx,add_comm]
theorem tagTwice {s a x : ℕ} (hs : 3 ≤ s) (ha : a<s) (hx : x<2*s) :
    retag s a (retag s a x) = x := by
  by_cases e : x<s
  · simp [retag,e,rcBound hs ha e,rcTwice]
  · have he : x-s<s := by omega
    rw [show x=x-s+s by omega,rcShift he,rcShift (by simpa [retag,he] using rcBound hs ha he)]
    simp [retag,he,rcBound hs ha he,rcTwice]

theorem prove_claim_47 : claim_47 := by
  intro s hs v hv hi
  have hu : 3 ≤ s := by unfold tested at hs;omega
  obtain ⟨h0,h1,a,b,ha,hb,h3⟩ := hi
  let c (j : Fin 7) := if j=2 then a else if j=3 then b else 0
  have hc (j) : c j < s := by unfold c;split_ifs <;> omega
  let w (u : Fin 128) (j : Fin 7) := retag s (c j) (v u j)
  have bound (i j) : v i j < 2*s := by
    obtain ⟨k,hk,e⟩ := hv.1 i j
    have hh : (i.val/2^j.val)%2=0 ∨ (i.val/2^j.val)%2=1 := by omega
    rcases hh with eq|eq <;> rw [e,eq] <;> simp <;> omega
  have wi : indexed s w := by
    constructor
    · intro i j
      obtain ⟨k,hk,e⟩ := hv.1 i j
      exact ⟨recolor (c j) k,rcBound hu (hc _) hk,by unfold w; rw [e,rcRow hk (by omega)]⟩
    · intro i l hil
      obtain ⟨⟨j,hj⟩,p,q,hpq,hp,hq⟩ := hv.2 i l hil
      have wij (r) (ne : v i r ≠ v l r) : w i r ≠ w l r := by
        intro e; apply ne
        have e' := congrArg (retag s (c r)) e
        unfold w at e'
        rw [tagTwice hu (hc r) (bound i r),tagTwice hu (hc r) (bound l r)] at e'
        exact e'
      refine ⟨⟨j,?_⟩,p,q,hpq,wij p hp,wij q hq⟩
      have hi' := bound i j
      have hl' := bound l j
      rcases hj with e|e
      · left;unfold w;rw [← e,rcShift (by omega)]
      · right;unfold w;rw [← e,rcShift (by omega)]
  have other (i j) (h2 : j≠2) (h3' : j≠3) : w i j = v i j := by
    simp [w,c,h2,h3',retag,recolor]
    omega
  have tag0 (l : ℕ) : retag s l 0 = 0 := by
    rw [retag,if_pos (by omega)]
    cases l <;> simp [recolor]
  have wc : w 3 = ![s,s+1,recolor a a,recolor b b,1,1,1] := by
    funext j
    have he : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [other _ _ (by decide) (by decide),h3];rfl
    · rw [other _ _ (by decide) (by decide),h3];rfl
    · simp [w,c,h3,retag,ha]
    · simp [w,c,h3,retag,hb]
    · rw [other _ _ (by decide) (by decide),h3];rfl
    · rw [other _ _ (by decide) (by decide),h3];rfl
    · rw [other _ _ (by decide) (by decide),h3];rfl
  refine ⟨w,wi,⟨?_,?_,_,_,rcBound hu ha ha,rcBound hu hb hb,wc⟩,?_,?_,other⟩
  · funext j
    have he : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [w,h0,tag0]
  · funext j
    by_cases h2 : j=2
    · subst j;norm_num [w,h1,tag0]
    by_cases hb' : j=3
    · subst j;norm_num [w,h1,tag0]
    rw [other _ _ h2 hb',h1]
  · rw [wc]; norm_num [recolor] <;> split_ifs <;> omega
  · rw [wc]; norm_num [recolor] <;> split_ifs <;> omega

def delta (i : Fin d) : VecR d := fun j => if j = i then 1 else 0
def perFree (T : Set (VecR n)) : Prop := tiles T ∧ period2 T ∧ freeT T

def discr7 (s : ℕ) : Prop :=
  (∀ T : Set (VecR 7), perFree T → sDiscrete s T) ∧ (kellerIn 7 ↔ ¬ kFull 7 s)


def claim_7 : Prop := (∀ d : ℕ, 1 ≤ d →
  ((∃ T : Set (VecR d), perFree T) ↔ kFull d (2^(d-1)))) ∧ (kellerIn 7 ↔ ¬ kFull 7 64)

def claim_16 : Prop := ∀ d s : ℕ, 1 ≤ d → 1 ≤ s →
  (kFull d s ↔ ∃ T : Set (VecR d), perFree T ∧ sDiscrete s T)
def claim_17 : Prop := discr7 6
def claim_18 : Prop := discr7 4
def claim_19 : Prop := discr7 3

def claim_22 : Prop := ∀ n s : ℕ, 1 ≤ n → 1 ≤ s → kFull n s → ∀ d : ℕ, n ≤ d → ¬ kellerIn d


def anchorBlue (u v : VecR 3) : Prop := shares u v ∧
  ((u = ![1,8/5,2] ∧ v = u - delta 1) ∨
   (u = ![2,7/5,1] ∧ v = u + delta 2) ∨
   (u = ![2,2/5,7/10] ∧ v = u + delta 2))
noncomputable def drawn3 : Set (VecR 3) :=
  {![0,1,3/2], ![1,2,1], ![1,1,1], ![1,8/5,2], ![2,12/5,8/5],
    ![2,7/5,1], ![2,2/5,7/10]}
noncomputable def drawn2 (f : ℤ → ℝ) : Set (VecR 2) :=
  {t | ∃ i j : ℤ, t = ![(i:ℝ),f i + j]}
def claim_23 : Prop :=
  (∀ f : ℤ → ℝ, f 0 = 1/5 → f 1 = 3/5 → f 2 = 2/5 → f 3 = 7/10 →
    tiles (drawn2 f) ∧ ∀ i j : ℤ, 0 ≤ i → i < 4 → 0 ≤ j → j < 4 →
      ∃ t ∈ drawn2 f, t = ![(i:ℝ), f i + j] ∧ (t - delta 1) ∈ drawn2 f ∧ shares t (t - delta 1)) ∧
  (∀ u ∈ drawn3, ∀ v ∈ drawn3, u ≠ v → Disjoint (boxAt u) (boxAt v)) ∧
  (∀ T : Set (VecR 3), tiles T → drawn3 ⊆ T → ∃ u ∈ T, ∃ v ∈ T, anchorBlue u v)


def claim_55 : Prop := cliqueEncoding 8 2 ∧ cliqueEncoding 8 3 ∧ cliqueEncoding 8 4 ∧ cliqueEncoding 8 6 ∧ ¬ kellerIn 8
def claim_56 : Prop := kFull 8 2 ∧ ¬ kellerIn 8 ∧
  (∀ d : ℕ, 1 ≤ d → ¬ kellerIn d → 8 ≤ d) ∧
  (∀ n s : ℕ, 1 ≤ n → 1 ≤ s → kFull n s → 8 ≤ n ∧ 2 ≤ s)

-- Synchronous scans. The set U stores literals already falsified.
def wfCls (C : Clause) : Prop := ∀ l ∈ C, negLit l ∉ C
def wfFm (F : Formula) : Prop := ∀ C ∈ F, wfCls C
def countOccurs (F : Formula) : ℕ := ∑ D ∈ F, D.card
def nextUP (F : Formula) (U : Clause) : Clause :=
  U ∪ F.biUnion (fun D => (D.filter fun l => (D.erase l) ⊆ U).image negLit)
def afterUP (F : Formula) (C : Clause) : Clause :=
  (nextUP F)^[countOccurs F + 1] C
def conflictUP (F : Formula) (C : Clause) : Prop :=
  let U := afterUP F C
  (∃ D ∈ F, D ⊆ U) ∨ (∃ l ∈ U, negLit l ∈ U)
-- Definition 4 of Heule, Kiesl and Biere (2017) requires a pivot in C.
def ratAt (F : Formula) (C : Clause) : Prop :=
  ∃ l ∈ C, ∀ D ∈ F, negLit l ∈ D → conflictUP F (C ∪ D.erase (negLit l))
def resolves (F : Formula) (C : Clause) : Prop :=
  ∃ D ∈ F, ∃ E ∈ F, ∃ l ∈ D, negLit l ∈ E ∧ C = D.erase l ∪ E.erase (negLit l)
-- Cost in literal membership probes, exhaustive pivots and partners, no early exit.
def scanProbes (F : Formula) (C : Clause) : ℕ :=
  (∑ _l ∈ C, ∑ _D ∈ F, (1 + ((countOccurs F + 1) *
    (∑ E ∈ F, ∑ _k ∈ E, E.card - 1) + countOccurs F +
    (afterUP F (C ∪ _D.erase (negLit _l))).card)))
def claim_31 : Prop :=
  ((∃ A k : ℕ, ∀ F C, wfFm F → wfCls C →
      scanProbes F C ≤ A * (1 + C.card + F.card + countOccurs F)^k) ∧
    (∀ F C, wfFm F → wfCls C → ratAt F C → (sat F ↔ sat (insert C F)))) ∧
  (∀ F C, wfFm F → wfCls C → resolves F C → ratAt F C) ∧
  (∃ F C, wfFm F ∧ wfCls C ∧ ratAt F C ∧ ¬ resolves F C)
-- The final empty resolvent is AT in a DRAT file. It has no RAT pivot.
theorem refute_claim_31 : ¬ claim_31 := by
  intro h
  let p : Lit := (1,true)
  let q : Lit := (1,false)
  let A : Clause := {p}
  let B : Clause := {q}
  let F : Formula := {A,B}
  have clean : wfFm F := by
    simp [wfFm, wfCls, F, A, B, p, q, negLit]
  have r : resolves F ∅ := by
    refine ⟨A, by simp [F], B, by simp [F], p, by simp [A], ?_, ?_⟩ <;>
      simp [negLit, A, B, p, q]
  obtain ⟨l,hl,-⟩ := h.2.1 F ∅ clean (by simp [wfCls]) r
  exact Finset.notMem_empty l hl

-- The input is the released 7-dimensional encoding with nineteen unit clauses.
-- The printed coordinate j+1 is indexed here by j.
def xId (s w j c : ℕ) := s*(7*w+j)+c+1
def litX (s w j c : ℕ) : Lit := (xId s w j c,true)
def oneAt (s w j : ℕ) : List Clause :=
  let row := (List.range s).map (litX s w j)
  row.toFinset :: (row.flatMap fun u => (row.filter (fun v => u.1 < v.1)).map fun v =>
    {negLit u,negLit v})
def init19 (s : ℕ) : List Clause :=
  ((List.range 7).map fun j => {litX s 0 j 0}) ++
  ((List.range 7).map fun j => {litX s 1 j (if j=1 then 1 else 0)}) ++
  [{litX s 3 0 0},{litX s 3 1 1},{litX s 3 6 1},{litX s 3 5 1},{litX s 3 4 1}]
def pairCNF (s : ℕ) (st : ℕ × List Clause) (pair : ℕ × ℕ) : ℕ × List Clause :=
  let u := pair.1
  let v := pair.2
  let js := List.range 7
  let dif := js.filter (fun i => u.testBit i != v.testBit i)
  let z := dif.zipIdx (st.1+1)
  let zRows : List Clause := ((z.map (fun p => (p.2,true))).toFinset) ::
    (z.flatMap fun p => (List.range s).flatMap fun k =>
      let x := litX s u p.1 k
      let y := litX s v p.1 k
      let a : Lit := (p.2,false)
      [{a,x,negLit y},{a,negLit x,y}])
  let t := st.1+dif.length
  if dif.length = 1 then
    let same := js.filter fun i => u.testBit i == v.testBit i
    let y := (same.flatMap fun j => (List.range s).map fun k => (j,k)).zipIdx (t+1)
    let yRows : List Clause := ((y.map fun p => (p.2,true)).toFinset) ::
      (y.flatMap fun p =>
        let a : Lit := (p.2,false)
        let x := litX s u p.1.1 p.1.2
        let b := litX s v p.1.1 p.1.2
        [{a,x,b},{a,negLit x,negLit b}])
    (t+y.length,yRows ++ zRows ++ st.2)
  else (t,zRows ++ st.2)
def phi7sb (s : ℕ) : Formula :=
  let W := List.range 128
  let cells := W.flatMap fun w => (List.range 7).flatMap (oneAt s w)
  let pairs := W.flatMap fun u => (W.filter (u < ·)).map fun v => (u,v)
  (pairs.foldl (pairCNF s) (128*7*s,init19 s ++ cells)).2.toFinset
def claim_43 : Prop :=
  ∀ s : ℕ, s = 3 ∨ s = 4 ∨ s = 6 →
    ratAt (phi7sb s) {litX s 19 5 1,litX s 35 4 1} ∧
    ratAt (phi7sb s) {litX s 35 6 1,litX s 67 5 1} ∧
    ratAt (phi7sb s) {litX s 67 4 1,litX s 19 6 1}
-- A shared subtree is an abbreviation for exactly the same list of paths.
inductive CubeTree where
  | leaf
  | split (varId : ℕ) (yes no : CubeTree)
def asCubes : CubeTree → List Clause
  | .leaf => [∅]
  | .split i t f => ((asCubes t).map (insert (i,true))) ++ ((asCubes f).map (insert (i,false)))
def isPath (a : ℕ → Bool) (c : Clause) : Prop := ∀ l ∈ c, a l.1 = l.2
theorem everyTreeCovers (t : CubeTree) (a : ℕ → Bool) : ∃ c ∈ asCubes t, isPath a c := by
  induction t with
  | leaf => exact ⟨∅,by simp [asCubes],by simp [isPath]⟩
  | split i t f ht hf =>
    cases h : a i with
    | true =>
      obtain ⟨c, hc, hp⟩ := ht
      refine ⟨insert (i,true) c, List.mem_append_left _ (List.mem_map_of_mem hc), ?_⟩
      simp [isPath,h] at *
      exact hp
    | false =>
      obtain ⟨c, hc, hp⟩ := hf
      refine ⟨insert (i,false) c, List.mem_append_right _ (List.mem_map_of_mem hc), ?_⟩
      simp [isPath,h] at *
      exact hp
-- Each mask for a support gives its literal polarities, least significant bit first.
def signedCNF (vars masks : List ℕ) : List Clause :=
  masks.map fun mask => (vars.zipIdx.map (fun v => (v.1,mask.testBit v.2))).toFinset
def certifiedCases (s num : ℕ) (t : CubeTree) (extraRows : List Clause) : Prop :=
  let cubes := asCubes t
  let F := phi7sb s ∪ extraRows.toFinset
  cubes.length = num ∧
  (∀ a, ∃ c ∈ cubes, isPath a c) ∧
  (∀ c ∈ cubes, ¬ sat (F ∪ c.image (fun u => ({u} : Clause))))


def masks3q0 : List ℕ := [3]
def masks3q1 : List ℕ := [3]
def masks3q2 : List ℕ := [3, 1]
def masks3q3 : List ℕ := [1]
def masks3q4 : List ℕ := [1]
def masks3q5 : List ℕ := [1]
def masks3q6 : List ℕ := [437, 430, 414, 435, 429, 373, 413, 371, 245, 427, 243, 411, 349, 363, 347, 235]
def masks3q7 : List ℕ := [191342, 220077, 191853, 190318, 191851, 191917, 224173, 211885, 191725, 191405, 187309, 187757, 191341, 220013, 179117, 191213, 220011, 125869, 190381, 121773, 190317, 187755, 113581, 190189, 179565, 219885, 191339, 179563, 190315, 224109, 223981, 224107, 125805, 211821, 187629, 125677, 211819, 179053, 186221, 187117, 187243, 186093, 121581, 179051, 186219, 211693, 125803, 121707, 177901, 113515]
def masks3q8 : List ℕ := [30, 53, 51, 29, 43, 27]
def masks3q9 : List ℕ := [1974, 3446, 3318, 1910, 2806, 1782, 3310, 2798, 1774, 3437, 3309, 2797]
def masks3q10 : List ℕ := [126390, 220598, 212406, 122294, 179638, 114102, 211894, 179126, 113590, 220022, 211830, 179062, 212398, 179630, 114094, 211886, 179118, 113582, 210862, 178094, 112558, 220589, 212397, 179629, 220013, 211821, 179053, 218861, 210669, 177901]
def masks3q11 : List ℕ := [8089014, 14118326, 13594038, 7826870, 11496886, 7302582, 13561270, 11464118, 7269814, 14081462, 13557174, 11460022, 13593526, 11496374, 7302070, 13560758, 11463606, 7269302, 13495222, 11398070, 7203766, 14117750, 13593462, 11496310, 14080886, 13556598, 11459446, 14007158, 13482870, 11385718, 13594030, 11496878, 7302574, 13561262, 11464110, 7269806, 13495726, 11398574, 7204270, 13593518, 11496366, 7302062, 13560750, 11463598, 7269294, 13495214, 11398062, 7203758, 13592494, 11495342, 7301038, 13559726, 11462574, 7268270, 13494190, 11397038, 7202734, 14118317, 13594029, 11496877, 14081453, 13557165, 11460013, 14007725, 13483437, 11386285, 14117741, 13593453, 11496301, 14080877, 13556589, 11459437]
def masks3q12 : List ℕ := [14007149, 13482861, 11385709, 14116589, 13592301, 11495149, 14079725, 13555437, 11458285, 14005997, 13481709, 11384557]
def rest3 : List Clause :=
  signedCNF [416, 749] (masks3q0) ++
  signedCNF [755, 1424] (masks3q1) ++
  signedCNF [419, 1421] (masks3q2) ++
  signedCNF [49, 52, 70, 73, 406, 409, 415, 419, 742, 745, 749, 754, 1414, 1417, 1420, 1424] (masks3q3) ++
  signedCNF [50, 51, 70, 73, 406, 409, 415, 419, 742, 745, 749, 754, 1414, 1417, 1420, 1424] (masks3q4) ++
  signedCNF [53, 54, 70, 73, 406, 409, 415, 419, 742, 745, 749, 754, 1414, 1417, 1420, 1424] (masks3q5) ++
  signedCNF [55, 56, 57, 58, 59, 60, 61, 62, 63, 70, 73, 406, 409, 415, 419, 742, 745, 749, 754, 1414, 1417, 1420, 1424] (masks3q6) ++
  signedCNF [415, 416, 417, 418, 419, 420, 748, 749, 750, 754, 755, 756, 1420, 1421, 1422, 1423, 1424, 1425] (masks3q7) ++
  signedCNF [70, 71, 72, 73, 74, 75] (masks3q8) ++
  signedCNF [70, 71, 72, 73, 74, 75, 406, 407, 408, 409, 410, 411] (masks3q9) ++
  signedCNF [70, 71, 72, 73, 74, 75, 406, 407, 408, 409, 410, 411, 742, 743, 744, 745, 746, 747] (masks3q10) ++
  signedCNF [70, 71, 72, 73, 74, 75, 406, 407, 408, 409, 410, 411, 742, 743, 744, 745, 746, 747, 1414, 1415, 1416, 1417, 1418, 1419] (masks3q11 ++ masks3q12)
def t3x0 : CubeTree := .leaf
def t3x1 : CubeTree := .split 62 t3x0 t3x0
def t3x2 : CubeTree := .split 61 t3x0 t3x1
def t3x3 : CubeTree := .split 59 t3x1 t3x1
def t3x4 : CubeTree := .split 58 t3x2 t3x3
def t3x5 : CubeTree := .split 59 t3x1 t3x0
def t3x6 : CubeTree := .split 56 t3x5 t3x0
def t3x7 : CubeTree := .split 55 t3x4 t3x6
def t3x8 : CubeTree := .split 52 t3x7 t3x7
def t3x9 : CubeTree := .split 49 t3x8 t3x7
def t3x10 : CubeTree := .split 1417 t3x9 t3x0
def t3x11 : CubeTree := .split 1414 t3x10 t3x0
def t3x12 : CubeTree := .split 1418 t3x0 t3x0
def t3x13 : CubeTree := .split 1417 t3x0 t3x12
def t3x14 : CubeTree := .split 1414 t3x13 t3x13
def t3x15 : CubeTree := .split 745 t3x11 t3x14
def t3x16 : CubeTree := .split 1415 t3x12 t3x0
def t3x17 : CubeTree := .split 1414 t3x13 t3x16
def t3x18 : CubeTree := .split 742 t3x15 t3x17
def t3x19 : CubeTree := .split 746 t3x14 t3x14
def t3x20 : CubeTree := .split 745 t3x14 t3x19
def t3x21 : CubeTree := .split 1415 t3x13 t3x13
def t3x22 : CubeTree := .split 1414 t3x13 t3x21
def t3x23 : CubeTree := .split 746 t3x22 t3x22
def t3x24 : CubeTree := .split 745 t3x22 t3x23
def t3x25 : CubeTree := .split 742 t3x20 t3x24
def t3x26 : CubeTree := .split 409 t3x18 t3x25
def t3x27 : CubeTree := .split 745 t3x17 t3x23
def t3x28 : CubeTree := .split 746 t3x17 t3x22
def t3x29 : CubeTree := .split 743 t3x28 t3x17
def t3x30 : CubeTree := .split 742 t3x27 t3x29
def t3x31 : CubeTree := .split 406 t3x26 t3x30
def t3x32 : CubeTree := .split 410 t3x25 t3x25
def t3x33 : CubeTree := .split 409 t3x25 t3x32
def t3x34 : CubeTree := .split 743 t3x24 t3x24
def t3x35 : CubeTree := .split 742 t3x24 t3x34
def t3x36 : CubeTree := .split 410 t3x35 t3x35
def t3x37 : CubeTree := .split 409 t3x35 t3x36
def t3x38 : CubeTree := .split 406 t3x33 t3x37
def t3x39 : CubeTree := .split 73 t3x31 t3x38
def t3x40 : CubeTree := .split 409 t3x30 t3x36
def t3x41 : CubeTree := .split 410 t3x30 t3x35
def t3x42 : CubeTree := .split 407 t3x41 t3x30
def t3x43 : CubeTree := .split 406 t3x40 t3x42
def t3x44 : CubeTree := .split 70 t3x39 t3x43
def t3x45 : CubeTree := .split 1417 t3x0 t3x0
def t3x46 : CubeTree := .split 1414 t3x45 t3x0
def t3x47 : CubeTree := .split 745 t3x46 t3x14
def t3x48 : CubeTree := .split 742 t3x47 t3x17
def t3x49 : CubeTree := .split 409 t3x48 t3x25
def t3x50 : CubeTree := .split 406 t3x49 t3x30
def t3x51 : CubeTree := .split 73 t3x50 t3x38
def t3x52 : CubeTree := .split 70 t3x51 t3x43
def t3x53 : CubeTree := .split 1421 t3x52 t3x52
def t3x54 : CubeTree := .split 1420 t3x44 t3x53
def t3x55 : CubeTree := .split 1423 t3x52 t3x52
def t3x56 : CubeTree := .split 1424 t3x52 t3x52
def t3x57 : CubeTree := .split 1423 t3x52 t3x56
def t3x58 : CubeTree := .split 1421 t3x57 t3x57
def t3x59 : CubeTree := .split 1420 t3x55 t3x58
def t3x60 : CubeTree := .split 755 t3x59 t3x53
def t3x61 : CubeTree := .split 754 t3x54 t3x60
def t3x62 : CubeTree := .split 754 t3x53 t3x53
def t3x63 : CubeTree := .split 1421 t3x56 t3x52
def t3x64 : CubeTree := .split 755 t3x63 t3x52
def t3x65 : CubeTree := .split 754 t3x52 t3x56
def t3x66 : CubeTree := .split 749 t3x64 t3x65
def t3x67 : CubeTree := .split 748 t3x62 t3x66
def t3x68 : CubeTree := .split 416 t3x67 t3x52
def t3x69 : CubeTree := .split 415 t3x61 t3x68

def masks4q0 : List ℕ := [3]
def masks4q1 : List ℕ := [3]
def masks4q2 : List ℕ := [3, 1]
def masks4q3 : List ℕ := [1]
def masks4q4 : List ℕ := [1]
def masks4q5 : List ℕ := [1]
def masks4q6 : List ℕ := [1]
def masks4q7 : List ℕ := [1]
def masks4q8 : List ℕ := [1]
def masks4q9 : List ℕ := [1]
def masks4q10 : List ℕ := [1]
def masks4q11 : List ℕ := [3821, 3806, 3774, 3819, 3805, 3565, 3773, 3563, 3053, 3803, 3051, 3771, 3517, 3547, 3515, 3035]
def masks4q12 : List ℕ := [14605790, 15589085, 14609885, 14151134, 14597598, 14581214, 14609883, 14609879, 14610141, 15654621, 8314334, 15458013, 15195869, 14609373, 14608349, 14606045, 14540509, 14544349, 14605789, 15588829, 8248798, 14409437, 14147293, 14605277, 14604253, 15588827, 15588823, 15195614, 12508893, 8314589, 14597853, 14581469, 14147038, 12443357, 8249053, 14597597, 14581213, 14544347, 14544343, 8117726, 12049886, 7855582, 12312285, 8117981, 12050141, 7855837, 14597085, 14580701, 14596061, 14579677, 14515678, 14413277, 14151133, 15588317, 15587293, 14605787, 14605783, 14138846, 14384606, 14122462, 14413275, 14151131, 14597595, 14581211, 14413271, 14151127, 14597591, 14581207, 15654365, 14151389, 15653853, 15652829]
def masks4q13 : List ℕ := [15654363, 15654359, 14515933, 12508637, 8314333, 15457757, 15195613, 14543837, 14542813, 14139101, 14384861, 14122717, 12508125, 8313821, 12507101, 8312797, 15457755, 15195611, 15457751, 15195607, 8248797, 14409181, 14147037, 14532061, 14515677, 14539741, 14538717, 14540251, 14540247, 8117725, 12049885, 7855581, 14531549, 14515165, 14530525, 14514141, 14138845, 14384605, 14122461, 12442589, 8248285, 12441565, 8247261, 14409179, 14147035, 14532059, 14515675, 14409175, 14147031, 14532055, 14515671, 15457245, 14149597, 15194077, 12508635, 8314327, 15195101, 14411741, 15456221, 8314331, 12508631, 14145501, 12443099, 8248791, 8117213, 14400477, 14384093, 12048349, 7854045, 14137309, 14120925, 12312027]
def masks4q14 : List ℕ := [12049883, 8117719, 7855575, 14407645, 8248795, 12443095, 7855069, 14138333, 14121949, 12310493, 8116189, 14399453, 14383069, 8117723, 7855579, 12312023, 12049879, 14138843, 14384603, 14122459, 14400983, 14138839, 14384599, 14122455]
def masks4q15 : List ℕ := [190, 126, 237, 235, 231, 189, 125, 219, 187, 123, 215, 183, 119]
def masks4q16 : List ℕ := [48878, 32494, 60910, 60398, 59374, 48622, 32238, 56302, 48110, 31726, 55278, 47086, 30702, 32478, 60382, 59358, 56286, 55262, 32222, 48094, 31710, 47070, 30686, 60893, 32477, 60381, 59357, 32221, 56285, 55261, 31709, 47069, 30685]
def masks4q17 : List ℕ := [12513006, 8318702, 15593198, 15462126, 15199982, 12447470, 8253166, 14413550, 12316398, 8122094, 14151406, 12054254, 7859950, 8314606, 15458030, 15195886, 14409454, 14147310, 8249070, 12312302, 8117998, 12050158, 7855854, 15588846, 8314350, 15457774, 15195630, 8248814, 14409198, 14147054, 8117742, 12049902, 7855598, 8318686, 15462110, 15199966, 14413534, 14151390, 8253150, 12316382, 8122078, 12054238, 7859934, 8314590, 15458014, 15195870, 14409438, 14147294, 8249054, 12312286, 8117982, 12050142, 7855838, 15449822, 15187678, 14401246, 14139102, 12304094, 12041950, 8109790, 7847646, 8318430, 8252894, 15199710, 14151134, 8121822, 12053982, 7859678, 8314334, 8248798, 15195614, 14147038]
def masks4q18 : List ℕ := [8117726, 12049886, 7855582, 15187422, 14138846, 12041694, 7847390, 15593181, 8318685, 15462109, 15199965, 8253149, 14413533, 14151389, 8122077, 12054237, 7859933, 8314589, 8249053, 15195869, 14147293, 8117981, 12050141, 7855837, 15187677, 14139101, 12041949, 7847645, 15588829, 8314333, 15457757, 15195613, 8248797, 14409181, 14147037, 8117725, 12049885, 7855581, 15187421, 14138845, 12041693, 7847389, 15580125, 15449053, 15186909, 14400477, 14138333, 12041181]
def masks4q19 : List ℕ := [3203329774, 2129587950, 3991858926, 3958304494, 3891195630, 3186552558, 2112810734, 3689869038, 3152998126, 2079256302, 3622760174, 3085889262, 2012147438, 2128539374, 3957255918, 3890147054, 3688820462, 3621711598, 2111762158, 3151949550, 2078207726, 3084840686, 2011098862, 3990744814, 2128473838, 3957190382, 3890081518, 2111696622, 3688754926, 3621646062, 2078142190, 3084775150, 2011033326, 2129583854, 3958300398, 3891191534, 3689864942, 3622756078, 2112806638, 3152994030, 2079252206, 3085885166, 2012143342, 2128535278, 3957251822, 3890142958, 3688816366, 3621707502, 2111758062, 3151945454, 2078203630, 3084836590, 2011094766, 3955154670, 3888045806, 3686719214, 3619610350, 3149848302, 3082739438, 2076106478, 2008997614, 2129518318, 2112741102, 3891125998, 3622690542, 2079186670, 3085819630, 2012077806, 2128469742, 2111692526, 3890077422, 3621641966]
def masks4q20 : List ℕ := [2078138094, 3084771054, 2011029230, 3887980270, 3619544814, 3082673902, 2008932078, 3991854574, 2129583598, 3958300142, 3891191278, 2112806382, 3689864686, 3622755822, 2079251950, 3085884910, 2012143086, 2128535022, 2111757806, 3890142702, 3621707246, 2078203374, 3084836334, 2011094510, 3888045550, 3619610094, 3082739182, 2008997358, 3990740462, 2128469486, 3957186030, 3890077166, 2111692270, 3688750574, 3621641710, 2078137838, 3084770798, 2011028974, 3887980014, 3619544558, 3082673646, 2008931822, 3988512238, 3954957806, 3887848942, 3686522350, 3619413486, 3082542574, 2129587934, 3958304478, 3891195614, 3689869022, 3622760158, 2112810718, 3152998110, 2079256286, 3085889246, 2012147422, 2128539358, 3957255902, 3890147038, 3688820446, 3621711582, 2111762142, 3151949534, 2078207710, 3084840670, 2011098846, 3955158750, 3888049886, 3686723294, 3619614430]
def masks4q21 : List ℕ := [3149852382, 3082743518, 2076110558, 2009001694, 2129522398, 2112745182, 3891130078, 3622694622, 2079190750, 3085823710, 2012081886, 2128473822, 2111696606, 3890081502, 3621646046, 2078142174, 3084775134, 2011033310, 3887984350, 3619548894, 3082677982, 2008936158, 2129583838, 3958300382, 3891191518, 3689864926, 3622756062, 2112806622, 3152994014, 2079252190, 3085885150, 2012143326, 2128535262, 3957251806, 3890142942, 3688816350, 3621707486, 2111758046, 3151945438, 2078203614, 3084836574, 2011094750, 3955154654, 3888045790, 3686719198, 3619610334, 3149848286, 3082739422, 2076106462, 2008997598, 2129518302, 2112741086, 3891125982, 3622690526, 2079186654, 3085819614, 2012077790, 2128469726, 2111692510, 3890077406, 3621641950, 2078138078, 3084771038, 2011029214, 3887980254, 3619544798, 3082673886, 2008932062, 3958292190, 3891183326, 3689856734, 3622747870]
def masks4q22 : List ℕ := [3152985822, 3085876958, 2079243998, 2012135134, 3957243614, 3890134750, 3688808158, 3621699294, 3151937246, 3084828382, 2078195422, 2011086558, 3955146462, 3888037598, 3686711006, 3619602142, 3149840094, 3082731230, 2076098270, 2008989406, 3950952158, 3883843294, 3682516702, 3615407838, 3145645790, 3078536926, 2071903966, 2004795102, 3891117790, 3622682334, 3085811422, 2012069598, 3890069214, 3621633758, 3084762846, 2011021022, 3887972062, 3619536606, 3082665694, 2008923870, 3883777758, 3615342302, 3078471390, 2004729566, 2129587678, 2112810462, 3891195358, 3622759902, 2079256030, 3085888990, 2012147166, 2128539102, 2111761886, 3890146782, 3621711326, 2078207454, 3084840414, 2011098590, 3888049630, 3619614174, 3082743262, 2009001438, 2129522142, 2112744926, 3891129822, 3622694366, 2079190494, 3085823454, 2012081630, 2128473566, 2111696350, 3890081246]
def masks4q23 : List ℕ := [3621645790, 2078141918, 3084774878, 2011033054, 3887984094, 3619548638, 3082677726, 2008935902, 2129391070, 2112613854, 2079059422, 2011950558, 2128342494, 2111565278, 2078010846, 2010901982, 2129583582, 2112806366, 3891191262, 3622755806, 2079251934, 3085884894, 2012143070, 2128535006, 2111757790, 3890142686, 3621707230, 2078203358, 3084836318, 2011094494, 3888045534, 3619610078, 3082739166, 2008997342, 2129518046, 2112740830, 3891125726, 3622690270, 2079186398, 3085819358, 2012077534, 2128469470, 2111692254, 3890077150, 3621641694, 2078137822, 3084770782, 2011028958, 3887979998, 3619544542, 3082673630, 2008931806, 2129386974, 2112609758, 2079055326, 2011946462, 2128338398, 2111561182, 2078006750, 2010897886, 3891183070, 3622747614, 3085876702, 2012134878, 3890134494, 3621699038, 3084828126, 2011086302, 3888037342, 3619601886, 3082730974, 2008989150]
def masks4q24 : List ℕ := [3883843038, 3615407582, 3078536670, 2004794846, 3891117534, 3622682078, 3085811166, 2012069342, 3890068958, 3621633502, 3084762590, 2011020766, 3887971806, 3619536350, 3082665438, 2008923614, 3883777502, 3615342046, 3078471134, 2004729310, 3991858909, 2129587933, 3958304477, 3891195613, 2112810717, 3689869021, 3622760157, 2079256285, 3085889245, 2012147421, 2128539357, 2111762141, 3890147037, 3621711581, 2078207709, 3084840669, 2011098845, 3888049885, 3619614429, 3082743517, 2009001693, 3990744797, 2128473821, 3957190365, 3890081501, 2111696605, 3688754909, 3621646045, 2078142173, 3084775133, 2011033309, 3887984349, 3619548893, 3082677981, 2008936157, 3988516573, 3954962141, 3887853277, 3686526685, 3619417821, 3082546909, 2129583837, 2112806621, 3891191517, 3622756061, 2079252189, 3085885149, 2012143325, 2128535261, 2111758045, 3890142941, 3621707485]
def masks4q25 : List ℕ := [2078203613, 3084836573, 2011094749, 3888045789, 3619610333, 3082739421, 2008997597, 2129518301, 2112741085, 3891125981, 3622690525, 2079186653, 3085819613, 2012077789, 2128469725, 2111692509, 3890077405, 3621641949, 2078138077, 3084771037, 2011029213, 3887980253, 3619544797, 3082673885, 2008932061, 2129387229, 2112610013, 2079055581, 2011946717, 2128338653, 2111561437, 2078007005, 2010898141, 3891183325, 3622747869, 3085876957, 2012135133, 3890134749, 3621699293, 3084828381, 2011086557, 3888037597, 3619602141, 3082731229, 2008989405, 3883843293, 3615407837, 3078536925, 2004795101, 3891117789, 3622682333, 3085811421, 2012069597, 3890069213, 3621633757, 3084762845, 2011021021, 3887972061, 3619536605, 3082665693, 2008923869, 3883777757, 3615342301, 3078471389, 2004729565, 3991854557, 2129583581, 3958300125, 3891191261, 2112806365, 3689864669, 3622755805]
def masks4q26 : List ℕ := [2079251933, 3085884893, 2012143069, 2128535005, 2111757789, 3890142685, 3621707229, 2078203357, 3084836317, 2011094493, 3888045533, 3619610077, 3082739165, 2008997341, 3990740445, 2128469469, 3957186013, 3890077149, 2111692253, 3688750557, 3621641693, 2078137821, 3084770781, 2011028957, 3887979997, 3619544541, 3082673629, 2008931805, 3988512221, 3954957789, 3887848925, 3686522333, 3619413469, 3082542557, 3891183069, 3622747613, 3085876701, 2012134877, 3890134493, 3621699037, 3084828125, 2011086301, 3888037341, 3619601885, 3082730973, 2008989149, 3883843037, 3615407581, 3078536669, 2004794845, 3891117533, 3622682077, 3085811165, 2012069341, 3890068957, 3621633501, 3084762589, 2011020765, 3887971805, 3619536349, 3082665437, 2008923613, 3883777501, 3615342045, 3078471133, 2004729309, 3991845853, 3958291421, 3891182557, 3689855965, 3622747101, 3085876189]
def masks4q27 : List ℕ := [3990731741, 3957177309, 3890068445, 3688741853, 3621632989, 3084762077, 3988503517, 3954949085, 3887840221, 3686513629, 3619404765, 3082533853, 3984047069, 3950492637, 3883383773, 3682057181, 3614948317, 3078077405]
def rest4 : List Clause :=
  signedCNF [554, 998] (masks4q0) ++
  signedCNF [1006, 1898] (masks4q1) ++
  signedCNF [558, 1894] (masks4q2) ++
  signedCNF [65, 69, 93, 97, 541, 545, 553, 558, 989, 993, 998, 1005, 1885, 1889, 1893, 1898] (masks4q3) ++
  signedCNF [66, 67, 93, 97, 541, 545, 553, 558, 989, 993, 998, 1005, 1885, 1889, 1893, 1898] (masks4q4) ++
  signedCNF [67, 68, 93, 97, 541, 545, 553, 558, 989, 993, 998, 1005, 1885, 1889, 1893, 1898] (masks4q5) ++
  signedCNF [70, 71, 93, 97, 541, 545, 553, 558, 989, 993, 998, 1005, 1885, 1889, 1893, 1898] (masks4q6) ++
  signedCNF [71, 72, 93, 97, 541, 545, 553, 558, 989, 993, 998, 1005, 1885, 1889, 1893, 1898] (masks4q7) ++
  signedCNF [75, 76, 93, 97, 541, 545, 553, 558, 989, 993, 998, 1005, 1885, 1889, 1893, 1898] (masks4q8) ++
  signedCNF [79, 80, 93, 97, 541, 545, 553, 558, 989, 993, 998, 1005, 1885, 1889, 1893, 1898] (masks4q9) ++
  signedCNF [83, 84, 93, 97, 541, 545, 553, 558, 989, 993, 998, 1005, 1885, 1889, 1893, 1898] (masks4q10) ++
  signedCNF [73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 93, 97, 541, 545, 553, 558, 989, 993, 998, 1005, 1885, 1889, 1893, 1898] (masks4q11) ++
  signedCNF [553, 554, 555, 556, 557, 558, 559, 560, 997, 998, 999, 1000, 1005, 1006, 1007, 1008, 1893, 1894, 1895, 1896, 1897, 1898, 1899, 1900] (masks4q12 ++ masks4q13 ++ masks4q14) ++
  signedCNF [93, 94, 95, 96, 97, 98, 99, 100] (masks4q15) ++
  signedCNF [93, 94, 95, 96, 97, 98, 99, 100, 541, 542, 543, 544, 545, 546, 547, 548] (masks4q16) ++
  signedCNF [93, 94, 95, 96, 97, 98, 99, 100, 541, 542, 543, 544, 545, 546, 547, 548, 989, 990, 991, 992, 993, 994, 995, 996] (masks4q17 ++ masks4q18) ++
  signedCNF [93, 94, 95, 96, 97, 98, 99, 100, 541, 542, 543, 544, 545, 546, 547, 548, 989, 990, 991, 992, 993, 994, 995, 996, 1885, 1886, 1887, 1888, 1889, 1890, 1891, 1892] (masks4q19 ++ masks4q20 ++ masks4q21 ++ masks4q22 ++ masks4q23 ++ masks4q24 ++ masks4q25 ++ masks4q26 ++ masks4q27)
def t4x0 : CubeTree := .leaf
def t4x1 : CubeTree := .split 82 t4x0 t4x0
def t4x2 : CubeTree := .split 81 t4x0 t4x1
def t4x3 : CubeTree := .split 78 t4x1 t4x1
def t4x4 : CubeTree := .split 77 t4x2 t4x3
def t4x5 : CubeTree := .split 78 t4x1 t4x0
def t4x6 : CubeTree := .split 74 t4x5 t4x0
def t4x7 : CubeTree := .split 73 t4x4 t4x6
def t4x8 : CubeTree := .split 69 t4x7 t4x7
def t4x9 : CubeTree := .split 65 t4x8 t4x7
def t4x10 : CubeTree := .split 1889 t4x9 t4x0
def t4x11 : CubeTree := .split 1885 t4x10 t4x0
def t4x12 : CubeTree := .split 1890 t4x0 t4x0
def t4x13 : CubeTree := .split 1889 t4x0 t4x12
def t4x14 : CubeTree := .split 1885 t4x13 t4x13
def t4x15 : CubeTree := .split 993 t4x11 t4x14
def t4x16 : CubeTree := .split 1886 t4x12 t4x0
def t4x17 : CubeTree := .split 1885 t4x13 t4x16
def t4x18 : CubeTree := .split 989 t4x15 t4x17
def t4x19 : CubeTree := .split 1891 t4x0 t4x0
def t4x20 : CubeTree := .split 1890 t4x0 t4x19
def t4x21 : CubeTree := .split 1889 t4x0 t4x20
def t4x22 : CubeTree := .split 1885 t4x21 t4x21
def t4x23 : CubeTree := .split 994 t4x14 t4x22
def t4x24 : CubeTree := .split 993 t4x14 t4x23
def t4x25 : CubeTree := .split 1886 t4x13 t4x13
def t4x26 : CubeTree := .split 1885 t4x13 t4x25
def t4x27 : CubeTree := .split 1886 t4x21 t4x21
def t4x28 : CubeTree := .split 1885 t4x21 t4x27
def t4x29 : CubeTree := .split 994 t4x26 t4x28
def t4x30 : CubeTree := .split 993 t4x26 t4x29
def t4x31 : CubeTree := .split 989 t4x24 t4x30
def t4x32 : CubeTree := .split 545 t4x18 t4x31
def t4x33 : CubeTree := .split 993 t4x17 t4x29
def t4x34 : CubeTree := .split 994 t4x17 t4x28
def t4x35 : CubeTree := .split 1887 t4x19 t4x0
def t4x36 : CubeTree := .split 1886 t4x20 t4x35
def t4x37 : CubeTree := .split 1885 t4x21 t4x36
def t4x38 : CubeTree := .split 990 t4x34 t4x37
def t4x39 : CubeTree := .split 989 t4x33 t4x38
def t4x40 : CubeTree := .split 541 t4x32 t4x39
def t4x41 : CubeTree := .split 995 t4x22 t4x22
def t4x42 : CubeTree := .split 994 t4x22 t4x41
def t4x43 : CubeTree := .split 993 t4x22 t4x42
def t4x44 : CubeTree := .split 995 t4x28 t4x28
def t4x45 : CubeTree := .split 994 t4x28 t4x44
def t4x46 : CubeTree := .split 993 t4x28 t4x45
def t4x47 : CubeTree := .split 989 t4x43 t4x46
def t4x48 : CubeTree := .split 546 t4x31 t4x47
def t4x49 : CubeTree := .split 545 t4x31 t4x48
def t4x50 : CubeTree := .split 1887 t4x13 t4x13
def t4x51 : CubeTree := .split 1886 t4x13 t4x50
def t4x52 : CubeTree := .split 1885 t4x13 t4x51
def t4x53 : CubeTree := .split 1887 t4x21 t4x21
def t4x54 : CubeTree := .split 1886 t4x21 t4x53
def t4x55 : CubeTree := .split 1885 t4x21 t4x54
def t4x56 : CubeTree := .split 994 t4x52 t4x55
def t4x57 : CubeTree := .split 993 t4x52 t4x56
def t4x58 : CubeTree := .split 990 t4x30 t4x57
def t4x59 : CubeTree := .split 989 t4x30 t4x58
def t4x60 : CubeTree := .split 995 t4x55 t4x55
def t4x61 : CubeTree := .split 994 t4x55 t4x60
def t4x62 : CubeTree := .split 993 t4x55 t4x61
def t4x63 : CubeTree := .split 990 t4x46 t4x62
def t4x64 : CubeTree := .split 989 t4x46 t4x63
def t4x65 : CubeTree := .split 546 t4x59 t4x64
def t4x66 : CubeTree := .split 545 t4x59 t4x65
def t4x67 : CubeTree := .split 541 t4x49 t4x66
def t4x68 : CubeTree := .split 97 t4x40 t4x67
def t4x69 : CubeTree := .split 545 t4x39 t4x65
def t4x70 : CubeTree := .split 546 t4x39 t4x64
def t4x71 : CubeTree := .split 993 t4x37 t4x61
def t4x72 : CubeTree := .split 994 t4x37 t4x60
def t4x73 : CubeTree := .split 995 t4x37 t4x55
def t4x74 : CubeTree := .split 991 t4x73 t4x37
def t4x75 : CubeTree := .split 990 t4x72 t4x74
def t4x76 : CubeTree := .split 989 t4x71 t4x75
def t4x77 : CubeTree := .split 542 t4x70 t4x76
def t4x78 : CubeTree := .split 541 t4x69 t4x77
def t4x79 : CubeTree := .split 93 t4x68 t4x78
def t4x80 : CubeTree := .split 1889 t4x0 t4x0
def t4x81 : CubeTree := .split 1885 t4x80 t4x0
def t4x82 : CubeTree := .split 993 t4x81 t4x14
def t4x83 : CubeTree := .split 989 t4x82 t4x17
def t4x84 : CubeTree := .split 545 t4x83 t4x31
def t4x85 : CubeTree := .split 541 t4x84 t4x39
def t4x86 : CubeTree := .split 97 t4x85 t4x67
def t4x87 : CubeTree := .split 93 t4x86 t4x78
def t4x88 : CubeTree := .split 1894 t4x87 t4x87
def t4x89 : CubeTree := .split 1893 t4x79 t4x88
def t4x90 : CubeTree := .split 1897 t4x87 t4x87
def t4x91 : CubeTree := .split 1898 t4x87 t4x87
def t4x92 : CubeTree := .split 1897 t4x87 t4x91
def t4x93 : CubeTree := .split 1894 t4x92 t4x92
def t4x94 : CubeTree := .split 1893 t4x90 t4x93
def t4x95 : CubeTree := .split 1006 t4x94 t4x88
def t4x96 : CubeTree := .split 1005 t4x89 t4x95
def t4x97 : CubeTree := .split 1005 t4x88 t4x88
def t4x98 : CubeTree := .split 1894 t4x91 t4x87
def t4x99 : CubeTree := .split 1006 t4x98 t4x87
def t4x100 : CubeTree := .split 1895 t4x87 t4x87
def t4x101 : CubeTree := .split 1895 t4x91 t4x91
def t4x102 : CubeTree := .split 1005 t4x100 t4x101
def t4x103 : CubeTree := .split 998 t4x99 t4x102
def t4x104 : CubeTree := .split 997 t4x97 t4x103
def t4x105 : CubeTree := .split 554 t4x104 t4x87
def t4x106 : CubeTree := .split 553 t4x96 t4x105

def masks6q0 : List ℕ := [3]
def masks6q1 : List ℕ := [3]
def masks6q2 : List ℕ := [3, 1]
def masks6q3 : List ℕ := [1]
def masks6q4 : List ℕ := [1]
def masks6q5 : List ℕ := [1]
def masks6q6 : List ℕ := [1]
def masks6q7 : List ℕ := [1]
def masks6q8 : List ℕ := [1]
def masks6q9 : List ℕ := [1]
def masks6q10 : List ℕ := [1]
def masks6q11 : List ℕ := [1]
def masks6q12 : List ℕ := [1]
def masks6q13 : List ℕ := [1]
def masks6q14 : List ℕ := [1]
def masks6q15 : List ℕ := [1]
def masks6q16 : List ℕ := [1]
def masks6q17 : List ℕ := [1]
def masks6q18 : List ℕ := [1]
def masks6q19 : List ℕ := [1]
def masks6q20 : List ℕ := [1]
def masks6q21 : List ℕ := [257981, 257918, 257790, 257979, 257917, 253885, 257789, 253883, 245693, 257915, 245691, 257787, 253693, 253819, 253691, 245627]
def masks6q22 : List ℕ := [66554683262, 67611651965, 66554945405, 66437504894, 66303287166, 66034851710, 66554158974, 66553110398, 66551013246, 66546818942, 66554945403, 66554945399, 66554945391, 66554945375, 66554949501, 67628429181, 60112232318, 51522297726, 34342428542, 67578097533, 67510988669, 67376770941, 67108335485, 66554937213, 66554920829, 66554888061, 66554822525, 66554687357, 66537910141, 66538168189, 66554683261, 67611647869, 60095455102, 51505520510, 34325651326, 66504355709, 66437246845, 66303029117, 66034593661, 66554675069, 66554658685, 66554625917, 66554560381, 67611647867, 67611647863, 67611647855, 67611647839, 67510984574, 67376766846, 67108331390, 64407203709, 60112236413, 51522301821, 34342432637, 66554163069, 66553114493, 66551017341, 66546823037, 66437242750, 66303025022, 66034589566, 64390426493, 60095459197, 51505524605, 34325655421, 66554158973, 66553110397, 66551013245, 66546818941, 66538168187, 66538168183, 66538168175]
def masks6q23 : List ℕ := [66538168159, 60061900670, 51471966078, 34292096894, 64289759102, 59994791806, 51404857214, 34224988030, 64155541374, 59860574078, 51270639486, 34090770302, 63887105918, 59592138622, 51002204030, 33822334846, 64356872061, 60061904765, 51471970173, 34292100989, 64289763197, 59994795901, 51404861309, 34224992125, 64155545469, 59860578173, 51270643581, 34090774397, 63887110013, 59592142717, 51002208125, 33822338941, 66554150781, 66553102205, 66551005053, 66546810749, 66554134397, 66553085821, 66550988669, 66546794365, 66554101629, 66553053053, 66550955901, 66546761597, 66554036093, 66552987517, 66550890365, 66546696061, 66536333182, 66534236030, 66530041726, 66504613757, 66437504893, 66303287165, 66034851709, 67611639677, 67611623293, 67611590525, 67611524989, 66554683259, 66554683255, 66554683247, 66554683231, 66436718462, 66302500734, 66034065278, 66502778750, 66435669886, 66301452158, 66033016702, 66500681598, 66433572734]
def masks6q24 : List ℕ := [66299355006, 66030919550, 66496487294, 66429378430, 66295160702, 66026725246, 66504613755, 66437504891, 66303287163, 66034851707, 66554158971, 66553110395, 66551013243, 66546818939, 66504613751, 66437504887, 66303287159, 66034851703, 66554158967, 66553110391, 66551013239, 66546818935, 66504613743, 66437504879, 66303287151, 66034851695, 66554158959, 66553110383, 66551013231, 66546818927, 66504613727, 66437504863, 66303287135, 66034851679, 66554158943, 66553110367, 66551013215, 66546818911, 67628425085, 66437508989, 66303291261, 66034855805, 67628416893, 67628400509, 67628367741, 67628302205, 67628425083, 67628425079, 67628425071, 67628425055, 66536337277, 66534240125, 66530045821, 64407199613, 60112232317, 51522297725, 34342428541, 67578093437, 67510984573, 67376766845, 67108331389, 66538159997, 66538143613, 66538110845, 66538045309, 66436722557, 66302504829, 66034069373, 66502782845, 66435673981, 66301456253, 66033020797]
def masks6q25 : List ℕ := [66500685693, 66433576829, 66299359101, 66030923645, 66496491389, 66429382525, 66295164797, 66026729341, 64407191421, 60112224125, 51522289533, 34342420349, 64407175037, 60112207741, 51522273149, 34342403965, 64407142269, 60112174973, 51522240381, 34342371197, 64407076733, 60112109437, 51522174845, 34342305661, 67578093435, 67510984571, 67376766843, 67108331387, 67578093431, 67510984567, 67376766839, 67108331383, 67578093423, 67510984559, 67376766831, 67108331375, 67578093407, 67510984543, 67376766815, 67108331359, 60095455101, 51505520509, 34325651325, 66504351613, 66437242749, 66303025021, 66034589565, 66537381757, 66536333181, 66534236029, 66530041725, 66537897853, 66537881469, 66537848701, 66537783165, 66537906043, 66537906039, 66537906031, 66537906015, 60061900669, 51471966077, 34292096893, 64289759101, 59994791805, 51404857213, 34224988029, 64155541373, 59860574077, 51270639485, 34090770301, 63887105917, 59592138621]
def masks6q26 : List ℕ := [51002204029, 33822334845, 66537373565, 66536324989, 66534227837, 66530033533, 66537357181, 66536308605, 66534211453, 66530017149, 66537324413, 66536275837, 66534178685, 66529984381, 66537258877, 66536210301, 66534113149, 66529918845, 66436718461, 66302500733, 66034065277, 66502778749, 66435669885, 66301452157, 66033016701, 66500681597, 66433572733, 66299355005, 66030919549, 66496487293, 66429378429, 66295160701, 66026725245, 64390414205, 60095446909, 51505512317, 34325643133, 64390397821, 60095430525, 51505495933, 34325626749, 64390365053, 60095397757, 51505463165, 34325593981, 64390299517, 60095332221, 51505397629, 34325528445, 66504351611, 66437242747, 66303025019, 66034589563, 66537381755, 66536333179, 66534236027, 66530041723, 66504351607, 66437242743, 66303025015, 66034589559, 66537381751, 66536333175, 66534236023, 66530041719, 66504351599, 66437242735, 66303025007, 66034589551, 66537381743, 66536333167, 66534236015]
def masks6q27 : List ℕ := [66530041711, 66504351583, 66437242719, 66303024991, 66034589535, 66537381727, 66536333151, 66534235999, 66530041695, 67578085245, 66437480317, 67510959997, 66303229821, 67376709501, 66034728829, 67108208509, 64407199611, 60112232311, 51522297711, 34342428511, 66303278973, 66034843517, 67510976381, 67376758653, 67108323197, 66504589181, 66303262589, 66034827133, 67578068861, 67376742269, 67108306813, 66504556413, 66437447549, 66034794365, 67578036093, 67510927229, 67108274045, 66504490877, 66437382013, 66303164285, 67577970557, 67510861693, 67376643965, 60112232315, 51522297723, 34342428539, 64407199607, 51522297719, 34342428535, 64407199599, 60112232303, 34342428527, 64407199583, 60112232287, 51522297695, 66437218173, 66302967677, 66034466685, 64390422395, 60095455095, 51505520495, 34325651295, 60061892477, 51471957885, 34292088701, 66503819133, 66502770557, 66500673405, 66496479101, 64289734525, 59994767229, 51404832637]
def masks6q28 : List ℕ := [34224963453, 66436693885, 66435645309, 66433548157, 66429353853, 64155484029, 59860516733, 51270582141, 34090712957, 66302443389, 66301394813, 66299297661, 66295103357, 63886983037, 59592015741, 51002081149, 33822211965, 66033942397, 66032893821, 66030796669, 66026602365, 64356867963, 64289759099, 64155541371, 63887105915, 60061900663, 59994791799, 59860574071, 59592138615, 51471966063, 51404857199, 51270639471, 51002204015, 34292096863, 34224987999, 34090770271, 33822334815, 66303016829, 66034581373, 66504327037, 66303000445, 66034564989, 66504294269, 66437185405, 66034532221, 66504228733, 66437119869, 66302902141, 60095455099, 51505520507, 34325651323, 64390422391, 51505520503, 34325651319, 64390422383, 60095455087, 34325651311, 64390422367, 60095455071, 51505520479, 59994783613, 51404849021, 34224979837, 64155533181, 59860565885, 51270631293, 34090762109, 63887097725, 59592130429, 51002195837, 33822326653, 66436710269]
def masks6q29 : List ℕ := [66302492541, 66034057085, 66435661693, 66301443965, 66033008509, 66433564541, 66299346813, 66030911357, 66429370237, 66295152509, 66026717053, 64356843389, 60061876093, 51471941501, 34292072317, 64155516797, 59860549501, 51270614909, 34090745725, 63887081341, 59592114045, 51002179453, 33822310269, 66503802749, 66302476157, 66034040701, 66502754173, 66301427581, 66032992125, 66500657021, 66299330429, 66030894973, 66496462717, 66295136125, 66026700669, 64356810621, 60061843325, 51471908733, 34292039549, 64289701757, 59994734461, 51404799869, 34224930685, 63887048573, 59592081277, 51002146685, 33822277501, 66503769981, 66436661117, 66034007933, 66502721405, 66435612541, 66032959357, 66500624253, 66433515389, 66030862205, 66496429949, 66429321085, 66026667901, 64356745085, 60061777789, 51471843197, 34291974013, 64289636221, 59994668925, 51404734333, 34224865149, 64155418493, 59860451197, 51270516605, 34090647421, 66503704445]
def masks6q30 : List ℕ := [66436595581, 66302377853, 66502655869, 66435547005, 66301329277, 66500558717, 66433449853, 66299232125, 66496364413, 66429255549, 66295037821, 60061900667, 51471966075, 34292096891, 59994791803, 51404857211, 34224988027, 59860574075, 51270639483, 34090770299, 59592138619, 51002204027, 33822334843, 64356867959, 51471966071, 34292096887, 64289759095, 51404857207, 34224988023, 64155541367, 51270639479, 34090770295, 63887105911, 51002204023, 33822334839, 64356867951, 60061900655, 34292096879, 64289759087, 59994791791, 34224988015, 64155541359, 59860574063, 34090770287, 63887105903, 59592138607, 33822334831, 64356867935, 60061900639, 51471966047, 64289759071, 59994791775, 51404857183, 64155541343, 59860574047, 51270639455, 63887105887, 59592138591, 51002203999, 66436718459, 66302500731, 66034065275, 66502778747, 66435669883, 66301452155, 66033016699, 66500681595, 66433572731, 66299355003, 66030919547, 66496487291, 66429378427]
def masks6q31 : List ℕ := [66295160699, 66026725243, 66503827319, 66436718455, 66302500727, 66034065271, 66502778743, 66435669879, 66301452151, 66033016695, 66500681591, 66433572727, 66299354999, 66030919543, 66496487287, 66429378423, 66295160695, 66026725239, 66503827311, 66436718447, 66302500719, 66034065263, 66502778735, 66435669871, 66301452143, 66033016687, 66500681583, 66433572719, 66299354991, 66030919535, 66496487279, 66429378415, 66295160687, 66026725231, 66503827295, 66436718431, 66302500703, 66034065247, 66502778719, 66435669855, 66301452127, 66033016671, 66500681567, 66433572703, 66299354975, 66030919519, 66496487263, 66429378399, 66295160671, 66026725215]
def masks6q32 : List ℕ := [3838, 3582, 3070, 2046, 4029, 4027, 4023, 4015, 3999, 3837, 3581, 3069, 2045, 3963, 3835, 3579, 3067, 2043, 3959, 3831, 3575, 3063, 2039, 3951, 3823, 3567, 3055, 2031, 3935, 3807, 3551, 3039, 2015]
def masks6q33 : List ℕ := [15724478, 14675902, 12578750, 8384446, 16506814, 16498622, 16482238, 16449470, 16383934, 15720382, 14671806, 12574654, 8380350, 16236478, 15712190, 14663614, 12566462, 8372158, 16220094, 15695806, 14647230, 12550078, 8355774, 16187326, 15663038, 14614462, 12517310, 8323006, 16121790, 15597502, 14548926, 12451774, 8257470, 14675838, 12578686, 8384382, 16498558, 16482174, 16449406, 16383870, 16236414, 16220030, 16187262, 16121726, 14671742, 12574590, 8380286, 15712126, 14663550, 12566398, 8372094, 15695742, 14647166, 12550014, 8355710, 15662974, 14614398, 12517246, 8322942, 15597438, 14548862, 12451710, 8257406, 16506749, 14675837, 12578685, 8384381, 16498557, 16482173, 16449405, 16383869, 14671741]
def masks6q34 : List ℕ := [12574589, 8380285, 16236413, 16220029, 16187261, 16121725, 14663549, 12566397, 8372093, 15695741, 14647165, 12550013, 8355709, 15662973, 14614397, 12517245, 8322941, 15597437, 14548861, 12451709, 8257405]
def masks6q35 : List ℕ := [64407465918, 60112498622, 51522564030, 34342694846, 67611914174, 67578359742, 67511250878, 67377033150, 67108597694, 64390688702, 60095721406, 51505786814, 34325917630, 66504617918, 64357134270, 60062166974, 51472232382, 34292363198, 66437509054, 64290025406, 59995058110, 51405123518, 34225254334, 66303291326, 64155807678, 59860840382, 51270905790, 34091036606, 66034855870, 63887372222, 59592404926, 51002470334, 33822601150, 60112236478, 51522301886, 34342432702, 67578097598, 67510988734, 67376771006, 67108335550, 66504355774, 66437246910, 66303029182, 66034593726, 60095459262, 51505524670, 34325655486, 64356872126, 60061904830, 51471970238, 34292101054, 64289763262, 59994795966, 51404861374, 34224992190, 64155545534, 59860578238, 51270643646, 34090774462, 63887110078, 59592142782, 51002208190, 33822339006, 67611647934, 60112232382, 51522297790, 34342428606, 67578093502, 67510984638, 67376766910, 67108331454, 60095455166]
def masks6q36 : List ℕ := [51505520574, 34325651390, 66504351678, 66437242814, 66303025086, 66034589630, 60061900734, 51471966142, 34292096958, 64289759166, 59994791870, 51404857278, 34224988094, 64155541438, 59860574142, 51270639550, 34090770366, 63887105982, 59592138686, 51002204094, 33822334910, 60112498558, 51522563966, 34342694782, 67578359678, 67511250814, 67377033086, 67108597630, 66504617854, 66437508990, 66303291262, 66034855806, 60095721342, 51505786750, 34325917566, 64357134206, 60062166910, 51472232318, 34292363134, 64290025342, 59995058046, 51405123454, 34225254270, 64155807614, 59860840318, 51270905726, 34091036542, 63887372158, 59592404862, 51002470270, 33822601086, 60112236414, 51522301822, 34342432638, 67578097534, 67510988670, 67376770942, 67108335486, 66504355710, 66437246846, 66303029118, 66034593662, 60095459198, 51505524606, 34325655422, 64356872062, 60061904766, 51471970174, 34292100990, 64289763198, 59994795902, 51404861310]
def masks6q37 : List ℕ := [34224992126, 64155545470, 59860578174, 51270643582, 34090774398, 63887110014, 59592142718, 51002208126, 33822338942, 51521777534, 34341908350, 67577573246, 67510464382, 67376246654, 67107811198, 66503831422, 66436722558, 66302504830, 66034069374, 64356347774, 64289238910, 64155021182, 63886585726, 51505000318, 34325131134, 60061380478, 51471445886, 34291576702, 59994271614, 51404337022, 34224467838, 59860053886, 51270119294, 34090250110, 59591618430, 51001683838, 33821814654, 60112494462, 51522559870, 34342690686, 60095717246, 51505782654, 34325913470, 67511246718, 67377028990, 67108593534, 66437504894, 66303287166, 66034851710, 60062162814, 51472228222, 34292359038, 64290021246, 59995053950, 51405119358, 34225250174, 64155803518, 59860836222, 51270901630, 34091032446, 63887368062, 59592400766, 51002466174, 33822596990, 60112232318, 51522297726, 34342428542, 60095455102, 51505520510, 34325651326, 67510984574, 67376766846]
def masks6q38 : List ℕ := [67108331390, 66437242750, 66303025022, 66034589566, 60061900670, 51471966078, 34292096894, 64289759102, 59994791806, 51404857214, 34224988030, 64155541374, 59860574078, 51270639486, 34090770302, 63887105918, 59592138622, 51002204030, 33822334846, 51521773438, 34341904254, 51504996222, 34325127038, 67510460286, 67376242558, 67107807102, 66436718462, 66302500734, 66034065278, 64289234814, 64155017086, 63886581630, 51471441790, 34291572606, 59994267518, 51404332926, 34224463742, 59860049790, 51270115198, 34090246014, 59591614334, 51001679742, 33821810558, 67611914109, 60112498557, 51522563965, 34342694781, 67578359677, 67511250813, 67377033085, 67108597629, 60095721341, 51505786749, 34325917565, 66504617853, 66437508989, 66303291261, 66034855805, 60062166909, 51472232317, 34292363133, 64290025341, 59995058045, 51405123453, 34225254269, 64155807613, 59860840317, 51270905725, 34091036541, 63887372157, 59592404861, 51002470269]
def masks6q39 : List ℕ := [33822601085, 60112236413, 51522301821, 34342432637, 60095459197, 51505524605, 34325655421, 67510988669, 67376770941, 67108335485, 66437246845, 66303029117, 66034593661, 60061904765, 51471970173, 34292100989, 64289763197, 59994795901, 51404861309, 34224992125, 64155545469, 59860578173, 51270643581, 34090774397, 63887110013, 59592142717, 51002208125, 33822338941, 51521777533, 34341908349, 51505000317, 34325131133, 67510464381, 67376246653, 67107811197, 66436722557, 66302504829, 66034069373, 64289238909, 64155021181, 63886585725, 51471445885, 34291576701, 59994271613, 51404337021, 34224467837, 59860053885, 51270119293, 34090250109, 59591618429, 51001683837, 33821814653, 67611647869, 60112232317, 51522297725, 34342428541, 67578093437, 67510984573, 67376766845, 67108331389, 60095455101, 51505520509, 34325651325, 66504351613, 66437242749, 66303025021, 66034589565, 60061900669, 51471966077, 34292096893, 64289759101, 59994791805]
def masks6q40 : List ℕ := [51404857213, 34224988029, 64155541373, 59860574077, 51270639485, 34090770301, 63887105917, 59592138621, 51002204029, 33822334845, 51521773437, 34341904253, 51504996221, 34325127037, 67510460285, 67376242557, 67107807101, 66436718461, 66302500733, 66034065277, 64289234813, 64155017085, 63886581629, 51471441789, 34291572605, 59994267517, 51404332925, 34224463741, 59860049789, 51270115197, 34090246013, 59591614333, 51001679741, 33821810557, 67611115389, 67577560957, 51521765245, 34341896061, 67510452093, 67376234365, 67107798909, 66503819133, 51504988029, 34325118845, 66436710269, 66302492541, 66034057085, 51471433597, 34291564413, 64289226621, 64155008893, 63886573437, 51404324733, 34224455549, 59860041597, 51270107005, 34090237821, 59591606141, 51001671549, 33821802365]
def masks6q41 : List ℕ := [263812980404158, 246220794359742, 211036422270910, 140667678093246, 276938400460734, 276800961507262, 276526083600318, 275976327786430, 274876816158654, 263744260927422, 246152074883006, 210967702794174, 140598958616510, 272402914996158, 263606821973950, 246014635929534, 210830263840702, 140461519663038, 272128037089214, 263331944067006, 245739758022590, 210555385933758, 140186641756094, 271578281275326, 262782188253118, 245190002208702, 210005630119870, 139636885942206, 270478769647550, 261682676625342, 244090490580926, 208906118492094, 138537374314430, 246219720617918, 211035348529086, 140666604351422, 276799887765438, 276525009858494, 275975254044606, 274875742416830, 272401841254334, 272126963347390, 271577207533502, 270477695905726, 246151001141182, 210966629052350, 140597884874686, 263605748232126, 246013562187710, 210829190098878, 140460445921214, 263330870325182, 245738684280766, 210554312191934, 140185568014270, 262781114511294, 245188928466878, 210004556378046, 139635812200382, 261681602883518, 244089416839102, 208905044750270, 138536300572606, 276937309941694, 246219703840702, 211035331751870, 140666587574206, 276799870988222, 276524993081278, 275975237267390, 274875725639614, 246150984363966]
def masks6q42 : List ℕ := [210966612275134, 140597868097470, 272401824477118, 272126946570174, 271577190756286, 270477679128510, 246013545410494, 210829173321662, 140460429143998, 263330853547966, 245738667503550, 210554295414718, 140185551237054, 262781097734078, 245188911689662, 210004539600830, 139635795423166, 261681586106302, 244089400061886, 208905027973054, 138536283795390, 246220794097598, 211036422008766, 140667677831102, 276800961245118, 276526083338174, 275976327524286, 274876815896510, 272402914734014, 272128036827070, 271578281013182, 270478769385406, 246152074620862, 210967702532030, 140598958354366, 263606821711806, 246014635667390, 210830263578558, 140461519400894, 263331943804862, 245739757760446, 210555385671614, 140186641493950, 262782187990974, 245190001946558, 210005629857726, 139636885680062, 261682676363198, 244090490318782, 208906118229950, 138537374052286, 246219720355774, 211035348266942, 140666604089278, 276799887503294, 276525009596350, 275975253782462, 274875742154686, 272401840992190, 272126963085246, 271577207271358, 270477695643582, 246151000879038, 210966628790206, 140597884612542, 263605747969982, 246013561925566, 210829189836734, 140460445659070, 263330870063038, 245738684018622, 210554311929790]
def masks6q43 : List ℕ := [140185567752126, 262781114249150, 245188928204734, 210004556115902, 139635811938238, 261681602621374, 244089416576958, 208905044488126, 138536300310462, 211033200783294, 140664456605630, 276797740019646, 276522862112702, 275973106298814, 274873594671038, 272399693508542, 272124815601598, 271575059787710, 270475548159934, 263603600486334, 263328722579390, 262778966765502, 261679455137726, 210964481306558, 140595737128894, 246011414441918, 210827042353086, 140458298175422, 245736536534974, 210552164446142, 140183420268478, 245186780721086, 210002408632254, 139633664454590, 244087269093310, 208902897004478, 138534152826814, 246220777320382, 211036405231550, 140667661053886, 246152057843646, 210967685754814, 140598941577150, 276526066560958, 275976310747070, 274876799119294, 272128020049854, 271578264235966, 270478752608190, 246014618890174, 210830246801342, 140461502623678, 263331927027646, 245739740983230, 210555368894398, 140186624716734, 262782171213758, 245189985169342, 210005613080510, 139636868902846, 261682659585982, 244090473541566, 208906101452734, 138537357275070, 246219703578558, 211035331489726, 140666587312062, 246150984101822, 210966612012990, 140597867835326, 276524992819134, 275975237005246]
def masks6q44 : List ℕ := [274875725377470, 272126946308030, 271577190494142, 270477678866366, 246013545148350, 210829173059518, 140460428881854, 263330853285822, 245738667241406, 210554295152574, 140185550974910, 262781097471934, 245188911427518, 210004539338686, 139635795161022, 261681585844158, 244089399799742, 208905027710910, 138536283533246, 211033184006078, 140664439828414, 210964464529342, 140595720351678, 276522845335486, 275973089521598, 274873577893822, 272124798824382, 271575043010494, 270475531382718, 263328705802174, 262778949988286, 261679438360510, 210827025575870, 140458281398206, 245736519757758, 210552147668926, 140183403491262, 245186763943870, 210002391855038, 139633647677374, 244087252316094, 208902880227262, 138534136049598, 276938400194494, 246220794093502, 211036422004670, 140667677827006, 276800961241022, 276526083334078, 275976327520190, 274876815892414, 246152074616766, 210967702527934, 140598958350270, 272402914729918, 272128036822974, 271578281009086, 270478769381310, 246014635663294, 210830263574462, 140461519396798, 263331943800766, 245739757756350, 210555385667518, 140186641489854, 262782187986878, 245190001942462, 210005629853630, 139636885675966, 261682676359102, 244090490314686, 208906118225854]
def masks6q45 : List ℕ := [138537374048190, 246219720351678, 211035348262846, 140666604085182, 246151000874942, 210966628786110, 140597884608446, 276525009592254, 275975253778366, 274875742150590, 272126963081150, 271577207267262, 270477695639486, 246013561921470, 210829189832638, 140460445654974, 263330870058942, 245738684014526, 210554311925694, 140185567748030, 262781114245054, 245188928200638, 210004556111806, 139635811934142, 261681602617278, 244089416572862, 208905044484030, 138536300306366, 211033200779198, 140664456601534, 210964481302462, 140595737124798, 276522862108606, 275973106294718, 274873594666942, 272124815597502, 271575059783614, 270475548155838, 263328722575294, 262778966761406, 261679455133630, 210827042348990, 140458298171326, 245736536530878, 210552164442046, 140183420264382, 245186780716990, 210002408628158, 139633664450494, 244087269089214, 208902897000382, 138534152822718, 276937309675454, 246219703574462, 211035331485630, 140666587307966, 276799870721982, 276524992815038, 275975237001150, 274875725373374, 246150984097726, 210966612008894, 140597867831230, 272401824210878, 272126946303934, 271577190490046, 270477678862270, 246013545144254, 210829173055422, 140460428877758, 263330853281726, 245738667237310]
def masks6q46 : List ℕ := [210554295148478, 140185550970814, 262781097467838, 245188911423422, 210004539334590, 139635795156926, 261681585840062, 244089399795646, 208905027706814, 138536283529150, 211033184001982, 140664439824318, 210964464525246, 140595720347582, 276522845331390, 275973089517502, 274873577889726, 272124798820286, 271575043006398, 270475531378622, 263328705798078, 262778949984190, 261679438356414, 210827025571774, 140458281394110, 245736519753662, 210552147664830, 140183403487166, 245186763939774, 210002391850942, 139633647673278, 244087252311998, 208902880223166, 138534136045502, 276935128637374, 276797689683902, 211033150447550, 140664406269886, 276522811776958, 275973055963070, 274873544335294, 272399643172798, 210964430970814, 140595686793150, 272124765265854, 271575009451966, 270475497824190, 210826992017342, 140458247839678, 263328672243646, 262778916429758, 261679404801982, 210552114110398, 140183369932734, 245186730385342, 210002358296510, 139633614118846, 244087218757566, 208902846668734, 138534102491070, 246220794359678, 211036422270846, 140667678093182, 276800961507198, 276526083600254, 275976327786366, 274876816158590, 272402914996094, 272128037089150, 271578281275262, 270478769647486, 246152074882942]
def masks6q47 : List ℕ := [210967702794110, 140598958616446, 263606821973886, 246014635929470, 210830263840638, 140461519662974, 263331944066942, 245739758022526, 210555385933694, 140186641756030, 262782188253054, 245190002208638, 210005630119806, 139636885942142, 261682676625278, 244090490580862, 208906118492030, 138537374314366, 246219720617854, 211035348529022, 140666604351358, 276799887765374, 276525009858430, 275975254044542, 274875742416766, 272401841254270, 272126963347326, 271577207533438, 270477695905662, 246151001141118, 210966629052286, 140597884874622, 263605748232062, 246013562187646, 210829190098814, 140460445921150, 263330870325118, 245738684280702, 210554312191870, 140185568014206, 262781114511230, 245188928466814, 210004556377982, 139635812200318, 261681602883454, 244089416839038, 208905044750206, 138536300572542, 211033201045374, 140664456867710, 276797740281726, 276522862374782, 275973106560894, 274873594933118, 272399693770622, 272124815863678, 271575060049790, 270475548422014, 263603600748414, 263328722841470, 262778967027582, 261679455399806, 210964481568638, 140595737390974, 246011414703998, 210827042615166, 140458298437502, 245736536797054, 210552164708222, 140183420530558, 245186780983166, 210002408894334]
def masks6q48 : List ℕ := [139633664716670, 244087269355390, 208902897266558, 138534153088894, 246220777582462, 211036405493630, 140667661315966, 246152058105726, 210967686016894, 140598941839230, 276526066823038, 275976311009150, 274876799381374, 272128020311934, 271578264498046, 270478752870270, 246014619152254, 210830247063422, 140461502885758, 263331927289726, 245739741245310, 210555369156478, 140186624978814, 262782171475838, 245189985431422, 210005613342590, 139636869164926, 261682659848062, 244090473803646, 208906101714814, 138537357537150, 246219703840638, 211035331751806, 140666587574142, 246150984363902, 210966612275070, 140597868097406, 276524993081214, 275975237267326, 274875725639550, 272126946570110, 271577190756222, 270477679128446, 246013545410430, 210829173321598, 140460429143934, 263330853547902, 245738667503486, 210554295414654, 140185551236990, 262781097734014, 245188911689598, 210004539600766, 139635795423102, 261681586106238, 244089400061822, 208905027972990, 138536283795326, 211033184268158, 140664440090494, 210964464791422, 140595720613758, 276522845597566, 275973089783678, 274873578155902, 272124799086462, 271575043272574, 270475531644798, 263328706064254, 262778950250366, 261679438622590, 210827025837950]
def masks6q49 : List ℕ := [140458281660286, 245736520019838, 210552147931006, 140183403753342, 245186764205950, 210002392117118, 139633647939454, 244087252578174, 208902880489342, 138534136311678, 246220794097534, 211036422008702, 140667677831038, 276800961245054, 276526083338110, 275976327524222, 274876815896446, 272402914733950, 272128036827006, 271578281013118, 270478769385342, 246152074620798, 210967702531966, 140598958354302, 263606821711742, 246014635667326, 210830263578494, 140461519400830, 263331943804798, 245739757760382, 210555385671550, 140186641493886, 262782187990910, 245190001946494, 210005629857662, 139636885679998, 261682676363134, 244090490318718, 208906118229886, 138537374052222, 246219720355710, 211035348266878, 140666604089214, 276799887503230, 276525009596286, 275975253782398, 274875742154622, 272401840992126, 272126963085182, 271577207271294, 270477695643518, 246151000878974, 210966628790142, 140597884612478, 263605747969918, 246013561925502, 210829189836670, 140460445659006, 263330870062974, 245738684018558, 210554311929726, 140185567752062, 262781114249086, 245188928204670, 210004556115838, 139635811938174, 261681602621310, 244089416576894, 208905044488062, 138536300310398, 211033200783230, 140664456605566]
def masks6q50 : List ℕ := [276797740019582, 276522862112638, 275973106298750, 274873594670974, 272399693508478, 272124815601534, 271575059787646, 270475548159870, 263603600486270, 263328722579326, 262778966765438, 261679455137662, 210964481306494, 140595737128830, 246011414441854, 210827042353022, 140458298175358, 245736536534910, 210552164446078, 140183420268414, 245186780721022, 210002408632190, 139633664454526, 244087269093246, 208902897004414, 138534152826750, 246220777320318, 211036405231486, 140667661053822, 246152057843582, 210967685754750, 140598941577086, 276526066560894, 275976310747006, 274876799119230, 272128020049790, 271578264235902, 270478752608126, 246014618890110, 210830246801278, 140461502623614, 263331927027582, 245739740983166, 210555368894334, 140186624716670, 262782171213694, 245189985169278, 210005613080446, 139636868902782, 261682659585918, 244090473541502, 208906101452670, 138537357275006, 246219703578494, 211035331489662, 140666587311998, 246150984101758, 210966612012926, 140597867835262, 276524992819070, 275975237005182, 274875725377406, 272126946307966, 271577190494078, 270477678866302, 246013545148286, 210829173059454, 140460428881790, 263330853285758, 245738667241342, 210554295152510, 140185550974846]
def masks6q51 : List ℕ := [262781097471870, 245188911427454, 210004539338622, 139635795160958, 261681585844094, 244089399799678, 208905027710846, 138536283533182, 211033184006014, 140664439828350, 210964464529278, 140595720351614, 276522845335422, 275973089521534, 274873577893758, 272124798824318, 271575043010430, 270475531382654, 263328705802110, 262778949988222, 261679438360446, 210827025575806, 140458281398142, 245736519757694, 210552147668862, 140183403491198, 245186763943806, 210002391854974, 139633647677310, 244087252316030, 208902880227198, 138534136049534, 211036421484414, 140667677306750, 276800960720766, 276526082813822, 275976326999934, 274876815372158, 272402914209662, 272128036302718, 271578280488830, 270478768861054, 263606821187454, 263331943280510, 262782187466622, 261682675838846, 210967702007678, 140598957830014, 246014635143038, 210830263054206, 140461518876542, 245739757236094, 210555385147262, 140186640969598, 245190001422206, 210005629333374, 139636885155710, 244090489794430, 208906117705598, 138537373527934, 211035347742590, 140666603564926, 276799886978942, 276525009071998, 275975253258110, 274875741630334, 272401840467838, 272126962560894, 271577206747006, 270477695119230, 263605747445630, 263330869538686]
def masks6q52 : List ℕ := [262781113724798, 261681602097022, 210966628265854, 140597884088190, 246013561401214, 210829189312382, 140460445134718, 245738683494270, 210554311405438, 140185567227774, 245188927680382, 210004555591550, 139635811413886, 244089416052606, 208905043963774, 138536299786110, 211033200258942, 140664456081278, 276797739495294, 276522861588350, 275973105774462, 274873594146686, 272399692984190, 272124815077246, 271575059263358, 270475547635582, 263603599961982, 263328722055038, 262778966241150, 261679454613374, 210964480782206, 140595736604542, 246011413917566, 210827041828734, 140458297651070, 245736536010622, 210552163921790, 140183419744126, 245186780196734, 210002408107902, 139633663930238, 244087268568958, 208902896480126, 138534152302462, 140660161113982, 276793444527998, 276518566621054, 275968810807166, 274869299179390, 272395398016894, 272120520109950, 271570764296062, 270471252668286, 263599304994686, 263324427087742, 262774671273854, 261675159646078, 246007118950270, 245732241043326, 245182485229438, 244082973601662, 140591441637246, 210822746861438, 140454002683774, 210547868954494, 140179124776830, 209998113140606, 139629368962942, 208898601512830, 138529857335166, 211036404707198, 140667660529534]
def masks6q53 : List ℕ := [210967685230462, 140598941052798, 276526066036606, 275976310222718, 274876798594942, 272128019525502, 271578263711614, 270478752083838, 263331926503294, 262782170689406, 261682659061630, 210830246276990, 140461502099326, 245739740458878, 210555368370046, 140186624192382, 245189984644990, 210005612556158, 139636868378494, 244090473017214, 208906100928382, 138537356750718, 211035330965374, 140666586787710, 210966611488638, 140597867310974, 276524992294782, 275975236480894, 274875724853118, 272126945783678, 271577189969790, 270477678342014, 263330852761470, 262781096947582, 261681585319806, 210829172535166, 140460428357502, 245738666717054, 210554294628222, 140185550450558, 245188910903166, 210004538814334, 139635794636670, 244089399275390, 208905027186558, 138536283008894, 211033183481726, 140664439304062, 210964464004990, 140595719827326, 276522844811134, 275973088997246, 274873577369470, 272124798300030, 271575042486142, 270475530858366, 263328705277822, 262778949463934, 261679437836158, 210827025051518, 140458280873854, 245736519233406, 210552147144574, 140183402966910, 245186763419518, 210002391330686, 139633647153022, 244087251791742, 208902879702910, 138534135525246, 140660144336766, 140591424860030]
def masks6q54 : List ℕ := [276518549843838, 275968794029950, 274869282402174, 272120503332734, 271570747518846, 270471235891070, 263324410310526, 262774654496638, 261675142868862, 245732224266110, 245182468452222, 244082956824446, 140453985906558, 210547852177278, 140179107999614, 209998096363390, 139629352185726, 208898584735614, 138529840557950, 246220794355582, 211036422266750, 140667678089086, 246152074878846, 210967702790014, 140598958612350, 276526083596158, 275976327782270, 274876816154494, 272128037085054, 271578281271166, 270478769643390, 246014635925374, 210830263836542, 140461519658878, 263331944062846, 245739758018430, 210555385929598, 140186641751934, 262782188248958, 245190002204542, 210005630115710, 139636885938046, 261682676621182, 244090490576766, 208906118487934, 138537374310270, 246219720613758, 211035348524926, 140666604347262, 246151001137022, 210966629048190, 140597884870526, 276525009854334, 275975254040446, 274875742412670, 272126963343230, 271577207529342, 270477695901566, 246013562183550, 210829190094718, 140460445917054, 263330870321022, 245738684276606, 210554312187774, 140185568010110, 262781114507134, 245188928462718, 210004556373886, 139635812196222, 261681602879358, 244089416834942, 208905044746110]
def masks6q55 : List ℕ := [138536300568446, 211033201041278, 140664456863614, 210964481564542, 140595737386878, 276522862370686, 275973106556798, 274873594929022, 272124815859582, 271575060045694, 270475548417918, 263328722837374, 262778967023486, 261679455395710, 210827042611070, 140458298433406, 245736536792958, 210552164704126, 140183420526462, 245186780979070, 210002408890238, 139633664712574, 244087269351294, 208902897262462, 138534153084798, 246220777578366, 211036405489534, 140667661311870, 246152058101630, 210967686012798, 140598941835134, 276526066818942, 275976311005054, 274876799377278, 272128020307838, 271578264493950, 270478752866174, 246014619148158, 210830247059326, 140461502881662, 263331927285630, 245739741241214, 210555369152382, 140186624974718, 262782171471742, 245189985427326, 210005613338494, 139636869160830, 261682659843966, 244090473799550, 208906101710718, 138537357533054, 246219703836542, 211035331747710, 140666587570046, 246150984359806, 210966612270974, 140597868093310, 276524993077118, 275975237263230, 274875725635454, 272126946566014, 271577190752126, 270477679124350, 246013545406334, 210829173317502, 140460429139838, 263330853543806, 245738667499390, 210554295410558, 140185551232894, 262781097729918]
def masks6q56 : List ℕ := [245188911685502, 210004539596670, 139635795419006, 261681586102142, 244089400057726, 208905027968894, 138536283791230, 211033184264062, 140664440086398, 210964464787326, 140595720609662, 276522845593470, 275973089779582, 274873578151806, 272124799082366, 271575043268478, 270475531640702, 263328706060158, 262778950246270, 261679438618494, 210827025833854, 140458281656190, 245736520015742, 210552147926910, 140183403749246, 245186764201854, 210002392113022, 139633647935358, 244087252574078, 208902880485246, 138534136307582, 246220744023934, 211036371935102, 140667627757438, 246152024547198, 210967652458366, 140598908280702, 246014585593726, 210830213504894, 140461469327230, 275976277450622, 274876765822846, 271578230939518, 270478719311742, 245739707686782, 210555335597950, 140186591420286, 262782137917310, 245189951872894, 210005579784062, 139636835606398, 261682626289534, 244090440245118, 208906068156286, 138537323978622, 246219670282110, 211035298193278, 140666554015614, 246150950805374, 210966578716542, 140597834538878, 246013511851902, 210829139763070, 140460395585406, 275975203708798, 274875692081022, 271577157197694, 270477645569918, 245738633944958, 210554261856126, 140185517678462, 262781064175486]
def masks6q57 : List ℕ := [245188878131070, 210004506042238, 139635761864574, 261681552547710, 244089366503294, 208904994414462, 138536250236798, 211033150709630, 140664406531966, 210964431232894, 140595687055230, 210826992279422, 140458248101758, 275973056225150, 274873544597374, 271575009714046, 270475498086270, 262778916691838, 261679405064062, 210552114372478, 140183370194814, 245186730647422, 210002358558590, 139633614380926, 244087219019646, 208902846930814, 138534102753150, 246220794093438, 211036422004606, 140667677826942, 246152074616702, 210967702527870, 140598958350206, 276526083334014, 275976327520126, 274876815892350, 272128036822910, 271578281009022, 270478769381246, 246014635663230, 210830263574398, 140461519396734, 263331943800702, 245739757756286, 210555385667454, 140186641489790, 262782187986814, 245190001942398, 210005629853566, 139636885675902, 261682676359038, 244090490314622, 208906118225790, 138537374048126, 246219720351614, 211035348262782, 140666604085118, 246151000874878, 210966628786046, 140597884608382, 276525009592190, 275975253778302, 274875742150526, 272126963081086, 271577207267198, 270477695639422, 246013561921406, 210829189832574, 140460445654910, 263330870058878, 245738684014462, 210554311925630]
def masks6q58 : List ℕ := [140185567747966, 262781114244990, 245188928200574, 210004556111742, 139635811934078, 261681602617214, 244089416572798, 208905044483966, 138536300306302, 211033200779134, 140664456601470, 210964481302398, 140595737124734, 276522862108542, 275973106294654, 274873594666878, 272124815597438, 271575059783550, 270475548155774, 263328722575230, 262778966761342, 261679455133566, 210827042348926, 140458298171262, 245736536530814, 210552164441982, 140183420264318, 245186780716926, 210002408628094, 139633664450430, 244087269089150, 208902897000318, 138534152822654, 246220777316222, 211036405227390, 140667661049726, 246152057839486, 210967685750654, 140598941572990, 276526066556798, 275976310742910, 274876799115134, 272128020045694, 271578264231806, 270478752604030, 246014618886014, 210830246797182, 140461502619518, 263331927023486, 245739740979070, 210555368890238, 140186624712574, 262782171209598, 245189985165182, 210005613076350, 139636868898686, 261682659581822, 244090473537406, 208906101448574, 138537357270910, 246219703574398, 211035331485566, 140666587307902, 246150984097662, 210966612008830, 140597867831166, 276524992814974, 275975237001086, 274875725373310, 272126946303870, 271577190489982, 270477678862206]
def masks6q59 : List ℕ := [246013545144190, 210829173055358, 140460428877694, 263330853281662, 245738667237246, 210554295148414, 140185550970750, 262781097467774, 245188911423358, 210004539334526, 139635795156862, 261681585839998, 244089399795582, 208905027706750, 138536283529086, 211033184001918, 140664439824254, 210964464525182, 140595720347518, 276522845331326, 275973089517438, 274873577889662, 272124798820222, 271575043006334, 270475531378558, 263328705798014, 262778949984126, 261679438356350, 210827025571710, 140458281394046, 245736519753598, 210552147664766, 140183403487102, 245186763939710, 210002391850878, 139633647673214, 244087252311934, 208902880223102, 138534136045438, 246220743761790, 211036371672958, 140667627495294, 246152024285054, 210967652196222, 140598908018558, 246014585331582, 210830213242750, 140461469065086, 275976277188478, 274876765560702, 271578230677374, 270478719049598, 245739707424638, 210555335335806, 140186591158142, 262782137655166, 245189951610750, 210005579521918, 139636835344254, 261682626027390, 244090439982974, 208906067894142, 138537323716478, 246219670019966, 211035297931134, 140666553753470, 246150950543230, 210966578454398, 140597834276734, 246013511589758, 210829139500926, 140460395323262]
def masks6q60 : List ℕ := [275975203446654, 274875691818878, 271577156935550, 270477645307774, 245738633682814, 210554261593982, 140185517416318, 262781063913342, 245188877868926, 210004505780094, 139635761602430, 261681552285566, 244089366241150, 208904994152318, 138536249974654, 211033150447486, 140664406269822, 210964430970750, 140595686793086, 210826992017278, 140458247839614, 275973055963006, 274873544335230, 271575009451902, 270475497824126, 262778916429694, 261679404801918, 210552114110334, 140183369932670, 245186730385278, 210002358296446, 139633614118782, 244087218757502, 208902846668670, 138534102491006, 211036421480318, 140667677302654, 210967702003582, 140598957825918, 276526082809726, 275976326995838, 274876815368062, 272128036298622, 271578280484734, 270478768856958, 263331943276414, 262782187462526, 261682675834750, 210830263050110, 140461518872446, 245739757231998, 210555385143166, 140186640965502, 245190001418110, 210005629329278, 139636885151614, 244090489790334, 208906117701502, 138537373523838, 211035347738494, 140666603560830, 210966628261758, 140597884084094, 276525009067902, 275975253254014, 274875741626238, 272126962556798, 271577206742910, 270477695115134, 263330869534590, 262781113720702, 261681602092926]
def masks6q61 : List ℕ := [210829189308286, 140460445130622, 245738683490174, 210554311401342, 140185567223678, 245188927676286, 210004555587454, 139635811409790, 244089416048510, 208905043959678, 138536299782014, 211033200254846, 140664456077182, 210964480778110, 140595736600446, 276522861584254, 275973105770366, 274873594142590, 272124815073150, 271575059259262, 270475547631486, 263328722050942, 262778966237054, 261679454609278, 210827041824638, 140458297646974, 245736536006526, 210552163917694, 140183419740030, 245186780192638, 210002408103806, 139633663926142, 244087268564862, 208902896476030, 138534152298366, 140660161109886, 140591441633150, 276518566616958, 275968810803070, 274869299175294, 272120520105854, 271570764291966, 270471252664190, 263324427083646, 262774671269758, 261675159641982, 245732241039230, 245182485225342, 244082973597566, 140454002679678, 210547868950398, 140179124772734, 209998113136510, 139629368958846, 208898601508734, 138529857331070, 211036404703102, 140667660525438, 210967685226366, 140598941048702, 276526066032510, 275976310218622, 274876798590846, 272128019521406, 271578263707518, 270478752079742, 263331926499198, 262782170685310, 261682659057534, 210830246272894, 140461502095230, 245739740454782]
def masks6q62 : List ℕ := [210555368365950, 140186624188286, 245189984640894, 210005612552062, 139636868374398, 244090473013118, 208906100924286, 138537356746622, 211035330961278, 140666586783614, 210966611484542, 140597867306878, 276524992290686, 275975236476798, 274875724849022, 272126945779582, 271577189965694, 270477678337918, 263330852757374, 262781096943486, 261681585315710, 210829172531070, 140460428353406, 245738666712958, 210554294624126, 140185550446462, 245188910899070, 210004538810238, 139635794632574, 244089399271294, 208905027182462, 138536283004798, 211033183477630, 140664439299966, 210964464000894, 140595719823230, 276522844807038, 275973088993150, 274873577365374, 272124798295934, 271575042482046, 270475530854270, 263328705273726, 262778949459838, 261679437832062, 210827025047422, 140458280869758, 245736519229310, 210552147140478, 140183402962814, 245186763415422, 210002391326590, 139633647148926, 244087251787646, 208902879698814, 138534135521150, 140660144332670, 140591424855934, 276518549839742, 275968794025854, 274869282398078, 272120503328638, 271570747514750, 270471235886974, 263324410306430, 262774654492542, 261675142864766, 245732224262014, 245182468448126, 244082956820350, 140453985902462, 210547852173182]
def masks6q63 : List ℕ := [140179107995518, 209998096359294, 139629352181630, 208898584731518, 138529840553854, 211036371148670, 140667626971006, 210967651671934, 140598907494270, 210830212718462, 140461468540798, 275976276664190, 274876765036414, 271578230153086, 270478718525310, 262782137130878, 261682625503102, 210555334811518, 140186590633854, 245189951086462, 210005578997630, 139636834819966, 244090439458686, 208906067369854, 138537323192190, 211035297406846, 140666553229182, 210966577930110, 140597833752446, 210829138976638, 140460394798974, 275975202922366, 274875691294590, 271577156411262, 270477644783486, 262781063389054, 261681551761278, 210554261069694, 140185516892030, 245188877344638, 210004505255806, 139635761078142, 244089365716862, 208904993628030, 138536249450366, 211033149923198, 140664405745534, 210964430446462, 140595686268798, 210826991492990, 140458247315326, 275973055438718, 274873543810942, 271575008927614, 270475497299838, 262778915905406, 261679404277630, 210552113586046, 140183369408382, 245186729860990, 210002357772158, 139633613594494, 244087218233214, 208902846144382, 138534101966718, 140660110778238, 140591391301502, 140453952348030, 275968760471422, 274869248843646, 271570713960318, 270471202332542]
def masks6q64 : List ℕ := [262774620938110, 261675109310334, 245182434893694, 244082923265918, 140179074441086, 209998062804862, 139629318627198, 208898551177086, 138529806999422, 276938400460669, 246220794359677, 211036422270845, 140667678093181, 276800961507197, 276526083600253, 275976327786365, 274876816158589, 246152074882941, 210967702794109, 140598958616445, 272402914996093, 272128037089149, 271578281275261, 270478769647485, 246014635929469, 210830263840637, 140461519662973, 263331944066941, 245739758022525, 210555385933693, 140186641756029, 262782188253053, 245190002208637, 210005630119805, 139636885942141, 261682676625277, 244090490580861, 208906118492029, 138537374314365, 246219720617853, 211035348529021, 140666604351357, 246151001141117, 210966629052285, 140597884874621, 276525009858429, 275975254044541, 274875742416765, 272126963347325, 271577207533437, 270477695905661, 246013562187645, 210829190098813, 140460445921149, 263330870325117, 245738684280701, 210554312191869, 140185568014205, 262781114511229, 245188928466813, 210004556377981, 139635812200317, 261681602883453, 244089416839037, 208905044750205, 138536300572541, 211033201045373, 140664456867709, 210964481568637, 140595737390973, 276522862374781, 275973106560893]
def masks6q65 : List ℕ := [274873594933117, 272124815863677, 271575060049789, 270475548422013, 263328722841469, 262778967027581, 261679455399805, 210827042615165, 140458298437501, 245736536797053, 210552164708221, 140183420530557, 245186780983165, 210002408894333, 139633664716669, 244087269355389, 208902897266557, 138534153088893, 276937309941629, 246219703840637, 211035331751805, 140666587574141, 276799870988157, 276524993081213, 275975237267325, 274875725639549, 246150984363901, 210966612275069, 140597868097405, 272401824477053, 272126946570109, 271577190756221, 270477679128445, 246013545410429, 210829173321597, 140460429143933, 263330853547901, 245738667503485, 210554295414653, 140185551236989, 262781097734013, 245188911689597, 210004539600765, 139635795423101, 261681586106237, 244089400061821, 208905027972989, 138536283795325, 211033184268157, 140664440090493, 210964464791421, 140595720613757, 276522845597565, 275973089783677, 274873578155901, 272124799086461, 271575043272573, 270475531644797, 263328706064253, 262778950250365, 261679438622589, 210827025837949, 140458281660285, 245736520019837, 210552147931005, 140183403753341, 245186764205949, 210002392117117, 139633647939453, 244087252578173, 208902880489341, 138534136311677]
def masks6q66 : List ℕ := [276935128903549, 276797689950077, 211033150713725, 140664406536061, 276522812043133, 275973056229245, 274873544601469, 272399643438973, 210964431236989, 140595687059325, 272124765532029, 271575009718141, 270475498090365, 210826992283517, 140458248105853, 263328672509821, 262778916695933, 261679405068157, 210552114376573, 140183370198909, 245186730651517, 210002358562685, 139633614385021, 244087219023741, 208902846934909, 138534102757245, 246220794097533, 211036422008701, 140667677831037, 246152074620797, 210967702531965, 140598958354301, 276526083338109, 275976327524221, 274876815896445, 272128036827005, 271578281013117, 270478769385341, 246014635667325, 210830263578493, 140461519400829, 263331943804797, 245739757760381, 210555385671549, 140186641493885, 262782187990909, 245190001946493, 210005629857661, 139636885679997, 261682676363133, 244090490318717, 208906118229885, 138537374052221, 246219720355709, 211035348266877, 140666604089213, 246151000878973, 210966628790141, 140597884612477, 276525009596285, 275975253782397, 274875742154621, 272126963085181, 271577207271293, 270477695643517, 246013561925501, 210829189836669, 140460445659005, 263330870062973, 245738684018557, 210554311929725, 140185567752061]
def masks6q67 : List ℕ := [262781114249085, 245188928204669, 210004556115837, 139635811938173, 261681602621309, 244089416576893, 208905044488061, 138536300310397, 211033200783229, 140664456605565, 210964481306493, 140595737128829, 276522862112637, 275973106298749, 274873594670973, 272124815601533, 271575059787645, 270475548159869, 263328722579325, 262778966765437, 261679455137661, 210827042353021, 140458298175357, 245736536534909, 210552164446077, 140183420268413, 245186780721021, 210002408632189, 139633664454525, 244087269093245, 208902897004413, 138534152826749, 246220777320317, 211036405231485, 140667661053821, 246152057843581, 210967685754749, 140598941577085, 276526066560893, 275976310747005, 274876799119229, 272128020049789, 271578264235901, 270478752608125, 246014618890109, 210830246801277, 140461502623613, 263331927027581, 245739740983165, 210555368894333, 140186624716669, 262782171213693, 245189985169277, 210005613080445, 139636868902781, 261682659585917, 244090473541501, 208906101452669, 138537357275005, 246219703578493, 211035331489661, 140666587311997, 246150984101757, 210966612012925, 140597867835261, 276524992819069, 275975237005181, 274875725377405, 272126946307965, 271577190494077, 270477678866301, 246013545148285]
def masks6q68 : List ℕ := [210829173059453, 140460428881789, 263330853285757, 245738667241341, 210554295152509, 140185550974845, 262781097471869, 245188911427453, 210004539338621, 139635795160957, 261681585844093, 244089399799677, 208905027710845, 138536283533181, 211033184006013, 140664439828349, 210964464529277, 140595720351613, 276522845335421, 275973089521533, 274873577893757, 272124798824317, 271575043010429, 270475531382653, 263328705802109, 262778949988221, 261679438360445, 210827025575805, 140458281398141, 245736519757693, 210552147668861, 140183403491197, 245186763943805, 210002391854973, 139633647677309, 244087252316029, 208902880227197, 138534136049533, 246220743765885, 211036371677053, 140667627499389, 246152024289149, 210967652200317, 140598908022653, 246014585335677, 210830213246845, 140461469069181, 275976277192573, 274876765564797, 271578230681469, 270478719053693, 245739707428733, 210555335339901, 140186591162237, 262782137659261, 245189951614845, 210005579526013, 139636835348349, 261682626031485, 244090439987069, 208906067898237, 138537323720573, 246219670024061, 211035297935229, 140666553757565, 246150950547325, 210966578458493, 140597834280829, 246013511593853, 210829139505021, 140460395327357, 275975203450749]
def masks6q69 : List ℕ := [274875691822973, 271577156939645, 270477645311869, 245738633686909, 210554261598077, 140185517420413, 262781063917437, 245188877873021, 210004505784189, 139635761606525, 261681552289661, 244089366245245, 208904994156413, 138536249978749, 211033150451581, 140664406273917, 210964430974845, 140595686797181, 210826992021373, 140458247843709, 275973055967101, 274873544339325, 271575009455997, 270475497828221, 262778916433789, 261679404806013, 210552114114429, 140183369936765, 245186730389373, 210002358300541, 139633614122877, 244087218761597, 208902846672765, 138534102495101, 211036421484413, 140667677306749, 210967702007677, 140598957830013, 276526082813821, 275976326999933, 274876815372157, 272128036302717, 271578280488829, 270478768861053, 263331943280509, 262782187466621, 261682675838845, 210830263054205, 140461518876541, 245739757236093, 210555385147261, 140186640969597, 245190001422205, 210005629333373, 139636885155709, 244090489794429, 208906117705597, 138537373527933, 211035347742589, 140666603564925, 210966628265853, 140597884088189, 276525009071997, 275975253258109, 274875741630333, 272126962560893, 271577206747005, 270477695119229, 263330869538685, 262781113724797, 261681602097021, 210829189312381]
def masks6q70 : List ℕ := [140460445134717, 245738683494269, 210554311405437, 140185567227773, 245188927680381, 210004555591549, 139635811413885, 244089416052605, 208905043963773, 138536299786109, 211033200258941, 140664456081277, 210964480782205, 140595736604541, 276522861588349, 275973105774461, 274873594146685, 272124815077245, 271575059263357, 270475547635581, 263328722055037, 262778966241149, 261679454613373, 210827041828733, 140458297651069, 245736536010621, 210552163921789, 140183419744125, 245186780196733, 210002408107901, 139633663930237, 244087268568957, 208902896480125, 138534152302461, 140660161113981, 140591441637245, 276518566621053, 275968810807165, 274869299179389, 272120520109949, 271570764296061, 270471252668285, 263324427087741, 262774671273853, 261675159646077, 245732241043325, 245182485229437, 244082973601661, 140454002683773, 210547868954493, 140179124776829, 209998113140605, 139629368962941, 208898601512829, 138529857335165, 211036404707197, 140667660529533, 210967685230461, 140598941052797, 276526066036605, 275976310222717, 274876798594941, 272128019525501, 271578263711613, 270478752083837, 263331926503293, 262782170689405, 261682659061629, 210830246276989, 140461502099325, 245739740458877, 210555368370045]
def masks6q71 : List ℕ := [140186624192381, 245189984644989, 210005612556157, 139636868378493, 244090473017213, 208906100928381, 138537356750717, 211035330965373, 140666586787709, 210966611488637, 140597867310973, 276524992294781, 275975236480893, 274875724853117, 272126945783677, 271577189969789, 270477678342013, 263330852761469, 262781096947581, 261681585319805, 210829172535165, 140460428357501, 245738666717053, 210554294628221, 140185550450557, 245188910903165, 210004538814333, 139635794636669, 244089399275389, 208905027186557, 138536283008893, 211033183481725, 140664439304061, 210964464004989, 140595719827325, 276522844811133, 275973088997245, 274873577369469, 272124798300029, 271575042486141, 270475530858365, 263328705277821, 262778949463933, 261679437836157, 210827025051517, 140458280873853, 245736519233405, 210552147144573, 140183402966909, 245186763419517, 210002391330685, 139633647153021, 244087251791741, 208902879702909, 138534135525245, 140660144336765, 140591424860029, 276518549843837, 275968794029949, 274869282402173, 272120503332733, 271570747518845, 270471235891069, 263324410310525, 262774654496637, 261675142868861, 245732224266109, 245182468452221, 244082956824445, 140453985906557, 210547852177277, 140179107999613]
def masks6q72 : List ℕ := [209998096363389, 139629352185725, 208898584735613, 138529840557949, 211036371152765, 140667626975101, 210967651676029, 140598907498365, 210830212722557, 140461468544893, 275976276668285, 274876765040509, 271578230157181, 270478718529405, 262782137134973, 261682625507197, 210555334815613, 140186590637949, 245189951090557, 210005579001725, 139636834824061, 244090439462781, 208906067373949, 138537323196285, 211035297410941, 140666553233277, 210966577934205, 140597833756541, 210829138980733, 140460394803069, 275975202926461, 274875691298685, 271577156415357, 270477644787581, 262781063393149, 261681551765373, 210554261073789, 140185516896125, 245188877348733, 210004505259901, 139635761082237, 244089365720957, 208904993632125, 138536249454461, 211033149927293, 140664405749629, 210964430450557, 140595686272893, 210826991497085, 140458247319421, 275973055442813, 274873543815037, 271575008931709, 270475497303933, 262778915909501, 261679404281725, 210552113590141, 140183369412477, 245186729865085, 210002357776253, 139633613598589, 244087218237309, 208902846148477, 138534101970813, 140660110782333, 140591391305597, 140453952352125, 275968760475517, 274869248847741, 271570713964413, 270471202336637, 262774620942205]
def masks6q73 : List ℕ := [261675109314429, 245182434897789, 244082923270013, 140179074445181, 209998062808957, 139629318631293, 208898551181181, 138529807003517, 276938400194429, 246220794093437, 211036422004605, 140667677826941, 276800961240957, 276526083334013, 275976327520125, 274876815892349, 246152074616701, 210967702527869, 140598958350205, 272402914729853, 272128036822909, 271578281009021, 270478769381245, 246014635663229, 210830263574397, 140461519396733, 263331943800701, 245739757756285, 210555385667453, 140186641489789, 262782187986813, 245190001942397, 210005629853565, 139636885675901, 261682676359037, 244090490314621, 208906118225789, 138537374048125, 246219720351613, 211035348262781, 140666604085117, 246151000874877, 210966628786045, 140597884608381, 276525009592189, 275975253778301, 274875742150525, 272126963081085, 271577207267197, 270477695639421, 246013561921405, 210829189832573, 140460445654909, 263330870058877, 245738684014461, 210554311925629, 140185567747965, 262781114244989, 245188928200573, 210004556111741, 139635811934077, 261681602617213, 244089416572797, 208905044483965, 138536300306301, 211033200779133, 140664456601469, 210964481302397, 140595737124733, 276522862108541, 275973106294653, 274873594666877]
def masks6q74 : List ℕ := [272124815597437, 271575059783549, 270475548155773, 263328722575229, 262778966761341, 261679455133565, 210827042348925, 140458298171261, 245736536530813, 210552164441981, 140183420264317, 245186780716925, 210002408628093, 139633664450429, 244087269089149, 208902897000317, 138534152822653, 276937309675389, 246219703574397, 211035331485565, 140666587307901, 276799870721917, 276524992814973, 275975237001085, 274875725373309, 246150984097661, 210966612008829, 140597867831165, 272401824210813, 272126946303869, 271577190489981, 270477678862205, 246013545144189, 210829173055357, 140460428877693, 263330853281661, 245738667237245, 210554295148413, 140185550970749, 262781097467773, 245188911423357, 210004539334525, 139635795156861, 261681585839997, 244089399795581, 208905027706749, 138536283529085, 211033184001917, 140664439824253, 210964464525181, 140595720347517, 276522845331325, 275973089517437, 274873577889661, 272124798820221, 271575043006333, 270475531378557, 263328705798013, 262778949984125, 261679438356349, 210827025571709, 140458281394045, 245736519753597, 210552147664765, 140183403487101, 245186763939709, 210002391850877, 139633647673213, 244087252311933, 208902880223101, 138534136045437, 276935128637309]
def masks6q75 : List ℕ := [276797689683837, 211033150447485, 140664406269821, 276522811776893, 275973055963005, 274873544335229, 272399643172733, 210964430970749, 140595686793085, 272124765265789, 271575009451901, 270475497824125, 210826992017277, 140458247839613, 263328672243581, 262778916429693, 261679404801917, 210552114110333, 140183369932669, 245186730385277, 210002358296445, 139633614118781, 244087218757501, 208902846668669, 138534102491005, 211036421480317, 140667677302653, 210967702003581, 140598957825917, 276526082809725, 275976326995837, 274876815368061, 272128036298621, 271578280484733, 270478768856957, 263331943276413, 262782187462525, 261682675834749, 210830263050109, 140461518872445, 245739757231997, 210555385143165, 140186640965501, 245190001418109, 210005629329277, 139636885151613, 244090489790333, 208906117701501, 138537373523837, 211035347738493, 140666603560829, 210966628261757, 140597884084093, 276525009067901, 275975253254013, 274875741626237, 272126962556797, 271577206742909, 270477695115133, 263330869534589, 262781113720701, 261681602092925, 210829189308285, 140460445130621, 245738683490173, 210554311401341, 140185567223677, 245188927676285, 210004555587453, 139635811409789, 244089416048509, 208905043959677]
def masks6q76 : List ℕ := [138536299782013, 211033200254845, 140664456077181, 210964480778109, 140595736600445, 276522861584253, 275973105770365, 274873594142589, 272124815073149, 271575059259261, 270475547631485, 263328722050941, 262778966237053, 261679454609277, 210827041824637, 140458297646973, 245736536006525, 210552163917693, 140183419740029, 245186780192637, 210002408103805, 139633663926141, 244087268564861, 208902896476029, 138534152298365, 140660161109885, 140591441633149, 276518566616957, 275968810803069, 274869299175293, 272120520105853, 271570764291965, 270471252664189, 263324427083645, 262774671269757, 261675159641981, 245732241039229, 245182485225341, 244082973597565, 140454002679677, 210547868950397, 140179124772733, 209998113136509, 139629368958845, 208898601508733, 138529857331069, 211036404703101, 140667660525437, 210967685226365, 140598941048701, 276526066032509, 275976310218621, 274876798590845, 272128019521405, 271578263707517, 270478752079741, 263331926499197, 262782170685309, 261682659057533, 210830246272893, 140461502095229, 245739740454781, 210555368365949, 140186624188285, 245189984640893, 210005612552061, 139636868374397, 244090473013117, 208906100924285, 138537356746621, 211035330961277, 140666586783613]
def masks6q77 : List ℕ := [210966611484541, 140597867306877, 276524992290685, 275975236476797, 274875724849021, 272126945779581, 271577189965693, 270477678337917, 263330852757373, 262781096943485, 261681585315709, 210829172531069, 140460428353405, 245738666712957, 210554294624125, 140185550446461, 245188910899069, 210004538810237, 139635794632573, 244089399271293, 208905027182461, 138536283004797, 211033183477629, 140664439299965, 210964464000893, 140595719823229, 276522844807037, 275973088993149, 274873577365373, 272124798295933, 271575042482045, 270475530854269, 263328705273725, 262778949459837, 261679437832061, 210827025047421, 140458280869757, 245736519229309, 210552147140477, 140183402962813, 245186763415421, 210002391326589, 139633647148925, 244087251787645, 208902879698813, 138534135521149, 140660144332669, 140591424855933, 276518549839741, 275968794025853, 274869282398077, 272120503328637, 271570747514749, 270471235886973, 263324410306429, 262774654492541, 261675142864765, 245732224262013, 245182468448125, 244082956820349, 140453985902461, 210547852173181, 140179107995517, 209998096359293, 139629352181629, 208898584731517, 138529840553853, 211036371148669, 140667626971005, 210967651671933, 140598907494269, 210830212718461]
def masks6q78 : List ℕ := [140461468540797, 275976276664189, 274876765036413, 271578230153085, 270478718525309, 262782137130877, 261682625503101, 210555334811517, 140186590633853, 245189951086461, 210005578997629, 139636834819965, 244090439458685, 208906067369853, 138537323192189, 211035297406845, 140666553229181, 210966577930109, 140597833752445, 210829138976637, 140460394798973, 275975202922365, 274875691294589, 271577156411261, 270477644783485, 262781063389053, 261681551761277, 210554261069693, 140185516892029, 245188877344637, 210004505255805, 139635761078141, 244089365716861, 208904993628029, 138536249450365, 211033149923197, 140664405745533, 210964430446461, 140595686268797, 210826991492989, 140458247315325, 275973055438717, 274873543810941, 271575008927613, 270475497299837, 262778915905405, 261679404277629, 210552113586045, 140183369408381, 245186729860989, 210002357772157, 139633613594493, 244087218233213, 208902846144381, 138534101966717, 140660110778237, 140591391301501, 140453952348029, 275968760471421, 274869248843645, 271570713960317, 270471202332541, 262774620938109, 261675109310333, 245182434893693, 244082923265917, 140179074441085, 209998062804861, 139629318627197, 208898551177085, 138529806999421, 276938399661949]
def masks6q79 : List ℕ := [276800960708477, 211036421472125, 140667677294461, 276526082801533, 275976326987645, 274876815359869, 272402914197373, 210967701995389, 140598957817725, 272128036290429, 271578280476541, 270478768848765, 210830263041917, 140461518864253, 263331943268221, 262782187454333, 261682675826557, 210555385134973, 140186640957309, 245190001409917, 210005629321085, 139636885143421, 244090489782141, 208906117693309, 138537373515645, 211035347730301, 140666603552637, 210966628253565, 140597884075901, 210829189300093, 140460445122429, 275975253245821, 274875741618045, 271577206734717, 270477695106941, 262781113712509, 261681602084733, 210554311393149, 140185567215485, 245188927668093, 210004555579261, 139635811401597, 244089416040317, 208905043951485, 138536299773821, 211033200246653, 140664456068989, 210964480769917, 140595736592253, 210827041816445, 140458297638781, 275973105762173, 274873594134397, 271575059251069, 270475547623293, 262778966228861, 261679454601085, 210552163909501, 140183419731837, 245186780184445, 210002408095613, 139633663917949, 244087268556669, 208902896467837, 138534152290173, 140660161101693, 140591441624957, 140454002671485, 275968810794877, 274869299167101, 271570764283773, 270471252655997]
def masks6q80 : List ℕ := [262774671261565, 261675159633789, 245182485217149, 244082973589373, 140179124764541, 209998113128317, 139629368950653, 208898601500541, 138529857322877, 276937309142909, 276799870189437, 211035330953085, 140666586775421, 276524992282493, 275975236468605, 274875724840829, 272401823678333, 210966611476349, 140597867298685, 272126945771389, 271577189957501, 270477678329725, 210829172522877, 140460428345213, 263330852749181, 262781096935293, 261681585307517, 210554294615933, 140185550438269, 245188910890877, 210004538802045, 139635794624381, 244089399263101, 208905027174269, 138536282996605, 211033183469437, 140664439291773, 210964463992701, 140595719815037, 210827025039229, 140458280861565, 275973088984957, 274873577357181, 271575042473853, 270475530846077, 262778949451645, 261679437823869, 210552147132285, 140183402954621, 245186763407229, 210002391318397, 139633647140733, 244087251779453, 208902879690621, 138534135512957, 140660144324477, 140591424847741, 140453985894269, 275968794017661, 274869282389885, 271570747506557, 270471235878781, 262774654484349, 261675142856573, 245182468439933, 244082956812157, 140179107987325, 209998096351101, 139629352173437, 208898584723325, 138529840545661, 276935128104829]
def masks6q81 : List ℕ := [276797689151357, 211033149915005, 140664405737341, 276522811244413, 275973055430525, 274873543802749, 272399642640253, 210964430438269, 140595686260605, 272124764733309, 271575008919421, 270475497291645, 210826991484797, 140458247307133, 263328671711101, 262778915897213, 261679404269437, 210552113577853, 140183369400189, 245186729852797, 210002357763965, 139633613586301, 244087218225021, 208902846136189, 138534101958525, 140660110770045, 140591391293309, 140453952339837, 275968760463229, 274869248835453, 271570713952125, 270471202324349, 262774620929917, 261675109302141, 245182434885501, 244082923257725, 140179074432893, 209998062796669, 139629318619005, 208898551168893, 138529806991229, 276930766028669, 276793327075197, 276518449168253, 140660043661181, 275968693354365, 274869181726589, 272395280564093, 272120402657149, 140591324184445, 271570646843261, 270471135215485, 263324309634941, 140453885230973, 262774553821053, 261675042193277, 140179007324029, 245182367776637, 244082856148861, 139629251510141, 208898484060029, 138529739882365]
def rest6 : List Clause :=
  signedCNF [830, 1496] (masks6q0) ++
  signedCNF [1508, 2846] (masks6q1) ++
  signedCNF [836, 2840] (masks6q2) ++
  signedCNF [97, 103, 139, 145, 811, 817, 829, 836, 1483, 1489, 1496, 1507, 2827, 2833, 2839, 2846] (masks6q3) ++
  signedCNF [98, 99, 139, 145, 811, 817, 829, 836, 1483, 1489, 1496, 1507, 2827, 2833, 2839, 2846] (masks6q4) ++
  signedCNF [99, 100, 139, 145, 811, 817, 829, 836, 1483, 1489, 1496, 1507, 2827, 2833, 2839, 2846] (masks6q5) ++
  signedCNF [100, 101, 139, 145, 811, 817, 829, 836, 1483, 1489, 1496, 1507, 2827, 2833, 2839, 2846] (masks6q6) ++
  signedCNF [101, 102, 139, 145, 811, 817, 829, 836, 1483, 1489, 1496, 1507, 2827, 2833, 2839, 2846] (masks6q7) ++
  signedCNF [104, 105, 139, 145, 811, 817, 829, 836, 1483, 1489, 1496, 1507, 2827, 2833, 2839, 2846] (masks6q8) ++
  signedCNF [105, 106, 139, 145, 811, 817, 829, 836, 1483, 1489, 1496, 1507, 2827, 2833, 2839, 2846] (masks6q9) ++
  signedCNF [106, 107, 139, 145, 811, 817, 829, 836, 1483, 1489, 1496, 1507, 2827, 2833, 2839, 2846] (masks6q10) ++
  signedCNF [107, 108, 139, 145, 811, 817, 829, 836, 1483, 1489, 1496, 1507, 2827, 2833, 2839, 2846] (masks6q11) ++
  signedCNF [111, 112, 139, 145, 811, 817, 829, 836, 1483, 1489, 1496, 1507, 2827, 2833, 2839, 2846] (masks6q12) ++
  signedCNF [112, 113, 139, 145, 811, 817, 829, 836, 1483, 1489, 1496, 1507, 2827, 2833, 2839, 2846] (masks6q13) ++
  signedCNF [113, 114, 139, 145, 811, 817, 829, 836, 1483, 1489, 1496, 1507, 2827, 2833, 2839, 2846] (masks6q14) ++
  signedCNF [117, 118, 139, 145, 811, 817, 829, 836, 1483, 1489, 1496, 1507, 2827, 2833, 2839, 2846] (masks6q15) ++
  signedCNF [118, 119, 139, 145, 811, 817, 829, 836, 1483, 1489, 1496, 1507, 2827, 2833, 2839, 2846] (masks6q16) ++
  signedCNF [119, 120, 139, 145, 811, 817, 829, 836, 1483, 1489, 1496, 1507, 2827, 2833, 2839, 2846] (masks6q17) ++
  signedCNF [123, 124, 139, 145, 811, 817, 829, 836, 1483, 1489, 1496, 1507, 2827, 2833, 2839, 2846] (masks6q18) ++
  signedCNF [124, 125, 139, 145, 811, 817, 829, 836, 1483, 1489, 1496, 1507, 2827, 2833, 2839, 2846] (masks6q19) ++
  signedCNF [125, 126, 139, 145, 811, 817, 829, 836, 1483, 1489, 1496, 1507, 2827, 2833, 2839, 2846] (masks6q20) ++
  signedCNF [109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 139, 145, 811, 817, 829, 836, 1483, 1489, 1496, 1507, 2827, 2833, 2839, 2846] (masks6q21) ++
  signedCNF [829, 830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 840, 1495, 1496, 1497, 1498, 1499, 1500, 1507, 1508, 1509, 1510, 1511, 1512, 2839, 2840, 2841, 2842, 2843, 2844, 2845, 2846, 2847, 2848, 2849, 2850] (masks6q22 ++ masks6q23 ++ masks6q24 ++ masks6q25 ++ masks6q26 ++ masks6q27 ++ masks6q28 ++ masks6q29 ++ masks6q30 ++ masks6q31) ++
  signedCNF [139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150] (masks6q32) ++
  signedCNF [139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 811, 812, 813, 814, 815, 816, 817, 818, 819, 820, 821, 822] (masks6q33 ++ masks6q34) ++
  signedCNF [139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 811, 812, 813, 814, 815, 816, 817, 818, 819, 820, 821, 822, 1483, 1484, 1485, 1486, 1487, 1488, 1489, 1490, 1491, 1492, 1493, 1494] (masks6q35 ++ masks6q36 ++ masks6q37 ++ masks6q38 ++ masks6q39 ++ masks6q40) ++
  signedCNF [139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 811, 812, 813, 814, 815, 816, 817, 818, 819, 820, 821, 822, 1483, 1484, 1485, 1486, 1487, 1488, 1489, 1490, 1491, 1492, 1493, 1494, 2827, 2828, 2829, 2830, 2831, 2832, 2833, 2834, 2835, 2836, 2837, 2838] (masks6q41 ++ masks6q42 ++ masks6q43 ++ masks6q44 ++ masks6q45 ++ masks6q46 ++ masks6q47 ++ masks6q48 ++ masks6q49 ++ masks6q50 ++ masks6q51 ++ masks6q52 ++ masks6q53 ++ masks6q54 ++ masks6q55 ++ masks6q56 ++ masks6q57 ++ masks6q58 ++ masks6q59 ++ masks6q60 ++ masks6q61 ++ masks6q62 ++ masks6q63 ++ masks6q64 ++ masks6q65 ++ masks6q66 ++ masks6q67 ++ masks6q68 ++ masks6q69 ++ masks6q70 ++ masks6q71 ++ masks6q72 ++ masks6q73 ++ masks6q74 ++ masks6q75 ++ masks6q76 ++ masks6q77 ++ masks6q78 ++ masks6q79 ++ masks6q80 ++ masks6q81)
def t6x0 : CubeTree := .leaf
def t6x1 : CubeTree := .split 122 t6x0 t6x0
def t6x2 : CubeTree := .split 121 t6x0 t6x1
def t6x3 : CubeTree := .split 116 t6x1 t6x1
def t6x4 : CubeTree := .split 115 t6x2 t6x3
def t6x5 : CubeTree := .split 116 t6x1 t6x0
def t6x6 : CubeTree := .split 110 t6x5 t6x0
def t6x7 : CubeTree := .split 109 t6x4 t6x6
def t6x8 : CubeTree := .split 103 t6x7 t6x7
def t6x9 : CubeTree := .split 97 t6x8 t6x7
def t6x10 : CubeTree := .split 2833 t6x9 t6x0
def t6x11 : CubeTree := .split 2827 t6x10 t6x0
def t6x12 : CubeTree := .split 2834 t6x0 t6x0
def t6x13 : CubeTree := .split 2833 t6x0 t6x12
def t6x14 : CubeTree := .split 2827 t6x13 t6x13
def t6x15 : CubeTree := .split 1489 t6x11 t6x14
def t6x16 : CubeTree := .split 2828 t6x12 t6x0
def t6x17 : CubeTree := .split 2827 t6x13 t6x16
def t6x18 : CubeTree := .split 1483 t6x15 t6x17
def t6x19 : CubeTree := .split 2835 t6x0 t6x0
def t6x20 : CubeTree := .split 2834 t6x0 t6x19
def t6x21 : CubeTree := .split 2833 t6x0 t6x20
def t6x22 : CubeTree := .split 2827 t6x21 t6x21
def t6x23 : CubeTree := .split 1490 t6x14 t6x22
def t6x24 : CubeTree := .split 1489 t6x14 t6x23
def t6x25 : CubeTree := .split 2828 t6x13 t6x13
def t6x26 : CubeTree := .split 2827 t6x13 t6x25
def t6x27 : CubeTree := .split 2828 t6x21 t6x21
def t6x28 : CubeTree := .split 2827 t6x21 t6x27
def t6x29 : CubeTree := .split 1490 t6x26 t6x28
def t6x30 : CubeTree := .split 1489 t6x26 t6x29
def t6x31 : CubeTree := .split 1483 t6x24 t6x30
def t6x32 : CubeTree := .split 817 t6x18 t6x31
def t6x33 : CubeTree := .split 1489 t6x17 t6x29
def t6x34 : CubeTree := .split 1490 t6x17 t6x28
def t6x35 : CubeTree := .split 2829 t6x19 t6x0
def t6x36 : CubeTree := .split 2828 t6x20 t6x35
def t6x37 : CubeTree := .split 2827 t6x21 t6x36
def t6x38 : CubeTree := .split 1484 t6x34 t6x37
def t6x39 : CubeTree := .split 1483 t6x33 t6x38
def t6x40 : CubeTree := .split 811 t6x32 t6x39
def t6x41 : CubeTree := .split 2836 t6x0 t6x0
def t6x42 : CubeTree := .split 2835 t6x0 t6x41
def t6x43 : CubeTree := .split 2834 t6x0 t6x42
def t6x44 : CubeTree := .split 2833 t6x0 t6x43
def t6x45 : CubeTree := .split 2827 t6x44 t6x44
def t6x46 : CubeTree := .split 1491 t6x22 t6x45
def t6x47 : CubeTree := .split 1490 t6x22 t6x46
def t6x48 : CubeTree := .split 1489 t6x22 t6x47
def t6x49 : CubeTree := .split 2828 t6x44 t6x44
def t6x50 : CubeTree := .split 2827 t6x44 t6x49
def t6x51 : CubeTree := .split 1491 t6x28 t6x50
def t6x52 : CubeTree := .split 1490 t6x28 t6x51
def t6x53 : CubeTree := .split 1489 t6x28 t6x52
def t6x54 : CubeTree := .split 1483 t6x48 t6x53
def t6x55 : CubeTree := .split 818 t6x31 t6x54
def t6x56 : CubeTree := .split 817 t6x31 t6x55
def t6x57 : CubeTree := .split 2829 t6x13 t6x13
def t6x58 : CubeTree := .split 2828 t6x13 t6x57
def t6x59 : CubeTree := .split 2827 t6x13 t6x58
def t6x60 : CubeTree := .split 2829 t6x21 t6x21
def t6x61 : CubeTree := .split 2828 t6x21 t6x60
def t6x62 : CubeTree := .split 2827 t6x21 t6x61
def t6x63 : CubeTree := .split 1490 t6x59 t6x62
def t6x64 : CubeTree := .split 1489 t6x59 t6x63
def t6x65 : CubeTree := .split 1484 t6x30 t6x64
def t6x66 : CubeTree := .split 1483 t6x30 t6x65
def t6x67 : CubeTree := .split 2829 t6x44 t6x44
def t6x68 : CubeTree := .split 2828 t6x44 t6x67
def t6x69 : CubeTree := .split 2827 t6x44 t6x68
def t6x70 : CubeTree := .split 1491 t6x62 t6x69
def t6x71 : CubeTree := .split 1490 t6x62 t6x70
def t6x72 : CubeTree := .split 1489 t6x62 t6x71
def t6x73 : CubeTree := .split 1484 t6x53 t6x72
def t6x74 : CubeTree := .split 1483 t6x53 t6x73
def t6x75 : CubeTree := .split 818 t6x66 t6x74
def t6x76 : CubeTree := .split 817 t6x66 t6x75
def t6x77 : CubeTree := .split 811 t6x56 t6x76
def t6x78 : CubeTree := .split 145 t6x40 t6x77
def t6x79 : CubeTree := .split 817 t6x39 t6x75
def t6x80 : CubeTree := .split 818 t6x39 t6x74
def t6x81 : CubeTree := .split 1489 t6x37 t6x71
def t6x82 : CubeTree := .split 1490 t6x37 t6x70
def t6x83 : CubeTree := .split 1491 t6x37 t6x69
def t6x84 : CubeTree := .split 2830 t6x41 t6x0
def t6x85 : CubeTree := .split 2829 t6x42 t6x84
def t6x86 : CubeTree := .split 2828 t6x43 t6x85
def t6x87 : CubeTree := .split 2827 t6x44 t6x86
def t6x88 : CubeTree := .split 1485 t6x83 t6x87
def t6x89 : CubeTree := .split 1484 t6x82 t6x88
def t6x90 : CubeTree := .split 1483 t6x81 t6x89
def t6x91 : CubeTree := .split 812 t6x80 t6x90
def t6x92 : CubeTree := .split 811 t6x79 t6x91
def t6x93 : CubeTree := .split 139 t6x78 t6x92
def t6x94 : CubeTree := .split 2833 t6x0 t6x0
def t6x95 : CubeTree := .split 2827 t6x94 t6x0
def t6x96 : CubeTree := .split 1489 t6x95 t6x14
def t6x97 : CubeTree := .split 1483 t6x96 t6x17
def t6x98 : CubeTree := .split 817 t6x97 t6x31
def t6x99 : CubeTree := .split 811 t6x98 t6x39
def t6x100 : CubeTree := .split 145 t6x99 t6x77
def t6x101 : CubeTree := .split 139 t6x100 t6x92
def t6x102 : CubeTree := .split 2840 t6x101 t6x101
def t6x103 : CubeTree := .split 2839 t6x93 t6x102
def t6x104 : CubeTree := .split 2845 t6x101 t6x101
def t6x105 : CubeTree := .split 2846 t6x101 t6x101
def t6x106 : CubeTree := .split 2845 t6x101 t6x105
def t6x107 : CubeTree := .split 2840 t6x106 t6x106
def t6x108 : CubeTree := .split 2839 t6x104 t6x107
def t6x109 : CubeTree := .split 1508 t6x108 t6x102
def t6x110 : CubeTree := .split 1507 t6x103 t6x109
def t6x111 : CubeTree := .split 1507 t6x102 t6x102
def t6x112 : CubeTree := .split 2840 t6x105 t6x101
def t6x113 : CubeTree := .split 1508 t6x112 t6x101
def t6x114 : CubeTree := .split 2841 t6x101 t6x101
def t6x115 : CubeTree := .split 2841 t6x105 t6x105
def t6x116 : CubeTree := .split 1507 t6x114 t6x115
def t6x117 : CubeTree := .split 1496 t6x113 t6x116
def t6x118 : CubeTree := .split 1495 t6x111 t6x117
def t6x119 : CubeTree := .split 830 t6x118 t6x101
def t6x120 : CubeTree := .split 829 t6x110 t6x119

def claim_52 : Prop :=
  certifiedCases 3 21557 t3x69 rest3 ∧
  certifiedCases 4 37160 t4x106 rest4 ∧
  certifiedCases 6 38616 t6x120 rest6

end Audit.A2694

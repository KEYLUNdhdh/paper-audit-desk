import Mathlib

set_option autoImplicit false

namespace Audit.A2974

open Finset

/-- An arbitrary finite labelling by natural numbers is used, so removing
    one of the points does not require relabelling the remaining points. -/
abbrev Family := Finset (Finset ℕ)

def ground (F : Family) : Finset ℕ := F.biUnion id

def uc (F : Family) : Prop := ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

def atPoint (F : Family) (j : ℕ) : Family := F.filter fun A => j ∈ A
def away (F : Family) (j : ℕ) : Family := F.filter fun A => j ∉ A
def dropPoint (F : Family) (i : ℕ) : Family := F.image fun A => A.erase i
def doubles (F : Family) (i : ℕ) : ℕ := (away F i ∩ dropPoint (atPoint F i) i).card

noncomputable def freq (F : Family) (j : ℕ) : ℝ := ((atPoint F j).card : ℝ) / F.card
noncomputable def step (c : ℝ) : ℝ := 1 / (1 + 2*(1-c)/c)
noncomputable def rate (k : ℕ) : ℝ := 1 / ((2 : ℝ)^k + 1)

variable {F : Family} {A B : Finset ℕ} {i j k m : ℕ} {c : ℝ}

theorem inGround : j ∈ ground F ↔ ∃ A ∈ F, j ∈ A := by simp [ground]

theorem supported (ha : A ∈ F) : A ⊆ ground F := fun _ hx => inGround.mpr ⟨A,ha,hx⟩

theorem familyPos (hj : j ∈ ground F) : 0 < F.card := by
  obtain ⟨A,ha,_⟩ := inGround.mp hj
  exact card_pos.mpr ⟨A,ha⟩

theorem pointPos (hj : j ∈ ground F) : 0 < (atPoint F j).card := by
  obtain ⟨A,ha,hj⟩ := inGround.mp hj
  exact card_pos.mpr ⟨A,mem_filter.mpr ⟨ha,hj⟩⟩

theorem splitSize (F : Family) (i : ℕ) :
    (atPoint F i).card + (away F i).card = F.card :=
  card_filter_add_card_filter_not _

theorem groundDrop (F : Family) (i : ℕ) :
    ground (dropPoint F i) = (ground F).erase i := by
  ext j
  rw [inGround,mem_erase,inGround]
  constructor
  · rintro ⟨B,hb,hj⟩
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hb
    exact ⟨(mem_erase.mp hj).1,A,ha,(mem_erase.mp hj).2⟩
  · rintro ⟨hn,A,ha,hj⟩
    exact ⟨A.erase i,mem_image_of_mem _ ha,mem_erase.mpr ⟨hn,hj⟩⟩

theorem closedDrop (h : uc F) (i : ℕ) : uc (dropPoint F i) := by
  intro A ha B hb
  obtain ⟨C,hc,rfl⟩ := mem_image.mp ha
  obtain ⟨D,hd,rfl⟩ := mem_image.mp hb
  exact mem_image.mpr ⟨C ∪ D,h _ hc _ hd,erase_union_distrib _ _ _⟩

theorem dropMem (h : j ∈ ground F) (hn : j ≠ i) : j ∈ ground (dropPoint F i) :=
  (groundDrop F i).symm ▸ mem_erase.mpr ⟨hn,h⟩

theorem atDrop (F : Family) (hn : j ≠ i) :
    atPoint (dropPoint F i) j = dropPoint (atPoint F j) i := by
  simp [atPoint,dropPoint,filter_image,hn]

theorem awayDrop (F : Family) (hn : j ≠ i) :
    away (dropPoint F i) j = dropPoint (away F j) i := by
  simp [away,dropPoint,filter_image,hn]

theorem unionDrop (F : Family) (i : ℕ) :
    dropPoint F i = away F i ∪ dropPoint (atPoint F i) i := by
  ext B
  constructor
  · intro hb
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hb
    by_cases h : i ∈ A
    · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨ha,h⟩))
    · rw [erase_eq_of_notMem h]
      exact mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)
  · intro hb
    rcases mem_union.mp hb with h | h
    · obtain ⟨hb,hi⟩ := mem_filter.mp h
      exact mem_image.mpr ⟨B,hb,erase_eq_of_notMem hi⟩
    · obtain ⟨A,ha,rfl⟩ := mem_image.mp h
      exact mem_image_of_mem _ (mem_filter.mp ha).1

theorem sameSize (F : Family) (i : ℕ) :
    (dropPoint (atPoint F i) i).card = (atPoint F i).card := by
  apply card_image_of_injOn
  intro A ha B hb he
  change A.erase i = B.erase i at he
  rw [← insert_erase (mem_filter.mp ha).2,he,insert_erase (mem_filter.mp hb).2]

theorem stripCount (F : Family) (i : ℕ) :
    F.card = (dropPoint F i).card + doubles F i := by
  have h := card_union_add_card_inter (away F i) (dropPoint (atPoint F i) i)
  rw [← unionDrop,sameSize,add_comm (away F i).card,splitSize] at h
  exact h.symm

theorem doubleLe (F : Family) (i : ℕ) : doubles F i ≤ (dropPoint F i).card := by
  rw [unionDrop]
  exact card_le_card (inter_subset_left.trans subset_union_left)

theorem countAt (F : Family) (hn : j ≠ i) :
    (atPoint F j).card = (atPoint (dropPoint F i) j).card + doubles (atPoint F j) i := by
  rw [atDrop F hn]
  exact stripCount _ _

theorem countAway (F : Family) (hn : j ≠ i) :
    (away F j).card = (away (dropPoint F i) j).card + doubles (away F j) i := by
  rw [awayDrop F hn]
  exact stripCount _ _

theorem countAll (F : Family) (hn : j ≠ i) :
    F.card = (atPoint (dropPoint F i) j).card + (away (dropPoint F i) j).card +
      doubles (atPoint F j) i + doubles (away F j) i := by
  have := splitSize F j
  rw [countAt F hn,countAway F hn] at this
  omega

def claim_1 : Prop := ∀ (F : Family) (i j : ℕ), uc F → 2 ≤ (ground F).card →
    i ∈ ground F → j ∈ ground F → j ≠ i →
    ∀ c : ℝ, 0 < c → c ≤ 1 → c ≤ freq (dropPoint F i) j → step c ≤ freq F j

def claim_2 : Prop := ∀ a b c d k : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → 0 < k →
    k ≤ b/a → k ≤ d/c → k ≤ (b+d)/(a+c)

theorem prove_claim_2 : claim_2 := by
  intro a b c d k ha _ hc _ _ hb hd
  rw [le_div_iff₀ ha] at hb
  rw [le_div_iff₀ hc] at hd
  rw [le_div_iff₀ (add_pos ha hc),mul_add]
  exact add_le_add hb hd

def claim_3 : Prop := ∀ (F : Family) (i j : ℕ), uc F → 2 ≤ (ground F).card →
    i ∈ ground F → j ∈ ground F → j ≠ i →
    let G := dropPoint F i
    let x := doubles (atPoint F j) i
    let y := doubles (away F j) i
    0 ≤ x ∧ x ≤ (atPoint G j).card ∧ 0 ≤ y ∧ y ≤ (away G j).card ∧
      freq F j = ((atPoint G j).card + (x:ℝ)) /
        ((atPoint G j).card + (away G j).card + (x:ℝ) + (y:ℝ))

theorem exactCount (F : Family) (hn : j ≠ i) :
    freq F j = ((atPoint (dropPoint F i) j).card + (doubles (atPoint F j) i : ℝ)) /
      ((atPoint (dropPoint F i) j).card + (away (dropPoint F i) j).card +
       (doubles (atPoint F j) i : ℝ) + (doubles (away F j) i : ℝ)) := by
  rw [freq,countAt F hn,countAll F hn]
  push_cast
  rfl

theorem prove_claim_3 : claim_3 := by
  intro F i j _ _ _ _ hn
  refine ⟨Nat.zero_le _,?_,Nat.zero_le _,?_,exactCount _ hn⟩
  · rw [atDrop F hn]; exact doubleLe _ _
  · rw [awayDrop F hn]; exact doubleLe _ _

theorem ratioBase (F : Family) (j : ℕ) :
    freq F j = (atPoint F j).card / ((atPoint F j).card + ((away F j).card : ℝ)) := by
  rw [freq,← Nat.cast_add,splitSize]

theorem stepPos (h : 0 < c) (h' : c ≤ 1) : 0 < step c := by
  have hh := sub_nonneg.mpr h'
  unfold step
  positivity

theorem stepLe (h : 0 < c) (h' : c ≤ 1) : step c ≤ 1 := by
  have ht : 0 ≤ 2*(1-c)/c := div_nonneg (by linarith) h.le
  rw [step,div_le_iff₀ (by linarith)]
  linarith

theorem auxRatio {a b y : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hy : 0 ≤ y) (hy' : y ≤ b)
    (hc : 0 < c) (hc' : c ≤ 1) (h : c ≤ a/(a+b)) :
    b ≤ (1-c)/c*a ∧ step c ≤ a/(a+b+y) := by
  rw [le_div_iff₀ (by positivity)] at h
  have hh : b ≤ (1-c)/c*a := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    linarith
  refine ⟨hh,?_⟩
  have hd : 0 ≤ 2*(1-c)/c := div_nonneg (by linarith) hc.le
  rw [step,div_le_div_iff₀ (by linarith) (by positivity),mul_comm a (1+_),add_mul,mul_div_assoc, mul_assoc]
  linarith

def claim_4 : Prop := ∀ (F : Family) (i j : ℕ), uc F → 2 ≤ (ground F).card →
    i ∈ ground F → j ∈ ground F → j ≠ i →
    ∀ c : ℝ, 0 < c → c ≤ 1 → c ≤ freq (dropPoint F i) j →
    let G := dropPoint F i
    let y := doubles (away F j) i
    ((away G j).card : ℝ) ≤ (1-c)/c * (atPoint G j).card ∧
      step c ≤ (atPoint G j).card / ((atPoint G j).card + (away G j).card + (y:ℝ))

theorem auxCount (hj : j ∈ ground F) (hn : j ≠ i)
    (hc : 0 < c) (hc' : c ≤ 1) (h : c ≤ freq (dropPoint F i) j) :
    let G := dropPoint F i
    let y := doubles (away F j) i
    ((away G j).card : ℝ) ≤ (1-c)/c * (atPoint G j).card ∧
      step c ≤ (atPoint G j).card / ((atPoint G j).card + (away G j).card + (y:ℝ)) := by
  have ha := pointPos (dropMem hj hn)
  have hy := doubleLe (away F j) i
  rw [← awayDrop F hn] at hy
  rw [ratioBase] at h
  exact auxRatio (by exact_mod_cast ha) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast hy) hc hc' h

theorem prove_claim_4 : claim_4 := fun _ _ _ _ _ _ hj hn _ => auxCount hj hn

theorem transfer (hj : j ∈ ground F) (hn : j ≠ i) (hc : 0 < c) (hc' : c ≤ 1)
    (h : c ≤ freq (dropPoint F i) j) : step c ≤ freq F j := by
  let a : ℝ := (atPoint (dropPoint F i) j).card
  let b : ℝ := (away (dropPoint F i) j).card
  let x : ℝ := doubles (atPoint F j) i
  let y : ℝ := doubles (away F j) i
  have ha : 0 < a := by unfold a; exact_mod_cast pointPos (dropMem hj hn)
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hy : 0 ≤ y := Nat.cast_nonneg _
  have hz : 0 ≤ x := Nat.cast_nonneg _
  have hh : step c ≤ a / (a+b+y) := (auxCount hj hn hc hc' h).2
  rw [exactCount F hn]
  change step c ≤ (a+x)/(a+b+x+y)
  rw [add_right_comm (a+b) x y]
  rcases hz.eq_or_lt with he|hx
  · rwa [← he,add_zero,add_zero]
  · exact prove_claim_2 _ _ _ _ _ (by positivity) ha hx hx (stepPos hc hc') hh
      (by rw [div_self hx.ne']; exact stepLe hc hc')

theorem prove_claim_1 : claim_1 := fun _ _ _ _ _ _ hj hn _ => transfer hj hn

def claim_5 : Prop := ∀ (F : Family) (i j : ℕ), uc F → 2 ≤ (ground F).card →
    i ∈ ground F → j ∈ ground F → j ≠ i →
    ∀ c : ℝ, 0 < c → c ≤ 1 → freq (dropPoint F i) j = c →
      doubles (atPoint F j) i = 0 → doubles (away F j) i = (away (dropPoint F i) j).card →
      freq F j = step c

theorem equalityRatio {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    a / (a + b + b) = step (a/(a+b)) := by
  have hh : 1 + 2 * (1 - a/(a+b))/(a/(a+b)) = (a+b+b)/a := by
    field_simp
    ring
  rw [step,hh,one_div,inv_div]

theorem prove_claim_5 : claim_5 := by
  intro F i j _ _ _ hj hn c _ _ h hx hy
  rw [exactCount F hn,hx,hy,Nat.cast_zero,add_zero,add_zero,← h,ratioBase]
  exact equalityRatio (by exact_mod_cast pointPos (dropMem hj hn)) (Nat.cast_nonneg _)

theorem ratePos (k : ℕ) : 0 < rate k := by unfold rate; positivity

theorem rateLe (k : ℕ) : rate k ≤ 1 := by
  rw [rate,div_le_iff₀ (by positivity),one_mul]
  exact le_add_of_nonneg_left (by positivity)

def claim_6 : Prop := ∀ k : ℕ, 1 ≤ k → step (rate (k-1)) = rate k ∧ rate k = rate ((k+1)-1)

theorem stepRate (k : ℕ) : step (rate k) = rate (k+1) := by
  unfold rate step
  congr 1
  rw [pow_succ]
  field_simp
  ring

theorem prove_claim_6 : claim_6 := by
  rintro (_|k) hk
  · omega
  · exact ⟨stepRate k,rfl⟩

def exampleFam : Family := {∅, {1}, {3}, {1,2}, {1,3}, {1,2,3}}

def claim_7 : Prop :=
  let F := exampleFam
  let G := dropPoint F 1
  uc F ∧ ground F = {1,2,3} ∧ G = {∅,{2},{3},{2,3}} ∧
  atPoint G 2 = {{2},{2,3}} ∧ atPoint F 2 = {{1,2},{1,2,3}} ∧
  freq G 2 = 1/2 ∧ freq F 2 = 1/3 ∧ freq F 2 = step (freq G 2)

theorem prove_claim_7 : claim_7 := by
  let G := dropPoint exampleFam 1
  have hG : freq G 2 = 1/2 := by
    rw [freq,show (atPoint G 2).card = 2 by decide,show G.card = 4 by decide]
    norm_num
  have hF : freq exampleFam 2 = 1/3 := by
    rw [freq,show (atPoint exampleFam 2).card = 2 by decide,show exampleFam.card = 6 by decide]
    norm_num
  have he : freq exampleFam 2 = step (freq G 2) := by rw [hF,hG]; norm_num [step]
  refine ⟨?_,?_,?_,?_,?_,hG,hF,he⟩
  · unfold uc; decide +kernel
  all_goals decide +kernel

def claim_8 : Prop :=
  ∃ (F : Family) (i j : ℕ) (c : ℝ), uc F ∧ 2 ≤ (ground F).card ∧
    i ∈ ground F ∧ j ∈ ground F ∧ j ≠ i ∧ 0 < c ∧ c ≤ 1 ∧
    freq (dropPoint F i) j = c ∧ freq F j = step c

theorem prove_claim_8 : claim_8 := by
  obtain ⟨hc,hg,_,_,_,he,_,h⟩ := prove_claim_7
  refine ⟨exampleFam,1,2,1/2,hc,?_,?_,?_,by decide,by norm_num,by norm_num,he,?_⟩
  · decide
  · decide
  · decide
  · exact h.trans (congrArg step he)

def claim_9 : Prop := ∀ i : ℕ, ∃ F : Family, uc F ∧ i ∈ ground F ∧
    2 ≤ (ground F).card ∧ ¬ Set.InjOn (fun A : Finset ℕ => A.erase i) (F : Set (Finset ℕ))

theorem prove_claim_9 : claim_9 := by
  intro i
  let T : Finset ℕ := {i,i+1}
  have hi : i ∈ T := by simp [T]
  have he : ground T.powerset = T := by
    ext j
    rw [inGround]
    exact ⟨fun ⟨_,ha,hj⟩ => mem_powerset.mp ha hj,fun hj => ⟨T,mem_powerset_self _,hj⟩⟩
  refine ⟨T.powerset,?_,he.symm ▸ hi,by rw [he]; simp [T],?_⟩
  · intro A ha B hb
    exact mem_powerset.mpr (union_subset (mem_powerset.mp ha) (mem_powerset.mp hb))
  · intro h
    have hh : ({i} : Finset ℕ) = ∅ :=
      h (mem_powerset.mpr (singleton_subset_iff.mpr hi)) (mem_powerset.mpr (empty_subset T)) (by simp)
    simp at hh

def claim_10 : Prop := ∀ (F : Family) (i : ℕ), uc F → i ∈ ground F →
    uc (dropPoint F i) ∧ ground (dropPoint F i) = (ground F).erase i

theorem prove_claim_10 : claim_10 := fun _ i h _ => ⟨closedDrop h i,groundDrop _ i⟩

abbrev OrderOf (F : Family) := Fin (ground F).card ≃ ↥(ground F)

def ranked (F : Family) (e : OrderOf F) : Prop :=
  Antitone fun k => (atPoint F (e k).val).card

def claim_11 : Prop := ∀ F : Family, uc F → ∃ e : OrderOf F, ranked F e

theorem prove_claim_11 : claim_11 := by
  intro F _
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe (ground F))).symm
  let t := fun i => OrderDual.toDual (atPoint F (e i).val).card
  exact ⟨(Tuple.sort t).trans e,fun _ _ h => Tuple.monotone_sort t h⟩

def Frankl : Prop := ∀ F : Family, uc F → (ground F).Nonempty →
    ∃ i ∈ ground F, 1/2 ≤ freq F i

def Nagel : Prop := ∀ F : Family, uc F → (ground F).Nonempty →
    ∀ e : OrderOf F, ranked F e → ∀ k, rate k.val ≤ freq F (e k).val

def claim_12 : Prop := Frankl ↔ Nagel

theorem rateZero : rate 0 = 1/2 := by norm_num [rate]

theorem deleteMany (h : Frankl) (Z : Finset ℕ) (hf : uc F)
    (hz : ((ground F) \ Z).Nonempty) :
    ∃ j ∈ (ground F) \ Z, rate Z.card ≤ freq F j := by
  induction Z using Finset.induction_on generalizing F with
  | empty =>
    rw [sdiff_empty,card_empty,rateZero]
    rw [sdiff_empty] at hz
    exact h F hf hz
  | @insert i Z hi ih =>
    have he : ground (dropPoint F i) \ Z = ground F \ insert i Z := by
      rw [groundDrop]
      ext j
      simp [and_assoc,and_left_comm,and_comm]
    obtain ⟨j,hj,hr⟩ := ih (closedDrop hf i) (he.symm ▸ hz)
    rw [he] at hj
    have hj' := mem_sdiff.mp hj
    have hn : j ≠ i := fun e => hj'.2 (mem_insert.mpr (Or.inl e))
    refine ⟨j,hj,?_⟩
    rw [card_insert_of_notMem hi,← stepRate]
    exact transfer hj'.1 hn (ratePos _) (rateLe _) hr

theorem freqMono {F : Family} {x y : ℕ} (h : (atPoint F x).card ≤ (atPoint F y).card) :
    freq F x ≤ freq F y :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

theorem franklNagel (h : Frankl) : Nagel := by
  intro F hf _ e he k
  let Z : Finset ℕ := (Iio k).image fun i => (e i).val
  have hi : Function.Injective (fun i => (e i).val) :=
    fun _ _ heq => e.injective (Subtype.ext heq)
  have hc : Z.card = k.val := (card_image_of_injective _ hi).trans (Fin.card_Iio k)
  have hn : ((ground F) \ Z).Nonempty := by
    refine ⟨(e k).val,mem_sdiff.mpr ⟨(e k).property,?_⟩⟩
    intro hx
    obtain ⟨i,hlt,heq⟩ := mem_image.mp hx
    exact (ne_of_lt (mem_Iio.mp hlt)) (hi heq)
  obtain ⟨j,hj,ht⟩ := deleteMany h Z hf hn
  obtain ⟨hgj,hnj⟩ := mem_sdiff.mp hj
  obtain ⟨r,hr⟩ := e.surjective ⟨j,hgj⟩
  have hy : (e r).val = j := congrArg Subtype.val hr
  have hk : k ≤ r := le_of_not_gt fun h => hnj (mem_image.mpr ⟨r,mem_Iio.mpr h,hy⟩)
  rw [hc,← hy] at ht
  exact ht.trans (freqMono (he hk))

theorem nagelFrankl (h : Nagel) : Frankl := by
  intro F hf hn
  obtain ⟨e,he⟩ := prove_claim_11 F hf
  let k : Fin (ground F).card := ⟨0,card_pos.mpr hn⟩
  exact ⟨(e k).val,(e k).property,rateZero.symm.trans_le (h F hf hn e he k)⟩

theorem prove_claim_12 : claim_12 := ⟨franklNagel,nagelFrankl⟩

theorem halfIff (hj : j ∈ ground F) :
    1/2 ≤ freq F j ↔ (away F j).card ≤ (atPoint F j).card := by
  have hp : (0 : ℝ) < F.card := by exact_mod_cast familyPos hj
  rw [freq,div_le_div_iff₀ (by norm_num) hp,one_mul]
  have he : (F.card : ℝ) = (atPoint F j).card + ((away F j).card : ℝ) := by
    rw [← Nat.cast_add,splitSize]
  rw [he,← Nat.cast_le (α := ℝ)]
  constructor <;> intro h <;> linarith

theorem singletonHalf (h : uc F) (hj : {j} ∈ F) : 1/2 ≤ freq F j := by
  have hg := supported hj (mem_singleton_self j)
  rw [halfIff hg]
  apply card_le_card_of_injOn (fun A => insert j A)
  · intro A ha
    have hc := h _ hj _ (mem_filter.mp ha).1
    exact mem_filter.mpr ⟨by simpa using hc,mem_insert_self _ _⟩
  · intro A ha B hb he
    exact (erase_insert (mem_filter.mp ha).2).symm.trans
      ((congrArg (fun S : Finset ℕ => S.erase j) he).trans (erase_insert (mem_filter.mp hb).2))

def claim_13 : Prop := ∀ (F : Family), uc F → ∀ A ∈ F, 1 ≤ A.card →
    ∀ x ∈ A, rate (A.card-1) ≤ freq F x

theorem prove_claim_13 : claim_13 := by
  have aux (n : ℕ) : ∀ (F : Family), uc F → ∀ A ∈ F, A.card = n+1 →
      ∀ x ∈ A, rate n ≤ freq F x := by
    induction n with
    | zero =>
      intro F h A ha hc x hx
      have he : ({x} : Finset ℕ) = A :=
        eq_of_subset_of_card_le (singleton_subset_iff.mpr hx) (by rw [card_singleton,hc])
      rw [rateZero]
      exact singletonHalf h (he.symm ▸ ha)
    | succ n ih =>
      intro F h A ha hc x hx
      have hh : (A.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx,hc]; omega)
      obtain ⟨y,hy⟩ := hh
      obtain ⟨hn,hy⟩ := mem_erase.mp hy
      have hh' : A.erase y ∈ dropPoint F y := mem_image_of_mem _ ha
      have ht := ih _ (closedDrop h y) _ hh' (by rw [card_erase_of_mem hy,hc]; omega)
        x (mem_erase.mpr ⟨hn.symm,hx⟩)
      rw [← stepRate]
      exact transfer (supported ha hx) hn.symm (ratePos _) (rateLe _) ht
  intro F hf A ha hc
  exact aux (A.card-1) F hf A ha (by omega)

theorem pairHalf (h : uc F) {x y : ℕ} (ha : {x,y} ∈ F) :
    1/2 ≤ freq F x ∨ 1/2 ≤ freq F y := by
  have hx := supported ha (by simp : x ∈ ({x,y} : Finset ℕ))
  have hy := supported ha (by simp : y ∈ ({x,y} : Finset ℕ))
  have hi : (away (away F x) y).card ≤ (atPoint (atPoint F x) y).card := by
    apply card_le_card_of_injOn (fun A => insert x (insert y A))
    · intro A hA
      have hc := h _ ha _ (mem_filter.mp (mem_filter.mp hA).1).1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨by simpa using hc,by simp⟩,by simp⟩
    · intro A hA B hB he
      have inv : ∀ S ∈ away (away F x) y, ((insert x (insert y S)).erase x).erase y = S := by
        intro S hs
        obtain ⟨hs,hsy⟩ := mem_filter.mp hs
        have hsx := (mem_filter.mp hs).2
        ext i
        by_cases hix : i = x
        · subst i; simp [hsx]
        by_cases hiy : i = y
        · subst i; simp [hsy]
        simp [hix,hiy]
      simpa only [inv A hA,inv B hB] using congrArg (fun S : Finset ℕ => (S.erase x).erase y) he
  have ht : atPoint (away F x) y = away (atPoint F y) x := by
    ext S; simp [atPoint,away,and_left_comm,and_comm]
  have he : away (atPoint F x) y = atPoint (away F y) x := by
    ext S; simp [atPoint,away,and_left_comm,and_comm]
  have hv : atPoint (atPoint F x) y = atPoint (atPoint F y) x := by
    ext S; simp [atPoint,and_left_comm,and_comm]
  have hw : away (away F x) y = away (away F y) x := by
    ext S; simp [away,and_left_comm,and_comm]
  have h₁ := splitSize (atPoint F x) y
  have h₂ := splitSize (away F x) y
  have h₃ := splitSize (atPoint F y) x
  have h₄ := splitSize (away F y) x
  rw [← ht,← hv] at h₃
  rw [← he,← hw] at h₄
  rw [halfIff hx,halfIff hy]
  omega

def claim_14 : Prop := ∀ F : Family, uc F → ∀ A ∈ F, 2 ≤ A.card →
    ∃ y ∈ A, rate (A.card-2) ≤ freq F y

theorem prove_claim_14 : claim_14 := by
  have aux (n : ℕ) : ∀ F : Family, uc F → ∀ A ∈ F, A.card = n+2 →
      ∃ y ∈ A, rate n ≤ freq F y := by
    induction n with
    | zero =>
      intro F h A ha hc
      obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp hc
      rw [rateZero]
      rcases pairHalf h ha with hx|hy
      · exact ⟨x,by simp,hx⟩
      · exact ⟨y,by simp,hy⟩
    | succ n ih =>
      intro F h A ha hc
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
      have hh : A.erase x ∈ dropPoint F x := mem_image_of_mem _ ha
      obtain ⟨y,hy,ht⟩ := ih _ (closedDrop h x) _ hh (by rw [card_erase_of_mem hx,hc]; omega)
      obtain ⟨hn,hya⟩ := mem_erase.mp hy
      rw [← stepRate]
      exact ⟨y,hya,transfer (supported ha hya) hn (ratePos _) (rateLe _) ht⟩
  intro F hf A ha hc
  exact aux (A.card-2) F hf A ha (by omega)

def claim_15 : Prop := rate 0 = 1/2 ∧ ∃ F : Family, uc F ∧ ∃ x ∈ ground F,
    {x} ∈ F ∧ freq F x = rate 0

theorem prove_claim_15 : claim_15 := by
  let F : Family := {∅,{1}}
  refine ⟨rateZero,F,?_,1,by decide,by decide,?_⟩
  · unfold uc; decide
  · rw [freq,show (atPoint F 1).card = 1 by decide,show F.card = 2 by decide,rateZero]
    norm_num

def positiveSizes (F : Family) : Finset ℕ :=
  (F.filter fun A => 0 < A.card).image Finset.card

def minSize (F : Family) : ℕ :=
  if h : (positiveSizes F).Nonempty then (positiveSizes F).min' h else 0

theorem sizeExists (h : (ground F).Nonempty) : (positiveSizes F).Nonempty := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨A,ha,hx⟩ := inGround.mp hx
  exact ⟨A.card,mem_image_of_mem _ (mem_filter.mpr ⟨ha,card_pos.mpr ⟨x,hx⟩⟩)⟩

theorem minWitness (h : (ground F).Nonempty) :
    ∃ A ∈ F, 0 < A.card ∧ A.card = minSize F := by
  have hh := sizeExists h
  have hm : minSize F ∈ positiveSizes F := by
    rw [minSize,dite_eq_left hh]; exact min'_mem _ hh
  obtain ⟨A,ha,he⟩ := mem_image.mp hm
  exact ⟨A,(mem_filter.mp ha).1,(mem_filter.mp ha).2,he⟩

def claim_16 : Prop := ∀ F : Family, uc F → (ground F).Nonempty →
    1 ≤ minSize F ∧ minSize F ≤ (ground F).card

theorem prove_claim_16 : claim_16 := by
  intro F _ h
  obtain ⟨A,ha,hp,he⟩ := minWitness h
  rw [← he]
  exact ⟨hp,card_le_card (supported ha)⟩

def S2 : Prop := ∀ F : Family, uc F → 2 ≤ (ground F).card → 2 ≤ minSize F →
    2 ≤ ((ground F).filter fun i => 1/2 ≤ freq F i).card

def twoPoints (F : Family) (a b : ℝ) : Prop :=
  ∃ x ∈ ground F, ∃ y ∈ ground F, x ≠ y ∧ a ≤ freq F x ∧ b ≤ freq F y

def claim_17 : Prop := S2 → Frankl

theorem prove_claim_17 : claim_17 := by
  intro hs F hf h
  obtain ⟨A,ha,hp,he⟩ := minWitness h
  by_cases hx : A.card = 1
  · obtain ⟨x,rfl⟩ := card_eq_one.mp hx
    exact ⟨x,supported ha (mem_singleton_self x),singletonHalf hf ha⟩
  · have h₂ : 2 ≤ minSize F := by omega
    have hh := hs F hf (h₂.trans (prove_claim_16 F hf h).2) h₂
    obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hh)
    exact ⟨x,mem_filter.mp hx⟩

def claim_18 : Prop := ∀ F : Family, uc F → 2 ≤ (ground F).card → minSize F = 2 →
    twoPoints F (1/2) (1/3)

theorem prove_claim_18 : claim_18 := by
  intro F h hc he
  obtain ⟨A,ha,_,hh⟩ := minWitness (card_pos.mp (by omega : 0 < (ground F).card))
  obtain ⟨x,y,hn,rfl⟩ := card_eq_two.mp (hh.trans he)
  have hx := supported ha (by simp : x ∈ ({x,y} : Finset ℕ))
  have hy := supported ha (by simp : y ∈ ({x,y} : Finset ℕ))
  have ht := prove_claim_13 F h _ ha (by omega)
  rw [hh,he,show 2 - 1 = (1:ℕ) by rfl,show rate 1 = 1/3 by norm_num [rate]] at ht
  rcases pairHalf h ha with h₁|h₂
  · exact ⟨x,hx,y,hy,hn,h₁,ht _ (by simp)⟩
  · exact ⟨y,hy,x,hx,hn.symm,h₂,ht _ (by simp)⟩

def claim_19 : Prop := S2 ↔ ∀ F : Family, uc F → 2 ≤ (ground F).card → 2 ≤ minSize F →
    twoPoints F (1/2) (1/2)

theorem prove_claim_19 : claim_19 := by
  constructor
  · intro h F hf hc ht
    obtain ⟨x,hx,y,hy,hn⟩ := one_lt_card.mp (h F hf hc ht)
    exact ⟨x,(mem_filter.mp hx).1,y,(mem_filter.mp hy).1,hn,(mem_filter.mp hx).2,
      (mem_filter.mp hy).2⟩
  · intro h F hf hc ht
    obtain ⟨x,hx,y,hy,hn,h₁,h₂⟩ := h F hf hc ht
    exact one_lt_card.mpr ⟨x,mem_filter.mpr ⟨hx,h₁⟩,y,mem_filter.mpr ⟨hy,h₂⟩,hn⟩

def guarantee (a b : ℝ) : Prop :=
  ∀ F : Family, uc F → 2 ≤ (ground F).card → twoPoints F a b

def claim_20 : Prop :=
  guarantee (1/2) (1/3) ∧ ∀ a b : ℝ, 0 < b → b ≤ a → guarantee a b → a ≤ 1/2 ∧ b ≤ 1/3

theorem twiceFromOne {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (h : ∀ F : Family, uc F → (ground F).Nonempty → ∃ x ∈ ground F, a ≤ freq F x) :
    guarantee a (step a) := by
  intro F hu hc
  obtain ⟨x,hx,he⟩ := h F hu (card_pos.mp (by omega))
  have hG : (ground (dropPoint F x)).Nonempty := by
    rw [groundDrop,← card_pos,card_erase_of_mem hx]
    omega
  obtain ⟨y,hy,ht⟩ := h _ (closedDrop hu x) hG
  rw [groundDrop] at hy
  obtain ⟨hn,hy⟩ := mem_erase.mp hy
  exact ⟨x,hx,y,hy,hn.symm,he,transfer hy hn ha ha' ht⟩

theorem pairCeilings {a b : ℝ} (h : guarantee a b) (hle : b ≤ a) : a ≤ 1/2 ∧ b ≤ 1/3 := by
  let F : Family := {∅,{1},{2},{1,2}}
  let G : Family := {∅,{1},{1,2}}
  obtain ⟨x,hx,_,_,_,ha,_⟩ := h F (by unfold uc; decide +kernel) (by decide)
  obtain ⟨i,hi,j,hj,hn,h₁,h₂⟩ := h G (by unfold uc; decide +kernel) (by decide)
  constructor
  · have hf : ground F = {1,2} := by decide
    rw [hf,mem_insert,mem_singleton] at hx
    have hh : (atPoint F x).card = 2 := by rcases hx with rfl|rfl <;> decide
    rw [freq,hh,show F.card = 4 by decide] at ha
    norm_num at ha
    linarith
  · have hg : ground G = {1,2} := by decide
    rw [hg,mem_insert,mem_singleton] at hi hj
    have hh : b ≤ freq G 2 := by
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> first | contradiction | exact h₂ | exact hle.trans h₁
    rw [freq,show (atPoint G 2).card = 1 by decide,show G.card = 3 by decide] at hh
    norm_num at hh
    exact hh

/-- The proposed optimal uniform pair is equivalent to the full half-frequency
    conjecture. The examples establish the optimality half unconditionally. -/
theorem bestIffFrankl : claim_20 ↔ Frankl := by
  constructor
  · intro h F hf he
    by_cases hh : 2 ≤ (ground F).card
    · obtain ⟨x,hx,_,_,_,ht,_⟩ := h.1 F hf hh
      exact ⟨x,hx,ht⟩
    · obtain ⟨A,ha,hp,_⟩ := minWitness he
      have hle := card_le_card (supported ha)
      obtain ⟨x,rfl⟩ := card_eq_one.mp (show A.card = 1 by omega)
      exact ⟨x,supported ha (mem_singleton_self x),singletonHalf hf ha⟩
  · intro h
    refine ⟨?_,fun _ _ _ he hg => pairCeilings hg he⟩
    have hh := twiceFromOne (a := 1/2) (by norm_num) (by norm_num) h
    rwa [show step (1/2) = 1/3 by norm_num [step]] at hh

def claim_21 : Prop :=
    guarantee 0.38234 (step 0.38234) ∧ |step 0.38234 - 0.23635| < 0.000005

def claim_22 : Prop := ∃ c₁ c₂ : ℝ, 0 < c₂ ∧ c₂ ≤ c₁ ∧ guarantee c₁ c₂

theorem questionFromEstimate (h : claim_21) : claim_22 := by
  exact ⟨0.38234,step 0.38234,by norm_num [step],by norm_num [step],h.1⟩

/-- Convert the auxiliary bound to frequencies on the actual union. -/
theorem fromCount (F : Family) (hne : (ground F).Nonempty)
    (hc : ∃ i : ℕ, (0.38234 : ℚ) * F.card ≤ ((atPoint F i).card : ℚ)) :
    ∃ x ∈ ground F, 0.38234 ≤ freq F x := by
  obtain ⟨x,hx⟩ := hc
  obtain ⟨j,hj⟩ := hne
  have hp : (0 : ℝ) < F.card := by exact_mod_cast familyPos hj
  have hh : (0.38234 : ℝ) * F.card ≤ ((atPoint F x).card : ℝ) := by
    have ht := (Rat.cast_le (K := ℝ)).mpr hx
    norm_num at ht ⊢
    exact ht
  have hpos : 0 < (atPoint F x).card := by
    have h' : (0 : ℝ) < ((atPoint F x).card : ℝ) := (mul_pos (by norm_num) hp).trans_le hh
    exact_mod_cast h'
  obtain ⟨A,ha⟩ := card_pos.mp hpos
  exact ⟨x,inGround.mpr ⟨A,mem_filter.mp ha⟩,(le_div_iff₀ hp).mpr hh⟩

theorem neqEmptyFam (hne : (ground F).Nonempty) : F ≠ {∅} := by
  intro h
  rw [h] at hne
  simp [ground] at hne

theorem uniformResult (h : ∀ F : Family, uc F → (ground F).Nonempty →
    ∃ i : ℕ, (0.38234 : ℚ) * F.card ≤ ((atPoint F i).card : ℚ)) : claim_21 := by
  refine ⟨twiceFromOne (by norm_num) (by norm_num) ?_,?_⟩
  · exact fun F hf hn => fromCount F hn (h F hf hn)
  · norm_num [step,abs_lt]

/-
The auxiliary 0.38234 estimate below is adapted from Eonwoo Yoo's
implementation of Yu's bound (UnionClosedYu/Proof.lean and Defs.lean).
https://github.com/yooeonwoo/union-closed-yu-lean/tree/c660bf80ddd9eea60d89fd5eb0f7fc00a81c8b6e
Copyright 2026 Eonwoo Yoo. The predicate also credits
Copyright 2025 The Formal Conjectures Authors.
SPDX-License-Identifier: Apache-2.0
The accompanying JSON contains the Apache License, Version 2.0 and the
upstream notices. https://www.apache.org/licenses/LICENSE-2.0
Changes for this audit: adapted to Mathlib 4.36 and a single file,
replaced scoped abbreviations, renamed variables, made type arguments
and computability explicit. The dyadic certificate is checked by the kernel.
References: Lei Yu, Entropy 25 (2023), 767. S. Cambie, arXiv:2212.12500.
-/
open Real

abbrev yuClosed {N : Type*} [DecidableEq N] (D : Finset (Finset N)) : Prop :=
  ∀ A ∈ D, ∀ B ∈ D, A ∪ B ∈ D

lemma binEntropy_unfold (p : ℝ) : Real.binEntropy p = p * (-log p) + (1 - p) * (-log (1 - p)) := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
  dsimp only
  ring

noncomputable def depOr (p q : ℝ) : ℝ := max (max p q) (min (p+q) (1/2))

/-- Required entropy gain at a single coordinate, for every coupling with these marginals. -/
noncomputable def scalarBound (c α K : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (w p : I → ℝ) (d : I → I → ℝ),
    (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
    (∀ i, p i ∈ (Set.Icc (0:ℝ) 1)) →
    (∀ i j, 0 ≤ d i j) → (∀ i, ∑ j, d i j = w i) →
    (∀ j, ∑ i, d i j = w j) → (∑ i, w i * p i) < c →
    K * (∑ i, w i * Real.binEntropy (p i)) ≤
      (1-α) * (∑ i, ∑ j, w i * w j * Real.binEntropy (p i + p j - p i * p j)) +
      α * (∑ i, ∑ j, d i j * Real.binEntropy (depOr (p i) (p j)))

noncomputable def coin (p : ℝ) : Bool → ℝ | false => 1-p | true => p

noncomputable def joint (p q u : ℝ) : Bool → Bool → ℝ
  | false, false => 1-u
  | false, true => u-p
  | true, false => u-q
  | true, true => p+q-u

lemma joint_row (p q u : ℝ) (i : Bool) :
    ∑ j, joint p q u i j = coin p i := by
  cases i <;> simp [joint, coin]

lemma joint_col (p q u : ℝ) (j : Bool) :
    ∑ i, joint p q u i j = coin q j := by
  cases j <;> simp [joint, coin]

lemma joint_dep_pos {p q : ℝ} (hp : p ∈ (Set.Icc (0:ℝ) 1)) (hq : q ∈ (Set.Icc (0:ℝ) 1)) (a b : Bool) :
    0 ≤ joint p q (depOr p q) a b := by
  cases a <;> cases b <;> simp only [joint, depOr, max_def, min_def] <;>
    split_ifs <;> linarith [hp.1,hp.2,hq.1,hq.2]

lemma entropy_tangent {p t : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (ht₀ : 0<t) (ht₁ : t<1) :
    Real.binEntropy p ≤ p * (-log t) + (1-p)*(-log (1-t)) := by
  have aux {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) : u*log v-u*log u ≤ v-u := by
    rcases hu.eq_or_lt with e|e
    · simp [← e, hv.le]
    have hs := log_le_sub_one_of_pos (div_pos hv e)
    rw [log_div hv.ne' e.ne'] at hs
    have q := mul_le_mul_of_nonneg_left hs e.le
    have he : u*(v/u-1)=v-u := by field_simp
    nlinarith [he]
  have a := aux h₀ ht₀
  have b := aux (sub_nonneg.mpr h₁) (sub_pos.mpr ht₁)
  simp only [binEntropy_unfold]
  linarith

lemma cross {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : u ∈ (Set.Icc (0:ℝ) 1))
    (hz : s=0 → 1-u=0) (ho : t=0 → u=0) :
    Real.binEntropy u + (1-u)*log s + u*log t ≤ log (s+t) := by
  rcases hs.eq_or_lt with e | hs
  · have h := hz e.symm
    simp [← e, show u=1 by linarith]
  rcases ht.eq_or_lt with e | ht
  · simp [← e, ho e.symm]
  have H := add_pos hs ht
  have E := entropy_tangent hu.1 hu.2 (div_pos ht H) ((div_lt_one H).mpr (lt_add_of_pos_left _ hs))
  rw [show 1-t/(s+t)=s/(s+t) by field_simp; ring, log_div hs.ne' H.ne', log_div ht.ne' H.ne'] at E
  linarith

variable {Ω₀ Ix : Type*} [Fintype Ω₀] [DecidableEq Ix]

variable (f : Ω₀ → Ix) (g : Ω₀ → Bool) (idx : Ix)

/-- Number of sets having the observed initial bits. -/
noncomputable def cell : ℝ := (univ.filter fun x => f x = idx).card

lemma cell_repr : cell f idx = ∑ x, if f x = idx then (1 : ℝ) else 0 := by
  simp [cell]

lemma cell_nneg : 0 ≤ cell f idx := by unfold cell; positivity

lemma cell_exists : 0 < cell f idx ↔ ∃ x, f x = idx := by simp [cell, card_pos, Finset.Nonempty]

noncomputable def refineMap (x : Ω₀) := (f x, g x)

lemma cell_split :
    cell (refineMap f g) (idx,false) + cell (refineMap f g) (idx,true) = cell f idx := by
  simp only [cell_repr, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : f x = idx <;> cases e : g x <;> simp [refineMap, h, e]

lemma cell_total [Fintype Ix] :
    ∑ idx, cell f idx = Fintype.card Ω₀ := by
  simp only [cell_repr, sum_comm (s := univ (α := Ix))]
  simp

lemma cell_true [Fintype Ix] :
    ∑ idx, cell (refineMap f g) (idx,true) = cell g true := by
  simp only [cell_repr, sum_comm (s := univ (α := Ix))]
  refine sum_congr rfl fun x _ => ?_
  cases e : g x <;> simp [refineMap, e]

noncomputable def bias := cell (refineMap f g) (idx,true) / cell f idx

lemma bias_mem : bias f g idx ∈ (Set.Icc (0:ℝ) 1) := by
  refine ⟨div_nonneg (cell_nneg _ _) (cell_nneg _ _), div_le_one_of_le₀ ?_ (cell_nneg _ _)⟩
  linarith [cell_split f g idx, cell_nneg (refineMap f g) (idx,false)]

lemma bias_mass (a : Bool) :
    cell f idx * coin (bias f g idx) a = cell (refineMap f g) (idx,a) := by
  have h0 := cell_nneg (refineMap f g) (idx,false)
  have h1 := cell_nneg (refineMap f g) (idx,true)
  have h := cell_split f g idx
  by_cases he : cell f idx = 0
  · cases a <;> simp only [he, zero_mul] <;> linarith
  · cases a <;> simp only [coin, bias] <;> field_simp
    linarith

noncomputable def lifted (w : Ix → Ix → ℝ) (p : Ix → ℝ) (u : Ix → Ix → ℝ)
    (idx j : Ix × Bool) := w idx.1 j.1 * joint (p idx.1) (p j.1) (u idx.1 j.1) idx.2 j.2

noncomputable def indepOr (p q : ℝ) := p+q-p*q

lemma joint_indep (p q : ℝ) (a b : Bool) :
    joint p q (indepOr p q) a b = coin p a * coin q b := by
  cases a <;> cases b <;> simp [indepOr, joint, coin] <;> ring

lemma coin_nonneg {p : ℝ} (hp : p ∈ (Set.Icc (0:ℝ) 1)) (a : Bool) : 0 ≤ coin p a := by
  cases a <;> simp [coin, hp.1, hp.2]

noncomputable def paired [Fintype Ix] (w t : Ix → Ix → ℝ) := ∑ idx, ∑ j, w idx j * t idx j

noncomputable def nextJoin (v : Ix → Ix → Ix) (idx j : Ix × Bool) := (v idx.1 j.1, idx.2 || j.2)

omit [DecidableEq Ix] in
lemma lifted_sum [Fintype Ix] (w : Ix → Ix → ℝ) (p : Ix → ℝ) (u : Ix → Ix → ℝ)
    (v : Ix → Ix → Ix) (L : Ix × Bool → ℝ) :
    paired (lifted w p u) (fun idx j => L (nextJoin v idx j)) =
    paired w (fun idx j => (1-u idx j) * L (v idx j,false) + u idx j * L (v idx j,true)) := by
  simp only [paired, Fintype.sum_prod_type, lifted, nextJoin]
  refine sum_congr rfl fun idx _ => ?_
  rw [sum_comm (s := univ (α := Bool))]
  refine sum_congr rfl fun j _ => ?_
  simp [joint, mul_add]
  ring

noncomputable def mass :=
  cell f idx / Fintype.card Ω₀

lemma mass_next (a : Bool) :
    mass f idx * coin (bias f g idx) a = mass (refineMap f g) (idx,a) := by
  simp only [mass, div_mul_eq_mul_div, bias_mass]

noncomputable def score [Fintype Ix] (v : Ix → Ix → Ix) (w : Ix → Ix → ℝ) :=
  paired w fun idx j => log (cell f (v idx j))

lemma paired_step [Fintype Ix]
    (hN : (0:ℝ) < Fintype.card Ω₀) (op : Ω₀ → Ω₀ → Ω₀) (f : Ω₀ → Ix) (v : Ix → Ix → Ix)
    (hv : ∀ x y, f (op x y) = v (f x) (f y)) (g : Ω₀ → Bool)
    (hg : ∀ x y, g (op x y) = (g x || g y))
    (w u : Ix → Ix → ℝ) (hw : ∀ idx j, 0 ≤ w idx j)
    (hrow : ∀ idx, ∑ j, w idx j = mass f idx) (hcol : ∀ j, ∑ idx, w idx j = mass f j)
    (hu : ∀ idx j a b, 0 ≤ joint (bias f g idx) (bias f g j) (u idx j) a b) :
    paired w (fun idx j => Real.binEntropy (u idx j)) +
      score (refineMap f g) (nextJoin v) (lifted w (bias f g) u) ≤ score f v w := by
  unfold score
  rw [lifted_sum w (bias f g) u v (fun k => log (cell (refineMap f g) k))]
  simp only [paired, ← sum_add_distrib, ← mul_add]
  refine sum_le_sum fun idx _ => sum_le_sum fun j _ => ?_
  rcases (hw idx j).eq_or_lt with e | hw'
  · simp [← e]
  apply mul_le_mul_of_nonneg_left _ hw'.le
  rw [← cell_split f g (v idx j)]
  set p := bias f g idx
  set q := bias f g j
  set r := u idx j
  have src {k : Ix} {v : Ix → ℝ} (h : (∑ l, v l) = mass f k)
      (hv : ∀ l, 0 ≤ v l) {l} (hp : 0 < v l) : 0 < cell f k :=
    (div_pos_iff_of_pos_right hN).mp ((hp.trans_le (single_le_sum (fun l _ => hv l) (mem_univ l))).trans_eq h)
  have hJ := hu idx j
  have hmem {a b : Bool} (h : 0 < joint p q r a b) :
      0 < cell (refineMap f g) (v idx j,a || b) := by
    have rpos := (h.trans_le (single_le_sum (fun k _ => hJ a k) (mem_univ b))).trans_eq (joint_row ..)
    have cpos := (h.trans_le (single_le_sum (fun k _ => hJ k b) (mem_univ a))).trans_eq (joint_col ..)
    obtain ⟨x,hx⟩ := (cell_exists _ _).mp
      ((bias_mass f g idx a) ▸ mul_pos (src (hrow idx) (hw idx) hw') rpos)
    obtain ⟨y,hy⟩ := (cell_exists _ _).mp
      ((bias_mass f g j b) ▸ mul_pos (src (hcol j) (hw · j) hw') cpos)
    exact (cell_exists _ _).mpr ⟨op x y, by simpa [nextJoin,refineMap,hv,hg] using congrArg₂ (nextJoin v) hx hy⟩
  have he (a b : Bool) (hz : cell (refineMap f g) (v idx j,a || b) = 0) :
      joint p q r a b = 0 := le_antisymm (le_of_not_gt fun h => (hmem h).ne' hz) (hJ a b)
  have hz (h : cell (refineMap f g) (v idx j,false) = 0) : 1-r = 0 := he false false h
  have ho (h : cell (refineMap f g) (v idx j,true) = 0) : r = 0 := by
    linarith only [show p+q-r=0 from he true true h, show r-p=0 from he false true h,
      show r-q=0 from he true false h]
  have hr : r ∈ (Set.Icc (0:ℝ) 1) := ⟨by linarith [show 0 ≤ r-p from hJ false true, (bias_mem f g idx).1],
    by linarith [show 0 ≤ 1-r from hJ false false]⟩
  linarith [cross (cell_nneg _ _) (cell_nneg _ _) hr hz ho]

noncomputable def single [Fintype Ix] :=
  ∑ idx, mass f idx * log (cell f idx)

lemma single_step [Fintype Ix] :
    (∑ idx, mass f idx * Real.binEntropy (bias f g idx)) + single (refineMap f g) = single f := by
  simp only [single, mass, Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib,
    div_mul_eq_mul_div, ← add_div]
  refine sum_congr rfl fun idx _ => congrArg (· / (Fintype.card Ω₀ : ℝ)) ?_
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have T := negMulLog_mul (cell f idx) (coin (bias f g idx) true)
  have F := negMulLog_mul (cell f idx) (coin (bias f g idx) false)
  rw [bias_mass] at T F
  simp only [negMulLog_eq_neg, coin] at *
  linarith

noncomputable def iid (w : Ix → ℝ) (idx j : Ix) := w idx * w j

/-- Weighted log extension counts for the two unions, less the input contribution. -/
noncomputable def potential [Fintype Ix]
    (α K : ℝ) (f : Ω₀ → Ix) (v : Ix → Ix → Ix) (w : Ix → Ix → ℝ) :=
  (1-α)*score f v (iid (mass f)) + α*score f v w - K*single f

lemma mass_nonneg :
    0 ≤ mass f idx := div_nonneg (cell_nneg _ _) (Nat.cast_nonneg _)

variable {yuC α K : ℝ} (ha : α ∈ (Set.Icc (0:ℝ) 1)) (hK : 1 < K) (hscalar : scalarBound yuC α K)
variable {Ω : Type*} [Fintype Ω] (hN : 1 < Fintype.card Ω) (op : Ω → Ω → Ω) (L : List (Ω → Bool))
variable (sep : ∀ x y, (∀ g ∈ L, g x = g y) → x = y)
variable (hOp : ∀ g ∈ L, ∀ x y, g (op x y) = (g x || g y))
variable (rare : ∀ g ∈ L, ((univ.filter fun x => g x = true).card : ℝ) / Fintype.card Ω < yuC)

include ha hscalar hN hOp rare in
lemma potential_nonneg :
    ∀ {I : Type} [Fintype I] [DecidableEq I] (f : Ω → I) (v : I → I → I)
    (_ : ∀ x y, f (op x y) = v (f x) (f y))
    (_ : ∀ x y, f x = f y → (∀ g ∈ L, g x = g y) → x=y)
    (w : I → I → ℝ) (_ : ∀ i j, 0 ≤ w i j)
    (_ : ∀ i, ∑ j, w i j = mass f i) (_ : ∀ j, ∑ i, w i j = mass f j),
    0 ≤ potential α K f v w := by
  classical
  induction L with
  | nil =>
    intro I _ _ f v _ sep w hw _ _
    have hf : Function.Injective f := fun x y h => sep x y h (by simp)
    have hz (i : I) : log (cell f i) = 0 := by
      have hn : (univ.filter fun x => f x = i).card ≤ 1 :=
        card_le_one.mpr fun x hx y hy => hf ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      unfold cell
      interval_cases h : (univ.filter fun x => f x = i).card <;> simp
    simp [potential, score, paired, single, hz]
  | cons g L ih =>
    intro I _ _ f v hv sep w hw hrow hcol
    let F := refineMap f g
    let p := bias f g
    let u := fun i j => depOr (p i) (p j)
    let t := fun i j => indepOr (p i) (p j)
    let W := lifted w p u
    have hg := hOp g List.mem_cons_self
    have hN' := Nat.cast_pos (α:=ℝ) |>.mpr (zero_lt_one.trans hN)
    have hm : ∑ i, mass f i = 1 := by
      simp only [mass, ← sum_div, cell_total, div_self hN'.ne']
    have hi i j a b : 0 ≤ joint (p i) (p j) (t i j) a b :=
      joint_indep .. ▸ mul_nonneg (coin_nonneg (bias_mem f g i) a) (coin_nonneg (bias_mem f g j) b)
    have hu (i j) := joint_dep_pos (bias_mem f g i) (bias_mem f g j)
    have hind : lifted (iid (mass f)) p t = iid (mass F) := by
      funext i j
      obtain ⟨i,a⟩ := i
      obtain ⟨j,b⟩ := j
      simp only [lifted, t, joint_indep, iid, F, ← mass_next, p]
      ring
    have hindStep := paired_step hN' op f v hv g hg (iid (mass f)) t
      (fun i j => mul_nonneg (mass_nonneg f i) (mass_nonneg f j)) (by simp [iid, ←mul_sum, hm]) (by simp [iid, ←sum_mul, hm]) hi
    rw [hind] at hindStep
    have hdepStep := paired_step hN' op f v hv g hg w u hw hrow hcol hu
    have hr : ∑ i, mass f i * p i < yuC := by
      simp_rw [show ∀ i, mass f i * p i = mass F (i,true) from fun i => mass_next f g i true]
      simp only [mass, F, ← sum_div, cell_true]
      exact rare g List.mem_cons_self
    have hsc := hscalar (mass f) p w (mass_nonneg f) hm (bias_mem f g) hw hrow hcol hr
    have hnext : 0 ≤ potential α K F (nextJoin v) W := by
      apply ih (fun l hl => hOp l (List.mem_cons_of_mem _ hl))
        (fun l hl => rare l (List.mem_cons_of_mem _ hl))
      · intro x y
        simp [F, refineMap, nextJoin, hv, hg]
      · intro x y hxy hl
        obtain ⟨h1,h2⟩ := Prod.mk.inj hxy
        exact sep x y h1 (fun l h => (List.mem_cons.mp h).elim (fun e => e ▸ h2) (hl l))
      · intro i j
        exact mul_nonneg (hw _ _) (hu _ _ _ _)
      all_goals
        intro k
        simp only [W, lifted, Fintype.sum_prod_type, ← mul_sum, joint_row, joint_col, ← sum_mul, hrow, hcol]
        exact mass_next _ _ _ _
    have hsing := single_step f g
    unfold potential at hnext ⊢
    have h1 := mul_le_mul_of_nonneg_left hindStep (sub_nonneg.mpr ha.2)
    have h2 := mul_le_mul_of_nonneg_left hdepStep ha.1
    simp only [F, t, u, p, W, indepOr, paired, iid] at hsc h1 h2 hnext ⊢
    linarith only [hsc,h1,h2,hnext,congrArg (K*·) hsing]

include ha hK hscalar hN sep hOp rare in
theorem family_of_scalar : False := by
  have h0 := Nat.cast_pos (α:=ℝ) |>.mpr (zero_lt_one.trans hN)
  have h := potential_nonneg ha hscalar hN op L hOp rare (fun _ => ()) (fun _ _ => ())
    (by simp) (fun x y _ h => sep x y h) (fun _ _ => 1) (by simp)
    (by simp [mass,cell,h0.ne']) (by simp [mass,cell,h0.ne'])
  simp [potential,score,paired,single,iid,mass,cell,h0.ne'] at h
  have hlog := log_pos (by exact_mod_cast hN : (1:ℝ) < Fintype.card Ω)
  nlinarith [mul_pos (sub_pos.mpr hK) hlog]

noncomputable def peak (x : ℝ) := Real.binEntropy (min x (max (1/2) (2*x-1)))
/-- Pointwise certificate in the two absence probabilities. -/
noncomputable def pairBound (x y : ℝ) : Prop :=
  1.000001*0.61766*(y*Real.binEntropy x+x*Real.binEntropy y)+0.035*x*y*(peak x+peak y) ≤
    2*(1-0.035)*0.61766^2*Real.binEntropy (x*y)+2*0.035*0.61766*(x+y)*min (peak x) (peak y)

lemma midH {x y : ℝ} (X : x∈(Set.Icc (0:ℝ) 1)) (Y : y∈(Set.Icc (0:ℝ) 1)) :
    Real.binEntropy x+Real.binEntropy y ≤ 2*Real.binEntropy ((x+y)/2) := by
  have e := strictConcave_binEntropy.concaveOn.2 X Y (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, show (1/2:ℝ)*x+1/2*y=(x+y)/2 by ring] at e
  linarith

lemma peak_bounds {x : ℝ} (X : x∈(Set.Icc (0:ℝ) 1)) : 0 ≤ peak x ∧ peak x ≤ 2*Real.binEntropy x := by
  let u := min x (max (1/2) (2*x-1))
  have hh : (0:ℝ) ≤ 2⁻¹ := by norm_num
  have A : u∈(Set.Icc (0:ℝ) 1) := by grind
  have B : 2*x-u ∈ (Set.Icc (0:ℝ) 1) := by grind
  have e := midH A B
  rw [show (u+(2*x-u))/2=x by ring] at e
  exact ⟨binEntropy_nonneg A.1 A.2,by change Real.binEntropy u ≤ _; linarith [binEntropy_nonneg B.1 B.2]⟩

lemma hlog {x : ℝ} (X : 0<x) (Y : x≤1) :
    x*(-log x+1-x) ≤ Real.binEntropy x ∧ Real.binEntropy x ≤ x*(-log x+1) := by
  rcases Y.eq_or_lt with rfl|Y
  · simp
  have A := one_sub_inv_le_log_of_pos (sub_pos.mpr Y)
  field_simp [sub_pos.mpr Y] at A
  simp only [binEntropy_unfold]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (sub_pos.mpr Y)) (sub_nonneg.mpr Y.le)]

lemma omit_min {x y : ℝ} (X : x∈(Set.Icc (0:ℝ) 1)) (Y : y∈(Set.Icc (0:ℝ) 1)) :
    0 ≤ (x+y)*min (peak x) (peak y) := mul_nonneg (add_nonneg X.1 Y.1) (le_min (peak_bounds X).1 (peak_bounds Y).1)

lemma log_dyad {u : ℝ} (U : 0<u) (n : ℕ) (N : u≤1/2^n) : log u ≤ -(n:ℝ)*log 2 := by
  simpa [one_div,log_inv,log_pow] using log_le_log U N

theorem pair_small {x y : ℝ} (X : x∈(Set.Icc (0:ℝ) 1)) (Y : y∈(Set.Icc (0:ℝ) 1)) (S : x≤1/256) : pairBound x y := by
  have Z : x*y≤1/256 := (mul_le_of_le_one_right X.1 Y.2).trans S
  rcases (mul_nonneg X.1 Y.1).eq_or_lt with z|z
  · rcases mul_eq_zero.mp z.symm with rfl|rfl
    · simp [pairBound,show peak 0=0 by norm_num [peak],min_eq_left (peak_bounds Y).1]
    · simp [pairBound,show peak 0=0 by norm_num [peak],min_eq_right (peak_bounds X).1]
  have xp := pos_of_mul_pos_left z Y.1
  have yp := pos_of_mul_pos_right z X.1
  have L : log (x*y) ≤ -8*log 2 := by simpa using log_dyad z 8 (by norm_num; exact Z)
  have R := (hlog z (by linarith)).1
  rw [log_mul xp.ne' yp.ne'] at L R
  have e : 1.000001*0.61766*(-log x+1+(-log y+1))+0.035*(log 2+log 2) ≤
      2*(1-0.035)*0.61766^2*(-(log x+log y)+1-x*y) := by linarith only [L,Z,log_two_gt_d9,log_two_lt_d9]
  have cap (u : ℝ) : peak u ≤ log 2 := binEntropy_le_log_two
  unfold pairBound
  nlinarith only [omit_min X Y,R,mul_le_mul_of_nonneg_left e z.le,
    mul_le_mul_of_nonneg_left (add_le_add (cap x) (cap y)) z.le,
    mul_le_mul_of_nonneg_left (hlog xp X.2).2 Y.1,mul_le_mul_of_nonneg_left (hlog yp Y.2).2 X.1]

theorem pair_corner {x y : ℝ} (X : x∈Set.Icc (1-1/2^20) 1) (Y : y∈Set.Icc (1-1/2^20) 1) : pairBound x y := by
  let w := ((1-x)+(1-y))/2
  let z := 1-x*y
  have get {v : ℝ} (U : v∈Set.Icc (1-1/2^20) 1) : v∈(Set.Icc (0:ℝ) 1) := ⟨by linarith [U.1],U.2⟩
  have Px := get X
  have Py := get Y
  have W : w≤1/2^20 := by dsimp [w]; linarith [X.1,Y.1]
  have A : 1.999*w≤z := by dsimp [z,w]; nlinarith [mul_nonneg (sub_nonneg.mpr X.2) (sub_nonneg.mpr Y.1),X.2,Y.2]
  have B : z≤2*w := by dsimp [z,w]; nlinarith [mul_nonneg (sub_nonneg.mpr X.2) (sub_nonneg.mpr Y.2)]
  by_cases e : 0<w
  · have E : 0<z := by linarith
    have P : 0 ≤ -log z+1-z := by linarith [log_nonpos E.le (by linarith : z≤1)]
    have J : log z ≤ log 2+log w := by simpa [log_mul,e.ne'] using log_le_log E B
    have V : log w ≤ -20*log 2 := by simpa using log_dyad e 20 W
    have F : 0.94*2*(-log w+1) ≤ 1.999*(-log z+1-z) := by
      linarith only [V,J,B,W,log_two_gt_d9,log_two_lt_d9]
    have T := midH (x:=1-x) (y:=1-y) (by grind) (by grind)
    simp only [binEntropy_one_sub] at T
    change _ ≤ 2*Real.binEntropy w at T
    have R := (hlog E (by linarith)).1
    change _ ≤ Real.binEntropy (1-x*y) at R
    rw [binEntropy_one_sub] at R
    have H : 0.94*(Real.binEntropy x+Real.binEntropy y) ≤ Real.binEntropy (x*y) := by
      nlinarith only [T,R,(hlog e (by linarith)).2,mul_le_mul_of_nonneg_left F e.le,mul_le_mul_of_nonneg_right A P]
    have X' := binEntropy_nonneg Px.1 Px.2
    have Y' := binEntropy_nonneg Py.1 Py.2
    have M := mul_le_of_le_one_left (add_nonneg (peak_bounds Px).1 (peak_bounds Py).1) ((mul_le_of_le_one_left Py.1 Px.2).trans Py.2)
    unfold pairBound
    nlinarith only [omit_min Px Py,H,M,(peak_bounds Px).2,(peak_bounds Py).2,X',Y',
      mul_le_of_le_one_left X' Py.2,mul_le_of_le_one_left Y' Px.2]
  · obtain ⟨rfl,rfl⟩ : x=1 ∧ y=1 := by dsimp [w] at e; constructor <;> linarith [X.2,Y.2]
    norm_num [pairBound,peak]

/-- The entropy of the OR of the optimal coupling dominates the smaller
of the two diagonal entropies. Here the diagonal parameters are absence probabilities. -/
lemma dep_min {p q : ℝ} (hp : p ∈ (Set.Icc (0:ℝ) 1)) (hq : q ∈ (Set.Icc (0:ℝ) 1)) :
    min (peak (1-p)) (peak (1-q)) ≤ Real.binEntropy (depOr p q) := by
  wlog hpq : p ≤ q generalizing p q
  · rw [min_comm, show depOr p q = depOr q p by simp [depOr, max_comm p q, add_comm p q]]
    exact this hq hp (le_of_not_ge hpq)
  rw [← binEntropy_one_sub (depOr p q), min_comm]
  unfold peak depOr
  apply strictConcave_binEntropy.concaveOn.min_le_of_mem_Icc <;>
    obtain ⟨hp₀,hp₁⟩ := hp <;> obtain ⟨hq₀,hq₁⟩ := hq <;>
    constructor <;> simp only [max_eq_right hpq, min_def, max_def] <;> split_ifs <;> linarith

variable {I : Type} [Fintype I]
noncomputable def avg (w f : I → ℝ) : ℝ := ∑ i, w i * f i

lemma avg_le {w f g : I → ℝ} (hw : ∀ i, 0 ≤ w i) (h : ∀ i, f i ≤ g i) :
    avg w f ≤ avg w g := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

lemma avg_add (w f g : I → ℝ) :
    avg w (fun i => f i + g i) = avg w f + avg w g := by simp [avg, mul_add, sum_add_distrib]

lemma avg_mul (w f : I → ℝ) (a : ℝ) :
    avg w (fun i => a * f i) = a * avg w f := by
  simp [avg, mul_sum, mul_left_comm]

lemma avg_swap (w : I → ℝ) (f : I → I → ℝ) :
    avg w (fun i => avg w (f i)) = avg w (fun i => avg w (fun j => f j i)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  simp [mul_left_comm]

lemma avg_right (w f : I → ℝ) (a : ℝ) :
    avg w (fun i => f i * a) = avg w f * a := by simp [avg, sum_mul, mul_assoc]

lemma coupled_cap {w : I → ℝ} {d : I → I → ℝ} (p : I → ℝ)
    (hp : ∀ i, p i ∈ (Set.Icc (0:ℝ) 1)) (hd : ∀ i j, 0 ≤ d i j)
    (hrow : ∀ i, ∑ j, d i j = w i) (hcol : ∀ j, ∑ i, d i j = w j)
    (hs : ∑ i, w i = 1) (k : ℝ) :
    2 * avg w (fun i => min k (peak (1-p i))) ≤
      (∑ i, ∑ j, d i j * Real.binEntropy (depOr (p i) (p j))) + k := by
  let f i := min k (peak (1-p i))
  have h i j : f i + f j ≤ Real.binEntropy (depOr (p i) (p j)) + k := by
    have h := dep_min (hp i) (hp j)
    dsimp [f]
    grind
  have h₁ := sum_le_sum (s := (univ : Finset I)) fun i _ =>
    sum_le_sum (s := (univ : Finset I)) fun j _ => mul_le_mul_of_nonneg_left (h i j) (hd i j)
  have col : (∑ i, ∑ j, d i j * f j) = avg w f := by
    rw [sum_comm]
    simp [avg, ← sum_mul, hcol]
  simp only [mul_add, sum_add_distrib] at h₁
  rw [col] at h₁
  simp_rw [← sum_mul, hrow] at h₁
  rw [hs, one_mul] at h₁
  change 2 * avg w f ≤ _
  linarith [show (∑ i, w i * f i) = avg w f from rfl]

/-- Average the threshold in the coupled estimate against the size-biased
absence probability. This reduces the entire optimization to two real variables. -/
theorem scalar_of_pair (cert : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, pairBound x y) : scalarBound 0.38234 0.035 1.000001 := by
  intro I _ w p d hw hs hp hd hrow hcol hc
  let x i := 1-p i
  have hx i : x i ∈ (Set.Icc (0:ℝ) 1) := ⟨sub_nonneg.mpr (hp i).2, sub_le_self _ (hp i).1⟩
  let m := avg w x
  let h i := Real.binEntropy (x i)
  let l i := peak (x i)
  let J := avg w (fun i => avg w (fun j => Real.binEntropy (x i*x j)))
  let T := avg w (fun i => x i * avg w (fun j => min (l i) (l j)))
  let D := ∑ i, ∑ j, d i j * Real.binEntropy (depOr (p i) (p j))
  have hm : 0.61766 ≤ m := by
    dsimp [m, avg, x]
    simp only [mul_sub, mul_one, sum_sub_distrib, hs]
    linarith
  have hJ : 0 ≤ J := by
    dsimp [J, avg]
    exact sum_nonneg fun i _ => mul_nonneg (hw i) (sum_nonneg fun j _ => mul_nonneg (hw j)
      (binEntropy_nonneg (mul_nonneg (hx i).1 (hx j).1) ((mul_le_of_le_one_left (hx j).1 (hx i).2).trans (hx j).2)))
  have hL : 0 ≤ avg w (fun i => x i * l i) :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (mul_nonneg (hx i).1 ((peak_bounds (hx i)).1))
  have coupled : 2*T ≤ m*D + avg w (fun i => x i*l i) := by
    have hc' i := mul_le_mul_of_nonneg_left (coupled_cap p hp hd hrow hcol hs (l i)) (hx i).1
    have hb := avg_le hw hc'
    change avg w (fun i => x i * (2 * avg w (fun j => min (l i) (l j)))) ≤
      avg w (fun i => x i * (D + l i)) at hb
    simp_rw [mul_add (x _) D, avg_add, mul_comm (x _) D, avg_mul] at hb
    dsimp [T, m]
    simpa only [mul_left_comm _ (2:ℝ), avg_mul, mul_comm D] using hb
  let f i j := 1.000001*0.61766*(h i*x j) + 0.035*((x i*l i)*x j)
  let g i j := (1-0.035)*0.61766^2*Real.binEntropy (x i*x j) +
    (2*0.035*0.61766)*(x i*min (l i) (l j))
  have point i j : f i j + f j i ≤ g i j + g j i := by
    have e := cert (x i) (hx i) (x j) (hx j)
    unfold pairBound at e
    dsimp [f,g,h,l]
    rw [mul_comm (x j) (x i), min_comm (peak (x j)) (peak (x i))]
    linarith only [e]
  have pair := avg_le hw fun i => avg_le hw (point i)
  simp only [avg_add, ← avg_swap w f, ← avg_swap w g] at pair
  have gain : avg w (fun i => avg w (f i)) ≤ avg w (fun i => avg w (g i)) := by linarith
  simp only [f,g,avg_add,avg_mul,avg_right] at gain
  change 1.000001*0.61766*(avg w h*m) + 0.035*(avg w (fun i => x i*l i)*m) ≤
    (1-0.035)*0.61766^2*J + (2*0.035*0.61766)*T at gain
  change _ ≤ _ + _ * D
  have he' i j : Real.binEntropy (p i+p j-p i*p j) = Real.binEntropy (x i*x j) := by
    rw [← binEntropy_one_sub (p i+p j-p i*p j)]
    congr 1; dsimp [x]; ring
  simp_rw [show ∀ i, Real.binEntropy (p i) = h i from fun _ => (binEntropy_one_sub _).symm, he']
  rw [show (∑ i, ∑ j, w i*w j*Real.binEntropy (x i*x j)) = J by simp only [J,avg,mul_sum,mul_assoc]]
  change 1.000001 * avg w h ≤ _
  by_contra! H
  nlinarith only [gain, coupled, mul_pos (show 0 < 0.61766*m by linarith)
    (sub_pos.mpr H), mul_nonneg (sub_nonneg.mpr hm) hL, mul_nonneg (sub_nonneg.mpr hm) hJ]

/-- Transfer the bit-vector formulation to a finite family on an arbitrary type. -/
theorem family_of_pair (cert : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, pairBound x y) :
    (∀ {n : Type*} [DecidableEq n] {A : Finset (Finset n)} [Nonempty n], A ≠ {∅} → yuClosed A → ∃ i : n, (0.38234 : ℚ) * #A ≤ #{x ∈ A | i ∈ x}) := by
  intro n _ A _ hn hc
  classical
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact ⟨Classical.arbitrary n, by simp⟩
  have hpos := card_pos.mpr hA
  by_cases hsmall : #A = 1
  · obtain ⟨s, rfl⟩ := card_eq_one.mp hsmall
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr fun e => hn (e ▸ rfl)
    exact ⟨i, by norm_num [Finset.filter_singleton, hi]⟩
  let bit (i : n) (s : A) : Bool := decide (i ∈ s.val)
  let U := A.biUnion id
  let op (s t : A) : A := ⟨s.val ∪ t.val, hc _ s.prop _ t.prop⟩
  by_contra! rare
  apply family_of_scalar (by norm_num : (0.035 : ℝ) ∈ (Set.Icc (0:ℝ) 1)) (by norm_num)
    (scalar_of_pair cert) (Ω := A) (by simpa using (show 1 < #A by omega)) op (U.toList.map bit)
  · intro s t hab
    apply Subtype.ext
    ext i
    by_cases hi : i ∈ U
    · have hh := hab (bit i) (List.mem_map.mpr ⟨i, mem_toList.mpr hi, rfl⟩)
      simpa [bit] using hh
    · have missing (v : A) : i ∉ v.val := fun h => hi (mem_biUnion.mpr ⟨v.val,v.prop,h⟩)
      simp [missing]
  · intro g hg s t
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    simp [bit, op]
  · intro g hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    have eq : (univ.filter (fun s : A => bit i s = true)).card = #{s ∈ A | i ∈ s} := by
      rw [← card_map (Function.Embedding.subtype _)]
      congr 1
      ext s
      simp [bit, and_comm]
    rw [eq, Fintype.card_coe, div_lt_iff₀ (by exact_mod_cast hpos)]
    have h := (Rat.cast_lt (K := ℝ)).mpr (rare i)
    simpa only [Rat.cast_mul, Rat.cast_ofScientific, Rat.cast_natCast] using h

/- Rational logarithm enclosures via the first eight terms of the atanh series. -/
def oddLog (t : ℚ) := 2 * ∑ i ∈ range 8, t ^ (2*i+1) / (2*i+1)
def nearLog (p : ℚ) := oddLog ((p-1)/(p+1))
lemma nearLog_bounds {p : ℚ} (hp : 1 ≤ p) (hp' : p ≤ 2) :
    (nearLog p : ℝ) ≤ log p ∧ log p ≤ (nearLog p : ℝ) + 0.00000002 := by
  have h : (1:ℝ) ≤ p := by exact_mod_cast hp
  have h' : (p:ℝ) ≤ 2 := by exact_mod_cast hp'
  let t : ℝ := (p-1)/(p+1)
  have hd : 0 < (p:ℝ)+1 := by linarith
  have t₀ : 0 ≤ t := div_nonneg (by linarith) hd.le
  have t₁ : t ≤ 1/3 := (div_le_iff₀ hd).2 (by linarith)
  have eqn : (1+t)/(1-t) = p := by dsimp [t]; field_simp; ring
  have hsum : (nearLog p : ℝ) = 2 * ∑ i ∈ range 8, t^(2*i+1) / (2*i+1) := by
    simp [nearLog, oddLog, t]
  have s₁ := sum_range_le_log_div t₀ (show t<1 by linarith) 8
  have s₂ := log_div_le_sum_range_add t₀ (show t<1 by linarith) 8
  rw [eqn] at s₁ s₂
  have te : t^(2*8+1)/(1-t^2) ≤ (1/3:ℝ)^17 / (1-(1/3:ℝ)^2) := by
    gcongr
  rw [hsum]
  constructor <;> linarith
/-- An enclosure for -log p, constructed by dyadic range reduction. -/
def logBracket (p : ℚ) (k : ℕ) : ℚ × ℚ :=
  let s := (⌊nearLog (2^k*p)*1000000000000⌋:ℚ)/1000000000000
  (k * 0.6931471803 - s - 0.000000020001, k * 0.6931471808 - s)
lemma logBracket_spec {p : ℚ} {k : ℕ} (hp : 1 ≤ 2^k*p) (hp' : 2^k*p ≤ 2) :
    ((logBracket p k).1 : ℝ) ≤ - log p ∧ -log p ≤ ((logBracket p k).2 : ℝ) := by
  have p₀ : (0:ℚ) < p := pos_of_mul_pos_right (by linarith : (0:ℚ)<2^k*p) (by positivity)
  have pr : (0:ℝ)<p := by exact_mod_cast p₀
  have s := nearLog_bounds hp hp'
  push_cast at s
  rw [log_mul (by positivity) pr.ne', log_pow] at s
  simp only [logBracket, Rat.cast_div, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofScientific]
  let q := nearLog (2^k*p)*1000000000000
  have rr := (Rat.cast_le (K:=ℝ)).mpr (Int.floor_le q)
  have rr' := (Rat.cast_lt (K:=ℝ)).mpr (Int.lt_floor_add_one q)
  dsimp [q] at rr rr'
  push_cast at rr rr'
  constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr log_two_gt_d9.le),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr log_two_lt_d9.le)]

def logShift (p : ℚ) : ℕ :=
  let k := p.den.log2 - p.num.natAbs.log2
  if 1 ≤ 2^k*p then k else k+1
def negLogB (p : ℚ) : ℚ × ℚ :=
  let k := logShift p
  if 1 ≤ 2^k*p ∧ 2^k*p ≤ 2 then logBracket p k else (-p, 1/p)
lemma negLogB_spec {p : ℚ} (hp : 0 ≤ p) :
    ((negLogB p).1 : ℝ) ≤ -log p ∧ -log p ≤ ((negLogB p).2 : ℝ) := by
  unfold negLogB
  dsimp only
  split
  next h => exact logBracket_spec h.1 h.2
  next =>
    have hp' : (0:ℝ)≤p := by exact_mod_cast hp
    rcases hp'.eq_or_lt with e|e
    · simp [←e]
    · simp only [Rat.cast_neg, Rat.cast_div, Rat.cast_one]
      constructor
      · linarith [log_le_sub_one_of_pos e]
      · simpa using (show log (1/(p:ℝ)) ≤ 1/p by linarith [log_le_sub_one_of_pos (one_div_pos.mpr e)])
/-- Cross entropy with the law of a Bernoulli trial of parameter t. -/
def crossUp (p t : ℚ) := p*(negLogB t).2 + (1-p)*(negLogB (1-t)).2
def entLo (p : ℚ) := p*(negLogB p).1 + (1-p)*(negLogB (1-p)).1

lemma entLo_spec {p : ℚ} (h₀ : 0≤p) (h₁ : p≤1) : (entLo p : ℝ) ≤ Real.binEntropy p := by
  simp only [entLo, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, binEntropy_unfold]
  have h := (negLogB_spec (sub_nonneg.mpr h₁)).1
  push_cast at h
  gcongr
  · exact (negLogB_spec h₀).1
  · exact_mod_cast sub_nonneg.mpr h₁

lemma crossUp_spec {p t : ℚ} (h₀ : 0≤p) (h₁ : p≤1) (ht₀ : 0≤t) (ht₁ : t≤1) :
    (p:ℝ)*(-log t)+(1-p)*(-log (1-(t:ℝ))) ≤ (crossUp p t : ℝ) := by
  have a := (negLogB_spec ht₀).2
  have b := (negLogB_spec (sub_nonneg.mpr ht₁)).2
  push_cast at b
  simp only [crossUp, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_one]
  gcongr
  · exact_mod_cast sub_nonneg.mpr h₁

/-- Both sides of the diagonal entropy peak fold onto the increasing branch. -/
def peakBand (l r : ℚ) : ℚ × ℚ :=
  let a := min (1/2) (min l (2*(1-r)))
  let b := min (1/2) (min r (2*(1-l)))
  (entLo a, crossUp b b)

lemma peakBand_spec {l r : ℚ} {x : ℝ} (hl : 0<l) (hlr : l<r) (hr : r≤1)
    (hx : x ∈ Set.Icc (l:ℝ) r) :
    ((peakBand l r).1 : ℝ) ≤ peak x ∧ peak x ≤ ((peakBand l r).2 : ℝ) := by
  let a := min (1/2 : ℚ) (min l (2*(1-r)))
  let b := min (1/2 : ℚ) (min r (2*(1-l)))
  let u := min (1/2 : ℝ) (min x (2*(1-x)))
  have X : x≤1 := hx.2.trans (by exact_mod_cast hr)
  have fold : peak x = Real.binEntropy u := by
    unfold peak u
    simp only [min_def, max_def]
    split_ifs <;> first
    | rfl
    | exact congrArg Real.binEntropy (by linarith)
    | exact (binEntropy_one_sub _).symm.trans (congrArg Real.binEntropy (by linarith))
  have A : 0≤a := le_min (by norm_num) (le_min hl.le (by linarith))
  have B : 0≤b := le_min (by norm_num) (le_min (hl.trans hlr).le (by linarith))
  have H : (a:ℝ) ≤ u ∧ u ≤ (b:ℝ) := by
    dsimp [a,b,u]; push_cast; constructor <;> gcongr <;> linarith [hx.1,hx.2]
  have I {v : ℚ} (hv : 0≤v) (hv' : v≤1/2) : (v:ℝ) ∈ Set.Icc 0 2⁻¹ :=
    ⟨by exact_mod_cast hv, by simpa using (Rat.cast_le (K:=ℝ)).2 hv'⟩
  have ia := I A (min_le_left ..)
  have ib := I B (min_le_left ..)
  have iu : u ∈ Set.Icc 0 2⁻¹ := ⟨ia.1.trans H.1, H.2.trans ib.2⟩
  have m := binEntropy_strictMonoOn.monotoneOn
  rw [fold]
  have b₁ : b≤1 := (min_le_left ..).trans (by norm_num)
  refine ⟨(entLo_spec A ((min_le_left ..).trans (by norm_num))).trans (m ia iu H.1),
    (m iu ib H.2).trans ?_⟩
  simpa only [peakBand, binEntropy_unfold] using crossUp_spec B b₁ B b₁

def ep {R : Type*} (l r : R) (i : Bool) := if i then r else l

/-- The entropy inequality with constant lower and upper bounds on the coupled terms. -/
def gap {R : Type*} [Field R] (lo hi x y Hx Hy Hxy : R) :=
  2*(1-0.035)*0.61766^2*Hxy + 2*0.035*0.61766*(x+y)*lo -
    1.000001*0.61766*(y*Hx+x*Hy) - 0.035*x*y*hi

def flatBox (l r b t : ℚ) : Bool := decide (
  (0 < l ∧ l < r ∧ r ≤ 1 ∧ 0 < b ∧ b < t ∧ t ≤ 1) ∧ ∀ i j : Bool,
  let x := ep l r i
  let y := ep b t j
  0 ≤ gap (min (peakBand l r).1 (peakBand b t).1) ((peakBand l r).2+(peakBand b t).2)
    x y (crossUp x ((l+r)/2)) (crossUp y ((b+t)/2)) (entLo (x*y)))

noncomputable def blend (u : ℝ) (f : Bool → ℝ) := (1-u)*f false + u*f true

lemma blend_at {x l r : ℝ} (hx : x ∈ Set.Icc l r) :
    ∃ u ∈ Set.Icc (0:ℝ) 1, blend u (ep l r) = x := by
  rw [← segment_eq_Icc (hx.1.trans hx.2), segment_eq_image_lineMap] at hx
  simpa [AffineMap.lineMap_apply_ring, blend, ep] using hx

lemma ep_mem {l r : ℚ} (hl : 0 < l) (hlr : l < r) (hr : r ≤ 1) (i : Bool) :
    ep l r i ∈ (Set.Icc (0:ℚ) 1) := by cases i <;> simp [ep] <;> constructor <;> linarith

lemma blend_le {u : ℝ} (hu : u ∈ (Set.Icc (0:ℝ) 1)) {f g : Bool → ℝ} (h : ∀ i, f i ≤ g i) :
    blend u f ≤ blend u g :=
  add_le_add (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr hu.2)) (mul_le_mul_of_nonneg_left (h _) hu.1)

lemma blend_ent {u : ℝ} (hu : u ∈ (Set.Icc (0:ℝ) 1)) {s : Bool → ℝ} (hs : ∀ i, s i ∈ (Set.Icc (0:ℝ) 1)) :
    blend u (fun i => Real.binEntropy (s i)) ≤ Real.binEntropy (blend u s) := by
  simpa [blend,smul_eq_mul] using strictConcave_binEntropy.concaveOn.2 (hs false) (hs true)
    (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)

lemma blend_upper {s : Bool → ℚ} {u x : ℝ} (hu : u ∈ (Set.Icc (0:ℝ) 1)) (hx : x ∈ (Set.Icc (0:ℝ) 1))
    (hs : ∀ i, s i ∈ (Set.Icc (0:ℚ) 1)) (e : blend u (fun i => (s i:ℝ)) = x)
    {c : ℚ} (hc : 0<c) (hc' : c<1) :
    Real.binEntropy x ≤ blend u (fun i => (crossUp (s i) c:ℝ)) := by
  refine (entropy_tangent hx.1 hx.2 (by exact_mod_cast hc : (0:ℝ)<c) (by exact_mod_cast hc')).trans ?_
  refine le_trans ?_ (blend_le hu fun i => crossUp_spec (hs i).1 (hs i).2 hc.le hc'.le)
  rw [← e]; simp [blend]; ring_nf; rfl

lemma flatBox_sound {l r b t : ℚ} {x y : ℝ} (hc : flatBox l r b t = true)
    (hx : x ∈ Set.Icc (l:ℝ) r) (hy : y ∈ Set.Icc (b:ℝ) t) : pairBound x y := by
  obtain ⟨⟨hl,hlr,hr,hb,hbt,ht⟩,hc⟩ := of_decide_eq_true hc
  obtain ⟨u,hu,X⟩ := blend_at hx
  obtain ⟨v,hv,Y⟩ := blend_at hy
  let a := ep l r
  let b' := ep b t
  have ha (i) := ep_mem hl hlr hr i
  have hb' (i) := ep_mem hb hbt ht i
  have X' : blend u (fun i => (a i : ℝ)) = x := by simpa [a,blend,ep] using X
  have Y' : blend v (fun j => (b' j : ℝ)) = y := by simpa [b',blend,ep] using Y
  have x₀ : x ∈ (Set.Icc (0:ℝ) 1) := ⟨(by exact_mod_cast hl.le : (0:ℝ)≤l).trans hx.1, hx.2.trans (by exact_mod_cast hr)⟩
  have y₀ : y ∈ (Set.Icc (0:ℝ) 1) := ⟨(by exact_mod_cast hb.le : (0:ℝ)≤b).trans hy.1, hy.2.trans (by exact_mod_cast ht)⟩
  let f (i : Bool) := (crossUp (a i) ((l+r)/2) : ℝ)
  let g (j : Bool) := (crossUp (b' j) ((b+t)/2) : ℝ)
  let z (i j : Bool) := (entLo (a i*b' j) : ℝ)
  have A : Real.binEntropy x ≤ blend u f := blend_upper hu x₀ ha X' (by linarith) (by linarith)
  have B : Real.binEntropy y ≤ blend v g := blend_upper hv y₀ hb' Y' (by linarith) (by linarith)
  have J {p q : ℝ} (hp : p ∈ (Set.Icc (0:ℝ) 1)) (hq : q ∈ (Set.Icc (0:ℝ) 1)) : p*q ∈ (Set.Icc (0:ℝ) 1) :=
    ⟨mul_nonneg hp.1 hq.1, (mul_le_of_le_one_left hq.1 hp.2).trans hq.2⟩
  have ar i : (a i:ℝ) ∈ (Set.Icc (0:ℝ) 1) := ⟨by exact_mod_cast (ha i).1, by exact_mod_cast (ha i).2⟩
  have br j : (b' j:ℝ) ∈ (Set.Icc (0:ℝ) 1) := ⟨by exact_mod_cast (hb' j).1, by exact_mod_cast (hb' j).2⟩
  have C : blend u (fun i => blend v (z i)) ≤ Real.binEntropy (x*y) := by
    have inner i : blend v (z i) ≤ Real.binEntropy ((a i:ℝ)*y) := by
      have p j := J (ar i) (br j)
      refine (blend_le hv fun j => ?_).trans (blend_ent hv p) |>.trans_eq ?_
      · have Q : a i*b' j ∈ (Set.Icc (0:ℚ) 1) := ⟨by exact_mod_cast (p j).1, by exact_mod_cast (p j).2⟩
        simpa only [Rat.cast_mul] using entLo_spec Q.1 Q.2
      · rw [←Y']; congr 1; dsimp [blend]; ring
    refine ((blend_le hu inner).trans (blend_ent hu fun i => J (ar i) y₀)).trans_eq ?_
    rw [←X']; congr 1; dsimp [blend]; ring
  let lo := min (peakBand l r).1 (peakBand b t).1
  let hi := (peakBand l r).2 + (peakBand b t).2
  have D i j : 0 ≤ gap (lo:ℝ) hi (a i) (b' j) (f i) (g j) (z i j) := by
    simpa only [gap, Rat.cast_zero, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_one, Rat.cast_ofNat, Rat.cast_ofScientific, hi, lo, f, g, z, a, b'] using
      (Rat.cast_le (K := ℝ)).2 (hc i j)
  have E : 0 ≤ gap (lo:ℝ) hi x y (blend u f) (blend v g) (blend u fun i => blend v (z i)) := by
    have d := blend_le hu fun i => blend_le hv (D i)
    rw [← X', ← Y']
    dsimp [blend,gap] at d ⊢
    linarith only [d]
  have P := peakBand_spec hl hlr hr hx
  have Q := peakBand_spec hb hbt ht hy
  have lo' : (lo : ℝ) ≤ min (peak x) (peak y) := by simpa [lo] using min_le_min P.1 Q.1
  have hi' : peak x + peak y ≤ (hi : ℝ) := by simpa [hi] using add_le_add P.2 Q.2
  unfold gap at E
  unfold pairBound
  linarith only [E, C, mul_le_mul_of_nonneg_left A y₀.1, mul_le_mul_of_nonneg_left B x₀.1,
    mul_le_mul_of_nonneg_left lo' (add_nonneg x₀.1 y₀.1), mul_le_mul_of_nonneg_left hi' (mul_nonneg x₀.1 y₀.1)]

noncomputable def Tile (l r b t : ℚ) := ∀ {x y : ℝ}, x ∈ Set.Icc (l:ℝ) r → y ∈ Set.Icc (b:ℝ) t →
  x ≤ y → pairBound x y

lemma tile_cert {l r b t : ℚ}
    (h : (decide (t < l ∨ (1-1/2^20 ≤ l ∧ r ≤ 1 ∧ 1-1/2^20 ≤ b ∧ t ≤ 1)) || flatBox l r b t) = true) :
    Tile l r b t := by
  intro x y X Y hxy
  simp only [Bool.or_eq_true] at h
  rcases h with e | e
  · rcases of_decide_eq_true e with e | ⟨a,r',c,t'⟩
    · exact False.elim (((Rat.cast_lt (K:=ℝ)).mpr e).not_ge (X.1.trans (hxy.trans Y.2)))
    · exact pair_corner ⟨(by simpa using (Rat.cast_le (K:=ℝ)).2 a : (1-1/2^20:ℝ)≤l).trans X.1,X.2.trans (by exact_mod_cast r')⟩
        ⟨(by simpa using (Rat.cast_le (K:=ℝ)).2 c : (1-1/2^20:ℝ)≤b).trans Y.1,Y.2.trans (by exact_mod_cast t')⟩
  · exact flatBox_sound e X Y

lemma quarter {l r b t : ℚ}
    (ll : Tile l ((l+r)/2) b ((b+t)/2)) (lr : Tile l ((l+r)/2) ((b+t)/2) t)
    (rl : Tile ((l+r)/2) r b ((b+t)/2)) (rr : Tile ((l+r)/2) r ((b+t)/2) t) : Tile l r b t := by
  intro x y X Y
  rcases le_total x (((l+r)/2:ℚ):ℝ) with h|h <;> rcases le_total y (((b+t)/2:ℚ):ℝ) with k|k
  · exact ll ⟨X.1,h⟩ ⟨Y.1,k⟩
  · exact lr ⟨X.1,h⟩ ⟨k,Y.2⟩
  · exact rl ⟨h,X.2⟩ ⟨Y.1,k⟩
  · exact rr ⟨h,X.2⟩ ⟨k,Y.2⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
lemma tiling : Tile (1/256) 1 (1/256) 1 := by
  -- Bisect both axes. The exact corner tests close every branch within 22 subdivisions.
  iterate 23
    all_goals first | exact tile_cert (by decide +kernel) | apply quarter

lemma pair_swap {x y : ℝ} (h : pairBound x y) : pairBound y x := by
  simpa only [pairBound, mul_comm, mul_left_comm, mul_assoc, add_comm, min_comm] using h

theorem pair_all (x : ℝ) (hx : x ∈ (Set.Icc (0:ℝ) 1)) (y : ℝ) (hy : y ∈ (Set.Icc (0:ℝ) 1)) : pairBound x y := by
  wlog h : x ≤ y generalizing x y
  · exact pair_swap (this y hy x hx (le_of_not_ge h))
  by_cases k : x ≤ 1/256
  · exact pair_small hx hy k
  apply tiling (x:=x) (y:=y) _ _ h <;> push_cast <;> constructor <;> linarith [hx.2,hy.2]

theorem prove_claim_21 : claim_21 := by
  apply uniformResult
  intro D hd hn
  exact family_of_pair pair_all (neqEmptyFam hn) hd

theorem prove_claim_22 : claim_22 := questionFromEstimate prove_claim_21

end Audit.A2974

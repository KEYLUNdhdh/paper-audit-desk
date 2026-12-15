import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4034

open Finset
open scoped BigOperators

open scoped Classical

def wordP (n : ℕ) (w : ℕ → ℕ) : Prop :=
  (∀ i, w i ≤ n) ∧ (∀ i, w i ≠ 0 ↔ 1 ≤ i ∧ i ≤ n) ∧
    ∀ i k, w i = w k → w i ≠ 0 → i = k

def insP (n j : ℕ) (w : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < j then w i else if i = j then n + 1 else w (i - 1)

def delP (j : ℕ) (w : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < j then w i else w (i + 1)

noncomputable def permsP : ℕ → Finset (ℕ → ℕ)
  | 0 => {0}
  | n+1 => ((Icc 1 (n+1)) ×ˢ permsP n).image (fun p => insP n p.1 p.2)

lemma del_insP (n j : ℕ) (w : ℕ → ℕ) : delP j (insP n j w) = w := by
  funext i
  unfold delP insP
  split_ifs <;> first | rfl | omega

lemma ins_delP {n j : ℕ} {w : ℕ → ℕ} (h : w j = n+1) :
    insP n j (delP j w) = w := by
  funext i
  unfold insP delP
  split_ifs <;> first | rfl | omega | (subst i; exact h.symm) | (congr 1; omega)

lemma ins_atP (n j : ℕ) (w : ℕ → ℕ) : insP n j w j = n+1 := by simp [insP]

lemma ins_wordP {n j : ℕ} {w : ℕ → ℕ} (hw : wordP n w)
    (hj : 1 ≤ j) (hjn : j ≤ n+1) : wordP (n+1) (insP n j w) := by
  obtain ⟨b,r,e⟩ := hw
  refine ⟨fun i => ?_, fun i => ?_, fun i k h hi => ?_⟩
  · have bi := b i
    have bj := b (i-1)
    unfold insP
    split_ifs <;> omega
  · have := r i
    have := r (i-1)
    unfold insP
    split_ifs <;> omega
  · have bi := b i
    have bk := b k
    have bi' := b (i-1)
    have bk' := b (k-1)
    unfold insP at h hi
    split_ifs at h hi <;> first | omega | (have := e _ _ h hi; omega)

lemma del_wordP {n j : ℕ} {w : ℕ → ℕ} (hw : wordP (n+1) w) (hj : w j = n+1) :
    wordP n (delP j w) := by
  obtain ⟨b,r,e⟩ := hw
  have jv := (r j).mp (by omega)
  refine ⟨fun i => ?_, fun i => ?_, fun i k h hi => ?_⟩
  · have b' (x : ℕ) (hx : x ≠ j) : w x ≤ n := by
      have := b x
      by_contra! h
      exact hx (e x j (by omega) (by omega))
    unfold delP
    split <;> apply b' <;> omega
  · have ri := r i
    have ri' := r (i+1)
    unfold delP
    split <;> omega
  · unfold delP at h hi
    split_ifs at h hi <;> have := e _ _ h hi <;> omega

lemma range_wordP {n : ℕ} {w : ℕ → ℕ} (hw : wordP n w) :
    (Icc 1 n).image w = Icc 1 n := by
  have inj : Set.InjOn w (↑(Icc 1 n) : Set ℕ) := by
    intro i hi k _ h
    exact hw.2.2 _ _ h ((hw.2.1 i).mpr (mem_Icc.mp hi))
  apply eq_of_subset_of_card_le _ (by rw [card_image_of_injOn inj])
  intro v hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  exact mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr ((hw.2.1 i).mpr (mem_Icc.mp hi)), hw.1 i⟩

lemma mem_permsP {n : ℕ} {w : ℕ → ℕ} : w ∈ permsP n ↔ wordP n w := by
  induction n generalizing w with
  | zero =>
    rw [permsP,mem_singleton]
    constructor
    · rintro rfl
      simp [wordP]; omega
    · intro hw
      exact funext (fun i => Nat.eq_zero_of_le_zero (hw.1 i))
  | succ n ih =>
    rw [permsP]
    constructor
    · intro hw
      obtain ⟨⟨j,a⟩,h,rfl⟩ := mem_image.mp hw
      have hj := mem_Icc.mp (mem_product.mp h).1
      exact ins_wordP (ih.mp (mem_product.mp h).2) hj.1 hj.2
    · intro hw
      have hr : n+1 ∈ (Icc 1 (n+1)).image w := by rw [range_wordP hw]; simp
      obtain ⟨j,hj,e⟩ := mem_image.mp hr
      exact mem_image.mpr ⟨(j,delP j w),mem_product.mpr ⟨hj,ih.mpr (del_wordP hw e)⟩,ins_delP e⟩

lemma ins_uniqueP {n j k : ℕ} {w v : ℕ → ℕ} (hw : wordP n w) (hj : 1 ≤ j)
    (hjn : j ≤ n+1) (e : insP n j w = insP n k v) : j = k ∧ w = v := by
  have he : j = k := (ins_wordP hw hj hjn).2.2 _ _
    (by rw [ins_atP,e,ins_atP]) (by rw [ins_atP]; omega)
  subst k
  exact ⟨rfl,by simpa only [del_insP] using congrArg (delP j) e⟩

def peakP (n : ℕ) (w : ℕ → ℕ) (i : ℕ) : Prop :=
  2 ≤ i ∧ i < n ∧ w (i-1) < w i ∧ w (i+1) < w i

def peaksP (n : ℕ) (w : ℕ → ℕ) : Finset ℕ :=
  (Icc 2 n).filter (fun i => decide (2 ≤ i ∧ i < n ∧ w (i-1) < w i ∧ w (i+1) < w i))

lemma mem_peaksP {n : ℕ} {w : ℕ → ℕ} {i : ℕ} :
    i ∈ peaksP n w ↔ peakP n w i := by simp [peaksP,peakP]; omega

noncomputable def familyP (n : ℕ) (S : Finset ℕ) : Finset (ℕ → ℕ) :=
  (permsP n).filter (fun w => peaksP n w = S)

noncomputable def numP (n : ℕ) (S : Finset ℕ) := (familyP n S).card

def admP (n : ℕ) (S : Finset ℕ) : Prop := (familyP n S).Nonempty

lemma mem_familyP {n : ℕ} {w : ℕ → ℕ} {S : Finset ℕ} :
    w ∈ familyP n S ↔ wordP n w ∧ peaksP n w = S := by simp [familyP,mem_permsP]

def goodP (S : Finset ℕ) : Prop :=
  (∀ i ∈ S, 2 ≤ i) ∧ ∀ i ∈ S, i+1 ∉ S

def topP (S : Finset ℕ) : ℕ := S.sup id

lemma le_topP {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) : i ≤ topP S := le_sup (f := id) hi

lemma top_memP {S : Finset ℕ} (hs : S.Nonempty) : topP S ∈ S := by
  obtain ⟨i,hi,e⟩ := exists_mem_eq_sup S hs id
  unfold topP
  rw [e]
  exact hi

lemma peaks_goodP (n : ℕ) (w : ℕ → ℕ) : goodP (peaksP n w) := by
  refine ⟨fun i hi => (mem_peaksP.mp hi).1, fun i hi h => ?_⟩
  have hl := (mem_peaksP.mp h).2.2.1
  have hr := (mem_peaksP.mp hi).2.2.2
  simp only [Nat.add_sub_cancel] at hl
  omega

lemma adm_goodP {n : ℕ} {S : Finset ℕ} (h : admP n S) :
    goodP S ∧ ∀ i ∈ S, i < n := by
  obtain ⟨w,hw⟩ := h
  rw [← (mem_familyP.mp hw).2]
  exact ⟨peaks_goodP n w,fun i hi => (mem_peaksP.mp hi).2.1⟩

def lowerP (t i : ℕ) := if t ≤ i then i - 1 else i
def shiftP (S : Finset ℕ) (t : ℕ) := S.image (lowerP t)
def hatP (S : Finset ℕ) (t : ℕ) := shiftP (S.erase t) t

lemma mem_hatP {S : Finset ℕ} {t i : ℕ} :
    i ∈ hatP S t ↔ (i < t ∧ i ∈ S) ∨ (t ≤ i ∧ i+1 ∈ S) := by
  unfold hatP shiftP
  rw [mem_image]
  constructor
  · rintro ⟨x,hx,e⟩
    obtain ⟨ne,hx⟩ := mem_erase.mp hx
    unfold lowerP at e
    split at e
    · exact Or.inr ⟨by omega, by rwa [show i+1 = x by omega]⟩
    · exact Or.inl ⟨by omega, by rwa [← e]⟩
  · rintro (⟨h,hi⟩ | ⟨h,hi⟩)
    · exact ⟨i,mem_erase.mpr ⟨by omega,hi⟩,by simp [lowerP,not_le.mpr h]⟩
    · refine ⟨i+1,mem_erase.mpr ⟨by omega,hi⟩,?_⟩
      simp [lowerP,show t ≤ i+1 by omega]

lemma gap_eqP {S : Finset ℕ} {u v : ℕ} (h : ∀ i ∈ S, u ≤ i ↔ v ≤ i) :
    shiftP S u = shiftP S v := by
  apply image_congr
  intro i hi
  simp only [lowerP,h i hi]

lemma shift_eqP {S : Finset ℕ} {v : ℕ} (h : ∀ i ∈ S, i < v) :
    shiftP S v = S := by
  conv => rhs; rw [← image_id (s := S)]
  apply image_congr
  intro i hi
  simp [lowerP,not_le.mpr (h i hi)]

lemma shifts_hatP {S : Finset ℕ} {t : ℕ} (ht : t ∈ S) :
    shiftP S t = insert (t-1) (hatP S t) ∧
    shiftP S (t+1) = insert t (hatP S t) := by
  have e (k : ℕ) : shiftP S k = insert (lowerP k t) (shiftP (S.erase t) k) := by
    unfold shiftP
    rw [← image_insert,insert_erase ht]
  have hev : shiftP (S.erase t) (t+1) = hatP S t := by
    apply gap_eqP
    intro i hi
    have := (mem_erase.mp hi).1
    omega
  refine ⟨?_,?_⟩
  · rw [e t]; simp [hatP,lowerP]
  · rw [e (t+1),hev]; simp [lowerP]

lemma hat_gapP {S : Finset ℕ} {t : ℕ} (g : goodP S) (ht : t ∈ S) :
    t-1 ∉ hatP S t ∧ t ∉ hatP S t := by
  have ht2 := g.1 _ ht
  simp only [mem_hatP,show t-1 < t by omega,show ¬ t ≤ t-1 by omega,true_and,false_and,
    or_false,lt_self_iff_false,le_refl,false_or]
  exact ⟨fun h => g.2 _ h (by rwa [show t-1+1 = t by omega]), g.2 t ht⟩

lemma shift_injP {S : Finset ℕ} (g : goodP S) (t : ℕ) :
    Set.InjOn (lowerP t) (↑S : Set ℕ) := by
  intro i hi k hk e
  have ai := g.1 _ hi
  have ak := g.1 _ hk
  have hi' : i+1 ≠ k := fun h => g.2 i hi (h.symm ▸ hk)
  have hk' : k+1 ≠ i := fun h => g.2 k hk (h.symm ▸ hi)
  unfold lowerP at e
  split_ifs at e <;> omega

lemma card_shP {S : Finset ℕ} {t : ℕ} (g : goodP S) (ht : t ∈ S) :
    (shiftP S t).card = S.card ∧ (hatP S t).card = S.card-1 := by
  have he : goodP (S.erase t) :=
    ⟨fun _ h => g.1 _ (mem_of_mem_erase h), fun _ h h' =>
      g.2 _ (mem_of_mem_erase h) (mem_of_mem_erase h')⟩
  exact ⟨card_image_of_injOn (shift_injP g t),
    (card_image_of_injOn (shift_injP he t)).trans (card_erase_of_mem ht)⟩

lemma good_hatP {S : Finset ℕ} {t : ℕ} (g : goodP S) (ht : t ∈ S) :
    goodP (hatP S t) := by
  have ht2 := g.1 _ ht
  constructor
  · intro i h
    rcases mem_hatP.mp h with ⟨_,hi⟩|⟨h,_⟩
    · exact g.1 _ hi
    · omega
  · intro i hi hi'
    rcases mem_hatP.mp hi with ⟨h,hi⟩|⟨h,hi⟩ <;>
      rcases mem_hatP.mp hi' with ⟨k,hi'⟩|⟨k,hi'⟩
    · exact g.2 _ hi hi'
    · exact g.2 _ hi (by rwa [show i+1 = t by omega])
    · omega
    · exact g.2 _ hi hi'

lemma top_shP {S : Finset ℕ} {t : ℕ} (g : goodP S) (ht : t ∈ S) :
    topP (shiftP S t) = topP S - 1 := by
  have hm := top_memP ⟨t,ht⟩
  have ht2 := g.1 _ ht
  have htm := le_topP ht
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    have := le_topP hx
    simp only [id_eq,lowerP]
    split <;> omega
  · apply le_topP
    exact mem_image.mpr ⟨topP S,hm,by simp [lowerP,htm]⟩

lemma top_hatP {S : Finset ℕ} {t : ℕ} (g : goodP S) (ht : t ∈ S) :
    topP (hatP S t) < topP S := by
  have h := g.1 _ ht
  have tm := le_topP ht
  have hs := top_shP g ht
  rw [(shifts_hatP ht).1] at hs
  simp only [topP,sup_insert,id_eq] at hs
  change max (t-1) (topP (hatP S t)) = topP S-1 at hs
  omega

lemma top_hat_otherP {S : Finset ℕ} {t : ℕ} (g : goodP S) (ht : t ∈ S)
    (hne : t ≠ topP S) : topP (hatP S t) = topP S - 1 := by
  have h := g.1 _ ht
  have tm := le_topP ht
  have hs := top_shP g ht
  rw [(shifts_hatP ht).1] at hs
  simp only [topP,sup_insert,id_eq] at hs
  change max (t-1) (topP (hatP S t)) = topP S-1 at hs
  omega

lemma top_cardP {S : Finset ℕ} (g : goodP S) (h : S.Nonempty) : S.card < topP S := by
  have h2 := g.1 _ (top_memP h)
  have hsub : S ⊆ Icc 2 (topP S) := fun i hi => mem_Icc.mpr ⟨g.1 _ hi,le_topP hi⟩
  have hh := card_le_card hsub
  rw [Nat.card_Icc] at hh
  omega

lemma peak_leftP {n j i : ℕ} {w : ℕ → ℕ} (hjn : j ≤ n+1) (hi : i+1 < j) :
    i ∈ peaksP (n+1) (insP n j w) ↔ i ∈ peaksP n w := by
  simp only [mem_peaksP,peakP,insP,ite_eq_left (show i < j by omega),ite_eq_left hi,
    ite_eq_left (show i-1 < j by omega)]
  omega

lemma peak_rightP {n j i : ℕ} {w : ℕ → ℕ} (hj : 1 ≤ j) (hi : j < i) :
    i+1 ∈ peaksP (n+1) (insP n j w) ↔ i ∈ peaksP n w := by
  have e (k : ℕ) (h : j < k) : insP n j w k = w (k-1) := by
    simp [insP,not_lt.mpr h.le,h.ne']
  simp only [mem_peaksP,peakP,Nat.add_sub_cancel,e i hi,e (i+1) (by omega),
    e (i+1+1) (by omega)]
  omega

lemma peak_middleP {n j : ℕ} {w : ℕ → ℕ} (hw : wordP n w) :
    j ∈ peaksP (n+1) (insP n j w) ↔ 2 ≤ j ∧ j ≤ n := by
  have l : insP n j w (j-1) ≤ n ∨ j = 0 := by
    have := hw.1 (j-1)
    by_cases he : j = 0
    · exact .inr he
    · simp [insP,show j-1 < j by omega,this]
  have r : insP n j w (j+1) ≤ n := by simpa [insP] using hw.1 j
  rw [mem_peaksP,peakP,ins_atP]
  omega

lemma tailP {n : ℕ} {w : ℕ → ℕ} (hw : wordP n w) :
    peaksP (n+1) (insP n (n+1) w) = peaksP n w := by
  ext i
  by_cases hi : i+1 < n+1
  · exact peak_leftP le_rfl hi
  have := hw.1 n
  have hb : insP n (n+1) w n = w n := by simp [insP]
  simp only [mem_peaksP,peakP]
  constructor
  · intro h
    have he : i = n := by omega
    subst i
    rw [ins_atP,hb] at h
    omega
  · omega

lemma headP {n : ℕ} {w : ℕ → ℕ} (hw : wordP n w) {S : Finset ℕ} (g : goodP S) :
    peaksP (n+1) (insP n 1 w) = S ↔ peaksP n w = shiftP S 1 := by
  have hsh : shiftP S 1 = hatP S 1 := by
    have hn : 1 ∉ S := fun h => by have := g.1 _ h; omega
    rw [hatP,erase_eq_of_notMem hn]
  rw [hsh]
  have e1 : 1 ∉ peaksP (n+1) (insP n 1 w) := by simp [mem_peaksP,peakP]
  have e2 : 2 ∉ peaksP (n+1) (insP n 1 w) := by
    have := hw.1 1
    simp [mem_peaksP,peakP,insP]
    omega
  constructor
  · intro e
    ext i
    rw [mem_hatP,← e]
    by_cases hi : 1 < i
    · rw [peak_rightP le_rfl hi]; simp [hi.le,not_lt.mpr hi.le]
    interval_cases i <;> simp [mem_peaksP,peakP] at *
    omega
  · intro e
    ext i
    by_cases hi : 2 ≤ i
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      have hk : 1 ≤ k := by omega
      have hh := Finset.ext_iff.mp e k
      rw [mem_hatP] at hh
      simp only [hk,not_lt.mpr hk,false_and,false_or,true_and] at hh
      by_cases hg : 1 < k
      · exact (peak_rightP le_rfl hg).trans hh
      have : k = 1 := by omega
      subst k
      simpa [e2] using (hh.symm.trans (by simp [mem_peaksP,peakP] : (1 ∈ peaksP n w) ↔ False)).symm
    · exact iff_of_false (fun h => hi (mem_peaksP.mp h).1) (fun h => hi (g.1 _ h))

def farP (T S : Finset ℕ) (j : ℕ) : Prop :=
  (∀ i, i+1 < j → (i ∈ T ↔ i ∈ S)) ∧
  (∀ i, j < i → (i ∈ T ↔ i+1 ∈ S))

lemma ins_peakP {n j : ℕ} {w : ℕ → ℕ} (hw : wordP n w)
    {S : Finset ℕ} (g : goodP S) (hj : 2 ≤ j) (hjn : j ≤ n) :
    peaksP (n+1) (insP n j w) = S ↔ j ∈ S ∧ farP (peaksP n w) S j := by
  have hm := (peak_middleP hw (j := j)).mpr ⟨hj,hjn⟩
  constructor
  · intro e
    rw [← e]
    exact ⟨hm,fun _ hi => (peak_leftP (by omega) hi).symm,
      fun _ hi => (peak_rightP (by omega) hi).symm⟩
  · rintro ⟨hs,l,r⟩
    have gh := peaks_goodP (n+1) (insP n j w)
    ext i
    by_cases hi : i+1 < j
    · exact (peak_leftP (by omega) hi).trans (l i hi)
    by_cases hi' : i = j
    · subst i; exact iff_of_true hm hs
    by_cases he : i+1 = j
    · subst j
      exact iff_of_false (fun h => gh.2 i h hm) (fun h => g.2 i h hs)
    by_cases hf : i = j+1
    · subst i
      exact iff_of_false (gh.2 _ hm) (g.2 _ hs)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact (peak_rightP (by omega) (show j < k by omega)).trans (r _ (by omega))

lemma far_casesP {S T : Finset ℕ} {j : ℕ} (g : goodP S) (gt : goodP T) (hj : j ∈ S) :
    farP T S j ↔ T = shiftP S j ∨ T = shiftP S (j+1) ∨ T = hatP S j := by
  obtain ⟨a,b⟩ := shifts_hatP hj
  rw [a,b]
  have hj2 := g.1 j hj
  have he : j-1+1 = j := by omega
  have eh : farP (hatP S j) S j := by
    refine ⟨fun i hi => ?_,fun i hi => ?_⟩
    · rw [mem_hatP]; simp [show i < j by omega,show ¬ j ≤ i by omega]
    · rw [mem_hatP]; simp [hi.le,not_lt.mpr hi.le]
  constructor
  · intro f
    have eq : T = (if j-1 ∈ T then insert (j-1) (hatP S j) else
        if j ∈ T then insert j (hatP S j) else hatP S j) := by
      obtain ⟨l,r⟩ := hat_gapP g hj
      ext i
      by_cases hi : i = j-1
      · subst i
        have ne : j-1 ≠ j := by omega
        split_ifs <;> simp_all only [mem_insert,or_false,or_self,eq_self]
      by_cases hi' : i = j
      · subst i
        have c : j-1 ∈ T → j ∉ T := fun h h' => gt.2 _ h (he.symm ▸ h')
        have ne : j ≠ j-1 := by omega
        split_ifs <;> simp_all only [mem_insert,or_false,or_self,eq_self]
      have eq : i ∈ T ↔ i ∈ hatP S j := by
        rcases (by omega : i+1 < j ∨ j < i) with h|h
        · exact (f.1 i h).trans (eh.1 i h).symm
        · exact (f.2 i h).trans (eh.2 i h).symm
      split_ifs <;> simp [hi,hi',eq]
    split_ifs at eq <;> tauto
  · have h (k : ℕ) (hk : k = j-1 ∨ k = j) : farP (insert k (hatP S j)) S j := by
      refine ⟨fun i hi => ?_,fun i hi => ?_⟩
      · simp [show i ≠ k by omega,eh.1 i hi]
      · simp [show i ≠ k by omega,eh.2 i hi]
    rintro (rfl|rfl|rfl)
    · exact h _ (.inl rfl)
    · exact h _ (.inr rfl)
    · exact eh

lemma differP {S : Finset ℕ} {j : ℕ} (g : goodP S) (hj : j ∈ S) :
    shiftP S j ≠ shiftP S (j+1) ∧ shiftP S j ≠ hatP S j ∧ shiftP S (j+1) ≠ hatP S j := by
  obtain ⟨l,r⟩ := hat_gapP g hj
  have h2 := g.1 j hj
  rw [(shifts_hatP hj).1,(shifts_hatP hj).2]
  refine ⟨fun h => ?_,fun h => l (h ▸ mem_insert_self _ _),fun h => r (h ▸ mem_insert_self _ _)⟩
  have hh : j ∈ insert (j-1) (hatP S j) := by rw [h]; simp
  simp [r,show j ≠ j-1 by omega] at hh

lemma ins_iffP {n j : ℕ} {w : ℕ → ℕ} {S : Finset ℕ}
    (hw : wordP n w) (g : goodP S) (hj : j ∈ S) (hjn : j ≤ n) :
    peaksP (n+1) (insP n j w) = S ↔
    peaksP n w = shiftP S j ∨ peaksP n w = shiftP S (j+1) ∨ peaksP n w = hatP S j := by
  rw [ins_peakP hw g (g.1 j hj) hjn,far_casesP g (peaks_goodP n w) hj,and_iff_right hj]

lemma adm_emptyP (n : ℕ) : admP n ∅ := by
  induction n with
  | zero =>
    exact ⟨0,by simp [familyP,permsP,peaksP]⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨b,e⟩ := mem_familyP.mp hw
    exact ⟨_,mem_familyP.mpr ⟨ins_wordP b (Nat.succ_pos _) le_rfl,(tailP b).trans e⟩⟩

lemma admissibilityP {n : ℕ} {S : Finset ℕ} :
    admP n S ↔ goodP S ∧ ∀ i ∈ S, i < n := by
  refine ⟨adm_goodP, ?_⟩
  induction n generalizing S with
  | zero =>
    rintro ⟨_,b⟩
    have e : S = ∅ := eq_empty_of_forall_notMem (fun i hi => Nat.not_lt_zero _ (b i hi))
    rw [e]
    exact adm_emptyP 0
  | succ n ih =>
    rintro ⟨g,b⟩
    rcases S.eq_empty_or_nonempty with rfl|⟨j,hj⟩
    · exact adm_emptyP _
    have hjn := b j hj
    have bd : ∀ i ∈ hatP S j, i < n := by
      intro i hi
      have hi' := le_topP hi
      have lt := top_hatP g hj
      have := b _ (top_memP ⟨j,hj⟩)
      omega
    obtain ⟨w,hw⟩ := ih ⟨good_hatP g hj,bd⟩
    obtain ⟨bw,e⟩ := mem_familyP.mp hw
    exact ⟨_,mem_familyP.mpr ⟨ins_wordP bw (by have := g.1 _ hj; omega) hjn.le,
      (ins_iffP bw g hj (by omega)).mpr (.inr (.inr e))⟩⟩

lemma adm_topP {n : ℕ} {S : Finset ℕ} (h : S.Nonempty) :
    admP n S ↔ goodP S ∧ topP S < n := by
  rw [admissibilityP]
  exact and_congr_right (fun _ => ⟨fun b => b _ (top_memP h),
    fun b _ hi => (le_topP hi).trans_lt b⟩)

def claim_1 : Prop := ∀ (n k : ℕ) (S : Finset ℕ), admP n S → n ≤ k → admP k S

theorem prove_claim_1 : claim_1 := by
  intro n k S a h
  exact admissibilityP.mpr ⟨(adm_goodP a).1,fun i hi => ((adm_goodP a).2 i hi).trans_le h⟩

def claim_2 : Prop := ∀ (n : ℕ) (S : Finset ℕ), admP (n+1) S → ∀ i ∈ S, admP n (hatP S i)

theorem prove_claim_2 : claim_2 := by
  intro n S a i hi
  obtain ⟨g,h⟩ := adm_goodP a
  refine admissibilityP.mpr ⟨good_hatP g hi,fun k hk => ?_⟩
  have := h _ (top_memP ⟨i,hi⟩)
  have l := le_topP hk
  have lt := top_hatP g hi
  omega

def claim_3 : Prop := ∀ (n : ℕ) (S : Finset ℕ), admP (n+1) S →
  ∀ i ∈ S, i+2 ∈ S →
    i ∈ shiftP S (i+2) ∧ i+1 ∈ shiftP S (i+2) ∧ ¬ admP n (shiftP S (i+2))

theorem prove_claim_3 : claim_3 := by
  intro n S _ i hi hj
  have a : i ∈ shiftP S (i+2) := mem_image.mpr ⟨i,hi, by simp [lowerP]⟩
  have b : i+1 ∈ shiftP S (i+2) := mem_image.mpr ⟨i+2,hj,by simp [lowerP]⟩
  exact ⟨a,b,fun h => (adm_goodP h).1.2 _ a b⟩

def claim_4 : Prop := ∀ (n : ℕ) (S : Finset ℕ), admP (n+1) S →
  ∀ t ∈ S, (shiftP S t).card = S.card ∧ (hatP S t).card = S.card-1

theorem prove_claim_4 : claim_4 := by
  intro n S a _ ht
  exact card_shP (adm_goodP a).1 ht

def claim_5 : Prop :=
  let S : Finset ℕ := {3,5,8}
  admP 9 S ∧ shiftP S 3 = {2,4,7} ∧ shiftP S 5 = {3,4,7} ∧ shiftP S 8 = {3,5,7} ∧
  hatP S 3 = {4,7} ∧ hatP S 5 = {3,7} ∧ hatP S 8 = {3,5} ∧
  admP 8 (shiftP S 3) ∧ ¬ admP 8 (shiftP S 5) ∧ admP 8 (shiftP S 8) ∧
  admP 8 (hatP S 3) ∧ admP 8 (hatP S 5) ∧ admP 8 (hatP S 8)

theorem prove_claim_5 : claim_5 := by
  simp only [claim_5,admissibilityP,goodP]
  decide +kernel

def claim_6 : Prop := ∀ (q : ℕ) (S : Finset ℕ) (w : ℕ → ℕ),
    w ∈ familyP q S → insP q (q+1) w ∈ familyP (q+1) S

theorem prove_claim_6 : claim_6 := by
  intro q S w h
  obtain ⟨b,e⟩ := mem_familyP.mp h
  exact mem_familyP.mpr ⟨ins_wordP b (Nat.succ_pos _) le_rfl,(tailP b).trans e⟩

lemma insideP {q : ℕ} {S : Finset ℕ} {j : ℕ} {w : ℕ → ℕ}
    (g : goodP S) (b : topP S ≤ q) (hj : j ∈ S)
    (h : w ∈ familyP q (shiftP S j) ∨ w ∈ familyP q (shiftP S (j+1)) ∨
          w ∈ familyP q (hatP S j)) :
    insP q j w ∈ familyP (q+1) S := by
  have h2 := g.1 j hj
  have hn := (le_topP hj).trans b
  simp only [mem_familyP,← and_or_left] at h
  exact mem_familyP.mpr ⟨ins_wordP h.1 (by omega) (by omega),(ins_iffP h.1 g hj hn).mpr h.2⟩

def claim_7 : Prop := ∀ (q : ℕ) (S : Finset ℕ) (w : ℕ → ℕ), S.Nonempty →
    w ∈ familyP q S → insP q (topP S) w ∈ familyP (q+1) S

theorem prove_claim_7 : claim_7 := by
  intro q S w s h
  obtain ⟨g,b⟩ := (adm_topP s).mp ⟨w,h⟩
  apply insideP g b.le (top_memP s)
  have e := shift_eqP (S := S) (v := topP S + 1) (fun _ hi => Nat.lt_succ_of_le (le_topP hi))
  exact .inr (.inl (by rwa [e]))

def claim_8 : Prop := ∀ (q : ℕ) (S : Finset ℕ), admP (q+1) S → ∀ i ∈ S,
    ∀ w ∈ familyP q (shiftP S i), insP q i w ∈ familyP (q+1) S

theorem prove_claim_8 : claim_8 := by
  intro q S a i hi w hw
  obtain ⟨g,b⟩ := (adm_topP ⟨i,hi⟩).mp a
  exact insideP g (by omega) hi (.inl hw)

def prevP (S : Finset ℕ) (j i : ℕ) : Prop :=
  j ∈ S ∧ i ∈ S ∧ j < i ∧ ∀ k ∈ S, j < k → i ≤ k

def claim_9 : Prop := ∀ (q : ℕ) (S : Finset ℕ), admP (q+1) S →
    ∀ j i, prevP S j i → ∀ w ∈ familyP q (shiftP S i),
      j ∈ peaksP q w ∧ insP q j w ∈ familyP (q+1) S

theorem prove_claim_9 : claim_9 := by
  rintro q S a j i ⟨hj,hi,l,h⟩ w hw
  obtain ⟨g,b⟩ := (adm_topP ⟨i,hi⟩).mp a
  have e : shiftP S (j+1) = shiftP S i :=
    gap_eqP (fun k hk => ⟨h k hk,fun _ => by omega⟩)
  constructor
  · rw [(mem_familyP.mp hw).2]
    exact mem_image.mpr ⟨j,hj, by simp [lowerP,not_le.mpr l]⟩
  · exact insideP g (by omega) hj (.inr (.inl (by rwa [e])))

def claim_10 : Prop := ∀ (q : ℕ) (S : Finset ℕ), admP (q+1) S →
    ∀ i ∈ S, (∀ j ∈ S, i ≤ j) → shiftP S i = S.image (fun k => k-1) ∧
      ∀ w ∈ familyP q (shiftP S i), insP q 1 w ∈ familyP (q+1) S

theorem prove_claim_10 : claim_10 := by
  intro q S a i hi h
  have g := (adm_goodP a).1
  refine ⟨image_congr (fun k hk => by simp [lowerP,h k hk]),?_⟩
  intro w hw
  obtain ⟨b,e⟩ := mem_familyP.mp hw
  have ee : shiftP S i = shiftP S 1 := gap_eqP (fun k hk => iff_of_true (h k hk)
    (by have := g.1 k hk; omega))
  exact mem_familyP.mpr ⟨ins_wordP b le_rfl (by omega),(headP b g).mpr (e.trans ee)⟩

def claim_11 : Prop := ∀ (q : ℕ) (S : Finset ℕ), admP (q+1) S → ∀ i ∈ S,
    ∀ w ∈ familyP q (hatP S i), i ∉ peaksP q w ∧ insP q i w ∈ familyP (q+1) S

theorem prove_claim_11 : claim_11 := by
  intro q S a i hi w hw
  obtain ⟨g,b⟩ := (adm_topP ⟨i,hi⟩).mp a
  exact ⟨by rw [(mem_familyP.mp hw).2]; exact (hat_gapP g hi).2,
    insideP g (by omega) hi (.inr (.inr hw))⟩

def choicesP (q : ℕ) (S : Finset ℕ) (j : ℕ) (w : ℕ → ℕ) : Prop :=
  (j = 1 ∧ w ∈ familyP q (shiftP S 1)) ∨
  (j = q+1 ∧ w ∈ familyP q S) ∨
  (j ∈ S ∧ (w ∈ familyP q (shiftP S j) ∨ w ∈ familyP q (shiftP S (j+1)) ∨
    w ∈ familyP q (hatP S j)))

lemma classifyP {q j : ℕ} {S : Finset ℕ} {w : ℕ → ℕ} (g : goodP S)
    (b : topP S ≤ q) (hw : wordP q w) (hj : 1 ≤ j) (hj' : j ≤ q+1) :
    peaksP (q+1) (insP q j w) = S ↔ choicesP q S j w := by
  constructor
  · intro e
    by_cases h : j = 1
    · subst j; exact .inl ⟨rfl,mem_familyP.mpr ⟨hw,(headP hw g).mp e⟩⟩
    by_cases h' : j = q+1
    · subst j; rw [tailP hw] at e; exact .inr (.inl ⟨rfl,mem_familyP.mpr ⟨hw,e⟩⟩)
    have hsj := ((ins_peakP hw g (by omega) (by omega)).mp e).1
    refine .inr (.inr ⟨hsj,?_⟩)
    simpa only [mem_familyP,hw,true_and] using (ins_iffP hw g hsj (by omega)).mp e
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩|⟨hs,h⟩)
    · exact (headP hw g).mpr (mem_familyP.mp h).2
    · exact (tailP hw).trans (mem_familyP.mp h).2
    · exact (mem_familyP.mp (insideP g b hs h)).2

lemma choice_validP {q j : ℕ} {S : Finset ℕ} {w : ℕ → ℕ} (g : goodP S)
    (b : topP S ≤ q) (h : choicesP q S j w) : 1 ≤ j ∧ j ≤ q+1 ∧ wordP q w := by
  simp only [choicesP,mem_familyP] at h
  rcases h with ⟨rfl,a,_⟩|⟨rfl,a,_⟩|⟨t,h⟩
  · exact ⟨le_rfl,by omega,a⟩
  · exact ⟨by omega,le_rfl,a⟩
  · have := g.1 j t
    have := le_topP t
    exact ⟨by omega, by omega,by tauto⟩

def claim_12 : Prop := ∀ (q : ℕ) (S : Finset ℕ), admP (q+1) S →
  ∀ u, u ∈ familyP (q+1) S ↔
    ∃! p : ℕ × (ℕ → ℕ), choicesP q S p.1 p.2 ∧ insP q p.1 p.2 = u

theorem prove_claim_12 : claim_12 := by
  intro q S a u
  obtain ⟨g,h⟩ := adm_goodP a
  have b : topP S ≤ q := Finset.sup_le (fun i hi => Nat.le_of_lt_succ (h i hi))
  constructor
  · intro hu
    obtain ⟨hu,e⟩ := mem_familyP.mp hu
    have hr : q+1 ∈ (Icc 1 (q+1)).image u := by rw [range_wordP hu]; simp
    obtain ⟨j,hj,hj'⟩ := mem_image.mp hr
    obtain ⟨l,r⟩ := mem_Icc.mp hj
    have hw := del_wordP hu hj'
    refine ⟨(j,delP j u),⟨(classifyP g b hw l r).mp (by rwa [ins_delP hj']),ins_delP hj'⟩,?_⟩
    rintro ⟨k,v⟩ ⟨_,eq⟩
    have he := ins_uniqueP hw l r ((ins_delP hj').trans eq.symm)
    exact Prod.ext he.1.symm he.2.symm
  · rintro ⟨⟨j,w⟩,⟨ch,rfl⟩,_⟩
    obtain ⟨l,r,hw⟩ := choice_validP g b ch
    exact mem_familyP.mpr ⟨ins_wordP hw l r,(classifyP g b hw l r).mpr ch⟩

def claim_13 : Prop := ∀ (q : ℕ) (S : Finset ℕ), admP (q+1) S →
  ∀ j ∈ S, ∀ w, choicesP q S j w →
    (j-1 ∈ peaksP q w ↔ peaksP q w = shiftP S j) ∧
    (j ∈ peaksP q w ↔ peaksP q w = shiftP S (j+1)) ∧
    (j-1 ∉ peaksP q w ∧ j ∉ peaksP q w ↔ peaksP q w = hatP S j)

theorem prove_claim_13 : claim_13 := by
  intro q S a j hj w c
  obtain ⟨g,b⟩ := adm_goodP a
  have h2 := g.1 _ hj
  have hn := b _ hj
  have hne : j-1 ≠ j := by omega
  obtain ⟨l,r,h⟩ := differP g hj
  obtain ⟨al,ar⟩ := hat_gapP g hj
  obtain ⟨e,f⟩ := shifts_hatP hj
  rcases c with ⟨he,_⟩|⟨he,_⟩|⟨_,hw|hw|hw⟩
  · omega
  · omega
  · rw [(mem_familyP.mp hw).2]
    simp only [l,r,eq_self]
    rw [e]; simp [ar,hne.symm]
  · rw [(mem_familyP.mp hw).2]
    simp only [l.symm,h,eq_self]
    rw [f]; simp [al,hne]
  · rw [(mem_familyP.mp hw).2]
    simp [al,ar,h.symm,r.symm]

def anyTwoOutputsP : Prop := ∀ (q : ℕ) (S : Finset ℕ), S.Nonempty → admP (q+1) S →
  ∀ (u v : ℕ → ℕ), u ∈ familyP (q+1) S → v ∈ familyP (q+1) S → u ≠ v →
    ∀ j ∈ Icc 1 (q+1), u j = q+1 → v j = q+1 → peaksP q (delP j u) ≠ peaksP q (delP j v)

theorem refute_anyTwoOutputsP : ¬ anyTwoOutputsP := by
  let w := insP 2 2 (insP 1 2 (insP 0 1 0))
  let v := insP 2 2 (insP 1 1 (insP 0 1 0))
  have b : wordP 0 0 := mem_permsP.mp (by simp [permsP])
  have b₁ := ins_wordP b (j := 1) le_rfl le_rfl
  have hw : w ∈ familyP 3 {2} := mem_familyP.mpr
    ⟨ins_wordP (ins_wordP b₁ (by decide : 1 ≤ 2) le_rfl) (by decide) (by decide),by decide +kernel⟩
  have hv : v ∈ familyP 3 {2} := mem_familyP.mpr
    ⟨ins_wordP (ins_wordP b₁ le_rfl (by decide)) (by decide) (by decide),by decide +kernel⟩
  have a := prove_claim_6 3 _ _ hw
  have c := prove_claim_6 3 _ _ hv
  have ne : insP 3 4 w ≠ insP 3 4 v :=
    fun h => (by decide +kernel : insP 3 4 w 1 ≠ insP 3 4 v 1) (congrFun h 1)
  intro h
  apply h 3 {2} (singleton_nonempty _) ⟨_,a⟩ _ _ a c ne 4 (by decide) (ins_atP ..) (ins_atP ..)
  rw [del_insP,del_insP,(mem_familyP.mp hw).2,(mem_familyP.mp hv).2]

def fromCaseP (q : ℕ) (S : Finset ℕ) (c j : ℕ) (w : ℕ → ℕ) : Prop :=
  (c = 1 ∧ j = q+1 ∧ w ∈ familyP q S) ∨
  (c = 2 ∧ j = topP S ∧ w ∈ familyP q S) ∨
  (c = 3 ∧ j ∈ S ∧ w ∈ familyP q (shiftP S j)) ∨
  (c = 41 ∧ ∃ i, prevP S j i ∧ w ∈ familyP q (shiftP S i)) ∨
  (c = 42 ∧ j = 1 ∧ ∃ i ∈ S, (∀ k ∈ S, i ≤ k) ∧ w ∈ familyP q (shiftP S i)) ∨
  (c = 5 ∧ j ∈ S ∧ w ∈ familyP q (hatP S j))

def sourceTagP (q : ℕ) (S : Finset ℕ) (j : ℕ) (T : Finset ℕ) : ℕ :=
  if j = q+1 then 1 else if j = 1 then 42 else
  if T = shiftP S j then 3 else if T = hatP S j then 5 else
  if j = topP S then 2 else 41

lemma getCaseP {q c j : ℕ} {S : Finset ℕ} {w : ℕ → ℕ}
    (hs : S.Nonempty) (a : admP (q+1) S) (h : fromCaseP q S c j w) :
    sourceTagP q S j (peaksP q w) = c := by
  obtain ⟨g,b⟩ := (adm_topP hs).mp a
  have hm := g.1 _ (top_memP hs)
  have lift (k : ℕ) (hk : k ∈ S) (v : ℕ → ℕ) (T : Finset ℕ) (hv : v ∈ familyP q T) :
      sourceTagP q S k (peaksP q v) =
      if T = shiftP S k then 3 else if T = hatP S k then 5 else
      if k = topP S then 2 else 41 := by
    have := g.1 k hk
    have := le_topP hk
    simp only [sourceTagP, (mem_familyP.mp hv).2, ite_eq_right (show k ≠ q+1 by omega),
      ite_eq_right (show k ≠ 1 by omega)]
  rcases h with ⟨rfl,rfl,_⟩|⟨rfl,rfl,h⟩|⟨rfl,hj,h⟩|
      ⟨rfl,i,⟨hj,hi,hji,hnext⟩,h⟩|⟨rfl,rfl,_⟩|⟨rfl,hj,h⟩
  · simp [sourceTagP]
  · have hd := differP g (top_memP hs)
    have e := shift_eqP (S := S) (v := topP S+1) (fun _ hi => Nat.lt_succ_of_le (le_topP hi))
    rw [e] at hd
    rw [lift _ (top_memP hs) _ _ h]
    simp [hd.1.symm,hd.2.2]
  · rw [lift _ hj _ _ h,ite_eq_left rfl]
  · have hd := differP g hj
    have e : shiftP S (j+1) = shiftP S i :=
      gap_eqP (fun k hk => ⟨hnext k hk,fun _ => by omega⟩)
    have ht := le_topP hi
    rw [lift _ hj _ _ h,← e]
    simp [hd.1.symm,hd.2.2,show j ≠ topP S by omega]
  · simp [sourceTagP,show q ≠ 0 by omega]
  · rw [lift _ hj _ _ h]
    simp [(differP g hj).2.1.symm]

def claim_14 : Prop := ∀ (q : ℕ) (S : Finset ℕ), S.Nonempty → admP (q+1) S →
  ∀ (c d j : ℕ) (w v : ℕ → ℕ), c ≠ d → fromCaseP q S c j w → fromCaseP q S d j v →
    peaksP q (delP j (insP q j w)) ≠ peaksP q (delP j (insP q j v))

theorem prove_claim_14 : claim_14 := by
  intro q S hs ha c d j w v hcd hw hv
  rw [del_insP,del_insP]
  intro he
  exact hcd ((getCaseP hs ha hw).symm.trans
    ((congrArg (sourceTagP q S j) he).trans (getCaseP hs ha hv)))

def claim_15 : Prop := ∀ (q : ℕ) (S : Finset ℕ), admP (q+1) S → ∀ j ∈ S,
  shiftP S j ≠ shiftP S (j+1) ∧ shiftP S j ≠ hatP S j ∧ shiftP S (j+1) ≠ hatP S j

theorem prove_claim_15 : claim_15 := by
  intro _ _ a _ hj
  exact differP (adm_goodP a).1 hj

noncomputable def partP (q : ℕ) (S : Finset ℕ) (j : ℕ) :=
  ∑ w ∈ permsP q, if peaksP (q+1) (insP q j w) = S then 1 else 0

lemma partsP (q : ℕ) (S : Finset ℕ) :
    numP (q+1) S = ∑ j ∈ Icc 1 (q+1), partP q S j := by
  unfold numP familyP partP
  rw [permsP,filter_image,card_image_of_injOn,card_filter,sum_product]
  rintro ⟨j,w⟩ ha ⟨k,v⟩ _ h
  obtain ⟨hj,hw⟩ := mem_product.mp (mem_filter.mp ha).1
  obtain ⟨l,r⟩ := mem_Icc.mp hj
  exact Prod.ext (ins_uniqueP (mem_permsP.mp hw) l r h).1 (ins_uniqueP (mem_permsP.mp hw) l r h).2

lemma part_zeroP {q j : ℕ} {S : Finset ℕ} (h : j ∉ S) (l : 2 ≤ j) (r : j ≤ q) :
    partP q S j = 0 := by
  apply sum_eq_zero
  intro w hw
  have hm := (peak_middleP (mem_permsP.mp hw) (j := j)).mpr ⟨l,r⟩
  have hne : peaksP (q+1) (insP q j w) ≠ S := fun e => h (e ▸ hm)
  simp [hne]

lemma part_edgesP (q : ℕ) {S : Finset ℕ} (g : goodP S) :
    partP q S 1 = numP q (shiftP S 1) ∧ partP q S (q+1) = numP q S := by
  unfold partP numP familyP
  rw [card_filter,card_filter]
  constructor
  · apply sum_congr rfl
    intro w hw
    simp only [headP (mem_permsP.mp hw) g]
  · apply sum_congr rfl
    intro w hw
    rw [tailP (mem_permsP.mp hw)]

lemma part_insideP {q j : ℕ} {S : Finset ℕ} (g : goodP S) (h : j ∈ S) (r : j ≤ q) :
    partP q S j = numP q (shiftP S j) + numP q (shiftP S (j+1)) + numP q (hatP S j) := by
  unfold partP numP familyP
  rw [card_filter,card_filter,card_filter,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro w hw
  simp only [ins_iffP (mem_permsP.mp hw) g h r]
  obtain ⟨x,y,z⟩ := differP g h
  by_cases a : peaksP q w = shiftP S j
  · simp [a,x,y]
  by_cases b : peaksP q w = shiftP S (j+1)
  · simp [b,x.symm,z]
  simp [a,b]

lemma teleP (q : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ Ico 1 (q+1), f (i+1)) + f 1 = f (q+1) + ∑ i ∈ Ico 1 (q+1), f i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_Ico_succ_top (a := 1) (b := q+1) (by omega),sum_Ico_succ_top (a := 1) (b := q+1) (by omega)]
    omega

lemma reindexP {q : ℕ} {S : Finset ℕ} (g : goodP S) (b : topP S ≤ q) :
    (∑ j ∈ S, numP q (shiftP S (j+1))) + numP q (shiftP S 1) =
      numP q S + ∑ j ∈ S, numP q (shiftP S j) := by
  let f := fun j => numP q (shiftP S j)
  have hs : S ⊆ Ico 1 (q+1) := by
    intro i hi
    have := le_topP hi
    have := g.1 _ hi
    rw [mem_Ico]
    omega
  have he : (∑ j ∈ Ico 1 (q+1) \ S, f (j+1)) = ∑ j ∈ Ico 1 (q+1) \ S, f j := by
    apply sum_congr rfl
    intro j hj
    have hn := (mem_sdiff.mp hj).2
    apply congrArg (numP q)
    apply gap_eqP
    intro i hi
    have : i ≠ j := by rintro rfl; exact hn hi
    omega
  have hh := teleP q f
  rw [← sum_sdiff hs,← sum_sdiff hs (f := f),he] at hh
  have hend : f (q+1) = numP q S := congrArg (numP q)
    (shift_eqP (fun i hi => Nat.lt_succ_of_le ((le_topP hi).trans b)))
  rw [hend] at hh
  change (∑ j ∈ S, f (j+1)) + f 1 = numP q S + ∑ j ∈ S, f j
  omega

lemma recurrenceP {q : ℕ} {S : Finset ℕ} (g : goodP S) (b : topP S ≤ q) (hq : 1 ≤ q) :
    numP (q+1) S = 2 * numP q S + 2 * (∑ i ∈ S, numP q (shiftP S i)) +
       ∑ i ∈ S, numP q (hatP S i) := by
  have hs : insert 1 (insert (q+1) S) ⊆ Icc 1 (q+1) := by
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · simp
    rcases mem_insert.mp hj with rfl|hj
    · simp
    have := g.1 _ hj
    have := le_topP hj
    rw [mem_Icc]
    omega
  have he : (∑ j ∈ insert 1 (insert (q+1) S), partP q S j) =
      ∑ j ∈ Icc 1 (q+1), partP q S j := by
    apply sum_subset hs
    intro j hj hn
    rw [mem_Icc] at hj
    simp only [mem_insert,not_or] at hn
    exact part_zeroP hn.2.2 (by omega) (by omega)
  have e : (∑ i ∈ S, partP q S i) =
      (∑ i ∈ S, numP q (shiftP S i)) + (∑ i ∈ S, numP q (shiftP S (i+1))) +
      ∑ i ∈ S, numP q (hatP S i) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl (fun i hi => part_insideP g hi ((le_topP hi).trans b))
  have h1 : 1 ∉ S := fun h => by have := g.1 _ h; omega
  have h2 : q+1 ∉ S := fun h => by have := le_topP h; omega
  have h3 : 1 ∉ insert (q+1) S := by simp [h1,show q ≠ 0 by omega]
  rw [partsP,← he,sum_insert h3,sum_insert h2,(part_edgesP q g).1,(part_edgesP q g).2,e]
  have := reindexP g b
  omega

def claim_16 : Prop := ∀ (n : ℕ) (S : Finset ℕ), admP (n+1) S →
  ∀ q : ℕ, 1 ≤ q → topP S ≤ q →
    numP (q+1) S = 2 * numP q S + 2 * (∑ i ∈ S, numP q (shiftP S i)) +
       ∑ i ∈ S, numP q (hatP S i)

theorem prove_claim_16 : claim_16 := by
  intro n S a q hq b
  exact recurrenceP (adm_goodP a).1 b hq

lemma count_emptyP {q : ℕ} (hq : 1 ≤ q) : numP q ∅ = 2 ^ (q-1) := by
  induction q, hq using Nat.le_induction with
  | base =>
    have e : permsP 1 = {insP 0 1 0} := by
      simp [permsP]
    have a : peaksP 1 (insP 0 1 0) = ∅ := by decide +kernel
    rw [numP,familyP,e,card_filter,sum_singleton]; simp [a]
  | succ q hq ih =>
    have b : topP ∅ ≤ q := by simp [topP]
    rw [recurrenceP (by simp [goodP]) b hq,ih]
    simp only [sum_empty, mul_zero, add_zero, Nat.add_sub_cancel]
    conv => rhs; rw [show q = q-1+1 by omega,pow_succ]
    exact mul_comm _ _

lemma count_zeroP {q : ℕ} {S : Finset ℕ} (h : ¬ admP q S) : numP q S = 0 := by
  exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)

lemma zero_at_topP {S : Finset ℕ} (h : S.Nonempty) : numP (topP S) S = 0 :=
  count_zeroP (by simp [adm_topP h])

open Polynomial

noncomputable def deltaP (f : ℚ[X]) : ℚ[X] := f.comp (X+1) - f
noncomputable def diffP (j : ℕ) (f : ℚ[X]) : ℚ[X] := deltaP^[j] f

lemma delta_evalP (f : ℚ[X]) (x : ℚ) :
    (deltaP f).eval x = f.eval (x+1) - f.eval x := by simp [deltaP,eval_comp]

lemma diff_nextP (j : ℕ) (f : ℚ[X]) : diffP (j+1) f = diffP j (deltaP f) :=
  Function.iterate_succ_apply _ _ _

lemma diff_upP (j : ℕ) (f : ℚ[X]) : diffP (j+1) f = deltaP (diffP j f) :=
  Function.iterate_succ_apply' _ _ _

lemma diff_zeroP (j : ℕ) : diffP j 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [diff_upP,ih]; simp [deltaP]

lemma delta_constP (a : ℚ) : deltaP (C a) = 0 := by simp [deltaP]

lemma diff_evalP (f : ℚ[X]) (j : ℕ) :
    (fun x => (diffP j f).eval x) = (fwdDiff 1)^[j] (fun x => f.eval x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [diff_upP,Function.iterate_succ_apply',← ih]
    funext x
    exact delta_evalP _ _

lemma diff_vanishP {f : ℚ[X]} {j : ℕ} (h : f.natDegree < j) : diffP j f = 0 := by
  apply Polynomial.funext
  intro x
  simpa only [eval_zero,Pi.zero_apply] using congrFun
    ((diff_evalP f j).trans (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt h)) x

lemma delta_sumP {α : Type} (A : Finset α) (f : α → ℚ[X]) :
    deltaP (∑ i ∈ A, f i) = ∑ i ∈ A, deltaP (f i) := by
  apply Polynomial.funext
  intro x
  simp only [delta_evalP,eval_finsetSum,sum_sub_distrib]

lemma diff_sumP {α : Type} (A : Finset α) (f : α → ℚ[X]) (j : ℕ) :
    diffP j (∑ i ∈ A, f i) = ∑ i ∈ A, diffP j (f i) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [diff_upP,ih,delta_sumP]

lemma diff_addP (j : ℕ) (f g : ℚ[X]) :
    diffP j (f+g) = diffP j f + diffP j g := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [diff_upP,ih,diff_upP,diff_upP]
    apply Polynomial.funext
    intro x
    simp only [delta_evalP,eval_add]
    ring

noncomputable def binP (c : ℚ) (j : ℕ) : ℚ[X] :=
  (descPochhammer ℚ j).comp (X-C c) * C (j.factorial : ℚ)⁻¹

lemma ext_tailP {f g : ℚ[X]} (c : ℚ) (m : ℕ)
    (h : ∀ t : ℕ, m ≤ t → f.eval (c+t) = g.eval (c+t)) : f = g := by
  have hi : Function.Injective (fun t : ℕ => c + (↑(m+t) : ℚ)) := by
    intro u v e
    exact Nat.add_left_cancel (Nat.cast_injective (add_left_cancel e) : m+u = m+v)
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨t,rfl⟩
  exact h _ (by omega)

lemma bin_evalP (c : ℚ) (j n : ℕ) : (binP c j).eval (c+n) = ↑(n.choose j) := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [binP,eval_comp,div_eq_mul_inv]

lemma bin_stepP (c : ℚ) (j : ℕ) : deltaP (binP c (j+1)) = binP c j := by
  apply ext_tailP c 0
  intro n _
  rw [delta_evalP,add_assoc,← Nat.cast_succ,bin_evalP,bin_evalP,bin_evalP,Nat.choose_succ_succ']
  push_cast
  ring

lemma newtonP (f : ℚ[X]) (c : ℚ) (d : ℕ) (h : f.natDegree ≤ d) :
    f = ∑ j ∈ range (d+1), C ((diffP j f).eval c) * binP c j := by
  apply ext_tailP c d
  intro n hn
  have e := shift_eq_sum_fwdDiff_iter (1 : ℚ) (fun x => f.eval x) n c
  simp only [nsmul_eq_mul,mul_one] at e
  rw [e,eval_finsetSum]
  symm
  calc
    _ = ∑ j ∈ range (d+1), ↑(n.choose j) * (fwdDiff 1)^[j] (fun x => f.eval x) c := by
      refine sum_congr rfl (fun j _ => ?_)
      rw [eval_mul,eval_C,bin_evalP,← diff_evalP,mul_comm]
    _ = _ := by
      apply sum_subset (range_mono (Nat.succ_le_succ hn))
      intro j _ hj
      simp only [mem_range] at hj
      simp only [← diff_evalP,diff_vanishP (by omega : f.natDegree < j),eval_zero,mul_zero]

lemma delta_C_mulP (a : ℚ) (f : ℚ[X]) : deltaP (C a * f) = C a * deltaP f := by
  simp only [deltaP,mul_comp,C_comp,mul_sub]

lemma primitiveP (f : ℚ[X]) (c : ℚ) : ∃ g : ℚ[X], deltaP g = f ∧ g.eval c = 0 := by
  refine ⟨∑ j ∈ range (f.natDegree+1), C ((diffP j f).eval c) * binP c (j+1),?_,?_⟩
  · rw [delta_sumP]
    simp only [delta_C_mulP,bin_stepP]
    exact (newtonP f c _ le_rfl).symm
  · rw [eval_finsetSum]
    apply sum_eq_zero
    intro j _
    have hz := bin_evalP c (j+1) 0
    simp only [Nat.cast_zero,add_zero,Nat.choose_zero_succ] at hz
    rw [eval_mul,hz,mul_zero]

def fitsP (S : Finset ℕ) (f : ℚ[X]) : Prop :=
  ∀ n : ℕ, 1 ≤ n → topP S ≤ n → (numP n S : ℚ) = 2^(n-S.card-1) * f.eval ↑n

lemma onlyP {S : Finset ℕ} {f g : ℚ[X]} (hf : fitsP S f) (hg : fitsP S g) : f = g := by
  apply ext_tailP 0 (topP S+1)
  intro n hn
  rw [zero_add]
  exact mul_left_cancel₀ (by positivity : (2:ℚ)^(n-S.card-1) ≠ 0)
    ((hf n (by omega) (by omega)).symm.trans (hg n (by omega) (by omega)))

lemma fits_emptyP : fitsP ∅ 1 := by
  intro n hn _
  simp [count_emptyP hn]

lemma fits_badP {S : Finset ℕ} (h : ¬ goodP S) : fitsP S 0 := by
  intro n _ _
  rw [count_zeroP (fun a => h (adm_goodP a).1)]
  simp

noncomputable def rhsP (F : Finset ℕ → ℚ[X]) (S : Finset ℕ) : ℚ[X] :=
  (∑ i ∈ S, F (shiftP S i)) + ∑ i ∈ S, F (hatP S i)

lemma scaledP {S : Finset ℕ} (g : goodP S) (h : S.Nonempty)
    (F : Finset ℕ → ℚ[X]) (fit : ∀ T, topP T < topP S → fitsP T (F T))
    (q : ℕ) (b : topP S ≤ q) :
    (numP (q+1) S : ℚ) = 2 * (numP q S : ℚ) + 2^(q-S.card) * (rhsP F S).eval (q : ℚ) := by
  have hc := top_cardP g h
  have hn := g.1 _ (top_memP h)
  have hq : 1 ≤ q := by omega
  have f1 : 2 * (∑ i ∈ S, (numP q (shiftP S i) : ℚ)) =
      2^(q-S.card) * (∑ i ∈ S, (F (shiftP S i)).eval (q : ℚ)) := by
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro i hi
    have hu : topP (shiftP S i) < topP S := by rw [top_shP g hi]; omega
    rw [fit _ hu q hq (by omega),(card_shP g hi).1,← mul_assoc]
    congr 1
    conv => rhs; rw [show q-S.card = q-S.card-1+1 by omega,pow_succ]
    exact mul_comm _ _
  have f2 : (∑ i ∈ S, (numP q (hatP S i) : ℚ)) =
      2^(q-S.card) * (∑ i ∈ S, (F (hatP S i)).eval (q : ℚ)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have hu := top_hatP g hi
    have hp := card_pos.mpr h
    rw [fit _ hu q hq (by omega),(card_shP g hi).2,
      show q-(S.card-1)-1 = q-S.card by omega]
  rw [recurrenceP g b hq,rhsP,eval_add,eval_finsetSum,eval_finsetSum]
  push_cast
  rw [f1,f2,mul_add,add_assoc]

lemma next_factorP {q s : ℕ} (h : s < q) :
    (2 : ℚ) ^ (q+1-s-1) = 2^(q-s) ∧ 2 * (2 : ℚ)^(q-s-1) = 2^(q-s) := by
  constructor
  · rw [show q+1-s-1 = q-s by omega]
  · conv => rhs; rw [show q-s = q-s-1+1 by omega,pow_succ]
    exact mul_comm _ _

lemma from_deltaP {S : Finset ℕ} (g : goodP S) (h : S.Nonempty)
    (F : Finset ℕ → ℚ[X]) (fit : ∀ T, topP T < topP S → fitsP T (F T))
    (f : ℚ[X]) (e : deltaP f = rhsP F S) (z : f.eval (topP S : ℚ) = 0) : fitsP S f := by
  intro q _ b
  clear ‹1 ≤ q›
  induction q, b using Nat.le_induction with
  | base => rw [zero_at_topP h,z,Nat.cast_zero,mul_zero]
  | succ q b ih =>
    obtain ⟨e1,e2⟩ := next_factorP ((top_cardP g h).trans_le b)
    rw [scaledP g h F fit q b,ih,← e,delta_evalP,Nat.cast_succ,e1,← mul_assoc,e2]
    ring

lemma exists_fitP (S : Finset ℕ) : ∃ f, fitsP S f := by
  induction S using (measure topP).wf.induction with
  | h S ih =>
    by_cases g : goodP S
    · rcases S.eq_empty_or_nonempty with rfl|h
      · exact ⟨1,fits_emptyP⟩
      have hS : ∀ T, ∃ f, topP T < topP S → fitsP T f := by
        intro T
        by_cases ht : topP T < topP S
        · obtain ⟨f,hf⟩ := ih T ht; exact ⟨f,fun _ => hf⟩
        · exact ⟨0,fun h' => (ht h').elim⟩
      choose F fit using hS
      obtain ⟨f,hf,hz⟩ := primitiveP (rhsP F S) (topP S)
      exact ⟨f,from_deltaP g h F fit f hf hz⟩
    · exact ⟨0,fits_badP g⟩

noncomputable def polyP (S : Finset ℕ) : ℚ[X] := (exists_fitP S).choose

lemma formulaP (S : Finset ℕ) : fitsP S (polyP S) := (exists_fitP S).choose_spec

lemma empty_polyP : polyP ∅ = 1 := onlyP (formulaP ∅) fits_emptyP

lemma bad_polyP {S : Finset ℕ} (h : ¬ goodP S) : polyP S = 0 :=
  onlyP (formulaP S) (fits_badP h)

lemma poly_atP {S : Finset ℕ} (h : S.Nonempty) : (polyP S).eval (topP S : ℚ) = 0 := by
  by_cases g : goodP S
  · have hn := g.1 _ (top_memP h)
    have e := formulaP S _ (by omega : 1 ≤ topP S) le_rfl
    rw [zero_at_topP h,Nat.cast_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (by positivity)
  · simp [bad_polyP g]

def proofStep3923_17 : Prop := ∀ S : Finset ℕ, (∃! f, fitsP S f) ∧
    ∀ n : ℕ, 1 ≤ n → admP n S →
      (numP n S : ℚ) = (polyP S).eval (n : ℚ) * 2^(n-S.card-1)

theorem prove_proofStep3923_17 : proofStep3923_17 := by
  intro S
  refine ⟨⟨_,formulaP S,fun _ h => onlyP h (formulaP S)⟩,?_⟩
  intro n hn a
  have b : topP S ≤ n := Finset.sup_le (fun i hi => ((adm_goodP a).2 i hi).le)
  rw [formulaP _ n hn b,mul_comm]

def proofStep3923_18 : Prop := ∀ S : Finset ℕ, S.Nonempty → (polyP S).eval (topP S : ℚ) = 0

theorem prove_proofStep3923_18 : proofStep3923_18 := by
  intro _ h; exact poly_atP h

lemma delta_onP {S : Finset ℕ} (g : goodP S) (h : S.Nonempty)
    {q : ℕ} (b : topP S ≤ q) :
    2^(q-S.card : ℕ) * (polyP S).eval (↑q+1 : ℚ) - 2^(q-S.card : ℕ) * (polyP S).eval (q : ℚ) =
      2^(q-S.card : ℕ) * (rhsP polyP S).eval (q : ℚ) := by
  have hq := (g.1 _ (top_memP h)).trans b
  have e := scaledP g h polyP (fun T _ => formulaP T) q b
  obtain ⟨e1,e2⟩ := next_factorP ((top_cardP g h).trans_le b)
  rw [formulaP S (q+1) (by omega) (by omega),formulaP S q (by omega) b,Nat.cast_succ,e1,
    ← mul_assoc,e2] at e
  exact sub_eq_iff_eq_add.mpr (e.trans (add_comm _ _))

def firstLineAllP : Prop := ∀ (n : ℕ) (S : Finset ℕ), admP (n+1) S →
  ∀ q : ℕ, topP S ≤ q →
    2^(q-S.card : ℕ) * (polyP S).eval (↑q+1 : ℚ) - 2^(q-S.card : ℕ) * (polyP S).eval (q : ℚ) =
      (∑ i ∈ S, 2^(q-(shiftP S i).card) * (polyP (shiftP S i)).eval (q : ℚ)) +
      ∑ i ∈ S, 2^(q-(hatP S i).card-1) * (polyP (hatP S i)).eval (q : ℚ)

theorem prove_firstLineAllP : firstLineAllP := by
  intro n S a q b
  rcases S.eq_empty_or_nonempty with rfl|h
  · simp [empty_polyP]
  have g := (adm_goodP a).1
  rw [delta_onP g h b,rhsP,eval_add,eval_finsetSum,eval_finsetSum,mul_add,mul_sum,mul_sum]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl (fun i hi => by rw [(card_shP g hi).1])
  · have hp := card_pos.mpr h
    exact sum_congr rfl (fun i hi => by
      rw [(card_shP g hi).2,show q-(S.card-1)-1 = q-S.card by omega])

lemma delta_polyP {S : Finset ℕ} (g : goodP S) : deltaP (polyP S) = rhsP polyP S := by
  rcases S.eq_empty_or_nonempty with rfl|h
  · simp [empty_polyP,deltaP,rhsP]
  apply ext_tailP 0 (topP S)
  intro q b
  rw [zero_add,delta_evalP]
  apply mul_left_cancel₀ (by positivity : (2 : ℚ)^(q-S.card) ≠ 0)
  rw [mul_sub]
  exact delta_onP g h b

def claim_20 : Prop := ∀ (n : ℕ) (S : Finset ℕ), admP (n+1) S →
  deltaP (polyP S) = (∑ i ∈ S, polyP (shiftP S i)) + ∑ i ∈ S, polyP (hatP S i)

theorem prove_claim_20 : claim_20 := by
  intro _ _ a; exact delta_polyP (adm_goodP a).1

lemma jumpP {S : Finset ℕ} (g : goodP S) (j : ℕ) :
    diffP (j+1) (polyP S) =
    (∑ i ∈ S, diffP j (polyP (shiftP S i))) + ∑ i ∈ S, diffP j (polyP (hatP S i)) := by
  rw [diff_nextP,delta_polyP g,rhsP,diff_addP,diff_sumP,diff_sumP]

def fullDiffP : Prop := ∀ (n : ℕ) (S : Finset ℕ), admP n S →
  ∀ j : ℕ, 1 ≤ j → diffP j (polyP S) = diffP (j-1) (deltaP (polyP S)) ∧
    diffP j (polyP S) =
    (∑ i ∈ S, diffP (j-1) (polyP (shiftP S i))) + ∑ i ∈ S, diffP (j-1) (polyP (hatP S i))

theorem prove_fullDiffP : fullDiffP := by
  rintro n S a (_|j) hj
  · omega
  exact ⟨diff_nextP _ _,jumpP (adm_goodP a).1 _⟩

def claim_21 : Prop := ∀ (n : ℕ) (S : Finset ℕ), admP n S → S.Nonempty →
  ∀ j : ℕ, 1 ≤ j → j ≤ topP S-1 → diffP j (polyP S) = diffP (j-1) (deltaP (polyP S)) ∧
    diffP j (polyP S) =
    (∑ i ∈ S, diffP (j-1) (polyP (shiftP S i))) + ∑ i ∈ S, diffP (j-1) (polyP (hatP S i))

theorem prove_claim_21 : claim_21 := by
  intro n S a _ j hj _
  exact prove_fullDiffP n S a j hj

def integerP : Subring ℚ := (Int.castRingHom ℚ).range

lemma integralP (S : Finset ℕ) (x : ℤ) : (polyP S).eval (x : ℚ) ∈ integerP := by
  induction S using (measure topP).wf.induction generalizing x with
  | h S ih =>
    by_cases g : goodP S
    · rcases S.eq_empty_or_nonempty with rfl|h
      · rw [empty_polyP,eval_one]; exact integerP.one_mem
      have hn := g.1 _ (top_memP h)
      have hd (t : ℤ) : (polyP S).eval (↑t+1 : ℚ) - (polyP S).eval (t : ℚ) ∈ integerP := by
        rw [← delta_evalP,delta_polyP g,rhsP,eval_add,eval_finsetSum,eval_finsetSum]
        apply integerP.add_mem
        · apply integerP.sum_mem
          intro i hi
          apply ih
          change topP (shiftP S i) < topP S
          rw [top_shP g hi]; omega
        · exact integerP.sum_mem (fun _ hi => ih _ (top_hatP g hi) t)
      induction x using Int.inductionOn' (b := ↑(topP S)) with
      | zero =>
        push_cast
        rw [poly_atP h]; exact integerP.zero_mem
      | succ k _ hk =>
        push_cast
        simpa only [sub_add_cancel] using integerP.add_mem (hd k) hk
      | pred k _ hk =>
        have e := hd (k-1)
        push_cast at e ⊢
        rw [sub_add_cancel] at e
        simpa only [sub_sub_cancel] using integerP.sub_mem hk e
    · rw [bad_polyP g,eval_zero]; exact integerP.zero_mem

lemma integral_diffP (S : Finset ℕ) (j : ℕ) (x : ℤ) :
    (diffP j (polyP S)).eval (x : ℚ) ∈ integerP := by
  induction j generalizing x with
  | zero => exact integralP S x
  | succ j ih =>
    rw [diff_upP,delta_evalP]
    exact integerP.sub_mem (by simpa using ih (x+1)) (ih _)

def proofStep3923_22 : Prop := ∀ (S : Finset ℕ) (k : ℤ), ∃ z : ℤ, (polyP S).eval (k : ℚ) = ↑z

theorem prove_proofStep3923_22 : proofStep3923_22 := by
  intro S k
  obtain ⟨z,h⟩ := integralP S k
  exact ⟨z,h.symm⟩

lemma aboveP {S : Finset ℕ} (g : goodP S) {k : ℕ} (hk : topP S < k) :
    0 < (polyP S).eval (k : ℚ) := by
  have a : admP k S := admissibilityP.mpr ⟨g,fun _ hi => (le_topP hi).trans_lt hk⟩
  have hp : 0 < numP k S := card_pos.mpr a
  have he : (0 : ℚ) < (numP k S : ℚ) := by exact_mod_cast hp
  rw [formulaP S k (by omega) hk.le] at he
  exact pos_of_mul_pos_right he (by positivity)

noncomputable def backP (S : Finset ℕ) (j : ℕ) (x : ℚ) :=
  (diffP j (polyP S)).eval (x-j)

lemma back0P (S : Finset ℕ) (x : ℚ) : backP S 0 x = (polyP S).eval x := by
  simp [backP,diffP]

lemma back_nextP (S : Finset ℕ) (j : ℕ) (x : ℚ) :
    backP S (j+1) (x+1) = backP S j (x+1) - backP S j x := by
  simp only [backP,diff_upP,delta_evalP,Nat.cast_succ]
  rw [show x+1-(↑j+1) = x-j by ring,show x-j+1 = x+1-j by ring]

lemma back_jumpP {S : Finset ℕ} (g : goodP S) (j : ℕ) (x : ℚ) :
    backP S (j+1) (x+1) =
      (∑ i ∈ S, backP (shiftP S i) j x) + (∑ i ∈ S, backP (hatP S i) j x) := by
  simp only [backP,jumpP g,eval_add,eval_finsetSum,Nat.cast_succ,
    show x+1-(↑j+1) = x-j by ring]

lemma back_badP {S : Finset ℕ} (g : ¬ goodP S) (j : ℕ) (x : ℚ) :
    backP S j x = 0 := by simp only [backP,bad_polyP g,diff_zeroP,eval_zero]

lemma back_emptyP (j : ℕ) (x : ℚ) : backP ∅ (j+1) x = 0 := by
  simp [backP,empty_polyP,diff_nextP,show deltaP 1 = 0 by simp [deltaP],diff_zeroP]

lemma vanishP (S : Finset ℕ) {j : ℕ} (hj : 1 ≤ j) (hb : topP S ≤ j) :
    diffP j (polyP S) = 0 := by
  induction j generalizing S with
  | zero => omega
  | succ j ih =>
    by_cases g : goodP S
    · rw [jumpP g]
      rcases S.eq_empty_or_nonempty with rfl|h
      · simp
      have hm := g.1 _ (top_memP h)
      refine (congrArg₂ (· + ·) (sum_eq_zero ?_) (sum_eq_zero ?_)).trans (zero_add _)
      · intro i hi
        apply ih _ (by omega)
        rw [top_shP g hi]
        omega
      · intro i hi
        have := top_hatP g hi
        exact ih _ (by omega) (by omega)
    · rw [bad_polyP g,diff_zeroP]

lemma back_vanishP (S : Finset ℕ) {j : ℕ} (hj : 1 ≤ j) (hb : topP S ≤ j) (x : ℚ) :
    backP S j x = 0 := by rw [backP,vanishP S hj hb,eval_zero]

lemma back_geP (S : Finset ℕ) (j k : ℕ) (h : topP S ≤ k) : 0 ≤ backP S j (k : ℚ) := by
  induction j generalizing S k with
  | zero =>
    rw [back0P]
    by_cases g : goodP S
    · rcases S.eq_empty_or_nonempty with rfl|hs
      · simp [empty_polyP]
      rcases h.eq_or_lt with rfl|h
      · rw [poly_atP hs]
      · exact (aboveP g h).le
    · simp [bad_polyP g]
  | succ j ih =>
    by_cases g : goodP S
    · rcases S.eq_empty_or_nonempty with rfl|hs
      · rw [back_emptyP]
      have hm := g.1 _ (top_memP hs)
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [Nat.cast_succ,back_jumpP g]
      apply add_nonneg <;> apply sum_nonneg <;> intro i hi
      · exact ih _ _ (by rw [top_shP g hi]; omega)
      · exact ih _ _ (by have := top_hatP g hi; omega)
    · rw [back_badP g]

lemma strict_childP {S : Finset ℕ} (g : goodP S) (h : S.Nonempty) (hm : 3 ≤ topP S) :
    (∃ i ∈ S, goodP (shiftP S i)) ∨
    (∃ i ∈ S, topP (hatP S i) = topP S-1) := by
  by_cases hall : ∀ i ∈ S, i = topP S
  · have hs : shiftP S (topP S) = {topP S-1} := by
      ext k
      rw [shiftP,mem_image,mem_singleton]
      constructor
      · rintro ⟨i,hi,rfl⟩
        rw [hall i hi]; simp [lowerP]
      · rintro rfl
        exact ⟨_,top_memP h,by simp [lowerP]⟩
    refine .inl ⟨_,top_memP h,?_⟩
    rw [hs]; simp [goodP]; omega
  · push Not at hall
    obtain ⟨i,hi,he⟩ := hall
    exact .inr ⟨i,hi,top_hat_otherP g hi he⟩

lemma back_posP {S : Finset ℕ} (g : goodP S) {j k : ℕ}
    (hj : 1 ≤ j) (hb : j < topP S) (hk : topP S ≤ k) : 0 < backP S j (k : ℚ) := by
  induction j generalizing S k with
  | zero => omega
  | succ j ih =>
    have h : S.Nonempty := by
      by_contra! e
      simp [e,topP] at hb
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Nat.cast_succ,back_jumpP g]
    have sh (i : ℕ) (hi : i ∈ S) : topP (shiftP S i) ≤ k := by rw [top_shP g hi]; omega
    have ha (i : ℕ) (hi : i ∈ S) : topP (hatP S i) ≤ k := by have := top_hatP g hi; omega
    have sl := fun i hi => back_geP (shiftP S i) j k (sh i hi)
    have hl := fun i hi => back_geP (hatP S i) j k (ha i hi)
    by_cases hj0 : j = 0
    · apply add_pos_of_nonneg_of_pos (sum_nonneg sl)
      subst j
      apply sum_pos' hl
      have ht := top_memP h
      refine ⟨_,ht,?_⟩
      rw [back0P]
      apply aboveP (good_hatP g ht)
      have hlt := top_hatP g ht
      by_contra! contra
      have he : topP (hatP S (topP S)) = k := by omega
      have hm : topP S = k+1 := by omega
      have hne : (hatP S (topP S)).Nonempty := by
        by_contra! hz; rw [hz] at he; simp [topP] at he; omega
      have hmem := top_memP hne
      rw [he,mem_hatP] at hmem
      rcases hmem with ⟨_,hm'⟩|⟨_,_⟩
      · exact g.2 _ hm' (by rwa [← hm])
      · omega
    have hm : 3 ≤ topP S := by omega
    rcases strict_childP g h hm with ⟨i,hi,hg⟩|⟨i,hi,he⟩
    · apply add_pos_of_pos_of_nonneg _ (sum_nonneg hl)
      apply sum_pos' sl
      exact ⟨i,hi,ih hg (by omega) (by rw [top_shP g hi]; omega) (sh i hi)⟩
    · apply add_pos_of_nonneg_of_pos (sum_nonneg sl)
      exact sum_pos' hl ⟨i,hi,ih (good_hatP g hi) (by omega) (by omega) (ha i hi)⟩

lemma forward_backP (S : Finset ℕ) (j : ℕ) (x : ℚ) :
    (diffP j (polyP S)).eval x = backP S j (x+j) := by simp [backP]

lemma forward_posP {S : Finset ℕ} (g : goodP S) {j k : ℕ}
    (hj : 1 ≤ j) (hb : j < topP S) (hk : topP S ≤ k) :
    0 < (diffP j (polyP S)).eval (k : ℚ) := by
  rw [forward_backP,← Nat.cast_add]
  exact back_posP g hj hb (by omega)

lemma forward_nnP (S : Finset ℕ) (j k : ℕ) (h : topP S ≤ k) :
    0 ≤ (diffP j (polyP S)).eval (k : ℚ) := by
  rw [forward_backP,← Nat.cast_add]
  exact back_geP _ _ _ (by omega)

lemma degree_constP (f : ℚ[X]) (x : ℚ) :
    (diffP f.natDegree f).eval x = f.leadingCoeff * f.natDegree.factorial := by
  have h := congrFun ((diff_evalP f f.natDegree).trans
    (Polynomial.fwdDiff_iter_degree_eq_factorial f)) x
  simpa using h

lemma poly_neP {S : Finset ℕ} (g : goodP S) : polyP S ≠ 0 := by
  intro e
  have h := aboveP g (Nat.lt_succ_self (topP S))
  simp [e] at h

lemma degree_peakP {S : Finset ℕ} (g : goodP S) (h : S.Nonempty) :
    (polyP S).natDegree = topP S - 1 := by
  have hm := g.1 _ (top_memP h)
  have h1 : (polyP S).natDegree < topP S := by
    by_contra! he
    have e := degree_constP (polyP S) 0
    rw [vanishP S (by omega) he,eval_zero] at e
    exact (mul_ne_zero (leadingCoeff_ne_zero.mpr (poly_neP g))
      (by exact_mod_cast Nat.factorial_ne_zero _)) e.symm
  have h2 : topP S-1 ≤ (polyP S).natDegree := by
    by_contra! he
    have p := forward_posP g (by omega : 1 ≤ topP S-1) (by omega) le_rfl
    rw [diff_vanishP he,eval_zero] at p
    exact (lt_irrefl _ p)
  omega

def claim_23 : Prop := ∀ (n : ℕ) (S : Finset ℕ), admP n S → S.Nonempty →
    (polyP S).degree = ↑(topP S-1)

theorem prove_claim_23 : claim_23 := by
  intro n S a h
  have g := (adm_goodP a).1
  rw [degree_eq_natDegree (poly_neP g),degree_peakP g h]

def claim_24 : Prop := ∀ (n : ℕ) (S : Finset ℕ), admP n S → S.Nonempty →
    ∃ c : ℚ, 0 < c ∧ diffP (topP S-1) (polyP S) = C c ∧ diffP (topP S) (polyP S) = 0

theorem prove_claim_24 : claim_24 := by
  intro n S a h
  have g := (adm_goodP a).1
  have hm := g.1 _ (top_memP h)
  have ed := degree_peakP g h
  refine ⟨_,forward_posP g (by omega : 1 ≤ topP S-1) (by omega) le_rfl,?_,
    vanishP S (by omega) le_rfl⟩
  apply Polynomial.funext
  intro x
  rw [eval_C,← ed,degree_constP,degree_constP]

noncomputable def binExtP {K : Type} [Field K] [CharZero K] (k : K) (j : ℕ) : K[X] :=
  (descPochhammer K j).comp (X-C k) * C (j.factorial : K)⁻¹

lemma universalNewtonP {K : Type} [Field K] [CharZero K] (h : ℚ →+* K)
    (f : ℚ[X]) (d : ℕ) (hd : f.natDegree ≤ d) (k : K) :
    f.map h = ∑ j ∈ range (d+1), C (((diffP j f).map h).eval k) * binExtP k j := by
  apply Polynomial.funext
  intro x
  let g : K[X] := ∑ j ∈ range (d+1), ((diffP j f).map h) *
    ((descPochhammer K j).comp (C x-X) * C (j.factorial : K)⁻¹)
  have eq : C ((f.map h).eval x) = g := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (show Function.Injective h from h.injective)).mono
    rintro _ ⟨c,rfl⟩
    change (C ((f.map h).eval x)).eval (h c) = g.eval (h c)
    unfold g
    rw [eval_C]
    conv => lhs; rw [newtonP f c d hd,Polynomial.map_sum]
    rw [eval_finsetSum,eval_finsetSum]
    refine sum_congr rfl (fun j _ => ?_)
    simp only [binP,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_comp,descPochhammer_map,
      Polynomial.map_sub,Polynomial.map_X,map_inv₀,map_natCast,eval_mul,eval_comp,eval_sub,eval_X,
      eval_C,eval_map_apply]
  have e := congrArg (Polynomial.eval k) eq
  rw [eval_C] at e
  rw [e]
  simp only [g,binExtP,eval_finsetSum,eval_mul,eval_C,eval_comp,eval_sub,eval_X]

lemma rationalNewtonP : ∀ (n : ℕ) (S : Finset ℕ), admP n S →
  ∀ k : ℚ, polyP S = ∑ j ∈ range (topP S+1), C ((diffP j (polyP S)).eval k) * binP k j := by
  intro n S a k
  apply newtonP
  rcases S.eq_empty_or_nonempty with rfl|h
  · simp [empty_polyP]
  · rw [degree_peakP (adm_goodP a).1 h]; omega

def proofStep3923_25 : Prop := ∀ (n : ℕ) (S : Finset ℕ), admP n S →
    ∀ (K : Type) [Field K] [CharZero K] (k : K),
    (polyP S).map (Rat.castHom K) =
    ∑ j ∈ range (topP S+1), C (((diffP j (polyP S)).map (Rat.castHom K)).eval k) * binExtP k j

theorem prove_proofStep3923_25 : proofStep3923_25 := by
  intro n S a K _ _ k
  apply universalNewtonP
  rcases S.eq_empty_or_nonempty with rfl|h
  · simp [empty_polyP]
  · rw [degree_peakP (adm_goodP a).1 h]; omega

def claim_26 : Prop := ∀ (n : ℕ) (S : Finset ℕ), admP n S → S.Nonempty →
    ∀ j : ℕ, 1 ≤ j → j ≤ topP S-1 → ∃ z : ℤ, 0 < z ∧
      (diffP j (polyP S)).eval (topP S : ℚ) = ↑z

theorem prove_claim_26 : claim_26 := by
  intro n S a h j hj hb
  have hp := forward_posP (adm_goodP a).1 hj (by omega) le_rfl
  obtain ⟨z,hz⟩ := integral_diffP S j ↑(topP S)
  have he : (diffP j (polyP S)).eval (topP S : ℚ) = ↑z := by simpa using hz.symm
  rw [he] at hp
  exact ⟨z,by exact_mod_cast hp,he⟩

noncomputable def realP (f : ℚ[X]) (x : ℝ) : ℝ := f.eval₂ (Rat.castHom ℝ) x

lemma flip_evalP (f : ℚ[X]) (c : ℚ) (i : ℕ) (x : ℚ) :
    (diffP i (f.comp (C c-X))).eval x =
      (-1:ℚ)^i * (diffP i f).eval (c-x-i) := by
  induction i generalizing x with
  | zero => simp [diffP,eval_comp]
  | succ i ih =>
    rw [diff_upP,delta_evalP,ih,ih,diff_upP,delta_evalP,Nat.cast_succ,pow_succ]
    rw [show c-x-(↑i+1)+1 = c-x-i by ring,show c-(x+1)-i = c-x-(↑i+1) by ring]
    ring

lemma flip_originP (S : Finset ℕ) (j i m : ℕ) :
    (diffP i ((diffP j (polyP S)).comp (C (m : ℚ)-X))).eval 0 =
      (-1:ℚ)^i * backP S (i+j) (↑(m+j) : ℚ) := by
  rw [flip_evalP,sub_zero,backP,Nat.cast_add,Nat.cast_add,
    show (m:ℚ)+↑j-(↑i+↑j) = ↑m-↑i by ring]
  simp only [diffP,Function.iterate_add_apply]

lemma rising_nnP (x : ℝ) (h : x ≤ 0) (i : ℕ) :
    0 ≤ (-1:ℝ)^i * realP (binP 0 i) x := by
  have aux (j : ℕ) : 0 ≤ (-1:ℝ)^j * realP (descPochhammer ℚ j) x := by
    induction j with
    | zero => simp [realP]
    | succ j ih =>
      rw [descPochhammer_succ_right,pow_succ]
      unfold realP at ih ⊢
      rw [eval₂_mul,eval₂_sub,eval₂_X,eval₂_natCast]
      convert mul_nonneg ih (sub_nonneg.mpr (h.trans (Nat.cast_nonneg j : (0:ℝ) ≤ j))) using 1
      ring
  unfold realP binP
  rw [eval₂_mul,eval₂_comp,eval₂_C,eval₂_sub,eval₂_X,eval₂_C,map_zero,sub_zero,← mul_assoc]
  exact mul_nonneg (aux i) (by simp)

lemma real_expandP (S : Finset ℕ) (j m d : ℕ) (x : ℝ)
    (hd : ((diffP j (polyP S)).comp (C (m:ℚ)-X)).natDegree ≤ d) :
    realP (diffP j (polyP S)) x =
      ∑ i ∈ range (d+1), (backP S (i+j) (↑(m+j) : ℚ) : ℝ) *
        ((-1:ℝ)^i * realP (binP 0 i) (m-x)) := by
  have e := congrArg (fun f => realP f (↑m-x)) (newtonP _ 0 d hd)
  dsimp only [realP] at e
  rw [eval₂_comp,eval₂_sub,eval₂_C,eval₂_X,map_natCast,sub_sub_cancel,eval₂_finsetSum] at e
  unfold realP
  rw [e]
  apply sum_congr rfl
  intro i _
  rw [eval₂_mul,eval₂_C,flip_originP,map_mul,map_pow,map_neg,map_one]
  change _ * (↑(backP S (i+j) (↑(m+j) : ℚ)) : ℝ) * _ = _
  ring

lemma real_nnP (S : Finset ℕ) (j : ℕ) {x : ℝ} (hx : (topP S : ℝ) ≤ x) :
    0 ≤ realP (diffP j (polyP S)) x := by
  rw [real_expandP S j (topP S) _ x le_rfl]
  exact sum_nonneg (fun i _ => mul_nonneg
    (by exact_mod_cast back_geP S (i+j) (topP S+j) (by omega)) (rising_nnP _ (by linarith) i))

lemma real_posP {S : Finset ℕ} (g : goodP S) {j : ℕ}
    (hj : 1 ≤ j) (h : j < topP S) {x : ℝ} (hx : (topP S : ℝ) ≤ x) :
    0 < realP (diffP j (polyP S)) x := by
  rw [real_expandP S j (topP S) _ x le_rfl]
  apply sum_pos'
  · exact fun i _ => mul_nonneg (by exact_mod_cast back_geP S (i+j) (topP S+j) (by omega))
      (rising_nnP _ (by linarith) i)
  · refine ⟨0,mem_range.mpr (by omega),?_⟩
    rw [zero_add]
    apply mul_pos
    · exact_mod_cast back_posP g hj h (by omega : topP S ≤ topP S+j)
    · simp [realP,binP]

lemma real_aboveP {S : Finset ℕ} (g : goodP S) {x : ℝ} (hx : (topP S : ℝ) < x) :
    0 < realP (polyP S) x := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simp [empty_polyP,realP]
  have hm := g.1 _ (top_memP hs)
  let d := ((diffP 0 (polyP S)).comp (C (topP S : ℚ)-X)).natDegree
  change 0 < realP (diffP 0 (polyP S)) x
  rw [real_expandP S 0 (topP S) (d+1) x (Nat.le_succ _)]
  apply sum_pos'
  · exact fun i _ => mul_nonneg (by exact_mod_cast back_geP S (i+0) (topP S+0) (by omega))
      (rising_nnP _ (by linarith) i)
  · refine ⟨1,mem_range.mpr (by omega),?_⟩
    apply mul_pos
    · exact_mod_cast back_posP g (by omega : 1 ≤ 1+0) (by omega) (by omega : topP S ≤ topP S+0)
    · simp [realP,binP]
      linarith

def realPositiveP : Prop := ∀ (n : ℕ) (S : Finset ℕ), admP n S → S.Nonempty →
  (∀ j : ℕ, 1 ≤ j → j ≤ topP S-1 → ∀ k : ℝ, (topP S : ℝ) ≤ k →
    0 < realP (diffP j (polyP S)) k) ∧ diffP (topP S) (polyP S) = 0

theorem prove_realPositiveP : realPositiveP := by
  intro n S a hs
  have g := (adm_goodP a).1
  have hm := g.1 _ (top_memP hs)
  exact ⟨fun _ hj h _ hk => real_posP g hj (by omega) hk,vanishP S (by omega) le_rfl⟩

def claim_27 : Prop := ∀ (n : ℕ) (S : Finset ℕ), admP n S → S.Nonempty →
  (∀ j : ℕ, 1 ≤ j → j ≤ topP S-1 → ∀ k : ℕ, topP S ≤ k →
    0 < realP (diffP j (polyP S)) k) ∧ diffP (topP S) (polyP S) = 0

theorem prove_claim_27 : claim_27 := by
  intro n S a hs
  have h := prove_realPositiveP n S a hs
  exact ⟨fun j hj hb k hk => h.1 j hj hb k (by exact_mod_cast hk),h.2⟩

def realStrictP : Prop := ∀ (n : ℕ) (S : Finset ℕ), admP n S →
    ∀ k : ℝ, (topP S : ℝ) < k → 0 < realP (polyP S) k

theorem prove_realStrictP : realStrictP := by
  intro n S a k hk
  exact real_aboveP (adm_goodP a).1 hk

def proofStep3923_28 : Prop := ∀ (n : ℕ) (S : Finset ℕ), admP n S →
    ∀ k : ℕ, topP S < k → 0 < realP (polyP S) k

theorem prove_proofStep3923_28 : proofStep3923_28 := by
  intro n S a k hk
  exact prove_realStrictP n S a k (by exact_mod_cast hk)

def claim_29 : Prop := ∀ (n : ℕ) (S : Finset ℕ), admP n S → S.Nonempty →
   ∀ i ∈ S, topP (shiftP S i) < topP S ∧ topP (hatP S i) < topP S ∧
   (i ≠ topP S → (polyP (hatP S i)).degree = ↑(topP S-2)) ∧
   (polyP (hatP S i)).degree < (polyP S).degree ∧
   (polyP (shiftP S i)).degree < (polyP S).degree

theorem prove_claim_29 : claim_29 := by
  intro n S a hs i hi
  have g := (adm_goodP a).1
  have hm := g.1 _ (top_memP hs)
  have eg := good_hatP g hi
  have ht := top_hatP g hi
  have st := top_shP g hi
  have he : topP (shiftP S i) < topP S := by omega
  have hb (T : Finset ℕ) (lt : topP T < topP S) : (polyP T).degree < (polyP S).degree := by
    rw [prove_claim_23 n S a hs]
    by_cases gt : goodP T
    · rcases T.eq_empty_or_nonempty with rfl|th
      · rw [empty_polyP,degree_one]
        exact_mod_cast (by omega : 0 < topP S-1)
      · rw [degree_eq_natDegree (poly_neP gt),degree_peakP gt th]
        exact_mod_cast (by omega : topP T-1 < topP S-1)
    · rw [bad_polyP gt,degree_zero]; exact WithBot.bot_lt_coe _
  refine ⟨he,ht,fun h => ?_,hb _ ht,hb _ he⟩
  have v := top_hat_otherP g hi h
  have hh : (hatP S i).Nonempty := by
    by_contra! e
    rw [e,show topP ∅ = 0 by simp [topP]] at v; omega
  rw [degree_eq_natDegree (poly_neP eg),degree_peakP eg hh,v,Nat.sub_sub]

def realSummandsP : Prop := ∀ (n : ℕ) (S : Finset ℕ), admP n S → S.Nonempty →
  ∀ j : ℕ, 1 ≤ j → j ≤ topP S-1 → ∀ k : ℝ, (topP S : ℝ) ≤ k →
    (∀ i ∈ S, 0 ≤ realP (diffP (j-1) (polyP (shiftP S i))) k) ∧
    0 ≤ realP (diffP (j-1) (polyP (hatP S (topP S)))) k ∧
    (∀ i ∈ S, i ≠ topP S → 0 < realP (diffP (j-1) (polyP (hatP S i))) k)

theorem prove_realSummandsP : realSummandsP := by
  intro n S a hs j hj hb k hk
  have g := (adm_goodP a).1
  have hm := g.1 _ (top_memP hs)
  have hx (T : Finset ℕ) (ht : topP T < topP S) : (topP T : ℝ) < k :=
    lt_of_lt_of_le (by exact_mod_cast ht) hk
  refine ⟨fun i hi => real_nnP _ _ (hx _ (by rw [top_shP g hi]; omega)).le,
    real_nnP _ _ (hx _ (top_hatP g (top_memP hs))).le,fun i hi he => ?_⟩
  have h := hx _ (top_hatP g hi)
  have hg := good_hatP g hi
  by_cases hj1 : j = 1
  · subst j; exact real_aboveP hg h
  exact real_posP hg (by omega) (by rw [top_hat_otherP g hi he]; omega) h.le

def claim_30 : Prop := ∀ (n : ℕ) (S : Finset ℕ), admP n S → S.Nonempty →
  ∀ j : ℕ, 1 ≤ j → j ≤ topP S-1 → ∀ k : ℕ, topP S ≤ k →
    (∀ i ∈ S, 0 ≤ realP (diffP (j-1) (polyP (shiftP S i))) k) ∧
    0 ≤ realP (diffP (j-1) (polyP (hatP S (topP S)))) k ∧
    (∀ i ∈ S, i ≠ topP S → 0 < realP (diffP (j-1) (polyP (hatP S i))) k)

theorem prove_claim_30 : claim_30 := by
  intro n S a hs j hj hb k hk
  exact prove_realSummandsP n S a hs j hj hb k (by exact_mod_cast hk)

lemma same_deltaP {f g : ℚ[X]} (e : deltaP f = deltaP g)
    (c : ℚ) (v : f.eval c = g.eval c) : f = g := by
  apply ext_tailP c 0
  intro n _
  induction n with
  | zero => simpa using v
  | succ n ih =>
    have he := congrArg (Polynomial.eval (c+n)) e
    rw [delta_evalP,delta_evalP,ih (Nat.zero_le _)] at he
    rw [Nat.cast_succ,← add_assoc]
    linarith

def claim_31 : Prop := polyP {2} = X-2 ∧ deltaP (polyP {2}) = 1 ∧
  (∀ x : ℝ, 0 < realP (deltaP (polyP {2})) x) ∧ diffP 2 (polyP {2}) = 0

theorem prove_claim_31 : claim_31 := by
  have g : goodP {2} := by simp [goodP]
  have s : shiftP {2} 2 = {1} := by decide +kernel
  have h : hatP {2} 2 = ∅ := by decide +kernel
  have bad : ¬goodP {1} := by simp [goodP]
  have d : deltaP (polyP {2}) = 1 := by
    rw [delta_polyP g,rhsP,sum_singleton,sum_singleton,s,h,bad_polyP bad,empty_polyP,zero_add]
  refine ⟨?_,d,fun x => by simp [d,realP],vanishP _ (by decide) (by decide)⟩
  apply same_deltaP _ (topP {2} : ℚ)
  · rw [poly_atP (singleton_nonempty 2)]; simp [topP]
  · rw [d]
    apply Polynomial.funext
    intro x; simp [delta_evalP]

def claim_32 : Prop := ∀ (A R M : Type) [AddCommMonoid A] [One A]
    [Ring R] [AddCommGroup M] [Module R M],
    (∀ (f g : A → M) (a : R), fwdDiff 1 (a • f + g) = a • fwdDiff 1 f + fwdDiff 1 g) ∧
    ∀ (f : A → M) (j : ℕ) (x : A), (fwdDiff 1)^[j+1] f x =
      (fwdDiff 1)^[j] f (x+1) - (fwdDiff 1)^[j] f x

theorem prove_claim_32 : claim_32 := by
  intro A R M _ _ _ _ _
  constructor
  · intro f g a
    rw [fwdDiff_add]
    congr 1
    funext x
    simp [fwdDiff,smul_sub]
  · intro f j x
    rw [Function.iterate_succ_apply']
    rfl

noncomputable def reflP (T : Finset ℕ) (m j : ℕ) (x : ℚ) :=
  backP T 0 x - backP T j x - backP T (m-j) x

lemma refl_zeroP {T : Finset ℕ} {m : ℕ} (hm : 1 ≤ m) (ht : topP T < m) :
    reflP T m 0 ↑m = 0 := by
  rw [reflP,Nat.sub_zero,back_vanishP T hm ht.le,sub_self,sub_zero]

lemma refl_symP (T : Finset ℕ) {m j : ℕ} (hj : j ≤ m) (x : ℚ) :
    reflP T m j x = reflP T m (m-j) x := by
  rw [reflP,reflP,Nat.sub_sub_self hj]
  ring

lemma refl_stepP (T : Finset ℕ) {m j : ℕ} (hj : j ≤ m) (x : ℚ) :
    reflP T (m+1) (j+1) (x+1) =
    reflP T (m+1) j (x+1) + backP T j x - backP T (m-j) x := by
  simp only [reflP,Nat.add_sub_add_right,show m+1-j = m-j+1 by omega,
    back_nextP T (m-j) x,back_nextP T j x]
  ring

lemma refl_jumpP {T : Finset ℕ} (g : goodP T) (m j : ℕ) (x : ℚ) :
    reflP T m j (x+1) =
    reflP T m j x + (∑ i ∈ T, reflP (shiftP T i) m j x) +
        (∑ i ∈ T, reflP (hatP T i) m j x) := by
  have e (r : ℕ) := (back_nextP T r x).symm.trans (back_jumpP g r x)
  simp only [reflP,sum_sub_distrib]
  linear_combination e 0 - e j - e (m-j)

lemma subgoodP {S T : Finset ℕ} (g : goodP S) (h : T ⊆ S) : goodP T :=
  ⟨fun _ hi => g.1 _ (h hi),fun _ hi e => g.2 _ (h hi) (h e)⟩

lemma sepP {T : Finset ℕ} {m : ℕ} (g : goodP (insert (m+1) T)) (ht : topP T < m+1) :
    topP T < m := by
  have hm := g.1 (m+1) (mem_insert_self _ _)
  rcases T.eq_empty_or_nonempty with rfl|h
  · rw [show topP ∅ = 0 by simp [topP]]; omega
  by_contra! he
  have hn : m ∈ T := by rw [← show topP T = m by omega]; exact top_memP h
  exact g.2 m (mem_insert_of_mem hn) (mem_insert_self _ _)

lemma good_insertP {T : Finset ℕ} {m : ℕ} (g : goodP T) (ht : topP T < m) :
    goodP (insert (m+1) T) := by
  constructor
  · intro i hi
    rcases mem_insert.mp hi with rfl|h
    · omega
    exact g.1 _ h
  · intro i hi h
    rcases mem_insert.mp hi with hi|hi <;> rcases mem_insert.mp h with h|h
    · omega
    · have := le_topP h; omega
    · have := le_topP hi; omega
    · exact g.2 _ hi h

lemma reflect_boundaryP {T : Finset ℕ} {m : ℕ} (h : topP T ≤ m)
    (symm : ∀ j ≤ m, backP T j ↑m = backP T (m-j) ↑m) :
    ∀ j ≤ m+1, reflP T (m+1) j ↑(m+1) = 0 := by
  intro j hj
  induction j with
  | zero => exact refl_zeroP (by omega) (by omega)
  | succ j ih =>
    rw [Nat.cast_succ,refl_stepP T (by omega : j ≤ m),symm j (by omega),add_sub_cancel_right]
    rw [← Nat.cast_succ]
    exact ih (by omega)

lemma shift_insertP {T : Finset ℕ} {i m : ℕ} (hi : i ≤ m+1) :
    shiftP (insert (m+1) T) i = insert m (shiftP T i) := by
  unfold shiftP; rw [image_insert]; simp [lowerP,hi]

lemma hat_insertP {T : Finset ℕ} {i m : ℕ} (hi : i < m+1) :
    hatP (insert (m+1) T) i = insert m (hatP T i) := by
  rw [hatP,erase_insert_of_ne hi.ne',shift_insertP hi.le]; rfl

lemma reflect_insideP {T : Finset ℕ} {m : ℕ} (ht : topP T < m)
    (g : goodP T) (ih : ∀ U : Finset ℕ, topP U < m → ∀ j ≤ m,
      backP (insert m U) j ↑m = reflP U m j ↑m) :
    ∀ j ≤ m+1, backP (insert (m+1) T) j ↑(m+1) = reflP T (m+1) j ↑(m+1) := by
  have hn : m+1 ∉ T := fun h => by have := le_topP h; omega
  have hs : topP (insert (m+1) T) = m+1 := by
    have e : T.sup id ≤ m+1 := by change topP T ≤ _; omega
    simp [topP,sup_insert,sup_eq_left.mpr e]
  have hm (i : ℕ) (hi : i ∈ T) : i < m+1 := by have := le_topP hi; omega
  have a : shiftP (insert (m+1) T) (m+1) = insert m T := by
    rw [shift_insertP le_rfl,shift_eqP hm]
  have b : hatP (insert (m+1) T) (m+1) = T := by
    rw [hatP,erase_insert hn,shift_eqP hm]
  intro j hj
  cases j with
  | zero =>
    rw [back0P,refl_zeroP (by omega) (by omega)]
    have := poly_atP (insert_nonempty (m+1) T)
    rwa [hs] at this
  | succ j =>
    have j' : j ≤ m := by omega
    have e1 : (∑ i ∈ T, backP (shiftP (insert (m+1) T) i) j ↑m) =
        ∑ i ∈ T, reflP (shiftP T i) m j ↑m := by
      apply sum_congr rfl
      intro i hi
      rw [shift_insertP (hm i hi).le,ih _ (by rw [top_shP g hi]; omega) j j']
    have e2 : (∑ i ∈ T, backP (hatP (insert (m+1) T) i) j ↑m) =
        ∑ i ∈ T, reflP (hatP T i) m j ↑m := by
      apply sum_congr rfl
      intro i hi
      rw [hat_insertP (hm i hi),ih _ ((top_hatP g hi).trans ht) j j']
    rw [Nat.cast_succ,back_jumpP (good_insertP g ht),sum_insert hn,sum_insert hn,
      a,b,ih T ht j j',e1,e2]
    have e := refl_jumpP g m j (m : ℚ)
    rw [show reflP T (m+1) (j+1) (↑m+1) = reflP T m j (↑m+1) + backP T j ↑m by
      simp only [reflP,Nat.add_sub_add_right,back_nextP T j (m:ℚ)]; ring,e]
    ring

lemma reflectedP (m : ℕ) (T : Finset ℕ) (ht : topP T < m) :
    ∀ j ≤ m, backP (insert m T) j ↑m = reflP T m j ↑m := by
  induction m generalizing T with
  | zero => omega
  | succ m ih =>
    by_cases g : goodP T
    · by_cases h : topP T < m
      · exact reflect_insideP h g ih
      have he : topP T = m := by omega
      have gb : ¬goodP (insert (m+1) T) := fun a => h (sepP a ht)
      have sym : ∀ j ≤ m, backP T j ↑m = backP T (m-j) ↑m := by
        intro j hj
        by_cases hm : m = 0
        · have : j = 0 := by omega
          rw [this,hm]
        have hmem : m ∈ T := by
          rw [← he]
          apply top_memP
          by_contra! hz
          rw [hz,show topP ∅ = 0 by simp [topP]] at he; omega
        have lt : topP (T.erase m) < m := by
          rcases (T.erase m).eq_empty_or_nonempty with hz|hu
          · rw [hz,show topP ∅ = 0 by simp [topP]]; omega
          obtain ⟨hne,hin⟩ := mem_erase.mp (top_memP hu)
          have := le_topP hin; omega
        have e := ih (T.erase m) lt
        rw [insert_erase hmem] at e
        rw [e j hj,e _ (by omega),refl_symP _ hj]
      intro j hj
      rw [back_badP gb,reflect_boundaryP (Nat.le_of_lt_succ ht) sym j hj]
    · have gb : ¬goodP (insert (m+1) T) := fun a => g (subgoodP a (subset_insert _ _))
      intro j _
      simp [back_badP gb,reflP,back_badP g]

lemma reflect_curveP (T : Finset ℕ) {j m : ℕ} (h : j ≤ m) (x : ℚ) :
    2 * reflP T (m+2) (j+1) (x+1+1) - reflP T (m+2) j (x+1+1) -
    reflP T (m+2) (j+2) (x+1+1) = backP T j x + backP T (m-j) x := by
  have e1 := refl_stepP T (show j ≤ m+1 by omega) (x+1)
  have e2 := refl_stepP T (show j+1 ≤ m+1 by omega) (x+1)
  rw [Nat.add_sub_add_right] at e2
  rw [show m+1-j = m-j+1 by omega] at e1
  linear_combination e1 - e2 - back_nextP T (m-j) x - back_nextP T j x

def concaveBackP (S : Finset ℕ) (k : ℕ) : Prop :=
  ∀ j : ℕ, backP S j ↑k * backP S (j+2) ↑k ≤ (backP S (j+1) ↑k)^2

lemma centralP {S : Finset ℕ} (g : goodP S) (h : S.Nonempty) :
    concaveBackP S (topP S) := by
  have hm := g.1 _ (top_memP h)
  let m := topP S-2
  let T := S.erase (topP S)
  have e : topP S = m+2 := by unfold m; omega
  have eq : insert (m+2) T = S := by rw [← e]; exact insert_erase (top_memP h)
  have lt : topP T < m+2 := by
    rcases T.eq_empty_or_nonempty with hz|hu
    · rw [hz,show topP ∅ = 0 by simp [topP]]; omega
    have he : topP T ∈ S.erase (topP S) := top_memP hu
    obtain ⟨hne,hin⟩ := mem_erase.mp he
    have := le_topP hin; omega
  have b : topP T ≤ m := Nat.le_of_lt_succ (sepP (by rwa [eq]) lt)
  have form := reflectedP (m+2) T lt
  rw [eq] at form
  intro j
  rw [e]
  by_cases hj : j ≤ m
  · have hv := reflect_curveP T hj (m : ℚ)
    rw [← Nat.cast_succ,← Nat.cast_succ,← form (j+1) (by omega),
      ← form j (by omega),← form (j+2) (by omega)] at hv
    have h1 := back_geP T j m b
    have h2 := back_geP T (m-j) m b
    have a := back_geP S j (m+2) e.le
    have c := back_geP S (j+2) (m+2) e.le
    have hc : backP S j ↑(m+2) + backP S (j+2) ↑(m+2) ≤ 2 * backP S (j+1) ↑(m+2) :=
      by linarith
    have hs := pow_le_pow_left₀ (add_nonneg a c) hc 2
    nlinarith only [hs,sq_nonneg (backP S j ↑(m+2) - backP S (j+2) ↑(m+2))]
  · rw [back_vanishP S (by omega : 1 ≤ j+2) (by omega),mul_zero]
    exact sq_nonneg _

lemma back_addP (S : Finset ℕ) (j k : ℕ) :
    backP S j ↑(k+1) = backP S j ↑k + backP S (j+1) ↑(k+1) := by
  rw [Nat.cast_succ,back_nextP]
  ring

lemma transferP {S : Finset ℕ} (g : goodP S) {k : ℕ} (b : topP S ≤ k)
    (h : concaveBackP S k) (j : ℕ) :
    backP S j ↑k * backP S (j+2) ↑(k+1) ≤ backP S (j+1) ↑k * backP S (j+1) ↑(k+1) := by
  by_cases hj : topP S ≤ j+2
  · rw [back_vanishP S (by omega : 1 ≤ j+2) hj,mul_zero]
    exact mul_nonneg (back_geP _ _ _ b) (back_geP _ _ _ (by omega))
  have ih := transferP g b h (j+1)
  have e : backP S (j+1) ↑k * backP S (j+2) ↑(k+1) ≤
      backP S (j+2) ↑k * backP S (j+1) ↑(k+1) := by
    rw [back_addP S (j+1) k,back_addP S (j+2) k] at *
    linarith only [ih]
  have p := back_posP g (by omega : 1 ≤ j+1) (by omega) b
  apply le_of_mul_le_mul_left _ p
  have e1 := mul_le_mul_of_nonneg_left e (back_geP S j k b)
  have e2 := mul_le_mul_of_nonneg_right (h j) (back_geP S (j+1) (k+1) (by omega))
  linarith only [e1,e2]
termination_by topP S - j

lemma propagatedP {S : Finset ℕ} (g : goodP S) (hs : S.Nonempty)
    {k : ℕ} (b : topP S ≤ k) : concaveBackP S k := by
  induction k, b using Nat.le_induction with
  | base => exact centralP g hs
  | succ k b ih =>
    intro j
    have e := transferP g b ih j
    rw [back_addP S j k,back_addP S (j+1) k] at *
    linarith only [e]

noncomputable def coefP (S : Finset ℕ) (j : ℕ) := (diffP j (polyP S)).eval (topP S : ℚ)

def logConcaveP (S : Finset ℕ) : Prop :=
  ∀ j : ℕ, coefP S j * coefP S (j+2) ≤ (coefP S (j+1))^2

lemma coef_backP (S : Finset ℕ) (j : ℕ) : coefP S j = backP S j ↑(topP S+j) := by
  rw [coefP,forward_backP,Nat.cast_add]

lemma log_concaveP {S : Finset ℕ} (g : goodP S) (hs : S.Nonempty) :
    logConcaveP S := by
  intro j
  let k := topP S+j
  have b : topP S ≤ k+1 := by unfold k; omega
  have e := transferP g b (propagatedP g hs b) j
  rw [coef_backP,coef_backP,coef_backP,← Nat.add_assoc,← Nat.add_assoc]
  change backP S j ↑k * backP S (j+2) ↑(k+1+1) ≤ (backP S (j+1) ↑(k+1)) ^ 2
  rw [back_addP S (j+1) (k+1),back_addP S j k] at e
  linarith only [e]

def logConcaveTableP (S : Finset ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ topP S - 1 →
    coefP S (j - 1) * coefP S (j + 1) ≤ (coefP S j)^2

lemma tableConcaveP {S : Finset ℕ} (h : logConcaveP S) : logConcaveTableP S := by
  intro j hj _
  have e := h (j-1)
  rw [show j-1+2 = j+1 by omega, show j-1+1 = j by omega] at e
  exact e

def claim_33 : Prop := ∀ (n : ℕ) (S : Finset ℕ), admP n S → S.Nonempty →
    topP S ≤ 20 → logConcaveTableP S

theorem prove_claim_33 : claim_33 := by
  intro n S a h _
  exact tableConcaveP (log_concaveP (adm_goodP a).1 h)

def claim_34 : Prop := ∀ (n : ℕ) (S : Finset ℕ), admP n S → S.Nonempty → logConcaveTableP S

theorem prove_claim_34 : claim_34 := by
  intro n S a h
  exact tableConcaveP (log_concaveP (adm_goodP a).1 h)

def unimodalP (S : Finset ℕ) : Prop :=
  ∃ t : ℕ, 1 ≤ t ∧ t < topP S ∧
    (∀ i : ℕ, 1 ≤ i → i < t → coefP S i ≤ coefP S (i+1)) ∧
    (∀ i : ℕ, t ≤ i → i+1 < topP S → coefP S (i+1) ≤ coefP S i)

def claim_35 : Prop := ∀ (n : ℕ) (S : Finset ℕ), admP n S → S.Nonempty →
    (∀ j : ℕ, 1 ≤ j → j ≤ topP S-1 → 0 < coefP S j) →
    logConcaveTableP S → unimodalP S

theorem prove_claim_35 : claim_35 := by
  intro n S a h pos lc
  have g := (adm_goodP a).1
  have hm := g.1 _ (top_memP h)
  have hp (i : ℕ) (hi : 1 ≤ i) (hb : i < topP S) : 0 < coefP S i :=
    pos i hi (by omega)
  by_cases he : ∃ i : ℕ, 1 ≤ i ∧ i+1 < topP S ∧ coefP S (i+1) < coefP S i
  · obtain ⟨hl,hr,hd⟩ := Nat.find_spec he
    refine ⟨Nat.find he,hl,by omega,?_,?_⟩
    · intro i hi ht
      exact le_of_not_gt (fun hh => Nat.find_min he ht ⟨hi,by omega,hh⟩)
    · intro i ht hi
      suffices coefP S (i+1) < coefP S i from this.le
      induction i, ht using Nat.le_induction with
      | base => exact hd
      | succ j hj ih =>
        have h₁ := ih (by omega)
        have h₂ := mul_lt_mul_of_pos_right h₁ (hp (j+2) (by omega) hi)
        have h₃ := lc (j+1) (by omega) (by omega)
        rw [Nat.add_sub_cancel] at h₃
        rw [sq] at h₃
        exact lt_of_mul_lt_mul_left (h₂.trans_le h₃) (hp (j+1) (by omega) (by omega)).le
  · exact ⟨topP S-1,by omega,by omega,fun i hi _ => le_of_not_gt
      (fun h' => he ⟨i,hi,by omega,h'⟩),fun _ _ _ => by omega⟩

def claim_36 : Prop := ∀ (K : Type) [Field K] [CharZero K] (f : K[X]),
  0 < f.natDegree → (f.comp (X+1)-f).degree = ↑(f.natDegree-1)

theorem prove_claim_36 : claim_36 := by
  intro K _ _ f h
  let g := f.comp (X+1) - f
  have nz (q : K[X]) (nq : q ≠ 0) : (fwdDiff 1)^[q.natDegree] (fun x => q.eval x) ≠ 0 := by
    intro eq
    have e := congrFun ((Polynomial.fwdDiff_iter_degree_eq_factorial q).symm.trans eq) 0
    have hm : q.leadingCoeff * (q.natDegree.factorial : K) = 0 := by simpa using e
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr nq) (by exact_mod_cast Nat.factorial_ne_zero _) hm
  have eq (j : ℕ) : (fwdDiff 1)^[j] (fun x => g.eval x) =
      (fwdDiff 1)^[j+1] (fun x => f.eval x) := by
    rw [Function.iterate_succ_apply]
    congr 1
    funext x
    simp [g,fwdDiff,eval_comp]
  have hf := nz f (by rintro rfl; simp at h)
  rw [← Nat.sub_add_cancel h,← eq] at hf
  have ng : g ≠ 0 := by
    intro z
    apply hf
    simp only [z, eval_zero]
    exact Function.iterate_fixed (f := fwdDiff (1 : K)) (by funext x; simp [fwdDiff]) _
  have lo : f.natDegree-1 ≤ g.natDegree := by
    by_contra! e
    exact hf (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt e)
  have hi : g.natDegree < f.natDegree := by
    by_contra! e
    exact nz g ng ((eq _).trans (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (Nat.lt_succ_of_le e)))
  exact (degree_eq_natDegree ng).trans (by rw [show g.natDegree = f.natDegree-1 by omega])

lemma back_fourP :
    backP {4} 0 4 = 0 ∧ backP {4} 1 4 = 1 ∧ backP {4} 2 4 = 1 ∧ backP {4} 3 4 = 1 := by
  have e := reflectedP 4 ∅ (by decide)
  norm_num at e
  rw [e 0 (by decide),e 1 (by decide),e 2 (by decide),e 3 (by decide)]
  norm_num [reflP,back0P,empty_polyP,back_emptyP]

lemma back_four6P :
    backP {4} 0 6 = 9 ∧ backP {4} 1 6 = 6 ∧ backP {4} 2 6 = 3 ∧ backP {4} 3 6 = 1 ∧
    backP {4} 4 6 = 0 ∧ backP {4} 5 6 = 0 ∧ backP {4} 6 6 = 0 := by
  have z (i : ℕ) (h : 4 ≤ i) (x : ℚ) : backP {4} i x = 0 :=
    back_vanishP _ (by omega) (by simpa [topP]) _
  have e (j : ℕ) : backP {4} j 5 = backP {4} j 4 + backP {4} (j+1) 5 := by
    simpa using back_addP {4} j 4
  have ee (j : ℕ) : backP {4} j 6 = backP {4} j 5 + backP {4} (j+1) 6 := by
    simpa using back_addP {4} j 5
  obtain ⟨h0,h1,h2,h3⟩ := back_fourP
  rw [ee 0,ee 1,ee 2,ee 3,z 4 le_rfl,z 5 (by decide),z 6 (by decide),
    e 0,e 1,e 2,e 3,z 4 le_rfl,h0,h1,h2,h3]
  norm_num

lemma back_sixP :
    backP {4,6} 0 6 = 0 ∧ backP {4,6} 1 6 = 3 ∧ backP {4,6} 2 6 = 6 ∧
    backP {4,6} 3 6 = 7 ∧ backP {4,6} 4 6 = 6 ∧ backP {4,6} 5 6 = 3 := by
  have e := reflectedP 6 {4} (by decide)
  rw [show insert 6 ({4} : Finset ℕ) = {4,6} by decide +kernel] at e
  norm_num at e
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := back_four6P
  rw [e 0 (by decide),e 1 (by decide),e 2 (by decide),e 3 (by decide),e 4 (by decide),e 5 (by decide)]
  norm_num [reflP,h0,h1,h2,h3,h4,h5,h6]

noncomputable def valP (j k : ℕ) := (diffP j (polyP {4,6})).eval (k : ℚ)

lemma inc_valP (j k : ℕ) : valP j (k+1) = valP j k + valP (j+1) k := by
  simp only [valP,Nat.cast_succ,diff_upP,delta_evalP]
  ring

lemma dec_valP (j k : ℕ) : valP j k = valP j (k+1) - valP (j+1) k := by
  rw [inc_valP,add_sub_cancel_right]

lemma diagP :
    valP 0 6 = 0 ∧ valP 1 5 = 3 ∧ valP 2 4 = 6 ∧ valP 3 3 = 7 ∧
    valP 4 2 = 6 ∧ valP 5 1 = 3 := by
  have h := back_sixP
  norm_num [backP] at h
  norm_num [valP]
  exact h

lemma val6P (k : ℕ) : valP 6 k = 0 := by
  rw [valP,vanishP _ (by decide) (by decide),eval_zero]

lemma table5P :
    valP 5 0 = 3 ∧ valP 5 1 = 3 ∧ valP 5 2 = 3 ∧ valP 5 3 = 3 ∧ valP 5 4 = 3 ∧ valP 5 5 = 3 ∧ valP 5 6 = 3 := by
  have h1 := diagP.2.2.2.2.2
  have h0 : valP 5 0 = 3 := by rw [dec_valP 5 0,h1,val6P]; norm_num
  have h2 : valP 5 2 = 3 := by rw [inc_valP 5 1,h1,val6P]; norm_num
  have h3 : valP 5 3 = 3 := by rw [inc_valP 5 2,h2,val6P]; norm_num
  have h4 : valP 5 4 = 3 := by rw [inc_valP 5 3,h3,val6P]; norm_num
  have h5 : valP 5 5 = 3 := by rw [inc_valP 5 4,h4,val6P]; norm_num
  have h6 : valP 5 6 = 3 := by rw [inc_valP 5 5,h5,val6P]; norm_num
  exact ⟨h0,h1,h2,h3,h4,h5,h6⟩

lemma table4P :
    valP 4 0 = 0 ∧ valP 4 1 = 3 ∧ valP 4 2 = 6 ∧ valP 4 3 = 9 ∧ valP 4 4 = 12 ∧ valP 4 5 = 15 ∧ valP 4 6 = 18 := by
  have h2 := diagP.2.2.2.2.1
  obtain ⟨d0,d1,d2,d3,d4,d5,_⟩ := table5P
  have h1 : valP 4 1 = 3 := by rw [dec_valP 4 1,h2,d1]; norm_num
  have h0 : valP 4 0 = 0 := by rw [dec_valP 4 0,h1,d0]; norm_num
  have h3 : valP 4 3 = 9 := by rw [inc_valP 4 2,h2,d2]; norm_num
  have h4 : valP 4 4 = 12 := by rw [inc_valP 4 3,h3,d3]; norm_num
  have h5 : valP 4 5 = 15 := by rw [inc_valP 4 4,h4,d4]; norm_num
  have h6 : valP 4 6 = 18 := by rw [inc_valP 4 5,h5,d5]; norm_num
  exact ⟨h0,h1,h2,h3,h4,h5,h6⟩

lemma table3P :
    valP 3 0 = -2 ∧ valP 3 1 = -2 ∧ valP 3 2 = 1 ∧ valP 3 3 = 7 ∧ valP 3 4 = 16 ∧ valP 3 5 = 28 ∧ valP 3 6 = 43 := by
  have h3 := diagP.2.2.2.1
  obtain ⟨d0,d1,d2,d3,d4,d5,_⟩ := table4P
  have h2 : valP 3 2 = 1 := by rw [dec_valP 3 2,h3,d2]; norm_num
  have h1 : valP 3 1 = -2 := by rw [dec_valP 3 1,h2,d1]; norm_num
  have h0 : valP 3 0 = -2 := by rw [dec_valP 3 0,h1,d0]; norm_num
  have h4 : valP 3 4 = 16 := by rw [inc_valP 3 3,h3,d3]; norm_num
  have h5 : valP 3 5 = 28 := by rw [inc_valP 3 4,h4,d4]; norm_num
  have h6 : valP 3 6 = 43 := by rw [inc_valP 3 5,h5,d5]; norm_num
  exact ⟨h0,h1,h2,h3,h4,h5,h6⟩

lemma table2P :
    valP 2 0 = 2 ∧ valP 2 1 = 0 ∧ valP 2 2 = -2 ∧ valP 2 3 = -1 ∧ valP 2 4 = 6 ∧ valP 2 5 = 22 ∧ valP 2 6 = 50 := by
  have h4 := diagP.2.2.1
  obtain ⟨d0,d1,d2,d3,d4,d5,_⟩ := table3P
  have h3 : valP 2 3 = -1 := by rw [dec_valP 2 3,h4,d3]; norm_num
  have h2 : valP 2 2 = -2 := by rw [dec_valP 2 2,h3,d2]; norm_num
  have h1 : valP 2 1 = 0 := by rw [dec_valP 2 1,h2,d1]; norm_num
  have h0 : valP 2 0 = 2 := by rw [dec_valP 2 0,h1,d0]; norm_num
  have h5 : valP 2 5 = 22 := by rw [inc_valP 2 4,h4,d4]; norm_num
  have h6 : valP 2 6 = 50 := by rw [inc_valP 2 5,h5,d5]; norm_num
  exact ⟨h0,h1,h2,h3,h4,h5,h6⟩

lemma table1P :
    valP 1 0 = -2 ∧ valP 1 1 = 0 ∧ valP 1 2 = 0 ∧ valP 1 3 = -2 ∧ valP 1 4 = -3 ∧ valP 1 5 = 3 ∧ valP 1 6 = 25 := by
  have h5 := diagP.2.1
  obtain ⟨d0,d1,d2,d3,d4,d5,_⟩ := table2P
  have h4 : valP 1 4 = -3 := by rw [dec_valP 1 4,h5,d4]; norm_num
  have h3 : valP 1 3 = -2 := by rw [dec_valP 1 3,h4,d3]; norm_num
  have h2 : valP 1 2 = 0 := by rw [dec_valP 1 2,h3,d2]; norm_num
  have h1 : valP 1 1 = 0 := by rw [dec_valP 1 1,h2,d1]; norm_num
  have h0 : valP 1 0 = -2 := by rw [dec_valP 1 0,h1,d0]; norm_num
  have h6 : valP 1 6 = 25 := by rw [inc_valP 1 5,h5,d5]; norm_num
  exact ⟨h0,h1,h2,h3,h4,h5,h6⟩

lemma table0P :
    valP 0 0 = 4 ∧ valP 0 1 = 2 ∧ valP 0 2 = 2 ∧ valP 0 3 = 2 ∧ valP 0 4 = 0 ∧ valP 0 5 = -3 ∧ valP 0 6 = 0 := by
  have h6 := diagP.1
  obtain ⟨d0,d1,d2,d3,d4,d5,_⟩ := table1P
  have h5 : valP 0 5 = -3 := by rw [dec_valP 0 5,h6,d5]; norm_num
  have h4 : valP 0 4 = 0 := by rw [dec_valP 0 4,h5,d4]; norm_num
  have h3 : valP 0 3 = 2 := by rw [dec_valP 0 3,h4,d3]; norm_num
  have h2 : valP 0 2 = 2 := by rw [dec_valP 0 2,h3,d2]; norm_num
  have h1 : valP 0 1 = 2 := by rw [dec_valP 0 1,h2,d1]; norm_num
  have h0 : valP 0 0 = 4 := by rw [dec_valP 0 0,h1,d0]; norm_num
  exact ⟨h0,h1,h2,h3,h4,h5,h6⟩

def claim_37 : Prop :=
    (valP 0 0 = 4 ∧ valP 0 1 = 2 ∧ valP 0 2 = 2 ∧ valP 0 3 = 2 ∧ valP 0 4 = 0 ∧ valP 0 5 = -3 ∧ valP 0 6 = 0) ∧
    (valP 1 0 = -2 ∧ valP 1 1 = 0 ∧ valP 1 2 = 0 ∧ valP 1 3 = -2 ∧ valP 1 4 = -3 ∧ valP 1 5 = 3 ∧ valP 1 6 = 25) ∧
    (valP 2 0 = 2 ∧ valP 2 1 = 0 ∧ valP 2 2 = -2 ∧ valP 2 3 = -1 ∧ valP 2 4 = 6 ∧ valP 2 5 = 22 ∧ valP 2 6 = 50) ∧
    (valP 3 0 = -2 ∧ valP 3 1 = -2 ∧ valP 3 2 = 1 ∧ valP 3 3 = 7 ∧ valP 3 4 = 16 ∧ valP 3 5 = 28 ∧ valP 3 6 = 43) ∧
    (valP 4 0 = 0 ∧ valP 4 1 = 3 ∧ valP 4 2 = 6 ∧ valP 4 3 = 9 ∧ valP 4 4 = 12 ∧ valP 4 5 = 15 ∧ valP 4 6 = 18) ∧
    (valP 5 0 = 3 ∧ valP 5 1 = 3 ∧ valP 5 2 = 3 ∧ valP 5 3 = 3 ∧ valP 5 4 = 3 ∧ valP 5 5 = 3 ∧ valP 5 6 = 3) ∧
    (valP 6 0 = 0 ∧ valP 6 1 = 0 ∧ valP 6 2 = 0 ∧ valP 6 3 = 0 ∧ valP 6 4 = 0 ∧ valP 6 5 = 0 ∧ valP 6 6 = 0)

theorem prove_claim_37 : claim_37 := by
  exact ⟨table0P,table1P,table2P,table3P,table4P,table5P,val6P 0,val6P 1,val6P 2,val6P 3,val6P 4,val6P 5,val6P 6⟩

lemma example_baseP (k : ℕ) :
    polyP {4,6} = ∑ j ∈ range 7, C (valP j k) * binP (k : ℚ) j := by
  have h : admP 7 {4,6} := by rw [admissibilityP,goodP]; decide +kernel
  have e : topP {4,6} = 6 := by decide +kernel
  have a := rationalNewtonP 7 _ h k
  rw [e] at a
  exact a

def claim_38 : Prop :=
  polyP {4,6} = 4 * binP 0 0 - 2 * binP 0 1 + 2 * binP 0 2 - 2 * binP 0 3 + 3 * binP 0 5

theorem prove_claim_38 : claim_38 := by
  unfold claim_38
  rw [example_baseP 0]
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.cast_zero,table0P.1,table1P.1,
    table2P.1,table3P.1,table4P.1,table5P.1,val6P]
  norm_num [map_ofNat]
  ring

def claim_39 : Prop :=
  polyP {4,6} = 25 * binP 6 1 + 50 * binP 6 2 + 43 * binP 6 3 + 18 * binP 6 4 + 3 * binP 6 5

theorem prove_claim_39 : claim_39 := by
  unfold claim_39
  rw [example_baseP 6]
  simp only [sum_range_succ,sum_range_zero,zero_add,
    table0P.2.2.2.2.2.2,
    table1P.2.2.2.2.2.2,
    table2P.2.2.2.2.2.2,
    table3P.2.2.2.2.2.2,
    table4P.2.2.2.2.2.2,
    table5P.2.2.2.2.2.2,val6P]
  norm_num [map_ofNat]

def idxP (c : ℕ → ℤ) (i : ℕ) : ℤ :=
  match i with
  | 0 => c 0
  | k+1 => c (k+1)

def elimP (d : ℕ) (c : ℕ → ℤ) (i : ℕ) := idxP c (d+1) * idxP c (i+1) - idxP c 0 * idxP c (d-i)

def schurP : ℕ → (ℕ → ℤ) → Bool
  | 0, c => c 0 != 0
  | 1, c => c 1 != 0 && decide ((c 0).natAbs ≤ (c 1).natAbs)
  | n+2, c => decide ((c 0).natAbs < (c (n+2)).natAbs) &&
      schurP (n+1) (elimP (n+1) c)

def linP (d : ℕ) (c : ℕ → ℤ) (a b : ℤ) (i : ℕ) : ℤ :=
  (if i = 0 then 0 else a * idxP c (i-1)) + (if d < i then 0 else b * idxP c i)

def frameP (b : ℕ → ℤ) (a r l t : ℤ) : ℕ → (ℕ → ℤ) × (ℕ → ℤ)
  | 0 => (fun _ => 1,fun _ => b 1)
  | k+1 =>
    let p := frameP b a r l t k
    let v := linP k p.1 (a+(↑k+1)*l) (r+(↑k+1)*t)
    let s := linP k p.2 l t
    (v,fun i => (↑k+2) * s i + b (k+2) * v i)

def rootCheckP (m : ℕ) (b : ℕ → ℤ) :=
  schurP (m-2) (frameP b m (-↑m) 0 1 (m-2)).2 &&
  schurP (m-2) (frameP b (-↑m-4) (↑m+2) 1 (-1) (m-2)).2

def scanP (b : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n+1, i => idxP b i + scanP b n (i+1)

def raiseP (k : ℕ) (b : ℕ → ℤ) (i : ℕ) := scanP b (k-i) i

def growP (k : ℕ) (b : ℕ → ℤ) (i : ℕ) : ℤ :=
  if k < i then 0 else idxP b 0 - idxP b i - idxP b (k-i)

def testP : ℕ → ℕ → (ℕ → ℤ) → Bool
  | 0, _, _ => true
  | 1, k, b => rootCheckP k (growP k b)
  | d+2, k, b =>
    let u := growP k b
    rootCheckP k u && testP (d+1) (k+1) (raiseP k b) &&
      testP d (k+2) (raiseP (k+1) (raiseP k u))


def startP (i : ℕ) : ℤ := if i = 0 then 1 else 0

lemma idx_eqP (c : ℕ → ℤ) (i : ℕ) : idxP c i = c i := by cases i <;> rfl

noncomputable def homP (d : ℕ) (c : ℕ → ℤ) (u v : ℂ) : ℂ :=
  ∑ i ∈ range (d+1), (c i : ℂ) * u^i * v^(d-i)

lemma hom_sumP (d : ℕ) (p q : ℕ → ℤ) (a b : ℤ) (u v : ℂ) :
    homP d (fun i => a * p i + b * q i) u v =
      (a:ℂ) * homP d p u v + (b:ℂ) * homP d q u v := by
  simp only [homP,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  push_cast; ring

lemma hom_revP (d : ℕ) (p : ℕ → ℤ) (u v : ℂ) :
    homP d (fun i => p (d-i)) u v = homP d p v u := by
  unfold homP
  rw [← sum_range_reflect (fun i => (p i : ℂ) * v^i * u^(d-i)) (d+1)]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  dsimp only
  rw [Nat.add_sub_cancel,Nat.sub_sub_self (by omega)]
  ring

lemma hom_lowP (d : ℕ) (p : ℕ → ℤ) (u v : ℂ) (h : p 0 = 0) :
    homP (d+1) p u v = u * homP d (fun i => p (i+1)) u v := by
  unfold homP
  rw [sum_range_succ',h,Int.cast_zero,zero_mul,zero_mul,add_zero,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [Nat.add_sub_add_right,pow_succ]
  ring

lemma hom_highP (d : ℕ) (p : ℕ → ℤ) (u v : ℂ) (h : p (d+1) = 0) :
    homP (d+1) p u v = v * homP d p u v := by
  unfold homP
  rw [sum_range_succ,h,Int.cast_zero,zero_mul,zero_mul,add_zero,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [show d+1-i = d-i+1 by omega,pow_succ]
  ring

lemma hom_linearP (d : ℕ) (p : ℕ → ℤ) (a b : ℤ) (u v : ℂ) :
    homP (d+1) (linP d p a b) u v = ((a:ℂ)*u+(b:ℂ)*v) * homP d p u v := by
  let l := fun i => if i = 0 then (0:ℤ) else p (i-1)
  let r := fun i => if d < i then (0:ℤ) else p i
  have e : linP d p a b = (fun i => a * l i + b * r i) := by
    funext i
    unfold linP l r
    rw [idx_eqP,idx_eqP]
    split_ifs <;> simp
  rw [e,hom_sumP,hom_lowP d l u v (by simp [l]),hom_highP d r u v (by simp [r])]
  have el : (fun i => l (i+1)) = p := by funext i; simp [l]
  have er : homP d r u v = homP d p u v := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    simp [r,show ¬d < i by omega]
  rw [el,er]; ring

lemma hom_elimP (d : ℕ) (c : ℕ → ℤ) (u v : ℂ) :
    u * homP d (elimP d c) u v =
    (c (d+1) : ℂ) * homP (d+1) c u v - (c 0 : ℂ) * homP (d+1) c v u := by
  let p := fun i => c (d+1) * c i + (-c 0) * c (d+1-i)
  have e : (fun i => p (i+1)) = elimP d c := by
    funext i; simp [elimP,idx_eqP,p,sub_eq_add_neg]
  have z : p 0 = 0 := by simp [p,mul_comm]
  rw [← e,← hom_lowP d p u v z]
  unfold p
  rw [hom_sumP _ c (fun i => c (d+1-i)),hom_revP]
  push_cast; ring

lemma schur_normP (a b : ℤ) (z w : ℂ) :
    Complex.normSq ((a:ℂ)*z - (b:ℂ)*w) - Complex.normSq ((a:ℂ)*w - (b:ℂ)*z) =
    ((a:ℝ)^2-(b:ℝ)^2) * (Complex.normSq z - Complex.normSq w) := by
  simp [Complex.normSq_apply]
  ring

lemma int_sqP (a : ℤ) : (a:ℝ)^2 = (a.natAbs : ℝ)^2 := by
  rw [← Int.cast_pow,← Int.natAbs_sq,Int.cast_pow,Int.cast_natCast]

def strongP (z w : ℂ) := Complex.normSq w ≤ Complex.normSq z ∧ z ≠ 0

lemma strong_mulP {u v z w : ℂ} (h : Complex.normSq v < Complex.normSq u)
    (s : strongP z w) : Complex.normSq (v*w) < Complex.normSq (u*z) := by
  rw [Complex.normSq_mul,Complex.normSq_mul]
  exact (mul_le_mul_of_nonneg_left s.1 (Complex.normSq_nonneg v)).trans_lt
    (mul_lt_mul_of_pos_right h (Complex.normSq_pos.mpr s.2))

lemma schur_oneP (c : ℕ → ℤ) (a : c 1 ≠ 0) (b : (c 0).natAbs ≤ (c 1).natAbs)
    {u v : ℂ} (h : Complex.normSq v < Complex.normSq u) :
    strongP (homP 1 c u v) (homP 1 c v u) := by
  have e (x y : ℂ) : homP 1 c x y = (c 1:ℂ)*x-((-c 0:ℤ):ℂ)*y := by
    simp [homP,sum_range_succ]; ring
  rw [e,e]
  have h0 := int_sqP (c 0)
  have h1 := int_sqP (c 1)
  have h2 : (c 0:ℝ)^2 ≤ (c 1:ℝ)^2 := by
    rw [h0,h1]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast b) 2
  constructor
  · apply sub_nonneg.mp
    rw [schur_normP,Int.cast_neg,neg_sq]
    exact mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h.le)
  · intro hn
    have he := congrArg Complex.normSq (sub_eq_zero.mp hn)
    rw [Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_intCast,Complex.normSq_intCast,
      Int.cast_neg,neg_mul_neg,← sq,← sq] at he
    have ha : 0 < (c 1 : ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast a)
    exact ((mul_le_mul_of_nonneg_right h2 (Complex.normSq_nonneg v)).trans_lt
      (mul_lt_mul_of_pos_left h ha)).ne he.symm

lemma schur_successP (d : ℕ) (c : ℕ → ℤ) (test : schurP d c = true)
    {u v : ℂ} (h : Complex.normSq v < Complex.normSq u) :
    strongP (homP d c u v) (homP d c v u) := by
  induction d generalizing c with
  | zero =>
    simp only [schurP,bne_iff_ne] at test
    simp [strongP,homP,test]
  | succ d ih =>
    cases d with
    | zero =>
      simp only [schurP,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at test
      exact schur_oneP c test.1 test.2 h
    | succ n =>
      simp only [schurP,Bool.and_eq_true,decide_eq_true_eq] at test
      have he := strong_mulP h (ih _ test.2)
      rw [hom_elimP,hom_elimP,← sub_pos,schur_normP] at he
      have ht : 0 < (c (n+2):ℝ)^2 - (c 0:ℝ)^2 := by
        rw [int_sqP,int_sqP]
        exact sub_pos.mpr (pow_lt_pow_left₀ (by exact_mod_cast test.1) (by positivity) (by decide))
      have hp := sub_pos.mp (pos_of_mul_pos_right he ht.le)
      exact ⟨hp.le,Complex.normSq_pos.mp ((Complex.normSq_nonneg _).trans_lt hp)⟩

noncomputable def cvalP (f : ℚ[X]) (z : ℂ) := f.eval₂ (Rat.castHom ℂ) z
noncomputable def riseP (w : ℂ) (j : ℕ) := (-1:ℂ)^j * cvalP (binP 0 j) (-w)

lemma rise_stepP (w : ℂ) (j : ℕ) :
    (↑j+1 : ℂ) * riseP w (j+1) = (w+j) * riseP w j := by
  simp only [riseP,cvalP,binP,eval₂_mul,eval₂_C,eval₂_comp,eval₂_sub,eval₂_X,
    map_zero,map_mul,map_add,map_one,sub_zero,map_inv₀,map_natCast,descPochhammer_succ_right,eval₂_natCast,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  have hj : (j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have hf : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  field_simp
  ring

lemma rise_oneP (w : ℂ) : riseP w 1 = w := by
  simp [riseP,cvalP,binP]

noncomputable def riseSumP (b : ℕ → ℤ) (w : ℂ) (k : ℕ) :=
  ∑ j ∈ range (k+1), (b (j+1) : ℂ) * riseP w (j+1)

lemma frame_evalP (b : ℕ → ℤ) (a r l t : ℤ) (u v w D : ℂ)
    (hl : (l : ℂ)*u + (t:ℂ)*v = D) (ha : (a:ℂ)*u + (r:ℂ)*v = D*w) (k : ℕ) :
    w * homP k (frameP b a r l t k).1 u v =
       D^k * ((k+1).factorial:ℂ) * riseP w (k+1) ∧
    w * homP k (frameP b a r l t k).2 u v =
       D^k * ((k+1).factorial:ℂ) * riseSumP b w k := by
  induction k with
  | zero =>
    simp [frameP,homP,riseSumP,rise_oneP,mul_comm]
  | succ k ih =>
    let p := frameP b a r l t k
    let q := linP k p.1 (a+(↑k+1)*l) (r+(↑k+1)*t)
    let s := linP k p.2 l t
    have e : ((a+(↑k+1)*l:ℤ):ℂ)*u + ((r+(↑k+1)*t:ℤ):ℂ)*v = D*(w+↑(k+1)) := by
      push_cast
      linear_combination ha + ((k:ℂ)+1)*hl
    have e1 : w * homP (k+1) q u v = D^(k+1) * ((k+1+1).factorial:ℂ) * riseP w (k+1+1) := by
      unfold q
      rw [hom_linearP,e,mul_left_comm,show w * homP k p.1 u v = _ from ih.1]
      rw [Nat.factorial_succ (k+1),Nat.cast_mul,pow_succ]
      have eq := rise_stepP w (k+1)
      rw [← Nat.cast_succ] at eq
      linear_combination -(D^(k+1) * ((k+1).factorial:ℂ)) * eq
    refine ⟨e1,?_⟩
    change w * homP (k+1) (fun i => (↑k+2)*s i + b (k+2)*q i) u v = _
    rw [hom_sumP _ s q,mul_add,mul_left_comm w _ (homP _ s _ _),
      mul_left_comm w _ (homP _ q _ _),e1]
    have e2 : w * homP (k+1) s u v = D * (D^k * ((k+1).factorial:ℂ) * riseSumP b w k) := by
      unfold s
      rw [hom_linearP,hl,mul_left_comm]
      exact congrArg (D * ·) ih.2
    rw [e2,show riseSumP b w (k+1) = riseSumP b w k + (b (k+2) : ℂ) * riseP w (k+2)
       by rw [riseSumP,sum_range_succ]; rfl, Nat.factorial_succ (k+1),pow_succ]
    push_cast; ring

def coordsP (T : Finset ℕ) (k : ℕ) (b : ℕ → ℤ) : Prop :=
  ∀ i, (b i:ℚ) = backP T i (k:ℚ)

lemma raise_coordsP {T : Finset ℕ} {k : ℕ} {b : ℕ → ℤ}
    (hk : 1 ≤ k) (h : topP T ≤ k) (e : coordsP T k b) :
    coordsP T (k+1) (raiseP k b) := by
  have eq (n i : ℕ) (hb : k ≤ n+i) :
      (scanP b n i : ℚ) = backP T i ↑(k+1) := by
    induction n generalizing i with
    | zero =>
      rw [scanP,Int.cast_zero,back_vanishP T (by omega : 1 ≤ i) (by omega)]
    | succ n ih =>
      rw [scanP,Int.cast_add,idx_eqP,e i,ih _ (by omega),← back_addP]
  exact fun i => eq (k-i) i (by omega)

lemma grow_coordsP {T : Finset ℕ} {k : ℕ} {b : ℕ → ℤ}
    (h : topP T < k) (e : coordsP T k b) :
    coordsP (insert k T) k (growP k b) := by
  intro i
  unfold growP
  split
  · have ht : topP (insert k T) ≤ k := by
      apply Finset.sup_le
      intro j hj
      change j ≤ k
      rcases mem_insert.mp hj with rfl|hi
      · exact le_rfl
      exact (le_topP hi).trans h.le
    rw [Int.cast_zero,back_vanishP _ (by omega : 1 ≤ i) (by omega)]
  · rw [reflectedP k T h i (by omega),reflP]
    simp only [idx_eqP,Int.cast_sub,e _]

lemma start_coordsP : coordsP ∅ 2 startP := by
  intro i
  cases i with
  | zero => simp [startP,back0P,empty_polyP]
  | succ i => simp [startP,back_emptyP]

lemma sum_complexP {S : Finset ℕ} (g : goodP S) (hs : S.Nonempty)
    {m : ℕ} (hm : topP S = m) {b : ℕ → ℤ} (hc : coordsP S m b) (z : ℂ) :
    cvalP (polyP S) z = riseSumP b (z-m) (m-2) := by
  have h2 : 2 ≤ m := hm ▸ g.1 _ (top_memP hs)
  have hd : ((polyP S).comp (C (m:ℚ)-X)).natDegree ≤ m-1 := by
    rw [natDegree_comp,degree_peakP g hs,hm]
    have h1 : (C (m:ℚ)-X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simp)
    exact (Nat.mul_le_mul_left _ h1).trans (by simp)
  have e := congrArg (fun f => cvalP f (↑m-z)) (newtonP _ 0 (m-1) hd)
  dsimp only [cvalP] at e
  rw [eval₂_comp,eval₂_sub,eval₂_C,eval₂_X,map_natCast,sub_sub_cancel,eval₂_finsetSum] at e
  unfold cvalP
  rw [e,sum_range_succ']
  have f (i : ℕ) : (diffP i ((polyP S).comp (C (m:ℚ) - X))).eval 0 =
      (-1:ℚ)^i * (b i:ℚ) := by
    simpa only [hc i,Nat.add_zero,show diffP 0 (polyP S) = polyP S from rfl]
      using flip_originP S 0 i m
  have hz : (b 0:ℚ) = 0 := by rw [hc,back0P,← hm,poly_atP hs]
  rw [eval₂_mul,eval₂_C,f 0,hz,mul_zero,map_zero,zero_mul,add_zero]
  unfold riseSumP
  rw [show m-2+1 = m-1 by omega]
  apply sum_congr rfl
  intro i _
  rw [eval₂_mul,eval₂_C,f,map_mul,map_pow,map_neg,map_one,map_intCast,riseP,cvalP,neg_sub]
  ring

def zerosP (S : Finset ℕ) : Prop :=
  ∀ z : ℂ, cvalP (polyP S) z = 0 → ‖z‖ ≤ (topP S : ℝ) ∧ -3 ≤ z.re

lemma rejectP (d : ℕ) (b : ℕ → ℤ) (a r l t : ℤ) (u v w D : ℂ)
    (test : schurP d (frameP b a r l t d).2 = true)
    (h : Complex.normSq v < Complex.normSq u) (hl : (l:ℂ)*u+(t:ℂ)*v = D)
    (ha : (a:ℂ)*u + (r:ℂ)*v = D*w) (hw : w ≠ 0)
    (hz : riseSumP b w d = 0) : False := by
  have he := (frame_evalP b a r l t u v w D hl ha d).2
  rw [hz,mul_zero] at he
  exact mul_ne_zero hw (schur_successP d _ test h).2 he

lemma zeros_checkedP {S : Finset ℕ} (g : goodP S) (hs : S.Nonempty)
    {k : ℕ} (hk : topP S = k) {b : ℕ → ℤ} (hc : coordsP S k b)
    (test : rootCheckP k b = true) : zerosP S := by
  intro z hz
  rw [hk]
  rw [sum_complexP g hs hk hc] at hz
  rw [rootCheckP,Bool.and_eq_true] at test
  by_cases h : z = (k:ℂ)
  · rw [h]; simp; linarith [Nat.cast_nonneg (α := ℝ) k]
  have w := sub_ne_zero.mpr h
  constructor
  · by_contra! he
    have l : Complex.normSq (k:ℂ) < Complex.normSq z := by
      rw [← Complex.sq_norm,← Complex.sq_norm]
      simp only [Complex.norm_natCast]
      exact pow_lt_pow_left₀ he (by positivity) (by decide)
    exact rejectP _ b _ _ _ _ z (k:ℂ) (z-k) (k:ℂ) test.1 l
      (by simp) (by push_cast; ring) w hz
  · by_contra! he
    have l : Complex.normSq (z+4) < Complex.normSq (z+2) := by
      simp [Complex.normSq_apply]; linarith
    exact rejectP _ b _ _ _ _ (z+2) (z+4) (z-k) (-2) test.2 l
      (by push_cast; ring) (by push_cast; ring) w hz

lemma unwrapTestP {d k : ℕ} {b : ℕ → ℤ} (test : testP (d+1) k b = true) :
    rootCheckP k (growP k b) = true ∧ testP d (k+1) (raiseP k b) = true ∧
    testP (d-1) (k+2) (raiseP (k+1) (raiseP k (growP k b))) = true := by
  cases d with
  | zero => simpa [testP] using test
  | succ d =>
    rw [testP,Bool.and_eq_true,Bool.and_eq_true] at test
    exact ⟨test.1.1,test.1.2,test.2⟩

lemma coverTestP (d : ℕ) {k : ℕ} {T : Finset ℕ} {b : ℕ → ℤ}
    (test : testP d k b = true) (ht : topP T < k) (hc : coordsP T k b)
    (S : Finset ℕ) (hs : S.Nonempty) (g : goodP (S ∪ T))
    (bounds : ∀ i ∈ S, k ≤ i ∧ i < k+d) : zerosP (S ∪ T) := by
  induction d using Nat.strong_induction_on generalizing k T S b with
  | ind d ih =>
    cases d with
    | zero =>
      obtain ⟨i,hi⟩ := hs
      have := bounds i hi; omega
    | succ d =>
      obtain ⟨a,c,e⟩ := unwrapTestP test
      by_cases h : k ∈ S
      · have top : topP (insert k T) = k := by
          apply Nat.le_antisymm _ (le_topP (mem_insert_self _ _))
          apply Finset.sup_le
          intro i hi
          change i ≤ k
          rcases mem_insert.mp hi with rfl|hi
          · exact le_rfl
          exact (le_topP hi).trans ht.le
        have eq : S ∪ T = S.erase k ∪ insert k T := by
          ext i
          simp only [mem_union,mem_erase,mem_insert]
          by_cases hi : i = k
          · simp [hi,h]
          · simp [hi]
        rw [eq] at g ⊢
        have h1 := grow_coordsP ht hc
        rcases (S.erase k).eq_empty_or_nonempty with zz|s
        · rw [zz,empty_union] at g ⊢
          exact zeros_checkedP g (insert_nonempty _ _) top h1 a
        · have h2 := raise_coordsP (by omega : 1 ≤ k) top.le h1
          have h3 := raise_coordsP (by omega : 1 ≤ k+1) (by omega) h2
          apply ih (d-1) (by omega) e (by omega : topP (insert k T) < k+2) h3 _ s g
          intro i hi
          obtain ⟨ne,hin⟩ := mem_erase.mp hi
          have hh := bounds i hin
          have neq : i ≠ k+1 := by
            rintro rfl
            exact g.2 k (mem_union_right _ (mem_insert_self _ _)) (mem_union_left _ hi)
          omega
      · apply ih d (by omega) c (by omega : topP T < k+1)
          (raise_coordsP (by omega) ht.le hc) _ hs g
        intro i hi
        have := bounds i hi
        have ne : i ≠ k := by rintro rfl; exact h hi
        omega

def claim_40 : Prop := ∀ S : Finset ℕ, ∀ j : ℕ, 0 ≤ coefP S j

theorem prove_claim_40 : claim_40 := by
  intro S j; exact forward_nnP S j _ le_rfl

def claim_41 : Prop :=
    ((Icc 1 20).powerset.filter (fun S : Finset ℕ => 20 ∈ S)).card = 2^20

theorem refute_claim_41 : ¬ claim_41 := by
  let U := (Icc 1 20 : Finset ℕ).powerset
  let A := U.filter (fun S : Finset ℕ => 20 ∈ S)
  have h : A ⊂ U := by
    refine ⟨filter_subset _ _,fun h => ?_⟩
    have hem : (∅ : Finset ℕ) ∈ U := by simp [U]
    have hn := h hem
    simp [A] at hn
  have c : U.card = 2^20 := by simp [U,card_powerset,Nat.card_Icc]
  exact ((card_lt_card h).trans_eq c).ne

def rootBoundsP : Prop := ∀ (n : ℕ) (S : Finset ℕ), admP n S → S.Nonempty →
    topP S ≤ 15 → zerosP S

lemma zeros_allP (checks : testP 14 2 startP = true) : rootBoundsP := by
  intro n S a hs h
  have g := (adm_goodP a).1
  have r : zerosP (S ∪ ∅) := by
    apply coverTestP 14 checks (by decide : topP ∅ < 2) start_coordsP S hs (by simpa using g)
    exact fun i hi => ⟨g.1 i hi,by have := le_topP hi; omega⟩
  simpa using r

lemma backwards_extP (f g : ℚ[X]) (m : ℕ)
    (h : ∀ j : ℕ, (diffP j f).eval ((m:ℚ)-j) = (diffP j g).eval ((m:ℚ)-j)) :
    f = g := by
  let l := C (m:ℚ)-X
  let d := max (f.comp l).natDegree (g.comp l).natDegree
  have e : f.comp l = g.comp l := by
    rw [newtonP (f.comp l) 0 d (le_max_left _ _),newtonP (g.comp l) 0 d (le_max_right _ _)]
    refine sum_congr rfl fun j _ => ?_
    simp only [l,flip_evalP,sub_zero,h j]
  have hl : l.comp l = X := by simp [l,sub_comp]
  simpa only [comp_assoc,hl,comp_X] using congrArg (fun f : ℚ[X] => f.comp l) e

lemma back_binP (m j : ℕ) :
    (diffP j (binP 0 m)).eval ((m:ℚ)-j) = if j ≤ m then 1 else 0 := by
  induction j generalizing m with
  | zero => simpa [diffP] using bin_evalP 0 m m
  | succ j ih =>
    cases m with
    | zero => simp [diff_nextP,binP,deltaP,diff_zeroP]
    | succ m =>
      rw [diff_nextP, bin_stepP, Nat.cast_succ,Nat.cast_succ,add_sub_add_right_eq_sub,ih]
      simp

lemma back_pairP {T : Finset ℕ} {m : ℕ} (ht : topP T < m) (j : ℕ) (hj : j ≤ m) :
    backP (insert (m+1) T) j ↑m + backP T j ↑m = backP T (m-j) ↑m := by
  have e := back_nextP (insert (m+1) T) j ↑m
  rw [← Nat.cast_succ,reflectedP _ _ (by omega) _ (by omega),
      reflectedP _ _ (by omega) _ (by omega),Nat.cast_succ,refl_stepP T hj] at e
  linarith

lemma diff_C_mulP (j : ℕ) (a : ℚ) (f : ℚ[X]) :
    diffP j (C a * f) = C a * diffP j f := by
  induction j with
  | zero => rfl
  | succ j ih => rw [diff_upP,ih,delta_C_mulP,diff_upP]

lemma bbsP {T : Finset ℕ} {m : ℕ} (ht : topP T < m) :
    polyP (insert (m+1) T) =
    C ((polyP T).eval (m:ℚ)) * binP 0 m - 2 * polyP T - polyP (insert m T) := by
  have h : polyP (insert (m+1) T) + polyP (insert m T) + (polyP T + polyP T) =
      C ((polyP T).eval (m:ℚ)) * binP 0 m := by
    apply backwards_extP _ _ m
    intro j
    simp only [diff_addP,eval_add,diff_C_mulP,eval_mul,eval_C,back_binP]
    change backP (insert (m+1) T) j ↑m + backP (insert m T) j ↑m +
      (backP T j ↑m + backP T j ↑m) = _ * _
    by_cases hj : j ≤ m
    · rw [ite_eq_left hj,reflectedP _ _ ht j hj,reflP,← back0P T ↑m]
      linarith [back_pairP ht j hj]
    · have b (k : ℕ) (hk : k ≤ m+1) : topP (insert k T) ≤ j := by
        rw [topP,sup_insert]; change k ⊔ topP T ≤ j
        exact sup_le (by omega) (by omega)
      rw [ite_eq_right hj,back_vanishP _ (by omega) (b _ le_rfl),
        back_vanishP _ (by omega) (b _ (by omega)),back_vanishP _ (by omega) (by omega)]
      ring
  rw [← h]
  ring

def oneStepBBSP : Prop := ∀ (n : ℕ) (S : Finset ℕ), admP n S → S.Nonempty →
  let m := topP S
  let T := S.erase m
  polyP S = C ((polyP T).eval ((m-1:ℕ):ℚ)) * binP 0 (m-1) -
    2 * polyP T - polyP (insert (m-1) T)

theorem prove_oneStepBBSP : oneStepBBSP := by
  intro n S a h
  let m := topP S-1
  let T := S.erase (topP S)
  have g := (adm_goodP a).1
  have hm := g.1 _ (top_memP h)
  have e : insert (m+1) T = S := by
    dsimp [T]; rw [show m+1 = topP S by omega, insert_erase (top_memP h)]
  have ht : topP T < m+1 := by
    rcases T.eq_empty_or_nonempty with hz|hu
    · rw [hz]; simp [topP]
    obtain ⟨hne,hin⟩ := mem_erase.mp (top_memP hu)
    have := le_topP hin
    dsimp [T,m]
    omega
  have b := bbsP (sepP (by rw [e];exact g) ht)
  rw [e] at b
  exact b

noncomputable def bbsPieceP (T : Finset ℕ) (k : ℕ) : ℚ[X] :=
  C ((polyP T).eval (k:ℚ)) * binP 0 k - 2 * polyP T

lemma altStepsP (T : Finset ℕ) (r : ℕ) :
    polyP (insert (topP T+1+r) T) =
      ∑ i ∈ range r, (-1:ℚ[X])^i * bbsPieceP T (topP T+1+r-1-i) := by
  induction r with
  | zero =>
    rw [sum_range_zero,add_zero]
    apply bad_polyP
    intro hg
    exact lt_irrefl _ (sepP hg (by omega))
  | succ r ih =>
    rw [← Nat.add_assoc, bbsP (T:=T) (m:=topP T+1+r) (by omega),ih,sum_range_succ']
    simp only [Nat.add_sub_cancel,Nat.sub_zero,pow_zero,one_mul]
    have hn (i : ℕ) :
        (-1:ℚ[X])^(i+1) * bbsPieceP T (topP T+1+r-(i+1)) =
          -((-1:ℚ[X])^i * bbsPieceP T (topP T+1+r-1-i)) := by
      rw [show topP T+1+r-(i+1) = topP T+1+r-1-i by omega,pow_succ]
      ring
    simp only [hn,sum_neg_distrib]
    simp only [bbsPieceP]
    ring

def reading_46 : Prop := ∀ (n : ℕ) (S : Finset ℕ), admP n S → S.Nonempty →
  let m := topP S
  let T := S.erase m
  polyP S = ∑ i ∈ range (m-1-topP T), (-1:ℚ[X])^i *
      (C ((polyP T).eval ((m-1-i:ℕ):ℚ)) * binP 0 (m-1-i) - 2 * polyP T)

theorem prove_reading_46 : reading_46 := by
  intro n S a hs
  let m := topP S
  let T := S.erase m
  have ht : topP T < m := by
    rcases T.eq_empty_or_nonempty with hz|hu
    · have := (adm_goodP a).1.1 _ (top_memP hs)
      rw [hz,show topP ∅ = 0 by simp [topP]]
      dsimp [m]; omega
    obtain ⟨hne,hin⟩ := mem_erase.mp (top_memP hu)
    exact lt_of_le_of_ne (le_topP hin) hne
  have e := altStepsP T (m-1-topP T)
  rw [show topP T+1+(m-1-topP T) = m by omega,
      show insert m T = S from insert_erase (top_memP hs)] at e
  exact e

open scoped Classical Topology
open Filter

variable {ι : Type} [Fintype ι] {N : ℕ}

abbrev VecE (N : ℕ) := Fin N → ℝ
abbrev SpaceE (N : ℕ) := ℝ × VecE N
abbrev ZVecE (N : ℕ) := Fin N → ℤ

def castE (x : ZVecE N) : VecE N := fun j => (x j : ℝ)

noncomputable def mapE (v : ι → ZVecE N) : (ι → ℝ) →ₗ[ℝ] SpaceE N where
  toFun w := (∑ i, w i, ∑ i, w i • castE (v i))
  map_add' w u := by simp [sum_add_distrib,add_smul]
  map_smul' a w := by simp [smul_sum,smul_smul,mul_sum]

def coneE (v : ι → ZVecE N) (x : SpaceE N) : Prop :=
  ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ mapE v w = x

def carryE (I : Finset ι) (w : ι → ℝ) : Prop := ∀ i ∉ I, w i = 0

omit [Fintype ι] in
lemma carryaddE {I : Finset ι} {w u : ι → ℝ} (hw : carryE I w) (hu : carryE I u) :
    carryE I (w+u) := fun i hi => by simp [hw i hi,hu i hi]

omit [Fintype ι] in
lemma carrysubE {I : Finset ι} {w u : ι → ℝ} (hw : carryE I w) (hu : carryE I u) :
    carryE I (w-u) := fun i hi => by simp [hw i hi,hu i hi]

omit [Fintype ι] in
lemma carrysmulE {I : Finset ι} {w : ι → ℝ} (a : ℝ) (hw : carryE I w) :
    carryE I (a • w) := fun i hi => by simp [hw i hi]

def independentE (v : ι → ZVecE N) (I : Finset ι) : Prop :=
  ∀ u : ι → ℝ, carryE I u → mapE v u = 0 → u = 0

lemma injE {v : ι → ZVecE N} {I : Finset ι} (h : independentE v I)
    {w u : ι → ℝ} (hw : carryE I w) (hu : carryE I u)
    (e : mapE v w = mapE v u) : w = u :=
  sub_eq_zero.mp (h _ (carrysubE hw hu) (by rw [map_sub,e,sub_self]))

lemma genericE {α : Type} [Finite α] (f : α → Submodule ℝ (ι → ℝ)) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∀ a, w ∈ f a → f a = ⊤ := by
  let B := {a // f a ≠ ⊤}
  let s (b : B) : Set (ι → ℝ) := (↑(f b.val) : Set (ι → ℝ))ᶜ
  have op (b : B) : IsOpen (s b) := (f b.val).isClosed_of_finiteDimensional.isOpen_compl
  have hd (b : B) : Dense (s b) := by
    apply interior_eq_empty_iff_dense_compl.mp
    exact Set.not_nonempty_iff_eq_empty.mp (fun h =>
      b.property ((f b.val).eq_top_of_nonempty_interior' h))
  have hp : IsOpen {w : ι → ℝ | ∀ i, 0 < w i} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))
  obtain ⟨w,hw,pos⟩ := (dense_iInter_of_isOpen op hd).exists_mem_open hp
    ⟨fun _ => 1,fun _ => zero_lt_one⟩
  exact ⟨w,pos,fun a ha => by
    by_contra ne
    exact (Set.mem_iInter.mp hw (⟨a,ne⟩ : B)) ha⟩

noncomputable def costE (c : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun u := ∑ i, c i * u i
  map_add' u w := by simp [mul_add,sum_add_distrib]
  map_smul' a u := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)

noncomputable def annihilatorE (v : ι → ZVecE N) (I : Finset ι) :
    Submodule ℝ (ι → ℝ) where
  carrier := {c | ∀ w, carryE I w → mapE v w = 0 → costE c w = 0}
  zero_mem' := by intro w _ _; simp [costE]
  add_mem' := by
    intro c d hc hd w hw h
    have e : costE (c+d) w = costE c w + costE d w := by simp [costE,add_mul,sum_add_distrib]
    rw [e,hc _ hw h,hd _ hw h,add_zero]
  smul_mem' := by
    intro a c hc w hw h
    have e : costE (a • c) w = a * costE c w := by simp [costE,mul_sum,mul_assoc]
    rw [e,hc _ hw h,mul_zero]

def separatesE (v : ι → ZVecE N) (c : ι → ℝ) : Prop :=
  ∀ I, c ∈ annihilatorE v I → annihilatorE v I = ⊤

def bestE (v : ι → ZVecE N) (c : ι → ℝ) (I : Finset ι) : Prop :=
  ∀ u : ι → ℝ, mapE v u = 0 → (∀ i ∉ I, 0 ≤ u i) → 0 ≤ costE c u

lemma indep_of_bestE {v : ι → ZVecE N} {c : ι → ℝ} {I : Finset ι}
    (p : separatesE v c) (h : bestE v c I) : independentE v I := by
  have H : annihilatorE v I = ⊤ := by
    apply p I
    intro u hu he
    have ha := h _ he (fun i hi => (hu i hi).ge)
    have hb := h (-u) (by rw [map_neg,he,neg_zero]) (fun i hi => by simp [hu i hi])
    rw [map_neg] at hb
    linarith
  intro u hu he
  have e : u ∈ annihilatorE v I := by rw [H]; exact Submodule.mem_top
  have hz : ∑ i, u i * u i = 0 := e u hu he
  funext i
  exact mul_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_self_nonneg (u j))).mp hz i (mem_univ _))

def minimalE (v : ι → ZVecE N) (c w : ι → ℝ) : Prop :=
  ∀ u : ι → ℝ, (∀ i, 0 ≤ u i) → mapE v u = mapE v w → costE c w ≤ costE c u

lemma minimal_of_bestE {v : ι → ZVecE N} {c w : ι → ℝ} {I : Finset ι}
    (h : bestE v c I) (hw : carryE I w) : minimalE v c w := by
  intro u hu he
  have hh := h (u-w) (by rw [map_sub,he,sub_self]) (fun i hi => by simpa [hw i hi] using hu i)
  rw [map_sub] at hh
  exact sub_nonneg.mp hh

lemma small_posE {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < a + t*b := by
  have hc : Continuous (fun t : ℝ => a+t*b) := by fun_prop
  exact (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually
    (lt_mem_nhds (by simpa using ha))

lemma best_of_minimalE {v : ι → ZVecE N} {c w : ι → ℝ} {I : Finset ι}
    (h : minimalE v c w) (hw : ∀ i, 0 ≤ w i) (hp : ∀ i ∈ I, 0 < w i) :
    bestE v c I := by
  intro u hu hi
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 ≤ (w + t • u) i := by
    apply eventually_all.mpr
    intro i
    by_cases hmem : i ∈ I
    · exact (small_posE (hp i hmem) (u i)).mono (fun _ h' => h'.le)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact add_nonneg (hw _) (mul_nonneg (le_of_lt (show 0 < t from ht)) (hi i hmem))
  obtain ⟨t,ht,ht'⟩ := (pos.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
  have e := h _ ht (by rw [map_add,map_smul,hu,smul_zero,add_zero])
  rw [map_add,map_smul,smul_eq_mul] at e
  exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ t * costE c u) ht'

lemma unique_minimalE {v : ι → ZVecE N} {c w u : ι → ℝ} (p : separatesE v c)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, 0 ≤ u i) (e : mapE v w = mapE v u)
    (lw : minimalE v c w) (lu : minimalE v c u) : w = u := by
  have eq := le_antisymm (lw u hu e.symm) (lu w hw e)
  have m : minimalE v c (w+u) := by
    intro a ha he
    have l := lw ((2:ℝ)⁻¹ • a) (fun i => by
      rw [Pi.smul_apply,smul_eq_mul]; exact mul_nonneg (by norm_num) (ha i)) (by
        rw [map_smul,he,map_add,← e,← two_smul ℝ,inv_smul_smul₀ (by norm_num)])
    rw [map_smul,smul_eq_mul] at l
    rw [map_add]; linarith
  let I := univ.filter (fun i => 0 < w i + u i)
  have hb : bestE v c I := best_of_minimalE m (fun i => add_nonneg (hw i) (hu i))
    (fun _ hi => (mem_filter.mp hi).2)
  have hz (i : ι) (hi : i ∉ I) : w i = 0 ∧ u i = 0 := by
    simp [I] at hi
    constructor <;> linarith [hw i,hu i]
  exact injE (indep_of_bestE p hb) (fun i hi => (hz i hi).1) (fun i hi => (hz i hi).2) e

lemma boundE {v : ι → ZVecE N} {x : SpaceE N} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (e : mapE v w = x) (i : ι) : w i ≤ x.1 := by
  rw [← e]
  exact single_le_sum (f := w) (fun j _ => hw j) (mem_univ _)

lemma solutionE {v : ι → ZVecE N} {x : SpaceE N} (hx : coneE v x) (c : ι → ℝ) :
    ∃ (I : Finset ι) (w : ι → ℝ), carryE I w ∧ (∀ i ∈ I, 0 < w i) ∧ mapE v w = x ∧
      bestE v c I := by
  let B := Set.Icc (0 : ι → ℝ) (fun _ => x.1)
  have cm : IsCompact (B ∩ {w | mapE v w = x}) :=
    isCompact_Icc.inter_right (isClosed_eq (mapE v).continuous_of_finiteDimensional continuous_const)
  obtain ⟨y,hy,ey⟩ := hx
  obtain ⟨w,⟨⟨hw,_⟩,ew⟩,h⟩ := cm.exists_isMinOn ⟨y,⟨hy,boundE hy ey⟩,ey⟩
    (costE c).continuous_of_finiteDimensional.continuousOn
  change mapE v w = x at ew
  have hm : minimalE v c w := by
    intro u hu eu
    have ex := eu.trans ew
    exact h (show u ∈ B ∩ {w | mapE v w = x} from ⟨⟨hu,boundE hu ex⟩,ex⟩)
  let I := univ.filter (fun i => 0 < w i)
  have hp : ∀ i ∈ I, 0 < w i := fun _ hi => (mem_filter.mp hi).2
  refine ⟨I,w,?_,hp,ew,best_of_minimalE hm hw hp⟩
  intro i hi
  simp [I] at hi
  exact le_antisymm hi (hw i)

noncomputable def attainableE (v : ι → ZVecE N) (I : Finset ι) :
    Submodule ℝ (ι → ℝ) where
  carrier := {a | ∃ w, carryE I w ∧ mapE v w = mapE v a}
  zero_mem' := ⟨0,fun _ _ => rfl,rfl⟩
  add_mem' := by
    rintro a b ⟨w,hw,e⟩ ⟨u,hu,f⟩
    exact ⟨w+u,carryaddE hw hu,by rw [map_add,map_add,e,f]⟩
  smul_mem' := by
    rintro t a ⟨w,hw,e⟩
    exact ⟨t • w,carrysmulE _ hw,by rw [map_smul,map_smul,e]⟩

def generalE (v : ι → ZVecE N) (a : ι → ℝ) : Prop :=
  (∀ i, 0 < a i) ∧ ∀ I, a ∈ attainableE v I → attainableE v I = ⊤

noncomputable def coordE (v : ι → ZVecE N) (I : Finset ι) (x : SpaceE N) : ι → ℝ :=
  if h : ∃ w, carryE I w ∧ mapE v w = x then h.choose else 0

lemma coord_propE {v : ι → ZVecE N} {I : Finset ι} {x : SpaceE N}
    (h : ∃ w, carryE I w ∧ mapE v w = x) :
    carryE I (coordE v I x) ∧ mapE v (coordE v I x) = x := by
  rw [coordE,dite_eq_left h]; exact h.choose_spec

lemma coord_eqE {v : ι → ZVecE N} {I : Finset ι} (h : independentE v I)
    {w : ι → ℝ} (hw : carryE I w) : coordE v I (mapE v w) = w := by
  obtain ⟨c,e⟩ := coord_propE (v := v) (I := I) ⟨w,hw,rfl⟩
  exact injE h c hw e

noncomputable def dirE (v : ι → ZVecE N) (a : ι → ℝ) (I : Finset ι) :=
  coordE v I (mapE v a)

lemma dir_propE {v : ι → ZVecE N} {a : ι → ℝ} {I : Finset ι}
    (h : a ∈ attainableE v I) :
    carryE I (dirE v a I) ∧ mapE v (dirE v a I) = mapE v a :=
  coord_propE h

lemma dir_neE {v : ι → ZVecE N} {a : ι → ℝ} {I : Finset ι}
    (ga : generalE v a) (ind : independentE v I) (h : a ∈ attainableE v I)
    {i : ι} (hi : i ∈ I) : dirE v a I i ≠ 0 := by
  intro he
  obtain ⟨c,e⟩ := dir_propE h
  have hw : a ∈ attainableE v (I.erase i) := by
    refine ⟨dirE v a I,fun j hj => ?_,e⟩
    by_cases ij : j = i
    · rwa [ij]
    · exact c j (fun h' => hj (mem_erase.mpr ⟨ij,h'⟩))
  let u : ι → ℝ := fun j => if j = i then 1 else 0
  have hu : carryE I u := fun j hj => by
    have : j ≠ i := by rintro rfl; exact hj hi
    simp [u,this]
  have hz : u ∈ attainableE v (I.erase i) := by rw [ga.2 _ hw]; exact Submodule.mem_top
  obtain ⟨t,ht,et⟩ := hz
  have eq := injE ind (fun j hj => ht j (fun hj' => hj (mem_of_mem_erase hj'))) hu et
  have ne := ht i (notMem_erase _ _)
  rw [eq] at ne; simp [u] at ne

def tileE (v : ι → ZVecE N) (c a : ι → ℝ) (I : Finset ι) : Prop :=
  bestE v c I ∧ a ∈ attainableE v I

def sideE (b : ι → ℝ) (I : Finset ι) (w : ι → ℝ) : Prop :=
  carryE I w ∧ (∀ i, 0 ≤ w i) ∧ (∀ i ∈ I, w i = 0 → 0 < b i)

lemma perturbE {b w : ι → ℝ} {I : Finset ι} (h : sideE b I w) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i ∈ I, 0 < (w + t • b) i := by
  apply eventually_all.mpr
  intro i
  by_cases hi : i ∈ I
  · rcases (h.2.1 i).eq_or_lt with e|e
    · filter_upwards [self_mem_nhdsWithin] with t ht _
      rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,← e,zero_add]
      exact mul_pos ht (h.2.2 i hi e.symm)
    · exact (small_posE e (b i)).mono (fun _ h' _ => h')
  · exact Eventually.of_forall (fun _ h' => (hi h').elim)

lemma tile_existsE {v : ι → ZVecE N} {c a : ι → ℝ} (p : separatesE v c)
    (ga : generalE v a) {x : SpaceE N} (hx : coneE v x) :
    ∃ I w, tileE v c a I ∧ sideE (dirE v a I) I w ∧ mapE v w = x := by
  have freq : ∃ᶠ t : ℝ in 𝓝[>] 0, ∃ (I : Finset ι) (u : ι → ℝ),
      carryE I u ∧ (∀ i ∈ I, 0 < u i) ∧ mapE v u = x + t • mapE v a ∧ bestE v c I := by
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply solutionE _ c
    obtain ⟨w,hw,rfl⟩ := hx
    exact ⟨w+t • a,fun i => add_nonneg (hw i)
      (mul_nonneg (le_of_lt (show 0 < t from ht)) (ga.1 i).le),by rw [map_add,map_smul]⟩
  obtain ⟨I,f⟩ := frequently_exists.mp freq
  obtain ⟨r,⟨u,cu,pu,eu,hb⟩,hr⟩ :=
    (f.and_eventually (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
  obtain ⟨s,⟨y,cy,_,ey,_⟩,hs⟩ :=
    (f.and_eventually ((gt_mem_nhds hr).filter_mono nhdsWithin_le_nhds)).exists
  have ha : a ∈ attainableE v I := by
    refine ⟨(r-s)⁻¹ • (u-y),carrysmulE _ (carrysubE cu cy),?_⟩
    rw [map_smul,map_sub,eu,ey,add_sub_add_left_eq_sub,← sub_smul,
      inv_smul_smul₀ (sub_ne_zero.mpr hs.ne')]
  let b := dirE v a I
  obtain ⟨cb,eb⟩ := dir_propE ha
  let w := u - r • b
  have cw : carryE I w := carrysubE cu (carrysmulE _ cb)
  have ew : mapE v w = x := by
    unfold w b
    rw [map_sub,map_smul,eu,eb,add_sub_cancel_right]
  have ind := indep_of_bestE p hb
  have pos : ∃ᶠ t : ℝ in 𝓝[>] 0, ∀ i ∈ I, 0 < w i + t*b i := by
    apply f.mono
    rintro t ⟨d,cd,pd,ed,_⟩
    have eq : w + t • b = d := by
      apply injE ind (carryaddE cw (carrysmulE _ cb)) cd
      rw [map_add,map_smul,ew,eb,ed]
    exact fun i hi => (show 0 < (w + t • b) i by rw [eq]; exact pd _ hi)
  refine ⟨I,w,⟨hb,ha⟩,⟨cw,?_,?_⟩,ew⟩
  · intro i
    by_cases hi : i ∈ I
    · have ct : Continuous (fun t : ℝ => w i+t*b i) := by fun_prop
      have h0 := isClosed_Ici.mem_of_frequently_of_tendsto (x := w i+0*b i)
        (f := fun t : ℝ => w i+t*b i) (s := Set.Ici 0)
        (pos.mono (fun _ h => (h i hi).le)) ct.continuousWithinAt
      simpa using h0
    exact (cw i hi).ge
  · intro i hi hz
    have h0 : 0 < (w + r • b) i := by unfold w; rw [sub_add_cancel]; exact pu _ hi
    rw [Pi.add_apply,hz,zero_add,Pi.smul_apply,smul_eq_mul] at h0
    exact pos_of_mul_pos_right h0 hr.le

omit [Fintype ι] in
lemma allposE {I : Finset ι} {w : ι → ℝ} (h : carryE I w)
    (hp : ∀ i ∈ I, 0 < w i) : ∀ i, 0 ≤ w i := by
  intro i
  by_cases hi : i ∈ I
  · exact (hp _ hi).le
  exact (h _ hi).ge

lemma tile_uniqueE {v : ι → ZVecE N} {c a w y : ι → ℝ} (p : separatesE v c)
    {I J : Finset ι} (hI : tileE v c a I) (hJ : tileE v c a J)
    (hw : sideE (dirE v a I) I w) (hy : sideE (dirE v a J) J y)
    (e : mapE v w = mapE v y) : I = J ∧ w = y := by
  obtain ⟨t,pw,py⟩ := ((perturbE hw).and (perturbE hy)).exists
  obtain ⟨bi,ei⟩ := dir_propE hI.2
  obtain ⟨bj,ej⟩ := dir_propE hJ.2
  have cw := carryaddE hw.1 (carrysmulE t bi)
  have cy := carryaddE hy.1 (carrysmulE t bj)
  have eq := unique_minimalE p (allposE cw pw) (allposE cy py)
    (by rw [map_add,map_add,map_smul,map_smul,e,ei,ej])
    (minimal_of_bestE hI.1 cw) (minimal_of_bestE hJ.1 cy)
  have same : I = J := by
    ext i
    constructor
    · intro hi
      by_contra hn
      exact (pw i hi).ne' ((congrFun eq i).trans (cy i hn))
    · intro hi
      by_contra hn
      exact (py i hi).ne' ((congrFun eq.symm i).trans (cw i hn))
  subst J
  exact ⟨rfl,add_right_cancel eq⟩

noncomputable def fillE (I : Finset ι) : (I → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun f i := if h : i ∈ I then f ⟨i,h⟩ else 0
  map_add' f g := by funext i; by_cases hi : i ∈ I <;> simp [hi]
  map_smul' a f := by funext i; simp

omit [Fintype ι] in
lemma carry_fillE (I : Finset ι) (f : I → ℝ) : carryE I (fillE I f) := by
  intro i hi
  simp [fillE,hi]

omit [Fintype ι] in
lemma fill_of_carryE {I : Finset ι} {w : ι → ℝ} (hw : carryE I w) :
    fillE I (fun i => w i.val) = w := by
  funext i
  by_cases hi : i ∈ I <;> simp [fillE,hi]
  exact (hw _ hi).symm

omit [Fintype ι] in
lemma inj_fillE (I : Finset ι) : Function.Injective (fillE I) := by
  intro a b h
  funext i
  simpa [fillE,i.property] using congrFun h i.val

lemma tile_rankE {v : ι → ZVecE N} {c a : ι → ℝ} (p : separatesE v c)
    (ga : generalE v a) {I : Finset ι} (t : tileE v c a I) :
    I.card = Module.finrank ℝ (mapE v).range := by
  let L := (mapE v).rangeRestrict.comp (fillE I)
  have bij : Function.Bijective L := by
    constructor
    · intro x y e
      apply inj_fillE I
      apply injE (indep_of_bestE p t.1) (carry_fillE I x) (carry_fillE I y)
      exact congrArg Subtype.val e
    · rintro ⟨y,w,rfl⟩
      have att : w ∈ attainableE v I := by rw [ga.2 _ t.2]; exact Submodule.mem_top
      obtain ⟨u,hu,eu⟩ := att
      refine ⟨fun i => u i.val,Subtype.ext ?_⟩
      change mapE v (fillE I (fun i => u i.val)) = _
      rw [fill_of_carryE hu,eu]
  simpa only [Module.finrank_pi,Fintype.card_coe] using (LinearEquiv.ofBijective L bij).finrank_eq

lemma totalE {v : ι → ZVecE N} {x : SpaceE N} {w : ι → ℝ} (e : mapE v w = x) :
    ∑ i, w i = x.1 := congrArg Prod.fst e

lemma total_onE {I : Finset ι} {w : ι → ℝ} (h : carryE I w) :
    ∑ i, w i = ∑ i ∈ I, w i := (sum_subset (subset_univ _) (fun _ _ hi => h _ hi)).symm

lemma has_dirE [Nonempty ι] {v : ι → ZVecE N} {a : ι → ℝ} (ga : generalE v a)
    {I : Finset ι} (ha : a ∈ attainableE v I) : ∃ i ∈ I, 0 < dirE v a I i := by
  obtain ⟨cb,eb⟩ := dir_propE ha
  have e : ∑ i ∈ I, dirE v a I i = ∑ i, a i := (total_onE cb).symm.trans (totalE eb)
  by_contra! no
  have hz := sum_nonpos no
  rw [e] at hz
  exact (sum_pos (fun i _ => ga.1 i) univ_nonempty).not_ge hz

def boxE (b : ι → ℝ) (I : Finset ι) (w : ι → ℝ) : Prop :=
  sideE b I w ∧ ∀ i ∈ I, w i ≤ 1 ∧ (0 < b i → w i < 1)

lemma digitE {x b : ℝ} (hx : 0 ≤ x) (hb : x = 0 → 0 < b) :
    ∃ k : ℕ, 0 ≤ x-k ∧ (x-k = 0 → 0 < b) ∧ x-k ≤ 1 ∧ (0 < b → x-k < 1) := by
  by_cases h : 0 < b
  · have h1 := Nat.lt_floor_add_one x
    exact ⟨⌊x⌋₊,sub_nonneg.mpr (Nat.floor_le hx),fun _ => h,by linarith,fun _ => by linarith⟩
  · have hp : 0 < x := lt_of_le_of_ne hx (fun e => h (hb e.symm))
    have hc := Nat.le_ceil x
    have hl := Nat.ceil_lt_add_one hx
    have hk : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      intro eq; rw [eq,Nat.cast_zero] at hc; linarith)
    refine ⟨⌈x⌉₊-1,?_⟩
    rw [Nat.cast_sub hk,Nat.cast_one]
    exact ⟨by linarith,by intro hh; linarith,by linarith,fun he => (h he).elim⟩

noncomputable def realDigitsE (f : ι →₀ ℕ) (i : ι) : ℝ := ↑(f i)

omit [Fintype ι] in
lemma supportE {I : Finset ι} {f : ι →₀ ℕ} (h : f.support ⊆ I) :
    carryE I (realDigitsE f) := by
  intro i hi
  have : f i = 0 := by
    by_contra ne; exact hi (h (Finsupp.mem_support_iff.mpr ne))
  simp [realDigitsE,this]

lemma split_boxE {I : Finset ι} {b w : ι → ℝ} (hw : sideE b I w) :
    ∃ (r : ι → ℝ) (f : ι →₀ ℕ), boxE b I r ∧ f.support ⊆ I ∧ r + realDigitsE f = w := by
  have dig (i : ι) : ∃ k : ℕ, (i ∉ I → k = 0) ∧ 0 ≤ w i-k ∧
      (i ∈ I → (w i-k = 0 → 0 < b i) ∧ w i-k ≤ 1 ∧ (0 < b i → w i-k < 1)) := by
    by_cases hi : i ∈ I
    · obtain ⟨k,hk,h0,h1,h2⟩ := digitE (hw.2.1 i) (hw.2.2 i hi)
      exact ⟨k,fun he => (he hi).elim,hk,fun _ => ⟨h0,h1,h2⟩⟩
    · exact ⟨0,fun _ => rfl,by simp [hw.1 i hi],fun he => (hi he).elim⟩
  choose k hk using dig
  let f := Finsupp.equivFunOnFinite.symm k
  have ef (i : ι) : f i = k i := Finsupp.equivFunOnFinite.apply_symm_apply k |>
    fun h => congrFun h i
  have sub : f.support ⊆ I := by
    intro i hi
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hi) ((ef i).trans ((hk i).1 hn))
  refine ⟨w-realDigitsE f,f,?_,sub,sub_add_cancel _ _⟩
  refine ⟨⟨carrysubE hw.1 (supportE sub),?_,?_⟩,?_⟩
  · intro i; simpa only [Pi.sub_apply,realDigitsE,ef] using (hk i).2.1
  · intro i hi; simpa only [Pi.sub_apply,realDigitsE,ef] using ((hk i).2.2 hi).1
  · intro i hi; simpa only [Pi.sub_apply,realDigitsE,ef] using ((hk i).2.2 hi).2

omit [Fintype ι] in
lemma add_boxE {b w : ι → ℝ} {I : Finset ι} {f : ι →₀ ℕ} (h : boxE b I w)
    (sub : f.support ⊆ I) : sideE b I (w+realDigitsE f) := by
  refine ⟨carryaddE h.1.1 (supportE sub),fun i => add_nonneg (h.1.2.1 i) (Nat.cast_nonneg _),?_⟩
  intro i hi e
  apply h.1.2.2 _ hi
  simp only [Pi.add_apply,realDigitsE] at e
  linarith [h.1.2.1 i,Nat.cast_nonneg (f i) (α := ℝ)]

omit [Fintype ι] in
lemma unique_boxE {b r s : ι → ℝ} {I : Finset ι} {f g : ι →₀ ℕ}
    (hr : boxE b I r) (hs : boxE b I s)
    (e : r + realDigitsE f = s + realDigitsE g) : r = s ∧ f = g := by
  have aux {a d : ι → ℝ} (ha : boxE b I a) (hd : boxE b I d) (i : ι) :
      d i < a i+1 := by
    by_cases hi : i ∈ I
    · have h1 := ha.1.2.1 i
      rcases h1.eq_or_lt with he|he
      · have h2 := (hd.2 i hi).2 (ha.1.2.2 i hi he.symm); linarith
      · linarith [(hd.2 i hi).1]
    simp [ha.1.1 _ hi,hd.1.1 _ hi]
  have eq : f = g := by
    ext i
    have en := congrFun e i
    simp only [Pi.add_apply,realDigitsE] at en
    have e1 : f i < g i+1 := by
      exact_mod_cast (show (f i : ℝ) < ↑(g i)+1 by linarith [aux hr hs i])
    have e2 : g i < f i+1 := by
      exact_mod_cast (show (g i : ℝ) < ↑(f i)+1 by linarith [aux hs hr i])
    omega
  rw [eq] at e
  exact ⟨add_right_cancel e,eq⟩

lemma box_heightE [Nonempty ι] {v : ι → ZVecE N} {a w : ι → ℝ} (ga : generalE v a)
    {I : Finset ι} (ha : a ∈ attainableE v I) (q : boxE (dirE v a I) I w) :
    ∑ i, w i < (I.card : ℝ) := by
  obtain ⟨i,hi,hp⟩ := has_dirE ga ha
  rw [total_onE q.1.1]
  have e : (∑ j ∈ I, w j) < ∑ _ ∈ I, (1:ℝ) :=
    sum_lt_sum (fun j hj => (q.2 j hj).1) ⟨i,hi,(q.2 i hi).2 hp⟩
  simpa using e

def gridE (v : ι → ZVecE N) : Finset (ZVecE N) :=
  Fintype.piFinset (fun j => Icc (-(∑ i, |v i j|)) (∑ i, |v i j|))

lemma box_gridE {v : ι → ZVecE N} {b w : ι → ℝ} {I : Finset ι}
    {z : ZVecE N} {x : ℝ} (h : boxE b I w) (e : mapE v w = (x,castE z)) :
    z ∈ gridE v := by
  apply Fintype.mem_piFinset.mpr
  intro j
  rw [mem_Icc,← abs_le]
  have ez := congrFun (congrArg Prod.snd e) j
  change (∑ i, w i • castE (v i)) j = (z j:ℝ) at ez
  simp [castE] at ez
  have bound : |(z j:ℝ)| ≤ ∑ i, |(v i j:ℝ)| := by
    rw [← ez]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    have hw : w i ≤ 1 := by
      by_cases hi : i ∈ I
      · exact (h.2 i hi).1
      rw [h.1.1 i hi]; norm_num
    rw [abs_mul,abs_of_nonneg (h.1.2.1 i)]
    exact mul_le_of_le_one_left (abs_nonneg _) hw
  exact_mod_cast bound

noncomputable def atomsE (v : ι → ZVecE N) (c a : ι → ℝ) (j : ℕ) :
    Finset (Finset ι × ZVecE N) :=
  ((univ : Finset (Finset ι)) ×ˢ gridE v).filter (fun q =>
    tileE v c a q.1 ∧ ∃ w, boxE (dirE v a q.1) q.1 w ∧ mapE v w = (↑j,castE q.2))

lemma mem_atomsE {v : ι → ZVecE N} {c a : ι → ℝ} {j : ℕ} {q : Finset ι × ZVecE N} :
    q ∈ atomsE v c a j ↔
    tileE v c a q.1 ∧ ∃ w, boxE (dirE v a q.1) q.1 w ∧ mapE v w = (↑j,castE q.2) := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => ?_⟩
  obtain ⟨w,b,e⟩ := h.2
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,box_gridE b e⟩,h⟩

def shiftE (v : ι → ZVecE N) (f : ι →₀ ℕ) : ZVecE N :=
  fun j => ∑ i, (f i:ℤ) * v i j

lemma weightE {I : Finset ι} {f : ι →₀ ℕ} (h : f.support ⊆ I) :
    ∑ i, realDigitsE f i = (↑(∑ i ∈ I, f i):ℝ) := by
  rw [total_onE (supportE h),Nat.cast_sum]; rfl

lemma digits_imageE (v : ι → ZVecE N) {I : Finset ι} {f : ι →₀ ℕ} (h : f.support ⊆ I) :
    mapE v (realDigitsE f) = (↑(∑ i ∈ I, f i),castE (shiftE v f)) := by
  apply Prod.ext
  · exact weightE h
  · funext j
    change (∑ i, realDigitsE f i • castE (v i)) j = _
    simp [castE,realDigitsE,shiftE]

lemma cast_addE (x y : ZVecE N) : castE (x+y) = castE x + castE y := by
  funext i; simp [castE]

lemma cast_subE (x y : ZVecE N) : castE (x-y) = castE x - castE y := by
  funext i; simp [castE]

lemma cast_injE : Function.Injective (@castE N) := by
  intro x y h
  funext j
  exact Int.cast_injective (congrFun h j : (x j : ℝ) = ↑(y j))

abbrev PieceE (ι : Type) (N : ℕ) := Σ _j : ℕ, Σ _q : Finset ι × ZVecE N, ι →₀ ℕ

noncomputable def piecesE (v : ι → ZVecE N) (c a : ι → ℝ) (d n : ℕ) :
    Finset (PieceE ι N) :=
  (range (d+1)).sigma fun j =>
    (atomsE v c a j).sigma fun q => if j ≤ n then q.1.finsuppAntidiag (n-j) else ∅

def outputE (v : ι → ZVecE N) (x : PieceE ι N) := x.2.1.2 + shiftE v x.2.2

lemma mem_piecesE {v : ι → ZVecE N} {c a : ι → ℝ} {d n j : ℕ}
    {I : Finset ι} {z : ZVecE N} {f : ι →₀ ℕ} :
    (⟨j,⟨(I,z),f⟩⟩ : PieceE ι N) ∈ piecesE v c a d n ↔
      j ≤ d ∧ (I,z) ∈ atomsE v c a j ∧ j ≤ n ∧ f ∈ I.finsuppAntidiag (n-j) := by
  simp only [piecesE,mem_sigma,mem_range,Nat.lt_succ_iff]
  by_cases h : j ≤ n <;> simp [h]

lemma pieces_toE {v : ι → ZVecE N} {c a : ι → ℝ} {d n j : ℕ}
    {I : Finset ι} {z : ZVecE N} {f : ι →₀ ℕ}
    (hx : (⟨j,⟨(I,z),f⟩⟩ : PieceE ι N) ∈ piecesE v c a d n) :
    tileE v c a I ∧ ∃ w, boxE (dirE v a I) I w ∧ mapE v w = (↑j,castE z) ∧
    sideE (dirE v a I) I (w+realDigitsE f) ∧
    mapE v (w+realDigitsE f) = (↑n,castE (z+shiftE v f)) := by
  obtain ⟨_,hz,hn,hf⟩ := mem_piecesE.mp hx
  obtain ⟨ht,w,hw,e⟩ := mem_atomsE.mp hz
  obtain ⟨hs,sub⟩ := mem_finsuppAntidiag.mp hf
  refine ⟨ht,w,hw,e,add_boxE hw sub,?_⟩
  rw [map_add,e,digits_imageE v sub,hs,cast_addE,Nat.cast_sub hn]
  apply Prod.ext
  · change (j:ℝ) + (↑n-↑j) = ↑n; ring
  · rfl

lemma pieces_injE {v : ι → ZVecE N} {c : ι → ℝ} (p : separatesE v c)
    (a : ι → ℝ) (d n : ℕ) :
    Set.InjOn (outputE v) (↑(piecesE v c a d n) : Set (PieceE ι N)) := by
  rintro ⟨j,⟨⟨I,z⟩,f⟩⟩ hx ⟨k,⟨⟨J,y⟩,g⟩⟩ hy e
  change z + shiftE v f = y + shiftE v g at e
  obtain ⟨ti,r,br,er,sr,mr⟩ := pieces_toE hx
  obtain ⟨tj,s,bs,es,ss,ms⟩ := pieces_toE hy
  have eq := tile_uniqueE p ti tj sr ss (by rw [mr,ms,e])
  obtain ⟨rfl,h⟩ := eq
  obtain ⟨rfl,rfl⟩ := unique_boxE br bs h
  have he := er.symm.trans es
  obtain ⟨e1,e2⟩ := Prod.mk.inj he
  have := (Nat.cast_injective e1 : j = k)
  have := cast_injE e2
  subst k; subst y; rfl

lemma pieces_coverE [Nonempty ι] {v : ι → ZVecE N} {c a : ι → ℝ} (p : separatesE v c)
    (ga : generalE v a) {d : ℕ} (hd : Module.finrank ℝ (mapE v).range = d+1)
    (n : ℕ) (z : ZVecE N) (hc : coneE v (↑n,castE z)) :
    z ∈ (piecesE v c a d n).image (outputE v) := by
  obtain ⟨I,w,t,sw,ew⟩ := tile_existsE p ga hc
  obtain ⟨r,f,br,sub,h⟩ := split_boxE sw
  let k := ∑ i ∈ I, f i
  have e : mapE v r + ((k:ℝ),castE (shiftE v f)) = ((n:ℝ),castE z) := by
    rw [← ew,← h,map_add,digits_imageE v sub]
  have e1 : (∑ i, r i) + (k:ℝ) = (n:ℝ) := congrArg Prod.fst e
  have kn : k ≤ n := by
    have hr := sum_nonneg (s := univ) (fun i _ => br.1.2.1 i)
    exact_mod_cast (show (k:ℝ) ≤ (n:ℝ) by linarith)
  have er : mapE v r = (↑(n-k),castE (z-shiftE v f)) := by
    rw [eq_sub_of_add_eq e,cast_subE,Nat.cast_sub kn]; rfl
  have jd : n-k ≤ d := by
    have hr := box_heightE ga t.2 br
    rw [tile_rankE p ga t,hd] at hr
    have hl : (↑(n-k):ℝ) < ↑(d+1) := by rw [Nat.cast_sub kn]; linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast hl)
  refine mem_image.mpr ⟨⟨n-k,⟨(I,z-shiftE v f),f⟩⟩,mem_piecesE.mpr
    ⟨jd,mem_atomsE.mpr ⟨t,r,br,er⟩,Nat.sub_le _ _,mem_finsuppAntidiag.mpr
      ⟨(Nat.sub_sub_self kn).symm,sub⟩⟩,?_⟩
  exact sub_add_cancel _ _

lemma piece_countE {v : ι → ZVecE N} {c a : ι → ℝ} (p : separatesE v c)
    (ga : generalE v a) {d : ℕ} (hd : Module.finrank ℝ (mapE v).range = d+1)
    (n : ℕ) :
    (piecesE v c a d n).card =
      ∑ j ∈ range (d+1), (atomsE v c a j).card * (n+d-j).choose d := by
  rw [piecesE,card_sigma]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [card_sigma,← smul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro q hq
  have hc := (tile_rankE p ga (mem_atomsE.mp hq).1).trans hd
  split
  · next h =>
    rw [card_finsuppAntidiag_nat_eq_choose,hc,show d+1+(n-j)-1 = n+d-j by omega]
    exact (Nat.choose_symm_of_eq_add (by omega : n+d-j = (n-j)+d))
  · next h =>
    rw [card_empty,Nat.choose_eq_zero_of_lt (by omega : n+d-j < d)]

lemma cone_countE [Nonempty ι] {v : ι → ZVecE N} {c a : ι → ℝ} (p : separatesE v c)
    (ga : generalE v a) {d : ℕ} (hd : Module.finrank ℝ (mapE v).range = d+1)
    (n : ℕ) :
    let U := {z : ZVecE N | coneE v (↑n,castE z)}
    U.Finite ∧ U.ncard = ∑ j ∈ range (d+1), (atomsE v c a j).card * (n+d-j).choose d := by
  have e : {z : ZVecE N | coneE v (↑n,castE z)} =
      ↑((piecesE v c a d n).image (outputE v)) := by
    ext z
    constructor
    · exact pieces_coverE p ga hd n z
    · intro hh
      obtain ⟨⟨j,⟨⟨I,y⟩,f⟩⟩,hy,rfl⟩ := mem_image.mp hh
      obtain ⟨_,w,_,_,sw,ew⟩ := pieces_toE hy
      exact ⟨_,sw.2.1,ew⟩
  dsimp only
  rw [e,Set.ncard_coe_finset,card_image_of_injOn (pieces_injE p a d n),piece_countE p ga hd]
  exact ⟨finite_toSet _,rfl⟩

noncomputable def hullE (v : ι → ZVecE N) :=
  convexHull ℝ (Set.range (fun i => castE (v i)))

def pointsE (v : ι → ZVecE N) (n : ℕ) : Set (ZVecE N) :=
  {z | ∃ x ∈ hullE v, (n:ℝ) • x = castE z}

omit [Fintype ι] in
lemma basicE (v : ι → ZVecE N) (i : ι) : castE (v i) ∈ hullE v :=
  subset_convexHull ℝ _ ⟨i,rfl⟩

lemma unitE {v : ι → ZVecE N} {x : VecE N} : x ∈ hullE v ↔ coneE v (1,x) := by
  have hh : hullE v ⊆ {x | coneE v (1,x)} := by
    apply convexHull_min
    · rintro _ ⟨i,rfl⟩
      refine ⟨fun j => if j = i then 1 else 0,fun j => by dsimp; split <;> norm_num,?_⟩
      simp [mapE,ite_smul]
    · rintro a ⟨u,hu,eu⟩ b ⟨w,hw,ew⟩ r s hr hs hrs
      refine ⟨r • u + s • w,fun j => add_nonneg (mul_nonneg hr (hu j)) (mul_nonneg hs (hw j)),?_⟩
      rw [map_add,map_smul,map_smul,eu,ew]
      exact Prod.ext (by simp [hrs]) rfl
  refine ⟨fun h => hh h,?_⟩
  rintro ⟨w,hw,e⟩
  have e1 : ∑ i, w i = 1 := totalE e
  have e2 : ∑ i, w i • castE (v i) = x := congrArg Prod.snd e
  rw [← e2]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => hw i) e1 (fun i _ => basicE v i)

lemma points_coneE [Nonempty ι] (v : ι → ZVecE N) (n : ℕ) :
    pointsE v n = {z : ZVecE N | coneE v (↑n,castE z)} := by
  ext z
  constructor
  · rintro ⟨x,hx,ez⟩
    obtain ⟨w,hw,e⟩ := unitE.mp hx
    refine ⟨(n:ℝ) • w,fun i => mul_nonneg (Nat.cast_nonneg _) (hw _),?_⟩
    rw [map_smul,e,← ez]
    exact Prod.ext (by simp) rfl
  · rintro ⟨w,hw,e⟩
    by_cases hn : n = 0
    · subst n
      have h0 : w = 0 := by
        funext i; have b := boundE hw e i
        exact le_antisymm (by simpa using b) (hw i)
      rw [h0,map_zero] at e
      obtain ⟨i⟩ := ‹Nonempty ι›
      exact ⟨_,basicE v i,by rw [Nat.cast_zero,zero_smul]; exact congrArg Prod.snd e⟩
    have nz : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    refine ⟨(n:ℝ)⁻¹ • castE z,unitE.mpr ⟨(n:ℝ)⁻¹ • w,fun i =>
      mul_nonneg (by positivity) (hw i),?_⟩,smul_inv_smul₀ nz _⟩
    rw [map_smul,e]; exact Prod.ext (by simp [nz]) rfl

lemma height_formulaE [Nonempty ι] (v : ι → ZVecE N) {d : ℕ}
    (hd : Module.finrank ℝ (mapE v).range = d+1) :
    ∃ h : ℕ → ℕ, ∀ n : ℕ, (pointsE v n).Finite ∧
      (pointsE v n).ncard = ∑ j ∈ range (d+1), h j * (n+d-j).choose d := by
  obtain ⟨c,_,p⟩ := genericE (annihilatorE v)
  obtain ⟨a,hp,ha⟩ := genericE (attainableE v)
  refine ⟨fun j => (atomsE v c a j).card, fun n => ?_⟩
  rw [points_coneE]
  exact cone_countE (v := v) (c := c) p (a := a) ⟨hp,ha⟩ hd n

open Polynomial

omit [Fintype ι] in
lemma zero_gridE [Nonempty ι] (v : ι → ZVecE N) : pointsE v 0 = {0} := by
  ext z
  have hz : castE (0 : ZVecE N) = 0 := by funext i; simp [castE]
  constructor
  · rintro ⟨_,_,e⟩
    rw [Nat.cast_zero,zero_smul] at e
    exact Set.mem_singleton_iff.mpr (cast_injE (e.symm.trans hz.symm))
  · rintro (rfl : z = 0)
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨_,basicE v i,by simp [hz]⟩

def expansionE (v : ι → ZVecE N) (d : ℕ) (h : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ((pointsE v n).ncard:ℝ) =
    ∑ j ∈ range (d+1), h j * ((n+d-j).choose d : ℝ)

omit [Fintype ι] in
lemma unique_heightsE {v : ι → ZVecE N} {d : ℕ} {g h : ℕ → ℝ}
    (a : expansionE v d g) (b : expansionE v d h) (j : ℕ) (hj : j ≤ d) : g j = h j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have e := sub_eq_zero.mpr ((a j).symm.trans (b j))
    rw [← sum_sub_distrib,sum_eq_single_of_mem j (mem_range.mpr (by omega))] at e
    · simpa [show j+d-j = d by omega] using sub_eq_zero.mp e
    · intro k hk ne
      rw [mem_range] at hk
      rcases lt_or_gt_of_ne ne with l|l
      · rw [ih k l (by omega),sub_self]
      · simp [Nat.choose_eq_zero_of_lt (by omega : j+d-k < d)]

omit [Fintype ι] in
lemma height_zeroE [Nonempty ι] {v : ι → ZVecE N} {d : ℕ} {h : ℕ → ℕ}
    (a : ∀ n : ℕ, (pointsE v n).ncard = ∑ j ∈ range (d+1), h j * (n+d-j).choose d) :
    h 0 = 1 := by
  have e := a 0
  rw [zero_gridE,Set.ncard_singleton,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))] at e
  · simpa using e.symm
  · intro i hi ne; rw [mem_range] at hi
    simp [Nat.choose_eq_zero_of_lt (by omega : d-i < d)]

noncomputable def termE (d j : ℕ) :=
  (descPochhammer ℚ d).comp (X-C (-(↑(d-j):ℚ)))

noncomputable def ehrhartE (d : ℕ) (h : ℕ → ℕ) : ℚ[X] :=
  ∑ j ∈ range (d+1), C ((h j:ℚ) / d.factorial) * termE d j

lemma term_boundE (d j : ℕ) : (termE d j).natDegree = d ∧ (termE d j).coeff d = 1 := by
  have e : (termE d j).natDegree = d := by
    rw [termE,natDegree_comp,descPochhammer_natDegree,natDegree_X_sub_C,mul_one]
  have hm : (termE d j).Monic := (monic_descPochhammer ℚ d).comp (monic_X_sub_C _)
    (by rw [natDegree_X_sub_C]; decide)
  exact ⟨e,by simpa only [e] using hm.coeff_natDegree⟩

lemma degree_exactE {d : ℕ} {h : ℕ → ℕ} (e : h 0 = 1) : (ehrhartE d h).degree = ↑d := by
  apply le_antisymm
  · apply natDegree_le_iff_degree_le.mp
    apply natDegree_sum_le_of_forall_le
    intro j _
    exact natDegree_mul_le.trans (by rw [natDegree_C,(term_boundE d j).1,zero_add])
  · apply le_degree_of_ne_zero
    rw [ehrhartE,finsetSum_coeff]
    apply ne_of_gt
    apply sum_pos'
    · intro j _; rw [coeff_C_mul,(term_boundE d j).2]; positivity
    · exact ⟨0,mem_range.mpr (by omega),by rw [coeff_C_mul,(term_boundE d 0).2,e]; positivity⟩

lemma eval_exactE (d : ℕ) (h : ℕ → ℕ) (n : ℕ) :
    (ehrhartE d h).eval (n : ℚ) = ↑(∑ j ∈ range (d+1), h j * (n+d-j).choose d) := by
  rw [ehrhartE,eval_finsetSum,Nat.cast_sum]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [eval_mul,eval_C,termE,eval_comp,eval_sub,eval_X,eval_C,Nat.cast_mul,
    Nat.cast_choose_eq_descPochhammer_div,show n+d-j = n+(d-j) by omega,Nat.cast_add,sub_neg_eq_add]
  ring

lemma dim_hullE [Nonempty ι] (v : ι → ZVecE N) :
    Module.finrank ℝ (mapE v).range =
      Module.finrank ℝ (vectorSpan ℝ (hullE v)) + 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let p := castE (v i₀)
  let V := vectorSpan ℝ (hullE v)
  let W := (mapE v).range
  have hp : p ∈ hullE v := basicE v i₀
  have hW (x) (hx : x ∈ hullE v) : ((1 : ℝ),x) ∈ W := by
    obtain ⟨w,_,hw⟩ := unitE.mp hx
    exact ⟨w, hw⟩
  have hV : V ≤ W.comap (LinearMap.inr ℝ ℝ (VecE N)) := by
    dsimp [V]; rw [vectorSpan_eq_span_vsub_set_right ℝ hp, Submodule.span_le]
    rintro _ ⟨x,hx,rfl⟩
    change ((0:ℝ),x -ᵥ p) ∈ W
    simpa [Prod.mk_sub_mk,vsub_eq_sub] using W.sub_mem (hW x hx) (hW p hp)
  let L : (ℝ × V) →ₗ[ℝ] SpaceE N :=
    { toFun := fun r => (r.1,(r.2 : VecE N) + r.1 • p)
      map_add' := fun x y => by simp [add_smul]; abel
      map_smul' := fun x y => by simp [smul_add,smul_smul] }
  have hL (r : ℝ × V) : L r ∈ W := by
    have h : ((0:ℝ),(r.2 : VecE N)) ∈ W := hV r.2.property
    simpa [L,Prod.smul_mk,Prod.mk_add_mk] using W.add_mem h (W.smul_mem r.1 (hW p hp))
  let f := L.codRestrict W hL
  have bij : Function.Bijective f := by
    constructor
    · intro r s h
      have eq : L r = L s := congrArg Subtype.val h
      have e : r.1 = s.1 := congrArg (fun x : SpaceE N => x.1) eq
      refine Prod.ext e (Subtype.ext ?_)
      have e' : (r.2:VecE N) + r.1 • p = (s.2:VecE N) + s.1 • p := congrArg Prod.snd eq
      rw [e] at e'
      exact add_right_cancel e'
    · rintro ⟨_,w,rfl⟩
      have hy : ∑ i, w i • (castE (v i)-p) ∈ V :=
        V.sum_mem fun i _ => V.smul_mem _ (vsub_mem_vectorSpan ℝ (basicE v i) hp)
      refine ⟨(∑ i, w i,⟨_,hy⟩),Subtype.ext ?_⟩
      change (∑ i, w i,(∑ i, w i • (castE (v i)-p)) + (∑ i, w i) • p) = mapE v w
      simp [mapE, smul_sub, sum_sub_distrib, sum_smul]
  have d := (LinearEquiv.ofBijective f bij).finrank_eq
  rw [Module.finrank_prod,Module.finrank_self,add_comm] at d
  exact d.symm

lemma binomial_heightE [Nonempty ι] (v : ι → ZVecE N) {d : ℕ}
    (hd : Module.finrank ℝ (vectorSpan ℝ (hullE v)) = d) :
    ∃ h : ℕ → ℕ, expansionE v d (fun j => (h j:ℝ)) := by
  obtain ⟨h,H⟩ := height_formulaE v ((dim_hullE v).trans (congrArg (· + 1) hd))
  refine ⟨h, fun n => ?_⟩
  rw [(H n).2]
  push_cast
  rfl

def claim_43 : Prop :=
    ∀ (κ : Type) [Fintype κ] [Nonempty κ] (N d : ℕ) (v : κ → ZVecE N),
    Module.finrank ℝ (affineSpan ℝ (hullE v)).direction = d →
    ∃ p : ℚ[X], p.degree = ↑d ∧ ∀ n : ℕ, (pointsE v n).Finite ∧
      p.eval (n : ℚ) = ((pointsE v n).ncard : ℚ)

theorem prove_claim_43 : claim_43 := by
  intro κ _ _ n d v hd
  rw [direction_affineSpan] at hd
  obtain ⟨h,H⟩ := height_formulaE v ((dim_hullE v).trans (congrArg (· + 1) hd))
  refine ⟨ehrhartE d h, degree_exactE (height_zeroE (v:=v) (fun m => (H m).2)),
    fun m => ⟨(H m).1,?_⟩⟩
  rw [(H m).2,eval_exactE]

def claim_44 : Prop :=
    ∀ (κ : Type) [Fintype κ] [Nonempty κ] (N d : ℕ) (v : κ → ZVecE N),
    Module.finrank ℝ (affineSpan ℝ (hullE v)).direction = d →
    ∃ h : ℕ → ℝ, expansionE v d h ∧
      ∀ g : ℕ → ℝ, expansionE v d g → ∀ j ≤ d, g j = h j

theorem prove_claim_44 : claim_44 := by
  intro κ _ _ n d v hd
  rw [direction_affineSpan] at hd
  obtain ⟨h,H⟩ := binomial_heightE v hd
  exact ⟨_, H, fun _ hg => unique_heightsE hg H⟩

def claim_45 : Prop :=
    ∀ (κ : Type) [Fintype κ] [Nonempty κ] (N d : ℕ) (v : κ → ZVecE N),
    Module.finrank ℝ (affineSpan ℝ (hullE v)).direction = d →
    ∀ h : ℕ → ℝ, expansionE v d h → ∀ j ≤ d, 0 ≤ h j

theorem prove_claim_45 : claim_45 := by
  intro κ _ _ n d v hd h H j hj
  rw [direction_affineSpan] at hd
  obtain ⟨g,G⟩ := binomial_heightE v hd
  rw [unique_heightsE H G j hj]
  exact Nat.cast_nonneg _

lemma splitTestP (d k : ℕ) (b : ℕ → ℤ)
    (z : rootCheckP k (growP k b) = true)
    (h : testP (d+1) (k+1) (raiseP k b) = true)
    (i : testP d (k+2) (raiseP (k+1) (raiseP k (growP k b))) = true) :
    testP (d+2) k b = true := by
  simp only [testP,z,h,i,Bool.and_self]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP9 : testP 5 11 (raiseP 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP10 : testP 4 12 (raiseP 11 (raiseP 10 (growP 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP8 : testP 6 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP)))))))) = true := by
  apply splitTestP 4 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP))))))))
  · decide +kernel
  · exact rzP9
  · exact rzP10

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP11 : testP 5 11 (raiseP 10 (raiseP 9 (growP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP)))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP7 : testP 7 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP))))))) = true := by
  apply splitTestP 5 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP)))))))
  · decide +kernel
  · exact rzP8
  · exact rzP11

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP13 : testP 5 11 (raiseP 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP)))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP14 : testP 4 12 (raiseP 11 (raiseP 10 (growP 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP)))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP12 : testP 6 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP))))))))) = true := by
  apply splitTestP 4 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP)))))))))
  · decide +kernel
  · exact rzP13
  · exact rzP14

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP6 : testP 8 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP)))))) = true := by
  apply splitTestP 6 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP))))))
  · decide +kernel
  · exact rzP7
  · exact rzP12

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP17 : testP 5 11 (raiseP 10 (raiseP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP)))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP18 : testP 4 12 (raiseP 11 (raiseP 10 (growP 10 (raiseP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP)))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP16 : testP 6 10 (raiseP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP))))))))) = true := by
  apply splitTestP 4 10 (raiseP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP)))))))))
  · decide +kernel
  · exact rzP17
  · exact rzP18

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP19 : testP 5 11 (raiseP 10 (raiseP 9 (growP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP15 : testP 7 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP)))))))) = true := by
  apply splitTestP 5 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP))))))))
  · decide +kernel
  · exact rzP16
  · exact rzP19

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP5 : testP 9 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP))))) = true := by
  apply splitTestP 7 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP)))))
  · decide +kernel
  · exact rzP6
  · exact rzP15

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP23 : testP 5 11 (raiseP 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP)))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP24 : testP 4 12 (raiseP 11 (raiseP 10 (growP 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP)))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP22 : testP 6 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP))))))))) = true := by
  apply splitTestP 4 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP)))))))))
  · decide +kernel
  · exact rzP23
  · exact rzP24

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP25 : testP 5 11 (raiseP 10 (raiseP 9 (growP 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP21 : testP 7 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP)))))))) = true := by
  apply splitTestP 5 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP))))))))
  · decide +kernel
  · exact rzP22
  · exact rzP25

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP27 : testP 5 11 (raiseP 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP28 : testP 4 12 (raiseP 11 (raiseP 10 (growP 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP))))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP26 : testP 6 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP)))))))))) = true := by
  apply splitTestP 4 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP))))))))))
  · decide +kernel
  · exact rzP27
  · exact rzP28

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP20 : testP 8 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP))))))) = true := by
  apply splitTestP 6 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP)))))))
  · decide +kernel
  · exact rzP21
  · exact rzP26

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP4 : testP 10 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP)))) = true := by
  apply splitTestP 8 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP))))
  · decide +kernel
  · exact rzP5
  · exact rzP20

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP33 : testP 5 11 (raiseP 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP)))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP34 : testP 4 12 (raiseP 11 (raiseP 10 (growP 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP)))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP32 : testP 6 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP))))))))) = true := by
  apply splitTestP 4 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP)))))))))
  · decide +kernel
  · exact rzP33
  · exact rzP34

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP35 : testP 5 11 (raiseP 10 (raiseP 9 (growP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP31 : testP 7 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP)))))))) = true := by
  apply splitTestP 5 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP))))))))
  · decide +kernel
  · exact rzP32
  · exact rzP35

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP37 : testP 5 11 (raiseP 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP38 : testP 4 12 (raiseP 11 (raiseP 10 (growP 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP))))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP36 : testP 6 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP)))))))))) = true := by
  apply splitTestP 4 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP))))))))))
  · decide +kernel
  · exact rzP37
  · exact rzP38

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP30 : testP 8 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP))))))) = true := by
  apply splitTestP 6 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP)))))))
  · decide +kernel
  · exact rzP31
  · exact rzP36

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP41 : testP 5 11 (raiseP 10 (raiseP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP42 : testP 4 12 (raiseP 11 (raiseP 10 (growP 10 (raiseP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP))))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP40 : testP 6 10 (raiseP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP)))))))))) = true := by
  apply splitTestP 4 10 (raiseP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP))))))))))
  · decide +kernel
  · exact rzP41
  · exact rzP42

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP43 : testP 5 11 (raiseP 10 (raiseP 9 (growP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP)))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP39 : testP 7 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP))))))))) = true := by
  apply splitTestP 5 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP)))))))))
  · decide +kernel
  · exact rzP40
  · exact rzP43

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP29 : testP 9 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP)))))) = true := by
  apply splitTestP 7 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 startP))))))
  · decide +kernel
  · exact rzP30
  · exact rzP39

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP3 : testP 11 5 (raiseP 4 (raiseP 3 (raiseP 2 startP))) = true := by
  apply splitTestP 9 5 (raiseP 4 (raiseP 3 (raiseP 2 startP)))
  · decide +kernel
  · exact rzP4
  · exact rzP29

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP49 : testP 5 11 (raiseP 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP)))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP50 : testP 4 12 (raiseP 11 (raiseP 10 (growP 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP)))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP48 : testP 6 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP))))))))) = true := by
  apply splitTestP 4 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP)))))))))
  · decide +kernel
  · exact rzP49
  · exact rzP50

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP51 : testP 5 11 (raiseP 10 (raiseP 9 (growP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP47 : testP 7 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP)))))))) = true := by
  apply splitTestP 5 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP))))))))
  · decide +kernel
  · exact rzP48
  · exact rzP51

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP53 : testP 5 11 (raiseP 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP54 : testP 4 12 (raiseP 11 (raiseP 10 (growP 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP))))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP52 : testP 6 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP)))))))))) = true := by
  apply splitTestP 4 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP))))))))))
  · decide +kernel
  · exact rzP53
  · exact rzP54

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP46 : testP 8 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP))))))) = true := by
  apply splitTestP 6 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP)))))))
  · decide +kernel
  · exact rzP47
  · exact rzP52

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP57 : testP 5 11 (raiseP 10 (raiseP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP58 : testP 4 12 (raiseP 11 (raiseP 10 (growP 10 (raiseP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP))))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP56 : testP 6 10 (raiseP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP)))))))))) = true := by
  apply splitTestP 4 10 (raiseP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP))))))))))
  · decide +kernel
  · exact rzP57
  · exact rzP58

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP59 : testP 5 11 (raiseP 10 (raiseP 9 (growP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP)))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP55 : testP 7 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP))))))))) = true := by
  apply splitTestP 5 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP)))))))))
  · decide +kernel
  · exact rzP56
  · exact rzP59

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP45 : testP 9 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP)))))) = true := by
  apply splitTestP 7 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP))))))
  · decide +kernel
  · exact rzP46
  · exact rzP55

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP63 : testP 5 11 (raiseP 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP64 : testP 4 12 (raiseP 11 (raiseP 10 (growP 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP))))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP62 : testP 6 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP)))))))))) = true := by
  apply splitTestP 4 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP))))))))))
  · decide +kernel
  · exact rzP63
  · exact rzP64

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP65 : testP 5 11 (raiseP 10 (raiseP 9 (growP 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP)))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP61 : testP 7 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP))))))))) = true := by
  apply splitTestP 5 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP)))))))))
  · decide +kernel
  · exact rzP62
  · exact rzP65

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP67 : testP 5 11 (raiseP 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP)))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP68 : testP 4 12 (raiseP 11 (raiseP 10 (growP 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP)))))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP66 : testP 6 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP))))))))))) = true := by
  apply splitTestP 4 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP)))))))))))
  · decide +kernel
  · exact rzP67
  · exact rzP68

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP60 : testP 8 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP)))))))) = true := by
  apply splitTestP 6 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP))))))))
  · decide +kernel
  · exact rzP61
  · exact rzP66

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP44 : testP 10 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP))))) = true := by
  apply splitTestP 8 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 startP)))))
  · decide +kernel
  · exact rzP45
  · exact rzP60

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP2 : testP 12 4 (raiseP 3 (raiseP 2 startP)) = true := by
  apply splitTestP 10 4 (raiseP 3 (raiseP 2 startP))
  · decide +kernel
  · exact rzP3
  · exact rzP44

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP75 : testP 5 11 (raiseP 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP)))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP76 : testP 4 12 (raiseP 11 (raiseP 10 (growP 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP)))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP74 : testP 6 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP))))))))) = true := by
  apply splitTestP 4 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP)))))))))
  · decide +kernel
  · exact rzP75
  · exact rzP76

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP77 : testP 5 11 (raiseP 10 (raiseP 9 (growP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP73 : testP 7 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP)))))))) = true := by
  apply splitTestP 5 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP))))))))
  · decide +kernel
  · exact rzP74
  · exact rzP77

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP79 : testP 5 11 (raiseP 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP80 : testP 4 12 (raiseP 11 (raiseP 10 (growP 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP))))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP78 : testP 6 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP)))))))))) = true := by
  apply splitTestP 4 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP))))))))))
  · decide +kernel
  · exact rzP79
  · exact rzP80

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP72 : testP 8 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP))))))) = true := by
  apply splitTestP 6 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP)))))))
  · decide +kernel
  · exact rzP73
  · exact rzP78

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP83 : testP 5 11 (raiseP 10 (raiseP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP84 : testP 4 12 (raiseP 11 (raiseP 10 (growP 10 (raiseP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP))))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP82 : testP 6 10 (raiseP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP)))))))))) = true := by
  apply splitTestP 4 10 (raiseP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP))))))))))
  · decide +kernel
  · exact rzP83
  · exact rzP84

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP85 : testP 5 11 (raiseP 10 (raiseP 9 (growP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP)))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP81 : testP 7 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP))))))))) = true := by
  apply splitTestP 5 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP)))))))))
  · decide +kernel
  · exact rzP82
  · exact rzP85

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP71 : testP 9 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP)))))) = true := by
  apply splitTestP 7 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP))))))
  · decide +kernel
  · exact rzP72
  · exact rzP81

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP89 : testP 5 11 (raiseP 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP90 : testP 4 12 (raiseP 11 (raiseP 10 (growP 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP))))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP88 : testP 6 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP)))))))))) = true := by
  apply splitTestP 4 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP))))))))))
  · decide +kernel
  · exact rzP89
  · exact rzP90

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP91 : testP 5 11 (raiseP 10 (raiseP 9 (growP 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP)))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP87 : testP 7 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP))))))))) = true := by
  apply splitTestP 5 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP)))))))))
  · decide +kernel
  · exact rzP88
  · exact rzP91

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP93 : testP 5 11 (raiseP 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP)))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP94 : testP 4 12 (raiseP 11 (raiseP 10 (growP 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP)))))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP92 : testP 6 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP))))))))))) = true := by
  apply splitTestP 4 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP)))))))))))
  · decide +kernel
  · exact rzP93
  · exact rzP94

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP86 : testP 8 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP)))))))) = true := by
  apply splitTestP 6 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP))))))))
  · decide +kernel
  · exact rzP87
  · exact rzP92

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP70 : testP 10 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP))))) = true := by
  apply splitTestP 8 6 (raiseP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP)))))
  · decide +kernel
  · exact rzP71
  · exact rzP86

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP99 : testP 5 11 (raiseP 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP100 : testP 4 12 (raiseP 11 (raiseP 10 (growP 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP))))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP98 : testP 6 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP)))))))))) = true := by
  apply splitTestP 4 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP))))))))))
  · decide +kernel
  · exact rzP99
  · exact rzP100

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP101 : testP 5 11 (raiseP 10 (raiseP 9 (growP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP)))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP97 : testP 7 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP))))))))) = true := by
  apply splitTestP 5 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP)))))))))
  · decide +kernel
  · exact rzP98
  · exact rzP101

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP103 : testP 5 11 (raiseP 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP)))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP104 : testP 4 12 (raiseP 11 (raiseP 10 (growP 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP)))))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP102 : testP 6 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP))))))))))) = true := by
  apply splitTestP 4 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP)))))))))))
  · decide +kernel
  · exact rzP103
  · exact rzP104

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP96 : testP 8 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP)))))))) = true := by
  apply splitTestP 6 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP))))))))
  · decide +kernel
  · exact rzP97
  · exact rzP102

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP107 : testP 5 11 (raiseP 10 (raiseP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP)))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP108 : testP 4 12 (raiseP 11 (raiseP 10 (growP 10 (raiseP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP)))))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP106 : testP 6 10 (raiseP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP))))))))))) = true := by
  apply splitTestP 4 10 (raiseP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP)))))))))))
  · decide +kernel
  · exact rzP107
  · exact rzP108

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP109 : testP 5 11 (raiseP 10 (raiseP 9 (growP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP))))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP105 : testP 7 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP)))))))))) = true := by
  apply splitTestP 5 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP))))))))))
  · decide +kernel
  · exact rzP106
  · exact rzP109

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP95 : testP 9 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP))))))) = true := by
  apply splitTestP 7 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP)))))))
  · decide +kernel
  · exact rzP96
  · exact rzP105

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP69 : testP 11 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP)))) = true := by
  apply splitTestP 9 5 (raiseP 4 (raiseP 3 (growP 3 (raiseP 2 startP))))
  · decide +kernel
  · exact rzP70
  · exact rzP95

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP1 : testP 13 3 (raiseP 2 startP) = true := by
  apply splitTestP 11 3 (raiseP 2 startP)
  · decide +kernel
  · exact rzP2
  · exact rzP69

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP117 : testP 5 11 (raiseP 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP118 : testP 4 12 (raiseP 11 (raiseP 10 (growP 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP116 : testP 6 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))) = true := by
  apply splitTestP 4 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))
  · decide +kernel
  · exact rzP117
  · exact rzP118

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP119 : testP 5 11 (raiseP 10 (raiseP 9 (growP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP115 : testP 7 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))) = true := by
  apply splitTestP 5 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))
  · decide +kernel
  · exact rzP116
  · exact rzP119

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP121 : testP 5 11 (raiseP 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP122 : testP 4 12 (raiseP 11 (raiseP 10 (growP 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP120 : testP 6 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))) = true := by
  apply splitTestP 4 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))))
  · decide +kernel
  · exact rzP121
  · exact rzP122

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP114 : testP 8 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))) = true := by
  apply splitTestP 6 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))
  · decide +kernel
  · exact rzP115
  · exact rzP120

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP125 : testP 5 11 (raiseP 10 (raiseP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP126 : testP 4 12 (raiseP 11 (raiseP 10 (growP 10 (raiseP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP124 : testP 6 10 (raiseP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))) = true := by
  apply splitTestP 4 10 (raiseP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))))
  · decide +kernel
  · exact rzP125
  · exact rzP126

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP127 : testP 5 11 (raiseP 10 (raiseP 9 (growP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP123 : testP 7 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))) = true := by
  apply splitTestP 5 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))
  · decide +kernel
  · exact rzP124
  · exact rzP127

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP113 : testP 9 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))) = true := by
  apply splitTestP 7 7 (raiseP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))
  · decide +kernel
  · exact rzP114
  · exact rzP123

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP131 : testP 5 11 (raiseP 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP132 : testP 4 12 (raiseP 11 (raiseP 10 (growP 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP130 : testP 6 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))) = true := by
  apply splitTestP 4 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))))
  · decide +kernel
  · exact rzP131
  · exact rzP132

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP133 : testP 5 11 (raiseP 10 (raiseP 9 (growP 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP129 : testP 7 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))) = true := by
  apply splitTestP 5 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))
  · decide +kernel
  · exact rzP130
  · exact rzP133

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP135 : testP 5 11 (raiseP 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP136 : testP 4 12 (raiseP 11 (raiseP 10 (growP 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP134 : testP 6 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))))) = true := by
  apply splitTestP 4 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))))
  · decide +kernel
  · exact rzP135
  · exact rzP136

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP128 : testP 8 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))) = true := by
  apply splitTestP 6 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))
  · decide +kernel
  · exact rzP129
  · exact rzP134

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP112 : testP 10 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))) = true := by
  apply splitTestP 8 6 (raiseP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))
  · decide +kernel
  · exact rzP113
  · exact rzP128

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP141 : testP 5 11 (raiseP 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP142 : testP 4 12 (raiseP 11 (raiseP 10 (growP 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP140 : testP 6 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))) = true := by
  apply splitTestP 4 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))))
  · decide +kernel
  · exact rzP141
  · exact rzP142

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP143 : testP 5 11 (raiseP 10 (raiseP 9 (growP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP139 : testP 7 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))) = true := by
  apply splitTestP 5 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))
  · decide +kernel
  · exact rzP140
  · exact rzP143

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP145 : testP 5 11 (raiseP 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP146 : testP 4 12 (raiseP 11 (raiseP 10 (growP 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP144 : testP 6 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))))) = true := by
  apply splitTestP 4 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))))
  · decide +kernel
  · exact rzP145
  · exact rzP146

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP138 : testP 8 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))) = true := by
  apply splitTestP 6 8 (raiseP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))
  · decide +kernel
  · exact rzP139
  · exact rzP144

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP149 : testP 5 11 (raiseP 10 (raiseP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP150 : testP 4 12 (raiseP 11 (raiseP 10 (growP 10 (raiseP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP148 : testP 6 10 (raiseP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))))) = true := by
  apply splitTestP 4 10 (raiseP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))))
  · decide +kernel
  · exact rzP149
  · exact rzP150

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP151 : testP 5 11 (raiseP 10 (raiseP 9 (growP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP147 : testP 7 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))) = true := by
  apply splitTestP 5 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))))
  · decide +kernel
  · exact rzP148
  · exact rzP151

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP137 : testP 9 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))) = true := by
  apply splitTestP 7 7 (raiseP 6 (raiseP 5 (growP 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))
  · decide +kernel
  · exact rzP138
  · exact rzP147

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP111 : testP 11 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))) = true := by
  apply splitTestP 9 5 (raiseP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))
  · decide +kernel
  · exact rzP112
  · exact rzP137

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP157 : testP 5 11 (raiseP 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP158 : testP 4 12 (raiseP 11 (raiseP 10 (growP 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP156 : testP 6 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))) = true := by
  apply splitTestP 4 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))))
  · decide +kernel
  · exact rzP157
  · exact rzP158

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP159 : testP 5 11 (raiseP 10 (raiseP 9 (growP 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP155 : testP 7 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))) = true := by
  apply splitTestP 5 9 (raiseP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))
  · decide +kernel
  · exact rzP156
  · exact rzP159

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP161 : testP 5 11 (raiseP 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP162 : testP 4 12 (raiseP 11 (raiseP 10 (growP 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP160 : testP 6 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))))) = true := by
  apply splitTestP 4 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))))
  · decide +kernel
  · exact rzP161
  · exact rzP162

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP154 : testP 8 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))) = true := by
  apply splitTestP 6 8 (raiseP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))
  · decide +kernel
  · exact rzP155
  · exact rzP160

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP165 : testP 5 11 (raiseP 10 (raiseP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP166 : testP 4 12 (raiseP 11 (raiseP 10 (growP 10 (raiseP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP164 : testP 6 10 (raiseP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))))) = true := by
  apply splitTestP 4 10 (raiseP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))))
  · decide +kernel
  · exact rzP165
  · exact rzP166

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP167 : testP 5 11 (raiseP 10 (raiseP 9 (growP 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP163 : testP 7 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))) = true := by
  apply splitTestP 5 9 (raiseP 8 (raiseP 7 (growP 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))))
  · decide +kernel
  · exact rzP164
  · exact rzP167

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP153 : testP 9 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))) = true := by
  apply splitTestP 7 7 (raiseP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))
  · decide +kernel
  · exact rzP154
  · exact rzP163

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP171 : testP 5 11 (raiseP 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP172 : testP 4 12 (raiseP 11 (raiseP 10 (growP 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP170 : testP 6 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))))) = true := by
  apply splitTestP 4 10 (raiseP 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))))
  · decide +kernel
  · exact rzP171
  · exact rzP172

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP173 : testP 5 11 (raiseP 10 (raiseP 9 (growP 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP169 : testP 7 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))) = true := by
  apply splitTestP 5 9 (raiseP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))))
  · decide +kernel
  · exact rzP170
  · exact rzP173

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP175 : testP 5 11 (raiseP 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP176 : testP 4 12 (raiseP 11 (raiseP 10 (growP 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP174 : testP 6 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))))) = true := by
  apply splitTestP 4 10 (raiseP 9 (raiseP 8 (growP 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))))))
  · decide +kernel
  · exact rzP175
  · exact rzP176

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP168 : testP 8 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))))) = true := by
  apply splitTestP 6 8 (raiseP 7 (raiseP 6 (growP 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))))))
  · decide +kernel
  · exact rzP169
  · exact rzP174

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP152 : testP 10 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP)))))) = true := by
  apply splitTestP 8 6 (raiseP 5 (raiseP 4 (growP 4 (raiseP 3 (raiseP 2 (growP 2 startP))))))
  · decide +kernel
  · exact rzP153
  · exact rzP168

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma rzP110 : testP 12 4 (raiseP 3 (raiseP 2 (growP 2 startP))) = true := by
  apply splitTestP 10 4 (raiseP 3 (raiseP 2 (growP 2 startP)))
  · decide +kernel
  · exact rzP111
  · exact rzP152

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma allRootCheckP : testP 14 2 startP = true := by
  apply splitTestP 12 2 startP
  · decide +kernel
  · exact rzP1
  · exact rzP110

theorem prove_rootBoundsP : rootBoundsP := zeros_allP allRootCheckP

def reading_42 : Prop := ∀ (n : ℕ) (S : Finset ℕ), admP n S → S.Nonempty →
    topP S ≤ 15 → ∀ z : ℂ, cvalP (polyP S) z = 0 → ‖z‖ ≤ (topP S : ℝ)

theorem prove_reading_42 : reading_42 := by
  intro n S a hs hm z hz
  exact (prove_rootBoundsP n S a hs hm z hz).1


/-- The pointwise equation numbered (5). -/
def pointwiseFiveP (S : Finset ℕ) (q : ℕ) : Prop :=
  (deltaP (polyP S)).eval (q : ℚ) =
    (∑ i ∈ S, (polyP (shiftP S i)).eval (q : ℚ)) +
    ∑ i ∈ S, (polyP (hatP S i)).eval (q : ℚ)

/-- The first line of (6), with the two original cardinalities. -/
def expandedSixP (S : Finset ℕ) (q : ℕ) : Prop :=
  2^(q-S.card : ℕ) * (polyP S).eval (↑q+1 : ℚ) - 2^(q-S.card : ℕ) * (polyP S).eval (q : ℚ) =
    (∑ i ∈ S, 2^(q-(shiftP S i).card) * (polyP (shiftP S i)).eval (q : ℚ)) +
    ∑ i ∈ S, 2^(q-(hatP S i).card-1) * (polyP (hatP S i)).eval (q : ℚ)

/-- The last line numbered (6), with the common factor distributed exactly as printed. -/
def collectedSixP (S : Finset ℕ) (q : ℕ) : Prop :=
  2^(q-S.card : ℕ) * (polyP S).eval (↑q+1 : ℚ) - 2^(q-S.card : ℕ) * (polyP S).eval (q : ℚ) =
    2^(q-S.card : ℕ) * (∑ i ∈ S, (polyP (shiftP S i)).eval (q : ℚ)) +
    2^(q-S.card : ℕ) * (∑ i ∈ S, (polyP (hatP S i)).eval (q : ℚ))

theorem collectFactorsP {S : Finset ℕ} (g : goodP S) (q : ℕ) :
    expandedSixP S q ↔ collectedSixP S q := by
  have rhs :
      (∑ i ∈ S, 2^(q-(shiftP S i).card) * (polyP (shiftP S i)).eval (q : ℚ)) +
        (∑ i ∈ S, 2^(q-(hatP S i).card-1) * (polyP (hatP S i)).eval (q : ℚ)) =
      2^(q-S.card : ℕ) * (∑ i ∈ S, (polyP (shiftP S i)).eval (q : ℚ)) +
        2^(q-S.card : ℕ) * (∑ i ∈ S, (polyP (hatP S i)).eval (q : ℚ)) := by
    rw [mul_sum, mul_sum]
    apply congrArg₂ (· + ·)
    · exact sum_congr rfl (fun i hi => by rw [(card_shP g hi).1])
    · refine sum_congr rfl ?_
      intro i hi
      have hcard : 0 < S.card := card_pos.mpr ⟨i,hi⟩
      rw [(card_shP g hi).2, show q-(S.card-1)-1 = q-S.card by omega]
  unfold expandedSixP collectedSixP
  rw [rhs]

theorem cancelFactorsP (S : Finset ℕ) (q : ℕ) :
    collectedSixP S q ↔ pointwiseFiveP S q := by
  unfold collectedSixP pointwiseFiveP
  rw [delta_evalP, ← mul_sub, ← mul_add]
  exact ⟨mul_left_cancel₀ (by positivity : (2 : ℚ)^(q-S.card) ≠ 0),
    congrArg ((2 : ℚ)^(q-S.card) * ·)⟩


def claim_19 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), admP (n+1) S →
    ∀ q : ℕ, topP S ≤ q →
      pointwiseFiveP S q ∧ expandedSixP S q ∧ collectedSixP S q

theorem prove_claim_19 : claim_19 := by
  intro n S a q hq
  have hu : expandedSixP S q := prove_firstLineAllP n S a q hq
  have hv := (collectFactorsP (adm_goodP a).1 q).mp hu
  exact ⟨(cancelFactorsP S q).mp hv,hu,hv⟩

def claim_17 : Prop :=
  ∀ S : Finset ℕ, (∃ n : ℕ, 1 ≤ n ∧ admP n S) →
    ∃ p : ℚ[X], ∀ n : ℕ, 1 ≤ n → admP n S →
      (numP n S : ℚ) = p.eval (n : ℚ) * 2^(n-S.card-1)

theorem prove_claim_17 : claim_17 :=
  fun S _ => ⟨polyP S, (prove_proofStep3923_17 S).2⟩

def claim_18 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), admP n S → S.Nonempty → (polyP S).eval (topP S : ℚ) = 0

theorem prove_claim_18 : claim_18 :=
  fun _ S _ => prove_proofStep3923_18 S

def claim_28 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), admP n S → S.Nonempty →
    ∀ k : ℕ, topP S < k → 0 < realP (polyP S) k

theorem prove_claim_28 : claim_28 :=
  fun n S a _ => prove_proofStep3923_28 n S a

def claim_22 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), admP n S → S.Nonempty →
    ∀ k : ℤ, ∃ z : ℤ, (polyP S).eval (k : ℚ) = ↑z

theorem prove_claim_22 : claim_22 := fun _ S _ _ => prove_proofStep3923_22 S

def claim_25 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), admP n S → S.Nonempty → ∀ k : ℝ,
    (polyP S).map (Rat.castHom ℝ) =
    ∑ j ∈ range (topP S+1), C (((diffP j (polyP S)).map (Rat.castHom ℝ)).eval k) * binExtP k j

theorem prove_claim_25 : claim_25 := fun n S ha _ => prove_proofStep3923_25 n S ha ℝ

end Audit.A4034

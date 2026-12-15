import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4033

open Finset
open scoped symmDiff

def initialN (n : ℕ) : Finset ℕ := Icc 1 n

def layer (U : Finset ℕ) (r : ℕ) := powersetCard r U
def uniformFam (n r : ℕ) (F : Finset (Finset ℕ)) : Prop := F ⊆ layer (initialN n) r
def meetsFam (F : Finset (Finset ℕ)) : Prop :=
  ∀ ⦃A⦄, A ∈ F → ∀ ⦃B⦄, B ∈ F → ¬ Disjoint A B

def fullStar (n r x : ℕ) := (layer (initialN n) r).filter fun A => x ∈ A
def hasCenter (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∃ x ∈ initialN n, ∀ A ∈ F, x ∈ A

def moveS (i j : ℕ) (A : Finset ℕ) := UV.compress {j} {i} A
def moveF (i j : ℕ) (F : Finset (Finset ℕ)) :=
  UV.compression ({j} : Finset ℕ) {i} F

def shiftedFrom (b n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ ⦃i j : ℕ⦄, b ≤ j → j < i → i ≤ n → moveF i j F = F
def shiftedF (n : ℕ) (F : Finset (Finset ℕ)) := shiftedFrom 1 n F

theorem in_initial {n x : ℕ} : x ∈ initialN n ↔ 1 ≤ x ∧ x ≤ n := mem_Icc
theorem initial_card (n : ℕ) : (initialN n).card = n := by simp [initialN,Nat.card_Icc]
theorem initial_mono {m n : ℕ} (h : m ≤ n) : initialN m ⊆ initialN n :=
  fun _ hu => in_initial.mpr ⟨(in_initial.mp hu).1,(in_initial.mp hu).2.trans h⟩

theorem in_layer {U A : Finset ℕ} {r : ℕ} :
    A ∈ layer U r ↔ A ⊆ U ∧ A.card = r := mem_powersetCard
theorem in_star {n r x : ℕ} {A : Finset ℕ} :
    A ∈ fullStar n r x ↔ A ∈ layer (initialN n) r ∧ x ∈ A := mem_filter

theorem move_formula (i j : ℕ) (A : Finset ℕ) :
    moveS i j A = if i ∈ A ∧ j ∉ A then insert j (A.erase i) else A := by
  rw [moveS,UV.compress]
  simp only [disjoint_singleton_left,singleton_subset_iff,and_comm (a := j ∉ A)]
  split
  · rename_i h
    have hne : j ≠ i := by rintro rfl; exact h.2 h.1
    rw [union_singleton, sdiff_singleton_eq_erase,erase_insert_of_ne hne]
  rfl

theorem move_card (i j : ℕ) (A : Finset ℕ) : (moveS i j A).card = A.card :=
  UV.card_compress (by simp) A

theorem moveF_card (i j : ℕ) (F : Finset (Finset ℕ)) : (moveF i j F).card = F.card :=
  UV.card_compression _ _ _

theorem in_move {i j : ℕ} {A : Finset ℕ} {F : Finset (Finset ℕ)} :
    A ∈ moveF i j F ↔ (A ∈ F ∧ moveS i j A ∈ F) ∨
    (A ∉ F ∧ ∃ B ∈ F, moveS i j B = A) := UV.mem_compression

theorem moved_in {F : Finset (Finset ℕ)} {A : Finset ℕ} (h : A ∈ F) (i j : ℕ) :
    moveS i j A ∈ moveF i j F := UV.compress_mem_compression h

theorem move_unchanged {i j : ℕ} {A : Finset ℕ} (h : ¬ (i ∈ A ∧ j ∉ A)) :
    moveS i j A = A := by rw [move_formula,ite_eq_right h]

theorem keep_move {i j : ℕ} {A : Finset ℕ} {F : Finset (Finset ℕ)}
    (ha : A ∈ F) (h : ¬ (i ∈ A ∧ j ∉ A)) : A ∈ moveF i j F :=
  in_move.mpr (.inl ⟨ha,by rwa [move_unchanged h]⟩)

theorem moved_new {i j : ℕ} {A : Finset ℕ} {F : Finset (Finset ℕ)}
    (ha : A ∈ moveF i j F) (h : A ∉ F) :
    j ∈ A ∧ i ∉ A ∧ insert i (A.erase j) ∈ F := by
  obtain ⟨_,B,hb,rfl⟩ := (in_move.mp ha).resolve_left fun he => h he.1
  rw [move_formula] at h ⊢
  split
  · rename_i hm
    have hij : i ≠ j := by rintro rfl;exact hm.2 hm.1
    simp [hij,erase_insert (notMem_mono (erase_subset _ _) hm.2),insert_erase hm.1,hb]
  rename_i hn
  rw [ite_eq_right hn] at h
  exact (h hb).elim

theorem moveF_uniform {i j n r : ℕ} {F : Finset (Finset ℕ)}
    (hj : j ∈ initialN n) (hf : uniformFam n r F) : uniformFam n r (moveF i j F) := by
  intro A ha
  rcases in_move.mp ha with h|⟨_,B,hb,rfl⟩
  · exact hf h.1
  obtain ⟨hu,hc⟩ := in_layer.mp (hf hb)
  apply in_layer.mpr
  refine ⟨?_,(move_card _ _ _).trans hc⟩
  rw [move_formula]
  split
  · exact insert_subset hj ((erase_subset _ _).trans hu)
  exact hu

theorem meet_old_new {i j : ℕ} {F : Finset (Finset ℕ)} {A B : Finset ℕ}
    (hf : meetsFam F) (ha : A ∈ moveF i j F) (ha' : A ∉ F)
    (hb : B ∈ F) (hb' : moveS i j B ∈ F) : ¬Disjoint A B := by
  intro hd
  obtain ⟨hj,hi,hc⟩ := moved_new ha ha'
  have hnj := disjoint_left.mp hd hj
  have hib : i ∈ B := by
    obtain ⟨x,hx,hxb⟩ := not_disjoint_iff.mp (hf hc hb)
    rcases mem_insert.mp hx with rfl|hx
    · exact hxb
    exact (disjoint_left.mp hd (mem_erase.mp hx).2 hxb).elim
  rw [move_formula,ite_eq_left ⟨hib,hnj⟩] at hb'
  apply hf hc hb'
  rw [disjoint_insert_left,disjoint_insert_right]
  refine ⟨?_,notMem_erase _ _,hd.mono (erase_subset _ _) (erase_subset _ _)⟩
  simp [show i ≠ j by rintro rfl; exact hnj hib]

theorem meet_move {F : Finset (Finset ℕ)} (hf : meetsFam F) (i j : ℕ) :
    meetsFam (moveF i j F) := by
  intro A ha B hb
  rcases in_move.mp ha with ha'|ha'
  · rcases in_move.mp hb with hb'|hb'
    · exact hf ha'.1 hb'.1
    exact fun hd => meet_old_new hf hb hb'.1 ha'.1 ha'.2 hd.symm
  rcases in_move.mp hb with hb'|hb'
  · exact meet_old_new hf ha ha'.1 hb'.1 hb'.2
  exact not_disjoint_iff.mpr ⟨j,(moved_new ha ha'.1).1,(moved_new hb hb'.1).1⟩

def pickMove (i j : ℕ) (F : Finset (Finset ℕ)) (A : Finset ℕ) :=
  if moveS i j A ∈ F then A else moveS i j A

theorem move_image (i j : ℕ) (F : Finset (Finset ℕ)) :
    moveF i j F = F.image (pickMove i j F) := by
  ext A
  rw [in_move,mem_image]
  constructor
  · rintro (⟨ha,hb⟩|⟨ha,B,hb,rfl⟩)
    · exact ⟨A,ha,by rw [pickMove,ite_eq_left hb]⟩
    exact ⟨B,hb,by rw [pickMove,ite_eq_right ha]⟩
  rintro ⟨B,hb,rfl⟩
  unfold pickMove
  split
  · exact Or.inl ⟨hb,by assumption⟩
  exact Or.inr ⟨by assumption,B,hb,rfl⟩

theorem pick_inj (i j : ℕ) (F : Finset (Finset ℕ)) :
    Set.InjOn (pickMove i j F) ↑F := by
  rw [← card_image_iff,← move_image,moveF_card]

def claim_1 : Prop :=
  ∀ n : ℕ, ∀ i ∈ initialN n, ∀ j ∈ initialN n,
    (∀ A ⊆ initialN n, (moveS i j A).card = A.card) ∧
    ∀ F : Finset (Finset ℕ), (∀ A ∈ F, A ⊆ initialN n) →
      moveF i j F = F.image (pickMove i j F) ∧ (moveF i j F).card = F.card ∧
      (meetsFam F → meetsFam (moveF i j F))

theorem prove_claim_1 : claim_1 := by
  intro n i hi j hj
  exact ⟨fun A _ => move_card i j A,fun F _ =>
    ⟨move_image i j F,moveF_card i j F,fun h => meet_move h i j⟩⟩

theorem shifted_mem {b n : ℕ} {F : Finset (Finset ℕ)} (hf : shiftedFrom b n F)
    {A : Finset ℕ} (ha : A ∈ F) {i j : ℕ} (hb : b ≤ j) (hj : j < i)
    (hn : i ≤ n) (hi : i ∈ A) (hja : j ∉ A) : insert j (A.erase i) ∈ F := by
  have h := moved_in ha i j
  rwa [hf hb hj hn,move_formula,ite_eq_left ⟨hi,hja⟩] at h

def sumLabels (A : Finset ℕ) := ∑ i ∈ A, i
def shiftWeight (F : Finset (Finset ℕ)) := ∑ A ∈ F, sumLabels A

theorem shift_decrease {i j : ℕ} {F : Finset (Finset ℕ)} (hj : j < i)
    (hne : moveF i j F ≠ F) : shiftWeight (moveF i j F) < shiftWeight F := by
  have lt : ∀ A : Finset ℕ, pickMove i j F A ≠ A →
      sumLabels (pickMove i j F A) < sumLabels A := by
    intro A h
    unfold pickMove at h ⊢
    split
    · rename_i ht
      rw [ite_eq_left ht] at h
      exact (h rfl).elim
    rename_i ht
    rw [ite_eq_right ht,move_formula] at h
    rw [move_formula]
    split
    · rename_i hx
      have hh := sum_erase_add A (fun x => x) hx.1
      rw [sumLabels,sumLabels,sum_insert (notMem_mono (erase_subset _ _) hx.2)]
      omega
    rename_i hx
    rw [ite_eq_right hx] at h
    exact (h rfl).elim
  rw [shiftWeight,move_image,sum_image (pick_inj i j F),shiftWeight]
  apply sum_lt_sum
  · intro A _
    by_cases h : pickMove i j F A = A
    · rw [h]
    exact (lt A h).le
  by_contra! h
  apply hne
  rw [move_image]
  have hh : F.image (pickMove i j F) = F.image id := by
    apply image_congr
    intro A ha
    change pickMove i j F A = A
    by_contra he
    exact (h A ha).not_gt (lt _ he)
  rw [hh,image_id]

def moveStep (b n : ℕ) (F G : Finset (Finset ℕ)) :=
  ∃ i j : ℕ, b ≤ j ∧ j < i ∧ i ≤ n ∧ moveF i j F = G

def movePath (b n : ℕ) := Relation.ReflTransGen (moveStep b n)

theorem shift_finish (b n : ℕ) (F : Finset (Finset ℕ)) :
    ∃ G, movePath b n F G ∧ shiftedFrom b n G := by
  induction h : shiftWeight F using Nat.strong_induction_on generalizing F with
  | ind k ih =>
    by_cases hs : shiftedFrom b n F
    · exact ⟨F,.refl,hs⟩
    unfold shiftedFrom at hs
    push Not at hs
    obtain ⟨i,j,hb,hj,hn,he⟩ := hs
    obtain ⟨G,hg,hs⟩ := ih _ (h ▸ shift_decrease hj he) (moveF i j F) rfl
    exact ⟨G,.head ⟨i,j,hb,hj,hn,rfl⟩ hg,hs⟩

theorem movePath_card {b n : ℕ} {F G : Finset (Finset ℕ)} (h : movePath b n F G) :
    G.card = F.card := by
  induction h with
  | refl => rfl
  | tail h hs ih =>
    obtain ⟨i,j,_,_,_,rfl⟩ := hs
    rw [moveF_card,ih]

theorem movePath_meets {b n : ℕ} {F G : Finset (Finset ℕ)} (h : movePath b n F G)
    (hf : meetsFam F) : meetsFam G := by
  induction h with
  | refl => exact hf
  | tail h hs ih =>
    obtain ⟨i,j,_,_,_,rfl⟩ := hs
    exact meet_move ih i j

theorem movePath_uniform {b n r : ℕ} {F G : Finset (Finset ℕ)} (h : movePath b n F G)
    (hb : 1 ≤ b) (hf : uniformFam n r F) : uniformFam n r G := by
  induction h with
  | refl => exact hf
  | tail h hs ih =>
    obtain ⟨i,j,h0,h1,h2,rfl⟩ := hs
    exact moveF_uniform (in_initial.mpr ⟨hb.trans h0,h1.le.trans h2⟩) ih

theorem shift_finish_all {n r : ℕ} {F : Finset (Finset ℕ)}
    (hf : uniformFam n r F) (hi : meetsFam F) :
    ∃ G, movePath 1 n F G ∧ shiftedF n G ∧ uniformFam n r G ∧ meetsFam G ∧ G.card = F.card := by
  obtain ⟨G,h,hs⟩ := shift_finish 1 n F
  exact ⟨G,h,hs,movePath_uniform h le_rfl hf,movePath_meets h hi,movePath_card h⟩

def proofStep3918_2 : Prop :=
  ∀ n r : ℕ, ∀ F : Finset (Finset ℕ), uniformFam n r F → meetsFam F →
    ∃ G, movePath 1 n F G ∧ shiftedF n G ∧ uniformFam n r G ∧ meetsFam G ∧ G.card = F.card

theorem prove_proofStep3918_2 : proofStep3918_2 :=
  fun _ _ _ hf hi => shift_finish_all hf hi

def countAt (A : Finset ℕ) (t : ℕ) := (A ∩ initialN t).card

theorem count_mono (A : Finset ℕ) {s t : ℕ} (h : s ≤ t) :
    countAt A s ≤ countAt A t := card_le_card (inter_subset_inter_left (initial_mono h))

theorem count_bound (A : Finset ℕ) (t : ℕ) : countAt A t ≤ A.card :=
  card_le_card inter_subset_left

theorem count_succ (A : Finset ℕ) (t : ℕ) : countAt A (t+1) ≤ countAt A t + 1 := by
  refine le_trans (card_le_card ?_) (card_insert_le (t+1) (A ∩ initialN t))
  intro x hx
  obtain ⟨hax,hx⟩ := mem_inter.mp hx
  rw [in_initial] at hx
  by_cases he : x = t+1
  · subst x;exact mem_insert_self _ _
  exact mem_insert.mpr (.inr (mem_inter.mpr ⟨hax,in_initial.mpr (by omega)⟩))

theorem count_replace {A : Finset ℕ} {i j t : ℕ} (hi : i ∈ A) (hj : j ∉ A)
    (hit : i ∈ initialN t) (hjt : j ∈ initialN t) :
    countAt (insert j (A.erase i)) t = countAt A t := by
  have he : insert j (A.erase i) ∩ initialN t = insert j ((A ∩ initialN t).erase i) := by
    ext x
    simp only [mem_inter,mem_insert,mem_erase]
    by_cases h : x = j
    · subst x; simp [hjt]
    simp [h,and_assoc]
  rw [countAt,countAt,he,card_insert_of_notMem]
  · exact card_erase_add_one (mem_inter.mpr ⟨hi,hit⟩)
  exact fun h => hj (mem_inter.mp (mem_erase.mp h).2).1

theorem hole_before {A B : Finset ℕ} {i : ℕ}
    (hi : 1 ≤ i) (ha : i ∈ A) (hb : i ∈ B) (hle : countAt A i + countAt B i ≤ i) :
    ∃ j : ℕ, 1 ≤ j ∧ j < i ∧ j ∉ A ∧ j ∉ B := by
  have hi' := in_initial.mpr ⟨hi,le_rfl⟩
  have h : 0 < ((A ∩ initialN i) ∩ (B ∩ initialN i)).card :=
    card_pos.mpr ⟨i, mem_inter.mpr ⟨mem_inter.mpr ⟨ha,hi'⟩,mem_inter.mpr ⟨hb,hi'⟩⟩⟩
  have hlt : ((A ∩ initialN i) ∪ (B ∩ initialN i)).card < (initialN i).card := by
    have hc := card_union_add_card_inter (A ∩ initialN i) (B ∩ initialN i)
    unfold countAt at hle
    rw [initial_card]
    omega
  obtain ⟨j,hj,hj'⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hja : j ∉ A := fun hx => hj' (mem_union.mpr (.inl (mem_inter.mpr ⟨hx,hj⟩)))
  have hjb : j ∉ B := fun hx => hj' (mem_union.mpr (.inr (mem_inter.mpr ⟨hx,hj⟩)))
  exact ⟨j,(in_initial.mp hj).1,lt_of_le_of_ne (in_initial.mp hj).2
    (by rintro rfl;exact hja ha),hja,hjb⟩

theorem shifted_cross {n r : ℕ} {F : Finset (Finset ℕ)} (hf : uniformFam n r F)
    (hs : shiftedF n F) (hm : meetsFam F) {A B : Finset ℕ} (ha : A ∈ F) (hb : B ∈ F) :
    ∃ x ∈ A ∩ B, x < countAt A x + countAt B x := by
  induction h : (A ∩ B).card using Nat.strong_induction_on generalizing A with
  | ind k ih =>
    obtain ⟨u,hua,hub⟩ := not_disjoint_iff.mp (hm ha hb)
    have hne : (A ∩ B).Nonempty := ⟨u,mem_inter.mpr ⟨hua,hub⟩⟩
    let i := (A ∩ B).min' hne
    have hi : i ∈ A ∩ B := min'_mem _ _
    obtain ⟨hia,hib⟩ := mem_inter.mp hi
    obtain ⟨hi1,hin⟩ := in_initial.mp ((in_layer.mp (hf ha)).1 hia)
    by_cases hlt : i < countAt A i + countAt B i
    · exact ⟨i,hi,hlt⟩
    obtain ⟨j,hj1,hji,hja,hjb⟩ := hole_before hi1 hia hib (le_of_not_gt hlt)
    have hc := shifted_mem hs ha hj1 hji hin hia hja
    have he : insert j (A.erase i) ∩ B = (A ∩ B).erase i := by
      ext x
      by_cases hx : x = j
      · subst x; simp [hjb]
      simp [hx,and_assoc]
    have hk : (insert j (A.erase i) ∩ B).card < k := by
      rw [he]
      have hh := card_erase_add_one hi
      omega
    obtain ⟨x,hx,ht⟩ := ih _ hk hc rfl
    rw [he] at hx
    have hix : i ≤ x := min'_le _ _ (mem_erase.mp hx).2
    rw [count_replace hia hja (in_initial.mpr ⟨hi1,hix⟩)
      (in_initial.mpr ⟨hj1,hji.le.trans hix⟩)] at ht
    exact ⟨x,(mem_erase.mp hx).2,ht⟩

def claim_3 : Prop :=
  ∀ n r : ℕ, 1 ≤ r → r ≤ n → ∀ F : Finset (Finset ℕ),
    uniformFam n r F → shiftedF n F → meetsFam F →
    ∀ A ∈ F, ∃ k : ℕ, 2*k+1 ≤ n ∧ k+1 ≤ countAt A (2*k+1)

theorem prove_claim_3 : claim_3 := by
  intro n r hr hrn F hf hs hm A ha
  obtain ⟨x,hx,hc⟩ := shifted_cross hf hs hm ha ha
  obtain ⟨hx1,hxn⟩ := in_initial.mp ((in_layer.mp (hf ha)).1 (mem_inter.mp hx).1)
  let k := (x-1)/2
  refine ⟨k,by unfold k;omega,?_⟩
  by_cases he : x = 2*k+1
  · rw [← he];omega
  have h2 : x = 2*k+1+1 := by unfold k at *;omega
  have h := count_succ A (2*k+1)
  rw [← h2] at h
  omega

def thresholds (A : Finset ℕ) :=
  (range (A.card+1)).filter (fun k => k ≤ countAt A (2*k))

theorem threshold_iff (A : Finset ℕ) (k : ℕ) :
    k ∈ thresholds A ↔ k ≤ countAt A (2*k) := by
  rw [thresholds,mem_filter, mem_range]
  exact and_iff_right_of_imp fun h => Nat.lt_succ_of_le (h.trans (count_bound _ _))

def lastHalf (A : Finset ℕ) :=
  (thresholds A).max' ⟨0,(threshold_iff A 0).mpr (Nat.zero_le _)⟩

theorem last_ge {A : Finset ℕ} {k : ℕ} (hk : k ≤ countAt A (2*k)) : k ≤ lastHalf A :=
  le_max' _ _ ((threshold_iff A k).mpr hk)

theorem last_half (A : Finset ℕ) : countAt A (2*lastHalf A) = lastHalf A := by
  have h1 : lastHalf A ≤ countAt A (2*lastHalf A) := (threshold_iff A _).mp (max'_mem _ _)
  by_contra h
  have h2 : lastHalf A+1 ≤ countAt A (2*(lastHalf A+1)) :=
    le_trans (by omega : lastHalf A+1 ≤ countAt A (2*lastHalf A)) (count_mono A (by omega))
  exact (Nat.lt_succ_self _).not_ge (last_ge h2)

theorem last_bound (A : Finset ℕ) : lastHalf A ≤ A.card := by
  exact (last_half A) ▸ (count_bound A (2*lastHalf A))

theorem after_last {A : Finset ℕ} {t : ℕ} (ht : 2*lastHalf A < t) :
    2*countAt A t < t := by
  let k := (t+1)/2
  have hk : k ≤ countAt A (2*k) → False := fun h =>
    (show lastHalf A < k by unfold k;omega).not_ge (last_ge h)
  have hlt := Nat.lt_of_not_ge hk
  have hh := count_mono A (show t ≤ 2*k by unfold k;omega)
  unfold k at *
  omega

theorem last_positive {n r : ℕ} {F : Finset (Finset ℕ)} (hf : uniformFam n r F)
    (hs : shiftedF n F) (hm : meetsFam F) {A : Finset ℕ} (ha : A ∈ F) :
    0 < lastHalf A := by
  obtain ⟨x,hx,h⟩ := shifted_cross hf hs hm ha ha
  have hu := (in_initial.mp ((in_layer.mp (hf ha)).1 (mem_inter.mp hx).1)).1
  by_contra! h0
  have hh := after_last (A := A) (t := x) (by omega)
  omega

def proofStep3918_4 : Prop :=
  ∀ n r : ℕ, 1 ≤ r → 2*r ≤ n → ∀ F : Finset (Finset ℕ),
    uniformFam n r F → shiftedF n F → meetsFam F →
    ∀ A ∈ F, ∃ k : ℕ, 0 < k ∧ 2*k ≤ n ∧ countAt A (2*k) = k ∧
      (∀ m : ℕ, m ≤ countAt A (2*m) → m ≤ k) ∧
      ∀ t : ℕ, 2*k < t → 2*countAt A t < t

theorem prove_proofStep3918_4 : proofStep3918_4 := by
  intro n r hr hn F hf hs hm A ha
  have hu := last_bound A
  have hc := (in_layer.mp (hf ha)).2
  exact ⟨lastHalf A,last_positive hf hs hm ha,by omega,last_half A,
    fun _ h => last_ge h,fun _ h => after_last h⟩

def flipHalf (A : Finset ℕ) := A ∆ initialN (2*lastHalf A)
def starMap (A : Finset ℕ) := if 1 ∈ A then A else flipHalf A

theorem symm_size (A B : Finset ℕ) :
    (A ∆ B).card + 2*(A ∩ B).card = A.card + B.card := by
  have hd : Disjoint (A \ B) (B \ A) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  rw [Finset.symmDiff_def,card_union_of_disjoint hd]
  have h1 := card_sdiff_add_card_inter A B
  have h2 := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at h2
  omega

theorem flip_card (A : Finset ℕ) : (flipHalf A).card = A.card := by
  have h := symm_size A (initialN (2*lastHalf A))
  rw [← countAt,last_half,initial_card] at h
  unfold flipHalf
  omega

theorem flip_count (A : Finset ℕ) {t : ℕ} (ht : 2*lastHalf A ≤ t) :
    countAt (flipHalf A) t = countAt A t := by
  have he : flipHalf A ∩ initialN t = (A ∩ initialN t) ∆ initialN (2*lastHalf A) := by
    ext x
    have hx : x ∈ initialN (2*lastHalf A) → x ∈ initialN t := fun h => initial_mono ht h
    simp only [flipHalf,mem_inter,mem_symmDiff]
    tauto
  have h := symm_size (A ∩ initialN t) (initialN (2*lastHalf A))
  rw [inter_assoc,inter_eq_right.mpr (initial_mono ht),← countAt,last_half,initial_card] at h
  rw [countAt,he,countAt]
  omega

theorem flip_last (A : Finset ℕ) : lastHalf (flipHalf A) = lastHalf A := by
  have h : lastHalf A ≤ lastHalf (flipHalf A) := by
    apply last_ge
    rw [flip_count A le_rfl,last_half]
  apply le_antisymm _ h
  apply last_ge
  rw [← flip_count A (show 2*lastHalf A ≤ 2*lastHalf (flipHalf A) by omega),last_half]

theorem flip_invol (A : Finset ℕ) : flipHalf (flipHalf A) = A := by
  rw [flipHalf,flip_last,flipHalf,symmDiff_symmDiff_cancel_right]

theorem eqsize_missing {A B : Finset ℕ} (hc : A.card = B.card) (h : A ≠ B) :
    (A \ B).Nonempty :=
  sdiff_nonempty.mpr fun he => h (eq_of_subset_of_card_le he hc.ge)

theorem replace_moves {A B : Finset ℕ} {i j : ℕ} (hi : i ∈ A \ B) (hj : j ∈ B \ A) :
    ((insert j (A.erase i)) \ B).card < (A \ B).card := by
  have he : (insert j (A.erase i)) \ B = (A \ B).erase i := by
    ext x
    simp only [mem_sdiff,mem_erase,mem_insert]
    obtain ⟨hj,_⟩ := mem_sdiff.mp hj
    grind
  rw [he]
  exact card_erase_lt_of_mem hi

theorem replace_layer {U A : Finset ℕ} {s i j : ℕ} (ha : A ∈ layer U s)
    (hi : i ∈ A) (hj : j ∉ A) (hu : j ∈ U) : insert j (A.erase i) ∈ layer U s := by
  obtain ⟨hs,hc⟩ := in_layer.mp ha
  refine in_layer.mpr ⟨insert_subset hu ((erase_subset _ _).trans hs),?_⟩
  rw [card_insert_of_notMem (notMem_mono (erase_subset _ _) hj), card_erase_add_one hi,hc]

theorem replace_adj {A : Finset ℕ} {i j : ℕ} (hi : i ∈ A) (hj : j ∉ A) :
    (A ∆ (insert j (A.erase i))).card = 2 := by
  have hij : i ≠ j := by rintro rfl;exact hj hi
  have he : A ∆ insert j (A.erase i) = {i,j} := by
    ext x
    simp only [mem_symmDiff,mem_insert,mem_erase,mem_singleton]
    grind
  rw [he]
  simp [hij]

def johnsonEdge (U : Finset ℕ) (s : ℕ) (A B : Finset ℕ) :=
  A ∈ layer U s ∧ B ∈ layer U s ∧ (A ∆ B).card = 2

theorem johnson_path {M A B : Finset ℕ} {s : ℕ} (ha : A ∈ layer M s) (hb : B ∈ layer M s) :
    Relation.ReflTransGen (johnsonEdge M s) A B := by
  induction h : (A \ B).card using Nat.strong_induction_on generalizing A with
  | ind k ih =>
    by_cases he : A = B
    · rw [he]
    have hc := (in_layer.mp ha).2.trans (in_layer.mp hb).2.symm
    obtain ⟨i,hi⟩ := eqsize_missing hc he
    obtain ⟨j,hj⟩ := eqsize_missing hc.symm (Ne.symm he)
    have hia := (mem_sdiff.mp hi).1
    obtain ⟨hjb,hja⟩ := mem_sdiff.mp hj
    have ht := replace_layer ha hia hja ((in_layer.mp hb).1 hjb)
    have hh := replace_moves hi hj
    rw [h] at hh
    exact .head ⟨ha,ht,replace_adj hia hja⟩ (ih _ hh ht rfl)

def claim_7 : Prop :=
  ∀ M : Finset ℕ, ∀ s : ℕ, s ≤ M.card →
    (layer M s).Nonempty ∧
    ∀ A ∈ layer M s, ∀ B ∈ layer M s, Relation.ReflTransGen (johnsonEdge M s) A B

theorem prove_claim_7 : claim_7 := by
  intro M s hs
  obtain ⟨A,ha,hc⟩ := exists_subset_card_eq hs
  exact ⟨⟨A,in_layer.mpr ⟨ha,hc⟩⟩,fun _ h _ h' => johnson_path h h'⟩

theorem exchange_transport {M A B : Finset ℕ} {s : ℕ} {P : Finset ℕ → Prop}
    (ha : A ∈ layer M s) (hb : B ∈ layer M s)
    (hp : P A) (hst : ∀ C D, johnsonEdge M s C D → P C → P D) : P B := by
  induction johnson_path ha hb with
  | refl => exact hp
  | tail h he ih => exact hst _ _ he (ih he.1)

theorem neighbor_union {s : ℕ} {M A B : Finset ℕ} (he : johnsonEdge M s A B) :
    (A ∪ B).card = s+1 := by
  have ha := (in_layer.mp he.1).2
  have hb := (in_layer.mp he.2.1).2
  have hc := he.2.2
  have h1 := symm_size A B
  have h2 := card_union_add_card_inter A B
  omega

theorem disjoint_bridge {s : ℕ} {M A B : Finset ℕ} (hm : 2*s+1 ≤ M.card)
    (he : johnsonEdge M s A B) : ∃ C ∈ layer M s, Disjoint A C ∧ Disjoint B C := by
  have hh := neighbor_union he
  have hle : M.card ≤ (M \ (A ∪ B)).card + (A ∪ B).card := card_le_card_sdiff_add_card
  obtain ⟨C,hc,hc'⟩ := exists_subset_card_eq (show s ≤ (M \ (A ∪ B)).card by omega)
  refine ⟨C,in_layer.mpr ⟨hc.trans sdiff_subset,hc'⟩,?_,?_⟩
  · exact disjoint_right.mpr fun _ h h' => (mem_sdiff.mp (hc h)).2 (mem_union_left _ h')
  exact disjoint_right.mpr fun _ h h' => (mem_sdiff.mp (hc h)).2 (mem_union_right _ h')

theorem slide_tail {n : ℕ} {F : Finset (Finset ℕ)} (hs : shiftedF n F)
    {A T D : Finset ℕ} (ha : A ∈ F) (ht : T ⊆ A) (had : Disjoint A D)
    (htu : T ⊆ initialN n) (hdu : D ⊆ initialN n)
    (hc : T.card = D.card) (hb : ∀ x ∈ T, countAt T x ≤ countAt D x) :
    (A \ T) ∪ D ∈ F := by
  induction h : T.card using Nat.strong_induction_on generalizing A T D with
  | ind k ih =>
    by_cases hne : T.Nonempty
    · let i := T.min' hne
      have hi : i ∈ T := min'_mem _ _
      have hiu := in_initial.mp (htu hi)
      have hpos : 0 < countAt T i := card_pos.mpr ⟨i,mem_inter.mpr ⟨hi,in_initial.mpr ⟨hiu.1,le_rfl⟩⟩⟩
      obtain ⟨j,hj⟩ := card_pos.mp (hpos.trans_le (hb i hi))
      obtain ⟨hjd,hji⟩ := mem_inter.mp hj
      have hja : j ∉ A := fun h => disjoint_left.mp had h hjd
      have hj' := in_initial.mp hji
      have hij : j < i := lt_of_le_of_ne hj'.2 (by rintro rfl;exact hja (ht hi))
      have ha' := shifted_mem hs ha hj'.1 hij hiu.2 (ht hi) hja
      have hu : T.erase i ⊆ insert j (A.erase i) := fun x hx =>
        mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp hx).1,ht (mem_erase.mp hx).2⟩)
      have hd : Disjoint (insert j (A.erase i)) (D.erase j) := disjoint_insert_left.mpr
        ⟨notMem_erase _ _,had.mono (erase_subset _ _) (erase_subset _ _)⟩
      have hc' : (T.erase i).card = (D.erase j).card := by
        rw [card_erase_of_mem hi,card_erase_of_mem hjd,hc]
      have hb' : ∀ x ∈ T.erase i, countAt (T.erase i) x ≤ countAt (D.erase j) x := by
        intro x hx
        have hx' := (mem_erase.mp hx).2
        have hix : i ≤ x := min'_le _ _ hx'
        rw [countAt,countAt,erase_inter,erase_inter,
          card_erase_of_mem (mem_inter.mpr ⟨hi,in_initial.mpr ⟨hiu.1,hix⟩⟩),
          card_erase_of_mem (mem_inter.mpr ⟨hjd,initial_mono hix hji⟩)]
        exact Nat.sub_le_sub_right (hb x hx') 1
      have hr := ih _ (by rw [← h];exact card_erase_lt_of_mem hi) ha' hu hd
        ((erase_subset _ _).trans htu) ((erase_subset _ _).trans hdu) hc' hb' rfl
      have he : (insert j (A.erase i) \ T.erase i) ∪ D.erase j = (A \ T) ∪ D := by
        have hjt : j ∉ T := fun h => hja (ht h)
        ext x
        simp only [mem_union,mem_sdiff,mem_insert,mem_erase]
        grind
      rwa [he] at hr
    have he := not_nonempty_iff_eq_empty.mp hne
    have he' := card_eq_zero.mp (hc.symm.trans (card_eq_zero.mpr he))
    simpa only [he,he',sdiff_empty,union_empty] using ha

theorem first_s (U : Finset ℕ) {s : ℕ} (hs : s ≤ U.card) :
    ∃ D ⊆ U, D.card = s ∧ ∀ a ∈ D, ∀ b ∈ U \ D, a < b := by
  obtain ⟨D,hd,hmin⟩ := exists_min_image (layer U s) sumLabels (prove_claim_7 U s hs).1
  obtain ⟨hu,hc⟩ := in_layer.mp hd
  refine ⟨D,hu,hc,fun a ha b hb => ?_⟩
  obtain ⟨hbu,hbd⟩ := mem_sdiff.mp hb
  have he := hmin _ (replace_layer hd ha hbd hbu)
  have hh := sum_erase_add D (fun x => x) ha
  rw [sumLabels,sumLabels,sum_insert (notMem_mono (erase_subset _ _) hbd)] at he
  have hne : a ≠ b := by rintro rfl;exact hbd ha
  omega

theorem first_s_count {n : ℕ} {U D : Finset ℕ} (hu : U ⊆ initialN n) (hd : D ⊆ U)
    (hp : ∀ a ∈ D, ∀ b ∈ U \ D, a < b) (x : ℕ) :
    countAt D x = min D.card (countAt U x) := by
  by_cases h : U ∩ initialN x ⊆ D
  · have he : D ∩ initialN x = U ∩ initialN x :=
      Subset.antisymm (inter_subset_inter_right hd) (subset_inter h inter_subset_right)
    rw [countAt,he,countAt,min_eq_right (card_le_card h)]
  obtain ⟨b,hb,hbd⟩ := not_subset.mp h
  obtain ⟨hbu,hbx⟩ := mem_inter.mp hb
  have hh : D ⊆ initialN x := by
    intro a ha
    exact in_initial.mpr ⟨(in_initial.mp (hu (hd ha))).1,
      (hp a ha b (mem_sdiff.mpr ⟨hbu,hbd⟩)).le.trans (in_initial.mp hbx).2⟩
  rw [countAt,inter_eq_left.mpr hh,countAt,min_eq_left (card_le_card (subset_inter hd hh))]

def beyond (A : Finset ℕ) := A \ initialN (2*lastHalf A)
def gaps (n : ℕ) (A : Finset ℕ) := (initialN n \ initialN (2*lastHalf A)) \ A

theorem more_gaps {A : Finset ℕ} {n x : ℕ} (hx : 2*lastHalf A < x) (hxn : x ≤ n) :
    countAt (beyond A) x < countAt (gaps n A) x := by
  let U := initialN (2*lastHalf A)
  have hu : U ⊆ initialN x := initial_mono hx.le
  have ht : (beyond A ∩ initialN x).card + lastHalf A = countAt A x := by
    have hh := card_sdiff_add_card_inter (A ∩ initialN x) U
    rw [inter_assoc,inter_eq_right.mpr hu,show (A ∩ U).card = lastHalf A from last_half A] at hh
    rwa [show beyond A ∩ initialN x = (A ∩ initialN x) \ U by
      ext y;simp only [beyond,U,mem_inter,mem_sdiff];tauto]
  have he : (gaps n A ∩ initialN x).card + (beyond A ∩ initialN x).card = x-2*lastHalf A := by
    have h1 : gaps n A ∩ initialN x = (initialN x \ U) \ A := by
      ext y
      have h : y ∈ initialN x → y ∈ initialN n := fun h => initial_mono hxn h
      simp only [gaps,U,mem_sdiff,mem_inter]
      tauto
    have h2 : beyond A ∩ initialN x = (initialN x \ U) ∩ A := by
      ext y;simp only [beyond,U,mem_inter,mem_sdiff];tauto
    rw [h1,h2,card_sdiff_add_card_inter,card_sdiff_of_subset hu]
    simp only [U,initial_card]
  have hh := after_last hx
  change (beyond A ∩ initialN x).card < (gaps n A ∩ initialN x).card
  omega

theorem gap_choice {A : Finset ℕ} {n r : ℕ} (ha : A ∈ layer (initialN n) r) :
    (beyond A).card ≤ (gaps n A).card := by
  have h0 : beyond A ⊆ initialN n := sdiff_subset.trans (in_layer.mp ha).1
  by_cases ht : 2*lastHalf A < n
  · have h := more_gaps ht le_rfl
    rw [countAt,inter_eq_left.mpr h0] at h
    exact h.le.trans (count_bound _ _)
  have he : beyond A = ∅ :=
    sdiff_eq_empty_iff_subset.mpr ((in_layer.mp ha).1.trans (initial_mono (le_of_not_gt ht)))
  rw [he,card_empty];exact Nat.zero_le _

theorem gap_slide {n r : ℕ} {F : Finset (Finset ℕ)} {A : Finset ℕ}
    (hu : uniformFam n r F) (hs : shiftedF n F) (ha : A ∈ F) :
    ∃ P ⊆ gaps n A, P.card = (beyond A).card ∧
      (∀ a ∈ P, ∀ b ∈ gaps n A \ P, a < b) ∧ Disjoint P (beyond A) ∧
      (A \ beyond A) ∪ P ∈ F ∧ Disjoint ((A \ beyond A) ∪ P) (flipHalf A) := by
  obtain ⟨P,hp,hc,ho⟩ := first_s _ (gap_choice (hu ha))
  have ht : beyond A ⊆ A := sdiff_subset
  have htu := ht.trans (in_layer.mp (hu ha)).1
  have hg : gaps n A ⊆ initialN n := sdiff_subset.trans sdiff_subset
  have hd : Disjoint P A := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hp h)).2 h'
  refine ⟨P,hp,hc,ho,disjoint_of_subset_right ht hd,?_,?_⟩
  · apply slide_tail hs ha ht hd.symm htu (hp.trans hg) hc.symm
    intro x hx
    obtain ⟨hx1,hxn⟩ := in_initial.mp (htu hx)
    have h' := (mem_sdiff.mp hx).2
    rw [in_initial] at h'
    rw [first_s_count hg hp ho,hc]
    exact le_min (count_bound _ _) (more_gaps (by omega) hxn).le
  rw [disjoint_union_left]
  constructor
  · apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨ha',ht'⟩ := mem_sdiff.mp hx
    rcases mem_symmDiff.mp hx' with h|h
    · exact ht' (mem_sdiff.mpr h)
    exact h.2 ha'
  apply disjoint_left.mpr
  intro x hx hx'
  obtain ⟨hx1,hx2⟩ := mem_sdiff.mp (hp hx)
  exact (mem_symmDiff.mp hx').elim (fun h => hx2 h.1) fun h => (mem_sdiff.mp hx1).2 h.1

theorem flip_absent {n r : ℕ} {F : Finset (Finset ℕ)} (hf : uniformFam n r F)
    (hs : shiftedF n F) (hm : meetsFam F) {A : Finset ℕ} (ha : A ∈ F) :
    flipHalf A ∉ F := by
  intro hb
  obtain ⟨P,_,_,_,_,hp,hd⟩ := gap_slide hf hs ha
  exact hm hp hb hd

theorem starMap_star {n r : ℕ} {F : Finset (Finset ℕ)} (hn : 2*r ≤ n)
    (hf : uniformFam n r F) (hs : shiftedF n F) (hm : meetsFam F)
    {A : Finset ℕ} (ha : A ∈ F) : starMap A ∈ fullStar n r 1 := by
  rw [in_star, starMap]
  split
  · exact ⟨hf ha,by assumption⟩
  rename_i hm1
  obtain ⟨hu,hc⟩ := in_layer.mp (hf ha)
  have hk := last_bound A
  have hp := last_positive hf hs hm ha
  have hh : initialN (2*lastHalf A) ⊆ initialN n := initial_mono (by omega)
  exact ⟨in_layer.mpr ⟨symmDiff_subset_union.trans (union_subset hu hh),(flip_card A).trans hc⟩,
    mem_symmDiff.mpr (.inr ⟨in_initial.mpr (by omega),hm1⟩)⟩

theorem starMap_injective {n r : ℕ} {F : Finset (Finset ℕ)} (hf : uniformFam n r F)
    (hs : shiftedF n F) (hm : meetsFam F) : Set.InjOn starMap ↑F := by
  intro A ha B hb he
  change A ∈ F at ha
  change B ∈ F at hb
  unfold starMap at he
  split at he <;> split at he
  · exact he
  · exact (flip_absent hf hs hm hb (he ▸ ha)).elim
  · exact (flip_absent hf hs hm ha (he.symm ▸ hb)).elim
  simpa only [flip_invol] using congrArg flipHalf he

def claim_5 : Prop :=
  ∀ n r : ℕ, 1 ≤ r → 2*r ≤ n → ∀ F : Finset (Finset ℕ),
    uniformFam n r F → shiftedF n F → meetsFam F →
    (∀ A ∈ F, starMap A ∈ fullStar n r 1) ∧ Set.InjOn starMap ↑F

theorem prove_claim_5 : claim_5 := by
  intro n r hr hn F hf hs hm
  exact ⟨fun _ ha => starMap_star hn hf hs hm ha,starMap_injective hf hs hm⟩

def claim_6 : Prop :=
  ∀ n r : ℕ, 1 ≤ r → 2*r ≤ n → ∀ F : Finset (Finset ℕ),
    uniformFam n r F → shiftedF n F → meetsFam F →
    (∀ A ∈ F, lastHalf (starMap A) = lastHalf A ∧
      ∀ k : ℕ, lastHalf A ≤ k → countAt (starMap A) (2*k) = countAt A (2*k)) ∧
    ∀ B ∈ (F.image starMap) \ F, flipHalf B ∈ F ∧ starMap (flipHalf B) = B ∧
      ∀ A ∈ F, starMap A = B → A = flipHalf B

theorem prove_claim_6 : claim_6 := by
  intro n r hr hn F hf hs hm
  constructor
  · intro A _
    rw [starMap]
    split
    · exact ⟨rfl,fun _ _ => rfl⟩
    exact ⟨flip_last A,fun _ _ => flip_count A (by omega)⟩
  intro B hb
  obtain ⟨hb',hb⟩ := mem_sdiff.mp hb
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hb'
  have he : starMap A = flipHalf A := by
    rw [starMap] at hb ⊢
    split
    · rename_i h
      rw [ite_eq_left h] at hb
      exact (hb ha).elim
    rfl
  have hh : flipHalf (starMap A) = A := by rw [he,flip_invol]
  rw [hh]
  exact ⟨ha,rfl,fun _ ha' h => starMap_injective hf hs hm ha' ha h⟩

def dropPair (U : Finset ℕ) (i j : ℕ) := (U.erase i).erase j

theorem mem_face {U A : Finset ℕ} {i j s : ℕ} :
    A ∈ layer (dropPair U i j) s ↔ A ∈ layer U s ∧ i ∉ A ∧ j ∉ A := by
  rw [in_layer,in_layer,dropPair,subset_erase,subset_erase]
  tauto

theorem dropPair_large (n r i j : ℕ) (hn : 2*r < n) (hr : 1 ≤ r) :
    2*(r-1)+1 ≤ (dropPair (initialN n) i j).card := by
  have h : ∀ U : Finset ℕ, ∀ x, U.card ≤ (U.erase x).card+1 := by
    intro U x
    by_cases hx : x ∈ U
    · rw [card_erase_add_one hx]
    rw [erase_eq_of_notMem hx]
    omega
  have h1 := h (initialN n) i
  have h2 := h ((initialN n).erase i) j
  rw [initial_card] at h1
  unfold dropPair
  omega

theorem remove_from_layer {A U : Finset ℕ} {r x : ℕ} (ha : A ∈ layer U r) (hx : x ∈ A) :
    A.erase x ∈ layer U (r-1) := by
  obtain ⟨hu,hc⟩ := in_layer.mp ha
  exact in_layer.mpr ⟨(erase_subset _ _).trans hu,by rw [card_erase_of_mem hx,hc]⟩

theorem add_to_layer {A U : Finset ℕ} {r x : ℕ} (hr : 1 ≤ r) (ha : A ∈ layer U (r-1))
    (hxa : x ∉ A) (hxu : x ∈ U) : insert x A ∈ layer U r := by
  obtain ⟨hu,hc⟩ := in_layer.mp ha
  exact in_layer.mpr ⟨insert_subset hxu hu, by rw [card_insert_of_notMem hxa,hc];omega⟩

theorem fullStar_card {n r x : ℕ} (hr : 1 ≤ r) (hx : x ∈ initialN n) :
    (fullStar n r x).card = (n-1).choose (r-1) := by
  have hh : (layer ((initialN n).erase x) (r-1)).card = (n-1).choose (r-1) := by
    rw [layer,card_powersetCard,card_erase_of_mem hx,initial_card]
  rw [← hh]
  apply card_bij (fun A _ => A.erase x)
  · intro A ha
    obtain ⟨hu,hx'⟩ := in_star.mp ha
    obtain ⟨ha,hc⟩ := in_layer.mp (remove_from_layer hu hx')
    exact in_layer.mpr ⟨subset_erase.mpr ⟨ha,notMem_erase _ _⟩,hc⟩
  · intro A ha B hb he
    have h := congrArg (insert x) he
    rwa [insert_erase (in_star.mp ha).2,insert_erase (in_star.mp hb).2] at h
  intro A ha
  obtain ⟨hu,hc⟩ := in_layer.mp ha
  obtain ⟨ht,hn⟩ := subset_erase.mp hu
  exact ⟨insert x A,in_star.mpr
    ⟨add_to_layer hr (in_layer.mpr ⟨ht,hc⟩) hn hx,mem_insert_self _ _⟩,erase_insert hn⟩

theorem move_original {i j : ℕ} {F : Finset (Finset ℕ)} {A : Finset ℕ}
    (ha : A ∈ moveF i j F) (h : i ∈ A ∨ j ∉ A) : A ∈ F := by
  by_contra h'
  obtain ⟨hj,hi,_⟩ := moved_new ha h'
  exact h.elim hi (fun he => he hj)

theorem pre_both {i j : ℕ} {F : Finset (Finset ℕ)} {A : Finset ℕ}
    (ha : A ∈ F) (hn : A ∉ moveF i j F) : i ∈ A ∧ j ∉ A ∧ insert j (A.erase i) ∉ F := by
  have hp : i ∈ A ∧ j ∉ A := by
    by_contra he
    exact hn (keep_move ha he)
  refine ⟨hp.1,hp.2,fun h => hn (in_move.mpr (.inl ⟨ha,?_⟩))⟩
  rwa [move_formula,ite_eq_left hp]

theorem pre_choice {i j : ℕ} {F : Finset (Finset ℕ)} {A : Finset ℕ}
    (ha : insert j A ∈ moveF i j F) (hj : j ∉ A) : insert i A ∈ F ∨ insert j A ∈ F := by
  by_cases h : insert j A ∈ F
  · exact .inr h
  have he := (moved_new ha h).2.2
  rw [erase_insert hj] at he
  exact .inl he

theorem pre_disjoint {i j : ℕ} {F : Finset (Finset ℕ)} {A B : Finset ℕ}
    (hm : meetsFam F) (hne : i ≠ j) (ha : insert i A ∈ F) (hb : insert j B ∈ moveF i j F)
    (haj : j ∉ A) (hbi : i ∉ B) (hbj : j ∉ B) (hd : Disjoint A B) : insert i B ∈ F := by
  refine (pre_choice hb hbj).resolve_right ?_
  intro he
  apply hm ha he
  rw [disjoint_insert_left,disjoint_insert_right,mem_insert]
  exact ⟨not_or.mpr ⟨hne,hbi⟩,haj,hd⟩

theorem pre_star_disjoint {i j n r : ℕ} {F : Finset (Finset ℕ)} (hr : 1 ≤ r)
    (hj : j ∈ initialN n) (hm : meetsFam F) (he : moveF i j F = fullStar n r j)
    {A B : Finset ℕ} (ha : A ∈ layer (dropPair (initialN n) i j) (r-1))
    (hb : B ∈ layer (dropPair (initialN n) i j) (r-1))
    (hd : Disjoint A B) (hf : insert i A ∈ F) : insert i B ∈ F := by
  obtain ⟨hu,hbi,hbj⟩ := mem_face.mp hb
  have hmem : insert j B ∈ moveF i j F := by
    rw [he]
    exact in_star.mpr ⟨add_to_layer hr hu hbj hj,mem_insert_self _ _⟩
  by_cases hij : i = j
  · subst i
    exact move_original hmem (Or.inl (mem_insert_self _ _))
  exact pre_disjoint hm hij hf hmem (mem_face.mp ha).2.2 hbi hbj hd

theorem pre_star_adjacent {i j n r : ℕ} {F : Finset (Finset ℕ)} (hr : 1 ≤ r) (hn : 2*r < n)
    (hj : j ∈ initialN n) (hm : meetsFam F) (he : moveF i j F = fullStar n r j)
    {A B : Finset ℕ} (hab : johnsonEdge (dropPair (initialN n) i j) (r-1) A B)
    (hf : insert i A ∈ F) : insert i B ∈ F := by
  obtain ⟨C,hc,hac,hbc⟩ := disjoint_bridge (dropPair_large _ _ _ _ hn hr) hab
  exact pre_star_disjoint hr hj hm he hc hab.2.1 hbc.symm
    (pre_star_disjoint hr hj hm he hab.1 hc hac hf)

def claim_8 : Prop :=
  ∀ n r : ℕ, 1 ≤ r → 2*r < n → ∀ F : Finset (Finset ℕ), uniformFam n r F →
    meetsFam F → F.card = (n-1).choose (r-1) →
    ∀ i ∈ initialN n, ∀ j ∈ initialN n, moveF j i F = fullStar n r i →
    let M := dropPair (initialN n) j i
    (∀ A ∈ layer M (r-1), ∀ C ∈ layer M (r-1),
      Disjoint A C → insert j A ∈ F → insert j C ∈ F) ∧
    (∀ A B, johnsonEdge M (r-1) A B → insert j A ∈ F → insert j B ∈ F)

theorem prove_claim_8 : claim_8 := by
  intro n r hr hn F hf hm hc i hi j hj he M
  exact ⟨fun _ ha _ hb => pre_star_disjoint hr hi hm he ha hb,
    fun _ _ => pre_star_adjacent hr hn hi hm he⟩

theorem pre_star {i j n r : ℕ} {F : Finset (Finset ℕ)} (hr : 1 ≤ r) (hn : 2*r < n)
    (hi : i ∈ initialN n) (hj : j ∈ initialN n) (hu : uniformFam n r F)
    (hm : meetsFam F) (he : moveF i j F = fullStar n r j) :
    F = fullStar n r j ∨ F = fullStar n r i := by
  have hc : F.card = (fullStar n r j).card := by rw [← he,moveF_card]
  by_cases hs : F ⊆ fullStar n r j
  · exact Or.inl (eq_of_subset_of_card_le hs hc.ge)
  obtain ⟨A,ha,hna⟩ := not_subset.mp hs
  rw [← he] at hna
  obtain ⟨hia,hja,_⟩ := pre_both ha hna
  have ha' : A.erase i ∈ layer (dropPair (initialN n) i j) (r-1) := by
    apply mem_face.mpr
    exact ⟨remove_from_layer (hu ha) hia,notMem_erase _ _,notMem_mono (erase_subset _ _) hja⟩
  right
  symm
  apply eq_of_subset_of_card_le
  · intro B hb
    obtain ⟨hb',hib⟩ := in_star.mp hb
    by_cases hjb : j ∈ B
    · apply move_original (i := i) (j := j) _ (Or.inl hib)
      rw [he]
      exact in_star.mpr ⟨hb',hjb⟩
    have hb'' : B.erase i ∈ layer (dropPair (initialN n) i j) (r-1) :=
      mem_face.mpr ⟨remove_from_layer hb' hib,notMem_erase _ _,notMem_mono (erase_subset _ _) hjb⟩
    have hp := exchange_transport (P := fun S => insert i S ∈ F) ha' hb''
      (by rwa [insert_erase hia]) (fun _ _ => pre_star_adjacent hr hn hj hm he)
    rwa [insert_erase hib] at hp
  rw [hc,fullStar_card hr hi,fullStar_card hr hj]

def claim_9 : Prop :=
  ∀ n r : ℕ, 1 ≤ r → 2*r < n → ∀ F : Finset (Finset ℕ), uniformFam n r F →
    meetsFam F → F.card = (n-1).choose (r-1) →
    ∀ i ∈ initialN n, ∀ j ∈ initialN n, moveF j i F = fullStar n r i →
    F = fullStar n r i ∨ F = fullStar n r j

theorem prove_claim_9 : claim_9 := by
  intro n r hr hn F hf hm hc i hi j hj he
  exact pre_star hr hn hj hi hf hm he

def isFull (n r : ℕ) (F : Finset (Finset ℕ)) : Prop := ∃ x ∈ initialN n, F = fullStar n r x

theorem pre_isFull {i j n r : ℕ} {F : Finset (Finset ℕ)} (hr : 1 ≤ r) (hn : 2*r < n)
    (hi : i ∈ initialN n) (hj : j ∈ initialN n) (hu : uniformFam n r F)
    (hm : meetsFam F) (he : isFull n r (moveF i j F)) : isFull n r F := by
  obtain ⟨x,hx,he⟩ := he
  by_cases h : j = x
  · subst x
    rcases pre_star hr hn hi hj hu hm he with h'|h'
    · exact ⟨j,hj,h'⟩
    exact ⟨i,hi,h'⟩
  refine ⟨x,hx,eq_of_subset_of_card_le ?_ (by rw [← he,moveF_card])⟩
  intro A ha
  have ha' := moved_in ha i j
  rw [he,in_star] at ha'
  refine in_star.mpr ⟨hu ha,?_⟩
  have ht := ha'.2
  rw [move_formula] at ht
  split at ht
  · exact (mem_erase.mp ((mem_insert.mp ht).resolve_left (Ne.symm h))).2
  exact ht

theorem path_isFull {b n r : ℕ} {F G : Finset (Finset ℕ)} (hr : 1 ≤ r) (hn : 2*r < n)
    (hb : 1 ≤ b) (hp : movePath b n F G) (hu : uniformFam n r F) (hm : meetsFam F)
    (hg : isFull n r G) : isFull n r F := by
  induction hp with
  | refl => exact hg
  | tail h hs ih =>
    obtain ⟨i,j,h0,h1,h2,rfl⟩ := hs
    exact ih (pre_isFull hr hn (in_initial.mpr ⟨by omega,h2⟩)
      (in_initial.mpr ⟨by omega,h1.le.trans h2⟩) (movePath_uniform h hb hu)
      (movePath_meets h hm) hg)

theorem shift_down {b n r : ℕ} {F : Finset (Finset ℕ)} (hs : shiftedFrom b n F)
    (hf : uniformFam n r F) {A B : Finset ℕ} (ha : A ∈ F) (hb : B ∈ layer (initialN n) r)
    (hlt : ∀ i ∈ A \ B, ∀ j ∈ B \ A, b ≤ j ∧ j < i) : B ∈ F := by
  induction h : (A \ B).card using Nat.strong_induction_on generalizing A with
  | ind k ih =>
    by_cases he : A = B
    · exact he ▸ ha
    have hc := (in_layer.mp (hf ha)).2.trans (in_layer.mp hb).2.symm
    obtain ⟨i,hi⟩ := eqsize_missing hc he
    obtain ⟨j,hj⟩ := eqsize_missing hc.symm (Ne.symm he)
    obtain ⟨hia,hib⟩ := mem_sdiff.mp hi
    obtain ⟨hjb,hja⟩ := mem_sdiff.mp hj
    obtain ⟨h1,h2⟩ := hlt i hi j hj
    have hn := (in_initial.mp ((in_layer.mp (hf ha)).1 hia)).2
    have hf' := shifted_mem hs ha h1 h2 hn hia hja
    have h' := replace_moves hi hj
    rw [h] at h'
    refine ih _ h' hf' ?_ rfl
    intro x hx y hy
    obtain ⟨hx,hxb⟩ := mem_sdiff.mp hx
    obtain ⟨hyb,hy⟩ := mem_sdiff.mp hy
    have hxa : x ∈ A := by
      rcases mem_insert.mp hx with rfl|h
      · exact (hxb hjb).elim
      exact (mem_erase.mp h).2
    have hya : y ∉ A := fun hya => hy (mem_insert_of_mem (mem_erase.mpr
      ⟨by rintro rfl; exact hib hyb,hya⟩))
    exact hlt x (mem_sdiff.mpr ⟨hxa,hxb⟩) y (mem_sdiff.mpr ⟨hyb,hya⟩)

def tailBlock (n t : ℕ) := Icc (n+1-t) n

theorem tail_mem {x n t : ℕ} : x ∈ tailBlock n t ↔ n+1-t ≤ x ∧ x ≤ n := mem_Icc

theorem tail_layer {n k : ℕ} (hk : k ≤ n) : tailBlock n k ∈ layer (initialN n) k := by
  apply in_layer.mpr
  constructor
  · intro x hx
    rw [tail_mem] at hx
    exact in_initial.mpr (by omega)
  rw [tailBlock,Nat.card_Icc]
  omega

theorem tail_count {n k t : ℕ} (hk : k ≤ n) (ht : t ≤ n) :
    countAt (tailBlock n k) t = t+1-(n+1-k) := by
  have he : tailBlock n k ∩ initialN t = Icc (n+1-k) t := by
    ext x
    rw [mem_inter,tail_mem,in_initial,mem_Icc]
    omega
  rw [countAt,he,Nat.card_Icc]

theorem tail_dominates {n r k : ℕ} {F : Finset (Finset ℕ)} (hs : shiftedF n F)
    (hf : uniformFam n r F) {A B : Finset ℕ} (ha : A ∈ F) (hb : B ∈ layer (initialN n) r)
    (hh : tailBlock n k ⊆ A) (h : ∀ x ∈ A, x ∉ B → x ∈ tailBlock n k) : B ∈ F := by
  refine shift_down hs hf ha hb ?_
  intro i hi j hj
  obtain ⟨hia,hib⟩ := mem_sdiff.mp hi
  obtain ⟨hjb,hja⟩ := mem_sdiff.mp hj
  obtain ⟨hj1,hjn⟩ := in_initial.mp ((in_layer.mp hb).1 hjb)
  have hi' := (tail_mem.mp (h i hia hib)).1
  exact ⟨hj1,lt_of_not_ge fun he => hja (hh (tail_mem.mpr ⟨hi'.trans he,hjn⟩))⟩

theorem last_ne_one {n r : ℕ} {F : Finset (Finset ℕ)} (hf : uniformFam n r F)
    (hs : shiftedF n F) (hm : meetsFam F) {A : Finset ℕ} (ha : A ∈ F) (h1 : 1 ∉ A) :
    lastHalf A ≠ 1 := by
  intro he
  have h := last_half A
  rw [he] at h
  have h2 : 2 ∈ A := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A ∩ initialN (2*1)).card by
      change 0 < countAt A (2*1)
      rw [h];decide)
    obtain ⟨hxa,hx⟩ := mem_inter.mp hx
    rw [in_initial] at hx
    have hx1 : x ≠ 1 := by rintro rfl; exact h1 hxa
    rwa [show x = 2 by omega] at hxa
  have hn := (in_initial.mp ((in_layer.mp (hf ha)).1 h2)).2
  have hflip : flipHalf A = insert 1 (A.erase 2) := by
    rw [flipHalf,he]
    ext x
    simp only [mem_symmDiff,in_initial,mem_insert,mem_erase]
    have hx : (1 ≤ x ∧ x ≤ 2*1) ↔ x = 1 ∨ x = 2 := by omega
    rw [hx]
    grind
  apply flip_absent hf hs hm ha
  rw [hflip]
  exact shifted_mem hs ha le_rfl (by decide) hn h2 h1

theorem initial_star_hit {n r : ℕ} {F : Finset (Finset ℕ)} (hf : uniformFam n r F)
    (hs : shiftedF n F) (hm : meetsFam F) {B : Finset ℕ} (hb : B ∈ F.image starMap)
    (hk : lastHalf B = 1) : B ∈ F := by
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hb
  rw [starMap] at hk ⊢
  by_cases he : 1 ∈ A
  · rwa [ite_eq_left he]
  rw [ite_eq_right he,flip_last] at hk
  exact (last_ne_one hf hs hm ha he hk).elim

def starPeak (n r : ℕ) := insert 1 (tailBlock n (r-1))

theorem count_insert_le (A : Finset ℕ) (x t : ℕ) :
    countAt (insert x A) t ≤ countAt A t + 1 := by
  refine le_trans (card_le_card ?_) (card_insert_le x (A ∩ initialN t))
  intro y hy
  obtain ⟨hy,hu⟩ := mem_inter.mp hy
  rcases mem_insert.mp hy with rfl|hy
  · exact mem_insert_self _ _
  exact mem_insert_of_mem (mem_inter.mpr ⟨hy,hu⟩)

theorem peak_star {n r : ℕ} (hr : 1 ≤ r) (hn : 2*r < n) :
    starPeak n r ∈ fullStar n r 1 ∧ lastHalf (starPeak n r) = 1 := by
  have h1 : 1 ∉ tailBlock n (r-1) := by rw [tail_mem];omega
  have ha : starPeak n r ∈ fullStar n r 1 :=
    in_star.mpr ⟨add_to_layer hr (tail_layer (by omega)) h1 (in_initial.mpr (by omega)),
      mem_insert_self _ _⟩
  refine ⟨ha,le_antisymm ?_ (last_ge ?_)⟩
  · let k := lastHalf (starPeak n r)
    have hc := (in_layer.mp (in_star.mp ha).1).2
    have hb : k ≤ r := (last_bound _).trans hc.le
    have hh := count_insert_le (tailBlock n (r-1)) 1 (2*k)
    rw [tail_count (by omega) (by omega)] at hh
    have ht : countAt (insert 1 (tailBlock n (r-1))) (2*k) = k := last_half _
    change k ≤ 1
    omega
  exact card_pos.mpr ⟨1,mem_inter.mpr ⟨(in_star.mp ha).2,in_initial.mpr (by decide)⟩⟩

def claim_10 : Prop :=
  ∀ n r : ℕ, 1 ≤ r → 2*r < n → ∀ F : Finset (Finset ℕ),
    uniformFam n r F → shiftedF n F → meetsFam F →
    F.image starMap = fullStar n r 1 → F = fullStar n r 1

theorem prove_claim_10 : claim_10 := by
  intro n r hr hn F hf hs hm he
  obtain ⟨ha,hk⟩ := peak_star hr hn
  rw [← he] at ha
  have hp := initial_star_hit hf hs hm ha hk
  symm
  apply eq_of_subset_of_card_le
  · intro B hb
    obtain ⟨hu,hb⟩ := in_star.mp hb
    refine tail_dominates (k := r-1) hs hf hp hu (subset_insert _ _) ?_
    intro x hx hx'
    exact (mem_insert.mp hx).resolve_left (by rintro rfl;exact hx' hb)
  rw [← he,card_image_of_injOn (starMap_injective hf hs hm)]

theorem star_image_bound {n r : ℕ} {F : Finset (Finset ℕ)} (hn : 2*r ≤ n)
    (hu : uniformFam n r F) (hs : shiftedF n F) (hm : meetsFam F) :
    F.image starMap ⊆ fullStar n r 1 ∧ (F.image starMap).card = F.card := by
  exact ⟨image_subset_iff.mpr (fun _ => starMap_star hn hu hs hm),
    card_image_of_injOn (starMap_injective hu hs hm)⟩

def claim_11 : Prop :=
  ∀ n r : ℕ, 1 ≤ r → 2*r ≤ n → ∀ F : Finset (Finset ℕ),
    uniformFam n r F → meetsFam F →
    (∀ x ∈ initialN n, (fullStar n r x).card = (n-1).choose (r-1)) ∧
    F.card ≤ (n-1).choose (r-1) ∧
    (2*r < n → (F.card = (n-1).choose (r-1) ↔ isFull n r F))

theorem prove_claim_11 : claim_11 := by
  intro n r hr hn F hf hm
  obtain ⟨G,hp,hs,hu,hm',hc⟩ := shift_finish_all hf hm
  obtain ⟨hsub,hcard⟩ := star_image_bound hn hu hs hm'
  have he := fullStar_card hr (in_initial.mpr (by omega : 1 ≤ 1 ∧ 1 ≤ n))
  have he' := hcard.trans hc
  refine ⟨fun _ => fullStar_card hr,?_,?_⟩
  · rw [← he',← he]
    exact card_le_card hsub
  intro hlt
  constructor
  · intro hd
    have him : G.image starMap = fullStar n r 1 := eq_of_subset_of_card_le hsub
      (by rw [he,he',hd])
    have hg := prove_claim_10 n r hr hlt G hu hs hm' him
    exact path_isFull hr hlt le_rfl hp hf hm ⟨1,in_initial.mpr (by omega),hg⟩
  rintro ⟨x,hx,rfl⟩
  exact fullStar_card hr hx

def specialC (r : ℕ) := Icc 2 (r+1)
def hilton (n r z : ℕ) (X : Finset ℕ) :=
  insert X ((fullStar n r z).filter fun B => ¬Disjoint B X)
def triangle (n : ℕ) (X : Finset ℕ) :=
  (layer (initialN n) 3).filter fun B => 2 ≤ (B ∩ X).card
def modelH (n r : ℕ) := hilton n r 1 (specialC r)
def modelK (n : ℕ) := triangle n (initialN 3)
def ofTypeH (n r : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∃ z ∈ initialN n, ∃ X ∈ layer (initialN n) r, z ∉ X ∧ F = hilton n r z X
def ofTypeK (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∃ X ∈ layer (initialN n) 3, F = triangle n X
def hmNumber (n r : ℕ) := (n-1).choose (r-1) - (n-r-1).choose (r-1) + 1
def hmMap (r : ℕ) (A : Finset ℕ) := if A = specialC r then A else starMap A

theorem in_C {r x : ℕ} : x ∈ specialC r ↔ 2 ≤ x ∧ x ≤ r+1 := mem_Icc
theorem c_no_one (r : ℕ) : 1 ∉ specialC r := by rw [in_C];omega
theorem c_card (r : ℕ) : (specialC r).card = r := by simp [specialC,Nat.card_Icc]
theorem c_layer {n r : ℕ} (hn : r+1 ≤ n) : specialC r ∈ layer (initialN n) r := by
  refine in_layer.mpr ⟨?_,c_card r⟩
  intro x hx
  rw [in_C] at hx
  exact in_initial.mpr (by omega)

theorem mem_hilton {n r z : ℕ} {A X : Finset ℕ} :
    A ∈ hilton n r z X ↔ A = X ∨ (A ∈ layer (initialN n) r ∧ z ∈ A ∧ ¬Disjoint A X) := by
  rw [hilton,mem_insert,mem_filter,in_star,and_assoc]

theorem mem_triangle {n : ℕ} {A X : Finset ℕ} :
    A ∈ triangle n X ↔ A ∈ layer (initialN n) 3 ∧ 2 ≤ (A ∩ X).card := mem_filter

theorem hm_or {n r : ℕ} {F : Finset (Finset ℕ)} (h : ofTypeH n r F) :
    uniformFam n r F ∧ meetsFam F ∨ r = 0 := by
  by_cases hr : r = 0
  · exact Or.inr hr
  obtain ⟨z,hz,X,hx,hn,rfl⟩ := h
  left
  have hn' : ¬Disjoint X X := by
    obtain ⟨x,h⟩ := card_pos.mp ((in_layer.mp hx).2.symm ▸ Nat.pos_of_ne_zero hr :
      0 < X.card)
    exact not_disjoint_iff.mpr ⟨x,h,h⟩
  constructor
  · intro A ha
    rcases mem_hilton.mp ha with rfl|he
    · exact hx
    exact he.1
  intro A ha B hb
  rcases mem_hilton.mp ha with rfl|ha
  · rcases mem_hilton.mp hb with rfl|hb
    · assumption
    exact fun h => hb.2.2 h.symm
  rcases mem_hilton.mp hb with rfl|hb
  · exact ha.2.2
  exact not_disjoint_iff.mpr ⟨z,ha.2.1,hb.2.1⟩

theorem star_avoid_card {n r z : ℕ} {X : Finset ℕ} (hr : 1 ≤ r)
    (hz : z ∈ initialN n) (hx : X ∈ layer (initialN n) r) (hzx : z ∉ X) :
    ((fullStar n r z).filter fun A => Disjoint A X).card = (n-r-1).choose (r-1) := by
  let U := initialN n \ X
  have hzu : z ∈ U := mem_sdiff.mpr ⟨hz,hzx⟩
  have hh : (layer (U.erase z) (r-1)).card = (n-r-1).choose (r-1) := by
    rw [layer,card_powersetCard,card_erase_of_mem hzu,card_sdiff_of_subset (in_layer.mp hx).1,
      initial_card,(in_layer.mp hx).2]
  have he : ∀ A, A ∈ (fullStar n r z).filter (fun B => Disjoint B X) ↔
      A ∈ layer U r ∧ z ∈ A := by
    intro A
    rw [mem_filter,in_star,in_layer,in_layer,subset_sdiff]
    tauto
  rw [← hh]
  apply card_bij (fun A _ => A.erase z)
  · intro A ha
    obtain ⟨hu,hz'⟩ := (he A).mp ha
    obtain ⟨ha,hc⟩ := in_layer.mp (remove_from_layer hu hz')
    exact in_layer.mpr ⟨subset_erase.mpr ⟨ha,notMem_erase _ _⟩,hc⟩
  · intro A ha B hb had
    have h := congrArg (insert z) had
    rwa [insert_erase ((he A).mp ha).2,insert_erase ((he B).mp hb).2] at h
  intro A ha
  obtain ⟨hu,hc⟩ := in_layer.mp ha
  obtain ⟨ht,hn⟩ := subset_erase.mp hu
  exact ⟨insert z A,(he _).mpr
    ⟨add_to_layer hr (in_layer.mpr ⟨ht,hc⟩) hn hzu,mem_insert_self _ _⟩,erase_insert hn⟩

theorem hilton_card {n r : ℕ} {F : Finset (Finset ℕ)}
    (hr : 1 ≤ r) (hs : ofTypeH n r F) : F.card = hmNumber n r := by
  obtain ⟨z,hz,X,hx,hzx,rfl⟩ := hs
  have hh := card_filter_add_card_filter_not (s := fullStar n r z) (fun A => Disjoint A X)
  rw [star_avoid_card hr hz hx hzx, fullStar_card hr hz] at hh
  have hne : X ∉ (fullStar n r z).filter fun A => ¬Disjoint A X :=
    fun h => hzx (in_star.mp (mem_filter.mp h).1).2
  rw [hilton,card_insert_of_notMem hne,hmNumber]
  omega

theorem three_inter {A X : Finset ℕ} (ha : A.card = 3) (hx : X.card = 3)
    (hh : 2 ≤ (A ∩ X).card) (hne : A ≠ X) : (A ∩ X).card = 2 := by
  by_contra h
  have he : A ∩ X = A := eq_of_subset_of_card_le inter_subset_left (by omega)
  exact hne (eq_of_subset_of_card_le (inter_eq_left.mp he) (by omega))

theorem tri_card_raw {n : ℕ} {X : Finset ℕ} (hx : X ∈ layer (initialN n) 3) :
    (triangle n X).card = 3*(n-3)+1 := by
  obtain ⟨hxu,hxc⟩ := in_layer.mp hx
  have hm : X ∈ triangle n X := mem_triangle.mpr ⟨hx,by rw [inter_self,hxc]; decide⟩
  have he : ((layer X 2) ×ˢ layer (initialN n \ X) 1).card = 3*(n-3) := by
    rw [card_product,layer,layer,card_powersetCard,card_powersetCard,card_sdiff_of_subset hxu,
      initial_card,hxc,Nat.choose_one_right]
    rfl
  rw [← card_erase_add_one hm,← he]
  congr 1
  apply card_bij (fun A _ => (A ∩ X,A \ X))
  · intro A ha
    obtain ⟨hne,h'⟩ := mem_erase.mp ha
    obtain ⟨hu,hh⟩ := mem_triangle.mp h'
    obtain ⟨hau,hac⟩ := in_layer.mp hu
    have hi := three_inter hac hxc hh hne
    refine mem_product.mpr ⟨in_layer.mpr ⟨inter_subset_right,hi⟩,in_layer.mpr ⟨?_,?_⟩⟩
    · exact sdiff_subset_sdiff hau (subset_refl _)
    have hg := card_sdiff_add_card_inter A X
    change (A \ X).card = 1
    omega
  · intro A _ B _ h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    ext x
    have hu := (show x ∈ A ∩ X ↔ x ∈ B ∩ X by rw [h1])
    have hv := (show x ∈ A \ X ↔ x ∈ B \ X by rw [h2])
    simp only [mem_inter,mem_sdiff] at hu hv
    tauto
  rintro ⟨S,T⟩ h
  obtain ⟨hs,ht⟩ := mem_product.mp h
  obtain ⟨hsu,hsc⟩ := in_layer.mp hs
  obtain ⟨htu,htc⟩ := in_layer.mp ht
  change S ⊆ X at hsu
  change S.card = 2 at hsc
  change T ⊆ initialN n \ X at htu
  change T.card = 1 at htc
  obtain ⟨htu,hd⟩ := subset_sdiff.mp htu
  have h1 : (S ∪ T) ∩ X = S := by
    ext x
    simp only [mem_inter,mem_union]
    exact ⟨fun p => p.1.resolve_right fun ht' => disjoint_left.mp hd ht' p.2,
      fun h => ⟨.inl h,hsu h⟩⟩
  have h2 : (S ∪ T) \ X = T := by
    ext x
    simp only [mem_sdiff,mem_union]
    exact ⟨fun p => p.1.resolve_left fun hs' => p.2 (hsu hs'),
      fun h => ⟨.inr h,disjoint_left.mp hd h⟩⟩
  refine ⟨S ∪ T,mem_erase.mpr ⟨?_,mem_triangle.mpr ⟨in_layer.mpr
    ⟨union_subset (hsu.trans hxu) htu,?_⟩,by rw [h1,hsc]⟩⟩,Prod.ext h1 h2⟩
  · intro hh
    rw [hh,inter_self] at h1
    rw [← h1] at hsc
    omega
  rw [card_union_of_disjoint (hd.symm.mono_left hsu),hsc,htc]

theorem tri_card {n : ℕ} {F : Finset (Finset ℕ)} (hn : 2*3 < n)
    (hs : ofTypeK n F) : F.card = hmNumber n 3 := by
  obtain ⟨X,hx,rfl⟩ := hs
  rw [tri_card_raw hx,hmNumber]
  have h1 := Nat.choose_succ_succ' (n-4) 1
  have h2 := Nat.choose_succ_succ' (n-3) 1
  have h3 := Nat.choose_succ_succ' (n-2) 1
  rw [show n-4+1 = n-3 by omega,Nat.choose_one_right] at h1
  rw [show n-3+1 = n-2 by omega,Nat.choose_one_right] at h2
  rw [show n-2+1 = n-1 by omega,Nat.choose_one_right] at h3
  norm_num only at h1 h2 h3
  change _ = (n-1).choose 2 - (n-3-1).choose 2 + 1
  rw [show n-3-1 = n-4 by omega]
  omega

theorem tri_meets {n : ℕ} {X : Finset ℕ} (hx : X.card = 3) : meetsFam (triangle n X) := by
  intro A ha B hb hd
  have ha' := (mem_triangle.mp ha).2
  have hb' := (mem_triangle.mp hb).2
  have hh : ((A ∩ X) ∪ (B ∩ X)).card ≤ X.card :=
    card_le_card (union_subset inter_subset_right inter_subset_right)
  rw [card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left)] at hh
  omega

theorem modelH_type {n r : ℕ} (hn : r+1 ≤ n) : ofTypeH n r (modelH n r) :=
  ⟨1,in_initial.mpr (by omega),specialC r,c_layer hn,c_no_one r,rfl⟩

theorem modelK_type {n : ℕ} (hn : 3 ≤ n) : ofTypeK n (modelK n) :=
  ⟨initialN 3,in_layer.mpr ⟨initial_mono hn,initial_card 3⟩,rfl⟩

theorem c_in_shifted {n r : ℕ} {F : Finset (Finset ℕ)} (hn : r+1 ≤ n)
    (hu : uniformFam n r F) (hs : shiftedFrom 2 n F) {A : Finset ℕ}
    (ha : A ∈ F) (ha1 : 1 ∉ A) : specialC r ∈ F := by
  refine shift_down hs hu ha (c_layer hn) ?_
  intro i hi j hj
  obtain ⟨hia,hib⟩ := mem_sdiff.mp hi
  have hin := in_initial.mp ((in_layer.mp (hu ha)).1 hia)
  have hi1 : i ≠ 1 := by rintro rfl;exact ha1 hia
  have hj' := in_C.mp (mem_sdiff.mp hj).1
  rw [in_C] at hib
  omega

theorem no_center_C {n r : ℕ} {F : Finset (Finset ℕ)} (hn : r+1 ≤ n)
    (hu : uniformFam n r F) (hs : shiftedF n F) (hns : ¬hasCenter n F) :
    specialC r ∈ F := by
  obtain ⟨A,ha,h1⟩ : ∃ A ∈ F, 1 ∉ A := by
    by_contra! hall
    exact hns ⟨1,in_initial.mpr (by omega),hall⟩
  exact c_in_shifted hn hu (fun _ _ h => hs (by omega)) ha h1

theorem flip_hits_C {n r : ℕ} {F : Finset (Finset ℕ)} (hf : uniformFam n r F)
    (hs : shiftedF n F) (hm : meetsFam F) {A : Finset ℕ} (ha : A ∈ F)
    (hne : A ≠ specialC r) (h1 : 1 ∉ A) : ¬Disjoint (flipHalf A) (specialC r) := by
  intro hd
  let k := lastHalf A
  have hk : 2 ≤ k := by
    have hp := last_positive hf hs hm ha
    have hn := last_ne_one hf hs hm ha h1
    unfold k;omega
  have h : ∀ x ∈ specialC r, x ≤ 2*k → x ∈ A := by
    intro x hx hxt
    have hn := (in_C.mp hx).1
    by_contra he
    exact disjoint_left.mp hd (mem_symmDiff.mpr (.inr ⟨in_initial.mpr ⟨by omega,hxt⟩,he⟩)) hx
  by_cases he : r+1 ≤ 2*k
  · apply hne
    symm
    exact eq_of_subset_of_card_le (fun x hx => h x hx ((in_C.mp hx).2.trans he))
      (by rw [(in_layer.mp (hf ha)).2,c_card])
  have hu : Icc 2 (2*k) ⊆ A ∩ initialN (2*k) := by
    intro x hx
    rw [mem_Icc] at hx
    exact mem_inter.mpr ⟨h x (in_C.mpr (by omega)) hx.2,in_initial.mpr (by omega)⟩
  have hcard := card_le_card hu
  rw [Nat.card_Icc, ← countAt] at hcard
  have hc : countAt A (2*k) = k := last_half _
  omega

theorem hmMap_inj {n r : ℕ} {F : Finset (Finset ℕ)} (hn : 2*r ≤ n) (hu : uniformFam n r F)
    (hs : shiftedF n F) (hm : meetsFam F) : Set.InjOn (hmMap r) ↑F := by
  intro A ha B hb he
  have h1 := (in_star.mp (starMap_star hn hu hs hm ha)).2
  have h2 := (in_star.mp (starMap_star hn hu hs hm hb)).2
  unfold hmMap at he
  split at he <;> split at he
  · exact he
  · rename_i h _
    exact (c_no_one r (h ▸ he.symm ▸ h2)).elim
  · rename_i _ h
    exact (c_no_one r (h ▸ he ▸ h1)).elim
  exact starMap_injective hu hs hm ha hb he

theorem hmMap_range {n r : ℕ} {F : Finset (Finset ℕ)} (hn : 2*r ≤ n) (hu : uniformFam n r F)
    (hs : shiftedF n F) (hm : meetsFam F) (hc : specialC r ∈ F) :
    F.image (hmMap r) ⊆ modelH n r := by
  intro B hb
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hb
  apply mem_hilton.mpr
  rw [hmMap]
  split
  · exact Or.inl (by assumption)
  rename_i hne
  obtain ⟨hua,h1⟩ := in_star.mp (starMap_star hn hu hs hm ha)
  refine .inr ⟨hua,h1,?_⟩
  rw [starMap]
  split
  · exact hm ha hc
  exact flip_hits_C hu hs hm ha hne (by assumption)

theorem hmMap_C_iff {n r : ℕ} {F : Finset (Finset ℕ)} (hn : 2*r ≤ n) (hu : uniformFam n r F)
    (hs : shiftedF n F) (hm : meetsFam F) :
    specialC r ∈ F.image (hmMap r) ↔ specialC r ∈ F := by
  constructor
  · intro h
    obtain ⟨A,ha,he⟩ := mem_image.mp h
    rw [hmMap] at he
    split at he
    · exact he ▸ ha
    exact (c_no_one r (he ▸ (in_star.mp (starMap_star hn hu hs hm ha)).2)).elim
  intro h
  exact mem_image.mpr ⟨specialC r,h,by simp [hmMap]⟩

theorem shifted_hm_bound {n r : ℕ} {F : Finset (Finset ℕ)} (hr : 2 ≤ r) (hn : 2*r < n)
    (hu : uniformFam n r F) (hs : shiftedF n F) (hm : meetsFam F) (hc : specialC r ∈ F) :
    F.card ≤ hmNumber n r ∧
      (F.card = hmNumber n r ↔ F.image (hmMap r) = modelH n r) := by
  have h1 := hmMap_range hn.le hu hs hm hc
  have h2 := card_image_of_injOn (hmMap_inj hn.le hu hs hm)
  have h3 := hilton_card (by omega : 1 ≤ r) (modelH_type (by omega : r+1 ≤ n))
  rw [← h2,← h3]
  exact ⟨card_le_card h1, fun he => eq_of_subset_of_card_le h1 he.ge,congrArg card⟩

def coreFam (r : ℕ) := layer (initialN (r+1)) r

theorem core_uniform {n r : ℕ} (hn : r+1 ≤ n) : uniformFam n r (coreFam r) := by
  intro A ha
  obtain ⟨hu,hc⟩ := in_layer.mp ha
  exact in_layer.mpr ⟨hu.trans (initial_mono hn),hc⟩

theorem core_meet {r : ℕ} (hr : 2 ≤ r) : meetsFam (coreFam r) := by
  intro A ha B hb hd
  obtain ⟨hu,hc⟩ := in_layer.mp ha
  obtain ⟨hu',hc'⟩ := in_layer.mp hb
  have hh := card_le_card (union_subset hu hu')
  rw [card_union_of_disjoint hd,hc,hc',initial_card] at hh
  omega

theorem core_nocenter {r n : ℕ} {F : Finset (Finset ℕ)} (hc : coreFam r ⊆ F) :
    ¬hasCenter n F := by
  rintro ⟨i,hi,h⟩
  have he : ∀ j ∈ initialN (r+1), (initialN (r+1)).erase j ∈ F := by
    intro j hj
    exact hc (in_layer.mpr ⟨erase_subset _ _,by rw [card_erase_of_mem hj,initial_card];omega⟩)
  by_cases h' : i ∈ initialN (r+1)
  · exact notMem_erase i _ (h _ (he i h'))
  exact h' (mem_erase.mp (h _ (he 1 (in_initial.mpr (by omega))))).2

theorem core_closed {r i j : ℕ} (h1 : 1 ≤ j) (hj : j < i)
    {A : Finset ℕ} (ha : A ∈ coreFam r) : moveS i j A ∈ coreFam r := by
  obtain ⟨hu,hc⟩ := in_layer.mp ha
  refine in_layer.mpr ⟨?_,(move_card _ _ _).trans hc⟩
  rw [move_formula]
  split
  · rename_i ht
    exact insert_subset (in_initial.mpr ⟨h1,hj.le.trans (in_initial.mp (hu ht.1)).2⟩)
      ((erase_subset _ _).trans hu)
  exact hu

theorem core_fixed (n r : ℕ) : shiftedF n (coreFam r) := by
  intro i j h1 hj hn
  symm
  apply eq_of_subset_of_card_le _ (moveF_card _ _ _).le
  exact fun _ ha => in_move.mpr (.inl ⟨ha,core_closed h1 hj ha⟩)

theorem core_preserved {n r : ℕ} {F G : Finset (Finset ℕ)} (hp : movePath 1 n F G)
    (hc : coreFam r ⊆ F) : coreFam r ⊆ G := by
  induction hp with
  | refl => exact hc
  | tail h he ih =>
    obtain ⟨i,j,h1,hj,hn,rfl⟩ := he
    exact fun _ ha => in_move.mpr (.inl ⟨ih ha,ih (core_closed h1 hj ha)⟩)

theorem c_core (r : ℕ) : specialC r ∈ coreFam r := c_layer le_rfl

theorem core_of_C {n r : ℕ} {F : Finset (Finset ℕ)} (hn : r+1 ≤ n)
    (hu : uniformFam n r F) (hs : shiftedF n F) (hc : specialC r ∈ F) : coreFam r ⊆ F := by
  intro B hb
  refine shift_down hs hu hc (core_uniform hn hb) ?_
  intro i hi j hj
  have hi' := in_C.mp (mem_sdiff.mp hi).1
  have hj' := in_initial.mp ((in_layer.mp hb).1 (mem_sdiff.mp hj).1)
  have hh := (mem_sdiff.mp hj).2
  rw [in_C] at hh
  omega

def claim_12 : Prop :=
  ∀ n r : ℕ, 2 ≤ r → 2*r < n → ∀ F : Finset (Finset ℕ),
    uniformFam n r F → shiftedF n F → meetsFam F → ¬hasCenter n F →
    Set.InjOn (hmMap r) ↑F ∧ F.image (hmMap r) ⊆ fullStar n r 1

theorem refute_claim_12 : ¬ claim_12 := by
  intro h
  have hu := h 5 2 (by decide) (by decide) (coreFam 2)
    (core_uniform (by decide)) (core_fixed _ _) (core_meet (by decide)) (core_nocenter (subset_refl _))
  have he : specialC 2 ∈ (coreFam 2).image (hmMap 2) :=
    mem_image.mpr ⟨_,c_core 2,by simp [hmMap]⟩
  exact c_no_one 2 (in_star.mp (hu.2 he)).2

def reading_13 : Prop :=
  ∀ n r : ℕ, 2 ≤ r → 2*r < n → ∀ F : Finset (Finset ℕ),
    uniformFam n r F → shiftedF n F → meetsFam F → ¬hasCenter n F →
    specialC r ∈ F ∧ coreFam r ⊆ F ∧ Set.InjOn (hmMap r) ↑F ∧
    F.image (hmMap r) ⊆ modelH n r ∧ F.card ≤ hmNumber n r ∧
    (F.card = hmNumber n r ↔ F.image (hmMap r) = modelH n r)

theorem prove_reading_13 : reading_13 := by
  intro n r hr hn F hu hs hm hc
  have h := no_center_C (by omega) hu hs hc
  exact ⟨h,core_of_C (by omega) hu hs h,hmMap_inj hn.le hu hs hm,
    hmMap_range hn.le hu hs hm h,shifted_hm_bound hr hn hu hs hm h⟩

def hPeak (n r : ℕ) := insert 1 (insert (r+1) (tailBlock n (r-2)))

theorem hPeak_mem {n r : ℕ} (hr : 2 ≤ r) (hn : 2*r < n) :
    hPeak n r ∈ modelH n r := by
  have h1 : 1 ∉ insert (r+1) (tailBlock n (r-2)) := by rw [mem_insert,tail_mem];omega
  have h2 : r+1 ∉ tailBlock n (r-2) := by rw [tail_mem];omega
  have hh : insert (r+1) (tailBlock n (r-2)) ∈ layer (initialN n) (r-1) := by
    apply add_to_layer (by omega) _ h2 (in_initial.mpr (by omega))
    rw [show r-1-1 = r-2 by omega]
    exact tail_layer (by omega)
  exact mem_hilton.mpr (.inr ⟨add_to_layer (by omega) hh h1 (in_initial.mpr (by omega)),
    mem_insert_self _ _,not_disjoint_iff.mpr
      ⟨r+1,mem_insert_of_mem (mem_insert_self _ _),in_C.mpr (by omega)⟩⟩)

theorem hPeak_last {n r : ℕ} (hr : 3 ≤ r) (hn : 2*r < n) :
    lastHalf (hPeak n r) = 1 ∨ (r = 3 ∧ lastHalf (hPeak n r) = 2) := by
  let k := lastHalf (hPeak n r)
  have h1 : 1 ∈ hPeak n r := mem_insert_self _ _
  have hl : 1 ≤ k := last_ge (A := hPeak n r) (k := 1)
    (card_pos.mpr ⟨1,mem_inter.mpr ⟨h1,in_initial.mpr (by decide)⟩⟩)
  have hc := (hm_or (modelH_type (by omega : r+1 ≤ n))).resolve_right (by omega)
  have hk : k ≤ r := (last_bound _).trans (in_layer.mp (hc.1 (hPeak_mem (by omega) hn))).2.le
  have hstep := count_insert_le (tailBlock n (r-2)) (r+1) (2*k)
  have hi := count_insert_le (insert (r+1) (tailBlock n (r-2))) 1 (2*k)
  rw [tail_count (by omega) (by omega)] at hstep
  have hval : countAt (insert 1 (insert (r+1) (tailBlock n (r-2)))) (2*k) = k :=
    last_half _
  change k = 1 ∨ (r = 3 ∧ k = 2)
  by_cases h2 : r+1 ≤ 2*k
  · omega
  have ha : r+1 ∉ initialN (2*k) := by rw [in_initial];omega
  have he : countAt (insert (r+1) (tailBlock n (r-2))) (2*k) =
      countAt (tailBlock n (r-2)) (2*k) := by
    rw [countAt,insert_inter_of_notMem ha,countAt]
  rw [he,tail_count (by omega) (by omega)] at hi
  omega

theorem hPeak_force {n r : ℕ} {F : Finset (Finset ℕ)} (hr : 2 ≤ r) (hn : 2*r < n)
    (hu : uniformFam n r F) (hs : shiftedF n F) (hc : specialC r ∈ F) (hp : hPeak n r ∈ F) :
    modelH n r ⊆ F := by
  intro B hb
  rcases mem_hilton.mp hb with rfl|⟨hb,h1,hh⟩
  · exact hc
  obtain ⟨x,hx,hxc⟩ := not_disjoint_iff.mp hh
  rw [in_C] at hxc
  have ha : insert 1 (insert x (tailBlock n (r-2))) ∈ F := by
    by_cases he : x = r+1
    · rw [he];exact hp
    have hx' : x ∉ hPeak n r := by
      rw [hPeak,mem_insert,mem_insert,tail_mem]
      omega
    have h := shifted_mem hs hp (show 1 ≤ x by omega) (show x < r+1 by omega)
      (by omega) (mem_insert_of_mem (mem_insert_self _ _)) hx'
    have ht : r+1 ∉ tailBlock n (r-2) := by rw [tail_mem];omega
    rw [hPeak,erase_insert_of_ne (by omega : 1 ≠ r+1),erase_insert ht,insert_comm] at h
    exact h
  refine tail_dominates (k := r-2) hs hu ha hb
    ((subset_insert _ _).trans (subset_insert _ _)) ?_
  intro y hy hy'
  simp only [mem_insert] at hy
  rcases hy with rfl|rfl|hy
  · exact (hy' h1).elim
  · exact (hy' hx).elim
  exact hy

theorem hPeak_two {n : ℕ} : hPeak n 2 ∈ coreFam 2 := by
  have he : tailBlock n (2-2) = ∅ := by
    ext i
    rw [tail_mem]
    simp
  rw [hPeak,he]
  decide

theorem hPeak_flip_three {n : ℕ} (hn : 2*3 < n) (hk : lastHalf (hPeak n 3) = 2) :
    flipHalf (hPeak n 3) = {2,3,n} := by
  rw [flipHalf,hk,hPeak]
  ext x
  simp only [mem_symmDiff,mem_insert,mem_singleton,in_initial,tail_mem]
  omega

theorem triangle_force {n : ℕ} {F : Finset (Finset ℕ)} (hn : 2*3 < n)
    (hu : uniformFam n 3 F) (hs : shiftedF n F) (hp : {2,3,n} ∈ F) : modelK n ⊆ F := by
  intro B hb
  obtain ⟨hb',hh⟩ := mem_triangle.mp hb
  obtain ⟨hbu,hbc⟩ := in_layer.mp hb'
  have hsm : (B \ initialN 3).card ≤ 1 := by
    have h := card_sdiff_add_card_inter B (initialN 3)
    omega
  obtain ⟨y,hy,hyn,hsub⟩ : ∃ y, 3 < y ∧ y ≤ n ∧ B \ initialN 3 ⊆ {y} := by
    by_cases h : (B \ initialN 3).Nonempty
    · obtain ⟨y,hy⟩ := h
      obtain ⟨hyb,hy'⟩ := mem_sdiff.mp hy
      have hyo := in_initial.mp (hbu hyb)
      rw [in_initial] at hy'
      exact ⟨y,by omega,hyo.2,fun t ht => mem_singleton.mpr ((card_le_one_iff.mp hsm) ht hy)⟩
    exact ⟨n,by omega,le_rfl,fun t ht => (h ⟨t,ht⟩).elim⟩
  have hyF : ({2,3,y} : Finset ℕ) ∈ F := by
    by_cases h : y = n
    · rw [h];exact hp
    have hny : y ∉ ({2,3,n} : Finset ℕ) := by simp only [mem_insert,mem_singleton];omega
    have ht := shifted_mem hs hp (by omega : 1 ≤ y) (by omega : y < n) le_rfl
      (by simp : n ∈ ({2,3,n} : Finset ℕ)) hny
    rw [show insert y (({2,3,n} : Finset ℕ).erase n) = {2,3,y} by
      ext x;simp only [mem_insert,mem_erase,mem_singleton];omega] at ht
    exact ht
  refine shift_down hs hu hyF hb' ?_
  intro i hi j hj
  have h1 := (mem_sdiff.mp hi).1
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  have h2 := in_initial.mp (hbu hj)
  have h3 : j ≤ 3 := by
    by_contra! he
    have he' := hsub (mem_sdiff.mpr ⟨hj,by rw [in_initial];omega⟩)
    exact hj' (mem_insert_of_mem (mem_insert_of_mem he'))
  simp only [mem_insert,mem_singleton] at h1 hj'
  omega

def claim_14 : Prop :=
  ∀ n r : ℕ, 2 ≤ r → 2*r < n → ∀ F : Finset (Finset ℕ),
    uniformFam n r F → shiftedF n F → meetsFam F →
    F.image (hmMap r) = modelH n r →
    F = modelH n r ∨ (r = 3 ∧ F = modelK n)

theorem prove_claim_14 : claim_14 := by
  intro n r hr hn F hu hs hm he
  have hc : specialC r ∈ F := (hmMap_C_iff hn.le hu hs hm).mp
    (by rw [he];exact mem_insert_self _ _)
  have hcard : F.card = (modelH n r).card := by
    rw [← he,card_image_of_injOn (hmMap_inj hn.le hu hs hm)]
  by_cases hp : hPeak n r ∈ F
  · exact Or.inl (eq_of_subset_of_card_le (hPeak_force hr hn hu hs hc hp) hcard.le).symm
  have hr' : 3 ≤ r := by
    by_contra! h
    obtain rfl : r = 2 := by omega
    exact hp (core_of_C (by omega) hu hs hc (hPeak_two (n := n)))
  have hmp : hPeak n r ∈ F.image (hmMap r) := by rw [he];exact hPeak_mem hr hn
  have hstar : hPeak n r ∈ F.image starMap := by
    obtain ⟨A,ha,h⟩ := mem_image.mp hmp
    rw [hmMap] at h
    split at h
    · exact (hp (h ▸ ha)).elim
    exact mem_image.mpr ⟨A,ha,h⟩
  rcases hPeak_last hr' hn with h|⟨rfl,h⟩
  · exact (hp (initial_star_hit hu hs hm hstar h)).elim
  have hf := ((prove_claim_6 n 3 (by decide) hn.le F hu hs hm).2 _
    (mem_sdiff.mpr ⟨hstar,hp⟩)).1
  rw [hPeak_flip_three hn h] at hf
  refine Or.inr ⟨rfl,(eq_of_subset_of_card_le (triangle_force hn hu hs hf) ?_).symm⟩
  rw [hcard,tri_card hn (modelK_type (by omega)),hilton_card (by decide)
    (modelH_type (by omega : 3+1 ≤ n))]

def swapS (i j : ℕ) (A : Finset ℕ) := A.image (Equiv.swap i j)
def swapF (i j : ℕ) (F : Finset (Finset ℕ)) := F.image (swapS i j)

theorem in_swapS {i j x : ℕ} {A : Finset ℕ} :
    x ∈ swapS i j A ↔ Equiv.swap i j x ∈ A := by
  simp only [swapS,mem_image,Equiv.swap_apply_eq_iff (w := x),exists_eq_right]

theorem swapS_twice (i j : ℕ) : Function.Involutive (swapS i j) := by
  intro A
  ext x
  rw [in_swapS,in_swapS,Equiv.swap_apply_self]

theorem in_swapF {i j : ℕ} {A : Finset ℕ} {F : Finset (Finset ℕ)} :
    A ∈ swapF i j F ↔ swapS i j A ∈ F := by
  rw [swapF,mem_image]
  constructor
  · rintro ⟨B,hb,rfl⟩
    rwa [swapS_twice]
  exact fun h => ⟨_,h,swapS_twice _ _ _⟩

theorem swapF_twice (i j : ℕ) (F : Finset (Finset ℕ)) : swapF i j (swapF i j F) = F := by
  ext A
  rw [in_swapF,in_swapF,swapS_twice]

theorem swapF_card (i j : ℕ) (F : Finset (Finset ℕ)) : (swapF i j F).card = F.card :=
  card_image_of_injective _ (swapS_twice i j).injective

theorem swap_initial {n i j x : ℕ} (hi : i ∈ initialN n) (hj : j ∈ initialN n) :
    Equiv.swap i j x ∈ initialN n ↔ x ∈ initialN n := by
  by_cases h : x = i
  · subst x;simp [hi,hj]
  by_cases k : x = j
  · subst x;simp [hi,hj]
  rw [Equiv.swap_apply_of_ne_of_ne h k]

theorem swap_layer {n r i j : ℕ} {A : Finset ℕ} (hi : i ∈ initialN n) (hj : j ∈ initialN n) :
    swapS i j A ∈ layer (initialN n) r ↔ A ∈ layer (initialN n) r := by
  rw [in_layer,in_layer,swapS,card_image_of_injective _ (Equiv.swap _ _).injective,
    image_subset_iff]
  simp only [swap_initial hi hj]
  rfl

theorem swap_uniform {n r i j : ℕ} {F : Finset (Finset ℕ)}
    (hi : i ∈ initialN n) (hj : j ∈ initialN n) (hu : uniformFam n r F) :
    uniformFam n r (swapF i j F) :=
  fun _ ha => (swap_layer hi hj).mp (hu (in_swapF.mp ha))

theorem swap_meets {i j : ℕ} {F : Finset (Finset ℕ)} (hm : meetsFam F) :
    meetsFam (swapF i j F) := by
  intro A ha B hb
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp (hm (in_swapF.mp ha) (in_swapF.mp hb))
  exact not_disjoint_iff.mpr ⟨_,in_swapS.mp hx,in_swapS.mp hx'⟩

theorem swap_nocenter {n i j : ℕ} {F : Finset (Finset ℕ)}
    (hi : i ∈ initialN n) (hj : j ∈ initialN n) (h : ¬hasCenter n F) :
    ¬hasCenter n (swapF i j F) := by
  rintro ⟨x,hx,hc⟩
  exact h ⟨_,(swap_initial hi hj).mpr hx,fun A ha =>
    in_swapS.mp (hc _ (mem_image_of_mem (swapS i j) ha))⟩

theorem swap_inter {i j : ℕ} {A X : Finset ℕ} :
    (swapS i j A ∩ swapS i j X).card = (A ∩ X).card := by
  rw [swapS,swapS,← image_inter _ _ (Equiv.swap i j).injective,
    card_image_of_injective _ (Equiv.swap i j).injective]

theorem swap_triangle {n i j : ℕ} (hi : i ∈ initialN n) (hj : j ∈ initialN n)
    (X : Finset ℕ) : swapF i j (triangle n X) = triangle n (swapS i j X) := by
  ext A
  rw [in_swapF,mem_triangle,mem_triangle,swap_layer hi hj,
    ← swap_inter (A := A) (i := i) (j := j) (X := swapS i j X),swapS_twice]

theorem pair_swap_notdisj {i j : ℕ} {A X : Finset ℕ} :
    ¬ Disjoint (swapS i j A) X ↔ ¬ Disjoint A (swapS i j X) := by
  rw [not_disjoint_iff,not_disjoint_iff]
  constructor
  · rintro ⟨x,ha,hx⟩
    exact ⟨_,in_swapS.mp ha,in_swapS.mpr (by rwa [Equiv.swap_apply_self])⟩
  rintro ⟨x,ha,hx⟩
  exact ⟨_,in_swapS.mpr (by rwa [Equiv.swap_apply_self]),in_swapS.mp hx⟩

theorem swap_hilton {n r i j z : ℕ} (hi : i ∈ initialN n) (hj : j ∈ initialN n)
    (X : Finset ℕ) :
    swapF i j (hilton n r z X) = hilton n r (Equiv.swap i j z) (swapS i j X) := by
  ext A
  rw [in_swapF,mem_hilton,mem_hilton,swap_layer hi hj,in_swapS,pair_swap_notdisj,
    (swapS_twice i j).eq_iff]

theorem swap_typeK {n i j : ℕ} {F : Finset (Finset ℕ)} (hi : i ∈ initialN n)
    (hj : j ∈ initialN n) (h : ofTypeK n F) : ofTypeK n (swapF i j F) := by
  obtain ⟨X,hx,rfl⟩ := h
  exact ⟨_,(swap_layer hi hj).mpr hx,swap_triangle hi hj X⟩

theorem swap_typeH {n r i j : ℕ} {F : Finset (Finset ℕ)} (hi : i ∈ initialN n)
    (hj : j ∈ initialN n) (h : ofTypeH n r F) : ofTypeH n r (swapF i j F) := by
  obtain ⟨z,hz,X,hx,hz',rfl⟩ := h
  exact ⟨_,(swap_initial hi hj).mpr hz,_,(swap_layer hi hj).mpr hx,
    by rw [in_swapS,Equiv.swap_apply_self];exact hz',swap_hilton hi hj X⟩

theorem swap_fixed {i j : ℕ} {A : Finset ℕ} (h : i ∈ A ↔ j ∈ A) : swapS i j A = A := by
  ext x
  rw [in_swapS]
  by_cases h1 : x = i
  · subst x;rw [Equiv.swap_apply_left];exact h.symm
  by_cases h2 : x = j
  · subst x;rw [Equiv.swap_apply_right];exact h
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem swap_one {i j : ℕ} {A : Finset ℕ} (hi : i ∈ A) (hj : j ∉ A) :
    swapS i j A = insert j (A.erase i) := by
  have h : swapS i j (A.erase i) = A.erase i := swap_fixed
    (iff_of_false (notMem_erase _ _) (notMem_mono (erase_subset _ _) hj))
  calc
    _ = swapS i j (insert i (A.erase i)) := by rw [insert_erase hi]
    _ = _ := by rw [swapS,image_insert,Equiv.swap_apply_left,← swapS,h]

def activePart (n r i j : ℕ) (G : Finset (Finset ℕ)) (A : Finset ℕ) : Prop :=
  A ∈ layer (dropPair (initialN n) i j) (r-1) ∧ insert j A ∈ G ∧ insert i A ∉ G

def linkedParts (L : Finset ℕ → Prop) : Prop :=
  ∀ P : Finset ℕ → Prop,
    (∀ A B, L A → L B → Disjoint A B → P A → P B) →
    ∀ A B, L A → L B → P A → P B

theorem parts_congr {L L' : Finset ℕ → Prop} (h : ∀ A, L A ↔ L' A) (hl : linkedParts L') :
    linkedParts L := by
  rwa [show L = L' from funext fun A => propext (h A)]

theorem swap_other {i j : ℕ} {A : Finset ℕ} (hi : i ∉ A) (hj : j ∈ A) :
    swapS i j A = insert i (A.erase j) := by
  rw [swapS, Equiv.swap_comm,← swapS,swap_one hj hi]

theorem active_witness {n r i j : ℕ} {F : Finset (Finset ℕ)}
    (hu : uniformFam n r F) (h : F ≠ moveF i j F) :
    ∃ A, activePart n r i j (moveF i j F) A ∧ insert i A ∈ F := by
  obtain ⟨B,hb⟩ := sdiff_nonempty.mpr (show ¬ F ⊆ moveF i j F from
    fun he => h (eq_of_subset_of_card_le he (moveF_card i j F).le))
  obtain ⟨hb,hb'⟩ := mem_sdiff.mp hb
  obtain ⟨hi,hj,_⟩ := pre_both hb hb'
  refine ⟨B.erase i,⟨mem_face.mpr ⟨remove_from_layer (hu hb) hi,notMem_erase _ _,
    notMem_mono (erase_subset _ _) hj⟩,?_,by rwa [insert_erase hi]⟩,by rwa [insert_erase hi]⟩
  have hh := moved_in hb i j
  rwa [move_formula,ite_eq_left ⟨hi,hj⟩] at hh

theorem all_back {n r i j : ℕ} {F : Finset (Finset ℕ)} (hj : j ∈ initialN n)
    (hu : uniformFam n r F)
    (h : ∀ A, activePart n r i j (moveF i j F) A → insert i A ∈ F) :
    F = swapF i j (moveF i j F) := by
  symm
  apply eq_of_subset_of_card_le _ (by rw [swapF_card,moveF_card])
  rw [swapF,image_subset_iff]
  intro A ha
  by_cases hi : i ∈ A
  · have hA := move_original ha (Or.inl hi)
    by_cases hj' : j ∈ A
    · rwa [swap_fixed (iff_of_true hi hj')]
    have hl := ((in_move.mp ha).resolve_right (fun e => e.1 hA)).2
    rw [move_formula,ite_eq_left ⟨hi,hj'⟩] at hl
    rwa [swap_one hi hj']
  by_cases hj' : j ∈ A
  · rw [swap_other hi hj']
    by_cases he : insert i (A.erase j) ∈ moveF i j F
    · exact move_original he (Or.inl (mem_insert_self _ _))
    exact h _ ⟨mem_face.mpr ⟨remove_from_layer (moveF_uniform hj hu ha) hj',
      notMem_mono (erase_subset _ _) hi,notMem_erase _ _⟩,by rwa [insert_erase hj'],he⟩
  rw [swap_fixed (iff_of_false hi hj')]
  exact move_original ha (Or.inr hj')

theorem pre_linked {n r i j : ℕ} {F G : Finset (Finset ℕ)} (hne : i ≠ j)
    (hj : j ∈ initialN n) (hu : uniformFam n r F) (hm : meetsFam F) (he : moveF i j F = G)
    (hl : linkedParts (activePart n r i j G)) :
    F = G ∨ F = swapF i j G := by
  subst G
  by_cases h : F = moveF i j F
  · exact .inl h
  obtain ⟨A,ha,hf⟩ := active_witness hu h
  right
  apply all_back hj hu
  intro B hb
  refine hl (fun C => insert i C ∈ F) ?_ A B ha hb hf
  intro C D hc hd hcd hf'
  exact pre_disjoint hm hne hf' hd.2.1 (mem_face.mp hc.1).2.2
    (mem_face.mp hd.1).2.1 (mem_face.mp hd.1).2.2 hcd

def mixedPart (M Y : Finset ℕ) (s : ℕ) (A : Finset ℕ) :=
  A ∈ layer M s ∧ ¬ Disjoint A Y ∧ ¬ Y ⊆ A

theorem part_bridge {M Y A B : Finset ℕ} {s x y : ℕ}
    (hs : 1 ≤ s) (hm : 2*s+1 ≤ M.card) (hy : y ∈ M) (hyy : y ∈ Y)
    (hx : x ∈ Y) (hxa : x ∈ A) (hya : y ∉ A) (hyb : y ∉ B) (hc : (A ∪ B).card ≤ s+1) :
    ∃ T, mixedPart M Y s T ∧ Disjoint A T ∧ Disjoint B T := by
  have hle : M.card ≤ (M \ (A ∪ B)).card + (A ∪ B).card := card_le_card_sdiff_add_card
  have hy' : y ∈ M \ (A ∪ B) :=
    mem_sdiff.mpr ⟨hy,by simp only [mem_union];tauto⟩
  obtain ⟨T,hyT,hsT,hcT⟩ := exists_subsuperset_card_eq (n := s) (singleton_subset_iff.mpr hy')
    (by rw [card_singleton];exact hs) (by omega)
  have ha : Disjoint A T :=
    disjoint_right.mpr fun _ ht h => (mem_sdiff.mp (hsT ht)).2 (mem_union_left _ h)
  exact ⟨T,⟨in_layer.mpr ⟨hsT.trans sdiff_subset,hcT⟩,
    not_disjoint_iff.mpr ⟨_,singleton_subset_iff.mp hyT,hyy⟩,
    fun h => disjoint_left.mp ha hxa (h hx)⟩,ha,
    disjoint_right.mpr fun _ ht h => (mem_sdiff.mp (hsT ht)).2 (mem_union_right _ h)⟩

theorem mixed_transfer {M Y A B : Finset ℕ} {s x y : ℕ} {P : Finset ℕ → Prop}
    (hs : 1 ≤ s) (hm : 2*s+1 ≤ M.card) (hy : Y ⊆ M)
    (hP : ∀ C D, mixedPart M Y s C → mixedPart M Y s D → Disjoint C D → P C → P D)
    (ha : A ∈ layer M s) (hb : B ∈ layer M s)
    (hx : x ∈ Y) (hxa : x ∈ A) (hxb : x ∈ B)
    (hyy : y ∈ Y) (hya : y ∉ A) (hyb : y ∉ B) (hp : P A) : P B := by
  have hA : A.erase x ∈ layer (dropPair M x y) (s-1) :=
    mem_face.mpr ⟨remove_from_layer ha hxa,notMem_erase _ _,notMem_mono (erase_subset _ _) hya⟩
  have hB : B.erase x ∈ layer (dropPair M x y) (s-1) :=
    mem_face.mpr ⟨remove_from_layer hb hxb,notMem_erase _ _,notMem_mono (erase_subset _ _) hyb⟩
  have add : ∀ C ∈ layer (dropPair M x y) (s-1),
      mixedPart M Y s (insert x C) ∧ y ∉ insert x C := by
    intro C hc
    obtain ⟨hc',hn,hn'⟩ := mem_face.mp hc
    have hny : y ∉ insert x C := by
      rw [mem_insert]
      exact not_or.mpr ⟨fun h => hya (h ▸ hxa),hn'⟩
    exact ⟨⟨add_to_layer hs hc' hn (hy hx),not_disjoint_iff.mpr ⟨x,mem_insert_self _ _,hx⟩,
      fun h => hny (h hyy)⟩,hny⟩
  rw [← insert_erase hxb]
  apply exchange_transport (P := fun C => P (insert x C)) hA hB (by rwa [insert_erase hxa])
  intro C D he hpc
  obtain ⟨hc,hyc⟩ := add C he.1
  obtain ⟨hd,hyd⟩ := add D he.2.1
  have hh : (insert x C ∪ insert x D).card ≤ s+1 := by
    rw [show insert x C ∪ insert x D = insert x (C ∪ D) by ext t;simp only [mem_union,mem_insert];tauto]
    have hle := card_insert_le x (C ∪ D)
    rw [neighbor_union he] at hle
    omega
  obtain ⟨T,ht,hct,hdt⟩ := part_bridge hs hm (hy hyy) hyy hx (mem_insert_self _ _) hyc hyd hh
  exact hP T _ ht hd hdt.symm (hP _ T hc ht hct hpc)

theorem thin_part {M Y V : Finset ℕ} {s x : ℕ} (hs : 1 ≤ s) (hy : Y ⊆ M)
    (h2 : 2 ≤ Y.card) (hx : x ∈ Y) (hv : V ∈ layer (M \ Y) (s-1)) :
    mixedPart M Y s (insert x V) := by
  obtain ⟨hv,hc⟩ := in_layer.mp hv
  obtain ⟨y,hy',hne⟩ := exists_mem_ne h2 x
  have hn : x ∉ V := fun h => (mem_sdiff.mp (hv h)).2 hx
  refine ⟨add_to_layer hs (in_layer.mpr ⟨hv.trans sdiff_subset,hc⟩) hn (hy hx),
    not_disjoint_iff.mpr ⟨x,mem_insert_self _ _,hx⟩,?_⟩
  intro hh
  exact (mem_sdiff.mp (hv ((mem_insert.mp (hh hy')).resolve_left hne))).2 hy'

theorem thin_disjoint {M Y V W : Finset ℕ} {s x z : ℕ} (hx : x ∈ Y) (hz : z ∈ Y) (hne : x ≠ z)
    (hv : V ∈ layer (M \ Y) s) (hw : W ∈ layer (M \ Y) s) (hd : Disjoint V W) :
    Disjoint (insert x V) (insert z W) := by
  rw [disjoint_insert_left,disjoint_insert_right,mem_insert]
  exact ⟨not_or.mpr ⟨hne,fun h => (mem_sdiff.mp ((in_layer.mp hw).1 h)).2 hx⟩,
    fun h => (mem_sdiff.mp ((in_layer.mp hv).1 h)).2 hz,hd⟩

theorem thin_transport {M Y V : Finset ℕ} {s x z : ℕ} {P : Finset ℕ → Prop}
    (hs : 1 ≤ s) (hm : 2*s+1 ≤ M.card) (hy : Y ⊆ M)
    (h2 : 2 ≤ Y.card) (hsy : s ≤ Y.card)
    (hP : ∀ C D, mixedPart M Y s C → mixedPart M Y s D → Disjoint C D → P C → P D)
    (hx : x ∈ Y) (hz : z ∈ Y) (hv : V ∈ layer (M \ Y) (s-1))
    (hp : P (insert x V)) : P (insert z V) := by
  by_cases he : x = z
  · rwa [← he]
  have hxv := thin_part hs hy h2 hx hv
  have hzv := thin_part hs hy h2 hz hv
  obtain ⟨hvu,hvc⟩ := in_layer.mp hv
  by_cases h3 : 2 < Y.card
  · obtain ⟨y,hy',hne⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x,z} : Finset ℕ).card < Y.card by rw [card_pair he];exact h3)
    simp only [mem_insert,mem_singleton,not_or] at hne
    have hyn : y ∉ V := fun h => (mem_sdiff.mp (hvu h)).2 hy'
    have h1 : y ∉ insert x V := by simp [hne.1,hyn]
    have h2' : y ∉ insert z V := by simp [hne.2,hyn]
    have hul : (insert x V ∪ insert z V).card ≤ s+1 := by
      rw [show insert x V ∪ insert z V = insert x (insert z V) by
        ext t;simp only [mem_union,mem_insert];tauto]
      have h := card_insert_le x (insert z V)
      rw [(in_layer.mp hzv.1).2] at h
      exact h
    obtain ⟨T,ht,h1t,h2t⟩ := part_bridge hs hm (hy hy') hy' hx (mem_insert_self _ _) h1 h2' hul
    exact hP T _ ht hzv h2t.symm (hP _ T hxv ht h1t hp)
  have ho := card_sdiff_of_subset hy
  have hh := card_sdiff_of_subset hvu
  obtain ⟨W,hw,hwc⟩ := exists_subset_card_eq (show s-1 ≤ ((M \ Y) \ V).card by omega)
  obtain ⟨hw',hwv⟩ := subset_sdiff.mp hw
  have hwo := in_layer.mpr ⟨hw',hwc⟩
  have huw := card_sdiff_of_subset (union_subset hvu hw')
  have huc := card_union_of_disjoint hwv.symm
  obtain ⟨U,hu,huc'⟩ := exists_subset_card_eq (show s-1 ≤ ((M \ Y) \ (V ∪ W)).card by omega)
  obtain ⟨hu',huw'⟩ := subset_sdiff.mp hu
  obtain ⟨huv,huw''⟩ := disjoint_union_right.mp huw'
  have huo := in_layer.mpr ⟨hu',huc'⟩
  have hzw := thin_part hs hy h2 hz hwo
  have hxu := thin_part hs hy h2 hx huo
  have hp' := hP _ _ hxv hzw (thin_disjoint hx hz he hv hwo hwv.symm) hp
  have hp'' := hP _ _ hzw hxu (thin_disjoint hz hx (Ne.symm he) hwo huo huw''.symm) hp'
  exact hP _ _ hxu hzv (thin_disjoint hx hz he huo hv huv) hp''

theorem mixed_linked {M Y : Finset ℕ} {s : ℕ} (hs : 1 ≤ s) (hm : 2*s+1 ≤ M.card)
    (hy : Y ⊆ M) (hsy : s ≤ Y.card) (hys : Y.card ≤ s+1) :
    linkedParts (mixedPart M Y s) := by
  intro P hP A B ha hb hp
  obtain ⟨x,hxa,hx⟩ := not_disjoint_iff.mp ha.2.1
  obtain ⟨y,hyA⟩ := sdiff_nonempty.mpr ha.2.2
  obtain ⟨hyy,hya⟩ := mem_sdiff.mp hyA
  obtain ⟨z,hzb,hz⟩ := not_disjoint_iff.mp hb.2.1
  obtain ⟨w,hwB⟩ := sdiff_nonempty.mpr hb.2.2
  obtain ⟨hww,hwb⟩ := mem_sdiff.mp hwB
  have h2 : 2 ≤ Y.card := by
    by_contra! h
    have e := card_le_one_iff.mp (show Y.card ≤ 1 by omega) hx hyy
    exact hya (e ▸ hxa)
  have ho := card_sdiff_of_subset hy
  obtain ⟨V,hv,hvc⟩ := exists_subset_card_eq (show s-1 ≤ (M \ Y).card by omega)
  have hl := in_layer.mpr ⟨hv,hvc⟩
  have hy' : y ∉ insert x V := by
    rw [mem_insert]
    exact not_or.mpr ⟨fun e => hya (e ▸ hxa),fun h => (mem_sdiff.mp (hv h)).2 hyy⟩
  have hw' : w ∉ insert z V := by
    rw [mem_insert]
    exact not_or.mpr ⟨fun e => hwb (e ▸ hzb),fun h => (mem_sdiff.mp (hv h)).2 hww⟩
  have hp' := mixed_transfer hs hm hy hP ha.1 (thin_part hs hy h2 hx hl).1 hx hxa
    (mem_insert_self _ _) hyy hya hy' hp
  have hp'' := thin_transport hs hm hy h2 hsy hP hx hz hl hp'
  exact mixed_transfer hs hm hy hP (thin_part hs hy h2 hz hl).1 hb.1 hz
    (mem_insert_self _ _) hzb hww hw' hwb hp''

theorem inserted_inter_count {i : ℕ} {A X : Finset ℕ} (ha : i ∉ A) :
    (insert i A ∩ X).card = (A ∩ X).card + (if i ∈ X then 1 else 0) := by
  by_cases h : i ∈ X
  · rw [insert_inter_of_mem h,card_insert_of_notMem (notMem_mono inter_subset_left ha),
      ite_eq_left h]
  rw [insert_inter_of_notMem h,ite_eq_right h,add_zero]

theorem mixed_two {A X : Finset ℕ} {j : ℕ} (hc : X.card = 3) (hj : j ∈ X) (hja : j ∉ A) :
    (¬ Disjoint A (X.erase j) ∧ ¬ X.erase j ⊆ A) ↔ (A ∩ X).card = 1 := by
  have h : A ∩ X.erase j = A ∩ X := by
    rw [inter_erase,erase_eq_of_notMem (notMem_mono inter_subset_left hja)]
  have he : X.erase j ⊆ A ↔ (X.erase j).card ≤ (A ∩ X.erase j).card := by
    constructor
    · intro h'
      rw [inter_eq_right.mpr h']
    exact fun h' => inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right h')
  rw [not_disjoint_iff_nonempty_inter,← card_pos,he,h,card_erase_of_mem hj,hc]
  omega

theorem activeK {n i j : ℕ} {X A : Finset ℕ} (hi : i ∈ initialN n) (hj : j ∈ initialN n)
    (hx : X ∈ layer (initialN n) 3) :
    activePart n 3 i j (triangle n X) A ↔
      (j ∈ X ∧ i ∉ X) ∧ mixedPart (dropPair (initialN n) i j) (X.erase j) 2 A := by
  by_cases ha : A ∈ layer (dropPair (initialN n) i j) 2
  · obtain ⟨ha',hai,haj⟩ := mem_face.mp ha
    have hjl := add_to_layer (r := 3) (by decide) ha' haj hj
    have hil := add_to_layer (r := 3) (by decide) ha' hai hi
    simp only [activePart,mixedPart,show 3-1 = (2 : ℕ) by decide,ha,mem_triangle,hjl,hil,
      true_and,inserted_inter_count haj,inserted_inter_count hai]
    by_cases hjx : j ∈ X
    · rw [mixed_two (in_layer.mp hx).2 hjx haj,ite_eq_left hjx]
      by_cases hix : i ∈ X <;> simp [hix,hjx]
      all_goals simp only [← card_pos,← card_eq_zero]; omega
    rw [ite_eq_right hjx]
    by_cases hix : i ∈ X <;> simp [hix,hjx]
    all_goals try rw [← card_eq_zero]
    all_goals omega
  simp only [activePart,mixedPart,show 3-1 = (2 : ℕ) by decide,ha,false_and,and_false]

theorem linkedK {n i j : ℕ} {X : Finset ℕ} (hn : 2*3 < n)
    (hi : i ∈ initialN n) (hj : j ∈ initialN n) (hx : X ∈ layer (initialN n) 3) :
    linkedParts (activePart n 3 i j (triangle n X)) := by
  by_cases hp : j ∈ X ∧ i ∉ X
  · apply parts_congr (L' := mixedPart (dropPair (initialN n) i j) (X.erase j) 2)
    · exact fun A => (activeK hi hj hx).trans (and_iff_right hp)
    have h' : X.erase j ∈ layer (dropPair (initialN n) i j) 2 :=
      mem_face.mpr ⟨remove_from_layer hx hp.1,notMem_mono (erase_subset _ _) hp.2,notMem_erase _ _⟩
    obtain ⟨h1,h2⟩ := in_layer.mp h'
    exact mixed_linked (by decide) (dropPair_large n 3 i j hn (by decide)) h1 h2.ge (by omega)
  intro P _ A _ ha
  exact (hp ((activeK hi hj hx).mp ha).1).elim

theorem self_move (i : ℕ) (F : Finset (Finset ℕ)) : moveF i i F = F := by
  symm
  apply eq_of_subset_of_card_le _ (moveF_card _ _ _).le
  exact fun _ ha => keep_move ha fun h => h.2 h.1

def reading_15 : Prop :=
  ∀ n : ℕ, 2*3 < n → ∀ i ∈ initialN n, ∀ j ∈ initialN n, ∀ F : Finset (Finset ℕ),
    uniformFam n 3 F → meetsFam F → ofTypeK n (moveF i j F) → ofTypeK n F

theorem prove_reading_15 : reading_15 := by
  intro n hn i hi j hj F hu hm hg
  by_cases he : i = j
  · subst j;rwa [self_move] at hg
  have hl : linkedParts (activePart n 3 i j (moveF i j F)) := by
    obtain ⟨X,hx,h⟩ := hg
    rw [h];exact linkedK hn hi hj hx
  rcases pre_linked he hj hu hm rfl hl with h|h
  · exact h.symm ▸ hg
  exact h.symm ▸ swap_typeK hi hj hg

theorem activeH_center {n r i j : ℕ} {A X : Finset ℕ} (hr : 2 ≤ r)
    (hi : i ∈ initialN n) (hj : j ∈ initialN n) (hne : i ≠ j)
    (hx : X ∈ layer (initialN n) r) (hjx : j ∉ X) :
    activePart n r i j (hilton n r j X) A ↔
      mixedPart (dropPair (initialN n) i j) (X.erase i) (r-1) A := by
  by_cases ha : A ∈ layer (dropPair (initialN n) i j) (r-1)
  · obtain ⟨ha',hai,haj⟩ := mem_face.mp ha
    have hjl := add_to_layer (r := r) (by omega) ha' haj hj
    have hil := add_to_layer (r := r) (by omega) ha' hai hi
    have h0 : insert j A ≠ X := fun h => hjx (h ▸ mem_insert_self _ _)
    have h1 : insert i A = X ↔ X.erase i ⊆ A := by
      constructor
      · intro h
        rw [← h,erase_insert hai]
      intro h
      symm
      apply eq_of_subset_of_card_le _ (by rw [(in_layer.mp hil).2,(in_layer.mp hx).2])
      intro t ht
      by_cases he : t = i
      · exact mem_insert.mpr (.inl he)
      exact mem_insert_of_mem (h (mem_erase.mpr ⟨he,ht⟩))
    have h2 : Disjoint A (X.erase i) ↔ Disjoint A X := by
      rw [disjoint_iff_inter_eq_empty,disjoint_iff_inter_eq_empty,inter_erase,
        erase_eq_of_notMem (notMem_mono inter_subset_left hai)]
    simp [activePart,mixedPart,ha,mem_hilton,hjl,h0,h1,Ne.symm hne,haj,
      disjoint_insert_left,hjx,h2]
  simp only [activePart,mixedPart,ha,false_and]

theorem linkedH_center {n r i j : ℕ} {X : Finset ℕ} (hr : 2 ≤ r) (hn : 2*r < n)
    (hi : i ∈ initialN n) (hj : j ∈ initialN n) (hne : i ≠ j)
    (hx : X ∈ layer (initialN n) r) (hjx : j ∉ X) :
    linkedParts (activePart n r i j (hilton n r j X)) := by
  apply parts_congr (fun _ => activeH_center hr hi hj hne hx hjx)
  have hs : X.erase i ⊆ dropPair (initialN n) i j :=
    subset_erase.mpr ⟨subset_erase.mpr ⟨(erase_subset _ _).trans (in_layer.mp hx).1,
      notMem_erase _ _⟩,notMem_mono (erase_subset _ _) hjx⟩
  apply mixed_linked (by omega) (dropPair_large n r i j hn (by omega)) hs
  · by_cases h : i ∈ X
    · rw [card_erase_of_mem h,(in_layer.mp hx).2]
    rw [erase_eq_of_notMem h,(in_layer.mp hx).2];omega
  have hl := card_le_card (erase_subset i X)
  rw [(in_layer.mp hx).2] at hl
  omega

theorem activeH_other {n r i j z : ℕ} {A X : Finset ℕ} (hr : 2 ≤ r)
    (hi : i ∈ initialN n) (hjz : j ≠ z)
    (_hx : X ∈ layer (initialN n) r) (hzx : z ∉ X)
    (ha : activePart n r i j (hilton n r z X) A) :
    i ≠ z ∧ i ∉ X ∧ j ∈ X ∧ (A = X.erase j ∨ Disjoint A X) := by
  obtain ⟨ha',hai,haj⟩ := mem_face.mp ha.1
  have hil := add_to_layer (r := r) (by omega) ha' hai hi
  have hno : z ∈ insert i A → ¬Disjoint (insert i A) X → False :=
    fun hz hd => ha.2.2 (mem_hilton.mpr (.inr ⟨hil,hz,hd⟩))
  rcases mem_hilton.mp ha.2.1 with he|⟨_,hz,hd⟩
  · have hc := (in_layer.mp ha').2
    obtain ⟨x,hxa⟩ := card_pos.mp (show 0 < A.card by omega)
    have hix : i ∉ X := by
      rw [← he,mem_insert]
      rintro (h|h)
      · exact ha.2.2 (mem_hilton.mpr (.inl (by rwa [h])))
      exact hai h
    have hne : i ≠ z := by
      rintro rfl
      apply hno (mem_insert_self _ _)
      exact not_disjoint_iff.mpr ⟨x,mem_insert_of_mem hxa,by rw [← he];exact mem_insert_of_mem hxa⟩
    exact ⟨hne,hix,by rw [← he];simp,Or.inl (by rw [← he,erase_insert haj])⟩
  have hza := (mem_insert.mp hz).resolve_left (Ne.symm hjz)
  have hdi : Disjoint (insert i A) X := by
    by_contra h
    exact hno (mem_insert_of_mem hza) h
  obtain ⟨hix,hdA⟩ := disjoint_insert_left.mp hdi
  exact ⟨fun e => hai (e ▸ hza),hix,by_contra fun h => hd (disjoint_insert_left.mpr ⟨h,hdA⟩),
    Or.inr hdA⟩

theorem pivot_active {n r i j z : ℕ} {X : Finset ℕ} (hne : i ≠ z) (hix : i ∉ X)
    (hjx : j ∈ X) (hx : X ∈ layer (initialN n) r) (hzx : z ∉ X) :
    activePart n r i j (hilton n r z X) (X.erase j) := by
  refine ⟨mem_face.mpr ⟨remove_from_layer hx hjx,notMem_mono (erase_subset _ _) hix,
    notMem_erase _ _⟩,mem_hilton.mpr (.inl (insert_erase hjx)),?_⟩
  intro h
  rcases mem_hilton.mp h with he|⟨_,hz,_⟩
  · exact hix (he ▸ mem_insert_self _ _)
  exact hzx (mem_erase.mp ((mem_insert.mp hz).resolve_left (Ne.symm hne))).2

theorem linkedH {n r i j z : ℕ} {X : Finset ℕ} (hr : 2 ≤ r) (hn : 2*r < n)
    (hi : i ∈ initialN n) (hj : j ∈ initialN n) (hne : i ≠ j)
    (hx : X ∈ layer (initialN n) r) (hzx : z ∉ X) :
    linkedParts (activePart n r i j (hilton n r z X)) := by
  by_cases he : j = z
  · subst z;exact linkedH_center hr hn hi hj hne hx hzx
  intro P hP A B ha hb hpa
  obtain ⟨hiz,hix,hjx,ha'⟩ := activeH_other hr hi he hx hzx ha
  have hx' := pivot_active hiz hix hjx hx hzx
  have hp : P (X.erase j) := by
    rcases ha' with rfl|hd
    · exact hpa
    exact hP _ _ ha hx' (disjoint_of_subset_right (erase_subset _ _) hd) hpa
  rcases (activeH_other hr hi he hx hzx hb).2.2.2 with rfl|hd
  · exact hp
  exact hP _ _ hx' hb (disjoint_of_subset_right (erase_subset _ _) hd).symm hp

def reading_16 : Prop :=
  ∀ n r : ℕ, 2 ≤ r → 2*r < n → ∀ i ∈ initialN n, ∀ j ∈ initialN n, ∀ F : Finset (Finset ℕ),
    uniformFam n r F → meetsFam F → ofTypeH n r (moveF i j F) → ofTypeH n r F

theorem prove_reading_16 : reading_16 := by
  intro n r hr hn i hi j hj F hu hm hg
  by_cases he : i = j
  · subst j;rwa [self_move] at hg
  have hl : linkedParts (activePart n r i j (moveF i j F)) := by
    obtain ⟨z,hz,X,hx,hzx,h⟩ := hg
    rw [h];exact linkedH hr hn hi hj he hx hzx
  rcases pre_linked he hj hu hm rfl hl with h|h
  · exact h.symm ▸ hg
  exact h.symm ▸ swap_typeH hi hj hg

def extremeFam (n r : ℕ) (F : Finset (Finset ℕ)) := ofTypeH n r F ∨ (r = 3 ∧ ofTypeK n F)

def embedsFamily (F G : Finset (Finset ℕ)) :=
  ∃ f : Finset ℕ → Finset ℕ, Set.InjOn f ↑F ∧ F.image f ⊆ G

theorem embeds_subset {F G : Finset (Finset ℕ)} (h : F ⊆ G) : embedsFamily F G :=
  ⟨id,Set.injOn_id _,by rwa [image_id]⟩

theorem embeds_trans {F G H : Finset (Finset ℕ)} (hf : embedsFamily F G) (hg : embedsFamily G H) :
    embedsFamily F H := by
  obtain ⟨f,hf,hf'⟩ := hf
  obtain ⟨g,hg,hg'⟩ := hg
  exact ⟨g ∘ f,hg.comp hf (fun _ ha => hf' (mem_image_of_mem f ha)),
    by rw [← image_image];exact (image_mono g hf').trans hg'⟩

theorem path_embeds {b n : ℕ} {F G : Finset (Finset ℕ)} (hp : movePath b n F G) :
    embedsFamily F G := by
  induction hp with
  | refl => exact embeds_subset (subset_refl _)
  | tail h he ih =>
    obtain ⟨i,j,_,_,_,rfl⟩ := he
    exact embeds_trans ih ⟨_,pick_inj i j _,by rw [move_image]⟩

theorem extreme_card {n r : ℕ} {F : Finset (Finset ℕ)} (hr : 2 ≤ r) (hn : 2*r < n)
    (h : extremeFam n r F) : F.card = hmNumber n r := by
  rcases h with h|⟨rfl,h⟩
  · exact hilton_card (by omega) h
  exact tri_card hn h

theorem step_extreme {n r i j : ℕ} {F : Finset (Finset ℕ)} (hr : 2 ≤ r) (hn : 2*r < n)
    (hi : i ∈ initialN n) (hj : j ∈ initialN n) (hu : uniformFam n r F) (hm : meetsFam F)
    (hg : extremeFam n r (moveF i j F)) : extremeFam n r F := by
  rcases hg with h|⟨rfl,h⟩
  · exact .inl (prove_reading_16 n r hr hn i hi j hj F hu hm h)
  exact .inr ⟨rfl,prove_reading_15 n hn i hi j hj F hu hm h⟩

theorem path_extreme {b n r : ℕ} {F G : Finset (Finset ℕ)} (hr : 2 ≤ r) (hn : 2*r < n)
    (hb : 1 ≤ b) (hp : movePath b n F G) (hu : uniformFam n r F) (hm : meetsFam F)
    (hg : extremeFam n r G) : extremeFam n r F := by
  induction hp with
  | refl => exact hg
  | tail h he ih =>
    obtain ⟨i,j,h0,h1,h2,rfl⟩ := he
    exact ih (step_extreme hr hn (in_initial.mpr ⟨by omega,h2⟩)
      (in_initial.mpr ⟨by omega,h1.le.trans h2⟩) (movePath_uniform h hb hu)
      (movePath_meets h hm) hg)

def hmResult (n r : ℕ) (F : Finset (Finset ℕ)) :=
  embedsFamily F (modelH n r) ∧ F.card ≤ hmNumber n r ∧ (F.card = hmNumber n r → extremeFam n r F)

theorem hm_shifted {n r : ℕ} {F : Finset (Finset ℕ)} (hr : 2 ≤ r) (hn : 2*r < n)
    (hu : uniformFam n r F) (hs : shiftedF n F) (hm : meetsFam F) (hc : ¬hasCenter n F) :
    hmResult n r F := by
  obtain ⟨_,_,hi,hi',hl,he⟩ := prove_reading_13 n r hr hn F hu hs hm hc
  refine ⟨⟨_,hi,hi'⟩,hl,fun h => ?_⟩
  rcases prove_claim_14 n r hr hn F hu hs hm (he.mp h) with rfl|⟨rfl,rfl⟩
  · exact .inl (modelH_type (by omega))
  exact .inr ⟨rfl,modelK_type (by omega)⟩

theorem hm_path {b n r : ℕ} {F G : Finset (Finset ℕ)} (hr : 2 ≤ r) (hn : 2*r < n)
    (hb : 1 ≤ b) (hp : movePath b n F G) (hu : uniformFam n r F) (hm : meetsFam F)
    (hg : hmResult n r G) : hmResult n r F := by
  have hc := movePath_card hp
  exact ⟨embeds_trans (path_embeds hp) hg.1,hc.ge.trans hg.2.1,fun e =>
    path_extreme hr hn hb hp hu hm (hg.2.2 (hc.trans e))⟩

theorem hm_swap {n r i j : ℕ} {F : Finset (Finset ℕ)} (hi : i ∈ initialN n)
    (hj : j ∈ initialN n) (h : hmResult n r (swapF i j F)) : hmResult n r F := by
  have hc := swapF_card i j F
  refine ⟨embeds_trans ⟨_,(swapS_twice i j).injective.injOn,subset_refl _⟩ h.1,
    hc.ge.trans h.2.1,fun e => ?_⟩
  rcases h.2.2 (hc.trans e) with h'|⟨hr,h'⟩
  · left
    simpa only [swapF_twice] using swap_typeH hi hj h'
  right
  exact ⟨hr,by simpa only [swapF_twice] using swap_typeK hi hj h'⟩

theorem hm_subset {n r : ℕ} {F G : Finset (Finset ℕ)} (h : F ⊆ G) (hg : hmResult n r G) :
    hmResult n r F := by
  refine ⟨embeds_trans (embeds_subset h) hg.1,(card_le_card h).trans hg.2.1,fun e => ?_⟩
  have he := eq_of_subset_of_card_le h (hg.2.1.trans e.ge)
  subst G
  exact hg.2.2 e

theorem hm_core {n r : ℕ} {F : Finset (Finset ℕ)} (hr : 2 ≤ r) (hn : 2*r < n)
    (hu : uniformFam n r F) (hm : meetsFam F) (hc : coreFam r ⊆ F) : hmResult n r F := by
  obtain ⟨G,hp,hs,hu',hm',_⟩ := shift_finish_all hu hm
  exact hm_path hr hn le_rfl hp hu hm
    (hm_shifted hr hn hu' hs hm' (core_nocenter (core_preserved hp hc)))

def coverBy (i j : ℕ) (F : Finset (Finset ℕ)) := ∀ A ∈ F, i ∈ A ∨ j ∈ A
def pairFam (n r : ℕ) := (layer (initialN n) r).filter fun A => 1 ∈ A ∧ 2 ∈ A

theorem pick_low {b i j x : ℕ} (h0 : b ≤ j) (h1 : j < i) (hx : x < b)
    (F : Finset (Finset ℕ)) (A : Finset ℕ) : x ∈ pickMove i j F A ↔ x ∈ A := by
  rw [pickMove]
  split
  · rfl
  rw [move_formula]
  split
  · simp [show x ≠ j by omega,show x ≠ i by omega]
  rfl

theorem path_low {b n : ℕ} {F G : Finset (Finset ℕ)} (hp : movePath b n F G) :
    (∀ A ∈ F, ∃ B ∈ G, ∀ x < b, x ∈ B ↔ x ∈ A) ∧
    (∀ B ∈ G, ∃ A ∈ F, ∀ x < b, x ∈ B ↔ x ∈ A) := by
  induction hp with
  | refl => exact ⟨fun A h => ⟨A,h,fun _ _ => .rfl⟩,fun A h => ⟨A,h,fun _ _ => .rfl⟩⟩
  | tail h he ih =>
    obtain ⟨i,j,h0,h1,_,rfl⟩ := he
    rw [move_image]
    constructor
    · intro A ha
      obtain ⟨B,hb,he⟩ := ih.1 A ha
      exact ⟨_,mem_image_of_mem (pickMove i j _) hb,fun x hx =>
        (pick_low h0 h1 hx _ _).trans (he x hx)⟩
    intro C hc
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hc
    obtain ⟨A,ha,he⟩ := ih.2 B hb
    exact ⟨A,ha,fun x hx => (pick_low h0 h1 hx _ _).trans (he x hx)⟩

theorem pair_meet {n r : ℕ} {G : Finset (Finset ℕ)} (hm : meetsFam G)
    (hc : coverBy 1 2 G) : meetsFam (G ∪ pairFam n r) := by
  have h : ∀ A ∈ G, ∀ B ∈ pairFam n r, ¬Disjoint A B := by
    intro A ha B hb
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hb
    exact not_disjoint_iff.mpr ((hc A ha).elim (fun h => ⟨1,h,h1⟩) fun h => ⟨2,h,h2⟩)
  intro A ha B hb
  rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
  · exact hm ha hb
  · exact h A ha B hb
  · exact fun e => h B hb A ha e.symm
  exact not_disjoint_iff.mpr ⟨1,(mem_filter.mp ha).2.1,(mem_filter.mp hb).2.1⟩

theorem missing_small {n r : ℕ} {G : Finset (Finset ℕ)} (hr : 2 ≤ r) (hn : 2*r < n)
    (hu : uniformFam n r G) (hs : shiftedFrom 3 n G) (hc : coverBy 1 2 G)
    (hmiss : ∀ x ∈ initialN 2, ∃ A ∈ G, x ∉ A) :
    coreFam r ⊆ G ∪ pairFam n r := by
  intro B hb
  have hbu : B ∈ layer (initialN n) r := core_uniform (by omega) hb
  by_cases h : 1 ∈ B ∧ 2 ∈ B
  · exact mem_union_right _ (mem_filter.mpr ⟨hbu,h⟩)
  obtain ⟨x,hx,hxb⟩ : ∃ x ∈ initialN 2, x ∉ B := by
    by_cases h1 : 1 ∈ B
    · exact ⟨2,in_initial.mpr (by decide),fun h2 => h ⟨h1,h2⟩⟩
    exact ⟨1,in_initial.mpr (by decide),h1⟩
  obtain ⟨A,ha,hxa⟩ := hmiss x hx
  have hb' : B = (initialN (r+1)).erase x := by
    obtain ⟨hbs,hbc⟩ := in_layer.mp hb
    exact eq_of_subset_of_card_le (subset_erase.mpr ⟨hbs,hxb⟩)
      (by rw [card_erase_of_mem (initial_mono (by omega : 2 ≤ r+1) hx),initial_card,hbc];omega)
  apply mem_union_left
  apply shift_down hs hu ha hbu
  intro i hi j hj
  obtain ⟨hia,hib⟩ := mem_sdiff.mp hi
  obtain ⟨hjb,hja⟩ := mem_sdiff.mp hj
  have hi' := in_initial.mp ((in_layer.mp (hu ha)).1 hia)
  have hj' := in_initial.mp ((in_layer.mp hb).1 hjb)
  have hxi : i ≠ x := by rintro rfl;exact hxa hia
  have hxj : j ≠ x := by rintro rfl;exact hxb hjb
  rw [hb',mem_erase,in_initial] at hib
  have hx' := in_initial.mp hx
  rcases hc A ha with h1|h2
  · have hx1 : x ≠ 1 := by rintro rfl;exact hxa h1
    have hj1 : j ≠ 1 := by rintro rfl;exact hja h1
    omega
  have hx2 : x ≠ 2 := by rintro rfl;exact hxa h2
  have hj2 : j ≠ 2 := by rintro rfl;exact hja h2
  omega

theorem pair_completion {n r : ℕ} {F G : Finset (Finset ℕ)} (hr : 2 ≤ r) (hn : 2*r < n)
    (hu : uniformFam n r F) (hm : meetsFam F) (hc : ¬hasCenter n F)
    (hp : coverBy 1 2 F) (ht : movePath 3 n F G) (hs : shiftedFrom 3 n G) :
    uniformFam n r (G ∪ pairFam n r) ∧ meetsFam (G ∪ pairFam n r) ∧
    coreFam r ⊆ G ∪ pairFam n r := by
  have hgu := movePath_uniform ht (by decide) hu
  have hgp : coverBy 1 2 G := by
    intro B hb
    obtain ⟨A,ha,he⟩ := (path_low ht).2 B hb
    rw [he 1 (by decide),he 2 (by decide)]
    exact hp _ ha
  refine ⟨union_subset hgu (filter_subset _ _),pair_meet (movePath_meets ht hm) hgp,
    missing_small hr hn hgu hs hgp ?_⟩
  intro x hx
  by_contra! h
  refine hc ⟨x,initial_mono (by omega : 2 ≤ n) hx,fun A ha => ?_⟩
  obtain ⟨B,hb,he⟩ := (path_low ht).1 A ha
  exact (he x (by have := in_initial.mp hx;omega)).mp (h B hb)

theorem hm_pair {n r : ℕ} {F : Finset (Finset ℕ)} (hr : 2 ≤ r) (hn : 2*r < n)
    (hu : uniformFam n r F) (hm : meetsFam F) (hc : ¬hasCenter n F) (hp : coverBy 1 2 F) :
    hmResult n r F := by
  obtain ⟨G,ht,hs⟩ := shift_finish 3 n F
  obtain ⟨hu',hm',hc'⟩ := pair_completion hr hn hu hm hc hp ht hs
  exact hm_path hr hn (by decide) ht hu hm
    (hm_subset subset_union_left (hm_core hr hn hu' hm' hc'))

theorem swap_cover {i j x y : ℕ} {F : Finset (Finset ℕ)} (hp : coverBy x y F) :
    coverBy (Equiv.swap i j x) (Equiv.swap i j y) (swapF i j F) := by
  intro A ha
  simpa only [in_swapS] using hp _ (in_swapF.mp ha)

theorem hm_cover {n r i j : ℕ} {F : Finset (Finset ℕ)} (hr : 2 ≤ r) (hn : 2*r < n)
    (hi : i ∈ initialN n) (hj : j ∈ initialN n) (hne : i ≠ j)
    (hu : uniformFam n r F) (hm : meetsFam F) (hc : ¬hasCenter n F) (hp : coverBy j i F) :
    hmResult n r F := by
  have h1 : 1 ∈ initialN n := in_initial.mpr (by omega)
  have h2 : 2 ∈ initialN n := in_initial.mpr (by omega)
  have hk := (swap_initial hj h1).mpr hi
  have h0 : 1 ≠ Equiv.swap j 1 i := by
    intro he
    exact hne (by simpa using (Equiv.swap_apply_eq_iff.mp he.symm))
  apply hm_swap hj h1
  apply hm_swap hk h2
  apply hm_pair hr hn (swap_uniform hk h2 (swap_uniform hj h1 hu))
    (swap_meets (swap_meets hm)) (swap_nocenter hk h2 (swap_nocenter hj h1 hc))
  have hp' := swap_cover (i := Equiv.swap j 1 i) (j := 2) (swap_cover (i := j) (j := 1) hp)
  rwa [Equiv.swap_apply_left,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne h0 (by decide)] at hp'

theorem center_after {n i j : ℕ} {F : Finset (Finset ℕ)} (hc : ¬hasCenter n F)
    (he : hasCenter n (moveF i j F)) :
    (∀ A ∈ moveF i j F, j ∈ A) ∧ coverBy j i F := by
  obtain ⟨x,hx,h⟩ := he
  have hxj : x = j := by
    by_contra h'
    apply hc
    refine ⟨x,hx,fun A ha => ?_⟩
    have hh := h _ (moved_in ha i j)
    rw [move_formula] at hh
    split at hh
    · exact (mem_erase.mp ((mem_insert.mp hh).resolve_left h')).2
    exact hh
  subst x
  refine ⟨h,fun A ha => ?_⟩
  by_cases hi : i ∈ A
  · exact .inr hi
  exact .inl (h _ (keep_move ha fun he => hi he.1))

theorem hm_all {n r : ℕ} {F : Finset (Finset ℕ)} (hr : 2 ≤ r) (hn : 2*r < n)
    (hu : uniformFam n r F) (hm : meetsFam F) (hc : ¬hasCenter n F) : hmResult n r F := by
  induction h : shiftWeight F using Nat.strong_induction_on generalizing F with
  | ind k ih =>
    by_cases hs : shiftedF n F
    · exact hm_shifted hr hn hu hs hm hc
    unfold shiftedF shiftedFrom at hs
    push Not at hs
    obtain ⟨i,j,hj,hij,hi,he⟩ := hs
    have hi' : i ∈ initialN n := in_initial.mpr (by omega)
    have hj' : j ∈ initialN n := in_initial.mpr (by omega)
    by_cases hg : hasCenter n (moveF i j F)
    · exact hm_cover hr hn hi' hj' (by omega) hu hm hc (center_after hc hg).2
    have hp : movePath 1 n F (moveF i j F) := .single ⟨i,j,hj,hij,hi,rfl⟩
    exact hm_path hr hn le_rfl hp hu hm (ih _ (h ▸ shift_decrease hij he)
      (moveF_uniform hj' hu) (meet_move hm i j) hg rfl)

def claim_17 : Prop :=
  ∀ n r : ℕ, 2 ≤ r → 2*r < n → ∀ F : Finset (Finset ℕ),
    uniformFam n r F → meetsFam F → ¬hasCenter n F →
    F.card ≤ hmNumber n r ∧
    (F.card = hmNumber n r ↔ ofTypeH n r F ∨ (r = 3 ∧ ofTypeK n F))

theorem prove_claim_17 : claim_17 := by
  intro n r hr hn F hu hm hc
  obtain ⟨_,h,h'⟩ := hm_all hr hn hu hm hc
  exact ⟨h,h',extreme_card hr hn⟩

def claim_18 : Prop :=
  ∀ n r : ℕ, 1 ≤ r → 2*r ≤ n → ∀ F : Finset (Finset ℕ), uniformFam n r F → meetsFam F →
    embedsFamily F (fullStar n r 1) ∧
    (2 ≤ r → 2*r < n → ¬hasCenter n F → embedsFamily F (modelH n r))

theorem prove_claim_18 : claim_18 := by
  intro n r _ hn F hu hm
  obtain ⟨G,hp,hs,hu',hm',_⟩ := shift_finish_all hu hm
  exact ⟨embeds_trans (path_embeds hp)
    ⟨_,starMap_injective hu' hs hm',(star_image_bound hn hu' hs hm').1⟩,
    fun hr hn' hc => (hm_all hr hn' hu hm hc).1⟩

def favors (i j : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, i ∈ A → j ∉ A → swapS i j A ∈ F

theorem favors_from_inactive {n r i j : ℕ} {F : Finset (Finset ℕ)} (hu : uniformFam n r F)
    (h : ∀ A, ¬activePart n r j i F A) : favors i j F := by
  intro A ha hi hj
  rw [swap_one hi hj]
  by_contra he
  exact h _ ⟨mem_face.mpr ⟨remove_from_layer (hu ha) hi,notMem_mono (erase_subset _ _) hj,
    notMem_erase _ _⟩,by rwa [insert_erase hi],he⟩

theorem favors_keeps {i j : ℕ} {F : Finset (Finset ℕ)} (h : favors i j F) : moveF i j F = F := by
  symm
  apply eq_of_subset_of_card_le _ (moveF_card _ _ _).le
  intro A ha
  refine in_move.mpr (.inl ⟨ha,?_⟩)
  rw [move_formula]
  split
  · rename_i hi
    rw [← swap_one hi.1 hi.2]
    exact h _ ha hi.1 hi.2
  exact ha

theorem favors_swaps {i j : ℕ} {F : Finset (Finset ℕ)} (h : favors j i F) :
    moveF i j F = swapF i j F := by
  symm
  apply eq_of_subset_of_card_le _ (by rw [moveF_card,swapF_card])
  rw [swapF,image_subset_iff]
  intro A ha
  by_cases hi : i ∈ A
  · by_cases hj : j ∈ A
    · rw [swap_fixed (iff_of_true hi hj)]
      exact keep_move ha fun h => h.2 hj
    have he := moved_in ha i j
    rw [move_formula,ite_eq_left ⟨hi,hj⟩] at he
    rwa [swap_one hi hj]
  by_cases hj : j ∈ A
  · rw [swap_other hi hj]
    have hb := h _ ha hj hi
    rw [swap_one hj hi] at hb
    refine in_move.mpr (.inl ⟨hb,?_⟩)
    have hij : j ≠ i := fun e => hi (e ▸ hj)
    rw [move_formula,ite_eq_left ⟨mem_insert_self _ _,by simp [hij]⟩,
      erase_insert (notMem_mono (erase_subset _ _) hi),insert_erase hj]
    exact ha
  rw [swap_fixed (iff_of_false hi hj)]
  exact keep_move ha fun h => hi h.1

def scoreK (X : Finset ℕ) (i : ℕ) := if i ∈ X then 1 else 0
def scoreH (z : ℕ) (X : Finset ℕ) (i : ℕ) := if i = z then 2 else scoreK X i

theorem favors_triangle {n i j : ℕ} {X : Finset ℕ}
    (hi : i ∈ initialN n) (hj : j ∈ initialN n) (hx : X ∈ layer (initialN n) 3)
    (hle : scoreK X i ≤ scoreK X j) : favors i j (triangle n X) := by
  apply favors_from_inactive (n := n) (r := 3) (fun _ h => (mem_triangle.mp h).1)
  intro A ha
  obtain ⟨hi',hj'⟩ := ((activeK hj hi hx).mp ha).1
  simp [scoreK,hi',hj'] at hle

theorem favors_hilton {n r i j z : ℕ} {X : Finset ℕ} (hr : 2 ≤ r)
    (_hi : i ∈ initialN n) (hj : j ∈ initialN n) (hz : z ∈ initialN n)
    (hx : X ∈ layer (initialN n) r) (hzx : z ∉ X)
    (hle : scoreH z X i ≤ scoreH z X j) : favors i j (hilton n r z X) := by
  have h : ofTypeH n r (hilton n r z X) := ⟨z,hz,X,hx,hzx,rfl⟩
  apply favors_from_inactive ((hm_or h).resolve_right (by omega)).1
  intro A ha
  by_cases hi : i = z
  · have hj' : j = z := by
      by_contra he
      simp only [scoreH,scoreK,hi,he,ite_true,ite_false] at hle
      split at hle <;> omega
    subst i;subst j;exact ha.2.2 ha.2.1
  obtain ⟨hj',hjx,hix,_⟩ := activeH_other hr hj hi hx hzx ha
  simp [scoreH,scoreK,hi,hj',hix,hjx] at hle

theorem move_triangle {n i j : ℕ} {X : Finset ℕ}
    (hi : i ∈ initialN n) (hj : j ∈ initialN n) (hx : X ∈ layer (initialN n) 3) :
    moveF i j (triangle n X) =
      if scoreK X i ≤ scoreK X j then triangle n X else triangle n (swapS i j X) := by
  split
  · exact favors_keeps (favors_triangle hi hj hx (by assumption))
  rename_i h
  rw [favors_swaps (favors_triangle hj hi hx (le_of_not_ge h)),swap_triangle hi hj]

theorem move_hilton {n r i j z : ℕ} {X : Finset ℕ} (hr : 2 ≤ r)
    (hi : i ∈ initialN n) (hj : j ∈ initialN n) (hz : z ∈ initialN n)
    (hx : X ∈ layer (initialN n) r) (hzx : z ∉ X) :
    moveF i j (hilton n r z X) = if scoreH z X i ≤ scoreH z X j then hilton n r z X
      else hilton n r (Equiv.swap i j z) (swapS i j X) := by
  split
  · exact favors_keeps (favors_hilton hr hi hj hz hx hzx (by assumption))
  rename_i h
  rw [favors_swaps (favors_hilton hr hj hi hz hx hzx (le_of_not_ge h)),swap_hilton hi hj]

theorem modelK_shifted {n : ℕ} (hn : 3 ≤ n) : shiftedF n (modelK n) := by
  intro i j h0 h1 h2
  apply favors_keeps
  apply favors_triangle (in_initial.mpr (by omega)) (in_initial.mpr (by omega))
    (in_layer.mpr ⟨initial_mono hn,initial_card 3⟩)
  simp only [scoreK,in_initial]
  split_ifs <;> omega

theorem modelH_shifted {n r : ℕ} (hr : 2 ≤ r) (hn : r+1 ≤ n) : shiftedF n (modelH n r) := by
  intro i j h0 h1 h2
  apply favors_keeps
  apply favors_hilton hr (in_initial.mpr (by omega)) (in_initial.mpr (by omega))
    (in_initial.mpr (by omega)) (c_layer hn) (c_no_one r)
  simp only [scoreH,scoreK,in_C]
  split_ifs <;> omega

theorem tri_core {n : ℕ} (hn : 4 ≤ n) : coreFam 3 ⊆ modelK n := by
  intro A ha
  obtain ⟨hu,hc⟩ := in_layer.mp ha
  have hh := card_le_card (union_subset hu (initial_mono (by decide : 3 ≤ 3+1)))
  have hh' := card_union_add_card_inter A (initialN 3)
  rw [initial_card] at hh hh'
  exact mem_triangle.mpr ⟨core_uniform hn ha,by omega⟩

theorem modelK_image {n : ℕ} (hn : 2*3 < n) : (modelK n).image (hmMap 3) = modelH n 3 := by
  have hu : uniformFam n 3 (modelK n) := fun _ h => (mem_triangle.mp h).1
  have hm : meetsFam (modelK n) := tri_meets (initial_card 3)
  have hc : specialC 3 ∈ modelK n := tri_core (by omega) (c_core _)
  exact (shifted_hm_bound (by decide) hn hu (modelK_shifted (by omega)) hm hc).2.mp
    (tri_card hn (modelK_type (by omega)))

theorem modelH_image (n r : ℕ) : (modelH n r).image (hmMap r) = modelH n r := by
  rw [show (modelH n r).image (hmMap r) = (modelH n r).image id from ?_,image_id]
  apply image_congr
  intro A ha
  rcases mem_hilton.mp ha with rfl|ha
  · simp [hmMap]
  simp [hmMap,starMap,ha.2.1]

theorem normalK {n : ℕ} {X : Finset ℕ} (hx : X ∈ layer (initialN n) 3)
    (hs : shiftedF n (triangle n X)) : triangle n X = modelK n := by
  induction h : (X \ initialN 3).card using Nat.strong_induction_on generalizing X with
  | ind k ih =>
    by_cases he : X = initialN 3
    · rw [he];rfl
    have hc := (in_layer.mp hx).2.trans (initial_card 3).symm
    obtain ⟨i,hi⟩ := eqsize_missing hc he
    obtain ⟨j,hj⟩ := eqsize_missing hc.symm (Ne.symm he)
    obtain ⟨hix,hi3⟩ := mem_sdiff.mp hi
    obtain ⟨hj3,hjx⟩ := mem_sdiff.mp hj
    have hi' := (in_layer.mp hx).1 hix
    have hi'' := in_initial.mp hi'
    rw [in_initial] at hi3 hj3
    have hj' : j ∈ initialN n := in_initial.mpr (by omega)
    have ht := hs hj3.1 (by omega : j < i) hi''.2
    rw [move_triangle hi' hj' hx,ite_eq_right (by simp [scoreK,hix,hjx]),swap_one hix hjx] at ht
    rw [← ht]
    exact ih _ (h ▸ replace_moves hi hj) (replace_layer hx hix hjx hj') (by rwa [ht]) rfl

theorem normalH_one {n r : ℕ} {X : Finset ℕ} (hr : 2 ≤ r) (hn : r+1 ≤ n)
    (hx : X ∈ layer (initialN n) r) (hx1 : 1 ∉ X)
    (hs : shiftedF n (hilton n r 1 X)) : hilton n r 1 X = modelH n r := by
  induction h : (X \ specialC r).card using Nat.strong_induction_on generalizing X with
  | ind k ih =>
    by_cases he : X = specialC r
    · rw [he];rfl
    have hc := (in_layer.mp hx).2.trans (c_card r).symm
    obtain ⟨i,hi⟩ := eqsize_missing hc he
    obtain ⟨j,hj⟩ := eqsize_missing hc.symm (Ne.symm he)
    obtain ⟨hix,hi3⟩ := mem_sdiff.mp hi
    obtain ⟨hj3,hjx⟩ := mem_sdiff.mp hj
    have hi' := (in_layer.mp hx).1 hix
    have hi'' := in_initial.mp hi'
    have hni : i ≠ 1 := by rintro rfl;exact hx1 hix
    rw [in_C] at hi3 hj3
    have hj' : j ∈ initialN n := in_initial.mpr (by omega)
    have hnj : j ≠ 1 := by omega
    have ht := hs (by omega : 1 ≤ j) (by omega : j < i) hi''.2
    rw [move_hilton hr hi' hj' (in_initial.mpr (by omega)) hx hx1,
      ite_eq_right (by simp [scoreH,scoreK,hix,hjx,hni,hnj]),
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hni) (Ne.symm hnj),swap_one hix hjx] at ht
    rw [← ht]
    exact ih _ (h ▸ replace_moves hi hj) (replace_layer hx hix hjx hj')
      (by simp [Ne.symm hnj,hx1]) (by rwa [ht]) rfl

theorem normalH {n r z : ℕ} {X : Finset ℕ} (hr : 2 ≤ r) (hn : r+1 ≤ n)
    (hz : z ∈ initialN n) (hx : X ∈ layer (initialN n) r) (hzx : z ∉ X)
    (hs : shiftedF n (hilton n r z X)) : hilton n r z X = modelH n r := by
  by_cases he : z = 1
  · subst z;exact normalH_one hr hn hx hzx hs
  have hzn := in_initial.mp hz
  have h1 : 1 ∈ initialN n := in_initial.mpr (by omega)
  have hlt : ¬scoreH z X z ≤ scoreH z X 1 := by
    simp only [scoreH,scoreK,Ne.symm he,ite_true,ite_false]
    split <;> omega
  have ht := hs le_rfl (by omega : 1 < z) hzn.2
  rw [move_hilton hr hz h1 hz hx hzx,ite_eq_right hlt,Equiv.swap_apply_left] at ht
  rw [← ht]
  exact normalH_one hr hn ((swap_layer hz h1).mpr hx)
    (by rw [in_swapS,Equiv.swap_apply_right];exact hzx) (by rwa [ht])

def proofStep3918_19 : Prop :=
  ∀ n : ℕ, 2*3 < n → ∀ F : Finset (Finset ℕ), ofTypeK n F →
    (∀ i ∈ initialN n, ∀ j ∈ initialN n, ofTypeK n (moveF i j F)) ∧
    (∀ G, movePath 1 n F G → shiftedF n G → G = modelK n)

theorem prove_proofStep3918_19 : proofStep3918_19 := by
  intro n _ F hf
  have h : ∀ G, ofTypeK n G → ∀ i ∈ initialN n, ∀ j ∈ initialN n, ofTypeK n (moveF i j G) := by
    intro G hg i hi j hj
    obtain ⟨X,hx,rfl⟩ := hg
    rw [move_triangle hi hj hx]
    split
    · exact ⟨X,hx,rfl⟩
    exact ⟨_,(swap_layer hi hj).mpr hx,rfl⟩
  refine ⟨h _ hf,fun G hp hs => ?_⟩
  have hg : ofTypeK n G := by
    clear hs
    induction hp with
    | refl => exact hf
    | tail hp he ih =>
      obtain ⟨i,j,h0,h1,h2,rfl⟩ := he
      exact h _ ih i (in_initial.mpr (by omega)) j (in_initial.mpr (by omega))
  obtain ⟨X,hx,rfl⟩ := hg
  exact normalK hx hs

def proofStep3918_20 : Prop :=
  ∀ n r : ℕ, 2 ≤ r → 2*r < n → ∀ F : Finset (Finset ℕ), ofTypeH n r F →
    (∀ i ∈ initialN n, ∀ j ∈ initialN n, ofTypeH n r (moveF i j F)) ∧
    (∀ G, movePath 1 n F G → shiftedF n G → G = modelH n r)

theorem prove_proofStep3918_20 : proofStep3918_20 := by
  intro n r hr hn F hf
  have h : ∀ G, ofTypeH n r G → ∀ i ∈ initialN n, ∀ j ∈ initialN n, ofTypeH n r (moveF i j G) := by
    intro G hg i hi j hj
    obtain ⟨z,hz,X,hx,hzx,rfl⟩ := hg
    rw [move_hilton hr hi hj hz hx hzx]
    split
    · exact ⟨z,hz,X,hx,hzx,rfl⟩
    exact ⟨_,(swap_initial hi hj).mpr hz,_,(swap_layer hi hj).mpr hx,
      by rw [in_swapS,Equiv.swap_apply_self];exact hzx,rfl⟩
  refine ⟨h _ hf,fun G hp hs => ?_⟩
  have hg : ofTypeH n r G := by
    clear hs
    induction hp with
    | refl => exact hf
    | tail hp he ih =>
      obtain ⟨i,j,h0,h1,h2,rfl⟩ := he
      exact h _ ih i (in_initial.mpr (by omega)) j (in_initial.mpr (by omega))
  obtain ⟨z,hz,X,hx,hzx,rfl⟩ := hg
  exact normalH hr (by omega) hz hx hzx hs

def claim_21 : Prop :=
  ∀ n : ℕ, 2*3 < n → (modelK n).image (hmMap 3) = modelK n

theorem refute_claim_21 : ¬ claim_21 := by
  intro h
  have he := h 7 (by decide)
  rw [modelK_image (by decide)] at he
  have hm : ({1,4,5} : Finset ℕ) ∈ modelH 7 3 := by
    apply mem_hilton.mpr
    exact .inr ⟨in_layer.mpr (by decide +kernel),by decide,not_disjoint_iff.mpr ⟨4,by decide,by decide⟩⟩
  rw [he] at hm
  have h' := (mem_triangle.mp hm).2
  exact (by decide +kernel : ¬ 2 ≤ (({1,4,5} : Finset ℕ) ∩ initialN 3).card) h'

def claim_22 : Prop :=
  ∀ n : ℕ, 2*3 < n → (modelK n).image (hmMap 3) = modelH n 3

theorem prove_claim_22 : claim_22 := fun _ hn => modelK_image hn

def reading_23 : Prop :=
  ∀ n r : ℕ, 2 ≤ r → 2*r < n → (modelH n r).image (hmMap r) = modelH n r

theorem prove_reading_23 : reading_23 := fun n r _ _ => modelH_image n r

def proofStep3918_24 : Prop :=
  ∀ n : ℕ, 2*3 < n → ∀ X ∈ layer (initialN n) 3, ∀ i ∈ initialN n, ∀ j ∈ initialN n,
    j < i → scoreK X i ≠ scoreK X j →
    moveF i j (triangle n X) = triangle n (swapS i j X)

theorem refute_proofStep3918_24 : ¬ proofStep3918_24 := by
  intro h
  have hx := (in_layer.mpr ⟨initial_mono (by decide : 3 ≤ 7),initial_card 3⟩)
  have he := h 7 (by decide) (initialN 3) hx 4 (by decide) 1 (by decide) (by decide) (by decide)
  change moveF 4 1 (modelK 7) = _ at he
  rw [modelK_shifted (by decide : 3 ≤ 7) (by decide : 1 ≤ 1) (by decide : 1 < 4) (by decide)] at he
  have hm : ({1,2,5} : Finset ℕ) ∈ modelK 7 :=
    mem_triangle.mpr ⟨in_layer.mpr (by decide +kernel),by decide +kernel⟩
  rw [he] at hm
  exact (by decide +kernel :
    ¬2 ≤ (({1,2,5} : Finset ℕ) ∩ swapS 4 1 (initialN 3)).card) (mem_triangle.mp hm).2

def reading_25 : Prop :=
  (∀ n : ℕ, 2*3 < n → ∀ X ∈ layer (initialN n) 3, ∀ i ∈ initialN n, ∀ j ∈ initialN n,
    moveF i j (triangle n X) = if scoreK X i ≤ scoreK X j then triangle n X
      else triangle n (swapS i j X)) ∧
  (∀ n r : ℕ, 2 ≤ r → 2*r < n → ∀ z ∈ initialN n, ∀ X ∈ layer (initialN n) r,
    z ∉ X → ∀ i ∈ initialN n, ∀ j ∈ initialN n,
    moveF i j (hilton n r z X) = if scoreH z X i ≤ scoreH z X j then hilton n r z X
      else hilton n r (Equiv.swap i j z) (swapS i j X))

theorem prove_reading_25 : reading_25 :=
  ⟨fun _ _ _ hx _ hi _ hj => move_triangle hi hj hx,
    fun _ _ hr _ _ hz _ hx hzx _ hi _ hj => move_hilton hr hi hj hz hx hzx⟩

def pullOne (G : Finset (Finset ℕ)) (A B : Finset ℕ) := insert B (G.erase A)

theorem pull_move {G : Finset (Finset ℕ)} {A B : Finset ℕ} {i j : ℕ}
    (hg : moveF i j G = G) (ha : A ∈ G) (hb : B ∉ G) (hm : moveS i j B = A) :
    moveF i j (pullOne G A B) = G := by
  apply eq_of_subset_of_card_le
  · rw [move_image,image_subset_iff]
    intro C hc
    have h0 : A ∉ pullOne G A B := by
      simp [pullOne,show A ≠ B from fun e => hb (e ▸ ha)]
    rcases mem_insert.mp hc with rfl|hc
    · rw [pickMove,hm,ite_eq_right h0]
      exact ha
    have hc' := (mem_erase.mp hc).2
    rw [pickMove]
    split
    · exact hc'
    have hh := moved_in hc' i j
    rwa [hg] at hh
  rw [moveF_card,pullOne,card_insert_of_notMem (notMem_mono (erase_subset _ _) hb),
    card_erase_add_one ha]

theorem pull_uniform {n r : ℕ} {G : Finset (Finset ℕ)} {A B : Finset ℕ}
    (hu : uniformFam n r G) (hb : B ∈ layer (initialN n) r) : uniformFam n r (pullOne G A B) :=
  insert_subset hb ((erase_subset _ _).trans hu)

theorem pull_fails {G : Finset (Finset ℕ)} {A B C : Finset ℕ}
    (hc : C ∈ G) (hn : C ≠ A) (hd : Disjoint B C) : ¬meetsFam (pullOne G A B) :=
  fun hm => hm (mem_insert_self _ _) (mem_insert_of_mem (mem_erase.mpr ⟨hn,hc⟩)) hd

def largePreimagesK : Prop :=
  ∀ n : ℕ, 2*3 < n → ∀ i ∈ initialN n, ∀ j ∈ initialN n, ∀ F : Finset (Finset ℕ),
    uniformFam n 3 F → ofTypeK n (moveF i j F) → ofTypeK n F

theorem refute_largePreimagesK : ¬ largePreimagesK := by
  intro h
  let A : Finset ℕ := {1,2,5}
  let B : Finset ℕ := {4,2,5}
  let C : Finset ℕ := {1,3,6}
  have hA : A ∈ modelK 7 := mem_triangle.mpr ⟨in_layer.mpr (by decide +kernel),by decide +kernel⟩
  have hB : B ∉ modelK 7 := fun h =>
    (by decide +kernel : ¬2 ≤ (B ∩ initialN 3).card) (mem_triangle.mp h).2
  have hC : C ∈ modelK 7 := mem_triangle.mpr ⟨in_layer.mpr (by decide +kernel),by decide +kernel⟩
  have he := pull_move (modelK_shifted (by decide : 3 ≤ 7) (by decide : 1 ≤ 1)
    (by decide : 1 < 4) (by decide)) hA hB (by rw [move_formula];decide +kernel)
  have hu : uniformFam 7 3 (modelK 7) := fun _ h => (mem_triangle.mp h).1
  have ht := h 7 (by decide) 4 (by decide) 1 (by decide) (pullOne _ A B)
    (pull_uniform hu (in_layer.mpr (by decide +kernel))) (by rw [he];exact modelK_type (by decide))
  have hbad := pull_fails (A := A) (B := B) hC (by decide +kernel) (by decide +kernel)
  apply hbad
  obtain ⟨X,hx,hg⟩ := ht
  rw [hg];exact tri_meets (in_layer.mp hx).2

def proofStep3918_27 : Prop :=
  ∀ n r : ℕ, 2 ≤ r → 2*r < n → ∀ i ∈ initialN n, ∀ j ∈ initialN n, ∀ F : Finset (Finset ℕ),
    uniformFam n r F → ofTypeH n r (moveF i j F) → ofTypeH n r F

theorem refute_proofStep3918_27 : ¬ proofStep3918_27 := by
  intro h
  let A : Finset ℕ := {1,2}
  let B : Finset ℕ := {4,2}
  let C : Finset ℕ := {1,3}
  have hA : A ∈ modelH 5 2 := mem_hilton.mpr (.inr
    ⟨in_layer.mpr (by decide +kernel),by decide,by decide +kernel⟩)
  have hB : B ∉ modelH 5 2 := by
    intro hb
    rcases mem_hilton.mp hb with he|he
    · exact (by decide +kernel : B ≠ specialC 2) he
    exact (by decide : 1 ∉ B) he.2.1
  have hC : C ∈ modelH 5 2 := mem_hilton.mpr (.inr
    ⟨in_layer.mpr (by decide +kernel),by decide,by decide +kernel⟩)
  have he := pull_move (modelH_shifted (by decide : 2 ≤ 2) (by decide : 2+1 ≤ 5)
    (by decide : 1 ≤ 1) (by decide : 1 < 4) (by decide)) hA hB (by rw [move_formula];decide +kernel)
  have hu := ((hm_or (modelH_type (by decide : 2+1 ≤ 5))).resolve_right (by decide)).1
  have ht := h 5 2 (by decide) (by decide) 4 (by decide) 1 (by decide) (pullOne _ A B)
    (pull_uniform hu (in_layer.mpr (by decide +kernel))) (by rw [he];exact modelH_type (by decide))
  exact pull_fails (A := A) (B := B) hC (by decide +kernel) (by decide +kernel)
    ((hm_or ht).resolve_right (by decide)).2

def forkF : Finset (Finset ℕ) := {{1,3,4},{2,3,5},{2,4,5}}
def forkG : Finset (Finset ℕ) := {{1,2,3},{2,3,5},{2,3,4}}

theorem fork_checks : uniformFam 7 3 forkF ∧ meetsFam forkF ∧ ¬hasCenter 7 forkF ∧
    (∀ A ∈ moveF 2 1 forkF, 1 ∈ A) ∧ movePath 2 7 forkF forkG ∧ shiftedFrom 2 7 forkG := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro A ha
    simp only [forkF,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> apply in_layer.mpr <;> decide +kernel
  · intro A ha B hb
    simp only [forkF,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> decide +kernel
  · rintro ⟨x,_,h⟩
    have h1 := h {1,3,4} (by decide)
    have h2 := h {2,3,5} (by decide)
    have h3 := h {2,4,5} (by decide)
    simp only [mem_insert,mem_singleton] at h1 h2 h3
    omega
  · rw [move_image]
    intro A ha
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    simp only [forkF,mem_insert,mem_singleton] at hb
    rcases hb with rfl|rfl|rfl <;> simp only [pickMove,move_formula] <;> decide +kernel
  · refine .head (b := moveF 4 2 forkF) ⟨4,2,by decide,by decide,by decide,rfl⟩
      (.single ⟨5,3,by decide,by decide,by decide,?_⟩)
    rw [move_image,move_image]
    decide +kernel
  intro i j h0 h1 h2
  have hi : 3 ≤ i := by omega
  have hj : j ≤ 6 := by omega
  interval_cases i <;> interval_cases j <;> first | omega | (rw [move_image];decide +kernel)

def claim_28 : Prop :=
  ∀ n r : ℕ, 2 ≤ r → 2*r < n → ∀ F : Finset (Finset ℕ),
    uniformFam n r F → meetsFam F → ¬hasCenter n F → (∀ A ∈ moveF 2 1 F, 1 ∈ A) →
    ∀ G, movePath 2 n F G → shiftedFrom 2 n G →
    specialC r ∈ G ∧ (initialN (r+1)).erase 2 ∈ G ∧ coreFam r ⊆ G ∪ pairFam n r

theorem refute_claim_28 : ¬ claim_28 := by
  intro h
  obtain ⟨hu,hm,hc,h1,hp,hs⟩ := fork_checks
  have hf := h 7 3 (by decide) (by decide) forkF hu hm hc h1 forkG hp hs
  exact (by decide +kernel : (initialN (3+1)).erase 2 ∉ forkG) hf.2.1

def reading_29 : Prop :=
  ∀ n r : ℕ, 2 ≤ r → 2*r < n → ∀ F : Finset (Finset ℕ),
    uniformFam n r F → meetsFam F → ¬hasCenter n F → (∀ A ∈ moveF 2 1 F, 1 ∈ A) →
    coverBy 1 2 F ∧
    (∀ G, movePath 2 n F G → shiftedFrom 2 n G → specialC r ∈ G ∧
      (F.card = hmNumber n r → pairFam n r ⊆ G ∧ G ∪ pairFam n r = G)) ∧
    (∀ G, movePath 3 n F G → shiftedFrom 3 n G →
      coreFam r ⊆ G ∪ pairFam n r ∧ meetsFam (G ∪ pairFam n r) ∧
      ∀ J, movePath 1 n (G ∪ pairFam n r) J → ¬hasCenter n J)

theorem prove_reading_29 : reading_29 := by
  intro n r hr hn F hu hm hc h1
  have hp := (center_after (i := 2) (j := 1) hc
    ⟨1,in_initial.mpr (by omega),h1⟩).2
  refine ⟨hp,?_,?_⟩
  · intro G ht hs
    have hgu := movePath_uniform ht (by decide) hu
    obtain ⟨A,ha,hna⟩ : ∃ A ∈ F, 1 ∉ A := by
      by_contra! hall
      exact hc ⟨1,in_initial.mpr (by omega),hall⟩
    obtain ⟨B,hb,hb'⟩ := (path_low ht).1 A ha
    refine ⟨c_in_shifted (by omega) hgu hs hb (fun h => hna ((hb' 1 (by decide)).mp h)),?_⟩
    intro he
    have hf : pairFam n r ⊆ F := by
      have hfm := pair_meet (n := n) (r := r) hm hp
      have hfu : uniformFam n r (F ∪ pairFam n r) := union_subset hu (filter_subset _ _)
      have hfc : ¬hasCenter n (F ∪ pairFam n r) := by
        rintro ⟨x,hx,h⟩
        exact hc ⟨x,hx,fun A ha => h _ (mem_union_left _ ha)⟩
      have hle := (hm_all hr hn hfu hfm hfc).2.1
      have heq := eq_of_subset_of_card_le (subset_union_left (s₂ := pairFam n r))
        (hle.trans he.ge)
      exact fun _ h => heq.symm ▸ mem_union_right F h
    have hg : pairFam n r ⊆ G := by
      clear hs hgu hb hb'
      induction ht with
      | refl => exact hf
      | tail ht he' ih =>
        obtain ⟨i,j,h0,h2,h3,rfl⟩ := he'
        intro A ha'
        obtain ⟨hl,h1a,h2a⟩ := mem_filter.mp ha'
        refine in_move.mpr (.inl ⟨ih ha',ih ?_⟩)
        rw [move_formula]
        split
        · rename_i h
          exact mem_filter.mpr ⟨replace_layer hl h.1 h.2 (in_initial.mpr (by omega)),
            mem_insert_of_mem (mem_erase.mpr ⟨by omega,h1a⟩),
            mem_insert_of_mem (mem_erase.mpr ⟨by omega,h2a⟩)⟩
        exact ha'
    exact ⟨hg,union_eq_left.mpr hg⟩
  intro G ht hs
  obtain ⟨_,hm',hc'⟩ := pair_completion hr hn hu hm hc hp ht hs
  exact ⟨hc',hm',fun J hj => core_nocenter (core_preserved hj hc')⟩

def claim_30 : Prop :=
  ∀ n r : ℕ, 1 ≤ r → 2*r ≤ n → ∀ F : Finset (Finset ℕ),
    uniformFam n r F → shiftedF n F → meetsFam F → ∀ A ∈ F, 1 ∉ A →
    (∀ x : ℕ, 2*lastHalf A < x → x ≤ n → countAt (beyond A) x < countAt (gaps n A) x) ∧
    ∃ P ⊆ gaps n A, P.card = (beyond A).card ∧
      (∀ a ∈ P, ∀ b ∈ gaps n A \ P, a < b) ∧ Disjoint P (beyond A) ∧
      (A \ beyond A) ∪ P ∈ F ∧ Disjoint ((A \ beyond A) ∪ P) (starMap A)

theorem prove_claim_30 : claim_30 := by
  intro n r _ _ F hu hs _ A ha h1
  rw [starMap,ite_eq_right h1]
  exact ⟨fun _ hx hx' => more_gaps hx hx',gap_slide hu hs ha⟩

def printedX (A : Finset ℕ) (t : ℕ) : ℤ :=
  ((A \ initialN t).card : ℤ) - countAt A t
def gapX (A : Finset ℕ) (t : ℕ) : ℤ :=
  ((initialN t \ A).card : ℤ) - countAt A t

def claim_31 : Prop :=
  ∀ n r : ℕ, 1 ≤ r → 2*r ≤ n → ∀ F : Finset (Finset ℕ),
    uniformFam n r F → shiftedF n F → meetsFam F → ∀ A ∈ F, 1 ∉ A →
    printedX A (2*lastHalf A) = 0 ∧ 0 < printedX A n ∧
    ∀ j : ℕ, 1 ≤ j → j < n → |printedX A j - printedX A (j+1)| = 1

theorem refute_claim_31 : ¬ claim_31 := by
  intro h
  have he := h 7 3 (by decide) (by decide) (modelK 7) (fun _ h => (mem_triangle.mp h).1)
    (modelK_shifted (by decide)) (tri_meets (initial_card 3)) {2,3,7}
    (mem_triangle.mpr ⟨in_layer.mpr (by decide +kernel),by decide +kernel⟩) (by decide)
  exact (by decide +kernel : ¬ 0 < printedX {2,3,7} 7) he.2.1

theorem gapX_formula (A : Finset ℕ) (t : ℕ) :
    gapX A t = t - (2 : ℤ)*countAt A t := by
  have he := card_sdiff_add_card_inter (initialN t) A
  rw [inter_comm,initial_card,← countAt] at he
  unfold gapX
  omega

def reading_32 : Prop :=
  ∀ n r : ℕ, 1 ≤ r → 2*r ≤ n → ∀ F : Finset (Finset ℕ),
    uniformFam n r F → shiftedF n F → meetsFam F → ∀ A ∈ F, 1 ∉ A →
    gapX A (2*lastHalf A) = 0 ∧ gapX A n = (n : ℤ) - 2*r ∧
    (∀ t : ℕ, 2*lastHalf A < t → t ≤ n → 0 < gapX A t) ∧
    ∀ j : ℕ, 1 ≤ j → j < n → |gapX A j - gapX A (j+1)| = 1

theorem prove_reading_32 : reading_32 := by
  intro n r _ _ F hu _ _ A ha _
  refine ⟨?_,?_,?_,?_⟩
  · rw [gapX_formula,last_half];omega
  · obtain ⟨ha',hc⟩ := in_layer.mp (hu ha)
    rw [gapX_formula,countAt,inter_eq_left.mpr ha',hc]
  · intro t ht _
    rw [gapX_formula]
    have h := after_last ht
    omega
  intro j _ _
  have h1 := count_mono A (show j ≤ j+1 by omega)
  have h2 := count_succ A j
  rw [gapX_formula,gapX_formula,abs_eq (by decide)]
  omega

def grayLine (M : Finset ℕ) (s : ℕ) (A B : Finset ℕ) :=
  ∃ L : List (Finset ℕ), L.Nodup ∧ (∀ T, T ∈ L ↔ T ∈ layer M s) ∧
    L.head? = some A ∧ L.getLast? = some B ∧ L.IsChain (johnsonEdge M s)

theorem gray_zero (M : Finset ℕ) : grayLine M 0 ∅ ∅ := by
  refine ⟨[∅],by simp,fun A => ?_,rfl,rfl,by simp⟩
  simp [in_layer];rintro rfl;exact empty_subset _

theorem gray_full (M : Finset ℕ) : grayLine M M.card M M := by
  refine ⟨[M],by simp,fun A => ?_,rfl,rfl,by simp⟩
  rw [List.mem_singleton,in_layer]
  exact ⟨by rintro rfl;exact ⟨subset_refl _,rfl⟩,fun h => eq_of_subset_of_card_le h.1 h.2.ge⟩

theorem gray_join {M A B C : Finset ℕ} {s i y : ℕ} (hi : i ∉ M)
    (hy : y ∉ C) (hiy : i ≠ y) (hc : C ∈ layer M s) (hy' : y ∈ M)
    (h1 : grayLine M s A C) (h2 : grayLine M (s+1) (insert y C) B) :
    grayLine (insert i M) (s+1) (insert i A) B := by
  obtain ⟨L,hL,hml,hl1,hl2,hlc⟩ := h1
  obtain ⟨R,hR,hmr,hr1,hr2,hrc⟩ := h2
  have hn : ∀ T ∈ layer M s, i ∉ T := fun _ ht => notMem_mono (in_layer.mp ht).1 hi
  have add : ∀ T ∈ layer M s, insert i T ∈ layer (insert i M) (s+1) := by
    intro T ht
    exact in_layer.mpr ⟨insert_subset_insert i (in_layer.mp ht).1,
      by rw [card_insert_of_notMem (hn _ ht),(in_layer.mp ht).2]⟩
  have stay : ∀ T ∈ layer M (s+1), T ∈ layer (insert i M) (s+1) := by
    intro T ht
    obtain ⟨hu,hc⟩ := in_layer.mp ht
    exact in_layer.mpr ⟨hu.trans (subset_insert _ _),hc⟩
  refine ⟨L.map (insert i) ++ R,?_,?_,?_,?_,?_⟩
  · rw [List.nodup_append]
    refine ⟨hL.map_on ?_,hR,?_⟩
    · intro U hu V hv he
      have h := congrArg (fun T : Finset ℕ => T.erase i) he
      simpa only [erase_insert (hn _ ((hml _).mp hu)),erase_insert (hn _ ((hml _).mp hv))] using h
    intro U hu V hv he
    obtain ⟨T,_,rfl⟩ := List.mem_map.mp hu
    subst V
    exact hi ((in_layer.mp ((hmr _).mp hv)).1 (mem_insert_self _ _))
  · intro T
    simp only [List.mem_append,List.mem_map,hml,hmr]
    constructor
    · rintro (⟨U,hu,rfl⟩|ht)
      · exact add _ hu
      exact stay _ ht
    intro ht
    obtain ⟨hsub,hcard⟩ := in_layer.mp ht
    by_cases h : i ∈ T
    · refine .inl ⟨T.erase i,in_layer.mpr ⟨?_,by rw [card_erase_of_mem h,hcard];omega⟩,
        insert_erase h⟩
      intro t h'
      exact (mem_insert.mp (hsub (mem_erase.mp h').2)).resolve_left (mem_erase.mp h').1
    refine .inr (in_layer.mpr ⟨?_,hcard⟩)
    intro t h'
    exact (mem_insert.mp (hsub h')).resolve_left fun e => h (e ▸ h')
  · simp [List.head?_append,hl1]
  · simp [List.getLast?_append,hr2]
  apply List.IsChain.append
  · rw [List.isChain_map]
    apply hlc.imp
    intro X Y he
    refine ⟨add _ he.1,add _ he.2.1,?_⟩
    have hix := hn _ he.1
    have hiy' := hn _ he.2.1
    rw [show insert i X ∆ insert i Y = X ∆ Y by
      ext t
      by_cases ht : t = i
      · subst t;simp [mem_symmDiff,hix,hiy']
      simp [mem_symmDiff,ht]]
    exact he.2.2
  · exact hrc.imp fun _ _ h => ⟨stay _ h.1,stay _ h.2.1,h.2.2⟩
  simp only [List.getLast?_map,hl2,Option.map_some,hr1,Option.mem_def,Option.some.injEq]
  intro X hx Y hy''
  subst X;subst Y
  have hcy : insert y C ∈ layer M (s+1) :=
    in_layer.mpr ⟨insert_subset hy' (in_layer.mp hc).1,by rw [card_insert_of_notMem hy,(in_layer.mp hc).2]⟩
  refine ⟨add _ hc,stay _ hcy,?_⟩
  have h := replace_adj (mem_insert_self i C) (show y ∉ insert i C by simp [Ne.symm hiy,hy])
  rwa [erase_insert (hn C hc)] at h

def grayRule (W : Finset ℕ) : Prop :=
  ∀ R ⊆ W, ∀ i ∈ W, ∀ j ∈ W, i ∉ R → j ∉ R → i ≠ j →
    grayLine W (R.card+1) (insert i R) (insert j R)

theorem gray_step {M R : Finset ℕ} {i j : ℕ} (hi : i ∉ M) (hj : j ∈ M)
    (hr : R ⊆ M) (hjr : j ∉ R) (ih : grayRule M) :
    grayLine (insert i M) (R.card+1) (insert i R) (insert j R) := by
  have hij : i ≠ j := by rintro rfl;exact hi hj
  have hfull : insert j R ⊆ M := insert_subset hj hr
  by_cases hx : M ⊆ insert j R
  · have he : M = insert j R := Subset.antisymm hx hfull
    have hright : grayLine M (R.card+1) (insert j R) (insert j R) := by
      have h := gray_full M
      rw [he,card_insert_of_notMem hjr] at h
      rwa [he]
    by_cases hne : R.Nonempty
    · obtain ⟨a,ha⟩ := hne
      have haj : a ≠ j := by rintro rfl;exact hjr ha
      have hia : i ≠ a := by rintro rfl;exact hi (hr ha)
      have hl := ih (R.erase a) ((erase_subset _ _).trans hr) a (hr ha) j hj
        (notMem_erase _ _) (notMem_mono (erase_subset _ _) hjr) haj
      rw [insert_erase ha,card_erase_add_one ha] at hl
      have hcore := replace_layer (in_layer.mpr ⟨hr,rfl⟩) ha hjr hj
      have hright' : grayLine M (R.card+1) (insert a (insert j (R.erase a))) (insert j R) := by
        rw [insert_comm a j,insert_erase ha];exact hright
      exact gray_join hi (by simp [haj]) hia hcore (hr ha) hl hright'
    have hr0 := not_nonempty_iff_eq_empty.mp hne
    subst R
    exact gray_join hi hjr hij (in_layer.mpr ⟨hr,rfl⟩) hj (gray_zero M) hright
  obtain ⟨z,hz,hz'⟩ := not_subset.mp hx
  obtain ⟨hzj,hzr⟩ := not_or.mp (mt mem_insert.mpr hz')
  by_cases hne : R.Nonempty
  · obtain ⟨a,ha⟩ := hne
    have haj : a ≠ j := by rintro rfl;exact hjr ha
    have haz : a ≠ z := by rintro rfl;exact hzr ha
    have hl := ih (R.erase a) ((erase_subset _ _).trans hr) a (hr ha) z hz
      (notMem_erase _ _) (notMem_mono (erase_subset _ _) hzr) haz
    rw [insert_erase ha,card_erase_add_one ha] at hl
    have hcore := replace_layer (in_layer.mpr ⟨hr,rfl⟩) ha hzr hz
    have hright := ih (insert j (R.erase a)) (insert_subset hj ((erase_subset _ _).trans hr))
      z hz a (hr ha) (by simp [hzj,hzr]) (by simp [haj]) (Ne.symm haz)
    rw [card_insert_of_notMem (notMem_mono (erase_subset _ _) hjr),card_erase_add_one ha,
      insert_comm a j,insert_erase ha,insert_comm z j] at hright
    exact gray_join hi (by simp [Ne.symm hzj,hjr]) hij hcore hj hl hright
  have hr0 := not_nonempty_iff_eq_empty.mp hne
  subst R
  have hiz : i ≠ z := by rintro rfl;exact hi hz
  exact gray_join hi hzr hiz (in_layer.mpr ⟨hr,rfl⟩) hz (gray_zero M)
    (ih ∅ hr z hz j hj hzr hjr hzj)

theorem gray_rule (W : Finset ℕ) : grayRule W := by
  induction h : W.card using Nat.strong_induction_on generalizing W with
  | ind k ih =>
    intro R hr i hi j hj hir hjr hij
    have ht := gray_step (notMem_erase i W) (mem_erase.mpr ⟨Ne.symm hij,hj⟩)
      (subset_erase.mpr ⟨hr,hir⟩) hjr (ih _ (by rw [← h];exact card_erase_lt_of_mem hi) _ rfl)
    rwa [insert_erase hi] at ht

def subsetGraph (M : Finset ℕ) (s : ℕ) : SimpleGraph ↥(layer M s) where
  Adj A B := (A.val ∆ B.val).card = 2
  symm := ⟨fun A B h => by rwa [symmDiff_comm]⟩
  loopless := ⟨fun A h => by simp at h⟩

theorem line_walk {M : Finset ℕ} {s : ℕ} {L : List (Finset ℕ)}
    {A B : ↥(layer M s)} (hl : L.head? = some A.val) (hr : L.getLast? = some B.val)
    (hc : L.IsChain (johnsonEdge M s)) :
    ∃ p : (subsetGraph M s).Walk A B, p.support.map Subtype.val = L := by
  induction L generalizing A with
  | nil => simp at hl
  | cons X L ih =>
    have e : X = A.val := Option.some.inj hl
    subst X
    cases L with
    | nil =>
      have e : A = B := Subtype.ext (Option.some.inj hr)
      subst B
      exact ⟨.nil,rfl⟩
    | cons Y L =>
      obtain ⟨he,hc⟩ := List.isChain_cons_cons.mp hc
      obtain ⟨p,hp⟩ := ih (A := ⟨Y,he.2.1⟩) rfl (List.getLast?_cons_cons.symm.trans hr) hc
      have hadj : (subsetGraph M s).Adj A ⟨Y,he.2.1⟩ := he.2.2
      exact ⟨.cons hadj p,by rw [SimpleGraph.Walk.support_cons,List.map_cons,hp]⟩

theorem line_hamilton {M A B : Finset ℕ} {s : ℕ} (hl : grayLine M s A B)
    (he : johnsonEdge M s A B) (hn : (layer M s).card ≠ 2) : (subsetGraph M s).IsHamiltonian := by
  obtain ⟨L,hnd,hm,hl,hr,hc⟩ := hl
  obtain ⟨p,hp⟩ := line_walk (A := ⟨A,he.1⟩) (B := ⟨B,he.2.1⟩) hl hr hc
  have hph : p.IsHamiltonian := by
    rw [SimpleGraph.Walk.isHamiltonian_iff_isPath_and_forall_mem_support,p.isPath_def]
    refine ⟨List.Nodup.of_map Subtype.val (by rwa [hp]),?_⟩
    intro w
    have h := (hm w.val).mpr w.property
    rw [← hp,List.mem_map] at h
    obtain ⟨v,hv,he⟩ := h
    exact (Subtype.ext he : v = w) ▸ hv
  apply hph.isHamiltonian_of_adj he.2.2
  rw [hph.length_eq,Fintype.card_coe];omega

theorem gray_cycle {M : Finset ℕ} {s : ℕ} (hs : 0 < s) (hm : s < M.card) :
    ∃ A B, grayLine M s A B ∧ johnsonEdge M s A B := by
  obtain ⟨A,ha,hc⟩ := exists_subset_card_eq hm.le
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨j,hj,hja⟩ := exists_mem_notMem_of_card_lt_card (show A.card < M.card by omega)
  have hij : i ≠ j := by rintro rfl;exact hja hi
  have hl := gray_rule M (A.erase i) ((erase_subset _ _).trans ha) i (ha hi) j hj
    (notMem_erase _ _) (notMem_mono (erase_subset _ _) hja) hij
  rw [card_erase_add_one hi,hc,insert_erase hi] at hl
  have h := in_layer.mpr ⟨ha,hc⟩
  exact ⟨_,_,hl,h,replace_layer h hi hja hj,replace_adj hi hja⟩

def claim_33 : Prop :=
  ∀ M : Finset ℕ, ∀ s : ℕ, s ≤ M.card → (subsetGraph M s).IsHamiltonian

theorem refute_claim_33 : ¬ claim_33 := by
  intro h
  have ho := h {1,2} 1 (by decide)
  exact SimpleGraph.not_isHamiltonian_of_card_eq_two
    (by rw [Fintype.card_coe,layer,card_powersetCard,Nat.choose_one_right];decide) ho

def reading_34 : Prop :=
  ∀ M : Finset ℕ, ∀ s : ℕ, s ≤ M.card →
    (∃ A B, grayLine M s A B ∧ (A = B ∨ johnsonEdge M s A B)) ∧
    ((subsetGraph M s).IsHamiltonian ↔ (layer M s).card ≠ 2)

theorem prove_reading_34 : reading_34 := by
  intro M s hs
  by_cases h0 : s = 0
  · subst s
    have hc : (layer M 0).card = 1 := by simp [layer]
    exact ⟨⟨_,_,gray_zero M,Or.inl rfl⟩,iff_of_true
      (SimpleGraph.IsHamiltonian.of_card_eq_one (by rwa [Fintype.card_coe])) (by omega)⟩
  by_cases he : s = M.card
  · subst s
    have hc : (layer M M.card).card = 1 := by simp [layer]
    exact ⟨⟨_,_,gray_full M,Or.inl rfl⟩,iff_of_true
      (SimpleGraph.IsHamiltonian.of_card_eq_one (by rwa [Fintype.card_coe])) (by omega)⟩
  obtain ⟨A,B,hl,he'⟩ := gray_cycle (by omega : 0 < s) (by omega : s < M.card)
  exact ⟨⟨A,B,hl,Or.inr he'⟩,fun h h2 =>
    SimpleGraph.not_isHamiltonian_of_card_eq_two (by rwa [Fintype.card_coe]) h,
    line_hamilton hl he'⟩

theorem pull_all {i j : ℕ} {G : Finset (Finset ℕ)} (h : favors i j G) :
    moveF i j (swapF i j G) = G := by
  have hh : favors j i (swapF i j G) := by
    intro A ha hj hi
    have hA := in_swapF.mp ha
    have hi' : i ∈ swapS i j A := by rw [in_swapS,Equiv.swap_apply_left];exact hj
    have hj' : j ∉ swapS i j A := by rw [in_swapS,Equiv.swap_apply_right];exact hi
    have he := h _ hA hi' hj'
    rw [swapS_twice] at he
    rw [in_swapF,show swapS j i A = swapS i j A by rw [swapS,swapS,Equiv.swap_comm],swapS_twice]
    exact he
  rw [favors_swaps hh,swapF_twice]

def claim_35 : Prop :=
  ∀ n : ℕ, 2*3 < n → ∀ i ∈ initialN n, ∀ j ∈ initialN n, j < i →
    ∀ X ∈ layer (initialN n) 3, j ∈ X → i ∉ X →
    ∀ F : Finset (Finset ℕ), uniformFam n 3 F → meetsFam F →
    moveF i j F = triangle n X → F ≠ triangle n X →
    ∀ k l : ℕ, X = {j,k,l} → ∀ y ∈ initialN n \ X, {i,k,y} ∈ F \ triangle n X →
    ∀ w ∈ (initialN n \ X).erase y, ∀ v ∈ (initialN n \ X).erase w,
    Disjoint ({j,l,w} : Finset ℕ) {i,k,y} ∧ Disjoint ({j,k,v} : Finset ℕ) {j,l,w} ∧
    triangle n X = triangle n {i,k,l}

theorem refute_claim_35 : ¬ claim_35 := by
  intro h
  have hi : 4 ∈ initialN 7 := by decide
  have hj : 1 ∈ initialN 7 := by decide
  have hx : initialN 3 ∈ layer (initialN 7) 3 := in_layer.mpr ⟨initial_mono (by decide),initial_card 3⟩
  have hu : uniformFam 7 3 (modelK 7) := fun _ h => (mem_triangle.mp h).1
  have hm : meetsFam (modelK 7) := tri_meets (initial_card 3)
  have hp := pull_all (favors_triangle hi hj hx (by decide))
  have hz : ({4,2,5} : Finset ℕ) ∈ swapF 4 1 (modelK 7) \ modelK 7 := by
    apply mem_sdiff.mpr
    refine ⟨in_swapF.mpr (mem_triangle.mpr ⟨in_layer.mpr (by decide +kernel),by decide +kernel⟩),?_⟩
    exact fun h => (by decide +kernel :
      ¬2 ≤ (({4,2,5} : Finset ℕ) ∩ initialN 3).card) (mem_triangle.mp h).2
  have he : swapF 4 1 (modelK 7) ≠ modelK 7 := by
    intro e
    exact (mem_sdiff.mp hz).2 (e ▸ (mem_sdiff.mp hz).1)
  have hh := h 7 (by decide) 4 hi 1 hj (by decide) (initialN 3) hx (by decide) (by decide)
    _ (swap_uniform hi hj hu) (swap_meets hm) hp he 2 3 (by decide +kernel) 5 (by decide)
    hz 6 (by decide) 7 (by decide)
  exact disjoint_left.mp hh.2.1 (mem_insert_self _ _) (mem_insert_self _ _)

def reading_36 : Prop :=
  ∀ n : ℕ, 2*3 < n → ∀ i ∈ initialN n, ∀ j ∈ initialN n, j < i →
    ∀ X ∈ layer (initialN n) 3, j ∈ X → i ∉ X →
    ∀ F : Finset (Finset ℕ), uniformFam n 3 F → meetsFam F →
    moveF i j F = triangle n X → F ≠ triangle n X →
    F = triangle n (insert i (X.erase j)) ∧
    ∀ k l : ℕ, X = {j,k,l} → ∀ y ∈ initialN n \ X, {i,k,y} ∈ F \ triangle n X →
    ∀ w ∈ ((initialN n \ X).erase i).erase y, ∀ v ∈ ((initialN n \ X).erase i).erase w,
    Disjoint ({j,l,w} : Finset ℕ) {i,k,y} ∧ Disjoint ({j,k,v} : Finset ℕ) {i,l,w} ∧
    {i,l,w} ∈ F ∧ {i,k,v} ∈ F

theorem prove_reading_36 : reading_36 := by
  intro n hn i hi j hj hij X hx hjx hix F hu hm hg he
  have ht := (pre_linked (by omega : i ≠ j) hj hu hm hg (linkedK hn hi hj hx)).resolve_left he
  rw [swap_triangle hi hj,swap_other hix hjx] at ht
  refine ⟨ht,?_⟩
  intro k l hx' y hy hz w hw v hv
  have impossible : ∀ {a b : ℕ}, ({a,b} : Finset ℕ).card = 3 → False := by
    intro a b h
    have hl := card_le_two (a := a) (b := b)
    omega
  have hk := (in_layer.mp hx).2
  have hne : j ≠ k ∧ j ≠ l ∧ k ≠ l := by
    by_cases h1 : j = k
    · simp [hx',h1] at hk;exact (impossible hk).elim
    by_cases h2 : j = l
    · simp [hx',h2] at hk;exact (impossible hk).elim
    by_cases h3 : k = l
    · simp [hx',h3] at hk;exact (impossible hk).elim
    exact ⟨h1,h2,h3⟩
  have hiy : i ≠ y := by
    rintro rfl
    have hh := (in_layer.mp (hu (mem_sdiff.mp hz).1)).2
    simp at hh;exact impossible hh
  have hkl : k ∈ X ∧ l ∈ X := by rw [hx'];simp
  have hmem : ∀ a ∈ X.erase j, ∀ t ∈ (initialN n \ X).erase i, {i,a,t} ∈ F := by
    intro a ha t ht'
    obtain ⟨ht1,ht2⟩ := mem_erase.mp ht'
    obtain ⟨htu,htx⟩ := mem_sdiff.mp ht2
    have hau := (in_layer.mp hx).1 (mem_erase.mp ha).2
    have hia : i ≠ a := fun e => hix (e ▸ (mem_erase.mp ha).2)
    have hat : a ≠ t := fun e => htx (e ▸ (mem_erase.mp ha).2)
    rw [ht]
    apply mem_triangle.mpr
    refine ⟨in_layer.mpr ⟨insert_subset hi (insert_subset hau (singleton_subset_iff.mpr htu)),
      by simp [hia,hat,Ne.symm ht1]⟩,?_⟩
    rw [← card_pair hia]
    exact card_le_card (subset_inter (by simp) (by simp [ha]))
  refine ⟨?_,?_,hmem l (mem_erase.mpr ⟨Ne.symm hne.2.1,hkl.2⟩) w (mem_erase.mp hw).2,
    hmem k (mem_erase.mpr ⟨Ne.symm hne.1,hkl.1⟩) v (mem_erase.mp hv).2⟩ <;>
    simp only [hx',mem_sdiff,mem_erase,mem_insert,mem_singleton,
      disjoint_insert_left,disjoint_singleton_left] at hw hv hy hix ⊢ <;> grind

def centerCase (n r i j : ℕ) (X : Finset ℕ) (F : Finset (Finset ℕ)) :=
  2 ≤ r ∧ 2*r < n ∧ j ∈ initialN n ∧ i ∈ initialN n ∧ j < i ∧
  X ∈ layer (initialN n) r ∧ j ∉ X ∧ i ∈ X ∧
  uniformFam n r F ∧ meetsFam F ∧ moveF i j F = hilton n r j X ∧ F ≠ hilton n r j X

def claim_37 : Prop :=
  ∀ n r i j : ℕ, ∀ X F, centerCase n r i j X F →
    F = hilton n r i (insert i (X.erase j))

theorem center_ex : centerCase 7 3 2 1 (specialC 3) (swapF 2 1 (modelH 7 3)) := by
  have hi : 2 ∈ initialN 7 := by decide
  have hj : 1 ∈ initialN 7 := by decide
  have hx := c_layer (by decide : 3+1 ≤ 7)
  obtain ⟨hu,hm⟩ := (hm_or (modelH_type (by decide : 3+1 ≤ 7))).resolve_right (by decide)
  refine ⟨by decide,by decide,hj,hi,by decide,hx,c_no_one _,by decide,
    swap_uniform hi hj hu,swap_meets hm,
    pull_all (favors_hilton (by decide) hi hj hj hx (c_no_one _) (by decide)),?_⟩
  intro he
  have ha : ({2,3,5} : Finset ℕ) ∈ swapF 2 1 (modelH 7 3) :=
    in_swapF.mpr (mem_hilton.mpr (.inr ⟨in_layer.mpr (by decide +kernel),
      by decide +kernel,by decide +kernel⟩))
  rw [he] at ha
  rcases mem_hilton.mp ha with he|h
  · exact (by decide +kernel : ({2,3,5} : Finset ℕ) ≠ specialC 3) he
  exact (by decide : 1 ∉ ({2,3,5} : Finset ℕ)) h.2.1

theorem refute_claim_37 : ¬ claim_37 := by
  intro h
  have he := h _ _ _ _ _ _ center_ex
  have hh : ({1,3,4} : Finset ℕ) ∈ swapF 2 1 (modelH 7 3) :=
    in_swapF.mpr (mem_hilton.mpr (.inl (by decide +kernel)))
  rw [he] at hh
  rcases mem_hilton.mp hh with h'|h'
  · exact (by decide +kernel : ({1,3,4} : Finset ℕ) ≠ insert 2 ((specialC 3).erase 1)) h'
  exact (by decide : 2 ∉ ({1,3,4} : Finset ℕ)) h'.2.1

def reading_38 : Prop :=
  ∀ n r i j : ℕ, ∀ X F, centerCase n r i j X F →
    F = hilton n r i (insert j (X.erase i))

theorem prove_reading_38 : reading_38 := by
  intro n r i j X F h
  obtain ⟨hr,hn,hj,hi,hij,hx,hjx,hix,hu,hm,hg,he⟩ := h
  have ht := (pre_linked (by omega : i ≠ j) hj hu hm hg
    (linkedH_center hr hn hi hj (by omega) hx hjx)).resolve_left he
  rwa [swap_hilton hi hj,Equiv.swap_apply_right,swap_one hix hjx] at ht

def claim_39 : Prop :=
  ∀ n r i j : ℕ, ∀ X F, centerCase n r i j X F →
    ∀ Z' ∈ F \ hilton n r j X, i ∈ Z' → j ∉ Z' →
    ∀ v ∈ Z'.erase i, ∀ u ∈ initialN n \ insert j Z', (Z' ∩ X = {i,v} → u ∈ X) →
    ∀ W ∈ hilton n r j X, j ∈ W → u ∈ W → ¬Disjoint W (X \ Z') →
    ¬Disjoint W ((initialN n \ insert j X) \ Z') → Disjoint W Z' →
    let U' := insert u (Z'.erase v)
    let U := insert j (U'.erase i)
    let W' := insert i (W.erase j)
    Disjoint W' U

theorem refute_claim_39 : ¬ claim_39 := by
  intro h
  have hz : ({2,3,5} : Finset ℕ) ∈ swapF 2 1 (modelH 7 3) \ modelH 7 3 := by
    refine mem_sdiff.mpr ⟨in_swapF.mpr (mem_hilton.mpr (.inr
      ⟨in_layer.mpr (by decide +kernel),by decide +kernel,by decide +kernel⟩)),?_⟩
    intro ha
    rcases mem_hilton.mp ha with he|h
    · exact (by decide +kernel : ({2,3,5} : Finset ℕ) ≠ specialC 3) he
    exact (by decide : 1 ∉ ({2,3,5} : Finset ℕ)) h.2.1
  have hw : ({1,4,6} : Finset ℕ) ∈ modelH 7 3 :=
    mem_hilton.mpr (.inr ⟨in_layer.mpr (by decide +kernel),by decide,by decide +kernel⟩)
  have hh := h _ _ _ _ _ _ center_ex {2,3,5} hz (by decide) (by decide) 3 (by decide)
    4 (by decide) (by intro _;decide) {1,4,6} hw (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine not_disjoint_iff.mpr ?_ hh
  exact ⟨4,by decide +kernel,by decide +kernel⟩

def proofStep3918_40 : Prop :=
  ∀ n r : ℕ, 2 ≤ r → 2*r < n → ∀ z ∈ initialN n, ∀ X ∈ layer (initialN n) r,
    z ∉ X → ∀ i ∈ initialN n, ∀ j ∈ initialN n, j < i → scoreH z X i ≠ scoreH z X j →
    moveF i j (hilton n r z X) = hilton n r (Equiv.swap i j z) (swapS i j X)

theorem refute_proofStep3918_40 : ¬ proofStep3918_40 := by
  intro h
  have h' := h 7 3 (by decide) (by decide) 1 (by decide) _ (c_layer (by decide)) (c_no_one 3)
    2 (by decide) 1 (by decide) (by decide) (by decide)
  have he : moveF 2 1 (modelH 7 3) = modelH 7 3 :=
    modelH_shifted (by decide) (by decide) (by decide) (by decide) (by decide)
  have hne := center_ex.2.2.2.2.2.2.2.2.2.2.2
  apply hne
  rw [modelH,swap_hilton (by decide : 2 ∈ initialN 7) (by decide : 1 ∈ initialN 7),← h']
  exact he



def proofStep3918_26 : Prop :=
  ∀ n : ℕ, ∀ i ∈ initialN n, ∀ j ∈ initialN n, ∀ G : Finset (Finset ℕ),
    ofTypeK n G → ∀ F : Finset (Finset ℕ), moveF i j F = G → ofTypeK n F

theorem refute_proofStep3918_26 : ¬ proofStep3918_26 := by
  intro h
  exact refute_largePreimagesK fun n _ i hi j hj F _ hG =>
    h n i hi j hj (moveF i j F) hG F rfl

def articleMove (i j : ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  F.image fun A =>
    let B := if i ∈ A ∧ j ∉ A then insert j (A.erase i) else A
    if B ∈ F then A else B

theorem articleMove_eq : articleMove = moveF := by
  funext i j F
  rw [move_image,articleMove]
  apply congrArg (fun h : Finset ℕ → Finset ℕ => F.image h)
  funext A
  simp only [pickMove, move_formula]

def articlePath (n : ℕ) := Relation.ReflTransGen
  (fun (F G : Finset (Finset ℕ)) =>
    ∃ i j : ℕ, 1 ≤ j ∧ j < i ∧ i ≤ n ∧ articleMove i j F = G)

def articleShifted (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ ⦃i j : ℕ⦄, 1 ≤ j → j < i → i ≤ n → articleMove i j F = F

def claim_2 : Prop :=
  ∀ n r : ℕ, 1 ≤ r → 2*r ≤ n → ∀ F : Finset (Finset ℕ),
    uniformFam n r F → meetsFam F →
    ∃ G, articlePath n F G ∧ articleShifted n G ∧ uniformFam n r G ∧ meetsFam G ∧ G.card = F.card

theorem prove_claim_2 : claim_2 := by
  unfold claim_2 articlePath articleShifted
  rw [articleMove_eq]
  exact fun n r _ _ => prove_proofStep3918_2 n r

def claim_19 : Prop :=
  ∀ n : ℕ, 2*3 < n → ∀ F : Finset (Finset ℕ), ofTypeK n F →
    (∀ i ∈ initialN n, ∀ j ∈ initialN n, ofTypeK n (articleMove i j F)) ∧
    (∀ G, articlePath n F G → articleShifted n G → G = modelK n)

theorem prove_claim_19 : claim_19 := by
  unfold claim_19 articlePath articleShifted
  rw [articleMove_eq]
  exact prove_proofStep3918_19

def claim_20 : Prop :=
  ∀ n r : ℕ, 2 ≤ r → 2*r < n → ∀ F : Finset (Finset ℕ), ofTypeH n r F →
    (∀ i ∈ initialN n, ∀ j ∈ initialN n, ofTypeH n r (articleMove i j F)) ∧
    (∀ G, articlePath n F G → articleShifted n G → G = modelH n r)

theorem prove_claim_20 : claim_20 := by
  unfold claim_20 articlePath articleShifted
  rw [articleMove_eq]
  exact prove_proofStep3918_20

def claim_4 : Prop :=
  ∀ n r : ℕ, 1 ≤ r → 2*r ≤ n → ∀ F : Finset (Finset ℕ),
    uniformFam n r F → articleShifted n F → meetsFam F →
    ∀ A ∈ F, ∃ k : ℕ, countAt A (2*k) = k

theorem prove_claim_4 : claim_4 := by
  unfold claim_4 articleShifted
  rw [articleMove_eq]
  intro n r hr hn F hu hs hi A ha
  obtain ⟨k,_,_,h,_⟩ := prove_proofStep3918_4 n r hr hn F hu hs hi A ha
  exact ⟨k,h⟩

def claim_24 : Prop :=
  ∀ n : ℕ, 2*3 < n → ∀ X ∈ layer (initialN n) 3, ∀ i ∈ initialN n, ∀ j ∈ initialN n,
    articleMove i j (triangle n X) = if scoreK X i ≤ scoreK X j then triangle n X
      else triangle n (swapS i j X)

theorem prove_claim_24 : claim_24 := by
  unfold claim_24
  rw [articleMove_eq]
  exact prove_reading_25.1

def claim_26 : Prop :=
  ∀ n : ℕ, 2*3 < n → ∀ i ∈ initialN n, ∀ j ∈ initialN n, j < i →
    ∀ F : Finset (Finset ℕ), uniformFam n 3 F → meetsFam F →
    ofTypeK n (articleMove i j F) → ofTypeK n F

theorem prove_claim_26 : claim_26 := by
  unfold claim_26
  rw [articleMove_eq]
  exact fun n hn i hi j hj _ => prove_reading_15 n hn i hi j hj

def claim_27 : Prop :=
  ∀ n r : ℕ, 2 ≤ r → 2*r < n → ∀ i ∈ initialN n, ∀ j ∈ initialN n, j < i →
    ∀ F : Finset (Finset ℕ), uniformFam n r F → meetsFam F →
    ofTypeH n r (articleMove i j F) → ofTypeH n r F

theorem prove_claim_27 : claim_27 := by
  unfold claim_27
  rw [articleMove_eq]
  exact fun n r hr hn i hi j hj _ => prove_reading_16 n r hr hn i hi j hj

end Audit.A4033

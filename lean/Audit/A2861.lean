import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

namespace Audit.A2861

open Filter

/-- Type of colors is arbitrary finite, encoded by its size. A pattern may be empty. -/
def regularFamily (G : Set (Set ℕ+)) : Prop :=
  ∀ (r : ℕ) (c : ℕ+ → Fin r), ∃ i : Fin r, ∃ A ∈ G, ∀ x ∈ A, c x = i

def claim_1 : Prop :=
  ∀ G : Set (Set ℕ+), regularFamily G ↔
    ∃ U : Ultrafilter ℕ+, ∀ A ∈ U, ∃ B ∈ G, B ⊆ A

theorem pickColour {α β : Type*} [Finite β] (U : Ultrafilter α) (c : α → β) :
    ∃ i, {x | c x = i} ∈ U := by
  obtain ⟨i, hi⟩ := Ultrafilter.eq_pure_of_finite (U.map c)
  refine ⟨i, ?_⟩
  change ({i} : Set β) ∈ U.map c
  rw [hi, Ultrafilter.mem_pure]
  rfl

theorem prove_claim_1 : claim_1 := by
  classical
  intro G
  constructor
  · intro h
    let S := {A : Set ℕ+ | ¬ ∃ B ∈ G, B ⊆ Aᶜ}
    have hfi (T : Finset (Set ℕ+)) (hT : (T : Set (Set ℕ+)) ⊆ S) :
        (⋂₀ (T : Set (Set ℕ+))).Nonempty := by
      by_contra hn
      have bad (x : ℕ+) : ∃ A : ↥T, x ∉ A.val := by
        by_contra! hx
        exact hn ⟨x, Set.mem_sInter.mpr fun A ha => hx ⟨A, ha⟩⟩
      choose f hf using bad
      let e := Fintype.equivFin ↥T
      obtain ⟨i,B,hB,hc⟩ := h _ (fun x => e (f x))
      apply hT (e.symm i).property
      refine ⟨B, hB, fun x hx => ?_⟩
      have he : f x = e.symm i := e.eq_symm_apply.mpr (hc x hx)
      rw [← he]
      exact hf x
    obtain ⟨U,hU⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty S hfi
    refine ⟨U, fun A hA => ?_⟩
    by_contra hn
    have hc : Aᶜ ∈ S := by
      change ¬ ∃ B ∈ G, B ⊆ (Aᶜ)ᶜ
      rw [compl_compl]
      exact hn
    exact (Ultrafilter.compl_mem_iff_notMem.mp (show Aᶜ ∈ U from hU hc)) hA
  · rintro ⟨U,hu⟩ r c
    obtain ⟨i,hi⟩ := pickColour U c
    obtain ⟨A,hA,ha⟩ := hu _ hi
    exact ⟨i, A, hA, fun _ hx => ha hx⟩

/-- Ordered tensor of the family of ultrafilters on the coordinate spaces.
    The head is the outermost ultrafilter. The empty tuple is the base case. -/
def uTensor : (k : ℕ) → (I : Fin k → Type*) →
    ((s : Fin k) → Ultrafilter (I s)) → Ultrafilter ((s : Fin k) → I s)
  | 0, _, _ => pure (fun i => Fin.elim0 i)
  | k + 1, I, U => (U 0).bind fun x =>
    (uTensor k (fun i => I i.succ) (fun i => U i.succ)).map (Fin.cons (α := I) x)

def coordMap {k : ℕ} {I : Fin k → Type*} {J : Fin k → Type*} (f : (i : Fin k) → I i → J i)
    (x : (i : Fin k) → I i) : (i : Fin k) → J i := fun i => f i (x i)

def claim_2 : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (I : Fin k → Type*) (J : Fin k → Type*) (U : (s : Fin k) → Ultrafilter (I s))
    (f : (s : Fin k) → I s → J s),
    uTensor k J (fun i => (U i).map (f i)) = (uTensor k I U).map (coordMap f)

theorem uTensor_maps (k : ℕ) (I : Fin k → Type*) (J : Fin k → Type*)
    (U : (s : Fin k) → Ultrafilter (I s)) (f : (s : Fin k) → I s → J s) :
    uTensor k J (fun i => (U i).map (f i)) = (uTensor k I U).map (coordMap f) := by
  induction k with
  | zero =>
    rw [uTensor, uTensor, Ultrafilter.map_pure]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    rw [uTensor, uTensor, ih (fun i => I i.succ) (fun i => J i.succ)
      (fun i => U i.succ) (fun i => f i.succ)]
    have he (x : I 0) :
        Fin.cons (α := J) (f 0 x) ∘ coordMap (I := fun i : Fin k => I i.succ)
           (J := fun i : Fin k => J i.succ) (fun i => f i.succ) =
        coordMap f ∘ Fin.cons (α := I) x := by
      funext y i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    apply Ultrafilter.ext
    intro S
    change {x | S ∈ ((uTensor k (fun i => I i.succ) (fun i => U i.succ)).map
      (coordMap (I := fun i : Fin k => I i.succ) (J := fun i : Fin k => J i.succ)
        (fun i => f i.succ))).map (Fin.cons (α := J) (f 0 x))} ∈ U 0 ↔
      {x | S ∈ ((uTensor k (fun i => I i.succ) (fun i => U i.succ)).map
        (Fin.cons (α := I) x)).map (coordMap f)} ∈ U 0
    simp only [Ultrafilter.map_map, he]

theorem prove_claim_2 : claim_2 := fun k _ => uTensor_maps k

/-- The underlying natural numbers are positive. In particular, d cannot be zero. -/
def apTerm (j : ℕ) (t : ℕ+ × ℕ+) : ℕ+ :=
  ⟨t.1.val + j * t.2.val, Nat.add_pos_left t.1.pos _⟩

def colouredAP (l : ℕ) : Prop :=
  ∀ (r : ℕ) (c : ℕ+ → Fin r), ∃ i : Fin r, ∃ a d : ℕ+, ∀ j < l, c (apTerm j (a,d)) = i

def apWitness (l : ℕ) : Prop :=
  ∃ W : Ultrafilter (ℕ+ × ℕ+), ∀ j < l, W.map (apTerm 0) = W.map (apTerm j)

def claim_3 : Prop := ∀ l : ℕ, 0 < l → (colouredAP l ↔ apWitness l)

def claim_4 : Prop := ∀ l : ℕ, 0 < l → colouredAP l

def sameSide (l : ℕ) (A : Set ℕ+) : Set (ℕ+ × ℕ+) :=
  {t | (∀ j < l, apTerm j t ∈ A) ∨ (∀ j < l, apTerm j t ∈ Aᶜ)}

theorem chooseAll {α : Type*} (U : Ultrafilter α) (l : ℕ) (P : ℕ → α → Prop)
    (h : ∀ j < l, {x | P j x} ∈ U) : ∃ x, ∀ j < l, P j x := by
  have hall : ∀ᶠ x in U, ∀ i : Fin l, P i.val x :=
    eventually_all.mpr fun i => h i.val i.isLt
  obtain ⟨x,hx⟩ := hall.exists
  exact ⟨x, fun j hj => hx ⟨j,hj⟩⟩

theorem prove_claim_3 : claim_3 := by
  classical
  intro l hl
  constructor
  · intro h
    have hfi (T : Finset (Set (ℕ+ × ℕ+)))
        (hT : (T : Set (Set (ℕ+ × ℕ+))) ⊆ Set.range (sameSide l)) :
        (⋂₀ (T : Set (Set (ℕ+ × ℕ+)))).Nonempty := by
      have hp (B : ↥T) : ∃ A, sameSide l A = B.val := hT B.property
      choose A hA using hp
      let f : ℕ+ → (↥T → Bool) := fun x B => decide (x ∈ A B)
      let e := Fintype.equivFin (↥T → Bool)
      obtain ⟨i,a,d,hc⟩ := h _ (fun x => e (f x))
      refine ⟨(a,d), Set.mem_sInter.mpr fun B hB => ?_⟩
      let b : ↥T := ⟨B, hB⟩
      have he (j : ℕ) (hj : j < l) : apTerm j (a,d) ∈ A b ↔ apTerm 0 (a,d) ∈ A b := by
        have hx := congrFun (e.injective ((hc j hj).trans (hc 0 hl).symm)) b
        simpa [f] using hx
      change (a,d) ∈ b.val
      rw [← hA b]
      by_cases h0 : apTerm 0 (a,d) ∈ A b
      · exact Or.inl fun j hj => (he j hj).mpr h0
      · exact Or.inr fun j hj h' => h0 ((he j hj).mp h')
    obtain ⟨W,hW⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty _ hfi
    refine ⟨W, fun j hj => Ultrafilter.eq_of_le ?_⟩
    intro A hA
    have hone : sameSide l A ∈ W := hW ⟨A,rfl⟩
    have ht : (apTerm j) ⁻¹' A ∈ W := hA
    change (apTerm 0) ⁻¹' A ∈ (W : Filter (ℕ+ × ℕ+))
    refine mem_of_superset (inter_mem ht hone) ?_
    rintro t ⟨hjt,ht' | ht'⟩
    · exact ht' 0 hl
    · exact (ht' j hj hjt).elim
  · rintro ⟨W,hw⟩ r c
    obtain ⟨i,hi⟩ := pickColour (W.map (apTerm 0)) c
    have hc (j : ℕ) (hj : j < l) : {x | c (apTerm j x) = i} ∈ W := by
      rw [hw j hj] at hi
      exact hi
    obtain ⟨⟨a,d⟩,hh⟩ := chooseAll W l (fun j t => c (apTerm j t) = i) hc
    exact ⟨i, a, d, hh⟩

def pseudo (U V : Ultrafilter ℕ+) : Ultrafilter ℕ+ :=
  U.bind fun n => V.map fun m => m + n

theorem memPseudo (U V : Ultrafilter ℕ+) (A : Set ℕ+) :
    A ∈ pseudo U V ↔ {n | {m | m + n ∈ A} ∈ V} ∈ U := Iff.rfl

theorem pseudo_assoc (U V W : Ultrafilter ℕ+) :
    pseudo (pseudo U V) W = pseudo U (pseudo V W) := by
  apply Ultrafilter.ext
  intro A
  change {x | {y | {z | z + (y + x) ∈ A} ∈ W} ∈ V} ∈ U ↔
    {x | {y | {z | z + y + x ∈ A} ∈ W} ∈ V} ∈ U
  simp only [add_assoc]

/-- Parameter k signifies k+1 inputs in all three operations below. -/
def uSum : (k : ℕ) → (Fin (k + 1) → Ultrafilter ℕ+) → Ultrafilter ℕ+
  | 0, U => U 0
  | k + 1, U => pseudo (U 0) (uSum k fun i => U i.succ)

def repeatSum (U : Ultrafilter ℕ+) (k : ℕ) : Ultrafilter ℕ+ := uSum k fun _ => U

def total {k : ℕ} (x : Fin (k + 1) → ℕ+) : ℕ+ :=
  ⟨∑ i, (x i).val, by rw [Fin.sum_univ_succ]; exact Nat.add_pos_left (x 0).pos _⟩

theorem total_cons {k : ℕ} (x : ℕ+) (y : Fin (k + 1) → ℕ+) :
    total (Fin.cons (α := fun _ => ℕ+) x y) = total y + x := by
  apply PNat.eq
  rw [PNat.add_coe]
  change (∑ i, (Fin.cons (α := fun _ => ℕ+) x y i).val) =
    (∑ i, (y i).val) + x.val
  rw [Fin.sum_univ_succ, add_comm]
  simp only [Fin.cons_zero, Fin.cons_succ]

def claim_5 : Prop :=
  ∀ (k : ℕ) (U : Fin (k + 1) → Ultrafilter ℕ+),
    uSum k U = (uTensor (k + 1) (fun _ => ℕ+) U).map total

theorem prove_claim_5 : claim_5 := by
  intro k
  induction k with
  | zero =>
    intro U
    rw [uSum, uTensor, uTensor]
    apply Ultrafilter.ext
    intro S
    change S ∈ U 0 ↔ {x | total (k := 0) (Fin.cons (α := fun _ => ℕ+) x (fun i => Fin.elim0 i)) ∈ S} ∈ U 0
    have h (x : ℕ+) : total (k := 0) (Fin.cons (α := fun _ => ℕ+) x (fun i => Fin.elim0 i)) = x := by
      apply PNat.eq
      simp [total]
    simp only [h, Set.ofPred_mem_eq]
  | succ k ih =>
    intro U
    rw [uSum, ih, uTensor]
    apply Ultrafilter.ext
    intro S
    let V := uTensor (k + 1) (fun _ => ℕ+) (fun i => U i.succ)
    change {x | {y | total y + x ∈ S} ∈ V} ∈ U 0 ↔
      {x | {y | total (Fin.cons (α := fun _ => ℕ+) x y) ∈ S} ∈ V} ∈ U 0
    simp only [total_cons]

theorem repeat_join (U : Ultrafilter ℕ+) (a b : ℕ) :
    pseudo (repeatSum U a) (repeatSum U b) = repeatSum U (a + b + 1) := by
  induction a with
  | zero => rw [zero_add]; rfl
  | succ a ih =>
    change pseudo (pseudo U (repeatSum U a)) _ = _
    rw [pseudo_assoc, ih, Nat.succ_add]
    rfl

def pairTotal {k : ℕ} (x : Fin (k + 1) → ℕ+ × ℕ+) : ℕ+ × ℕ+ :=
  (total (fun i => (x i).1), total (fun i => (x i).2))

theorem addTerms {k : ℕ} (x : Fin (k + 1) → ℕ+ × ℕ+) (j : ℕ) :
    total (fun i => apTerm j (x i)) = apTerm j (pairTotal x) := by
  apply PNat.eq
  change (∑ i, ((x i).1.val + j * (x i).2.val)) =
    (∑ i, (x i).1.val) + j * ∑ i, (x i).2.val
  rw [Finset.sum_add_distrib, Finset.mul_sum]

theorem term_images (W : Ultrafilter (ℕ+ × ℕ+)) (k j : ℕ) :
    repeatSum (W.map (apTerm j)) k =
    (uTensor (k + 1) (fun _ => ℕ+ × ℕ+) (fun _ => W)).map (fun x => apTerm j (pairTotal x)) := by
  have h := prove_claim_2 (k + 1) (Nat.succ_pos k) (fun _ => ℕ+ × ℕ+) (fun _ => ℕ+)
    (fun _ => W) (fun _ => apTerm j)
  unfold repeatSum
  rw [prove_claim_5, h, Ultrafilter.map_map]
  congr 1
  funext x
  exact addTerms x j

/-- The first block gives k', the middle tensor gives all progressions
    simultaneously, and the last block supplies k. -/
theorem merge_cells (l : ℕ) (W : Ultrafilter (ℕ+ × ℕ+))
    (hw : ∀ j < l, W.map (apTerm 0) = W.map (apTerm j))
    (P S : Ultrafilter ℕ+) (n : ℕ) (C : Set ℕ+)
    (hV : C ∈ pseudo (pseudo P (repeatSum (W.map (apTerm 0)) n)) S)
    (hU : C ∈ pseudo (pseudo P (repeatSum (W.map (apTerm l)) n)) S) :
    ∃ a d : ℕ+, ∀ j < l + 1, apTerm j (a,d) ∈ C := by
  let Γ : Set ℕ+ := {x | {y | y + x ∈ C} ∈ S}
  let D (j : ℕ) : Set ℕ+ := {z | {x | x + z ∈ Γ} ∈ repeatSum (W.map (apTerm j)) n}
  have hv : D 0 ∈ P := hV
  have hu : D l ∈ P := hU
  obtain ⟨z,hz0,hzl⟩ := Ultrafilter.nonempty_of_mem
    (show D 0 ∩ D l ∈ P from inter_mem hv hu)
  let T := uTensor (n + 1) (fun _ => ℕ+ × ℕ+) (fun _ => W)
  have hmid (j : ℕ) (hj : j < l + 1) : {x | apTerm j (pairTotal x) + z ∈ Γ} ∈ T := by
    have h : {x | x + z ∈ Γ} ∈ repeatSum (W.map (apTerm j)) n := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj'|rfl
      · rw [← hw j hj']
        exact hz0
      · exact hzl
    rw [term_images] at h
    exact h
  obtain ⟨x,hx⟩ := chooseAll T (l + 1) (fun j x => apTerm j (pairTotal x) + z ∈ Γ) hmid
  obtain ⟨y,hy⟩ := chooseAll S (l + 1) (fun j y => y + (apTerm j (pairTotal x) + z) ∈ C) hx
  refine ⟨y + z + (pairTotal x).1, (pairTotal x).2, fun j hj => ?_⟩
  have he : apTerm j (y + z + (pairTotal x).1, (pairTotal x).2) =
      y + (apTerm j (pairTotal x) + z) := by
    apply PNat.eq
    change y.val + z.val + (pairTotal x).1.val + j * (pairTotal x).2.val =
      y.val + ((pairTotal x).1.val + j * (pairTotal x).2.val + z.val)
    omega
  exact he.symm ▸ hy j hj

/-- Indices 0 through r represent the r+1 sums Z₁ through Zᵣ₊₁. -/
theorem extendAP {l : ℕ} (hl : 0 < l) (ih : colouredAP l) : colouredAP (l + 1) := by
  classical
  obtain ⟨W,hw⟩ := (prove_claim_3 l hl).mp ih
  intro r c
  let U := W.map (apTerm l)
  let V := W.map (apTerm 0)
  let Z (s : Fin (r + 1)) := pseudo (repeatSum U s.val) (repeatSum V (r - s.val))
  choose f hf using fun s => pickColour (Z s) c
  obtain ⟨a,b,hab,hf'⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hwit : ∃ p q : Fin (r + 1), p < q ∧ f p = f q := by
    rcases lt_or_gt_of_ne hab with h|h
    · exact ⟨a,b,h,hf'⟩
    · exact ⟨b,a,h,hf'.symm⟩
  obtain ⟨p,q,hpq,he⟩ := hwit
  let n := q.val - p.val - 1
  have hlt : p.val < q.val := hpq
  have h₁ : n + (r - q.val) + 1 = r - p.val := by unfold n; omega
  have h₂ : p.val + n + 1 = q.val := by unfold n; omega
  refine ⟨f p, merge_cells l W hw (repeatSum U p.val) (repeatSum V (r - q.val)) n
    {x | c x = f p} ?_ ?_⟩
  · rw [pseudo_assoc, repeat_join, h₁]
    exact hf p
  · rw [repeat_join, h₂, he]
    exact hf q

theorem prove_claim_4 : claim_4 := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base =>
    intro r c
    refine ⟨c (apTerm 0 (1,1)), 1, 1, fun j hj => ?_⟩
    rw [show j = 0 by omega]
  | succ l hl ih => exact extendAP hl ih

/-- The tensor in two coordinates, using ordinary pairs instead of dependent tuples. -/
def pairTensor {I J : Type*} (U : Ultrafilter I) (V : Ultrafilter J) : Ultrafilter (I × J) :=
  U.bind fun i => V.map fun j => (i,j)

def claim_6 : Prop :=
  (∀ (I : Type*) (J : Type*) (K : Type*) (U : Ultrafilter I)
     (V : Ultrafilter J) (W : Ultrafilter K),
    (pairTensor (pairTensor U V) W).map (Equiv.prodAssoc I J K) =
      pairTensor U (pairTensor V W)) ∧
  (∃ (I J : Type) (U : Ultrafilter I) (V : Ultrafilter J),
    (pairTensor U V).map Prod.swap ≠ pairTensor V U)

def claim_7 : Prop :=
  (∀ U V W : Ultrafilter ℕ+, pseudo (pseudo U V) W = pseudo U (pseudo V W)) ∧
  (∃ U V : Ultrafilter ℕ+, pseudo U V ≠ pseudo V U)

/-- The ranges [2·4^k,4·4^k) separate the two possible orders of limits. -/
theorem noncommuting_sums : ∃ U V : Ultrafilter ℕ+, pseudo U V ≠ pseudo V U := by
  let W := Ultrafilter.of (atTop : Filter ℕ)
  have gt (n : ℕ) : {m | n < m} ∈ W :=
    Ultrafilter.of_le (atTop : Filter ℕ) (eventually_gt_atTop n)
  let f := fun n : ℕ => (⟨4 ^ n, Nat.pow_pos (by decide)⟩ : ℕ+)
  let g := fun n : ℕ => (⟨2 * 4 ^ n, Nat.mul_pos (by decide) (Nat.pow_pos (by decide))⟩ : ℕ+)
  let S := {t : ℕ+ | ∃ k : ℕ, 2 * 4 ^ k ≤ t.val ∧ t.val < 4 * 4 ^ k}
  have hfg : S ∈ pseudo (W.map f) (W.map g) := by
    change {n | {m | g m + f n ∈ S} ∈ W} ∈ W
    refine Filter.univ_mem' fun n => ?_
    change {m | g m + f n ∈ S} ∈ (W : Filter ℕ)
    refine mem_of_superset (gt n) fun m hm => ⟨m, ?_⟩
    change 2 * 4 ^ m ≤ 2 * 4 ^ m + 4 ^ n ∧ 2 * 4 ^ m + 4 ^ n < 4 * 4 ^ m
    have h := Nat.pow_le_pow_right (n := 4) (by decide) (le_of_lt (show n < m from hm))
    have hpos : 0 < 4 ^ m := Nat.pow_pos (by decide)
    exact ⟨Nat.le_add_right _ _, by omega⟩
  have hgf : Sᶜ ∈ pseudo (W.map g) (W.map f) := by
    change {n | {m | f m + g n ∈ Sᶜ} ∈ W} ∈ W
    refine Filter.univ_mem' fun n => ?_
    change {m | f m + g n ∈ Sᶜ} ∈ (W : Filter ℕ)
    refine mem_of_superset (gt n) ?_
    rintro m hm ⟨k,hlo,hhi⟩
    change 2 * 4 ^ k ≤ 4 ^ m + 2 * 4 ^ n at hlo
    change 4 ^ m + 2 * 4 ^ n < 4 * 4 ^ k at hhi
    have h := Nat.pow_le_pow_right (n := 4) (by decide) (show n + 1 ≤ m from hm)
    rw [Nat.pow_succ] at h
    have hp : 0 < 4 ^ n := Nat.pow_pos (by decide)
    by_cases hkm : k < m
    · have he := Nat.pow_le_pow_right (n := 4) (by decide) (show k + 1 ≤ m from hkm)
      rw [Nat.pow_succ] at he
      omega
    · have he := Nat.pow_le_pow_right (n := 4) (by decide) (le_of_not_gt hkm)
      omega
  refine ⟨W.map f, W.map g, fun h => ?_⟩
  rw [h] at hfg
  exact Ultrafilter.compl_mem_iff_notMem.mp hgf hfg

theorem prove_claim_7 : claim_7 := ⟨pseudo_assoc, noncommuting_sums⟩

theorem prove_claim_6 : claim_6 := by
  constructor
  · intro I J K U V W
    apply Ultrafilter.ext
    intro S
    rfl
  · obtain ⟨U,V,h⟩ := noncommuting_sums
    refine ⟨ℕ+, ℕ+, U, V, fun he => h ?_⟩
    apply Ultrafilter.ext
    intro A
    have hh := congrArg (fun F : Ultrafilter (ℕ+ × ℕ+) => {p | p.2 + p.1 ∈ A} ∈ F) he
    change ({x | {y | x + y ∈ A} ∈ V} ∈ U) = ({x | {y | y + x ∈ A} ∈ U} ∈ V) at hh
    rw [memPseudo, memPseudo, ← hh]
    simp only [add_comm]

end Audit.A2861

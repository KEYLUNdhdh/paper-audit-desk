import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4030

open Finset
open scoped BigOperators

variable {F : Type} [Field F] [DecidableEq F] [Fintype F]

def subsetsS (k : ℕ) (b : F) (D : Finset F) : Finset (Finset F) :=
  (D.powersetCard k).filter (fun s => ∑ x ∈ s, x = b)

def numS (k : ℕ) (b : F) (D : Finset F) : ℕ := (subsetsS k b D).card

def fullS (F : Type) [Fintype F] : Finset F := univ

def nzS (F : Type) [Field F] [DecidableEq F] [Fintype F] : Finset F := (fullS F).erase 0

def twoS (F : Type) [Field F] [DecidableEq F] [Fintype F] : Finset F := (nzS F).erase 1

noncomputable def tuplesS (k : ℕ) (b : F) (D : Finset F) : ℕ :=
  ∑ s ∈ subsetsS k b D, Fintype.card (Fin k ≃ ↥s)

omit [Fintype F] in
theorem memSubsetsS {k : ℕ} {b : F} {D s : Finset F} :
    s ∈ subsetsS k b D ↔ (s ⊆ D ∧ s.card = k) ∧ ∑ x ∈ s, x = b := by
  rw [subsetsS,mem_filter,mem_powersetCard]

omit [Fintype F] in
theorem tuplesSN (k : ℕ) (b : F) (D : Finset F) :
    tuplesS k b D = k.factorial * numS k b D := by
  unfold tuplesS numS
  calc
    _ = ∑ _s ∈ subsetsS k b D, k.factorial := by
      refine sum_congr rfl fun s hs => ?_
      rw [Fintype.card_equiv (equivFinOfCardEq (memSubsetsS.mp hs).1.2).symm,Fintype.card_fin]
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

def claim_1 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ (D : Finset F) (k : ℕ) (b : F), 1 ≤ k → k ≤ D.card →
    tuplesS k b D = k.factorial * numS k b D

theorem prove_claim_1 : claim_1 := fun _ _ _ _ D k b _ _ => tuplesSN k b D

theorem allCountsS (D : Finset F) (k : ℕ) :
    ∑ b : F, numS k b D = D.card.choose k := by
  unfold numS subsetsS
  rw [sum_card_fiberwise_eq_card_filter (D.powersetCard k) univ (fun s => ∑ x ∈ s, x)]
  simp [card_powersetCard]

omit [Fintype F] in
theorem zeroCountS (D : Finset F) (b : F) :
    numS 0 b D = if b = 0 then 1 else 0 := by
  rw [numS,subsetsS,powersetCard_zero,filter_singleton]
  simp only [sum_empty,eq_comm (a := (0:F))]
  split <;> simp

theorem qSizeS (F : Type) [Field F] [DecidableEq F] [Fintype F] :
    (fullS F).card = Fintype.card F ∧ (nzS F).card = Fintype.card F - 1 ∧
      (twoS F).card = Fintype.card F - 2 := by
  simp [twoS,nzS,fullS,card_erase_of_mem,one_ne_zero,Nat.sub_sub]

omit [Fintype F] in
theorem countIncS (D : Finset F) (k : ℕ) (b a : F) (ha : a ∈ D) :
    ((subsetsS (k+1) b D).filter (fun s => a ∈ s)).card = numS k (b-a) (D.erase a) := by
  refine card_bij' (fun s _ => s.erase a) (fun t _ => insert a t) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hs,has⟩ := mem_filter.mp hs
    obtain ⟨⟨hD,hk⟩,hb⟩ := memSubsetsS.mp hs
    exact memSubsetsS.mpr ⟨⟨erase_subset_erase a hD,by rw [card_erase_of_mem has,hk,Nat.add_sub_cancel]⟩,
      eq_sub_iff_add_eq.mpr ((s.sum_erase_add (fun x => x) has).trans hb)⟩
  · intro t ht
    obtain ⟨⟨hD,hk⟩,hb⟩ := memSubsetsS.mp ht
    obtain ⟨hD,hat⟩ := subset_erase.mp hD
    refine mem_filter.mpr ⟨memSubsetsS.mpr ⟨⟨insert_subset ha hD,by rw [card_insert_of_notMem hat,hk]⟩,?_⟩,
      mem_insert_self _ _⟩
    rw [sum_insert hat,hb,add_sub_cancel]
  · exact fun _ hs => insert_erase (mem_filter.mp hs).2
  exact fun _ ht => erase_insert (subset_erase.mp (memSubsetsS.mp ht).1.1).2

omit [Fintype F] in
theorem countOutS (D : Finset F) (k : ℕ) (b a : F) :
    ((subsetsS k b D).filter (fun s => a ∉ s)).card = numS k b (D.erase a) := by
  apply congrArg Finset.card
  ext s
  rw [mem_filter,memSubsetsS,memSubsetsS,subset_erase]
  tauto

omit [Fintype F] in
theorem numEraseS (D : Finset F) (k : ℕ) (b a : F) (ha : a ∈ D) :
    numS (k+1) b D = numS (k+1) b (D.erase a) + numS k (b-a) (D.erase a) := by
  rw [← countIncS D k b a ha,← countOutS]
  exact ((card_filter_add_card_filter_not (s := subsetsS (k+1) b D) (fun s => a ∈ s)).symm.trans (add_comm _ _))

omit [Fintype F] in
theorem countAffineS (D : Finset F) (k : ℕ) (b a c : F) (e : F ≃ F)
    (ha : a ≠ 0) (he : ∀ x, e x = a*x+c) :
    numS k b D = numS k (a*b+(k:F)*c) (D.map e.toEmbedding) := by
  have key (s : Finset F) : s.map e.toEmbedding ∈ subsetsS k (a*b+(k:F)*c) (D.map e.toEmbedding) ↔
      s ∈ subsetsS k b D := by
    rw [memSubsetsS,memSubsetsS,map_subset_map,card_map,sum_map]
    simp only [Equiv.toEmbedding_apply,he,sum_add_distrib,sum_const,nsmul_eq_mul]
    rw [← Finset.mul_sum s (fun x => x) a]
    by_cases hs : s.card = k
    · simp [hs,ha]
    simp [hs]
  refine card_bij (fun s _ => s.map e.toEmbedding) (fun s hs => (key s).mpr hs)
    (fun _ _ _ _ h => map_injective _ h) ?_
  intro t ht
  have hmap : (t.map e.symm.toEmbedding).map e.toEmbedding = t := by
    ext x
    simp
  exact ⟨_,(key _).mp (hmap.symm ▸ ht : (t.map e.symm.toEmbedding).map e.toEmbedding ∈ _),hmap⟩

theorem fullMoveS (k : ℕ) (b c : F) :
    numS k b (fullS F) = numS k (b-(k:F)*c) (fullS F) := by
  have h := countAffineS (fullS F) k b 1 (-c) (Equiv.addRight (-c)) one_ne_zero
    (fun x => by simp)
  simpa [fullS,sub_eq_add_neg] using h

theorem omitMoveS (k : ℕ) (b c : F) :
    numS k b ((fullS F).erase c) = numS k (b-(k:F)*c) (nzS F) := by
  have h := countAffineS ((fullS F).erase c) k b 1 (-c) (Equiv.addRight (-c))
    one_ne_zero (fun x => by simp)
  have he : ((fullS F).erase c).map (Equiv.addRight (-c)).toEmbedding = nzS F := by
    ext x
    simp [nzS,fullS]
  rw [he] at h
  simpa [sub_eq_add_neg] using h

theorem countScaleS (D : Finset F) (hD : D = fullS F ∨ D = nzS F) (k : ℕ) {b : F} (hb : b ≠ 0) :
    numS k b D = numS k 1 D := by
  have h := countAffineS D k 1 b 0 (Equiv.mulRight₀ b hb) hb
    (fun x => by simp [mul_comm])
  have he : D.map (Equiv.mulRight₀ b hb).toEmbedding = D := by
    rcases hD with rfl | rfl
    · simp [fullS]
    ext x
    simp [nzS,fullS]
  simpa [he] using h.symm

def claim_2 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ (D : Finset F) (k : ℕ) (b : F), b ≠ 0 → (D = fullS F ∨ D = nzS F) →
      tuplesS k b D = tuplesS k 1 D

theorem prove_claim_2 : claim_2 := by
  intro F _ _ _ D k b hb hD
  rw [tuplesSN,tuplesSN,countScaleS _ hD _ hb]

theorem tupleSplitS (k : ℕ) (b c : F) :
    tuplesS (k+1) b (fullS F) =
    tuplesS (k+1) (b - (k+1:F)*c) (nzS F) + (k+1)*tuplesS k (b - (k+1:F)*c) (nzS F) := by
  rw [tuplesSN,tuplesSN,tuplesSN,fullMoveS _ b c,
    numEraseS (fullS F) _ _ 0 (by simp [fullS]),sub_zero,Nat.cast_add,Nat.cast_one,
    Nat.factorial_succ,mul_add,nzS]
  simp only [mul_assoc]

def proofStep3922_3 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ (k : ℕ) (b c : F), 1 ≤ k → k ≤ Fintype.card F →
      tuplesS k b (fullS F) =
      tuplesS k (b-c*(k:F)) (nzS F) + k*tuplesS (k-1) (b-c*(k:F)) (nzS F)

theorem prove_proofStep3922_3 : proofStep3922_3 := by
  intro F _ _ _ k b c hk _
  cases k with
  | zero => omega
  | succ k =>
    rw [mul_comm c,Nat.cast_succ,Nat.succ_sub_one]
    exact tupleSplitS k b c

theorem totalSubsetsS (D : Finset F) (hD : D = fullS F ∨ D = nzS F) (k : ℕ) :
    D.card.choose k = (Fintype.card F - 1)*numS k 1 D + numS k 0 D := by
  rw [← allCountsS,← sum_erase_add _ _ (mem_univ (0:F))]
  congr 1
  calc
    _ = ∑ _x ∈ (univ : Finset F).erase 0, numS k 1 D :=
      sum_congr rfl fun x hx => countScaleS D hD k (mem_erase.mp hx).1
    _ = _ := by rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ]

theorem totalTuplesS (D : Finset F) (hD : D = fullS F ∨ D = nzS F) (k : ℕ) :
    D.card.descFactorial k = (Fintype.card F-1)*tuplesS k 1 D + tuplesS k 0 D := by
  rw [Nat.descFactorial_eq_factorial_mul_choose,totalSubsetsS D hD,tuplesSN,tuplesSN]
  ring

def claim_4 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card F →
    tuplesS k 1 (fullS F) = tuplesS k 1 (nzS F) + k*tuplesS (k-1) 1 (nzS F) ∧
    tuplesS k 0 (fullS F) = tuplesS k 0 (nzS F) + k*tuplesS (k-1) 0 (nzS F) ∧
    (Fintype.card F).descFactorial k =
      (Fintype.card F - 1)*tuplesS k 1 (fullS F) + tuplesS k 0 (fullS F) ∧
    (Fintype.card F - 1).descFactorial k =
      (Fintype.card F - 1)*tuplesS k 1 (nzS F) + tuplesS k 0 (nzS F)

theorem prove_claim_4 : claim_4 := by
  intro F _ _ _ k hk hq
  have h (b : F) := prove_proofStep3922_3 F k b 0 hk hq
  simp only [zero_mul,sub_zero] at h
  refine ⟨h 1,h 0,?_,?_⟩
  · simpa only [(qSizeS F).1] using totalTuplesS (fullS F) (.inl rfl) k
  simpa only [(qSizeS F).2.1] using totalTuplesS (nzS F) (.inr rfl) k

theorem uniformFullS {p : ℕ} [CharP F p] {k : ℕ} (hp : ¬ p ∣ k) (b : F) :
    numS k b (fullS F) = numS k 0 (fullS F) := by
  have hn : (k:F) ≠ 0 := mt (CharP.cast_eq_zero_iff F p k).mp hp
  rw [fullMoveS k b (b/k),mul_div_cancel₀ _ hn,sub_self]

theorem averageFullS {p : ℕ} [CharP F p] {k : ℕ} (hp : ¬ p ∣ k) (b : F) :
    Fintype.card F * numS k b (fullS F) = (Fintype.card F).choose k := by
  rw [← (qSizeS F).1,← allCountsS]
  rewrite [uniformFullS hp]
  simp_rw [uniformFullS hp]
  rw [sum_const,smul_eq_mul]
  rfl

theorem distinguishedS {p : ℕ} [CharP F p] {k : ℕ} (hp : p ∣ k+1) (b : F) :
    (k+1) * numS (k+1) b (fullS F) = Fintype.card F * numS k b (nzS F) := by
  let S := subsetsS (k+1) b (fullS F)
  have h (s : Finset F) (hs : s ∈ S) : ∑ x : F, (if x ∈ s then 1 else 0 : ℕ) = k+1 := by
    rw [sum_boole]
    simpa using (memSubsetsS.mp hs).1.2
  have hx (x : F) : ∑ s ∈ S, (if x ∈ s then 1 else 0 : ℕ) = numS k b (nzS F) := by
    rw [sum_boole,Nat.cast_id]
    change ((subsetsS (k+1) b (fullS F)).filter (fun s => x ∈ s)).card = _
    rw [countIncS _ _ _ _ (by simp [fullS]),omitMoveS]
    have he := (CharP.cast_eq_zero_iff F p (k+1)).mpr hp
    rw [show b-x-(k:F)*x = b-((k+1:ℕ):F)*x by push_cast;ring,he,zero_mul,sub_zero]
  calc
    _ = ∑ _s ∈ S, (k+1) := by rw [sum_const,smul_eq_mul,mul_comm];rfl
    _ = ∑ s ∈ S, ∑ x : F, (if x ∈ s then 1 else 0 : ℕ) :=
      sum_congr rfl fun s hs => (h s hs).symm
    _ = _ := by rw [sum_comm];simp_rw [hx];rw [sum_const,smul_eq_mul,card_univ]

theorem tuplesDistS {p : ℕ} [CharP F p] {k : ℕ} (hp : p ∣ k) (hk : 0 < k) (b : F) :
    tuplesS k b (fullS F) = Fintype.card F * tuplesS (k-1) b (nzS F) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [tuplesSN,Nat.factorial_succ,Nat.succ_sub_one,tuplesSN,
      mul_comm (k+1),mul_assoc,distinguishedS hp]
    ring

def claim_5 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ (k : ℕ) (b : F), 1 ≤ k → k ≤ Fintype.card F →
    (¬ p ∣ k → tuplesS k b (fullS F) = tuplesS k 0 (fullS F) ∧
      (tuplesS k b (fullS F) : ℚ) = ((Fintype.card F).descFactorial k : ℚ) / Fintype.card F) ∧
    (p ∣ k → tuplesS k b (fullS F) = Fintype.card F * tuplesS (k-1) b (nzS F))

theorem prove_claim_5 : claim_5 := by
  intro F _ _ _ p _ k b hk _
  refine ⟨fun hp => ?_,fun hp => tuplesDistS hp hk b⟩
  refine ⟨by rw [tuplesSN,tuplesSN,uniformFullS hp],?_⟩
  rw [eq_div_iff (by positivity),tuplesSN,Nat.descFactorial_eq_factorial_mul_choose,← averageFullS hp b]
  push_cast
  ring

noncomputable def diffS (F : Type) [Field F] [DecidableEq F] [Fintype F] (k : ℕ) : ℤ :=
  (tuplesS k 1 (nzS F):ℤ) - tuplesS k 0 (nzS F)

theorem diffZeroS (F : Type) [Field F] [DecidableEq F] [Fintype F] : diffS F 0 = -1 := by
  simp [diffS,tuplesSN,zeroCountS]

theorem diffRecS (F : Type) [Field F] [DecidableEq F] [Fintype F] {p : ℕ} [CharP F p]
    (k : ℕ) :
    diffS F (k+1) = (if p ∣ k+1 then (Fintype.card F:ℤ) - (k+1:ℤ) else -(k+1:ℤ)) * diffS F k := by
  have ht (b : F) : (tuplesS (k+1) b (fullS F):ℤ) =
      tuplesS (k+1) b (nzS F) + (k+1:ℤ)*tuplesS k b (nzS F) := by
    have h := tupleSplitS k b 0
    simp only [mul_zero,sub_zero] at h
    exact_mod_cast h
  unfold diffS
  split
  next h =>
    have e (b : F) : (tuplesS (k+1) b (fullS F):ℤ) =
        (Fintype.card F:ℤ) * tuplesS k b (nzS F) := by
      exact_mod_cast tuplesDistS h (by omega) b
    linear_combination e 1 - e 0 - ht 1 + ht 0
  next h =>
    have e : (tuplesS (k+1) 1 (fullS F):ℤ) = tuplesS (k+1) 0 (fullS F) := by
      rw [tuplesSN,tuplesSN,uniformFullS h]
    linear_combination e - ht 1 + ht 0

omit [DecidableEq F] in
theorem fieldFactsS (F : Type) [Field F] [Fintype F] (p : ℕ) [CharP F p] :
    p.Prime ∧ p ∣ Fintype.card F ∧ p ≤ Fintype.card F := by
  obtain ⟨n,hp,h⟩ := FiniteField.card F p
  have hd : p ∣ Fintype.card F := by rw [h]; exact dvd_pow_self _ (ne_of_gt n.pos)
  exact ⟨hp,hd,Nat.le_of_dvd Fintype.card_pos hd⟩

theorem qPosS (F : Type) [Field F] [Fintype F] : 0 < Fintype.card F := Fintype.card_pos

def claim_6 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ k : ℕ, 0 < k → k ≤ Fintype.card F - 1 →
      (Fintype.card F:ℤ) * tuplesS k 0 (nzS F) =
      ((Fintype.card F - 1).descFactorial k:ℤ) - ((Fintype.card F:ℤ) - 1)*diffS F k

theorem prove_claim_6 : claim_6 := by
  intro F _ _ _ k _ _
  have hh := congrArg Nat.cast (α := ℕ) (β := ℤ) (totalTuplesS (nzS F) (.inr rfl) k)
  rw [(qSizeS F).2.1,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (qPosS F),Nat.cast_one] at hh
  rw [hh,diffS]
  ring

def claim_7 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    diffS F 0 = -1 ∧ diffS F 1 = 1 ∧
    ∀ k : ℕ, 2 ≤ k → k ≤ Fintype.card F - 1 →
    (¬ p ∣ k → diffS F k = -(k:ℤ)*diffS F (k-1)) ∧
    (p ∣ k → diffS F k = ((Fintype.card F:ℤ) - k)*diffS F (k-1))

theorem prove_claim_7 : claim_7 := by
  intro F _ _ _ p _
  refine ⟨diffZeroS F,?_,?_⟩
  · have h := diffRecS F (p := p) 0
    simpa [(fieldFactsS F p).1.not_dvd_one,diffZeroS] using h
  rintro (_|k) hk hq
  · omega
  rw [diffRecS F (p := p) k,Nat.cast_succ,Nat.succ_sub_one]
  exact ⟨fun hp => by rw [ite_eq_right hp],fun hp => by rw [ite_eq_left hp]⟩

theorem chooseStepS (q p k : ℕ) (hd : p ∣ q) (h : p ∣ k+1) (hk : k+1 ≤ q) :
    ((q/p-1).choose (k/p+1):ℤ)*(k+1:ℤ) =
      ((q:ℤ)-(k+1:ℤ))*((q/p-1).choose (k/p):ℤ) := by
  have a : (k+1)/p = k/p+1 := by rw [Nat.succ_div,ite_eq_left h]
  have b : k/p+1 ≤ q/p := a ▸ Nat.div_le_div_right hk
  have c := congrArg (fun t : ℕ => (t:ℤ)) (Nat.choose_succ_right_eq (q/p-1) (k/p))
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_sub (by omega : k/p ≤ q/p-1),
    Nat.cast_sub (Nat.le_trans (Nat.succ_pos (k/p)) b),Nat.cast_one] at c
  have d : (k+1:ℤ) = (p:ℤ)*((k/p:ℕ)+1:ℤ) := by
    have he := Nat.mul_div_cancel' h
    rw [a] at he
    exact_mod_cast he.symm
  have e : (q:ℤ) = (p:ℤ)*(↑(q/p):ℤ) := by exact_mod_cast (Nat.mul_div_cancel' hd).symm
  rw [d,e]
  linear_combination (p:ℤ) * c

theorem diffClosedS (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p]
    (k : ℕ) (hk : k ≤ Fintype.card F) :
    diffS F k = -(-1:ℤ)^(k+k/p)*k.factorial*((Fintype.card F/p-1).choose (k/p):ℤ) := by
  induction k with
  | zero => simp [diffZeroS]
  | succ k ih =>
    rw [diffRecS F (p := p),ih (by omega),Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.succ_div]
    by_cases hp : p ∣ k+1
    · rw [ite_eq_left hp,ite_eq_left hp,
        show k+1+(k/p+1)=k+k/p+2 by omega,pow_add _ _ 2]
      have hh := chooseStepS _ _ _ (fieldFactsS F p).2.1 hp hk
      linear_combination (-1:ℤ)^(k+k/p)*k.factorial*hh
    rw [ite_eq_right hp,ite_eq_right hp,add_zero,show k+1+k/p=k+k/p+1 by omega,pow_succ (-1:ℤ)]
    ring

def claim_8 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ k : ℕ, k ≤ Fintype.card F - 1 →
      diffS F k = -(-1:ℤ)^(k+k/p)*k.factorial*((Fintype.card F/p-1).choose (k/p):ℤ)

theorem prove_claim_8 : claim_8 := by
  intro F _ _ _ p _ k hk
  exact diffClosedS F p k (by omega)

def vS (b : F) : ℤ := if b = 0 then (Fintype.card F:ℤ)-1 else -1

def sigS (q p k : ℕ) : ℤ := (-1:ℤ)^(k+k/p)*((q/p-1).choose (k/p):ℤ)

theorem balanceS (D : Finset F) (hD : D = fullS F ∨ D = nzS F) (k : ℕ) (b : F) :
    (Fintype.card F:ℤ) * tuplesS k b D = (D.card.descFactorial k:ℤ) -
      vS b*((tuplesS k 1 D:ℤ)-tuplesS k 0 D) := by
  have h := congrArg (fun t : ℕ => (t:ℤ)) (totalTuplesS D hD k)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (qPosS F),Nat.cast_one] at h
  rw [h,vS]
  split
  next hb => rw [hb];ring
  next hb => rw [prove_claim_2 F D k b hb hD];ring

theorem tupleNzFormS (k : ℕ) (b : F) :
    (Fintype.card F:ℤ) * tuplesS k b (nzS F) = ((Fintype.card F-1).descFactorial k:ℤ) -
      vS b*diffS F k := by
  simpa only [diffS,(qSizeS F).2.1] using balanceS (nzS F) (.inr rfl) k b

theorem tupleFullFormS (k : ℕ) (b : F) (hk : 0 < k) :
    (Fintype.card F:ℤ) * tuplesS k b (fullS F) = ((Fintype.card F).descFactorial k:ℤ) -
      vS b*(diffS F k + (k:ℤ)*diffS F (k-1)) := by
  rw [balanceS _ (.inl rfl),(qSizeS F).1,diffS,diffS]
  cases k with
  | zero => omega
  | succ k =>
    have h (x : F) := tupleSplitS k x 0
    simp only [mul_zero,sub_zero] at h
    rw [h 0,h 1,Nat.succ_sub_one]
    push_cast
    ring

def claim_9 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ (k : ℕ) (b : F), 1 ≤ k → k ≤ Fintype.card F →
    (Fintype.card F:ℤ)*tuplesS k b (nzS F) = ((Fintype.card F-1).descFactorial k:ℤ) - vS b*diffS F k ∧
    (Fintype.card F:ℤ)*tuplesS k b (fullS F) = ((Fintype.card F).descFactorial k:ℤ) -
      vS b*(diffS F k + (k:ℤ)*diffS F (k-1))

theorem prove_claim_9 : claim_9 :=
  fun _ _ _ _ k b hk _ => ⟨tupleNzFormS k b,tupleFullFormS k b hk⟩

theorem nzFormS (p : ℕ) [CharP F p] (k : ℕ) (b : F) (hk : k ≤ Fintype.card F) :
    (Fintype.card F:ℤ)*numS k b (nzS F) =
      ((Fintype.card F-1).choose k:ℤ)+vS b*sigS (Fintype.card F) p k := by
  have h := tupleNzFormS k b
  rw [tuplesSN,diffClosedS F p k hk,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul,Nat.cast_mul] at h
  unfold sigS
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R := ℤ) |>.mpr (Nat.factorial_ne_zero k))
  linear_combination h

def claim_10 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ (k : ℕ) (b : F), 1 ≤ k → k ≤ Fintype.card F - 1 →
    (Fintype.card F:ℤ)*numS k b (nzS F) =
      ((Fintype.card F-1).choose k:ℤ)+(-1:ℤ)^(k+k/p)*vS b*((Fintype.card F/p-1).choose (k/p):ℤ)

theorem prove_claim_10 : claim_10 := by
  intro F _ _ _ p _ k b _ hk
  rw [nzFormS p k b (by omega),sigS]
  ring

theorem fullFormS (p : ℕ) [CharP F p] {k : ℕ} (b : F) (hk : k ≤ Fintype.card F) (hd : p ∣ k) :
    (Fintype.card F:ℤ)*numS k b (fullS F) =
      ((Fintype.card F).choose k:ℤ)+(-1:ℤ)^(k+k/p)*vS b*((Fintype.card F/p).choose (k/p):ℤ) := by
  cases k with
  | zero =>
    rw [zeroCountS,vS]
    split <;> simp
  | succ k =>
    have hq := Nat.sub_add_cancel (qPosS F)
    have hp := fieldFactsS F p
    have hr := Nat.sub_add_cancel (Nat.div_pos hp.2.2 hp.1.pos)
    have hstep : (k+1)/p = k/p+1 := by rw [Nat.succ_div,ite_eq_left hd]
    have hchoose : (Fintype.card F).choose (k+1) =
        (Fintype.card F-1).choose k + (Fintype.card F-1).choose (k+1) := by
      rw [← Nat.choose_succ_succ,Nat.succ_eq_add_one,hq]
    have hchoose' : (Fintype.card F/p).choose (k/p+1) =
        (Fintype.card F/p-1).choose (k/p) + (Fintype.card F/p-1).choose (k/p+1) := by
      rw [← Nat.choose_succ_succ,Nat.succ_eq_add_one,hr]
    rw [numEraseS (fullS F) _ _ 0 (by simp [fullS]),sub_zero,← nzS,
      Nat.cast_add,mul_add,nzFormS p _ _ hk,nzFormS p k b (by omega),
      sigS,sigS,hstep,show k+1+(k/p+1)=k+k/p+2 by omega,pow_add _ _ 2,hchoose,hchoose']
    push_cast
    ring

def claim_11 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ (k : ℕ) (b : F), 1 ≤ k → k ≤ Fintype.card F →
      (¬ p ∣ k → Fintype.card F * numS k b (fullS F) = (Fintype.card F).choose k) ∧
      (p ∣ k → (Fintype.card F:ℤ)*numS k b (fullS F) =
        ((Fintype.card F).choose k:ℤ)+(-1:ℤ)^(k+k/p)*vS b*((Fintype.card F/p).choose (k/p):ℤ))

theorem prove_claim_11 : claim_11 :=
  fun _ _ _ _ p _ _ b _ hk => ⟨fun hd => averageFullS hd b,fullFormS p b hk⟩

omit [Fintype F] in
theorem oneCountS (D : Finset F) (b : F) :
    numS 1 b D = if b ∈ D then 1 else 0 := by
  have h : subsetsS 1 b D = if b ∈ D then {{b}} else ∅ := by
    ext t
    rw [memSubsetsS]
    by_cases ht : t.card = 1
    · obtain ⟨a,rfl⟩ := card_eq_one.mp ht
      split <;> simp_all; aesop
    have hh : t ≠ {b} := by intro he; simp [he] at ht
    split <;> simp [ht,hh]
  unfold numS
  rw [h]
  split <;> rfl

def claim_12 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    p < Fintype.card F → ∀ (D : Finset F) (k : ℕ) (b : F),
    1 ≤ k → k ≤ D.card → D.card ≤ Fintype.card F - 2 →
    |(Fintype.card F:ℤ)*numS k b D - D.card.choose k| ≤
      ((Fintype.card F:ℤ)-p)*(k+Fintype.card F-D.card-2).choose (Fintype.card F-D.card-2)*
        ((Fintype.card F/p-1).choose (k/p):ℤ)

theorem refute_claim_12 : ¬ claim_12 := by
  classical
  intro h
  let F := GaloisField 3 2
  let : Fintype F := Fintype.ofFinite _
  have hq : Fintype.card F = 9 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 2 (by decide)
  have ht := h F 3 (by rw [hq];decide) (twoS F) 1 0 (by decide)
    (by rw [(qSizeS F).2.2,hq]; decide) (qSizeS F).2.2.le
  rw [oneCountS,ite_eq_right (by simp [twoS,nzS]),(qSizeS F).2.2,hq] at ht
  exact (by decide : ¬ (|(9:ℤ)*((0:ℕ):ℤ) - (9-2:ℕ).choose 1| ≤
      ((9:ℤ)-3)*(1+9-(9-2)-2:ℕ).choose (9-(9-2)-2)*((9/3-1:ℕ).choose (1/3):ℤ))) ht

def unimS (n : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ m, 1 ≤ m ∧ m ≤ n ∧
    (∀ i : ℕ, 1 ≤ i → i < m → f i ≤ f (i+1)) ∧
    (∀ i : ℕ, m ≤ i → i < n → f (i+1) ≤ f i)

def claim_13 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (b : F),
    unimS (Fintype.card F-1) (fun i => numS i b (nzS F))

theorem refute_claim_13 : ¬ claim_13 := by
  intro h
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hh := h (ZMod 5) 0
  rw [ZMod.card] at hh
  have hv (k : ℕ) (hk : k ≤ 5) := nzFormS 5 k (0:ZMod 5) (by rw [ZMod.card];exact hk)
  simp only [ZMod.card,vS,sigS] at hv
  have h2 := hv 2 (by decide)
  have h3 := hv 3 (by decide)
  have h4 := hv 4 (by decide)
  norm_num [Nat.choose] at h2 h3 h4
  obtain ⟨m,_,_,hup,hdn⟩ := hh
  by_cases hm : 2 < m
  · have he := hup 2 (by decide) hm
    dsimp at he
    omega
  have he := hdn 3 (by omega) (by decide)
  dsimp at he
  omega

def proofStep3922_14 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    (∑ a : F, a) = ∑ a ∈ nzS F, a ∧ (∑ a ∈ nzS F, a) = 0

theorem refute_proofStep3922_14 : ¬ proofStep3922_14 := by
  intro h
  have ht := (h (ZMod 2)).1.trans (h (ZMod 2)).2
  have he : (∑ a : ZMod 2, a) ≠ 0 := by decide
  exact he ht

omit [Fintype F] in
theorem complementCountS (D : Finset F) {k : ℕ} (hk : k ≤ D.card) (b : F) :
    numS k b D = numS (D.card-k) ((∑ x ∈ D, x)-b) D := by
  have aux {t : ℕ} {z : F} {s : Finset F} (hs : s ∈ subsetsS t z D) :
      D \ s ∈ subsetsS (D.card-t) ((∑ x ∈ D, x)-z) D := by
    obtain ⟨⟨hs,hc⟩,hz⟩ := memSubsetsS.mp hs
    exact memSubsetsS.mpr ⟨⟨sdiff_subset,by rw [card_sdiff_of_subset hs,hc]⟩,
      by rw [sum_sdiff_eq_sub hs,hz]⟩
  refine card_bij' (fun s _ => D \ s) (fun s _ => D \ s) (fun _ hs => aux hs)
    (fun _ hs => ?_) (fun _ hs => Finset.sdiff_sdiff_eq_self (memSubsetsS.mp hs).1.1)
    (fun _ hs => Finset.sdiff_sdiff_eq_self (memSubsetsS.mp hs).1.1)
  simpa only [Nat.sub_sub_self hk,sub_sub_cancel] using aux hs

theorem chooseUpS {n r s : ℕ} (hr : r ≤ s) (hs : s ≤ n / 2) :
    n.choose r ≤ n.choose s := by
  induction s,hr using Nat.le_induction with
  | base => exact le_rfl
  | succ s _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem chooseTwoS {n r : ℕ} (h : 2 ≤ r) (ht : r+2 ≤ n) :
    n.choose 2 ≤ n.choose r := by
  by_cases hr : r ≤ n/2
  · exact chooseUpS h hr
  rw [← Nat.choose_symm (show r ≤ n by omega)]
  exact chooseUpS (by omega) (by omega)

theorem vandermondeS {n a k j : ℕ} (ha : a ≤ n) (hj : j ≤ k) :
    a.choose j * (n-a).choose (k-j) ≤ n.choose k := by
  have h : (j,k-j) ∈ Finset.HasAntidiagonal.antidiagonal k := by
    rw [Finset.HasAntidiagonal.mem_antidiagonal];exact Nat.add_sub_of_le hj
  calc
    _ ≤ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, a.choose ij.1 * (n-a).choose ij.2 :=
      single_le_sum (f := fun ij : ℕ × ℕ => a.choose ij.1 * (n-a).choose ij.2)
        (fun _ _ => by omega) h
    _ = _ := by rw [← Nat.add_choose_eq,Nat.add_sub_of_le ha]

theorem qBoundS {q p k : ℕ} (hp : 2 ≤ p) (hq : 6 ≤ q) (hd : p ∣ q) (hk : 2 ≤ k)
    (hk' : p = 2 → 3 ≤ k) (hh : 2*k ≤ q-1) :
    (q-1)*(q/p-1).choose (k/p) < (q-1).choose k := by
  by_cases h2 : p = 2 ∧ q ≤ 11
  · obtain ⟨rfl,hq'⟩ := h2
    have : 3 ≤ k := hk' rfl
    have : k ≤ 5 := by omega
    interval_cases q <;> interval_cases k <;> first | omega | decide
  have hqdiv : p*(q/p) = q := Nat.mul_div_cancel' hd
  have hq1 : 1 ≤ q/p := Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by omega)
  have hn : 2*(q/p) ≤ q := (Nat.mul_le_mul_right _ hp).trans hqdiv.le
  have hnk : 2*(k/p) ≤ k := (Nat.mul_le_mul_right _ hp).trans (Nat.mul_div_le k p)
  have hdiff : 2 ≤ k - k/p := by
    by_cases h : k = 2
    · rw [Nat.div_eq_of_lt (show k < p by omega)];omega
    omega
  have hlarge : (6 ≤ q-q/p ∧ q ≤ 2*(q-q/p)) ∨
      (4 ≤ q-q/p ∧ 2*q ≤ 3*(q-q/p)) := by
    by_cases he : p=2
    · left;omega
    have hb := (Nat.mul_le_mul_right (q/p) (show 3 ≤ p by omega)).trans hqdiv.le
    right;omega
  have hhi : (k-k/p)+2 ≤ q-q/p := by
    by_cases he : p = 2
    · subst p;omega
    have hb := (Nat.mul_le_mul_right (q/p) (show 3 ≤ p by omega)).trans hqdiv.le
    omega
  have hbin : q-1 < (q-q/p).choose (k-k/p) := by
    refine lt_of_lt_of_le ?_ (chooseTwoS hdiff hhi)
    rw [Nat.choose_two_right]
    generalize q-q/p = t at hlarge ⊢
    rcases hlarge with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · have := Nat.mul_le_mul_left t (show 4 ≤ t-1 by omega)
      omega
    have := Nat.mul_le_mul_left t (show 3 ≤ t-1 by omega)
    omega
  have hquot : k/p < q/p := by
    by_contra! hh'
    have := (Nat.mul_le_mul_left p hh').trans (Nat.mul_div_le k p)
    omega
  have hbound := vandermondeS (show q/p-1 ≤ q-1 by omega) (show k/p ≤ k by omega)
  rw [show q-1-(q/p-1) = q-q/p by omega,mul_comm] at hbound
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hbin (Nat.choose_pos (by omega))) hbound

theorem nzSmallPosS (p : ℕ) [CharP F p] (k : ℕ) (b : F)
    (hq : 6 ≤ Fintype.card F) (hk : 2 ≤ k) (he : p = 2 → 3 ≤ k)
    (ht : 2*k ≤ Fintype.card F - 1) : 0 < numS k b (nzS F) := by
  have hf := fieldFactsS F p
  have hh := qBoundS hf.1.two_le hq hf.2.1 hk he ht
  have hv : |vS b| ≤ ((Fintype.card F-1:ℕ):ℤ) := by
    unfold vS
    split <;> rw [abs_le] <;> omega
  have hb : |vS b * sigS (Fintype.card F) p k| < ((Fintype.card F-1).choose k:ℤ) := by
    rw [sigS,abs_mul,abs_mul,abs_neg_one_pow,one_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hv (Int.natCast_nonneg _))
    exact_mod_cast hh
  have hn := nzFormS p k b (by omega)
  have ht' := (abs_lt.mp hb).1
  by_contra! h
  rw [show numS k b (nzS F) = 0 by omega,Nat.cast_zero,mul_zero] at hn
  omega

theorem nzPosS (p : ℕ) [CharP F p] (k : ℕ) (b : F) (hq : 6 ≤ Fintype.card F)
    (hk : 2 ≤ k) (ht : k < Fintype.card F - 2)
    (he : p = 2 → 3 ≤ k ∧ k < Fintype.card F - 3) : 0 < numS k b (nzS F) := by
  by_cases hm : 2*k ≤ Fintype.card F - 1
  · exact nzSmallPosS p k b hq hk (fun h => (he h).1) hm
  rw [complementCountS _ (by rw [(qSizeS F).2.1];omega) b,(qSizeS F).2.1]
  exact nzSmallPosS p _ _ hq (by omega) (fun h => by have := he h;omega) (by omega)

theorem eraseOfSizeS {D : Finset F} (h : D.card = Fintype.card F - 1) :
    ∃ a, D = (fullS F).erase a := by
  have h1 : Dᶜ.card = 1 := by rw [card_compl,h];have := qPosS F;omega
  obtain ⟨a,ha⟩ := card_eq_one.mp h1
  exact ⟨a,by rw [← sdiff_singleton_eq_erase,← ha,fullS,← compl_eq_univ_sdiff,compl_compl]⟩

def claim_15 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ (k : ℕ) (a b : F), 1 ≤ k → k ≤ Fintype.card F-1 →
      numS k b ((fullS F).erase a) = numS k (b-(k:F)*a) (nzS F)

theorem prove_claim_15 : claim_15 := fun _ _ _ _ k a b _ _ => omitMoveS k b a

def claim_16 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ D : Finset F, D.card = Fintype.card F-1 → 4 < D.card →
    (Odd p → ∀ k : ℕ, 1 < k → k < Fintype.card F-2 → ∀ b : F, 0 < numS k b D) ∧
    (p = 2 → ∀ k : ℕ, 2 < k → k < Fintype.card F-3 → ∀ b : F, 0 < numS k b D)

theorem prove_claim_16 : claim_16 := by
  intro F _ _ _ p _ D hc hq
  obtain ⟨a,rfl⟩ := eraseOfSizeS hc
  constructor
  · intro hp k hk ht b
    rw [omitMoveS]
    exact nzPosS p k _ (by omega) hk ht (fun h => by subst p;exact absurd hp (by decide))
  intro _ k hk ht b
  rw [omitMoveS]
  exact nzPosS p k _ (by omega) (by omega) (by omega) (fun _ => ⟨hk,ht⟩)

theorem fullPosS (p : ℕ) [CharP F p] (k : ℕ) (b : F) (hk : 0 < k) (ht : k < Fintype.card F)
    (he : p = 2 → 2 < k ∧ k < Fintype.card F-2) : 0 < numS k b (fullS F) := by
  by_cases hd : p ∣ k
  · have hf := fieldFactsS F p
    have hp := hf.1.two_le
    have ha := Nat.le_of_dvd hk hd
    have hb := Nat.le_of_dvd (show 0 < Fintype.card F-k by omega) (Nat.dvd_sub hf.2.1 hd)
    have hc : 3 ≤ k ∧ k ≤ Fintype.card F - 3 := by
      by_cases h : p = 2
      · have := he h; omega
      omega
    have hd' : p = 2 → 3 ≤ k ∧ k < Fintype.card F - 3 := by
      intro h
      subst p
      have : 2 ∣ Fintype.card F := hf.2.1
      omega
    have hn := nzPosS p k b (by omega) (by omega) (by omega) hd'
    cases k with
    | zero => omega
    | succ k =>
      rw [numEraseS _ _ _ 0 (by simp [fullS]),← nzS]
      omega
  have ha := averageFullS hd b
  have hb := Nat.choose_pos ht.le
  rw [← ha] at hb
  exact Nat.pos_of_mul_pos_left hb

omit [Fintype F] in
theorem feasibleRangeS (D : Finset F) (k : ℕ) (h : ∀ b : F, 0 < numS k b D) :
    0 < k ∧ k < D.card := by
  have hk : 0 < k := by
    by_contra! ht
    have hh := h 1
    simp [show k=0 by omega,zeroCountS] at hh
  obtain ⟨s,hs⟩ := card_pos.mp (h (1+∑ x ∈ D, x))
  obtain ⟨⟨hd,hc⟩,hz⟩ := memSubsetsS.mp hs
  refine ⟨hk,?_⟩
  by_contra! ht
  have he := eq_of_subset_of_card_le hd (hc.symm ▸ ht)
  rw [he] at hz
  exact one_ne_zero (α := F) (by linear_combination -hz)

def claim_17 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    (Odd p → ∀ k : ℕ, (∀ b : F, 0 < numS k b (fullS F)) ↔ 0 < k ∧ k < Fintype.card F) ∧
    (p = 2 → ∀ k : ℕ, 2 < k → k < Fintype.card F-2 → ∀ b : F, 0 < numS k b (fullS F))

theorem prove_claim_17 : claim_17 := by
  intro F _ _ _ p _
  constructor
  · intro hp k
    refine ⟨fun h => ?_,fun h b => fullPosS p k b h.1 h.2 ?_⟩
    · simpa only [(qSizeS F).1] using feasibleRangeS (fullS F) k h
    exact fun h => by subst p;exact absurd hp (by decide)
  intro _ k hk ht b
  exact fullPosS p k b (by omega) (by omega) (fun _ => ⟨hk,ht⟩)

theorem choose2IdS (n : ℕ) (h : 1 ≤ n) : (2:ℤ)*n.choose 2 = (n:ℤ)*(n-1:ℤ) := by
  have hh := congrArg (fun i : ℕ => (i:ℤ)) (Nat.choose_succ_right_eq n 1)
  rw [Nat.choose_one_right,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h] at hh
  norm_num at hh
  rw [mul_comm]
  exact hh

theorem choose3IdS (n : ℕ) (h : 2 ≤ n) : (6:ℤ)*n.choose 3 = (n:ℤ)*(n-1:ℤ)*(n-2:ℤ) := by
  have hh := congrArg (fun i : ℕ => (i:ℤ)) (Nat.choose_succ_right_eq n 2)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h] at hh
  norm_num at hh
  linear_combination 2*hh + ((n:ℤ)-2)*choose2IdS n (by omega)

def claim_18 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    4 < Fintype.card F - 1 → Odd p →
    (Fintype.card F:ℤ)*numS 2 0 (nzS F) = ((Fintype.card F-1).choose 2:ℤ) + (Fintype.card F-1:ℤ) ∧
    (2:ℤ)*numS 2 0 (nzS F) = (Fintype.card F:ℤ)-1 ∧ 0 < numS 2 0 (nzS F) ∧
    (Fintype.card F:ℤ)*numS 2 1 (nzS F) = ((Fintype.card F-1).choose 2:ℤ) - 1 ∧
    (2:ℤ)*numS 2 1 (nzS F) = (Fintype.card F:ℤ)-3 ∧ 0 < numS 2 1 (nzS F)

theorem prove_claim_18 : claim_18 := by
  intro F _ _ _ p _ hq hp
  have hb := (fieldFactsS F p).1.two_le
  have hd : 2/p = 0 := Nat.div_eq_of_lt (by have := Nat.odd_iff.mp hp;omega)
  have h0 := nzFormS p 2 (0:F) (by omega)
  have h1 := nzFormS p 2 (1:F) (by omega)
  norm_num [vS,sigS,hd,sub_eq_add_neg] at h0 h1
  have hc := choose2IdS (Fintype.card F-1) (by omega)
  rw [Nat.cast_sub (qPosS F),Nat.cast_one] at hc
  have hne : (Fintype.card F:ℤ) ≠ 0 := by positivity
  have ht : (2:ℤ)*numS 2 0 (nzS F) = (Fintype.card F:ℤ)-1 := by
    apply mul_left_cancel₀ hne
    linear_combination 2*h0 + hc
  have hu : (2:ℤ)*numS 2 1 (nzS F) = (Fintype.card F:ℤ)-3 := by
    apply mul_left_cancel₀ hne
    linear_combination 2*h1 + hc
  exact ⟨by linarith,ht,by omega,by linarith,hu,by omega⟩

def claim_19 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] [CharP F 2],
    4 < Fintype.card F - 1 →
    (Fintype.card F:ℤ)*numS 3 0 (nzS F) = ((Fintype.card F-1).choose 3:ℤ) +
      (Fintype.card F-1:ℤ)*((Fintype.card F/2:ℕ)-1:ℤ) ∧
    (6:ℤ)*numS 3 0 (nzS F) = (Fintype.card F-1:ℤ)*(Fintype.card F-2:ℤ) ∧
    0 < numS 3 0 (nzS F) ∧
    (Fintype.card F:ℤ)*numS 3 1 (nzS F) = ((Fintype.card F-1).choose 3:ℤ) - ((Fintype.card F/2:ℕ)-1:ℤ) ∧
    (6:ℤ)*numS 3 1 (nzS F) = (Fintype.card F-2:ℤ)*(Fintype.card F-4:ℤ) ∧
    0 < numS 3 1 (nzS F)

theorem prove_claim_19 : claim_19 := by
  intro F _ _ _ _ hq
  have h0 := nzFormS 2 3 (0:F) (by omega)
  have h1 := nzFormS 2 3 (1:F) (by omega)
  norm_num [vS,sigS,Nat.cast_sub (show 1 ≤ Fintype.card F/2 by omega)] at h0 h1
  rw [show (Fintype.card F:ℤ)/2 = (↑(Fintype.card F/2):ℤ) by omega] at h0 h1
  have hc := choose3IdS (Fintype.card F-1) (by omega)
  rw [Nat.cast_sub (qPosS F),Nat.cast_one] at hc
  have hd : (2:ℤ)*((Fintype.card F/2:ℕ):ℤ) = Fintype.card F := by
    exact_mod_cast Nat.mul_div_cancel' (fieldFactsS F 2).2.1
  have hne : (Fintype.card F:ℤ) ≠ 0 := by positivity
  have ht : (6:ℤ)*numS 3 0 (nzS F) = (Fintype.card F-1:ℤ)*(Fintype.card F-2:ℤ) := by
    apply mul_left_cancel₀ hne
    linear_combination 6*h0 + hc + 3*((Fintype.card F:ℤ)-1)*hd
  have hu : (6:ℤ)*numS 3 1 (nzS F) = (Fintype.card F-2:ℤ)*(Fintype.card F-4:ℤ) := by
    apply mul_left_cancel₀ hne
    linear_combination 6*h1 + hc - 3*hd
  have : (5:ℤ) < Fintype.card F := by omega
  refine ⟨by linarith,ht,?_,by linarith,hu,?_⟩
  · have := mul_pos (show (0:ℤ) < Fintype.card F - 1 by omega) (show (0:ℤ) < Fintype.card F - 2 by omega)
    omega
  have := mul_pos (show (0:ℤ) < Fintype.card F - 2 by omega) (show (0:ℤ) < Fintype.card F - 4 by omega)
  omega

def proofStep3922_20 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ k : ℕ, 1 ≤ k → 2*k ≤ Fintype.card F-1 →
    (Fintype.card F:ℤ)*((numS k 0 (nzS F):ℤ)-numS (k-1) 0 (nzS F)) ≥
      ((Fintype.card F-1).choose k:ℤ) - (Fintype.card F-1).choose (k-1) -
      ((Fintype.card F:ℤ)-1)*(((Fintype.card F/p-1).choose (k/p):ℤ) -
        (Fintype.card F/p-1).choose ((k-1)/p))

theorem refute_proofStep3922_20 : ¬ proofStep3922_20 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro h
  have hh := h (ZMod 7) 7 3 (by decide) (by rw [ZMod.card])
  have h1 := nzFormS 7 3 (0:ZMod 7) (by rw [ZMod.card];decide)
  have h2 := nzFormS 7 2 (0:ZMod 7) (by rw [ZMod.card];decide)
  norm_num [ZMod.card,vS,sigS,Nat.choose] at h1 h2 hh
  omega

theorem chooseDiffS {q k : ℕ} (hk : 1 ≤ k) (hq : k ≤ q) :
    (k:ℤ) * (((q-1).choose k:ℤ)-(q-1).choose (k-1)) =
      ((q:ℤ)-2*k)*(q-1).choose (k-1) := by
  cases k with
  | zero => omega
  | succ k =>
    have h := congrArg (fun t : ℕ => (t:ℤ)) (Nat.choose_succ_right_eq (q-1) k)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : k ≤ q-1),
      Nat.cast_sub (show 1 ≤ q by omega),Nat.cast_one,Nat.cast_succ] at h
    rw [Nat.succ_sub_one,Nat.cast_succ]
    linear_combination h

theorem scaledDiffS {q k p : ℕ} (h : p ∣ k) (hd : p ∣ q) (hk : 1 ≤ k) (hq : k ≤ q) :
    (k:ℤ) * (((q/p-1).choose (k/p):ℤ)-(q/p-1).choose (k/p-1)) =
      ((q:ℤ)-2*k)*(q/p-1).choose (k/p-1) := by
  have hp : 0 < p := Nat.pos_of_dvd_of_pos h hk
  have he := chooseDiffS (Nat.div_pos (Nat.le_of_dvd hk h) hp) (Nat.div_le_div_right hq)
  have hc : (p:ℤ)*((k/p:ℕ):ℤ) = k := by exact_mod_cast Nat.mul_div_cancel' h
  have hb : (p:ℤ)*((q/p:ℕ):ℤ) = q := by exact_mod_cast Nat.mul_div_cancel' hd
  linear_combination (p:ℤ)*he -
    (((q/p-1).choose (k/p):ℤ)+(q/p-1).choose (k/p-1))*hc +
    ((q/p-1).choose (k/p-1):ℤ)*hb

theorem altDiffS {q k p : ℕ} (hd : p ∣ k) (hk : 1 ≤ k) :
    sigS q p k - sigS q p (k-1) = (-1:ℤ)^(k+k/p) *
    (((q/p-1).choose (k/p):ℤ)-(q/p-1).choose (k/p-1)) := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [sigS,Nat.succ_sub_one,Nat.succ_div,ite_eq_left hd]
    rw [show k+1+(k/p+1)=k+k/p+2 by omega,pow_add _ _ 2]
    ring

def proofStep3922_21 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ k : ℕ, 1 ≤ k → 2*k ≤ Fintype.card F-1 → p ∣ k →
    (k:ℤ)*((Fintype.card F:ℤ)*((numS k 0 (nzS F):ℤ)-numS (k-1) 0 (nzS F))) ≥
    ((Fintype.card F:ℤ)-2*k)*(((Fintype.card F-1).choose (k-1):ℤ) -
      ((Fintype.card F:ℤ)-1)*(Fintype.card F/p-1).choose (k/p-1))

theorem prove_proofStep3922_21 : proofStep3922_21 := by
  intro F _ _ _ p _ k hk hq hd
  have hp := fieldFactsS F p
  have hle : k ≤ Fintype.card F := by omega
  rw [mul_sub (Fintype.card F:ℤ),nzFormS p k 0 hle,nzFormS p (k-1) 0 (by omega),
    vS,ite_eq_left rfl,add_sub_add_comm,← mul_sub,altDiffS hd hk,mul_add,chooseDiffS hk hle]
  have hx : (k:ℤ)*(((Fintype.card F:ℤ)-1)*((-1:ℤ)^(k+k/p)*
      (((Fintype.card F/p-1).choose (k/p):ℤ)-(Fintype.card F/p-1).choose (k/p-1)))) =
      (-1:ℤ)^(k+k/p)*(((Fintype.card F:ℤ)-2*k)*((Fintype.card F:ℤ)-1)*
        (Fintype.card F/p-1).choose (k/p-1)) := by
    linear_combination ((Fintype.card F:ℤ)-1)*(-1:ℤ)^(k+k/p)*scaledDiffS hd hp.2.1 hk hle
  rw [hx]
  have hm := (abs_le.mp (le_of_eq (abs_neg_one_pow (α := ℤ) (k+k/p)))).1
  have hu := mul_le_mul_of_nonneg_right hm (show 0 ≤
      ((Fintype.card F:ℤ)-2*k)*((Fintype.card F:ℤ)-1)*(Fintype.card F/p-1).choose (k/p-1) from
      mul_nonneg (mul_nonneg (by omega) (by omega)) (by positivity))
  linarith only [hu]

def proofStep3922_22 : Prop := ∀ (F : Type) [Field F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ k : ℕ, 1 ≤ k → 2*k ≤ Fintype.card F-1 → ¬ p ∣ k →
    k/p = (k-1)/p ∧
    (0:ℤ) < ((Fintype.card F-1).choose k:ℤ) - (Fintype.card F-1).choose (k-1) -
      ((Fintype.card F:ℤ)-1)*(((Fintype.card F/p-1).choose (k/p):ℤ) -
        (Fintype.card F/p-1).choose ((k-1)/p))

theorem prove_proofStep3922_22 : proofStep3922_22 := by
  intro F _ _ p _ k hk hq hd
  have he : k/p = (k-1)/p := by
    cases k with
    | zero => omega
    | succ k => rw [Nat.succ_div,ite_eq_right hd,add_zero,Nat.succ_sub_one]
  refine ⟨he,?_⟩
  rw [he,sub_self,mul_zero,sub_zero]
  apply pos_of_mul_pos_right _ (show (0:ℤ) ≤ k by positivity)
  rw [chooseDiffS hk (by omega)]
  exact mul_pos (by omega) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))

theorem divLowerS {q p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) (hq : 2*k ≤ q-1)
    (hd : p ∣ k) (hqp : p ∣ q) (h : ¬(p = 2 ∧ k = 2)) :
    q*(q-2) ≤ 8*(q-q/p).choose (k-k/p) := by
  have hq' := Nat.mul_div_cancel' hqp
  have hdiv := Nat.mul_div_cancel' hd
  have h1 := (Nat.mul_le_mul_right _ hp).trans hdiv.le
  have h2 := (Nat.mul_le_mul_right _ hp).trans hq'.le
  have h3 := Nat.div_pos (Nat.le_of_dvd hk hd) (show 0 < p by omega)
  have h4 := Nat.le_of_dvd hk hd
  have hlow : 2 ≤ k - k/p := by omega
  have hhigh : k-k/p+2 ≤ q-q/p := by omega
  apply le_trans _ (Nat.mul_le_mul_left _ (chooseTwoS hlow hhigh))
  have hc := choose2IdS (q-q/p) (by omega)
  have ht := Nat.mul_le_mul (show q ≤ 2*(q-q/p) by omega)
    (show q-2 ≤ 2*(q-q/p-1) by omega)
  have he : 4*((q-q/p)*(q-q/p-1)) = 8*(q-q/p).choose 2 := by
    rw [← Nat.cast_inj (R := ℤ),Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_sub (show 1 ≤ q-q/p by omega)]
    norm_num
    linear_combination -4*hc
  rw [← he]
  convert ht using 1
  ring

def proofStep3922_23 : Prop := ∀ (F : Type) [Field F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ k : ℕ, 1 ≤ k → 2*k ≤ Fintype.card F-1 → p ∣ k → 9 < Fintype.card F →
    ¬(p = 2 ∧ (k = 2 ∨ k = 4)) →
    Fintype.card F*(Fintype.card F-2) ≤ 8*(Fintype.card F-Fintype.card F/p).choose (k-k/p) ∧
    Fintype.card F-1 ≤ (Fintype.card F-Fintype.card F/p).choose (k-k/p)

theorem prove_proofStep3922_23 : proofStep3922_23 := by
  intro F _ _ p _ k hk hq hd hq' h
  have hp := fieldFactsS F p
  have hl := divLowerS hp.1.two_le hk hq hd hp.2.1 (by tauto)
  have hh := Nat.mul_le_mul_left (Fintype.card F) (show 8 ≤ Fintype.card F-2 by omega)
  exact ⟨hl,by omega⟩

theorem divBoundS {q p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) (hq : 2*k ≤ q-1)
    (hd : p ∣ k) (hqp : p ∣ q) :
    (q-1)*(q/p-1).choose (k/p-1) ≤ (q-1).choose (k-1) := by
  by_cases hz : p = 2 ∧ k = 2
  · rcases hz with ⟨rfl,rfl⟩
    simp
  have ha := Nat.le_of_dvd hk hd
  have h1 := Nat.div_le_self q p
  have h2 := Nat.div_pos (Nat.le_of_dvd (show 0 < q by omega) hqp) (show 0 < p by omega)
  have h3 := Nat.div_pos ha (show 0 < p by omega)
  have h4 := Nat.div_le_self k p
  have h := divLowerS hp hk hq hd hqp hz
  by_cases hs : q < 10
  · have h5 : k ≤ 4 := by omega
    have h6 : p ≤ 4 := by omega
    interval_cases p <;> interval_cases k <;> interval_cases q <;> first | omega | decide
  have hh := Nat.mul_le_mul_left q (show 8 ≤ q-2 by omega)
  have hv := vandermondeS (show q/p-1 ≤ q-1 by omega) (show k/p-1 ≤ k-1 by omega)
  rw [show q-1-(q/p-1)=q-q/p by omega,show k-1-(k/p-1)=k-k/p by omega,mul_comm] at hv
  exact le_trans (Nat.mul_le_mul_right _ (show q-1 ≤ (q-q/p).choose (k-k/p) by omega)) hv

def proofStep3922_24 : Prop := ∀ (F : Type) [Field F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ k : ℕ, 1 ≤ k → 2*k ≤ Fintype.card F-1 → p ∣ k →
    ((Fintype.card F-1).choose (k-1) =
      ∑ i ∈ range (Fintype.card F/p), (Fintype.card F/p-1).choose i *
        (if i ≤ k-1 then (Fintype.card F-Fintype.card F/p).choose (k-1-i) else 0)) ∧
    (Fintype.card F-1)*(Fintype.card F/p-1).choose (k/p-1) ≤ (Fintype.card F-1).choose (k-1)

theorem prove_proofStep3922_24 : proofStep3922_24 := by
  intro F _ _ p _ k hk hq hd
  have hp := fieldFactsS F p
  refine ⟨?_,divBoundS hp.1.two_le hk hq hd hp.2.1⟩
  have hn := Nat.div_pos hp.2.2 hp.1.pos
  have he := Nat.div_le_self (Fintype.card F) p
  have hv := Nat.add_choose_eq (Fintype.card F/p-1) (Fintype.card F-Fintype.card F/p) (k-1)
  rw [show Fintype.card F/p-1+(Fintype.card F-Fintype.card F/p) = Fintype.card F-1 by omega,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
  rw [hv]
  let f := fun i : ℕ => (Fintype.card F/p-1).choose i *
        (if i ≤ k-1 then (Fintype.card F-Fintype.card F/p).choose (k-1-i) else 0)
  calc
    _ = ∑ i ∈ range (k-1+1), f i := by
      refine sum_congr rfl fun i hi => ?_
      dsimp only [f]
      rw [ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))]
    _ = ∑ i ∈ range (max (k-1+1) (Fintype.card F/p)), f i := by
      refine sum_subset (range_mono (le_max_left _ _)) ?_
      intro i _ hi
      rw [mem_range] at hi
      simp [f,show ¬ i ≤ k-1 by omega]
    _ = _ := by
      symm
      refine sum_subset (range_mono (le_max_right _ _)) ?_
      intro i _ hi
      rw [mem_range] at hi
      simp [Nat.choose_eq_zero_of_lt (show Fintype.card F/p-1 < i by omega)]

theorem realAltS (r : ℝ) (m : ℕ) :
    ∑ k ∈ range (m+1), (-1:ℝ)^k * Ring.choose r k = (-1:ℝ)^m * Ring.choose (r-1) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Ring.choose_succ_succ (r-1) m
    rw [sub_add_cancel] at h
    rw [sum_range_succ,ih,h,pow_succ]
    ring

noncomputable def binRealS (r : ℝ) (m : ℤ) : ℝ :=
  if 0 ≤ m then Ring.choose r m.toNat else 0

def proofStep3922_25 : Prop := ∀ (r : ℝ) (m : ℤ),
    ∑ k ∈ range (m+1).toNat, (-1:ℝ)^k * Ring.choose r k = (-1:ℝ)^m * binRealS (r-1) m

theorem prove_proofStep3922_25 : proofStep3922_25 := by
  intro r m
  cases m with
  | ofNat n => simpa [binRealS] using realAltS r n
  | negSucc n =>
    rw [binRealS,ite_eq_right (by omega : ¬ 0 ≤ Int.negSucc n),
      show (Int.negSucc n+1).toNat=0 by omega]
    simp

theorem alternatingS (r m : ℕ) :
    ∑ k ∈ range (m+1), (-1:ℤ)^k * (r.choose k:ℤ) = (-1:ℤ)^m * Ring.choose ((r:ℤ)-1) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Ring.choose_succ_succ ((r:ℤ)-1) m
    rw [sub_add_cancel,Ring.choose_natCast] at h
    rw [sum_range_succ,ih,h,pow_succ]
    ring

def rTermS (a p i : ℕ) : ℤ := -(-1:ℤ)^(i/p)*(a.choose (i/p):ℤ)

def rBlockS (a p k : ℕ) : ℤ := ∑ i ∈ range (k+1), rTermS a p i

def residueS (a p k r : ℕ) : ℤ := ∑ i ∈ range (k+1) with i%p = r, rTermS a p i

theorem divideBlocksS {p r : ℕ} (hr : r < p) (k : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ range (k+1) with i%p = r, f i =
    ∑ j ∈ range (k/p+1), (if r+p*j ≤ k then f (r+p*j) else 0) := by
  rw [← sum_filter]
  have hp : 0 < p := by omega
  refine sum_bij' (fun i _ => i/p) (fun j _ => r+p*j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have hle := Nat.le_of_lt_succ (mem_range.mp hi)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle)),
      by rw [← he,Nat.mod_add_div];exact hle⟩
  · intro j hj
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hj).2),
      by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]⟩
  · intro i hi
    rw [← (mem_filter.mp hi).2,Nat.mod_add_div]
  · intro j _
    rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hr,zero_add]
  intro i hi
  rw [← (mem_filter.mp hi).2,Nat.mod_add_div]

theorem residueClosedS (a k : ℕ) {p r : ℕ} (hr : r < p) :
    residueS a p k r = -(-1:ℤ)^(k/p)*Ring.choose ((a:ℤ)-1) (k/p) +
      (if k%p < r then 1 else 0)*(-1:ℤ)^(k/p)*(a.choose (k/p):ℤ) := by
  have hp : 0 < p := by omega
  rw [residueS,divideBlocksS hr,sum_range_succ,neg_mul,← alternatingS,sum_range_succ]
  have he : (∑ j ∈ range (k/p), if r+p*j ≤ k then rTermS a p (r+p*j) else 0) =
      -(∑ j ∈ range (k/p), (-1:ℤ)^j*(a.choose j:ℤ)) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    have ht := (Nat.mul_le_mul_left p (mem_range.mp hj : j+1 ≤ k/p)).trans (Nat.mul_div_le k p)
    rw [Nat.mul_succ] at ht
    rw [ite_eq_left (by omega : r+p*j ≤ k),rTermS,Nat.add_mul_div_left _ _ hp,
      Nat.div_eq_of_lt hr,zero_add,neg_mul]
  rw [he,rTermS,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hr,zero_add]
  have ht := Nat.mod_add_div k p
  split_ifs <;> first | omega | ring

theorem blockClosedS (a k : ℕ) {p : ℕ} (hp : 0 < p) :
    rBlockS a p k = -(p:ℤ)*(-1:ℤ)^(k/p)*Ring.choose ((a:ℤ)-1) (k/p) +
      ((p:ℤ)-1-(k%p:ℕ))*(-1:ℤ)^(k/p)*(a.choose (k/p):ℤ) := by
  have hh : rBlockS a p k = ∑ r ∈ range p, residueS a p k r :=
    (sum_fiberwise_of_maps_to (s := range (k+1)) (t := range p) (g := fun i => i%p)
      (fun i _ => mem_range.mpr (Nat.mod_lt i hp)) (rTermS a p)).symm
  have hd : (∑ r ∈ range p, if k%p < r then (1:ℤ) else 0) = (p:ℤ)-1-(k%p:ℕ) := by
    have hf : (range p).filter (fun r => k%p < r) = Ico (k%p+1) p := by
      ext r
      simp only [mem_filter,mem_range,mem_Ico]
      omega
    rw [sum_boole,hf,Nat.card_Ico]
    have := Nat.mod_lt k hp
    omega
  rw [hh]
  rw [sum_congr rfl (fun r hr => residueClosedS a k (mem_range.mp hr))]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,← Finset.sum_mul,← Finset.sum_mul,hd]
  ring

def claim_26 : Prop := ∀ p a k : ℕ, p.Prime → 1 ≤ a → 1 ≤ k →
    rBlockS a p k = -(p:ℤ)*(-1:ℤ)^(k/p)*((a-1).choose (k/p):ℤ) +
      ((p:ℤ)-1-(k%p:ℕ))*(-1:ℤ)^(k/p)*(a.choose (k/p):ℤ) ∧
    rBlockS a p k ≤ (p:ℤ)*(a.choose (k/p):ℤ)

theorem prove_claim_26 : claim_26 := by
  intro p a k hp ha _
  have he := blockClosedS a k hp.pos
  rw [← Nat.cast_one (R := ℤ),← Nat.cast_sub ha,Ring.choose_natCast] at he
  simp only [Nat.cast_one] at he
  refine ⟨he,?_⟩
  have hb : ((a-1).choose (k/p):ℤ) ≤ a.choose (k/p) := by
    exact_mod_cast Nat.choose_le_choose (k/p) (Nat.sub_le a 1)
  have hh := mul_le_mul_of_nonneg_left hb (Int.natCast_nonneg p)
  have hz := Nat.mod_lt k hp.pos
  have ht : (0:ℤ) ≤ (p:ℤ)-1-(k%p:ℕ) := by omega
  have hu := mul_nonneg ht (Int.natCast_nonneg (a.choose (k/p)))
  have hl := mul_le_mul_of_nonneg_right (show (p:ℤ)-1-(k%p:ℕ) ≤ p by omega)
    (Int.natCast_nonneg (a.choose (k/p)))
  have hv := mul_nonneg (Int.natCast_nonneg p) (Int.natCast_nonneg ((a-1).choose (k/p)))
  rcases neg_one_pow_eq_or ℤ (k/p) with h|h <;> rw [he,h] <;> linarith only [hh,hu,hl,hv]

def sliceS (p k : ℕ) (b : F) : ℤ :=
  ∑ i ∈ range (k+1) with (↑(i:ℕ):F) = b, rTermS (Fintype.card F/p-1) p i

def inPrimeS (p : ℕ) (b : F) : Prop := ∃ r : ℕ, r < p ∧ (r:F) = b

theorem sliceResidueS (p : ℕ) [CharP F p] (k : ℕ) {r : ℕ} (hr : r < p) :
    sliceS p k (r:F) = residueS (Fintype.card F/p-1) p k r := by
  unfold sliceS residueS
  congr 1
  ext i
  simp only [mem_filter,CharP.natCast_eq_natCast F p,Nat.ModEq,Nat.mod_eq_of_lt hr]

theorem sliceOutsideS (p : ℕ) [CharP F p] (k : ℕ) {b : F} (h : ¬ inPrimeS p b) :
    sliceS p k b = 0 := by
  have hp := (fieldFactsS F p).1.pos
  unfold sliceS
  refine sum_eq_zero fun i hi => ?_
  exact False.elim (h ⟨i%p,Nat.mod_lt i hp,by
    rw [← (mem_filter.mp hi).2,CharP.natCast_eq_natCast F p]
    exact Nat.mod_mod i p⟩)

def claim_27 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ k : ℕ, k ≤ Fintype.card F - 1 →
      (-1:ℤ)^k*diffS F k = (k.factorial:ℤ)*rTermS (Fintype.card F/p-1) p k ∧
      rBlockS (Fintype.card F/p-1) p k =
      -(p:ℤ)*(-1:ℤ)^(k/p)*Ring.choose (((Fintype.card F/p:ℕ):ℤ)-2) (k/p) +
      ((p:ℤ)-1-(k%p:ℕ))*(-1:ℤ)^(k/p)*((Fintype.card F/p-1).choose (k/p):ℤ)

theorem signSqS (n : ℕ) : (-1:ℤ)^n*(-1:ℤ)^n=1 := by
  rw [← mul_pow,neg_mul_neg,one_mul,one_pow]

theorem topReduceS (F : Type) [Field F] [Fintype F] (p : ℕ) [CharP F p] :
    (((Fintype.card F/p-1:ℕ):ℤ)-1) = ((Fintype.card F/p:ℕ):ℤ)-2 := by
  have hp := fieldFactsS F p
  have hh := Nat.div_pos hp.2.2 hp.1.pos
  omega

theorem prove_claim_27 : claim_27 := by
  intro F _ _ _ p _ k hk
  constructor
  · rw [prove_claim_8 F p k hk,rTermS,pow_add]
    linear_combination -(-1:ℤ)^(k/p)*k.factorial*((Fintype.card F/p-1).choose (k/p):ℤ)*signSqS k
  rw [blockClosedS _ _ (fieldFactsS F p).1.pos,topReduceS F p]

def boundedSliceS : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ k : ℕ, k ≤ Fintype.card F - 1 →
    (∀ r : ℕ, r < p → sliceS p k (r:F) =
       -(-1:ℤ)^(k/p)*Ring.choose (((Fintype.card F/p:ℕ):ℤ)-2) (k/p) +
       (if k%p < r then 1 else 0)*(-1:ℤ)^(k/p)*((Fintype.card F/p-1).choose (k/p):ℤ)) ∧
    (∀ b : F, ¬ inPrimeS p b → sliceS p k b = 0)

theorem prove_boundedSliceS : boundedSliceS := by
  intro F _ _ _ p _ k _
  refine ⟨?_,fun _ h => sliceOutsideS p k h⟩
  intro r hr
  rw [sliceResidueS _ _ hr,residueClosedS _ _ hr,topReduceS F p]

def sliceIntS (p : ℕ) (k : ℤ) (b : F) :=
  if 0 ≤ k then sliceS p k.toNat b else 0

def intBinomS (a j : ℤ) : ℤ :=
  if 0 ≤ j then Ring.choose a j.toNat else 0

def claim_29 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ (k : ℤ) (b : F), sliceIntS p k b ≤
      intBinomS (((Fintype.card F/p:ℕ):ℤ)-2) (k/(p:ℤ))

theorem refute_claim_29 : ¬ claim_29 := by
  classical
  let F := GaloisField 2 3
  let : Fintype F := Fintype.ofFinite _
  have hq : Fintype.card F = 8 := by
    rw [← Nat.card_eq_fintype_card];exact GaloisField.card 2 3 (by decide)
  intro h
  have ht := h F 2 4 ((1:ℕ):F)
  change sliceS 2 4 ((1:ℕ):F) ≤ Ring.choose (((Fintype.card F/2:ℕ):ℤ)-2) (4/2:ℕ) at ht
  rw [(prove_boundedSliceS F 2 4 (by rw [hq];decide)).1 1 (by decide),hq,
    show (((8/2:ℕ):ℤ)-2) = ((2:ℕ):ℤ) by decide,Ring.choose_natCast] at ht
  norm_num [Nat.choose] at ht

def errS (D : Finset F) (k : ℕ) (b : F) : ℤ :=
  (-1:ℤ)^k*((Fintype.card F:ℤ)*numS k b D - D.card.choose k)

omit [Fintype F] [DecidableEq F] in
theorem unfoldSieveS (f g : ℕ → F → ℤ) (a : F) (h0 : ∀ b, g 0 b = f 0 b)
    (hs : ∀ k b, g (k+1) b = f (k+1) b + g k (b-a)) (k : ℕ) (b : F) :
    g k b = ∑ i ∈ range (k+1), f (k-i) (b-(i:ℕ)*a) := by
  induction k generalizing b with
  | zero => simp [h0]
  | succ k ih =>
    rw [hs,sum_range_succ',ih]
    simp only [Nat.sub_zero,Nat.cast_zero,zero_mul,sub_zero,Nat.succ_sub_succ_eq_sub]
    rw [add_comm (f _ _)]
    apply congrArg (· + f (k+1) b)
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.cast_succ,show b-a-(i:F)*a = b-((i:F)+1)*a by ring]

theorem errEraseS {D : Finset F} {a : F} (ha : a ∈ D) (k : ℕ) (b : F) :
    errS (D.erase a) k b = ∑ i ∈ range (k+1), errS D (k-i) (b-(i:ℕ)*a) := by
  apply unfoldSieveS
  · intro x
    simp only [errS,zeroCountS,Nat.choose_zero_right]
  intro j x
  have hc : D.card.choose (j+1) = (D.erase a).card.choose j + (D.erase a).card.choose (j+1) := by
    rw [← Nat.choose_succ_succ,Nat.succ_eq_add_one,card_erase_add_one ha]
  rw [errS,errS,errS,numEraseS D j x a ha,hc,Nat.cast_add,Nat.cast_add,pow_succ]
  ring

omit [Fintype F] in
theorem sieveS {D : Finset F} {a : F} (ha : a ∈ D) (k : ℕ) (b : F) :
    (numS k b (D.erase a):ℤ) =
      ∑ i ∈ range (k+1), (-1:ℤ)^i*numS (k-i) (b-(i:ℕ)*a) D := by
  induction k generalizing b with
  | zero => simp [zeroCountS]
  | succ k ih =>
    rw [sum_range_succ']
    simp only [Nat.sub_zero,Nat.cast_zero,zero_mul,sub_zero,Nat.succ_sub_succ_eq_sub,pow_zero,one_mul]
    have h : (∑ i ∈ range (k+1), (-1:ℤ)^(i+1)*numS (k-i) (b-((i+1:ℕ):F)*a) D) =
        -(numS k (b-a) (D.erase a):ℤ) := by
      rw [ih,← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [Nat.cast_succ,show b-a-(i:F)*a = b-((i:F)+1)*a by ring,pow_succ]
      ring
    rw [h,numEraseS D k b a ha,Nat.cast_add]
    ring

theorem errNzS (p : ℕ) [CharP F p] (k : ℕ) (b : F) (hk : k ≤ Fintype.card F) :
    errS (nzS F) k b = -vS b * rTermS (Fintype.card F/p-1) p k := by
  rw [errS,nzFormS p _ _ hk,(qSizeS F).2.1,add_sub_cancel_left,rTermS,sigS,pow_add]
  linear_combination vS b * (-1:ℤ)^(k/p)*((Fintype.card F/p-1).choose (k/p):ℤ)*signSqS k

theorem expandErrS (D : Finset F) (k : ℕ) (b : F) :
    (Fintype.card F:ℤ)*numS k b D = D.card.choose k + (-1:ℤ)^k*errS D k b := by
  rw [errS,← mul_assoc,signSqS,one_mul,add_sub_cancel]

theorem twoErrS (p : ℕ) [CharP F p] (k : ℕ) (b : F) (hk : k ≤ Fintype.card F) :
    errS (twoS F) k b =
      -(∑ j ∈ range (k+1), vS (b-(k:F)+(j:ℕ))*rTermS (Fintype.card F/p-1) p j) := by
  rw [twoS,errEraseS (by simp [nzS,fullS]),← sum_range_reflect
    (fun i : ℕ => errS (nzS F) (k-i) (b-(i:F)*1)) (k+1),← sum_neg_distrib]
  refine sum_congr rfl fun j hj => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [Nat.add_sub_cancel,Nat.sub_sub_self h,errNzS p _ _ (h.trans hk),Nat.cast_sub h,mul_one,
    show b-((k:F)-j) = b-(k:F)+j by ring,neg_mul]

theorem twoSliceS (p : ℕ) [CharP F p] (k : ℕ) (b : F) (hk : k ≤ Fintype.card F) :
    errS (twoS F) k b = rBlockS (Fintype.card F/p-1) p k -
      (Fintype.card F:ℤ)*sliceS p k ((k:F)-b) := by
  rw [twoErrS p k b hk,rBlockS,sliceS,sum_filter,Finset.mul_sum,← sum_sub_distrib,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he : b-(k:F)+i=0 ↔ (i:F)=(k:F)-b := by
    constructor <;> intro h <;> linear_combination h
  simp only [vS,he]
  split <;> ring

def claim_30 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ D : Finset F, D.Nonempty → ∀ b : F, numS 0 b D = if b = 0 then 1 else 0

theorem prove_claim_30 : claim_30 := fun _ _ _ _ D _ b => zeroCountS D b

def claim_31 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ (x y : F), x ≠ y → ∀ (b : F) (k : ℕ), 1 ≤ k → k ≤ Fintype.card F - 2 →
    numS k b (((fullS F).erase x).erase y) =
      numS k ((y-x)⁻¹*(b-(k:F)*x)) (twoS F)

theorem prove_claim_31 : claim_31 := by
  intro F _ _ _ x y h b k _ _
  have hy := sub_ne_zero.mpr h.symm
  let e := (Equiv.addRight (-x)).trans (Equiv.mulRight₀ (y-x)⁻¹ (inv_ne_zero hy))
  have he (z : F) : e z = (y-x)⁻¹*z + (-(y-x)⁻¹*x) := by
    change (z + -x)*(y-x)⁻¹ = _
    ring
  have hm : (((fullS F).erase x).erase y).map e.toEmbedding = twoS F := by
    rw [map_erase,map_erase]
    have hx : e x = 0 := by rw [he];ring
    have h1 : e y = 1 := by rw [he,neg_mul,← sub_eq_add_neg,← mul_sub,inv_mul_cancel₀ hy]
    simp [twoS,nzS,fullS,hx,h1]
  rw [countAffineS _ k b _ _ e (inv_ne_zero hy) he,hm]
  congr 2
  ring

def claim_32 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ (a : F), a ≠ 0 → ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card F-2 → ∀ b : F,
    (numS k b ((nzS F).erase a):ℤ) =
      ∑ i ∈ range (k+1), (-1:ℤ)^i*numS (k-i) (b-(i:ℕ)*a) (nzS F)

theorem prove_claim_32 : claim_32 := by
  intro F _ _ _ a ha k _ _ b
  exact sieveS (by simp [nzS,fullS,ha]) k b

def boundedSumS : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    2 < Fintype.card F → ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card F-2 → ∀ b : F,
    (Fintype.card F:ℤ)*numS k b (twoS F) = ((Fintype.card F-2).choose k:ℤ) -
      (-1:ℤ)^k*(∑ j ∈ range (k+1), vS (b-(k:F)+(j:ℕ))*rTermS (Fintype.card F/p-1) p j)

theorem prove_boundedSumS : boundedSumS := by
  intro F _ _ _ p _ _ k _ hk b
  rw [expandErrS,twoErrS p _ _ (by omega),(qSizeS F).2.2,mul_neg,← sub_eq_add_neg]

def claim_34 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    2 < Fintype.card F → ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card F-2 → ∀ b : F,
    (Fintype.card F:ℤ)*numS k b (twoS F) = ((Fintype.card F-2).choose k:ℤ) +
      (-1:ℤ)^k*rBlockS (Fintype.card F/p-1) p k -
        (Fintype.card F:ℤ)*(-1:ℤ)^k*sliceS p k ((k:F)-b)

theorem prove_claim_34 : claim_34 := by
  intro F _ _ _ p _ _ k _ hk b
  rw [expandErrS,twoSliceS p _ _ (by omega),(qSizeS F).2.2]
  ring

omit [DecidableEq F] [Fintype F] in
theorem primeDiffS (p : ℕ) [CharP F p] (k : ℕ) (b : F) (hb : inPrimeS p b)
    (hk : k%p=p-1) : ∃ r : ℕ, r < p ∧ (r:F) = (k:F)-b := by
  obtain ⟨i,hi,rfl⟩ := hb
  have he : (k:F) = ↑(p-1:ℕ) := (CharP.natCast_eq_natCast F p).mpr
    (hk.trans (Nat.mod_eq_of_lt (show p-1<p by omega)).symm)
  exact ⟨p-1-i,by omega,by rw [he,Nat.cast_sub (by omega : i ≤ p-1)]⟩

def claim_35 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    2 < Fintype.card F → ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card F-2 →
    k%p=p-1 → ∀ b : F, inPrimeS p b →
    (Fintype.card F:ℤ)*numS k b (twoS F) = ((Fintype.card F-2).choose k:ℤ) +
      (-1:ℤ)^(k+k/p)*((Fintype.card F:ℤ)-p)*Ring.choose (((Fintype.card F/p:ℕ):ℤ)-2) (k/p)

theorem prove_claim_35 : claim_35 := by
  intro F _ _ _ p _ hq k h0 ht hk b hb
  have hp := (fieldFactsS F p).1.pos
  obtain ⟨r,hr,he⟩ := primeDiffS p k b hb hk
  rw [prove_claim_34 F p hq k h0 ht b,(prove_claim_27 F p k (by omega)).2,
    ← he,(prove_boundedSliceS F p k (by omega)).1 r hr,
    ite_eq_right (by omega : ¬ k%p < r),show (p:ℤ)-1-(k%p:ℕ)=0 by omega,pow_add]
  ring

def iterRS (a p : ℕ) : ℕ → ℕ → ℤ
  | 0,k => rTermS a p k
  | t+1,k => ∑ i ∈ range (k+1), iterRS a p t i

def rcS (q p c k : ℕ) : ℤ := iterRS (q/p-1) p (c-1) k

def claim_36 : Prop := ∀ n k : ℕ,
    ∑ i ∈ range (k+1), (i+n).choose n = (k+n+1).choose (n+1)

theorem prove_claim_36 : claim_36 := fun n k => Nat.sum_range_add_choose k n

theorem iterClosedS (a p t k : ℕ) :
    iterRS a p (t+1) k =
      -(∑ j ∈ range (k+1), (-1:ℤ)^(j/p)*((k+t-j).choose t:ℤ)*(a.choose (j/p):ℤ)) := by
  induction t generalizing k with
  | zero =>
    simp [iterRS,rTermS,Finset.sum_neg_distrib]
  | succ t ih =>
    let f := fun (j v : ℕ) => (-1:ℤ)^(j/p)*((v+t).choose t:ℤ)*(a.choose (j/p):ℤ)
    rw [iterRS]
    simp_rw [ih]
    rw [Finset.sum_neg_distrib]
    congr 1
    calc
      _ = ∑ i ∈ range (k+1), ∑ j ∈ range (i+1), f j (i-j) := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
        have := mem_range.mp hj
        dsimp only [f]
        rw [show i+t-j=i-j+t by omega]
      _ = ∑ j ∈ range (k+1), ∑ v ∈ range (k+1-j), f j v := sum_range_diag_flip _ _
      _ = _ := by
        refine sum_congr rfl fun j hj => ?_
        have := mem_range.mp hj
        dsimp only [f]
        rw [← Finset.sum_mul,← Finset.mul_sum,← Nat.cast_sum,
          show k+1-j=k-j+1 by omega,prove_claim_36,show k-j+t+1=k+(t+1)-j by omega]

def claim_37 : Prop := ∀ (F : Type) [Field F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ c k : ℕ, 1 < c → rcS (Fintype.card F) p c k =
    -(∑ j ∈ range (k+1), (-1:ℤ)^(j/p)*((k+c-2-j).choose (c-2):ℤ)*
      ((Fintype.card F/p-1).choose (j/p):ℤ))

theorem prove_claim_37 : claim_37 := by
  intro F _ _ p _ c k hc
  rw [rcS,show c-1=c-2+1 by omega,iterClosedS,show k+(c-2)=k+c-2 by omega]

def sweepS (base : ℕ → F → ℤ) : List F → ℕ → F → ℤ
  | [], k,b => base k b
  | a::l,k,b => ∑ i ∈ range (k+1), sweepS base l (k-i) (b-(i:ℕ)*a)

def delS (D : Finset F) : List F → Finset F
  | [] => D
  | a::l => (delS D l).erase a

def cleanS (D : Finset F) (l : List F) : Prop := l.Nodup ∧ ∀ a ∈ l, a ∈ D

omit [Fintype F] [Field F] in
theorem delMemS (D : Finset F) (l : List F) (x : F) :
    x ∈ delS D l ↔ x ∈ D ∧ x ∉ l := by
  induction l with
  | nil => simp [delS]
  | cons a l ih =>
    rw [delS,mem_erase,ih,List.mem_cons]
    tauto

omit [Fintype F] [Field F] in
theorem cleanConsS {D : Finset F} {a : F} {l : List F} :
    cleanS D (a::l) ↔ cleanS D l ∧ a ∈ delS D l := by
  rw [cleanS,cleanS,List.nodup_cons,delMemS,List.forall_mem_cons]
  tauto

omit [Fintype F] [Field F] in
theorem delCardS {D : Finset F} {l : List F} (hc : cleanS D l) :
    (delS D l).card + l.length = D.card := by
  induction l with
  | nil => simp [delS]
  | cons a l ih =>
    obtain ⟨ht,ha⟩ := cleanConsS.mp hc
    rw [delS,List.length_cons,← ih ht]
    have := card_erase_add_one ha
    omega

theorem sweepErrS {D : Finset F} {l : List F} (hc : cleanS D l) (k : ℕ) (b : F) :
    errS (delS D l) k b = sweepS (errS D) l k b := by
  induction l generalizing k b with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨ht,ha⟩ := cleanConsS.mp hc
    rw [delS,errEraseS ha,sweepS]
    exact sum_congr rfl fun _ _ => ih ht _ _

theorem fieldSumS (F : Type) [Field F] [Fintype F] (hq : 2 < Fintype.card F) :
    ∑ x : F, x = 0 := by
  classical
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (twoS F).card by rw [(qSizeS F).2.2];omega)
  obtain ⟨ha1,ha⟩ := mem_erase.mp ha
  have ha0 := (mem_erase.mp ha).1
  have he : a*(∑ x : F, x) = ∑ x : F, x := by
    rw [Finset.mul_sum]
    simpa [mul_comm] using Equiv.sum_comp (Equiv.mulRight₀ a ha0) (fun x => x)
  exact (mul_eq_zero.mp (show (a-1)*(∑ x : F, x) = 0 by rw [sub_mul,one_mul,he,sub_self])).resolve_left
    (sub_ne_zero.mpr ha1)

def claim_38 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ (A : Finset F) (k : ℕ) (b : F), 2 ≤ A.card →
    (Fintype.card F - A.card) < 2*k → k ≤ Fintype.card F - A.card →
    numS k b ((fullS F) \ A) = numS (Fintype.card F-A.card-k) (-b-∑ a ∈ A,a) ((fullS F) \ A)

theorem prove_claim_38 : claim_38 := by
  intro F _ _ _ A k b ha hl hk
  have hq : 2 < Fintype.card F := by omega
  have hs : A ⊆ fullS F := subset_univ A
  have hc := card_sdiff_of_subset hs
  rw [(qSizeS F).1] at hc
  rw [complementCountS _ (hk.trans hc.ge),hc,sum_sdiff_eq_sub hs,fullS,fieldSumS F hq]
  congr 1
  ring

def proofStep3922_39 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ (l : List F) (a : F), cleanS (twoS F) (a::l) → ∀ (k : ℕ) (b : F),
    1 ≤ k → k ≤ (delS (twoS F) (a::l)).card →
    (numS k b (delS (twoS F) (a::l)):ℤ) =
      (numS k b (delS (twoS F) l):ℤ) - numS (k-1) (b-a) (delS (twoS F) l)

theorem refute_proofStep3922_39 : ¬ proofStep3922_39 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro h
  have ha : (2:ZMod 7) ∈ twoS (ZMod 7) := by
    simp [twoS,nzS,fullS];decide
  have hh := h (ZMod 7) [] 2 (by simp [cleanS,ha]) 2 4 (by decide)
    (by rw [delS,delS,card_erase_of_mem ha,(qSizeS _).2.2,ZMod.card]; decide)
  have ht := numEraseS _ 1 (4:ZMod 7) 2 ha
  have he : (4:ZMod 7)-2=2 := by ring
  rw [delS,delS,show 2-1=1 by decide,oneCountS,he,ite_eq_left ha] at hh
  rw [show 1+1=2 by decide,oneCountS,he,ite_eq_right (notMem_erase _ _)] at ht
  simp only [delS] at hh
  rw [ht,add_zero] at hh
  omega

def claim_40 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ (l : List F) (a : F), cleanS (twoS F) (a::l) → ∀ (k : ℕ) (b : F),
    1 ≤ k → k ≤ (delS (twoS F) (a::l)).card →
    (numS k b (delS (twoS F) (a::l)):ℤ) =
      ∑ i ∈ range (k+1), (-1:ℤ)^i*numS (k-i) (b-(i:ℕ)*a) (delS (twoS F) l)

theorem prove_claim_40 : claim_40 := by
  intro F _ _ _ l a hc k b _ _
  exact sieveS (cleanConsS.mp hc).2 k b

def sCS (p : ℕ) (l : List F) (k : ℕ) (b : F) : ℤ :=
  sweepS (fun t x => sliceS p t ((t:F)-x)) l k b

omit [Fintype F] [DecidableEq F] in
theorem sweepConstS (f : ℕ → ℤ) (l : List F) (k : ℕ) (b : F) :
    sweepS (fun t (_ : F) => f t) l k b =
      ((fun g : ℕ → ℤ => fun t => ∑ i ∈ range (t+1), g i)^[l.length]) f k := by
  induction l generalizing k b with
  | nil => rfl
  | cons a l ih =>
    rw [sweepS,List.length_cons,Function.iterate_succ_apply']
    simp_rw [ih]
    exact sum_range_reflect _ (k+1)

omit [DecidableEq F] in
theorem rcExpandS (p : ℕ) (l : List F) (k : ℕ) (b : F) :
    sweepS (fun t (_ : F) => rBlockS (Fintype.card F/p-1) p t) l k b =
    iterRS (Fintype.card F/p-1) p (l.length+1) k := by
  induction l generalizing k b with
  | nil => rfl
  | cons a l ih =>
    rw [sweepS,List.length_cons,iterRS]
    simp_rw [ih]
    exact sum_range_reflect _ (k+1)

def claim_41 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ (l : List F) (k : ℕ) (b : F), cleanS (twoS F) l → 0 < l.length →
    rcS (Fintype.card F) p (l.length+2) k =
      sweepS (fun t (_ : F) => rBlockS (Fintype.card F/p-1) p t) l k b

theorem prove_claim_41 : claim_41 := by
  intro F _ _ _ p _ l k b _ _
  exact (rcExpandS p l k b).symm

theorem normErrS (p : ℕ) [CharP F p] {l : List F} (hc : cleanS (twoS F) l)
    (k : ℕ) (b : F) (hk : k ≤ Fintype.card F) :
    errS (delS (twoS F) l) k b =
      iterRS (Fintype.card F/p-1) p (l.length+1) k - (Fintype.card F:ℤ)*sCS p l k b := by
  induction l generalizing k b with
  | nil => exact twoSliceS p k b hk
  | cons a l ih =>
    obtain ⟨hh,ha⟩ := cleanConsS.mp hc
    rw [delS,errEraseS ha,List.length_cons,iterRS,sCS,sweepS,
      Finset.mul_sum,← sum_range_reflect (iterRS _ _ (l.length+1)) (k+1),← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => ih hh _ _ (by omega)

def claim_42 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ (l : List F) (k : ℕ) (b : F), cleanS (twoS F) l → 0 < l.length →
    1 ≤ k → k ≤ Fintype.card F-(l.length+2) →
    (Fintype.card F:ℤ)*numS k b (delS (twoS F) l) - (Fintype.card F-(l.length+2)).choose k =
      (-1:ℤ)^k*rcS (Fintype.card F) p (l.length+2) k -
      (Fintype.card F:ℤ)*(-1:ℤ)^k*sCS p l k b

theorem prove_claim_42 : claim_42 := by
  intro F _ _ _ p _ l k b hc _ _ hk
  have hh := delCardS hc
  rw [(qSizeS F).2.2] at hh
  rw [expandErrS,normErrS p hc k b (by omega),
    show (delS (twoS F) l).card=Fintype.card F-(l.length+2) by omega,rcS,show l.length+2-1=l.length+1 by omega]
  ring

def apartS (p : ℕ) [CharP F p] (b : F) (l : List F) : Prop :=
  let _ := ZMod.algebra F p
  LinearIndependent (ZMod p) (b::l).get

def avoidsS (b : F) (l : List F) : Prop :=
  ∃ H : AddSubgroup F, b ∉ H ∧ ∀ a ∈ l, a ∈ H

omit [DecidableEq F] in
theorem apartAvoidsS (p : ℕ) [CharP F p] {b : F} {l : List F} (ha : apartS p b l) : avoidsS b l := by
  let _ := ZMod.algebra F p
  have : Fact (Nat.Prime p) := ⟨(fieldFactsS F p).1⟩
  let s := (b::l).get '' ({0}ᶜ : Set (Fin (b::l).length))
  let V := Submodule.span (ZMod p) s
  change LinearIndependent (ZMod p) (b::l).get at ha
  refine ⟨V.toAddSubgroup,?_,?_⟩
  · exact ha.notMem_span 0
  intro a hx
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
  apply Submodule.subset_span (R := ZMod p) (s := s)
  exact ⟨i.succ,Fin.succ_ne_zero _,rfl⟩

omit [DecidableEq F] [Fintype F] in
theorem shiftAvoidsS {b a : F} {l : List F} (ha : avoidsS b (a::l)) (i : ℕ) :
    avoidsS (b-(i:F)*a) l := by
  obtain ⟨H,hb,hl⟩ := ha
  refine ⟨H,?_,fun x hx => hl x (List.mem_cons_of_mem _ hx)⟩
  intro ht
  have hx : (i:F)*a ∈ H := by
    rw [← nsmul_eq_mul]
    exact H.nsmul_mem (hl a (by simp)) i
  exact hb (by simpa using H.add_mem ht hx)

omit [DecidableEq F] [Fintype F] in
theorem shiftOneS {b a : F} {l : List F} (ha : avoidsS b (1::a::l)) (i : ℕ) :
    avoidsS (b-(i:F)*a) (1::l) := by
  apply shiftAvoidsS
  obtain ⟨H,hb,ht⟩ := ha
  exact ⟨H,hb,by simpa [List.forall_mem_cons,and_left_comm] using ht⟩

omit [DecidableEq F] [Fintype F] in
theorem noPrimeS {b : F} {l : List F} (ha : avoidsS b (1::l)) (p k : ℕ) :
    ¬ inPrimeS p ((k:F)-b) ∧ ¬ inPrimeS p b := by
  obtain ⟨H,hb,ht⟩ := ha
  have he (j : ℕ) : (j:F) ∈ H := by simpa using H.nsmul_mem (ht 1 (by simp)) j
  constructor
  · rintro ⟨r,_,hr⟩
    exact hb (by simpa only [hr,sub_sub_cancel] using H.sub_mem (he k) (he r))
  rintro ⟨r,_,rfl⟩
  exact hb (he r)

theorem errNoSpanS (p : ℕ) [CharP F p] {l : List F} (hc : cleanS (nzS F) l)
    (k : ℕ) (b : F) (ha : avoidsS b l) (hk : k ≤ Fintype.card F) :
    errS (delS (nzS F) l) k b = iterRS (Fintype.card F/p-1) p l.length k := by
  induction l generalizing k b with
  | nil =>
    obtain ⟨H,hb,_⟩ := ha
    have h : b ≠ 0 := fun h => hb (h.symm ▸ H.zero_mem)
    rw [delS,errNzS p _ _ hk,vS,ite_eq_right h,neg_neg,one_mul]
    rfl
  | cons a l ih =>
    obtain ⟨ht,hx⟩ := cleanConsS.mp hc
    rw [delS,errEraseS hx,List.length_cons,iterRS,
      ← sum_range_reflect (iterRS _ _ l.length) (k+1)]
    exact sum_congr rfl fun i _ => ih ht _ _ (shiftAvoidsS ha i) (by omega)

def independentS : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ (l : List F) (k : ℕ) (b : F), cleanS (nzS F) l → 2 ≤ l.length →
    1 ≤ k → k ≤ Fintype.card F-(l.length+1) → apartS p b l →
    (Fintype.card F:ℤ)*numS k b (delS (nzS F) l) = ((Fintype.card F-(l.length+1)).choose k:ℤ) +
      (-1:ℤ)^k*rcS (Fintype.card F) p (l.length+1) k

theorem prove_independentS : independentS := by
  intro F _ _ _ p _ l k b hc _ _ hk ha
  have h := delCardS hc
  rw [(qSizeS F).2.1] at h
  rw [expandErrS,errNoSpanS p hc k b (apartAvoidsS p ha) (by omega),
    show (delS (nzS F) l).card=Fintype.card F-(l.length+1) by omega,rcS,Nat.add_sub_cancel]

def claim_43 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ (l : List F) (k : ℕ) (b : F), cleanS (nzS F) (1::l) → 1 ≤ l.length →
    1 ≤ k → k ≤ Fintype.card F-(l.length+2) → apartS p b (1::l) →
    (Fintype.card F:ℤ)*numS k b (delS (nzS F) (1::l)) = ((Fintype.card F-(l.length+2)).choose k:ℤ) +
      (-1:ℤ)^k*rcS (Fintype.card F) p (l.length+2) k

theorem prove_claim_43 : claim_43 := by
  intro F _ _ _ p _ l k b hc hl hk hn ha
  exact prove_independentS F p (1::l) k b hc (by simp; omega) hk hn ha

theorem vanishS (p : ℕ) [CharP F p] {l : List F} (k : ℕ) (b : F)
    (ha : avoidsS b (1::l)) : sCS p l k b = 0 := by
  induction l generalizing k b with
  | nil => exact sliceOutsideS p k (noPrimeS ha p k).1
  | cons a l ih =>
    rw [sCS,sweepS]
    exact sum_eq_zero fun i _ => ih _ _ (shiftOneS ha i)

def claim_44 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ (l : List F) (b : F), cleanS (twoS F) l → apartS p b (1::l) →
    ¬ inPrimeS p b ∧ ∀ k : ℕ, ¬ inPrimeS p ((k:F)-b) ∧ sCS p l k b = 0

theorem prove_claim_44 : claim_44 := by
  intro F _ _ _ p _ l b _ hi
  have ha := apartAvoidsS p hi
  exact ⟨(noPrimeS ha p 0).2,fun k => ⟨(noPrimeS ha p k).1,vanishS p k b ha⟩⟩

def nonHitS (p : ℕ) : List F → ℕ → F → Prop
  | [],k,b => ¬ inPrimeS p ((k:F)-b)
  | a::l,k,b => ∀ i : ℕ, i ≤ k → nonHitS p l (k-i) (b-(i:F)*a)

def hitS (p : ℕ) (b : F) : ℤ := if ∃ i : Fin p, ((i.val:ℕ):F) = b then 1 else 0

def countIS (p : ℕ) (l : List F) (k : ℕ) (b : F) : ℤ :=
  sweepS (fun _ y => hitS p y) l k b

omit [DecidableEq F] [Fintype F] in
theorem allNonHitS (p k : ℕ) {l : List F} {b : F} (ha : avoidsS b (1::l)) :
    nonHitS p l k b := by
  induction l generalizing b k with
  | nil => exact (noPrimeS ha p k).1
  | cons a l ih =>
    rw [nonHitS]
    exact fun i _ => ih _ (shiftOneS ha i)

theorem sumChooseFlipS (k n : ℕ) :
    ∑ i ∈ range (k+1), ((k-i+n).choose n:ℤ) = ((k+(n+1)).choose (n+1):ℤ) := by
  have h := sum_range_reflect (fun j : ℕ => ((j+n).choose n:ℤ)) (k+1)
  simp only [Nat.add_sub_cancel] at h
  rw [h,← Nat.cast_sum,Nat.sum_range_add_choose,add_assoc]

omit [DecidableEq F] [Fintype F] in
theorem sweepSizeS (l : List F) (k : ℕ) (b : F) :
    sweepS (fun _ (_:F) => 1) l k b = ((k+l.length).choose l.length:ℤ) := by
  induction l generalizing b k with
  | nil => simp [sweepS]
  | cons a l ih =>
    rw [sweepS,List.length_cons]
    simp_rw [ih]
    exact sumChooseFlipS k l.length

omit [DecidableEq F] [Fintype F] in
theorem sweepMonoS {f g : ℕ → F → ℤ} (l : List F) (k : ℕ) (b : F)
    (h : ∀ t, t ≤ k → ∀ x, f t x ≤ g t x) :
    sweepS f l k b ≤ sweepS g l k b := by
  induction l generalizing b k with
  | nil => exact h k le_rfl b
  | cons a l ih =>
    rw [sweepS,sweepS]
    exact sum_le_sum fun i _ => ih _ _ (fun t ht => h t (ht.trans (Nat.sub_le _ _)))

omit [DecidableEq F] [Fintype F] in
theorem sweepNonnegS {f : ℕ → F → ℤ} (l : List F) (k : ℕ) (b : F)
    (h : ∀ t, t ≤ k → ∀ x, 0 ≤ f t x) : 0 ≤ sweepS f l k b := by
  induction l generalizing b k with
  | nil => exact h k le_rfl b
  | cons a l ih =>
    rw [sweepS]
    exact sum_nonneg fun i _ => ih _ _ (fun t ht => h t (ht.trans (Nat.sub_le _ _)))

omit [Fintype F] in
theorem countIZeroS (p k : ℕ) {l : List F} {b : F} (ha : avoidsS b (1::l)) :
    countIS p l k b = 0 := by
  induction l generalizing b k with
  | nil =>
    rw [countIS,sweepS,hitS]
    exact ite_eq_right (fun ⟨i,hi⟩ => (noPrimeS ha p k).2 ⟨i,i.isLt,hi⟩)
  | cons a l ih =>
    rw [countIS,sweepS]
    exact sum_eq_zero fun i _ => ih _ (shiftOneS ha i)

def claim_45 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ (l : List F) (k : ℕ) (b : F), cleanS (twoS F) l →
    0 ≤ countIS p l k b ∧ countIS p l k b ≤ ((k+l.length).choose l.length:ℤ) ∧
    (apartS p b (1::l) → nonHitS p l k b ∧ countIS p l k b = 0)

theorem prove_claim_45 : claim_45 := by
  intro F _ _ _ p _ l k b _
  rw [← sweepSizeS l k b]
  refine ⟨sweepNonnegS l k b ?_,sweepMonoS l k b ?_,fun ha =>
    ⟨allNonHitS p k (apartAvoidsS p ha),countIZeroS p k (apartAvoidsS p ha)⟩⟩
  · intro _ _ x
    dsimp only [hitS]
    split <;> decide
  intro _ _ x
  dsimp only [hitS]
  split <;> decide

def claim_46 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    p < Fintype.card F → ∀ (l : List F) (k : ℕ) (b : F), cleanS (twoS F) l →
    sweepS (fun _ (_:F) => 1) l k b = ((k+l.length).choose l.length:ℤ)

theorem prove_claim_46 : claim_46 := fun _ _ _ _ _ _ _ l k b _ => sweepSizeS l k b

theorem correctionS {q p k : ℕ} (_hp : 0 < p) (hd : p ∣ q) (hq : p < q) (hk : k < q) :
    ((q:ℤ)-p)*((q/p-2).choose (k/p):ℤ) =
    ((q:ℤ)-p-(p:ℤ)*(↑(k/p):ℤ))*((q/p-1).choose (k/p):ℤ) := by
  have hh := Nat.mul_div_cancel' hd
  have h1 : 2 ≤ q/p := by
    by_contra! he
    have := Nat.mul_le_mul_left p (show q/p ≤ 1 by omega)
    rw [mul_one] at this
    omega
  have h2 : k/p < q/p := by
    by_contra! he
    have := (Nat.mul_le_mul_left p he).trans (Nat.mul_div_le k p)
    omega
  have hc := congrArg (fun n : ℕ => (n:ℤ)) (Nat.choose_mul_succ_eq (q/p-2) (k/p))
  rw [show q/p-2+1=q/p-1 by omega,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub (show k/p ≤ q/p-1 by omega),Nat.cast_sub (show 1 ≤ q/p by omega),
    Nat.cast_one] at hc
  have hz : (p:ℤ)*(↑(q/p):ℤ) = q := by exact_mod_cast hh
  linear_combination (p:ℤ)*hc + (((q/p-1).choose (k/p):ℤ)-((q/p-2).choose (k/p):ℤ))*hz

theorem twoPrimeErrS (p k : ℕ) [CharP F p] (hp : p < Fintype.card F)
    (hk : k < Fintype.card F) {r : ℕ} (hr : r < p) :
    (Fintype.card F:ℤ)*sliceS p k (r:F) - rBlockS (Fintype.card F/p-1) p k =
    (-1:ℤ)^(k/p)*((k:ℤ)+1 - Fintype.card F +
      (Fintype.card F:ℤ)*(if k%p < r then 1 else 0))*((Fintype.card F/p-1).choose (k/p):ℤ) := by
  have hf := fieldFactsS F p
  have he := correctionS hf.1.pos hf.2.1 hp hk
  have hg : 2 ≤ Fintype.card F/p := by
    have hz := Nat.mul_div_cancel' hf.2.1
    by_contra! hh
    have := Nat.mul_le_mul_left p (show Fintype.card F/p ≤ 1 by omega)
    rw [mul_one] at this
    omega
  have hm : (p:ℤ)*((k/p:ℕ):ℤ)+((k%p:ℕ):ℤ)=k := by exact_mod_cast Nat.div_add_mod k p
  rw [sliceResidueS p k hr,residueClosedS _ _ hr,blockClosedS _ _ hf.1.pos,topReduceS F p,
    show ((Fintype.card F/p:ℕ):ℤ)-2 = ↑(Fintype.card F/p-2:ℕ) by omega,Ring.choose_natCast]
  linear_combination -(-1:ℤ)^(k/p)*he +
    (-1:ℤ)^(k/p)*((Fintype.card F/p-1).choose (k/p):ℤ)*hm

theorem halfSizeS (F : Type) [Field F] [Fintype F] {p : ℕ} [CharP F p]
    (hp : p < Fintype.card F) : 2*p ≤ Fintype.card F := by
  obtain ⟨a,ha⟩ := (fieldFactsS F p).2.1
  have h : 2 ≤ a := by
    by_contra! he
    have := Nat.mul_le_mul_left p (show a ≤ 1 by omega)
    rw [mul_one] at this
    omega
  rw [ha,mul_comm]
  exact Nat.mul_le_mul_left _ h

theorem rBoundS (a k : ℕ) {p : ℕ} (ha : 1 ≤ a) (hp : 0 < p) :
    |rBlockS a p k| ≤ (p:ℤ)*(a.choose (k/p):ℤ) := by
  rw [blockClosedS a k hp,show (a:ℤ)-1 = ↑(a-1:ℕ) by omega,Ring.choose_natCast]
  have he : ((a-1).choose (k/p):ℤ) ≤ a.choose (k/p) := by
    exact_mod_cast Nat.choose_le_choose (k/p) (Nat.sub_le a 1)
  have hh := mul_le_mul_of_nonneg_left he (Int.natCast_nonneg p)
  have hz := Nat.mod_lt k hp
  have hu := mul_nonneg (show 0 ≤ (p:ℤ)-1-(k%p:ℕ) by omega) (Int.natCast_nonneg (a.choose (k/p)))
  have hl := mul_le_mul_of_nonneg_right (show (p:ℤ)-1-(k%p:ℕ) ≤ p by omega)
    (Int.natCast_nonneg (a.choose (k/p)))
  have hv := mul_nonneg (Int.natCast_nonneg p) (Int.natCast_nonneg ((a-1).choose (k/p)))
  rw [abs_le]
  rcases neg_one_pow_eq_or ℤ (k/p) with h|h <;> rw [h] <;>
    constructor <;> linarith only [hh,hu,hl,hv]

theorem sliceBoundS (p k : ℕ) [CharP F p] (b : F)
    (hp : p < Fintype.card F) (hk : 2*k+2 ≤ Fintype.card F) :
    (Fintype.card F:ℤ)*sliceS p k b - rBlockS (Fintype.card F/p-1) p k ≤
      ((Fintype.card F:ℤ)-p)*((Fintype.card F/p-1).choose (k/p):ℤ) := by
  have hf := fieldFactsS F p
  have hh := halfSizeS F hp
  by_cases ha : inPrimeS p b
  · obtain ⟨r,hr,rfl⟩ := ha
    rw [twoPrimeErrS p k hp (by omega) hr]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    by_cases ht : k < p
    · rw [Nat.div_eq_of_lt ht,pow_zero]
      split <;> ring_nf <;> omega
    rcases neg_one_pow_eq_or ℤ (k/p) with h|h <;> rw [h] <;> split <;> ring_nf <;> omega
  rw [sliceOutsideS p k ha,mul_zero,zero_sub]
  have hg : 1 ≤ Fintype.card F/p-1 := by
    have h := (Nat.le_div_iff_mul_le hf.1.pos).mpr hh
    omega
  exact (neg_le_abs _).trans ((rBoundS _ k hg hf.1.pos).trans
    (mul_le_mul_of_nonneg_right (by omega) (by positivity)))

theorem quotientHalfS {q p k : ℕ} (hd : p ∣ q) (hk : 2*k < q) :
    k/p ≤ (q/p-1)/2 := by
  have h : 2*(k/p) < q/p := by
    by_contra! h
    have he := Nat.mul_le_mul_left p h
    rw [Nat.mul_div_cancel' hd,mul_left_comm] at he
    have := Nat.mul_div_le k p
    omega
  omega

theorem sieveBoundS (p : ℕ) [CharP F p] (hp : p < Fintype.card F)
    (l : List F) (k : ℕ) (b : F) (hk : 2*k+2 ≤ Fintype.card F) :
    (Fintype.card F:ℤ)*sCS p l k b - iterRS (Fintype.card F/p-1) p (l.length+1) k ≤
      ((Fintype.card F:ℤ)-p)*(k+l.length).choose l.length*((Fintype.card F/p-1).choose (k/p):ℤ) := by
  induction l generalizing k b with
  | nil =>
    simp only [List.length_nil,add_zero,Nat.choose_zero_right,Nat.cast_one,mul_one]
    exact sliceBoundS p k ((k:F)-b) hp hk
  | cons a l ih =>
    rw [sCS,sweepS,List.length_cons,iterRS,Finset.mul_sum,
      ← sum_range_reflect (iterRS _ _ (l.length+1)) (k+1),← sum_sub_distrib,
      ← sumChooseFlipS,Finset.mul_sum,Finset.sum_mul]
    refine sum_le_sum fun i _ => ?_
    apply (ih (k-i) (b-(i:F)*a) (by omega)).trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by omega) (by positivity))
    have hm := quotientHalfS (k := k) (fieldFactsS F p).2.1 (by omega)
    exact_mod_cast chooseUpS (Nat.div_le_div_right (Nat.sub_le k i)) hm

def claim_47 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    p < Fintype.card F → ∀ (l : List F) (k : ℕ) (b : F),
    cleanS (twoS F) l → 1 ≤ k → 2*k ≤ Fintype.card F-(l.length+2) →
    (Fintype.card F:ℤ)*sCS p l k b - rcS (Fintype.card F) p (l.length+2) k ≤
      ((Fintype.card F:ℤ)-p)*(k+l.length).choose l.length*((Fintype.card F/p-1).choose (k/p):ℤ)

theorem prove_claim_47 : claim_47 := by
  intro F _ _ _ p _ hp l k b _ hk ht
  exact sieveBoundS p hp l k b (by omega)

def proofStep3922_48 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    p < Fintype.card F → ∀ (k : ℕ) (b : F), 1 ≤ k → 2*k ≤ Fintype.card F-2 →
    rBlockS (Fintype.card F/p-1) p k - (Fintype.card F:ℤ)*sliceS p k b ≤
      ((Fintype.card F:ℤ)-p)*((Fintype.card F/p-1).choose (k/p):ℤ)

theorem refute_proofStep3922_48 : ¬ proofStep3922_48 := by
  classical
  let F := GaloisField 3 2
  let : Fintype F := Fintype.ofFinite _
  have hq : Fintype.card F = 9 := by
    rw [← Nat.card_eq_fintype_card];exact GaloisField.card 3 2 (by decide)
  intro h
  have hp : 3 < Fintype.card F := by omega
  have he := h F 3 hp 1 ((0:ℕ):F) le_rfl (by omega)
  rw [show ∀ x y : ℤ, x-y= -(y-x) from fun x y => (neg_sub y x).symm,
    twoPrimeErrS 3 1 hp (by omega) (by decide : 0 < 3),hq] at he
  exact (by decide : ¬ (-((-1:ℤ)^(1/3:ℕ)*((1:ℤ)+1-9+9*(if 1%3 < 0 then 1 else 0))*
    ((9/3-1:ℕ).choose (1/3):ℤ)) ≤ (9-3:ℤ)*((9/3-1:ℕ).choose (1/3):ℤ))) he

theorem size49S (F : Type) [Field F] [Fintype F] {p : ℕ} [CharP F p]
    (hp : p < Fintype.card F) : p ≤ Fintype.card F / p := by
  obtain ⟨n,hs,hq⟩ := FiniteField.card F p
  have ht : 2 ≤ (n:ℕ) := by
    have hn := n.pos
    by_contra! h
    rw [hq,show (n:ℕ)=1 by omega,pow_one] at hp
    exact (lt_irrefl _ hp)
  rw [Nat.le_div_iff_mul_le hs.pos,hq,← pow_two]
  exact Nat.pow_le_pow_right hs.pos ht

theorem chooseUpper49S {t i j : ℕ} (h : i ≤ j) (hj : 2*j < t) :
    (t-2).choose i ≤ (t-2).choose j := by
  by_cases he : j ≤ (t-2) / 2
  · exact chooseUpS h he
  by_cases hij : i=j
  · exact hij ▸ le_rfl
  rw [← Nat.choose_symm (show j ≤ t-2 by omega)]
  exact chooseUpS (by omega) (by omega)

def cc49S (t j : ℕ) : ℕ := (t-1).choose j
def zz49S (t j : ℕ) : ℕ := (t-1)*(t-2).choose j
def uu49S (t j : ℕ) : ℕ := (t-j)*cc49S t j

theorem zzId49S {t : ℕ} (ht : 2 ≤ t) (j : ℕ) :
    zz49S t j = (t-1-j)*cc49S t j := by
  have h := Nat.choose_mul_succ_eq (t-2) j
  rw [show t-2+1=t-1 by omega] at h
  rw [zz49S,cc49S,mul_comm, h, mul_comm]

theorem uuId49S {t j : ℕ} (ht : 2 ≤ t) (hj : j < t) :
    uu49S t j = zz49S t j + cc49S t j := by
  rw [uu49S,zzId49S ht, show t-j = t-1-j+1 by omega, add_mul,one_mul]

theorem prevId49S {t j : ℕ} (hj : 1 ≤ j) :
    (t-j)*cc49S t (j-1) = j*cc49S t j := by
  have h := Nat.choose_succ_right_eq (t-1) (j-1)
  rw [show j-1+1=j by omega,show t-1-(j-1)=t-j by omega] at h
  rw [mul_comm,mul_comm j,cc49S,cc49S,h]

theorem uuPrev49S {t j : ℕ} (hj : 1 ≤ j) (ht : j ≤ t) :
    uu49S t (j-1) = j*cc49S t j + cc49S t (j-1) := by
  rw [uu49S, show t-(j-1) = t-j+1 by omega,add_mul,one_mul,prevId49S hj]

theorem ccUp49S {t i j : ℕ} (h : i ≤ j) (hj : 2*j < t) :
    cc49S t i ≤ cc49S t j := chooseUpS h (by omega)

theorem uuUp49S {t i j : ℕ} (ht : 2 ≤ t) (h : i ≤ j) (hj : 2*j < t) :
    uu49S t i ≤ uu49S t j := by
  rw [uuId49S ht (show i < t by omega),uuId49S ht (by omega)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (chooseUpper49S h hj)) (ccUp49S h hj)

theorem early49S {t j : ℕ} (hj : 1 ≤ j) (ht : 2*j+2 ≤ t)
    (hn : j ≠ 1 ∨ t ≠ 4) :
    j*uu49S t (j-1) + cc49S t j ≤ j*zz49S t j := by
  rw [uuPrev49S hj (by omega),zzId49S (by omega)]
  by_cases h : 2*j+3 ≤ t
  · have hh := Nat.mul_le_mul_right (cc49S t j) (show j+2 ≤ t-1-j by omega)
    have hg := Nat.mul_le_mul_left j hh
    have he := Nat.mul_le_mul_left j (ccUp49S (show j-1 ≤ j by omega) (show 2*j < t by omega))
    have hl := Nat.mul_le_mul_right (cc49S t j) hj
    nlinarith only [hg,he,hl]
  have ht' : t = 2*j+2 := by omega
  have hj' : 2 ≤ j := by omega
  have he := prevId49S (t:=t) hj
  rw [show t-j = j+2 by omega] at he
  have hgap : j*cc49S t (j-1) + cc49S t j ≤ j*cc49S t j := by
    rcases le_total (cc49S t j) (2*cc49S t (j-1)) with h₀|h₀
    · nlinarith only [he,h₀]
    have hu := Nat.mul_le_mul_left j h₀
    have hv := Nat.mul_le_mul_right (cc49S t j) hj'
    nlinarith only [hu,hv]
  rw [show t-1-j = j+1 by omega]
  nlinarith only [hgap]

theorem central49S {t j : ℕ} (hj : 2 ≤ j) (ht : t = 2*j+1) :
    2*(j-1)*uu49S t (j-2) + 2*uu49S t (j-1) + cc49S t j ≤ 2*j*zz49S t j := by
  by_cases he : j = 2
  · subst j; subst t; decide
  have h₁ := prevId49S (t:=t) (show 1 ≤ j by omega)
  rw [show t-j = j+1 by omega] at h₁
  have h₂ := ccUp49S (show j-2 ≤ j-1 by omega) (show 2*(j-1) < t by omega)
  have h₃ : cc49S t j ≤ 2*cc49S t (j-1) := by
    have h₀ : j*(cc49S t j) ≤ j*(2*cc49S t (j-1)) := by
      have h₄ := Nat.mul_le_mul_right (cc49S t (j-1)) (show j+1 ≤ j*2 by omega)
      nlinarith only [h₁,h₄]
    exact Nat.le_of_mul_le_mul_left h₀ (by omega)
  have h₅ : uu49S t (j-2) + cc49S t (j-1) ≤ zz49S t j := by
    rw [show j-2 = j-1-1 by omega,uuPrev49S (by omega) (by omega),
      zzId49S (by omega), show t-1-j = j by omega,show j-1-1=j-2 by omega]
    have h₆ := congrArg (fun a => a*cc49S t (j-1)) (show j-1+1=j by omega)
    nlinarith only [h₁,h₂,h₆]
  have h₆ : uu49S t (j-1) = zz49S t j + cc49S t (j-1) := by
    rw [uuPrev49S (by omega) (by omega),zzId49S (by omega),show t-1-j = j by omega]
  have h₇ := Nat.mul_le_mul_left (2*(j-1)) h₅
  have h₈ := Nat.mul_le_mul_right (cc49S t (j-1)) (show 4 ≤ 2*(j-1) by omega)
  have h₉ := congrArg (fun a => 2*a*zz49S t j) (show j-1+1=j by omega)
  nlinarith only [h₃,h₆,h₇,h₈,h₉]

def partial49S (p t m : ℕ) : ℕ :=
  ∑ i ∈ range m, uu49S t (i/p)

theorem segment49S {t p j : ℕ} (hp : 0 < p) (ht : 2 ≤ t) (hj : 2*j < t)
    (o m : ℕ) (hm : o+m ≤ (j+1)*p) :
    partial49S p t (o+m) ≤ partial49S p t o + m * uu49S t j := by
  rw [partial49S,partial49S,sum_range_add]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i ∈ range m, uu49S t j := by
      refine sum_le_sum fun i hi => uuUp49S ht ?_ hj
      have := mem_range.mp hi
      have hg := (Nat.div_lt_iff_lt_mul hp).mpr (show o+i < (j+1)*p by omega)
      omega
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]

theorem first49S {t p j : ℕ} (hp : 0 < p) (ht : 2 ≤ t) (hj : 2*j < t)
    (m : ℕ) (hm : m ≤ (j+1)*p) :
    partial49S p t m ≤ m * uu49S t j := by
  have h := segment49S hp ht hj 0 m (by omega)
  simpa [partial49S] using h

theorem sumsEarly49S {t p j s : ℕ} (hp : 0 < p) (ht : p ≤ t)
    (hs : s ≤ p) (hj : 1 ≤ j) (hc : 2*j+2 ≤ t) :
    partial49S p t (j*p + s) ≤ (j*p+s)*zz49S t j + t := by
  have hb := first49S hp (show 2 ≤ t by omega) (show 2*(j-1) < t by omega)
    (j*p) (by rw [show j-1+1=j by omega])
  have hm := segment49S hp (show 2 ≤ t by omega) (show 2*j < t by omega)
    (j*p) s (by rw [add_mul,one_mul]; omega)
  apply hm.trans
  apply (Nat.add_le_add_right hb _).trans
  by_cases he : j=1 ∧ t=4
  · obtain ⟨rfl,rfl⟩ := he
    change 1*p*4+s*9 ≤ (1*p+s)*6+4
    omega
  have h₁ := Nat.mul_le_mul_left p (early49S hj hc (by omega))
  have h₂ := Nat.mul_le_mul_right (cc49S t j) hs
  rw [uuId49S (by omega) (show j < t by omega)]
  nlinarith only [h₁,h₂,Nat.zero_le t]

theorem sumsCentral49S {t p j s : ℕ} (hp : 0 < p) (hs : 2*s ≤ p)
    (hj : 2 ≤ j) (hc : t = 2*j+1) :
    partial49S p t (j*p+s) ≤ (j*p+s)*zz49S t j + t := by
  have ht : 2 ≤ t := by omega
  have hb := first49S hp ht (show 2*(j-2) < t by omega) ((j-1)*p)
    (by rw [show j-2+1=j-1 by omega])
  have hm := segment49S hp ht (show 2*(j-1) < t by omega) ((j-1)*p) p
    (by rw [add_mul,one_mul])
  have hjp : (j-1)*p + p = j*p := by
    rw [← Nat.succ_mul,show (j-1).succ=j by omega]
  rw [hjp] at hm
  have hn := segment49S hp ht (show 2*j < t by omega) (j*p) s
    (by rw [add_mul,one_mul]; omega)
  apply hn.trans
  apply (Nat.add_le_add_right (hm.trans (Nat.add_le_add_right hb _)) _).trans
  have h₁ := Nat.mul_le_mul_left p (central49S hj hc)
  have h₂ := Nat.mul_le_mul_right (cc49S t j) hs
  rw [uuId49S ht (show j < t by omega)]
  nlinarith only [h₁,h₂,Nat.zero_le t]

theorem sumsAll49S {t p k : ℕ} (hp : 2 ≤ p) (ht : p ≤ t)
    (hk : 2*k+3 ≤ p*t) (hne : p ≠ 3 ∨ t ≠ 3 ∨ k ≠ 3) :
    partial49S p t (k+1) ≤ (k+1)*zz49S t (k/p) + t := by
  have hp' : 0 < p := by omega
  let j := k/p
  have hjp : j*p ≤ k := by rw [mul_comm]; exact Nat.mul_div_le k p
  have htop : k < (j+1)*p := (Nat.div_lt_iff_lt_mul hp').mp (by dsimp [j]; omega)
  rw [add_mul,one_mul] at htop
  have hhi : 2*j < t := by
    by_contra! ht'
    have h := Nat.mul_le_mul_left p ht'
    rw [show p*(2*j) = 2*(j*p) by ring] at h
    omega
  change _ ≤ (k+1)*zz49S t j + t
  by_cases hz : j=0
  · rw [hz] at htop ⊢
    rw [zero_mul] at htop
    have h := first49S hp' (show 2 ≤ t by omega) (show 2*0 < t by omega) (k+1)
      (by rw [zero_add,one_mul]; omega)
    simp only [uu49S,cc49S,tsub_zero,Nat.choose_zero_right,mul_one] at h
    simp only [zz49S,Nat.choose_zero_right,mul_one]
    rw [Nat.mul_sub,mul_one]
    omega
  let s := k+1-j*p
  have hs : k+1 = j*p+s := by dsimp only [s]; omega
  rw [hs]
  by_cases hc : 2*j+2 ≤ t
  · exact sumsEarly49S hp' ht (by omega) (by omega) hc
  have he : t = 2*j+1 := by omega
  have ht' : p*t = 2*(j*p)+p := by rw [he];ring
  have hh : 2*s ≤ p := by omega
  by_cases he' : j=1
  · have ht₀ : t = 3 := by omega
    rw [he',one_mul] at hs
    omega
  exact sumsCentral49S hp' hh (by omega) he

theorem eraseNext49S {D : Finset F} {a : F} (ha : a ∈ D) (j : ℕ) (x : F) :
    errS (D.erase a) (j+1) x = errS D (j+1) x + errS (D.erase a) j (x-a) := by
  have hc : D.card.choose (j+1) = (D.erase a).card.choose j + (D.erase a).card.choose (j+1) := by
    rw [← Nat.choose_succ_succ,Nat.succ_eq_add_one,card_erase_add_one ha]
  rw [errS,errS,errS,numEraseS D j x a ha,hc,Nat.cast_add,Nat.cast_add,pow_succ]
  ring

theorem firstErr49S (D : Finset F) (b : F) :
    |errS D 1 b| ≤ (Fintype.card F:ℤ) := by
  have h := card_le_univ D
  rw [errS,oneCountS,Nat.choose_one_right,pow_one,neg_one_mul,abs_neg,abs_le]
  split <;> simp only [Nat.cast_one,Nat.cast_zero,mul_one,mul_zero] <;> omega

theorem twoAbs49S (p k : ℕ) [CharP F p] (b : F)
    (hp : p < Fintype.card F) (hk : 2*k+3 ≤ Fintype.card F) :
    |errS (twoS F) k b| ≤ ((Fintype.card F:ℤ)-k-1)*(cc49S (Fintype.card F/p) (k/p):ℤ) := by
  have hf := (fieldFactsS F p).1
  have hh := halfSizeS F hp
  rw [twoSliceS p k b (by omega),abs_sub_comm,cc49S]
  generalize (k:F)-b=y
  by_cases ha : inPrimeS p y
  · obtain ⟨r,hr,rfl⟩ := ha
    rw [twoPrimeErrS p k hp (by omega) hr,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,
      one_mul, Nat.abs_cast]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [abs_le]
    split <;> ring_nf <;> omega
  rw [sliceOutsideS p k ha,mul_zero,zero_sub,abs_neg]
  have hg : 1 ≤ Fintype.card F/p-1 := by
    have h := (Nat.le_div_iff_mul_le hf.pos).mpr hh
    omega
  exact (rBoundS _ k hg hf.pos).trans
    (mul_le_mul_of_nonneg_right (by omega) (by positivity))

theorem twoBlock49S (p k : ℕ) [CharP F p] (b : F)
    (hp : p < Fintype.card F) (hk : 2*k+3 ≤ Fintype.card F) :
    |errS (twoS F) k b| ≤ (p:ℤ)*(uu49S (Fintype.card F/p) (k/p):ℤ) := by
  have hd := (fieldFactsS F p).2.1
  apply (twoAbs49S p k b hp hk).trans
  rw [uu49S,Nat.cast_mul,← mul_assoc,← Nat.cast_mul,Nat.mul_sub,Nat.mul_div_cancel' hd]
  have h := Nat.mul_div_le k p
  exact mul_le_mul_of_nonneg_right (by omega) (by positivity)

theorem threeSum49S (p : ℕ) [CharP F p] (hp : p < Fintype.card F) {a : F} (ha : a ∈ twoS F)
    (k : ℕ) (b : F) (h1 : 1 ≤ k) (hk : 2*k+3 ≤ Fintype.card F) :
    |errS ((twoS F).erase a) k b| + Fintype.card F ≤
    (p:ℤ)*(partial49S p (Fintype.card F/p) (k+1):ℤ) := by
  induction k,h1 using Nat.le_induction generalizing b with
  | base =>
    have h := fieldFactsS F p
    have he : (p:ℤ)*((Fintype.card F/p:ℕ):ℤ) = Fintype.card F := by
      exact_mod_cast Nat.mul_div_cancel' h.2.1
    have ht := firstErr49S ((twoS F).erase a) b
    simp only [partial49S,sum_range_succ,sum_range_zero,zero_add,Nat.zero_div,
      Nat.div_eq_of_lt h.1.one_lt,uu49S,tsub_zero,cc49S,Nat.choose_zero_right,mul_one,Nat.cast_add]
    linarith only [he,ht]
  | succ k h ih =>
    have ht := ih (b-a) (by omega)
    have he := twoBlock49S p (k+1) b hp hk
    rw [eraseNext49S ha,partial49S,sum_range_succ,Nat.cast_add]
    rw [partial49S] at ht
    linarith only [ht,he,abs_add_le (errS (twoS F) (k+1) b) (errS ((twoS F).erase a) k (b-a))]

theorem tiny49S [CharP F 3] (hq : Fintype.card F = 9) {a : F} (ha : a ∈ twoS F) (b : F) :
    |errS ((twoS F).erase a) 3 b| ≤ 24 := by
  have he := twoAbs49S 3 3 b (by omega) (by omega)
  have hf := twoAbs49S 3 2 (b-a) (by omega) (by omega)
  rw [hq] at he hf
  norm_num [cc49S,Nat.choose] at he hf
  have hg : |errS ((twoS F).erase a) 1 (b-a-a)| ≤ 6 := by
    rw [errS,oneCountS,Nat.choose_one_right,card_erase_of_mem ha,(qSizeS F).2.2,hq]
    split <;> norm_num
  rw [show 3=2+1 by rfl,eraseNext49S ha,show 2=1+1 by rfl,eraseNext49S ha]
  exact (abs_add_le _ _).trans ((add_le_add he ((abs_add_le _ _).trans
    (add_le_add hf hg))).trans (by decide))

theorem threeCore49S (p : ℕ) [CharP F p] (hp : p < Fintype.card F) {a : F} (ha : a ∈ twoS F)
    (k : ℕ) (b : F) (h1 : 1 ≤ k) (hk : 2*k+3 ≤ Fintype.card F) :
    |errS ((twoS F).erase a) k b| ≤
      ((Fintype.card F:ℤ)-p)*((k+1:ℕ):ℤ)*((Fintype.card F/p-2).choose (k/p):ℤ) := by
  have hf := fieldFactsS F p
  have ht := size49S F hp
  have he := Nat.mul_div_cancel' hf.2.1
  by_cases hx : p = 3 ∧ Fintype.card F/p = 3 ∧ k = 3
  · obtain ⟨rfl,hq,rfl⟩ := hx
    have hz : Fintype.card F = 9 := by omega
    apply (tiny49S hz ha b).trans
    rw [hz]
    decide
  have hh := threeSum49S p hp ha k b h1 hk
  have hb := sumsAll49S (k:=k) hf.1.two_le ht (by omega) (by omega)
  have hm : (p:ℤ)*(partial49S p (Fintype.card F/p) (k+1):ℤ) ≤
      (p:ℤ)*(((k+1:ℕ):ℤ)*(zz49S (Fintype.card F/p) (k/p):ℤ) + ((Fintype.card F/p:ℕ):ℤ)) := by
    exact_mod_cast Nat.mul_le_mul_left p hb
  have hh' : (p:ℤ)*((Fintype.card F/p:ℕ):ℤ)=Fintype.card F := by exact_mod_cast he
  have hz : (p:ℤ)*((Fintype.card F/p-1:ℕ):ℤ) = Fintype.card F-(p:ℤ) := by
    rw [Nat.cast_sub (show 1 ≤ Fintype.card F/p from le_trans hf.1.one_le ht),Nat.cast_one,
      mul_sub,mul_one,hh']
  rw [zz49S,Nat.cast_mul,mul_add,hh',show ∀ w x y z : ℤ, w*(x*(y*z)) = w*y*x*z by
    intros; ring,hz] at hm
  exact le_of_add_le_add_right (hh.trans hm)

theorem afterThree49S (p : ℕ) [CharP F p] (hp : p < Fintype.card F)
    (l : List F) (k : ℕ) (b : F) (hc : cleanS (twoS F) l) (hl : 1 ≤ l.length)
    (h1 : 1 ≤ k) (hk : 2*k+3 ≤ Fintype.card F) :
    |errS (delS (twoS F) l) k b| ≤
      ((Fintype.card F:ℤ)-p)*(k+l.length).choose l.length*((Fintype.card F/p-2).choose (k/p):ℤ) := by
  induction l generalizing k b with
  | nil => simp at hl
  | cons a l ih =>
    obtain ⟨ht,ha⟩ := cleanConsS.mp hc
    by_cases he : l=[]
    · subst l
      rw [delS,delS,List.length_singleton,Nat.choose_one_right]
      exact threeCore49S p hp ha k b h1 hk
    have hpos : 1 ≤ l.length := List.length_pos_of_ne_nil he
    have hf := fieldFactsS F p
    have hh := halfSizeS F hp
    rw [delS,List.length_cons]
    induction k,h1 using Nat.le_induction generalizing b with
    | base =>
      apply (firstErr49S _ _).trans
      rw [Nat.div_eq_of_lt hf.1.one_lt,Nat.choose_zero_right,Nat.cast_one,mul_one,
        ← Nat.choose_symm (show l.length+1 ≤ 1+(l.length+1) by omega),
        show 1+(l.length+1)-(l.length+1) = 1 by omega,Nat.choose_one_right]
      have hq : (2:ℤ) ≤ ((1+(l.length+1):ℕ):ℤ) := by omega
      have hv := mul_le_mul_of_nonneg_left hq (show (0:ℤ) ≤ Fintype.card F-(p:ℤ) by omega)
      omega
    | succ k hj ihk =>
      have hD := ih (k+1) b ht hpos (by omega) hk
      have he' := ihk (b-a) (by omega)
      have hq := quotientHalfS (k:=k+1) hf.2.1 (by omega)
      have hf' : 2 ≤ Fintype.card F/p := (hf.1.two_le).trans (size49S F hp)
      have hm : ((Fintype.card F/p-2).choose (k/p):ℤ) ≤ (Fintype.card F/p-2).choose ((k+1)/p) := by
        exact_mod_cast chooseUpper49S (t:=Fintype.card F/p) (j:=(k+1)/p) (Nat.div_le_div_right (show k ≤ k+1 by omega)) (by omega)
      have hg := he'.trans (mul_le_mul_of_nonneg_left hm (mul_nonneg (by omega) (by positivity)))
      rw [eraseNext49S ha]
      apply (abs_add_le _ _).trans
      apply (add_le_add hD hg).trans
      rw [show k+1+(l.length+1) = (k+1+l.length).succ by omega,Nat.choose_succ_succ,
        Nat.cast_add,show k+(l.length+1)=k+1+l.length by omega, mul_add,add_mul]

def claim_49 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    p < Fintype.card F → ∀ (l : List F) (k : ℕ) (b : F),
    cleanS (twoS F) l → 1 ≤ l.length → 1 ≤ k → 2*k ≤ Fintype.card F-(l.length+2) →
    |(Fintype.card F:ℤ)*numS k b (delS (twoS F) l) - (Fintype.card F-(l.length+2)).choose k| ≤
      ((Fintype.card F:ℤ)-p)*(k+l.length).choose l.length*((Fintype.card F/p-2).choose (k/p):ℤ)

theorem prove_claim_49 : claim_49 := by
  intro F _ _ _ p _ hp l k b hc hl h1 hk
  have hD := delCardS hc
  rw [(qSizeS F).2.2] at hD
  have h := afterThree49S p hp l k b hc hl h1 (by omega)
  rw [errS,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    show (delS (twoS F) l).card = Fintype.card F-(l.length+2) by omega] at h
  exact h

def unreducedS : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    p < Fintype.card F → ∀ (l : List F) (k : ℕ) (b : F),
    cleanS (twoS F) l → 1 ≤ l.length → 1 ≤ k → k ≤ Fintype.card F-(l.length+2) →
    |(Fintype.card F:ℤ)*numS k b (delS (twoS F) l) - (Fintype.card F-(l.length+2)).choose k| ≤
      ((Fintype.card F:ℤ)-p)*(k+l.length).choose l.length*((Fintype.card F/p-2).choose (k/p):ℤ)

theorem refute_unreducedS : ¬ unreducedS := by
  classical
  intro h
  let F := GaloisField 3 2
  let : Fintype F := Fintype.ofFinite _
  have hq : Fintype.card F = 9 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 2 (by decide)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (twoS F).card by rw [(qSizeS F).2.2,hq]; decide)
  have hh := h F 3 (by omega) [a] 6 0 (by simp [cleanS,ha]) (by simp) (by decide)
    (by simp [hq])
  rw [hq,List.length_singleton,show 9-(1+2) = 6 by rfl,Nat.choose_self,show 6/3 = 2 by rfl,
    Nat.choose_eq_zero_of_lt (show 9/3-2 < 2 by decide),Nat.cast_zero,mul_zero,
    Nat.cast_one,abs_nonpos_iff] at hh
  omega

def listedSymmetryS (n : ℕ) (a : ℕ → ℕ) : Prop := ∀ i : ℕ, i < n → a i = a (n-i)

theorem withZeroMirrorS (D : Finset F) (hD : D = fullS F ∨ D = nzS F)
    (hq : 2 < Fintype.card F) (b : F) : listedSymmetryS D.card (fun k => numS k b D) := by
  have hz : ∑ x ∈ D, x = 0 := by
    rcases hD with rfl|rfl
    · exact fieldSumS F hq
    rw [nzS,Finset.sum_erase _ (by rfl)]
    exact fieldSumS F hq
  intro i hi
  dsimp only
  rw [complementCountS D hi.le b,hz,zero_sub]
  by_cases hb : b=0
  · simp [hb]
  rw [countScaleS D hD _ (neg_ne_zero.mpr hb),countScaleS D hD _ hb]

def withEmptyS : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    2 < Fintype.card F → ∀ b : F,
      listedSymmetryS (Fintype.card F) (fun k => numS k b (fullS F)) ∧
      listedSymmetryS (Fintype.card F-1) (fun k => numS k b (nzS F))

theorem prove_withEmptyS : withEmptyS := by
  intro F _ _ _ hq b
  have h₁ := withZeroMirrorS (fullS F) (Or.inl rfl) hq b
  have h₂ := withZeroMirrorS (nzS F) (Or.inr rfl) hq b
  rw [(qSizeS F).1] at h₁
  rw [(qSizeS F).2.1] at h₂
  exact ⟨h₁,h₂⟩

theorem twoFailsS :
    ¬ listedSymmetryS 2 (fun k => numS k (0:ZMod 2) (fullS (ZMod 2))) ∧
    ¬ listedSymmetryS 1 (fun k => numS k (0:ZMod 2) (nzS (ZMod 2))) := by
  constructor
  · intro h
    have he := h 0 (by decide)
    exact (by decide : ¬ numS 0 (0:ZMod 2) (fullS (ZMod 2)) =
      numS 2 (0:ZMod 2) (fullS (ZMod 2))) he
  intro h
  have he := h 0 (by decide)
  exact (by decide : ¬ numS 0 (0:ZMod 2) (nzS (ZMod 2)) =
    numS 1 (0:ZMod 2) (nzS (ZMod 2))) he

def theoremScopeS : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    p < Fintype.card F → ∀ (D : Finset F) (k : ℕ) (b : F),
    1 ≤ k → 2*k ≤ D.card → D.card ≤ Fintype.card F - 2 →
    |(Fintype.card F:ℤ)*numS k b D - D.card.choose k| ≤
      ((Fintype.card F:ℤ)-p)*(k+Fintype.card F-D.card-2).choose (Fintype.card F-D.card-2)*
        ((Fintype.card F/p-2).choose (k/p):ℤ)

theorem refute_theoremScopeS : ¬ theoremScopeS := by
  classical
  intro h
  let F := GaloisField 3 2
  let : Fintype F := Fintype.ofFinite _
  have hq : Fintype.card F = 9 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 2 (by decide)
  have ht := h F 3 (by omega) (twoS F) 1 0 le_rfl
    (by rw [(qSizeS F).2.2,hq];decide) (qSizeS F).2.2.le
  rw [oneCountS,ite_eq_right (by simp [twoS,nzS]),(qSizeS F).2.2,hq] at ht
  norm_num [Nat.choose] at ht

theorem rPrimeS {p k : ℕ} (hk : k < p) (c : ℕ) :
    iterRS (p/p-1) p (c+1) k = -(((k+c+1).choose (c+1)):ℤ) := by
  have hp : 0 < p := by omega
  rw [iterClosedS,Nat.div_self hp]
  have he : (∑ j ∈ range (k+1), (-1:ℤ)^(j/p)*((k+c-j).choose c:ℤ)*
      ((1-1:ℕ).choose (j/p):ℤ)) = ∑ j ∈ range (k+1), ((k-j+c).choose c:ℤ) := by
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    simp [Nat.div_eq_of_lt (show j < p by omega),show k+c-j=k-j+c by omega]
  rw [he,sumChooseFlipS,add_assoc]

theorem slicePrimeS (p : ℕ) [CharP F p] (_hp : Fintype.card F = p) (k : ℕ) (hk : k < p) (b : F) :
    sliceS p k b = 0 ∨ sliceS p k b = -1 := by
  by_cases h : inPrimeS p b
  · obtain ⟨r,hr,rfl⟩ := h
    rw [sliceResidueS p k hr,residueClosedS _ _ hr,Nat.div_eq_of_lt hk,Ring.choose_zero_right,
      Nat.choose_zero_right,Nat.cast_one]
    split <;> norm_num
  exact Or.inl (sliceOutsideS p k h)

def claim_50 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    Fintype.card F = p → ∀ c k : ℕ, 2 ≤ c → c ≤ p → k ≤ p-c →
    rcS p p c k = -(∑ j ∈ range (k+1), ((k+c-2-j).choose (c-2):ℤ)) ∧
    rcS p p c k = -((k+c-1).choose (c-1):ℤ) ∧
    ∀ b : F, sliceS p k b = 0 ∨ sliceS p k b = -1

theorem prove_claim_50 : claim_50 := by
  intro F _ _ _ p _ hp c k hc ht hk
  have hkp : k < p := by omega
  refine ⟨?_,?_,slicePrimeS p hp k hkp⟩
  · rw [← hp] at ht hk
    have h := prove_claim_37 F p c k hc
    rw [hp,Nat.div_self (by omega : p>0)] at h
    rw [h]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    simp [Nat.div_eq_of_lt (show j < p by omega)]
  rw [rcS,show c-1=c-2+1 by omega,rPrimeS hkp,show k+(c-2)+1=k+c-1 by omega]

omit [Field F] in
theorem twoSetS {D : Finset F} (hD : D.card + 2 = Fintype.card F) :
    ∃ x y : F, x ≠ y ∧ D = ((fullS F).erase x).erase y := by
  have hh : Dᶜ.card = 2 := by rw [card_compl];omega
  obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp hh
  refine ⟨x,y,hxy,?_⟩
  ext z
  have h := congrArg (fun s : Finset F => z ∈ s) he
  simp only [mem_compl,mem_insert,mem_singleton] at h
  simp only [mem_erase,fullS,mem_univ]
  tauto

theorem primeBaseS (p : ℕ) [CharP F p] (hp : Fintype.card F = p) (k : ℕ) (b : F)
    (D : Finset F) (hD : D.card+2=p) (hk : k ≤ D.card) :
    ∃ m : ℤ, 0 ≤ m ∧ m ≤ 1 ∧ errS D k b = -((k+1:ℕ):ℤ) + (p:ℤ)*m := by
  obtain ⟨x,y,hxy,rfl⟩ := twoSetS (hD.trans hp.symm)
  let t := (y-x)⁻¹*(b-(k:F)*x)
  have he : errS (((fullS F).erase x).erase y) k b = errS (twoS F) k t := by
    have hc : (((fullS F).erase x).erase y).card = (twoS F).card := by
      rw [(qSizeS _).2.2,hp];omega
    rw [errS,errS,hc]
    by_cases h : k=0
    · subst k
      simp [zeroCountS,t,inv_ne_zero (sub_ne_zero.mpr hxy.symm)]
    rw [prove_claim_31 F x y hxy b k (by omega) (by omega)]
  rw [he,twoSliceS p _ t (by omega),hp]
  have hr : rBlockS (p/p-1) p k = -((k+1:ℕ):ℤ) := by
    change iterRS (p/p-1) p 1 k = _
    simpa only [add_zero,zero_add,Nat.choose_one_right] using rPrimeS (by omega : k < p) 0
  rw [hr]
  refine ⟨-sliceS p k ((k:F)-t),?_,?_,by ring⟩ <;>
    rcases slicePrimeS p hp k (by omega) ((k:F)-t) with h|h <;> omega

theorem primeIterS (p : ℕ) [CharP F p] (hp : Fintype.card F = p)
    (t : ℕ) (D : Finset F) (hD : D.card+(t+2)=p) (k : ℕ) (b : F) (hk : k ≤ D.card) :
    ∃ m : ℤ, 0 ≤ m ∧ m ≤ ((k+t).choose t:ℤ) ∧
    errS D k b = -((k+(t+1)).choose (t+1):ℤ) + (p:ℤ)*m := by
  induction t generalizing D k b with
  | zero => simpa using primeBaseS p hp k b D hD hk
  | succ t ih =>
    have hn : 0 < Dᶜ.card := by rw [card_compl,hp];omega
    obtain ⟨a,ha⟩ := card_pos.mp hn
    have ha' := mem_compl.mp ha
    let E := insert a D
    have hc : E.card = D.card+1 := card_insert_of_notMem ha'
    have hx : a ∈ E := mem_insert_self _ _
    have hs (i : ℕ) := ih E (by omega) (k-i) (b-(i:F)*a) (by omega)
    choose m hm0 hm he using hs
    refine ⟨∑ i ∈ range (k+1), m i,sum_nonneg (fun i _ => hm0 i),?_,?_⟩
    · rw [← sumChooseFlipS]
      exact sum_le_sum fun i _ => hm i
    have hd : D = E.erase a := (erase_insert ha').symm
    rw [hd,errEraseS hx]
    simp_rw [he]
    rw [sum_add_distrib,Finset.sum_neg_distrib,← Finset.mul_sum,sumChooseFlipS]

def claim_51 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    Fintype.card F = p → ∀ (c : ℕ) (D : Finset F), 2 ≤ c → D.card+c=p →
    ∀ (k : ℕ) (b : F), 1 ≤ k → k ≤ D.card →
    ∃ m : ℤ, 0 ≤ m ∧ m ≤ ((k+c-2).choose k:ℤ) ∧
    (p:ℤ)*numS k b D = ((p-c).choose k:ℤ) -
      (-1:ℤ)^k*((k+c-1).choose k:ℤ) + (p:ℤ)*(-1:ℤ)^k*m

theorem prove_claim_51 : claim_51 := by
  intro F _ _ _ p _ hp c D hc hd k b _ hk
  obtain ⟨m,hm,hb,he⟩ := primeIterS p hp (c-2) D (by omega) k b hk
  refine ⟨m,hm,?_,?_⟩
  · rw [show k+c-2=k+(c-2) by omega,Nat.choose_symm_add]
    exact hb
  have hn := expandErrS D k b
  rw [he,hp,show D.card=p-c by omega] at hn
  rw [hn,show k+c-1=k+(c-2+1) by omega,Nat.choose_symm_add (a:=k) (b:=c-2+1)]
  ring

def claim_52 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    Fintype.card F = p → ∀ (D : Finset F) (k : ℕ) (b : F),
    1 ≤ k → k ≤ D.card → D.card ≤ Fintype.card F-2 →
    |(Fintype.card F:ℤ)*numS k b D - D.card.choose k +
      (-1:ℤ)^k*((k+Fintype.card F-D.card-1).choose (Fintype.card F-D.card-1):ℤ)| ≤
      (Fintype.card F:ℤ)*(k+Fintype.card F-D.card-2).choose (Fintype.card F-D.card-2)

theorem prove_claim_52 : claim_52 := by
  intro F _ _ _ p _ hp D k b hk ht hc
  let c := Fintype.card F-D.card
  obtain ⟨m,hm,hb,he⟩ := prove_claim_51 F p hp c D (by unfold c;omega)
    (by unfold c;omega) k b hk ht
  rw [show p-c=D.card by unfold c;omega,show k+c-1=k+(c-1) by unfold c;omega,
    Nat.choose_symm_add (a:=k) (b:=c-1),← hp] at he
  rw [show k+c-2=k+(c-2) by unfold c;omega,Nat.choose_symm_add] at hb
  rw [he,show k+Fintype.card F-D.card-1=k+(c-1) by unfold c;omega,
    show k+Fintype.card F-D.card-2=k+(c-2) by unfold c;omega]
  have hz : ((D.card.choose k:ℤ) - (-1:ℤ)^k*((k+(c-1)).choose (c-1):ℤ) +
      (Fintype.card F:ℤ)*(-1:ℤ)^k*m - D.card.choose k +
      (-1:ℤ)^k*((k+(c-1)).choose (c-1):ℤ)) = (Fintype.card F:ℤ)*(-1:ℤ)^k*m := by ring
  change |(_ : ℤ) - D.card.choose k + (-1:ℤ)^k*((k+(c-1)).choose (c-1):ℤ)| ≤
    (Fintype.card F:ℤ)*(k+(c-2)).choose (c-2)
  rw [hz,abs_mul,abs_mul,abs_neg_one_pow,mul_one,abs_of_nonneg hm,
    abs_of_nonneg (Int.natCast_nonneg _)]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

def peakS {A : Type} [LE A] (n : ℕ) (f : ℕ → A) : Prop :=
  ∃ t : ℕ, t ≤ n ∧ (∀ i, i < t → f i ≤ f (i+1)) ∧
    ∀ i, t ≤ i → i < n → f (i+1) ≤ f i

def logConcS {A : Type} [LE A] [Mul A] (n : ℕ) (f : ℕ → A) : Prop :=
  ∀ j : ℕ, j+2 ≤ n → f j * f (j+2) ≤ f (j+1) * f (j+1)

theorem peakOfDropsS (n : ℕ) (f : ℕ → ℝ)
    (h : ∀ i j, i ≤ j → j < n → f (i+1) < f i → f (j+1) ≤ f j) : peakS n f := by
  classical
  by_cases hh : ∃ i : ℕ, i < n ∧ f (i+1) < f i
  · obtain ⟨ht,hd⟩ := Nat.find_spec hh
    refine ⟨Nat.find hh,ht.le,?_,fun j hj hk => h _ j hj hk hd⟩
    exact fun i hi => le_of_not_gt fun ha => Nat.find_min hh hi ⟨hi.trans ht,ha⟩
  exact ⟨n,le_rfl,fun i hi => le_of_not_gt fun ha => hh ⟨i,hi,ha⟩,fun _ ht hn => by omega⟩

def claim_53 : Prop := ∀ (n : ℕ) (f : ℕ → ℝ), (∀ j, j ≤ n → 0 < f j) →
    ((∀ j, j+2 ≤ n → (Real.log (f j)+Real.log (f (j+2)))/2 ≤ Real.log (f (j+1))) ↔ logConcS n f) ∧
    (logConcS n f → peakS n f)

theorem prove_claim_53 : claim_53 := by
  intro n f hf
  constructor
  · unfold logConcS
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    have h0 := hf j (by omega)
    have h1 := hf (j+1) (by omega)
    have h2 := hf (j+2) hj
    rw [← Real.log_le_log_iff (mul_pos h0 h2) (mul_pos h1 h1),Real.log_mul h0.ne' h2.ne',
      Real.log_mul h1.ne' h1.ne']
    constructor <;> intro h <;> linarith
  intro hl
  apply peakOfDropsS
  intro i j hij hj hi
  suffices f (j+1) < f j from this.le
  induction j,hij using Nat.le_induction with
  | base => exact hi
  | succ j _ ih =>
    have h := ih (by omega)
    have hm := mul_lt_mul_of_pos_right h (hf (j+1+1) (by omega))
    exact lt_of_mul_lt_mul_left (hm.trans_le (hl j (by omega))) (hf (j+1) (by omega)).le

def altPartS (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  (-1:ℝ)^n*(∑ i ∈ range (n+1), (-1:ℝ)^i*f i)

theorem altStepS (f : ℕ → ℝ) (n : ℕ) : altPartS f (n+1) = f (n+1) - altPartS f n := by
  rw [altPartS,altPartS,sum_range_succ,mul_add,← mul_assoc _ ((-1:ℝ)^(n+1)),← mul_pow,
    neg_mul_neg,one_mul,one_pow,one_mul,pow_succ]
  ring

theorem altRiseS (f : ℕ → ℝ) (n : ℕ) (h0 : 0 ≤ f 0) (h : ∀ i, i < n → f i ≤ f (i+1)) :
    0 ≤ altPartS f n ∧ altPartS f n ≤ f n := by
  induction n with
  | zero => simpa [altPartS] using h0
  | succ n ih =>
    obtain ⟨ha,hb⟩ := ih (fun i hi => h i (by omega))
    rw [altStepS]
    constructor <;> linarith [h n (by omega)]

theorem altBoundS (f : ℕ → ℝ) (n : ℕ) (B : ℝ)
    (h0 : ∀ i, i ≤ n → 0 ≤ f i) (hb : ∀ i, i ≤ n → f i ≤ B) (hm : peakS n f) :
    |∑ i ∈ range (n+1), (-1:ℝ)^i*f i| ≤ B := by
  obtain ⟨m,h,hup,hdn⟩ := hm
  have ht : f n - B ≤ altPartS f n ∧ altPartS f n ≤ B := by
    induction n,h using Nat.le_induction with
    | base =>
      obtain ⟨ha,hb'⟩ := altRiseS f m (h0 _ (by omega)) hup
      constructor <;> linarith [hb m le_rfl]
    | succ j hj ih =>
      obtain ⟨ha,hb'⟩ := ih (fun i hi => h0 i (by omega)) (fun i hi => hb i (by omega))
        (fun i hi ht => hdn i hi (by omega))
      rw [altStepS]
      constructor <;> linarith [hdn j hj (Nat.lt_succ_self _)]
  have hx : |altPartS f n| ≤ B := abs_le.mpr ⟨by linarith [h0 n le_rfl],ht.2⟩
  simpa only [altPartS,abs_mul,abs_neg_one_pow,one_mul] using hx

def claim_54 : Prop := ∀ (k : ℕ) (a : ℕ → ℝ), (∀ i, i ≤ k → 0 < a i) → peakS k a →
    ∑ i ∈ range (k+1), (-1:ℝ)^i*a i ≤ (range (k+1)).sup' nonempty_range_add_one a

theorem prove_claim_54 : claim_54 := by
  intro k a ha hm
  exact (le_abs_self _).trans (altBoundS a k _ (fun i hi => (ha i hi).le)
    (fun i hi => Finset.le_sup' a (mem_range.mpr (Nat.lt_succ_of_le hi))) hm)

theorem binCrossS (a i j : ℕ) (h : i ≤ j) :
    a.choose i * a.choose (j+1) ≤ a.choose (i+1)*a.choose j := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (i+1)*(j+1) by positivity)
  calc
    _ = a.choose i * (a.choose (j+1)*(j+1)) * (i+1) := by ring
    _ = a.choose i * a.choose j * ((a-j)*(i+1)) := by rw [Nat.choose_succ_right_eq];ring
    _ ≤ a.choose i * a.choose j * ((a-i)*(j+1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
    _ = a.choose (i+1)*a.choose j*((i+1)*(j+1)) := by
      rw [show a.choose (i+1)*a.choose j*((i+1)*(j+1)) =
        a.choose (i+1)*(i+1)*a.choose j*(j+1) by ring,Nat.choose_succ_right_eq]
      ring

def backS (k t j : ℕ) := (k-j+t).choose t

theorem backStepS (k t i : ℕ) (hi : i < k) :
    backS k t i*(k-i) = backS k t (i+1)*(k-i+t) := by
  have h := Nat.choose_mul_succ_eq (k-(i+1)+t) t
  rw [show k-(i+1)+t+1=k-i+t by omega,Nat.add_sub_cancel] at h
  exact h.symm

theorem backCrossS (k t i j : ℕ) (h : i ≤ j) (hj : j < k) :
    backS k t i * backS k t (j+1) ≤ backS k t (i+1)*backS k t j := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (k-i)*(k-j) from Nat.mul_pos (by omega) (by omega))
  calc
    _ = backS k t i*(k-i)*backS k t (j+1)*(k-j) := by ring
    _ = backS k t (i+1)*backS k t (j+1)*((k-i+t)*(k-j)) := by rw [backStepS _ _ i (by omega)];ring
    _ ≤ backS k t (i+1)*backS k t (j+1)*((k-i)*(k-j+t)) := by
      apply Nat.mul_le_mul_left
      rw [add_mul,mul_add,mul_comm t]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    _ = backS k t (i+1)*backS k t j*((k-i)*(k-j)) := by
      rw [show backS k t (i+1)*backS k t j*((k-i)*(k-j)) =
        backS k t j*(k-j)*backS k t (i+1)*(k-i) by ring,backStepS k t j hj]
      ring

theorem backStrideS (k t i j p : ℕ) (h : i ≤ j) (hj : j+p ≤ k) :
    backS k t i * backS k t (j+p) ≤ backS k t (i+p)*backS k t j := by
  induction p with
  | zero => simp
  | succ p ih =>
    have he := ih (by omega)
    have hh := backCrossS k t (i+p) (j+p) (by omega) (by omega)
    have hz : 0 < backS k t (j+p) := Nat.choose_pos (by omega)
    apply Nat.le_of_mul_le_mul_right _ hz
    calc
      _ = backS k t i*backS k t (j+p)*backS k t (j+p+1) := by
        rw [← add_assoc j];ring
      _ ≤ backS k t (i+p)*backS k t j*backS k t (j+p+1) := Nat.mul_le_mul_right _ he
      _ = backS k t (i+p)*backS k t (j+p+1)*backS k t j := by ring
      _ ≤ backS k t (i+p+1)*backS k t (j+p)*backS k t j := Nat.mul_le_mul_right _ hh
      _ = _ := by rw [← add_assoc i];ring

def termS (a p k t j : ℕ) := backS k t j * a.choose (j/p)

def maxS (q p c k : ℕ) : ℕ :=
  (range (k+1)).sup (termS (q/p-1) p k (c-2))

theorem classPeakS (a p k t r n : ℕ) (hn : r+p*n ≤ k) :
    peakS n (fun i => (↑(backS k t (r+p*i) * a.choose i) : ℝ)) := by
  refine peakOfDropsS _ _ ?_
  intro i j hij hj hi
  have ha := Nat.mul_le_mul_left p (show j+1 ≤ n from hj)
  rw [Nat.mul_succ] at ha
  have hh := backStrideS k t (r+p*i) (r+p*j) p (Nat.add_le_add_left (Nat.mul_le_mul_left _ hij) _) (by omega)
  have h := Nat.mul_le_mul hh (binCrossS a i j hij)
  have ht : (backS k t (r+p*i)*a.choose i)*(backS k t (r+p*(j+1))*a.choose (j+1)) ≤
      (backS k t (r+p*(i+1))*a.choose (i+1))*(backS k t (r+p*j)*a.choose j) := by
    rw [Nat.mul_succ,Nat.mul_succ,← add_assoc,← add_assoc]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using h
  have hi' : backS k t (r+p*(i+1))*a.choose (i+1) < backS k t (r+p*i)*a.choose i := by exact_mod_cast hi
  have hp := lt_of_le_of_lt (Nat.zero_le _) hi'
  have he := ht.trans (Nat.mul_le_mul_right _ hi'.le)
  exact_mod_cast Nat.le_of_mul_le_mul_left he hp

def claim_55 : Prop := ∀ (F : Type) [Field F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ c k : ℕ, 2 ≤ c → c ≤ Fintype.card F → 1 ≤ k → 2*k ≤ Fintype.card F-c →
    logConcS k (backS k (c-2))

theorem prove_claim_55 : claim_55 := by
  intro F _ _ p _ c k hc _ _ _ j hj
  exact backCrossS k (c-2) j (j+1) (by omega) (by omega)

def proofStep3922_56 : Prop := ∀ (F : Type) [Field F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ c k : ℕ, 2 ≤ c → c ≤ Fintype.card F → 1 ≤ k → 2*k ≤ Fintype.card F-c →
    logConcS k (fun j => (Fintype.card F/p-1).choose (j/p))

theorem refute_proofStep3922_56 : ¬ proofStep3922_56 := by
  classical
  intro h
  let F := GaloisField 2 4
  let : Fintype F := Fintype.ofFinite _
  have hq : Fintype.card F = 16 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 4 (by decide)
  have hh := h F 2 3 4 (by decide) (by rw [hq];decide) (by decide) (by rw [hq];decide)
  rw [hq] at hh
  exact absurd (hh 0 (by decide)) (by decide)

def proofStep3922_57 : Prop := ∀ (F : Type) [Field F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ c k : ℕ, 2 ≤ c → c ≤ Fintype.card F → 1 ≤ k → 2*k ≤ Fintype.card F-c →
    logConcS k (termS (Fintype.card F/p-1) p k (c-2))

theorem refute_proofStep3922_57 : ¬ proofStep3922_57 := by
  classical
  intro h
  let F := GaloisField 2 4
  let : Fintype F := Fintype.ofFinite _
  have hq : Fintype.card F = 16 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 4 (by decide)
  have hh := h F 2 3 4 (by decide) (by rw [hq];decide) (by decide) (by rw [hq];decide)
  rw [hq] at hh
  exact absurd (hh 0 (by decide)) (by decide)

def proofStep3922_58 : Prop := ∀ (F : Type) [Field F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ c k : ℕ, 2 ≤ c → c ≤ Fintype.card F → 1 ≤ k → 2*k ≤ Fintype.card F-c →
    peakS k (termS (Fintype.card F/p-1) p k (c-2))

theorem refute_proofStep3922_58 : ¬ proofStep3922_58 := by
  classical
  intro h
  let F := GaloisField 2 4
  let : Fintype F := Fintype.ofFinite _
  have hq : Fintype.card F = 16 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 4 (by decide)
  have hh := h F 2 3 4 (by decide) (by rw [hq];decide) (by decide) (by rw [hq];decide)
  rw [hq] at hh
  obtain ⟨m,hm,hup,hdn⟩ := hh
  by_cases h' : 0 < m
  · exact absurd (hup 0 h') (by decide)
  exact absurd (hdn 1 (by omega) (by decide)) (by decide)

def groupLenS (k p r : ℕ) := k/p + if r ≤ k%p then 1 else 0

def groupSumS (a p k t r : ℕ) : ℤ :=
  ∑ i ∈ range (groupLenS k p r), (-1:ℤ)^i * (termS a p k t (r+p*i):ℤ)

theorem groupMemS {p r : ℕ} (hr : r < p) (i k : ℕ) :
    i < groupLenS k p r ↔ r+p*i ≤ k := by
  have h := Nat.mod_add_div k p
  have hp := Nat.mod_lt k (show 0 < p by omega)
  unfold groupLenS
  rcases lt_trichotomy i (k/p) with hj | hj | hj
  · have he := Nat.mul_le_mul_left p (show i+1 ≤ k/p from hj)
    rw [Nat.mul_succ] at he
    omega
  · rw [hj]
    split <;> omega
  have he := Nat.mul_le_mul_left p (show k/p+1 ≤ i from hj)
  rw [Nat.mul_succ] at he
  split <;> omega

theorem groupsS (a p k t : ℕ) (hp : 0 < p) :
    iterRS a p (t+1) k = -(∑ j ∈ range (k+1), (-1:ℤ)^(j/p)*(termS a p k t j:ℤ)) ∧
    iterRS a p (t+1) k = -(∑ r ∈ range p, groupSumS a p k t r) := by
  have he : iterRS a p (t+1) k = -(∑ j ∈ range (k+1), (-1:ℤ)^(j/p)*(termS a p k t j:ℤ)) := by
    rw [iterClosedS]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [termS,backS,show k+t-j=k-j+t by omega,Nat.cast_mul,mul_assoc]
  refine ⟨he,?_⟩
  rw [he,← sum_fiberwise_of_maps_to (s := range (k+1)) (t := range p)
    (g := fun i => i%p) (fun i _ => mem_range.mpr (Nat.mod_lt i hp))]
  congr 1
  refine sum_congr rfl fun r hr => ?_
  have h := mem_range.mp hr
  rw [divideBlocksS h,← sum_filter,groupSumS]
  have hf : (range (k/p+1)).filter (fun i => r+p*i ≤ k) = range (groupLenS k p r) := by
    ext i
    rw [mem_filter,mem_range,mem_range,← groupMemS h]
    unfold groupLenS
    split <;> omega
  rw [hf]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt h,zero_add]

def claim_59 : Prop := ∀ (F : Type) [Field F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ c k : ℕ, 1 < c →
    rcS (Fintype.card F) p c k =
      -(∑ j ∈ range (k+1), (-1:ℤ)^(j/p)*(termS (Fintype.card F/p-1) p k (c-2) j:ℤ)) ∧
    rcS (Fintype.card F) p c k =
      -(∑ r ∈ range p, groupSumS (Fintype.card F/p-1) p k (c-2) r)

theorem prove_claim_59 : claim_59 := by
  intro F _ _ p _ c k hc
  rw [rcS, show c-1=c-2+1 by omega]
  exact groupsS _ _ _ _ (fieldFactsS F p).1.pos

theorem groupBoundS (a p k t r : ℕ) (hr : r < p) :
    |groupSumS a p k t r| ≤ (↑((range (k+1)).sup (termS a p k t) : ℕ):ℤ) := by
  have hp : 0 < p := by omega
  have he (i : ℕ) : termS a p k t (r+p*i) = backS k t (r+p*i)*a.choose i := by
    rw [termS,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hr,zero_add]
  rw [groupSumS]
  cases hn : groupLenS k p r with
  | zero => simp
  | succ n =>
    have hh := classPeakS a p k t r n ((groupMemS hr n k).mp (by omega))
    let f := fun i => (↑(backS k t (r+p*i)*a.choose i) : ℝ)
    have hb : ∀ i, i ≤ n → f i ≤ (↑((range (k+1)).sup (termS a p k t) : ℕ):ℝ) := by
      intro i hi
      have hi' := (groupMemS hr i k).mp (by omega)
      have h := Finset.le_sup (f:=termS a p k t) (mem_range.mpr (Nat.lt_succ_of_le hi'))
      rw [he] at h
      unfold f
      exact_mod_cast h
    have ht := altBoundS f n _ (fun i _ => by unfold f;positivity) hb hh
    simp_rw [he]
    unfold f at ht
    exact_mod_cast ht

theorem rcAbsS (q p c k : ℕ) (hp : 0 < p) (hc : 1 < c) :
    |rcS q p c k| ≤ (p:ℤ)*maxS q p c k := by
  rw [rcS,show c-1=c-2+1 by omega,(groupsS _ _ _ _ hp).2,abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _r ∈ range p, (maxS q p c k:ℤ) := sum_le_sum fun r hr => groupBoundS _ _ _ _ _ (mem_range.mp hr)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

def claim_60 : Prop := ∀ (F : Type) [Field F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ c k : ℕ, 1 < c → rcS (Fintype.card F) p c k ≤ (p:ℤ)*maxS (Fintype.card F) p c k

theorem prove_claim_60 : claim_60 := by
  intro F _ _ p _ c k hc
  exact (le_abs_self _).trans (rcAbsS _ _ _ _ (fieldFactsS F p).1.pos hc)

def claim_61 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    p < Fintype.card F → ∀ (l : List F) (k : ℕ) (b : F), cleanS (nzS F) l →
    1 ≤ l.length → 1 ≤ k → k ≤ Fintype.card F-(l.length+1) → apartS p b l →
    |(Fintype.card F:ℤ)*numS k b (delS (nzS F) l) - (Fintype.card F-(l.length+1)).choose k| ≤
      (p:ℤ)*maxS (Fintype.card F) p (l.length+1) k

theorem prove_claim_61 : claim_61 := by
  intro F _ _ _ p _ _ l k b hc hl _ hk ha
  have h := delCardS hc
  rw [(qSizeS F).2.1] at h
  have he := rcAbsS (Fintype.card F) p (l.length+1) k (fieldFactsS F p).1.pos (by omega)
  rw [rcS,Nat.add_sub_cancel,← errNoSpanS p hc k b (apartAvoidsS p ha) (by omega),
    errS,abs_mul,abs_neg_one_pow,one_mul,show (delS (nzS F) l).card=Fintype.card F-(l.length+1) by omega] at he
  exact he

def claim_62 : Prop := rcS 128 2 4 5 = -6840

theorem prove_claim_62 : claim_62 := by
  unfold claim_62 rcS
  rw [show 4-1=2+1 by decide,iterClosedS]
  decide +kernel

def claim_63 : Prop := ∀ (F : Type) [Field F] [Fintype F] [CharP F 2],
    Fintype.card F = 128 → ∀ w : F, IsPrimitiveRoot w 127 → apartS 2 1 [w,w^2,w^3]

theorem prove_claim_63 : claim_63 := by
  intro F _ _ _ _ w hw
  let _ := ZMod.algebra F 2
  let E := IntermediateField.adjoin (ZMod 2) ({w} : Set F)
  have he : w ∈ E := IntermediateField.mem_adjoin_simple_self _ _
  let f : Fin 127 → E := fun i => ⟨w^i.val,pow_mem he i.val⟩
  have hf : Function.Injective f := by
    intro i j hij
    exact Fin.ext (hw.pow_inj i.isLt j.isLt (congrArg Subtype.val hij))
  have hm := Nat.card_le_card_of_injective f hf
  have hx : IsIntegral (ZMod 2) w := Algebra.IsIntegral.isIntegral _
  rw [Nat.card_fin,Module.natCard_eq_pow_finrank (K:=ZMod 2),Nat.card_zmod,
    show Module.finrank (ZMod 2) E = (minpoly (ZMod 2) w).natDegree from
      IntermediateField.adjoin.finrank hx] at hm
  have h4 : 4 ≤ (minpoly (ZMod 2) w).natDegree := by
    by_contra! ht
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show (minpoly (ZMod 2) w).natDegree ≤ 3 by omega)
    omega
  have hi := (linearIndependent_pow (K:=ZMod 2) w).comp _ (Fin.castLE_injective h4)
  change LinearIndependent (ZMod 2) (fun i : Fin 4 => w^i.val) at hi
  change LinearIndependent (ZMod 2) (List.get [1,w,w^2,w^3] : Fin 4 → F)
  rw [show (List.get [1,w,w^2,w^3] : Fin 4 → F) = (fun i : Fin 4 => w^i.val) by
    funext i; fin_cases i <;> simp]
  exact hi

def claim_64 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] [CharP F 2],
    Fintype.card F = 128 → ∀ w : F, IsPrimitiveRoot w 127 →
    numS 5 1 (delS (nzS F) [w,w^2,w^3]) = 1759038

theorem prove_claim_64 : claim_64 := by
  intro F _ _ _ _ hq w hw
  have ha := prove_claim_63 F hq w hw
  have hc : cleanS (nzS F) [w,w^2,w^3] := by
    have hz := hw.ne_zero (by decide)
    refine ⟨?_,?_⟩
    · let _ := ZMod.algebra F 2
      change LinearIndependent (ZMod 2) (List.get [1,w,w^2,w^3]) at ha
      exact (List.nodup_cons.mp (List.nodup_iff_injective_get.mpr ha.injective)).2
    simp [nzS,fullS,hz]
  have hn := prove_independentS F 2 _ 5 1 hc (by simp) (by decide) (by simp [hq]) ha
  have hr : rcS 128 2 4 5 = -6840 := prove_claim_62
  rw [hq,show ([w,w^2,w^3] : List F).length+1=4 by rfl,hr,
    show ((128:ℕ)-4).choose 5=225150024 by decide +kernel] at hn
  norm_num at hn
  omega

def claim_65 : Prop := |(↑(((128:ℕ)-4).choose 5):ℚ)/128 - 1758985| < 1/2

theorem prove_claim_65 : claim_65 := by
  unfold claim_65
  rw [show ((128:ℕ)-4).choose 5=225150024 by decide +kernel]
  norm_num

open Polynomial

def evalRS (D : Finset F) (f : F[X]) : ↥D → F := fun x => f.eval x.val

def extRS (D : Finset F) (u : ↥D → F) (x : F) : F :=
  if h : x ∈ D then u ⟨x,h⟩ else 0

noncomputable def polyRS (D : Finset F) (u : ↥D → F) : F[X] :=
  Lagrange.interpolate D id (extRS D u)

def inRS (D : Finset F) (k : ℕ) (u : ↥D → F) : Prop :=
  ∃ v : F[X], v.degree < (k : WithBot ℕ) ∧ evalRS D v = u

omit [Fintype F] in
theorem extEvalRS {D : Finset F} (f : F[X]) {x : F} (hx : x ∈ D) :
    extRS D (evalRS D f) x = f.eval x := by simp [extRS,evalRS,hx]

omit [Fintype F] in
theorem degRS (D : Finset F) (u : ↥D → F) : (polyRS D u).degree < (D.card : WithBot ℕ) :=
  Lagrange.degree_interpolate_lt _ (Set.injOn_id _)

omit [Fintype F] in
theorem evalPolyRS (D : Finset F) (u : ↥D → F) : evalRS D (polyRS D u) = u := by
  funext x
  have he := Lagrange.eval_interpolate_at_node (extRS D u) (Set.injOn_id _) x.property
  simpa [evalRS,polyRS,extRS,x.property] using he

omit [Fintype F] in
theorem polyEvalRS {D : Finset F} {f : F[X]} (hf : f.degree < (D.card : WithBot ℕ)) :
    polyRS D (evalRS D f) = f := by
  symm
  exact Lagrange.eq_interpolate_of_eval_eq _ (Set.injOn_id _) hf fun _ hx => (extEvalRS _ hx).symm

def claim_66 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ (D : Finset F), 0 < D.card → ∀ u : ↥D → F,
    ∃! f : F[X], f.degree < (D.card : WithBot ℕ) ∧ evalRS D f = u

theorem prove_claim_66 : claim_66 := by
  intro F _ _ _ D _ u
  refine ⟨polyRS D u,⟨degRS D u,evalPolyRS D u⟩,?_⟩
  rintro f ⟨hf,rfl⟩
  exact (polyEvalRS hf).symm

def claim_67 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ (D : Finset F), 0 < D.card → ∀ u : ↥D → F,
    polyRS D u = ∑ x ∈ D, C (extRS D u x / ∏ y ∈ D.erase x, (x-y)) *
      (∏ y ∈ D.erase x, (X - C y))

theorem prove_claim_67 : claim_67 := by
  intro F _ _ _ D _ u
  exact Lagrange.interpolate_eq_sum (s:=D) (v:=id) (extRS D u)

def claim_68 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ (D : Finset F) (k : ℕ), 1 ≤ k → k ≤ D.card → ∀ u : ↥D → F,
    inRS D k u ↔ (polyRS D u).degree < (k : WithBot ℕ)

theorem prove_claim_68 : claim_68 := by
  intro F _ _ _ D k _ hk u
  constructor
  · rintro ⟨f,hf,rfl⟩
    rwa [polyEvalRS (hf.trans_le (by exact_mod_cast hk))]
  exact fun h => ⟨_,h,evalPolyRS _ _⟩

def hamRS (D : Finset F) (u v : ↥D → F) : ℕ :=
  (D.filter (fun x => extRS D u x ≠ extRS D v x)).card

def zerosRS (D : Finset F) (f : F[X]) : Finset F := D.filter fun x => f.eval x = 0

noncomputable def distRS (D : Finset F) (k : ℕ) (u : ↥D → F) : ℕ :=
  sInf {m : ℕ | ∃ v : ↥D → F, inRS D k v ∧ hamRS D u v = m}

def deepRS (D : Finset F) (k : ℕ) (u : ↥D → F) : Prop := distRS D k u = D.card-k

omit [Fintype F] in
theorem nearestRS (D : Finset F) (k : ℕ) (u : ↥D → F) :
    ∃ v : F[X], v.degree < (k : WithBot ℕ) ∧ hamRS D u (evalRS D v) = distRS D k u := by
  have h : {m : ℕ | ∃ v : ↥D → F, inRS D k v ∧ hamRS D u v = m}.Nonempty :=
    ⟨_,_,⟨0,by simp,rfl⟩,rfl⟩
  obtain ⟨_,⟨v,hv,rfl⟩,he⟩ := Nat.sInf_mem h
  exact ⟨v,hv,he⟩

omit [Fintype F] in
theorem distLeRS (D : Finset F) (u : ↥D → F) {k : ℕ} {v : F[X]} (hv : v.degree < (k : WithBot ℕ)) :
    distRS D k u ≤ hamRS D u (evalRS D v) :=
  Nat.sInf_le (s:={m : ℕ | ∃ w : ↥D → F, inRS D k w ∧ hamRS D u w = m}) ⟨_,⟨_,hv,rfl⟩,rfl⟩

omit [Fintype F] in
theorem zerosLeRS (D : Finset F) {f : F[X]} (hf : f ≠ 0) :
    (zerosRS D f).card ≤ f.natDegree := by
  apply card_le_degree_of_subset_roots
  intro x hx
  exact (mem_roots hf).mpr ((mem_filter.mp (Finset.mem_val.mp hx)).2)

omit [Fintype F] in
theorem eqHamRS (D : Finset F) (f v : F[X]) :
    hamRS D (evalRS D f) (evalRS D v) + (zerosRS D (f-v)).card = D.card := by
  let P := fun x => (f-v).eval x = 0
  have h : D.filter (fun x => extRS D (evalRS D f) x ≠ extRS D (evalRS D v) x) =
      D.filter (fun x => ¬ P x) := by
    refine filter_congr fun x hx => ?_
    simp [P,extEvalRS _ hx,eval_sub,sub_eq_zero]
  rw [hamRS,h,add_comm]
  exact card_filter_add_card_filter_not P

def claim_69 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ (D : Finset F) (k : ℕ), 1 ≤ k → k ≤ D.card → ∀ f : F[X],
    f ≠ 0 → f.degree < (k : WithBot ℕ) → (zerosRS (fullS F) f).card ≤ k-1

theorem prove_claim_69 : claim_69 := by
  intro F _ _ _ D k _ _ f hf hk
  have := (natDegree_lt_iff_degree_lt hf).mpr hk
  exact (zerosLeRS _ hf).trans (by omega)

def claim_70 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ (D : Finset F) (k : ℕ), 1 ≤ k → k ≤ D.card → ∀ (u : ↥D → F) (v : F[X]),
    v.degree < (k : WithBot ℕ) →
    hamRS D u (evalRS D v) = D.card - (zerosRS D (polyRS D u - v)).card

theorem prove_claim_70 : claim_70 := by
  intro F _ _ _ D k _ _ u v _
  have h := eqHamRS D (polyRS D u) v
  rw [evalPolyRS] at h
  omega

omit [Fintype F] in
theorem minLowerRS (D : Finset F) (k : ℕ) {u v : ↥D → F}
    (hu : inRS D k u) (hv : inRS D k v) (hne : u ≠ v) :
    D.card-k+1 ≤ hamRS D u v := by
  obtain ⟨f,hf,rfl⟩ := hu
  obtain ⟨g,hg,rfl⟩ := hv
  have h : f-g ≠ 0 := sub_ne_zero.mpr (fun h => hne (congrArg _ h))
  have hd := (natDegree_lt_iff_degree_lt h).mpr ((degree_sub_le f g).trans_lt (max_lt hf hg))
  have hz := zerosLeRS D h
  have hh := eqHamRS D f g
  have ht := card_filter_le D (fun x => (f-g).eval x = 0)
  unfold zerosRS at hz hh
  by_cases hk : k ≤ D.card
  · omega
  have hpos : hamRS D (evalRS D f) (evalRS D g) ≠ 0 := by
    intro h0
    have he := card_eq_zero.mp h0
    apply hne
    funext x
    by_contra hne'
    have hm : x.val ∈ D.filter (fun a => extRS D (evalRS D f) a ≠ extRS D (evalRS D g) a) :=
      mem_filter.mpr ⟨x.property,by rw [extEvalRS f x.property,extEvalRS g x.property];exact hne'⟩
    rw [he] at hm
    exact notMem_empty _ hm
  omega

omit [Fintype F] in
theorem nodalZerosRS {D T : Finset F} (h : T ⊆ D) :
    T ⊆ zerosRS D (Lagrange.nodal T id) := by
  intro x hx
  exact mem_filter.mpr ⟨h hx,Lagrange.eval_nodal_at_node (v:=id) hx⟩

def claim_71 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ (D : Finset F) (k : ℕ), 1 ≤ k → k ≤ D.card →
    IsLeast {d : ℕ | ∃ u v : ↥D → F, inRS D k u ∧ inRS D k v ∧ u ≠ v ∧ hamRS D u v = d}
      (D.card-k+1)

theorem prove_claim_71 : claim_71 := by
  intro F _ _ _ D k hk hn
  constructor
  · obtain ⟨T,hT,hc⟩ := exists_subset_card_eq (show k-1 ≤ D.card by omega)
    let f := Lagrange.nodal T id
    have hf : f.degree < (k:WithBot ℕ) := by
      rw [show f.degree = (T.card:WithBot ℕ) from Lagrange.degree_nodal]
      exact_mod_cast (show T.card < k by omega)
    have hz := card_le_card (nodalZerosRS hT)
    have hu := zerosLeRS D (show f ≠ 0 from Lagrange.nodal_ne_zero)
    have hd : f.natDegree = T.card := Lagrange.natDegree_nodal
    have hm := eqHamRS D f 0
    rw [sub_zero] at hm
    have he : hamRS D (evalRS D f) (evalRS D 0) = D.card-k+1 := by
      change T.card ≤ (zerosRS D f).card at hz
      omega
    refine ⟨_,_,⟨f,hf,rfl⟩,⟨0,by simp,rfl⟩,?_,he⟩
    intro h
    rw [h] at he
    simp [hamRS] at he
  rintro d ⟨u,v,hu,hv,hne,rfl⟩
  exact minLowerRS D k hu hv hne

def claim_72 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ (D : Finset F) (k : ℕ), 1 ≤ k → k ≤ D.card → ∀ u : ↥D → F,
    (polyRS D u).degree < (k:WithBot ℕ) → inRS D k u ∧ distRS D k u = 0

theorem prove_claim_72 : claim_72 := by
  intro F _ _ _ D k _ _ u hu
  have h := distLeRS D u hu
  rw [evalPolyRS] at h
  exact ⟨⟨_,hu,evalPolyRS _ _⟩,by simpa [hamRS] using h⟩

def claim_73 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ (D : Finset F) (k : ℕ), 1 ≤ k → k ≤ D.card → ∀ u : ↥D → F,
    ∃ m : ℕ, IsGreatest {j : ℕ | ∃ v : F[X], v.degree < (k : WithBot ℕ) ∧
      (zerosRS D (polyRS D u - v)).card = j} m ∧ distRS D k u = D.card-m

theorem prove_claim_73 : claim_73 := by
  intro F _ _ _ D k _ _ u
  obtain ⟨v,hv,hmin⟩ := nearestRS D k u
  have he := eqHamRS D (polyRS D u) v
  rw [evalPolyRS,hmin] at he
  refine ⟨_,⟨⟨v,hv,rfl⟩,?_⟩,by omega⟩
  rintro j ⟨f,hf,rfl⟩
  have h := eqHamRS D (polyRS D u) f
  rw [evalPolyRS] at h
  have := distLeRS D u hf
  omega

omit [Fintype F] [DecidableEq F] in
theorem subDegreeRS {k d : ℕ} {f v : F[X]} (hd : f.degree = (d:WithBot ℕ))
    (hk : k ≤ d) (hv : v.degree < (k:WithBot ℕ)) :
    (f-v).degree = (d:WithBot ℕ) ∧ f-v ≠ 0 ∧ (f-v).natDegree = d := by
  have h : v.degree < f.degree := hd.symm ▸ (hv.trans_le (by exact_mod_cast hk))
  have he := (degree_sub_eq_left_of_degree_lt h).trans hd
  have hz : f-v ≠ 0 := by intro hz; simp [hz] at he
  refine ⟨he,hz,?_⟩
  rw [degree_eq_natDegree hz] at he
  exact_mod_cast he

def claim_74 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ (D : Finset F) (k d : ℕ) (u : ↥D → F), 1 ≤ k → k ≤ d → d < D.card →
    (polyRS D u).degree = (d:WithBot ℕ) → ∀ v : F[X], v.degree < (k:WithBot ℕ) →
    (polyRS D u - v).degree = (d:WithBot ℕ) ∧ (zerosRS D (polyRS D u - v)).card ≤ d

theorem prove_claim_74 : claim_74 := by
  intro F _ _ _ D k d u _ hk _ hd v hv
  obtain ⟨he,hz,hn⟩ := subDegreeRS hd hk hv
  exact ⟨he,(zerosLeRS D hz).trans hn.le⟩

omit [Fintype F] in
theorem remRS {D T : Finset F} (ht : T ⊆ D) (f : F[X]) :
    ∃ h v : F[X], f = Lagrange.nodal T id * h + v ∧ v.degree < (T.card:WithBot ℕ) ∧
      T ⊆ zerosRS D (f-v) := by
  let g := Lagrange.nodal T id
  have hm : g.Monic := Lagrange.nodal_monic
  refine ⟨f /ₘ g,f %ₘ g,?_,?_,?_⟩
  · exact ((add_comm _ _).trans (modByMonic_add_div f g)).symm
  · exact (degree_modByMonic_lt f hm).trans_eq Lagrange.degree_nodal
  rw [modByMonic_eq_sub_mul_div,sub_sub_cancel]
  intro x hx
  have hz : g.eval x = 0 := Lagrange.eval_nodal_at_node (v:=id) hx
  exact mem_filter.mpr ⟨ht hx,by rw [eval_mul,hz,zero_mul]⟩

def claim_75 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ (D T : Finset F) (k : ℕ) (u : ↥D → F), 1 ≤ k → T ⊆ D → T.card = k →
    ∃ h v : F[X], polyRS D u = (∏ x ∈ T, (X - C x))*h + v ∧ v.degree < (k:WithBot ℕ) ∧
      k ≤ (zerosRS D (polyRS D u - v)).card

theorem prove_claim_75 : claim_75 := by
  rintro F _ _ _ D T k u _ ht rfl
  obtain ⟨h,v,he,hv,hz⟩ := remRS ht (polyRS D u)
  exact ⟨h,v,he,hv,card_le_card hz⟩

omit [Fintype F] in
theorem lowerRS {D : Finset F} {k d : ℕ} {u : ↥D → F}
    (hk : k ≤ d) (hd : (polyRS D u).degree = (d:WithBot ℕ)) :
    D.card-d ≤ distRS D k u := by
  obtain ⟨v,hv,hmin⟩ := nearestRS D k u
  obtain ⟨_,hz,hn⟩ := subDegreeRS hd hk hv
  have h := zerosLeRS D hz
  have he := eqHamRS D (polyRS D u) v
  rw [evalPolyRS,hmin] at he
  omega

omit [Fintype F] in
theorem upperRS {D : Finset F} {k : ℕ} (hk : k ≤ D.card) (u : ↥D → F) :
    distRS D k u ≤ D.card-k := by
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq hk
  obtain ⟨_,v,_,hv,hz⟩ := remRS ht (polyRS D u)
  rw [hc] at hv
  have he := eqHamRS D (polyRS D u) v
  rw [evalPolyRS] at he
  have h := card_le_card hz
  exact (distLeRS D u hv).trans (by omega)

def claim_76 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ (D : Finset F) (k d : ℕ) (u : ↥D → F), 1 ≤ k → k ≤ d → d < D.card →
    (polyRS D u).degree = (d:WithBot ℕ) →
    D.card-k ≥ distRS D k u ∧ distRS D k u ≥ D.card-d

theorem prove_claim_76 : claim_76 := by
  intro F _ _ _ D k d u _ hk hn hd
  exact ⟨upperRS (hk.trans hn.le) _,lowerRS hk hd⟩

def claim_77 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ (D : Finset F) (k : ℕ) (u : ↥D → F), 1 ≤ k → k ≤ D.card →
    (polyRS D u).degree = (k:WithBot ℕ) → deepRS D k u

theorem prove_claim_77 : claim_77 := by
  intro F _ _ _ D k u _ hk hd
  exact le_antisymm (upperRS hk u) (lowerRS le_rfl hd)

noncomputable def smallRS (D : Finset F) (k : ℕ) : Finset (↥D → F) :=
  univ.filter fun u => (polyRS D u).degree < (k:WithBot ℕ)

theorem countSmallRS {D : Finset F} {k : ℕ} (hk : k ≤ D.card) :
    (smallRS D k).card = (Fintype.card F)^k := by
  let e : ↥(smallRS D k) ≃ ↥(degreeLT F k) := {
    toFun := fun u => ⟨polyRS D u.val, mem_degreeLT.mpr (mem_filter.mp u.property).2⟩
    invFun := fun v => ⟨evalRS D v.val,mem_filter.mpr ⟨mem_univ _,by
      have hv := mem_degreeLT.mp v.property
      rwa [polyEvalRS (hv.trans_le (by exact_mod_cast hk))]⟩⟩
    left_inv := fun u => Subtype.ext (evalPolyRS _ _)
    right_inv := fun v => Subtype.ext (polyEvalRS ((mem_degreeLT.mp v.property).trans_le
      (by exact_mod_cast hk))) }
  have h := Nat.card_congr (e.trans (degreeLTEquiv F k).toEquiv)
  rwa [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card,Fintype.card_coe,Nat.card_eq_fintype_card] at h

theorem degWindowRS (d : WithBot ℕ) (k : ℕ) :
    (d < ((k+1:ℕ):WithBot ℕ) ∧ ¬ d < (k:WithBot ℕ)) ↔ d = (k:WithBot ℕ) := by
  induction d with
  | bot => simp
  | coe d => simp only [Nat.cast_withBot,WithBot.coe_lt_coe,WithBot.coe_eq_coe];omega

def claim_78 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ (D : Finset F) (k : ℕ), 1 ≤ k → k < D.card →
    Nat.card {u : ↥D → F // (polyRS D u).degree = (k:WithBot ℕ) ∧ deepRS D k u} =
      (Fintype.card F-1)*(Fintype.card F)^k

theorem prove_claim_78 : claim_78 := by
  classical
  intro F _ _ _ D k hk hn
  let S := smallRS D (k+1) \ smallRS D k
  have hm (u : ↥D → F) : u ∈ S ↔ (polyRS D u).degree = (k:WithBot ℕ) ∧ deepRS D k u := by
    simp only [S,mem_sdiff,smallRS,mem_filter,mem_univ,true_and,degWindowRS]
    exact ⟨fun h => ⟨h,prove_claim_77 F D k u hk hn.le h⟩,And.left⟩
  have hs : smallRS D k ⊆ smallRS D (k+1) := by
    intro u hu
    exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hu).2).trans (by exact_mod_cast k.lt_succ_self)⟩
  have h := Nat.card_congr (Equiv.subtypeEquivRight hm)
  change Nat.card ↥S = _ at h
  rw [← h,Nat.card_eq_fintype_card,Fintype.card_coe,show S=_ from rfl,card_sdiff_of_subset hs,
    countSmallRS hn,countSmallRS hn.le,pow_succ,Nat.sub_mul,one_mul,mul_comm]

omit [Fintype F] in
theorem scaledLeRS (D : Finset F) (k : ℕ) (f : F[X]) {a : F} (ha : a ≠ 0) :
    distRS D k (evalRS D (C a*f)) ≤ distRS D k (evalRS D f) := by
  obtain ⟨v,hv,h⟩ := nearestRS D k (evalRS D f)
  have he : hamRS D (evalRS D (C a*f)) (evalRS D (C a*v)) =
      hamRS D (evalRS D f) (evalRS D v) := by
    unfold hamRS
    congr 1
    refine filter_congr fun x hx => ?_
    simp only [extEvalRS _ hx,eval_mul,eval_C,ne_eq,mul_right_inj' ha]
  exact (distLeRS D _ (show (C a*v).degree < (k : WithBot ℕ) by rwa [degree_C_mul ha])).trans_eq
    (he.trans h)

omit [Fintype F] in
theorem scaledRS (D : Finset F) (k : ℕ) (f : F[X]) {a : F} (ha : a ≠ 0) :
    distRS D k (evalRS D (C a*f)) = distRS D k (evalRS D f) := by
  refine le_antisymm (scaledLeRS _ _ _ ha) ?_
  have h := scaledLeRS D k (C a*f) (inv_ne_zero ha)
  rwa [← mul_assoc,← C_mul,inv_mul_cancel₀ ha,C_1,one_mul] at h

def claim_79 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ (D : Finset F) (k d : ℕ) (u : ↥D → F), 1 ≤ k → k ≤ d → d < D.card →
    (polyRS D u).degree = (d:WithBot ℕ) →
    let g := C (polyRS D u).leadingCoeff⁻¹ * polyRS D u
    g.Monic ∧ g.degree = (d:WithBot ℕ) ∧ polyRS D (evalRS D g) = g ∧
      distRS D k (evalRS D g) = distRS D k u

theorem prove_claim_79 : claim_79 := by
  intro F _ _ _ D k d u _ _ hn hd
  have hz : polyRS D u ≠ 0 := by intro h;simp [h] at hd
  have ha := inv_ne_zero (leadingCoeff_ne_zero.mpr hz)
  have he := (degree_C_mul (p:=polyRS D u) ha).trans hd
  refine ⟨?_,he,polyEvalRS (he.trans_lt (by exact_mod_cast hn)),?_⟩
  · rw [mul_comm]
    exact monic_mul_leadingCoeff_inv hz
  rw [scaledRS D k _ ha,evalPolyRS]

omit [Fintype F] in
theorem splitRootsRS {D T : Finset F} {g : F[X]} (hm : g.Monic)
    (hd : g.degree = (T.card:WithBot ℕ)) (ht : T ⊆ zerosRS D g) :
    g = Lagrange.nodal T id := by
  have hz : (Lagrange.nodal T (id : F → F)).Monic := Lagrange.nodal_monic
  have hl := degree_sub_lt_left (hd.trans Lagrange.degree_nodal.symm) hm.ne_zero
    (hm.leadingCoeff.trans hz.leadingCoeff.symm)
  rw [hd] at hl
  apply sub_eq_zero.mp
  refine eq_of_degrees_lt_of_eval_finset_eq T hl (by simp) ?_
  intro x hx
  have he : (Lagrange.nodal T id).eval x = (0:F) := Lagrange.eval_nodal_at_node (v:=id) hx
  rw [eval_sub,(mem_filter.mp (ht hx)).2,he,eval_zero,sub_zero]

def factorsRS (D : Finset F) (k d : ℕ) (f : F[X]) : Prop :=
  ∃ v : F[X], v.degree < (k:WithBot ℕ) ∧ ∃ T : Finset F,
    T ⊆ D ∧ T.card = d ∧ f-v = ∏ x ∈ T, (X-C x)

omit [Fintype F] in
theorem ordinaryRS {D : Finset F} {k d : ℕ} {u : ↥D → F}
    (hk : k ≤ d) (hn : d < D.card)
    (hd : (polyRS D u).degree = (d:WithBot ℕ)) (hm : (polyRS D u).Monic) :
    distRS D k u = D.card-d ↔ factorsRS D k d (polyRS D u) := by
  constructor
  · intro h
    obtain ⟨v,hv,he⟩ := nearestRS D k u
    let T := zerosRS D (polyRS D u-v)
    have hcard : T.card = d := by
      have hh := eqHamRS D (polyRS D u) v
      rw [evalPolyRS,he,h] at hh
      unfold T
      omega
    have hmv := hm.sub_of_left (show v.degree < (polyRS D u).degree by
      rw [hd];exact hv.trans_le (by exact_mod_cast hk))
    refine ⟨v,hv,T,filter_subset _ _,hcard,?_⟩
    exact splitRootsRS hmv (by rw [hcard];exact (subDegreeRS hd hk hv).1) (Subset.refl _)
  rintro ⟨v,hv,T,ht,hc,he⟩
  have hh := eqHamRS D (polyRS D u) v
  rw [evalPolyRS,he] at hh
  have hz := card_le_card (nodalZerosRS ht)
  change hamRS D u (evalRS D v) + (zerosRS D (Lagrange.nodal T id)).card = D.card at hh
  exact le_antisymm ((distLeRS D u hv).trans (by omega)) (lowerRS hk hd)

def claim_80 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ (D : Finset F) (k m : ℕ) (u : ↥D → F), 1 ≤ k → k ≤ D.card → m ≤ D.card-k →
    (polyRS D u).degree = ((k+m:ℕ):WithBot ℕ) → (polyRS D u).Monic →
    (distRS D k u = D.card-(k+m) ↔ factorsRS D k (k+m) (polyRS D u))

theorem prove_claim_80 : claim_80 := by
  intro F _ _ _ D k m u _ _ _ hd hm
  have hn := degRS D u
  rw [hd] at hn
  exact ordinaryRS (by omega) (by exact_mod_cast hn) hd hm

def systemRS (D : Finset F) (k m : ℕ) (b : ℕ → F) : Prop :=
  ∃ T : Finset F, T ⊆ D ∧ T.card = k+m ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ m → T.val.esymm i = b i

omit [Fintype F] [DecidableEq F] in
theorem nodalCoeffRS (T : Finset F) {i : ℕ} (hi : i ≤ T.card) :
    (Lagrange.nodal T id).coeff (T.card-i) = (-1:F)^i*T.val.esymm i := by
  have h := T.val.prod_X_sub_C_coeff (show T.card-i ≤ T.val.card from Nat.sub_le _ _)
  rw [show T.val.card - (T.card-i)=i from Nat.sub_sub_self hi] at h
  exact h

omit [Fintype F] [DecidableEq F] in
theorem factorsIffRS {D : Finset F} {k m : ℕ} {f : F[X]} (hk : 1 ≤ k)
    (hd : f.degree = ((k+m:ℕ):WithBot ℕ)) (hm : f.Monic) (b : ℕ → F)
    (hb : ∀ i, 1 ≤ i → i ≤ m → f.coeff (k+m-i) = (-1:F)^i*b i) :
    factorsRS D k (k+m) f ↔ systemRS D k m b := by
  constructor
  · rintro ⟨v,hv,T,ht,hc,he⟩
    refine ⟨T,ht,hc,?_⟩
    intro i hi him
    have hv' := (degree_lt_iff_coeff_zero v k).mp hv (k+m-i) (by omega)
    have hh := nodalCoeffRS T (i:=i) (by omega)
    change f-v = Lagrange.nodal T id at he
    rw [← he,hc,coeff_sub,hv',sub_zero,hb i hi him] at hh
    exact mul_left_cancel₀ (by simp : (-1:F)^i ≠ 0) hh.symm
  rintro ⟨T,ht,hc,he⟩
  let g := Lagrange.nodal T id
  have hg : g.degree = ((k+m:ℕ):WithBot ℕ) := by rw [← hc];exact Lagrange.degree_nodal
  have hm' : g.Monic := Lagrange.nodal_monic
  have hl := degree_sub_lt_left (hd.trans hg.symm) hm.ne_zero (hm.leadingCoeff.trans hm'.leadingCoeff.symm)
  rw [hd] at hl
  refine ⟨f-g,?_,T,ht,hc,by rw [sub_sub_cancel];rfl⟩
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro j hj
  by_cases hh : k+m ≤ j
  · exact (degree_lt_iff_coeff_zero _ _).mp hl j hh
  have h0 : 1 ≤ k+m-j := by omega
  have h1 : k+m-j ≤ m := by omega
  have h2 := nodalCoeffRS T (i:=k+m-j) (by omega)
  have h3 := hb _ h0 h1
  rw [hc,show k+m-(k+m-j)=j by omega,he _ h0 h1] at h2
  rw [show k+m-(k+m-j)=j by omega] at h3
  rw [coeff_sub,sub_eq_zero]
  exact h3.trans h2.symm

def claim_81 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ (D : Finset F) (k m : ℕ) (f : F[X]) (b : ℕ → F),
    1 ≤ k → k ≤ D.card → m ≤ D.card-k →
    f.degree = ((k+m:ℕ):WithBot ℕ) → f.Monic →
    (∀ i, 1 ≤ i → i ≤ m → f.coeff (k+m-i) = (-1:F)^i*b i) →
    (factorsRS D k (k+m) f ↔ systemRS D k m b)

theorem prove_claim_81 : claim_81 := by
  intro F _ _ _ D k m f b hk _ _ hd hm hb
  exact factorsIffRS hk hd hm b hb

omit [Fintype F] [DecidableEq F] in
theorem esymmOneRS (T : Finset F) : T.val.esymm 1 = ∑ x ∈ T, x := by
  simp [Multiset.esymm,Multiset.powersetCard_one]

omit [Fintype F] in
theorem oneSystemRS (D : Finset F) (k : ℕ) (b : F) :
    systemRS D k 1 (fun _ => b) ↔ 0 < numS (k+1) b D := by
  rw [numS,card_pos]
  constructor
  · rintro ⟨T,ht,hc,he⟩
    exact ⟨T,memSubsetsS.mpr ⟨⟨ht,hc⟩,(esymmOneRS T).symm.trans (he 1 le_rfl le_rfl)⟩⟩
  rintro ⟨T,ht⟩
  obtain ⟨⟨ht,hc⟩,he⟩ := memSubsetsS.mp ht
  refine ⟨T,ht,hc,?_⟩
  intro i hi h
  rwa [show i=1 by omega,esymmOneRS]

omit [Fintype F] in
theorem simpleRS {D : Finset F} {k : ℕ} {u : ↥D → F}
    (hk : 1 ≤ k) (hn : k+1 < D.card)
    (hd : (polyRS D u).degree = ((k+1:ℕ):WithBot ℕ)) (hm : (polyRS D u).Monic) :
    ¬ deepRS D k u ↔ 0 < numS (k+1) (-(polyRS D u).coeff k) D := by
  have hu := upperRS (show k ≤ D.card by omega) u
  have hl := lowerRS (show k ≤ k+1 by omega) hd
  have he : ¬ deepRS D k u ↔ distRS D k u = D.card-(k+1) := by unfold deepRS;omega
  rw [he,ordinaryRS (by omega) hn hd hm,← oneSystemRS]
  apply factorsIffRS hk hd hm
  intro i hi ht
  simp [show i=1 by omega]

def claim_82 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ (D : Finset F) (k : ℕ) (u : ↥D → F), 1 ≤ k → k ≤ D.card →
    (polyRS D u).degree = ((k+1:ℕ):WithBot ℕ) →
    (¬ deepRS D k u ↔ 0 < numS (k+1)
      (-((polyRS D u).leadingCoeff⁻¹ * (polyRS D u).coeff k)) D)

theorem prove_claim_82 : claim_82 := by
  intro F _ _ _ D k u hk _ hd
  have hn : k+1 < D.card := by
    have he := degRS D u
    rw [hd] at he
    exact_mod_cast he
  obtain ⟨hm,hg,he,ht⟩ := prove_claim_79 F D k (k+1) u hk (by omega) hn hd
  have h := simpleRS (u:=evalRS D (C (polyRS D u).leadingCoeff⁻¹ * polyRS D u))
    hk hn (by rw [he];exact hg) (by rw [he];exact hm)
  rw [deepRS,ht,he,coeff_C_mul] at h
  exact h

theorem inverseDeepRS (F : Type) [Field F] [DecidableEq F] [Fintype F] {k : ℕ}
    (hk : 1 ≤ k) (hn : k < Fintype.card F-2) :
    ∃ u : ↥(nzS F) → F, deepRS (nzS F) k u ∧
      (polyRS (nzS F) u).degree = ((Fintype.card F-2:ℕ):WithBot ℕ) := by
  let f : F[X] := X^(Fintype.card F-2)
  have hsize := (qSizeS F).2.1
  have hd : f.degree = ((Fintype.card F-2:ℕ):WithBot ℕ) := degree_X_pow _
  have hd' : f.degree < ((nzS F).card:WithBot ℕ) := by
    rw [hd]
    exact_mod_cast (show Fintype.card F-2 < (nzS F).card by omega)
  refine ⟨evalRS (nzS F) f,?_,by rw [polyEvalRS hd',hd]⟩
  refine le_antisymm (upperRS (by omega) _) ?_
  obtain ⟨v,hv,he⟩ := nearestRS (nzS F) k (evalRS (nzS F) f)
  have hdeg : v.natDegree < k := by
    by_cases hz : v = 0
    · simpa [hz] using (show 0 < k by omega)
    exact (natDegree_lt_iff_degree_lt hz).mpr hv
  have hnz : (X*v-1:F[X]) ≠ 0 := by
    intro hz
    have h := congrArg (eval 0) hz
    simp at h
  have hbound : (X*v-1:F[X]).natDegree ≤ k := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_X];omega
    simp
  have hsub : zerosRS (nzS F) (f-v) ⊆ zerosRS (nzS F) (X*v-1) := by
    intro x hx
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    have hz := (mem_erase.mp hx).1
    rw [eval_sub,sub_eq_zero] at h
    refine mem_filter.mpr ⟨hx,?_⟩
    rw [eval_sub,eval_mul,eval_X,eval_one,← h]
    unfold f
    rw [eval_pow,eval_X,← pow_succ',show Fintype.card F-2+1=Fintype.card F-1 by omega,
      FiniteField.pow_card_sub_one_eq_one x hz,sub_self]
  have hm := (card_le_card hsub).trans ((zerosLeRS _ hnz).trans hbound)
  have h := eqHamRS (nzS F) f v
  omega

def cmRS (F : Type) [Field F] [DecidableEq F] [Fintype F] (k : ℕ) : Prop :=
  ∀ u : ↥(nzS F) → F, deepRS (nzS F) k u ↔ (polyRS (nzS F) u).degree = (k:WithBot ℕ)

theorem inverseNotCMRS (F : Type) [Field F] [DecidableEq F] [Fintype F] {k : ℕ}
    (hk : 1 ≤ k) (hn : k < Fintype.card F-2) : ¬ cmRS F k := by
  intro h
  obtain ⟨u,hu,hd⟩ := inverseDeepRS F hk hn
  have he := ((h u).mp hu).symm.trans hd
  exact hn.ne (by exact_mod_cast he)

def claim_83 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    Fintype.card F = p → ∀ k : ℕ, 1 ≤ k → k < p-1 → cmRS F k

theorem refute_claim_83 : ¬ claim_83 := by
  intro h
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact inverseNotCMRS (ZMod 11) (k:=4) (by decide) (by rw [ZMod.card];decide)
    (h (ZMod 11) 11 (ZMod.card _) 4 (by decide) (by decide))

def claim_84 : Prop := ∀ k : ℕ, 1 ≤ k → ∃ B : ℕ,
    ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    Fintype.card F = p → B < p → k < p-1 → cmRS F k

theorem refute_claim_84 : ¬ claim_84 := by
  intro h
  obtain ⟨B,hB⟩ := h 4 (by decide)
  obtain ⟨p,hp,ht⟩ := Nat.exists_infinite_primes (B+11)
  let : Fact (Nat.Prime p) := ⟨ht⟩
  exact inverseNotCMRS (ZMod p) (k:=4) (by decide) (by rw [ZMod.card];omega)
    (hB (ZMod p) p (ZMod.card _) (by omega) (by omega))

omit [Fintype F] in
theorem targetRS {D : Finset F} {k : ℕ} (hk : 1 ≤ k) (hn : k+1 < D.card) (b : F) :
    ∃ u : ↥D → F, (polyRS D u).degree = ((k+1:ℕ):WithBot ℕ) ∧
      (¬ deepRS D k u ↔ 0 < numS (k+1) b D) := by
  let f : F[X] := X^(k+1)-C b*X^k
  have hl : (C b*X^k).degree < (X^(k+1):F[X]).degree := by
    rw [degree_X_pow]
    exact (degree_C_mul_X_pow_le k b).trans_lt (by exact_mod_cast k.lt_succ_self)
  have hd : f.degree = ((k+1:ℕ):WithBot ℕ) := (degree_sub_eq_left_of_degree_lt hl).trans (degree_X_pow _)
  have hm : f.Monic := (monic_X_pow _).sub_of_left hl
  have he := polyEvalRS (D:=D) (hd.trans_lt (by exact_mod_cast hn))
  have hc : -f.coeff k = b := by simp [f,coeff_X_pow]
  refine ⟨evalRS D f,by rw [he,hd],?_⟩
  have h := simpleRS (u:=evalRS D f) hk hn (by rw [he];exact hd) (by rw [he];exact hm)
  rwa [he,hc] at h

theorem missingEightRS (F : Type) [Field F] [DecidableEq F] [Fintype F] [CharP F 2]
    (hq : Fintype.card F = 8) : numS 5 0 (nzS F) = 0 := by
  have hs : (∑ x ∈ nzS F,x) = 0 := by
    rw [nzS,Finset.sum_erase_eq_sub (show (0:F) ∈ fullS F from mem_univ _),
      sub_zero,fullS,fieldSumS F (by omega)]
  have hn : (nzS F).card = 7 := by rw [(qSizeS F).2.1,hq]
  rw [complementCountS _ (by omega),hs,sub_zero,hn,show 7-5=2 by rfl,numS,card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro T ht
  obtain ⟨⟨_,hc⟩,he⟩ := memSubsetsS.mp ht
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc
  rw [sum_pair hxy,CharTwo.add_eq_zero] at he
  exact hxy he

def claim_85 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ (D : Finset F) (k : ℕ) (u : ↥D → F), D.card ≤ Fintype.card F → Fintype.card F-1 ≤ D.card →
    5 < Fintype.card F → 2 < k → k < Fintype.card F-3 →
    (polyRS D u).degree = ((k+1:ℕ):WithBot ℕ) → ¬ deepRS D k u

theorem refute_claim_85 : ¬ claim_85 := by
  classical
  intro h
  let F := GaloisField 2 3
  let : Fintype F := Fintype.ofFinite _
  have hq : Fintype.card F = 8 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 3 (by decide)
  have hn := (qSizeS F).2.1
  obtain ⟨u,hd,he⟩ := targetRS (D:=nzS F) (k:=4) (by decide) (by omega) 0
  have ht := he.mp (h F _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) hd)
  exact (missingEightRS F hq).not_gt ht

theorem uniformRS {D : Finset F} {k : ℕ} (hk : 1 ≤ k) (hn : k+1 < D.card) :
    (∀ u : ↥D → F, (polyRS D u).degree = ((k+1:ℕ):WithBot ℕ) → ¬ deepRS D k u) ↔
    (∀ b : F, 0 < numS (k+1) b D) := by
  constructor
  · intro h b
    obtain ⟨u,hd,he⟩ := targetRS hk hn b
    exact he.mp (h u hd)
  intro h u hd
  exact (prove_claim_82 F D k u hk (by omega) hd).mpr (h _)

def proofStep3922_86 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ (D : Finset F) (k : ℕ) (u : ↥D → F), D.card ≤ Fintype.card F → Fintype.card F-1 ≤ D.card →
    5 < Fintype.card F → 2 < k → k < Fintype.card F-3 →
    (polyRS D u).degree = ((k+1:ℕ):WithBot ℕ) →
    (¬ deepRS D k u ↔ ∀ b : F, 0 < numS (k+1) b D)

theorem refute_proofStep3922_86 : ¬ proofStep3922_86 := by
  classical
  intro h
  let F := GaloisField 2 3
  let : Fintype F := Fintype.ofFinite _
  have hq : Fintype.card F = 8 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 3 (by decide)
  have hn := (qSizeS F).2.1
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq (show 5 ≤ (nzS F).card by omega)
  obtain ⟨u,hd,he⟩ := targetRS (D:=nzS F) (k:=4) (by decide) (by omega) (∑ x ∈ T,x)
  have hu := he.mpr (card_pos.mpr ⟨T,memSubsetsS.mpr ⟨⟨ht,hc⟩,rfl⟩⟩)
  have hh := (h F _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) hd).mp hu 0
  exact (missingEightRS F hq).not_gt hh

def claim_87 : Prop := ∀ c : ℕ, ∃ B : ℕ,
    ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F], B < Fintype.card F →
    ∀ (D : Finset F) (k : ℕ) (u : ↥D → F), Fintype.card F-D.card = c →
    2 < k → k < Fintype.card F-3 → k ≤ D.card →
    (polyRS D u).degree = ((k+1:ℕ):WithBot ℕ) → ¬ deepRS D k u

theorem refute_claim_87 : ¬ claim_87 := by
  intro h
  obtain ⟨B,hB⟩ := h 2
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (B+11)
  let : Fact (Nat.Prime p) := ⟨hpr⟩
  let D := twoS (ZMod p)
  have hq := ZMod.card p
  have hn : D.card = p-2 := by rw [show D=twoS (ZMod p) from rfl,(qSizeS _).2.2,hq]
  let k := p-4
  have hk : k+1 < D.card := by unfold k;omega
  obtain ⟨u,hd,he⟩ := targetRS (k:=k) (by unfold k;omega) hk (∑ x ∈ D,x)
  have hu := hB (ZMod p) (by omega) D k u (by omega) (by unfold k;omega) (by unfold k;omega)
    (by omega) hd
  have hh := he.mp hu
  rw [complementCountS _ hk.le,sub_self,show D.card-(k+1)=1 by unfold k;omega,
    oneCountS,ite_eq_right (by simp [D,twoS,nzS])] at hh
  exact lt_irrefl _ hh

def claim_88 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ (D : Finset F) (b : F), D.Nonempty →
    (0 < (∑ k ∈ Icc 1 D.card, numS k b D) ↔
      ∃ k, 1 ≤ k ∧ k ≤ D.card ∧ 0 < numS k b D) ∧
    (0 < (∑ k ∈ Icc 1 D.card, numS k b D) ↔
      ∃ T : Finset F, T ⊆ D ∧ T.Nonempty ∧ (∑ x ∈ T,x) = b)

theorem prove_claim_88 : claim_88 := by
  intro F _ _ _ D b _
  simp only [sum_pos_iff,mem_Icc]
  constructor
  · simp [and_assoc]
  constructor
  · rintro ⟨k,⟨hk,_⟩,h⟩
    obtain ⟨T,ht⟩ := card_pos.mp h
    obtain ⟨⟨hs,rfl⟩,he⟩ := memSubsetsS.mp ht
    exact ⟨T,hs,card_pos.mp hk,he⟩
  rintro ⟨T,ht,hh,he⟩
  exact ⟨T.card,⟨card_pos.mpr hh,card_le_card ht⟩,card_pos.mpr ⟨T,memSubsetsS.mpr ⟨⟨ht,rfl⟩,he⟩⟩⟩

def sysLinS (F : Type) [Field F] (n : ℕ) :
    (Fin (n+1) → F) →ₗ[F] (Fin (n+1) → F) where
  toFun x := Fin.cons (∑ i,x i) (fun i => x 0 - x i.succ)
  map_add' x y := by
    funext i
    cases i using Fin.cases with
    | zero => simp [sum_add_distrib]
    | succ i => simp;ring
  map_smul' a x := by
    funext i
    cases i using Fin.cases with
    | zero => simp [Finset.mul_sum]
    | succ i => simp [mul_sub]

omit [Fintype F] [DecidableEq F] in
theorem kernelSysS {n : ℕ} (h : ((n+1:ℕ):F) = 0) (x : Fin (n+1) → F) :
    x ∈ LinearMap.ker (sysLinS F n) ↔ ∀ i, x i = x 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hx i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      have he := congrFun hx i.succ
      symm;simpa [sysLinS,sub_eq_zero] using he
  intro hx
  funext i
  cases i using Fin.cases with
  | zero =>
    have he : ∑ j,x j = ((n+1:ℕ):F)*x 0 := by
      rw [sum_congr rfl (fun j _ => hx j),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    simpa [sysLinS] using he.trans (by rw [h,zero_mul])
  | succ i => simp [sysLinS,hx i.succ]

def proofStep3922_89 : Prop := ∀ (p : ℕ) [Fact (Nat.Prime p)] (n : ℕ), p ∣ n+1 →
    (LinearMap.toMatrix' (sysLinS (ZMod p) n)).rank = n

theorem prove_proofStep3922_89 : proofStep3922_89 := by
  intro p _ n hp
  have h := (CharP.cast_eq_zero_iff (ZMod p) p (n+1)).mpr hp
  let e : ZMod p ≃ₗ[ZMod p] LinearMap.ker (sysLinS (ZMod p) n) := {
    toFun := fun t => ⟨fun _ => t,(kernelSysS h _).mpr (fun _ => rfl)⟩
    invFun := fun x => x.val 0
    left_inv := fun _ => rfl
    right_inv := fun x => Subtype.ext (funext fun i => ((kernelSysS h _).mp x.property i).symm)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have he := (sysLinS (ZMod p) n).finrank_range_add_finrank_ker
  rw [← e.finrank_eq,Module.finrank_self,Module.finrank_pi,Fintype.card_fin] at he
  change Module.finrank (ZMod p) (Matrix.toLin' (LinearMap.toMatrix' (sysLinS (ZMod p) n))).range = n
  rw [Matrix.toLin'_toMatrix']
  exact Nat.add_right_cancel he

def allowedYS {n : ℕ} (y : Fin n → F) : Prop :=
  (∀ i, y i ≠ 0) ∧ Function.Injective y

def systemS {n : ℕ} (b : F) (x : Fin (n+1) → F) (y : Fin n → F) : Prop :=
  (∑ i,x i) = b ∧ (∀ i, x 0-x i.succ = y i) ∧ allowedYS y

def liftYS {n : ℕ} (a : F) (y : Fin n → F) : Fin (n+1) → F :=
  Fin.cons a (fun i => a-y i)

omit [Fintype F] [DecidableEq F] in
theorem liftSumS {n : ℕ} (a : F) (y : Fin n → F) (hc : ((n+1:ℕ):F)=0) :
    (∑ i,liftYS a y i) = -∑ j,y j := by
  rw [Fin.sum_univ_succ]
  simp only [liftYS,Fin.cons_zero,Fin.cons_succ,sum_sub_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast at hc
  linear_combination a * hc

omit [Fintype F] [DecidableEq F] in
theorem recoverYS {n : ℕ} {a : F} {x : Fin (n+1) → F} {y : Fin n → F}
    (ha : x 0 = a) (hy : ∀ i, x 0-x i.succ = y i) : x = liftYS a y := by
  funext i
  cases i using Fin.cases with
  | zero => simpa [liftYS] using ha
  | succ i => simp [liftYS,← ha,← hy i]

def proofStep3922_90 : Prop := ∀ (F : Type) [Field F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ (n : ℕ) (b : F) (y : Fin n → F), p ∣ n+1 →
    ((∃ x : Fin (n+1) → F, systemS b x y) ↔ (∑ i,y i) = -b ∧ allowedYS y)

theorem prove_proofStep3922_90 : proofStep3922_90 := by
  intro F _ _ p _ n b y hp
  have hc := (CharP.cast_eq_zero_iff F p (n+1)).mpr hp
  constructor
  · rintro ⟨x,he,hy,ha⟩
    have hr := recoverYS rfl hy
    rw [hr,liftSumS _ _ hc] at he
    exact ⟨by rw [← he,neg_neg],ha⟩
  rintro ⟨he,ha⟩
  exact ⟨liftYS 0 y,by rw [liftSumS _ _ hc,he,neg_neg],fun i => by simp [liftYS],ha⟩

def claim_91 : Prop := ∀ (F : Type) [Field F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ (n : ℕ) (b a : F) (y : Fin n → F), p ∣ n+1 → (∑ i,y i) = -b → allowedYS y →
    ∃! x : Fin (n+1) → F, x 0 = a ∧ systemS b x y

theorem prove_claim_91 : claim_91 := by
  intro F _ _ p _ n b a y hp he ha
  have hc := (CharP.cast_eq_zero_iff F p (n+1)).mpr hp
  exact ⟨liftYS a y,⟨by simp [liftYS],by rw [liftSumS _ _ hc,he,neg_neg],
    fun i => by simp [liftYS],ha⟩,fun _ h => recoverYS h.1 h.2.2.1⟩

def validTupleS {k : ℕ} (D : Finset F) (b : F) (x : Fin k → F) : Prop :=
  Function.Injective x ∧ (∀ i, x i ∈ D) ∧ ∑ i, x i = b

omit [Fintype F] [Field F] in
theorem rangeEnumS {k : ℕ} {s : Finset F} (e : Fin k ≃ ↥s) :
    univ.image (fun i => (e i).val) = s := by
  ext a
  rw [mem_image]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact (e i).property
  intro ha
  exact ⟨e.symm ⟨a,ha⟩,mem_univ _,by simp⟩

omit [Fintype F] in
theorem validEnumS {k : ℕ} {D : Finset F} {b : F} {s : Finset F}
    (hs : s ∈ subsetsS k b D) (e : Fin k ≃ ↥s) :
    validTupleS D b (fun i => (e i).val) := by
  obtain ⟨⟨ht,_⟩,he⟩ := memSubsetsS.mp hs
  refine ⟨Subtype.val_injective.comp e.injective,fun i => ht (e i).property,?_⟩
  exact (e.sum_comp (fun a => a.val)).trans ((sum_coe_sort s (fun a => a)).trans he)

omit [Fintype F] in
theorem countEnumS (D : Finset F) (k : ℕ) (b : F) :
    Nat.card {x : Fin k → F // validTupleS D b x} = tuplesS k b D := by
  classical
  let A := (s : ↥(subsetsS k b D)) × (Fin k ≃ ↥s.val)
  let B := {x : Fin k → F // validTupleS D b x}
  let f : A → B := fun t => ⟨fun i => (t.2 i).val, validEnumS t.1.property t.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨s,hs⟩,e⟩ ⟨⟨t,ht⟩,g⟩ h
      have he : (fun i => (e i).val) = (fun i => (g i).val) := congrArg Subtype.val h
      have hst : s=t := (rangeEnumS e).symm.trans ((congrArg (fun z : Fin k → F => univ.image z) he).trans (rangeEnumS g))
      subst t
      have hag : e = g := Equiv.ext fun i => Subtype.ext (congrFun he i)
      subst g
      rfl
    rintro ⟨x,hx⟩
    obtain ⟨hi,ht,he⟩ := hx
    let s := univ.image x
    have hs : s ∈ subsetsS k b D := by
      refine memSubsetsS.mpr ⟨⟨?_,?_⟩,?_⟩
      · intro a ha
        obtain ⟨i,_,rfl⟩ := mem_image.mp ha
        exact ht i
      · rw [show s=univ.image x from rfl,card_image_of_injective _ hi,card_univ,Fintype.card_fin]
      rw [show s=univ.image x from rfl,sum_image hi.injOn]
      exact he
    let g : Fin k → ↥s := fun i => ⟨x i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
    have hg : Function.Bijective g := by
      refine ⟨fun _ _ h => hi (congrArg Subtype.val h),?_⟩
      rintro ⟨a,ha⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact ⟨i,rfl⟩
    exact ⟨⟨⟨s,hs⟩,Equiv.ofBijective g hg⟩,rfl⟩
  change Nat.card B = _
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  unfold A
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  exact sum_coe_sort (subsetsS k b D) (fun s => Fintype.card (Fin k ≃ ↥s))

omit [Fintype F] [DecidableEq F] in
theorem diffAllowedS {n : ℕ} {x : Fin (n+1) → F} {y : Fin n → F}
    (he : ∀ i, x 0-x i.succ = y i) : Function.Injective x ↔ allowedYS y := by
  constructor
  · intro hi
    constructor
    · intro i
      rw [← he]
      exact sub_ne_zero.mpr (fun h => Fin.succ_ne_zero i (hi h).symm)
    intro i j h
    rw [← he,← he] at h
    exact Fin.succ_injective _ (hi (sub_right_injective h))
  rintro ⟨hz,hi⟩ i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact (hz j ((he j).symm.trans (sub_eq_zero.mpr hij))).elim
  | succ i =>
    cases j using Fin.cases with
    | zero => exact (hz i ((he i).symm.trans (sub_eq_zero.mpr hij.symm))).elim
    | succ j =>
      exact congrArg Fin.succ (hi (by rw [← he,← he,hij]))

def claim_92 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ (n : ℕ) (b : F), p ∣ n+1 →
    tuplesS (n+1) b (fullS F) =
      Nat.card {z : (Fin (n+1) → F) × (Fin n → F) // systemS b z.1 z.2}

theorem prove_claim_92 : claim_92 := by
  intro F _ _ _ p _ n b _
  rw [← countEnumS]
  apply Nat.card_congr
  refine {
    toFun := fun x => ⟨(x.val,fun i => x.val 0-x.val i.succ),
      x.property.2.2,fun _ => rfl,(diffAllowedS (fun _ => rfl)).mp x.property.1⟩
    invFun := fun z => ⟨z.val.1,(diffAllowedS z.property.2.1).mpr z.property.2.2,
      fun _ => mem_univ _,z.property.1⟩
    left_inv := fun _ => rfl
    right_inv := fun z => Subtype.ext (Prod.ext rfl (funext z.property.2.1))
  }

def claim_93 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ (n : ℕ) (b : F), p ∣ n+1 →
    Nat.card {z : (Fin (n+1) → F) × (Fin n → F) // systemS b z.1 z.2} =
      Fintype.card F*tuplesS n (-b) (nzS F) ∧
    tuplesS n (-b) (nzS F) = tuplesS n b (nzS F)

theorem prove_claim_93 : claim_93 := by
  intro F _ _ _ p _ n b hp
  have he : tuplesS n (-b) (nzS F) = tuplesS n b (nzS F) := by
    by_cases hb : b = 0
    · simp [hb]
    rw [prove_claim_2 F _ _ _ (neg_ne_zero.mpr hb) (Or.inr rfl),
      prove_claim_2 F _ _ _ hb (Or.inr rfl)]
  refine ⟨?_,he⟩
  rw [← prove_claim_92 F p n b hp,he,tuplesDistS hp (Nat.succ_pos _),Nat.add_sub_cancel]

theorem prodIdS {q p n : ℕ} (hp : 0 < p) (hd : p ∣ q) (hn : n < q/p) :
    (∏ i ∈ range n, ((q:ℚ)-((i:ℚ)+1)*p)/(((i:ℚ)+1)*p)) =
      (∏ i ∈ range n, ((q:ℚ)/p-((i:ℚ)+1)))/(n.factorial:ℚ) ∧
    (∏ i ∈ range n, ((q:ℚ)/p-((i:ℚ)+1)))/(n.factorial:ℚ) =
      ((q/p-1).choose n:ℚ) := by
  have he : (∏ i ∈ range n, ((q:ℚ)/p-((i:ℚ)+1))) = ((q/p-1).descFactorial n:ℚ) := by
    rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
    refine prod_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [Nat.cast_sub (by omega : i ≤ q/p-1),Nat.cast_sub (by omega : 1 ≤ q/p),
      Nat.cast_div_charZero hd,Nat.cast_one]
    ring
  constructor
  · rw [Nat.factorial_eq_prod_range_add_one,Nat.cast_prod,← prod_div_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [Nat.cast_add,Nat.cast_one]
    have hp' : (p:ℚ) ≠ 0 := by positivity
    have hi' : (i:ℚ)+1 ≠ 0 := by positivity
    field_simp
  rw [he,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,mul_div_cancel_left₀ _ (by positivity)]

theorem prodSignS {k p : ℕ} (hp : 0 < p) :
    (-1:ℚ)^(k/p*(p-1)+k%p+1) = -(-1:ℚ)^(k+k/p) := by
  have he := Nat.div_add_mod k p
  rw [mul_comm] at he
  have ht : k/p*(p-1)+k%p+1+2*(k/p) = k+k/p+1 := by
    rw [Nat.mul_sub_left_distrib,mul_one]
    have := Nat.mul_le_mul_left (k/p) (show 1 ≤ p by omega)
    rw [mul_one] at this
    omega
  have h := congrArg (fun j => (-1:ℚ)^j) ht
  rw [pow_add _ _ (2*(k/p)),pow_mul,pow_succ (-1:ℚ) (k+k/p)] at h
  norm_num at h
  exact h

def claim_94 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ k : ℕ, 2 ≤ k → k ≤ Fintype.card F-1 →
    let q := Fintype.card F
    let n := k/p
    let m := k%p
    let s := (-1:ℚ)^(n*(p-1)+m+1)
    (diffS F k:ℚ)/k.factorial = s*(∏ i ∈ range n, ((q:ℚ)-((i:ℚ)+1)*p)/(((i:ℚ)+1)*p)) ∧
    (diffS F k:ℚ)/k.factorial = s*((∏ i ∈ range n, ((q:ℚ)/p-((i:ℚ)+1)))/(n.factorial:ℚ)) ∧
    (diffS F k:ℚ)/k.factorial = -(-1:ℚ)^(k+n)*((q/p-1).choose n:ℚ)

theorem prove_claim_94 : claim_94 := by
  intro F _ _ _ p _ k _ hk
  obtain ⟨hp,hd,_⟩ := fieldFactsS F p
  have hh : k/p < Fintype.card F/p := by
    rw [Nat.div_lt_iff_lt_mul hp.pos,Nat.div_mul_cancel hd]
    omega
  obtain ⟨ha,hb⟩ := prodIdS hp.pos hd hh
  dsimp only
  rw [ha,hb,prodSignS hp.pos,prove_claim_8 F p k hk]
  push_cast
  have ht : (k.factorial:ℚ) ≠ 0 := by positivity
  simp only [and_self]
  field_simp

def claim_95 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    Fintype.card F = p → ∀ k : ℕ, 1 ≤ k → k ≤ p-1 →
    diffS F k = (-1:ℤ)^(k-1)*k.factorial

theorem prove_claim_95 : claim_95 := by
  intro F _ _ _ p _ h k hk hn
  rw [prove_claim_8 F p k (by omega),Nat.div_eq_of_lt (by omega : k < p),Nat.choose_zero_right,
    Nat.cast_one,mul_one,add_zero,show k=(k-1)+1 by omega,pow_succ,Nat.add_sub_cancel]
  ring

def claim_96 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (b : F),
    unimS (Fintype.card F) (fun i => numS i b (fullS F))

theorem refute_claim_96 : ¬ claim_96 := by
  classical
  intro h
  let F := GaloisField 2 2
  let : Fintype F := Fintype.ofFinite _
  have hq : Fintype.card F = 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 2 (by decide)
  have h1 := (prove_claim_11 F 2 1 0 le_rfl (by omega)).1 (by decide)
  have h2 := (prove_claim_11 F 2 2 0 (by decide) (by omega)).2 (by decide)
  have h3 := (prove_claim_11 F 2 3 0 (by decide) (by omega)).1 (by decide)
  norm_num [hq,vS,Nat.choose] at h1 h2 h3
  obtain ⟨m,_,_,hu,hd⟩ := h F 0
  by_cases hm : 1 < m
  · have he := hu 1 le_rfl hm
    dsimp at he
    omega
  have he := hd 2 (by omega) (by omega)
  dsimp at he
  omega

def claim_97 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (b : F),
    listedSymmetryS (Fintype.card F-1) (fun i => numS (i+1) b (fullS F))

theorem refute_claim_97 : ¬ claim_97 := by
  intro h
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have he := h (ZMod 3) 1 0 (by rw [ZMod.card];decide)
  have ht := fullFormS 3 (k:=3) (1:ZMod 3) (by rw [ZMod.card]) (by decide)
  rw [ZMod.card] at he
  change numS 1 1 _ = numS 3 1 _ at he
  rw [oneCountS,ite_eq_left (show (1:ZMod 3) ∈ fullS _ from mem_univ _)] at he
  norm_num [ZMod.card,vS,Nat.choose] at ht
  omega

def claim_98 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (b : F),
    listedSymmetryS (Fintype.card F-2) (fun i => numS (i+1) b (nzS F))

theorem refute_claim_98 : ¬ claim_98 := by
  intro h
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have he := h (ZMod 5) 0 0 (by rw [ZMod.card];decide)
  have ht := nzFormS 5 4 (0:ZMod 5) (by rw [ZMod.card];decide)
  rw [ZMod.card] at he
  change numS 1 0 (nzS (ZMod 5)) = numS 4 0 (nzS (ZMod 5)) at he
  rw [oneCountS,ite_eq_right (by simp [nzS])] at he
  norm_num [ZMod.card,vS,sigS,Nat.choose] at ht
  omega

def claim_99 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ (a : F), a ≠ 0 → ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card F-2 → ∀ b : F,
    (Fintype.card F:ℤ)*numS k b ((nzS F).erase a) =
      (∑ i ∈ range (k+1), (-1:ℤ)^i*(((Fintype.card F-1).choose (k-i):ℤ) -
        (-1:ℤ)^(k-i)*vS (b-(i:F)*a)*rTermS (Fintype.card F/p-1) p (k-i))) ∧
    (Fintype.card F:ℤ)*numS k b ((nzS F).erase a) =
      ((Fintype.card F-2).choose k:ℤ) -
        (-1:ℤ)^k*∑ j ∈ range (k+1), vS (b-(k:F)*a+(j:F)*a)*rTermS (Fintype.card F/p-1) p j

theorem prove_claim_99 : claim_99 := by
  intro F _ _ _ p _ a ha k hk hn b
  have hz : a ∈ nzS F := by simp [nzS,fullS,ha]
  constructor
  · rw [sieveS hz,Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm,expandErrS,errNzS p _ _ (by omega),(qSizeS F).2.1]
    ring
  rw [expandErrS,card_erase_of_mem hz,(qSizeS F).2.1,errEraseS hz,
    ← sum_range_reflect (fun i : ℕ => errS (nzS F) (k-i) (b-(i:F)*a)) (k+1),
    sub_eq_add_neg,← mul_neg,← sum_neg_distrib]
  congr 2
  refine sum_congr rfl fun j hj => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [Nat.add_sub_cancel,Nat.sub_sub_self h,errNzS p _ _ (by omega),Nat.cast_sub h,
    show b-((k:F)-j)*a = b-(k:F)*a+(j:F)*a by ring,neg_mul]

def claim_100 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ (a : F), a ∈ twoS F → ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card F-3 → ∀ b : F,
    (Fintype.card F:ℤ)*numS k b ((twoS F).erase a) =
      (∑ i ∈ range (k+1), (-1:ℤ)^i*(((Fintype.card F-2).choose (k-i):ℤ) +
        (-1:ℤ)^(k-i)*rBlockS (Fintype.card F/p-1) p (k-i) -
        (Fintype.card F:ℤ)*(-1:ℤ)^(k-i)*sliceS p (k-i) (((k-i:ℕ):F)-(b-(i:F)*a)))) ∧
    (Fintype.card F:ℤ)*numS k b ((twoS F).erase a) =
      ((Fintype.card F-3).choose k:ℤ) + (-1:ℤ)^k*rcS (Fintype.card F) p 3 k -
        (Fintype.card F:ℤ)*(-1:ℤ)^k*∑ i ∈ range (k+1), sliceS p (k-i) (((k-i:ℕ):F)-b+(i:F)*a)

theorem prove_claim_100 : claim_100 := by
  intro F _ _ _ p _ a ha k hk hn b
  constructor
  · rw [sieveS ha,Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm,expandErrS,twoSliceS p _ _ (by omega),(qSizeS F).2.2]
    ring
  have he := prove_claim_42 F p [a] k b (by simp [cleanS,ha]) (by simp) hk hn
  rw [delS,delS,sCS,sweepS] at he
  simp only [List.length_singleton,sweepS,show 1+2=3 by rfl,sub_sub_eq_add_sub,add_sub_right_comm] at he
  exact sub_eq_iff_eq_add.mp he |>.trans (by ring)

def freeIndexS : Prop := ∀ (F : Type) [Field F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ (c k i : ℕ), 2 ≤ c → c ≤ Fintype.card F → 1 ≤ k → 2*k ≤ Fintype.card F-c →
    rcS (Fintype.card F) p c k =
      -(∑ j ∈ range (k/p), (-1:ℤ)^j *
        (Ring.choose ((k:ℤ)+c-1-i*p) (c-1) - Ring.choose ((k:ℤ)+c-1-i*p-p) (c-1)) *
        ((Fintype.card F/p-1).choose j:ℤ)) +
      ((k%p+c-1).choose (c-1):ℤ)*((Fintype.card F/p-1).choose (k/p):ℤ)

theorem refute_freeIndexS : ¬ freeIndexS := by
  classical
  intro h
  let F := GaloisField 3 2
  let : Fintype F := Fintype.ofFinite _
  have hq : Fintype.card F = 9 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 2 (by decide)
  have ha (i : ℕ) := h F 3 3 1 i (by decide) (by omega) (by decide) (by omega)
  have hn (i : ℕ) : False := by
    have he := ha i
    rw [hq,show 1/3=0 from rfl,sum_range_zero] at he
    exact (by decide : ¬ rcS 9 3 3 1 = -(0:ℤ)+((1%3+3-1:ℕ).choose (3-1):ℤ)*
      ((9/3-1:ℕ).choose 0:ℤ)) he
  exact hn 0

def freeCoefficientS : Prop := ∀ (n i : ℕ), 1 ≤ n →
    (∑ j ∈ range (n+1), (-1:ℤ)^j * Ring.choose (2*(n:ℤ)-1-3*i) (n-1) * (n.choose j:ℤ)) =
      ((1+X+X^2:ℤ[X])^n).coeff n

theorem refute_freeCoefficientS : ¬ freeCoefficientS := by
  intro h
  have he := h 1 0 le_rfl
  norm_num [sum_range_succ,coeff_add,coeff_one,coeff_X_pow] at he

def proofStep3922_101 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
    ∀ (k : ℕ) (b c : F), 1 ≤ k → k ≤ Fintype.card F →
    (∑ s ∈ subsetsS k b (fullS F) with c ∉ s, Fintype.card (Fin k ≃ ↥s)) =
      tuplesS k (b-c*(k:F)) (nzS F) ∧
    (∑ s ∈ subsetsS k b (fullS F) with c ∈ s, Fintype.card (Fin k ≃ ↥s)) =
      k*tuplesS (k-1) (b-c*(k:F)) (nzS F)

theorem prove_proofStep3922_101 : proofStep3922_101 := by
  intro F _ _ _ k b c hk hn
  have he : (subsetsS k b (fullS F)).filter (fun s => c ∉ s) =
      subsetsS k b ((fullS F).erase c) := by
    ext s
    rw [mem_filter,memSubsetsS,memSubsetsS,subset_erase]
    tauto
  have h : (∑ s ∈ subsetsS k b (fullS F) with c ∉ s, Fintype.card (Fin k ≃ ↥s)) =
      tuplesS k (b-c*(k:F)) (nzS F) := by
    rw [he,← tuplesS,tuplesSN,tuplesSN,omitMoveS,mul_comm c]
  refine ⟨h,?_⟩
  have hm := sum_filter_add_sum_filter_not (subsetsS k b (fullS F)) (fun s => c ∈ s)
    (fun s => Fintype.card (Fin k ≃ ↥s))
  rw [h,← tuplesS,prove_proofStep3922_3 F k b c hk hn] at hm
  omega

def claim_102 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ (k : ℕ) (b : F), 1 ≤ k → k ≤ Fintype.card F →
    (¬ p ∣ k → diffS F k + (k:ℤ)*diffS F (k-1) = 0) ∧
    (p ∣ k → diffS F k + (k:ℤ)*diffS F (k-1) = (Fintype.card F:ℤ)*diffS F (k-1) ∧
      (tuplesS k b (fullS F):ℤ) = ((Fintype.card F-1).descFactorial (k-1):ℤ)-vS b*diffS F (k-1))

theorem prove_claim_102 : claim_102 := by
  intro F _ _ _ p _ k b hk _
  have he := diffRecS F (p:=p) (k-1)
  rw [Nat.sub_add_cancel hk,show ((k-1:ℕ):ℤ)+1=(k:ℤ) by omega] at he
  constructor
  · intro hd
    rw [he,ite_eq_right hd]
    ring
  intro hd
  constructor
  · rw [he,ite_eq_left hd]
    ring
  rw [tuplesDistS hd hk,Nat.cast_mul]
  exact tupleNzFormS _ _

def claim_103 : Prop := ∀ (p a k : ℕ), p.Prime → 1 ≤ a → 1 ≤ k →
    rBlockS a p k = -(p:ℤ)*(∑ j ∈ range (k/p+1), (-1:ℤ)^j*(a.choose j:ℤ)) +
      ((p:ℤ)-1-(k%p:ℕ))*(-1:ℤ)^(k/p)*(a.choose (k/p):ℤ)

theorem prove_claim_103 : claim_103 := by
  intro p a k hp _ _
  rw [blockClosedS _ _ hp.pos,alternatingS,mul_assoc (-(p:ℤ))]

def claim_104 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ (k : ℤ) (b : F), (¬ inPrimeS p b → sliceIntS p k b = 0) ∧
    (apartS p b [1] → ¬ inPrimeS p ((k:F)-b) ∧ sliceIntS p k ((k:F)-b) = 0)

theorem prove_claim_104 : claim_104 := by
  intro F _ _ _ p _ k b
  have ht (a : F) (ha : ¬ inPrimeS p a) : sliceIntS p k a = 0 := by
    rw [sliceIntS,sliceOutsideS p _ ha,ite_self]
  refine ⟨ht b,fun h => ?_⟩
  have hz : ¬ inPrimeS p ((k:F)-b) := by
    obtain ⟨H,hb,h1⟩ := apartAvoidsS p h
    have ho := h1 1 (by simp)
    have hx : (k:F) ∈ H := by simpa using H.zsmul_mem ho k
    rintro ⟨r,_,he⟩
    have hy : (r:F) ∈ H := by simpa using H.nsmul_mem ho r
    exact hb (by simpa only [he,sub_sub_cancel] using H.sub_mem hx hy)
  exact ⟨hz,ht _ hz⟩

def claim_105 : Prop := ∀ (F : Type) [Field F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ k : ℕ, 1 ≤ k → 2*k ≤ Fintype.card F-1 → p ∣ k →
    let q := Fintype.card F
    ((q:ℚ)-2*k)/k*((q-1).choose (k-1):ℚ) -
      ((q:ℚ)-1)*(((q:ℚ)/p-2*k/p)/((k:ℚ)/p))*((q/p-1).choose (k/p-1):ℚ) =
    ((q:ℚ)-2*k)/k*(((q-1).choose (k-1):ℚ) - ((q:ℚ)-1)*(q/p-1).choose (k/p-1))

theorem prove_claim_105 : claim_105 := by
  intro F _ _ p _ k hk _ _
  dsimp only
  have hp := (fieldFactsS F p).1.pos
  have ht : ((Fintype.card F:ℚ)/p-2*k/p)/((k:ℚ)/p) = ((Fintype.card F:ℚ)-2*k)/k := by
    have hk' : 0 < k := hk
    field_simp
  rw [ht]
  ring

def hyperTermS (f : ℕ → ℚ) : Prop :=
  ∃ P Q : ℚ[X], ∀ n : ℕ, 1 ≤ n → f n ≠ 0 ∧ Q.eval (n:ℚ) ≠ 0 ∧
    f (n+1)/f n = P.eval (n:ℚ)/Q.eval (n:ℚ)

def freeTermsS : Prop := ∀ i : ℕ, ¬ ∃ (m : ℕ) (f : Fin m → ℕ → ℚ),
    (∀ j, hyperTermS (f j)) ∧ ∀ n : ℕ, 1 ≤ n →
    (∑ j ∈ range (n+1), (-1:ℚ)^j * Ring.choose (2*(n:ℚ)-1-3*i) (n-1) * (n.choose j:ℚ)) =
      ∑ j, f j n

theorem refute_freeTermsS : ¬ freeTermsS := by
  intro h
  apply h 0
  refine ⟨2,fun j _ => (-1:ℚ)^j.val,?_,?_⟩
  · intro j
    exact ⟨1,1,fun _ _ => by simp⟩
  intro n hn
  have hz := alternatingS n n
  rw [← Nat.cast_one (R:=ℤ),← Nat.cast_sub hn,Ring.choose_natCast,
    Nat.choose_eq_zero_of_lt (show n-1 < n by omega),Nat.cast_zero,mul_zero] at hz
  have hh : (∑ j ∈ range (n+1), (-1:ℚ)^j*(n.choose j:ℚ)) = 0 := by exact_mod_cast hz
  rw [show (∑ j ∈ range (n+1), (-1:ℚ)^j * Ring.choose (2*(n:ℚ)-1-3*(0:ℕ)) (n-1) * (n.choose j:ℚ)) =
      (∑ j ∈ range (n+1), (-1:ℚ)^j*(n.choose j:ℚ))*Ring.choose (2*(n:ℚ)-1-3*(0:ℕ)) (n-1) by
        rw [Finset.sum_mul];exact sum_congr rfl fun i _ => mul_right_comm _ _ _,hh,zero_mul]
  norm_num [Fin.sum_univ_two]

def centralCorrectS : Prop := ∀ n : ℕ, 1 ≤ n →
    ((1+X+X^2:ℤ[X])^n).coeff n =
      ∑ j ∈ range (n+1), (-1:ℤ)^j *
        (if 3*j ≤ n then ((2*n-1-3*j).choose (n-1):ℤ) else 0) * (n.choose j:ℤ)

theorem prove_centralCorrectS : centralCorrectS := by
  intro n hn
  have hs : (1+PowerSeries.X+PowerSeries.X^2:PowerSeries ℤ)^n =
      (-(PowerSeries.X^3)+1)^n*(PowerSeries.invOneSubPow ℤ n).val := by
    rw [show (-(PowerSeries.X^3)+1:PowerSeries ℤ) =
      (1+PowerSeries.X+PowerSeries.X^2)*(1-PowerSeries.X) by ring, mul_pow,mul_assoc,
      ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow,Units.inv_val,mul_one]
  rw [← Polynomial.coeff_coe,Polynomial.coe_pow,Polynomial.coe_add,Polynomial.coe_add,
    Polynomial.coe_one,Polynomial.coe_X,Polynomial.coe_pow,Polynomial.coe_X,hs,add_pow,
    Finset.sum_mul,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_pow,mul_one,show (-(PowerSeries.X^3):PowerSeries ℤ)^j *
      (n.choose j:PowerSeries ℤ)*(PowerSeries.invOneSubPow ℤ n).val =
      (n.choose j:PowerSeries ℤ)*((((-1:ℤ)^j:ℤ):PowerSeries ℤ)*
        (PowerSeries.X^(3*j)*(PowerSeries.invOneSubPow ℤ n).val)) by
          rw [Int.cast_pow,Int.cast_neg,Int.cast_one,pow_mul,neg_pow]
          ring,
      PowerSeries.coeff_natCast_mul,PowerSeries.coeff_intCast_mul,Int.cast_id,PowerSeries.coeff_X_pow_mul']
  split
  · rw [PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ n hn,PowerSeries.coeff_mk,
      show n-1+(n-3*j)=2*n-1-3*j by omega]
    ring
  ring

theorem binomTelS (k m t : ℕ) (hm : m ≤ k) :
    ∑ i ∈ range m, ((k-i+t).choose t:ℤ) =
      ((k+(t+1)).choose (t+1):ℤ) - ((k-m+(t+1)).choose (t+1):ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he := Nat.choose_succ_succ (k-(m+1)+(t+1)) t
    rw [show (k-(m+1)+(t+1)).succ = k-m+(t+1) by omega,
      show k-(m+1)+(t+1) = k-m+t by omega] at he
    rw [sum_range_succ,ih (by omega),he,Nat.cast_add]
    rw [show k-m.succ+(t+1) = k-m+t by omega]
    ring

theorem binomSplitS (p n : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ range (p*n), f i = ∑ j ∈ range n, ∑ i ∈ range p, f (p*j+i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,sum_range_add,sum_range_succ,ih]

theorem binomInBlockS (a p k t j m : ℕ) (hp : 0 < p) (hm : m ≤ p) (hk : p*j+m ≤ k+1) :
    ∑ i ∈ range m, (-1:ℤ)^((p*j+i)/p)*((k+t-(p*j+i)).choose t:ℤ)*
      (a.choose ((p*j+i)/p):ℤ) =
      (-1:ℤ)^j*(∑ i ∈ range m, ((k-p*j-i+t).choose t:ℤ))*(a.choose j:ℤ) := by
  rw [Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [Nat.mul_add_div hp,Nat.div_eq_of_lt (show i < p by omega),add_zero,
    show k+t-(p*j+i)=k-p*j-i+t by omega]

theorem binomBlocksS (a p k t : ℕ) (hp : 0 < p) :
    iterRS a p (t+1) k =
      -(∑ j ∈ range (k/p), (-1:ℤ)^j *
        (((k-p*j+(t+1)).choose (t+1):ℤ) - ((k-p*j-p+(t+1)).choose (t+1):ℤ)) *
        (a.choose j:ℤ)) -
        (-1:ℤ)^(k/p)*((k%p+(t+1)).choose (t+1):ℤ)*(a.choose (k/p):ℤ) := by
  have he := Nat.div_add_mod k p
  have hm := Nat.mod_lt k hp
  have hs := Finset.sum_range_add
    (fun i : ℕ => (-1:ℤ)^(i/p)*((k+t-i).choose t:ℤ)*(a.choose (i/p):ℤ))
    (p*(k/p)) (k%p+1)
  rw [← add_assoc,he,binomSplitS] at hs
  rw [iterClosedS,hs,neg_add,← sub_eq_add_neg]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have h := Nat.mul_le_mul_left p (show j+1 ≤ k/p from mem_range.mp hj)
    rw [Nat.mul_succ] at h
    rw [binomInBlockS a p k t j p hp le_rfl (by omega),binomTelS _ p t (by omega)]
  rw [binomInBlockS a p k t (k/p) (k%p+1) hp (by omega) (by omega),
    show k-p*(k/p)=k%p by omega,sumChooseFlipS]

def regroupedS : Prop := ∀ (q p c k : ℕ), 0 < p → 2 ≤ c →
    rcS q p c k =
      -(∑ j ∈ range (k/p), (-1:ℤ)^j *
        (((k+c-1-j*p).choose (c-1):ℤ) - ((k+c-1-j*p-p).choose (c-1):ℤ)) *
        ((q/p-1).choose j:ℤ)) -
        (-1:ℤ)^(k/p)*((k%p+c-1).choose (c-1):ℤ)*((q/p-1).choose (k/p):ℤ)

theorem prove_regroupedS : regroupedS := by
  intro q p c k hp hc
  have hh := binomBlocksS (q/p-1) p k (c-2) hp
  rw [show c-2+1=c-1 by omega,show k%p+(c-1)=k%p+c-1 by omega] at hh
  rw [rcS,hh]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  have he := Nat.mul_le_mul_left p (show j+1 ≤ k/p from mem_range.mp hj)
  rw [Nat.mul_succ] at he
  have ht := Nat.mul_div_le k p
  rw [mul_comm j p,show k-p*j+(c-1)=k+c-1-p*j by omega,
    show k-p*j-p+(c-1)=k+c-1-p*j-p by omega]

theorem threeStepS (t : ℕ) (r x : ℚ) :
    (fwdDiff (3:ℚ))^[t+1] (fun z : ℚ => Ring.choose (z+r) t) x = 0 := by
  induction t generalizing r with
  | zero => simp [fwdDiff]
  | succ t ih =>
    have he : fwdDiff (3:ℚ) (fun z => Ring.choose (z+r) (t+1)) =
        (fun z => Ring.choose (z+r) t) + (fun z => Ring.choose (z+(r+1)) t) +
        (fun z => Ring.choose (z+(r+2)) t) := by
      ext z
      simp only [fwdDiff,Pi.add_apply]
      rw [show z+3+r = z+(r+2)+1 by ring,Ring.choose_succ_succ,
          show z+(r+2)=z+(r+1)+1 by ring,Ring.choose_succ_succ _ t,
          show z+(r+1)=z+r+1 by ring,Ring.choose_succ_succ _ t]
      ring
    rw [Function.iterate_succ_apply,he,fwdDiff_iter_add,fwdDiff_iter_add,Pi.add_apply,Pi.add_apply,
      ih r,ih (r+1),ih (r+2),add_zero,add_zero]

theorem diagonalZeroS (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ range (n+1), (-1:ℚ)^j * Ring.choose (2*(n:ℚ)-1-3*j) (n-1) * (n.choose j:ℚ) = 0 := by
  have hh := threeStepS (n-1) 0 (-(n:ℚ)-1)
  rw [Nat.sub_add_cancel hn,fwdDiff_iter_eq_sum_shift,← sum_range_reflect] at hh
  rw [← hh]
  refine sum_congr rfl fun j hj => ?_
  have ht : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [Nat.add_sub_cancel,Nat.sub_sub_self ht,Nat.choose_symm ht,
    zsmul_eq_mul,nsmul_eq_mul,Nat.cast_sub ht,add_zero,
    show -(n:ℚ)-1 + (n-(j:ℚ))*3 = 2*n-1-3*j by ring]
  push_cast
  ring

def diagonalBlockS : Prop := ∀ (F : Type) [Field F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ (c k : ℕ), 2 ≤ c → c ≤ Fintype.card F → 1 ≤ k → 2*k ≤ Fintype.card F-c →
    rcS (Fintype.card F) p c k =
      -(∑ j ∈ range (k/p), (-1:ℤ)^j *
        (Ring.choose ((k:ℤ)+c-1-j*p) (c-1) - Ring.choose ((k:ℤ)+c-1-j*p-p) (c-1)) *
        ((Fintype.card F/p-1).choose j:ℤ)) +
      ((k%p+c-1).choose (c-1):ℤ)*((Fintype.card F/p-1).choose (k/p):ℤ)

theorem refute_diagonalBlockS : ¬ diagonalBlockS := by
  classical
  intro h
  let F := GaloisField 3 2
  let : Fintype F := Fintype.ofFinite _
  have hq : Fintype.card F = 9 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 2 (by decide)
  have he := h F 3 3 1 (by decide) (by omega) (by decide) (by omega)
  rw [hq,show 1/3=0 from rfl,sum_range_zero] at he
  exact (by decide : ¬ rcS 9 3 3 1 = -(0:ℤ)+((1%3+3-1:ℕ).choose (3-1):ℤ)*
      ((9/3-1:ℕ).choose 0:ℤ)) he

def diagonalCoeffS : Prop := ∀ (n : ℕ), 1 ≤ n →
    (∑ j ∈ range (n+1), (-1:ℤ)^j * Ring.choose (2*(n:ℤ)-1-3*j) (n-1) * (n.choose j:ℤ)) =
      ((1+X+X^2:ℤ[X])^n).coeff n

theorem refute_diagonalCoeffS : ¬ diagonalCoeffS := by
  intro h
  have he := h 1 le_rfl
  norm_num [sum_range_succ,coeff_add,coeff_one,coeff_X_pow] at he

def diagonalTermsS : Prop := ¬ ∃ (m : ℕ) (f : Fin m → ℕ → ℚ),
    (∀ j, hyperTermS (f j)) ∧ ∀ n : ℕ, 1 ≤ n →
    (∑ j ∈ range (n+1), (-1:ℚ)^j * Ring.choose (2*(n:ℚ)-1-3*j) (n-1) * (n.choose j:ℚ)) =
      ∑ j, f j n

theorem refute_diagonalTermsS : ¬ diagonalTermsS := by
  intro h
  apply h
  refine ⟨2,fun j _ => (-1:ℚ)^j.val,?_,?_⟩
  · intro j
    exact ⟨1,1,fun _ _ => by simp⟩
  intro n hn
  rw [diagonalZeroS n hn,Fin.sum_univ_two]
  norm_num


def claim_28 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    ∀ k : ℕ,
    (∀ r : ℕ, r < p → sliceS p k (r:F) =
       -(-1:ℤ)^(k/p)*Ring.choose (((Fintype.card F/p:ℕ):ℤ)-2) (k/p) +
       (if k%p < r then 1 else 0)*(-1:ℤ)^(k/p)*((Fintype.card F/p-1).choose (k/p):ℤ)) ∧
    (∀ b : F, ¬ inPrimeS p b → sliceS p k b = 0)

theorem prove_claim_28 : claim_28 := by
  intro F _ _ _ p _ k
  refine ⟨?_,fun _ h => sliceOutsideS p k h⟩
  intro r hr
  rw [sliceResidueS _ _ hr,residueClosedS _ _ hr,topReduceS F p]

theorem errNzAllS (p : ℕ) [CharP F p] (k : ℕ) (b : F) :
    errS (nzS F) k b = -vS b * rTermS (Fintype.card F/p-1) p k := by
  by_cases h : k ≤ Fintype.card F
  · exact errNzS p k b h
  have hc : (nzS F).card < k := by rw [(qSizeS F).2.1]; omega
  have hz : numS k b (nzS F) = 0 := by
    simp [numS,subsetsS,powersetCard_eq_empty.mpr hc]
  obtain ⟨hp,_,hle⟩ := fieldFactsS F p
  have hpos : 0 < Fintype.card F / p := Nat.div_pos hle hp.pos
  have hdiv : Fintype.card F / p ≤ k / p := Nat.div_le_div_right (by omega)
  have hg : Fintype.card F / p - 1 < k / p := by omega
  simp [errS,hz,Nat.choose_eq_zero_of_lt hc,rTermS,Nat.choose_eq_zero_of_lt hg]

theorem twoErrAllS (p : ℕ) [CharP F p] (k : ℕ) (b : F) :
    errS (twoS F) k b =
      -(∑ j ∈ range (k+1), vS (b-(k:F)+(j:ℕ))*rTermS (Fintype.card F/p-1) p j) := by
  rw [twoS,errEraseS (by simp [nzS,fullS]),← sum_range_reflect
    (fun i : ℕ => errS (nzS F) (k-i) (b-(i:F)*1)) (k+1),← sum_neg_distrib]
  refine sum_congr rfl fun j hj => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [Nat.add_sub_cancel,Nat.sub_sub_self h,errNzAllS p,Nat.cast_sub h,mul_one,
    show b-((k:F)-j) = b-(k:F)+j by ring,neg_mul]

def claim_33 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    2 < Fintype.card F → ∀ (k : ℕ) (b : F),
    (Fintype.card F:ℤ)*numS k b (twoS F) = ((Fintype.card F-2).choose k:ℤ) -
      (-1:ℤ)^k*(∑ j ∈ range (k+1), vS (b-(k:F)+(j:ℕ))*rTermS (Fintype.card F/p-1) p j)

theorem prove_claim_33 : claim_33 := by
  intro F _ _ _ p _ _ k b
  rw [expandErrS,twoErrAllS p,(qSizeS F).2.2,mul_neg,← sub_eq_add_neg]

def claim_25 : Prop :=
  ∀ (r : ℝ) (m : ℤ), 0 ≤ m →
    ∑ k ∈ Finset.Icc (0:ℤ) m, (-1:ℝ)^k * Ring.choose r k.toNat =
      (-1:ℝ)^m * Ring.choose (r-1) m.toNat

theorem prove_claim_25 : claim_25 := by
  intro r m hm
  lift m to ℕ using hm
  rw [Int.toNat_natCast, zpow_natCast, ← realAltS r m]
  refine Finset.sum_bij' (fun k _ => k.toNat) (fun k _ => (k:ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro k hk
    exact Int.toNat_of_nonneg (Finset.mem_Icc.mp hk).1
  · intro k _
    simp
  · intro k hk
    rw [← zpow_natCast, Int.toNat_of_nonneg (Finset.mem_Icc.mp hk).1]

end Audit.A4030

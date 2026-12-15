import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4012

open Finset
open scoped Classical

noncomputable def parts {α : Type} (s : Finset α) (p : ℕ) : Finset (Finset (Finset α)) :=
  s.powerset.powerset.filter fun P => P.card = p ∧
    (∀ B ∈ P, B.Nonempty) ∧ (∀ i ∈ s, ∃! B, B ∈ P ∧ i ∈ B)

theorem parts_spec {α : Type} {s : Finset α} {p : ℕ} {P : Finset (Finset α)} :
    P ∈ parts s p ↔ (∀ B ∈ P, B ⊆ s) ∧ P.card = p ∧
       (∀ B ∈ P, B.Nonempty) ∧ (∀ i ∈ s, ∃! B, B ∈ P ∧ i ∈ B) := by
  simp only [parts, mem_filter, mem_powerset]
  constructor
  · exact fun h => ⟨fun B hB => mem_powerset.mp (h.1 hB), h.2⟩
  · exact fun h => ⟨fun B hB => mem_powerset.mpr (h.1 B hB), h.2⟩

theorem part_distinct {α : Type} {s : Finset α} {p : ℕ} {P : Finset (Finset α)}
    (hP : P ∈ parts s p) {B D : Finset α} (hB : B ∈ P) (hD : D ∈ P)
    {i : α} (hi : i ∈ B) (hj : i ∈ D) : B = D := by
  obtain ⟨hp, _, _, he⟩ := parts_spec.mp hP
  exact (he i (hp B hB hi)).unique ⟨hB, hi⟩ ⟨hD, hj⟩

theorem parts_drop {α : Type} {s : Finset α} {p : ℕ} {P : Finset (Finset α)}
    (hP : P ∈ parts s (p+1)) {B : Finset α} (hB : B ∈ P) :
    P.erase B ∈ parts (s \ B) p := by
  obtain ⟨hp, hc, hn, he⟩ := parts_spec.mp hP
  refine parts_spec.mpr ⟨?_, by rw [card_erase_of_mem hB, hc, Nat.add_sub_cancel],
    fun _ hD => hn _ (mem_erase.mp hD).2, ?_⟩
  · intro D hD i hi
    obtain ⟨hne, hh⟩ := mem_erase.mp hD
    exact mem_sdiff.mpr ⟨hp D hh hi, fun hj => hne (part_distinct hP hh hB hi hj)⟩
  · intro i hi
    obtain ⟨his, hin⟩ := mem_sdiff.mp hi
    obtain ⟨D, ⟨hd, hid⟩, hu⟩ := he i his
    refine ⟨D, ⟨mem_erase.mpr ⟨fun hd' => hin (hd' ▸ hid), hd⟩, hid⟩,
      fun C hC => hu C ⟨(mem_erase.mp hC.1).2, hC.2⟩⟩

theorem parts_absent {α : Type} {s B : Finset α} {p : ℕ} {P : Finset (Finset α)}
    (hB : B.Nonempty) (hP : P ∈ parts (s \ B) p) : B ∉ P := by
  obtain ⟨i, hi⟩ := hB
  exact fun h => (mem_sdiff.mp ((parts_spec.mp hP).1 B h hi)).2 hi

theorem parts_add {α : Type} {s B : Finset α} {p : ℕ} {P : Finset (Finset α)}
    (hs : B ⊆ s) (hB : B.Nonempty) (hP : P ∈ parts (s \ B) p) :
    insert B P ∈ parts s (p+1) := by
  obtain ⟨hp, hc, hn, he⟩ := parts_spec.mp hP
  refine parts_spec.mpr ⟨?_, by rw [card_insert_of_notMem (parts_absent hB hP), hc], ?_, ?_⟩
  · intro D hD
    rcases mem_insert.mp hD with rfl | hh
    · exact hs
    · exact (hp _ hh).trans sdiff_subset
  · intro D hD
    rcases mem_insert.mp hD with rfl | hh
    · exact hB
    · exact hn D hh
  · intro i hi
    by_cases hj : i ∈ B
    · refine ⟨B, ⟨mem_insert_self .., hj⟩, fun D hD => ?_⟩
      rcases mem_insert.mp hD.1 with hh | hh
      · exact hh
      · exact ((mem_sdiff.mp (hp D hh hD.2)).2 hj).elim
    · obtain ⟨D, ⟨hd, hid⟩, hu⟩ := he i (mem_sdiff.mpr ⟨hi,hj⟩)
      refine ⟨D, ⟨mem_insert_of_mem hd, hid⟩, fun C hC => ?_⟩
      rcases mem_insert.mp hC.1 with rfl | hh
      · exact (hj hC.2).elim
      · exact hu C ⟨hh, hC.2⟩

theorem marked_parts {α R : Type} [AddCommMonoid R] (s : Finset α) (p : ℕ)
    (f : Finset α → Finset (Finset α) → R) :
    (∑ P ∈ parts s (p+1), ∑ B ∈ P, f B (P.erase B)) =
      ∑ B ∈ s.powerset with B.Nonempty, ∑ U ∈ parts (s \ B) p, f B U := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun z _ => ⟨z.2, z.1.erase z.2⟩)
    (fun z _ => ⟨insert z.1 z.2, z.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨P,B⟩ hz
    obtain ⟨hp, hb⟩ := mem_sigma.mp hz
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ((parts_spec.mp hp).1 B hb),
      (parts_spec.mp hp).2.2.1 B hb⟩, parts_drop hp hb⟩
  · rintro ⟨B,P⟩ hz
    obtain ⟨hb, hp⟩ := mem_sigma.mp hz
    exact mem_sigma.mpr ⟨parts_add (mem_powerset.mp (mem_filter.mp hb).1)
      (mem_filter.mp hb).2 hp, mem_insert_self ..⟩
  · rintro ⟨P,B⟩ hz
    exact congrArg (fun U => Sigma.mk U B) (insert_erase (mem_sigma.mp hz).2)
  · rintro ⟨B,P⟩ hz
    obtain ⟨hb, hp⟩ := mem_sigma.mp hz
    exact congrArg (fun U => Sigma.mk B U)
      (erase_insert (parts_absent (mem_filter.mp hb).2 hp))
  · intro z _
    rfl

noncomputable def blockW {α : Type} (x : α → ℂ) (B : Finset α) : ℂ :=
  (∑ i ∈ B, x i) ^ (B.card - 1)

noncomputable def forestSum {α : Type} (s : Finset α) (p : ℕ) (x : α → ℂ) : ℂ :=
  ∑ P ∈ parts s p, ∏ B ∈ P, blockW x B

theorem forestSum_ext {α : Type} {s : Finset α} {p : ℕ} {x y : α → ℂ}
    (he : ∀ i ∈ s, x i = y i) :
    forestSum s p x = forestSum s p y := by
  refine sum_congr rfl fun P hP => prod_congr rfl fun B hB => ?_
  unfold blockW
  rw [sum_congr rfl fun i hi => he i ((parts_spec.mp hP).1 B hB hi)]

theorem sum_mark_at {α : Type} {s : Finset α} {p : ℕ} {P : Finset (Finset α)}
    (hP : P ∈ parts s p) {i : α} (hi : i ∈ s) (x : α → ℂ) :
    (∑ B ∈ P, if i ∈ B then blockW x B * ∏ D ∈ P.erase B, blockW x D else 0) =
      ∏ B ∈ P, blockW x B := by
  obtain ⟨B, ⟨hb, hiB⟩, hu⟩ := (parts_spec.mp hP).2.2.2 i hi
  rw [sum_eq_single_of_mem B hb, ite_eq_left hiB, mul_prod_erase _ _ hb]
  exact fun C hc hn => ite_eq_right (fun hiC => hn (hu C ⟨hc,hiC⟩))

theorem mark_one {α : Type} {s : Finset α} (p : ℕ) (x : α → ℂ)
    {i : α} (hi : i ∈ s) :
    forestSum s (p+1) x =
      ∑ B ∈ s.powerset with B.Nonempty,
        if i ∈ B then blockW x B * forestSum (s \ B) p x else 0 := by
  unfold forestSum
  trans ∑ P ∈ parts s (p+1), ∑ B ∈ P,
    if i ∈ B then blockW x B * ∏ D ∈ P.erase B, blockW x D else 0
  · exact sum_congr rfl fun P hP => (sum_mark_at hP hi x).symm
  rw [marked_parts s p (fun B U =>
    if i ∈ B then blockW x B * ∏ D ∈ U, blockW x D else 0)]
  refine sum_congr rfl fun B _ => ?_
  by_cases h : i ∈ B <;> simp [h, mul_sum]

theorem attach_one {α : Type} {s : Finset α} {a : α} (ha : a ∉ s) (p : ℕ)
    (x : α → ℂ) :
    forestSum (insert a s) (p+1) x =
    ∑ B ∈ s.powerset, (x a + ∑ i ∈ B, x i) ^ B.card * forestSum (s \ B) p x := by
  rw [mark_one p x (mem_insert_self a s), ← sum_filter]
  symm
  refine sum_bij' (fun B _ => insert a B) (fun D _ => D.erase a) ?_ ?_ ?_ ?_ ?_
  · intro B hb
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset_insert a (mem_powerset.mp hb)), insert_nonempty ..⟩, mem_insert_self ..⟩
  · intro D hD
    obtain ⟨hd, _⟩ := mem_filter.mp hD
    refine mem_powerset.mpr fun i hi => ?_
    obtain ⟨hn, hh⟩ := mem_erase.mp hi
    exact (mem_insert.mp (mem_powerset.mp (mem_filter.mp hd).1 hh)).resolve_left hn
  · exact fun B hb => erase_insert (fun h => ha (mem_powerset.mp hb h))
  · exact fun D hd => insert_erase (mem_filter.mp hd).2
  · intro B hb
    have hn : a ∉ B := fun h => ha (mem_powerset.mp hb h)
    have he : insert a s \ insert a B = s \ B := by
      ext i
      by_cases hi : i = a
      · subst i; simp [ha]
      · simp [hi]
    simp [blockW, sum_insert hn, card_insert_of_notMem hn, he]

open Polynomial

noncomputable def markedPoly {α : Type} (s : Finset α) (p : ℕ) (x : α → ℂ) :
    Polynomial ℂ :=
  ∑ B ∈ s.powerset, (X + C (∑ i ∈ B, x i)) ^ B.card * C (forestSum (s \ B) p x)

theorem attach_poly {α : Type} {s : Finset α} {a : α} (ha : a ∉ s)
    (p : ℕ) (x : α → ℂ) :
    forestSum (insert a s) (p+1) x = (markedPoly s p x).eval (x a) := by
  rw [attach_one ha]
  simp [markedPoly, eval_finsetSum]

theorem marked_poly_split {α : Type} (s : Finset α) (p : ℕ) (x : α → ℂ) :
    markedPoly s p x = C (forestSum s p x) +
    ∑ P ∈ parts s (p+1), ∑ B ∈ P,
      (X + C (∑ i ∈ B, x i)) ^ B.card * C (∏ D ∈ P.erase B, blockW x D) := by
  rw [marked_parts s p (fun B U =>
    (X + C (∑ i ∈ B, x i)) ^ B.card * C (∏ D ∈ U, blockW x D))]
  have hE : (s.powerset.filter fun B => B.Nonempty) = s.powerset.erase ∅ := by
    ext B
    simp [Finset.nonempty_iff_ne_empty, and_comm]
  unfold markedPoly
  rw [← add_sum_erase _ _ (show (∅ : Finset α) ∈ s.powerset by simp), hE]
  simp only [card_empty, pow_zero, one_mul, sdiff_empty]
  congr 1
  exact sum_congr rfl fun B _ => by simp only [forestSum, map_sum, mul_sum]

theorem sum_over_parts {α R : Type} [AddCommMonoid R] {s : Finset α} {p : ℕ}
    {P : Finset (Finset α)} (hP : P ∈ parts s p) (g : α → R) :
    (∑ B ∈ P, ∑ i ∈ B, g i) = ∑ i ∈ s, g i := by
  have hsub (B : Finset α) (hB : B ∈ P) : (∑ i ∈ B, g i) =
      ∑ i ∈ s, if i ∈ B then g i else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr ((parts_spec.mp hP).1 B hB)]
  rw [sum_congr rfl hsub, sum_comm]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨B, ⟨hb, hiB⟩, hu⟩ := (parts_spec.mp hP).2.2.2 i hi
  rw [sum_eq_single_of_mem B hb, ite_eq_left hiB]
  exact fun D hd hn => ite_eq_right (fun hiD => hn (hu D ⟨hd, hiD⟩))

theorem parts_le {α : Type} {s : Finset α} {p : ℕ} {P : Finset (Finset α)}
    (hP : P ∈ parts s p) : p ≤ s.card := by
  have hc := sum_over_parts hP (fun _ => 1 : α → ℕ)
  simp only [sum_const, smul_eq_mul, mul_one] at hc
  have cnt : (∑ _B ∈ P, (1 : ℕ)) = p := by simp [(parts_spec.mp hP).2.1]
  rw [← cnt, ← hc]
  exact sum_le_sum fun B hB => (parts_spec.mp hP).2.2.1 B hB |>.card_pos

theorem marked_zero {α : Type} (s : Finset α) (p : ℕ) (x : α → ℂ) :
    (markedPoly s p x).eval 0 = forestSum s p x + (∑ i ∈ s, x i) * forestSum s (p+1) x := by
  rw [marked_poly_split]
  simp only [eval_add, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, zero_add]
  congr 1
  rw [forestSum, mul_sum]
  refine sum_congr rfl fun P hp => ?_
  rw [← sum_over_parts hp x, sum_mul]
  refine sum_congr rfl fun B hb => ?_
  have hc := ((parts_spec.mp hp).2.2.1 B hb).card_pos
  rw [← mul_prod_erase P (fun D => blockW x D) hb, ← mul_assoc]
  unfold blockW
  rw [← pow_succ', Nat.sub_add_cancel hc]

noncomputable def shiftEntry {α : Type} (x : α → ℂ) (i : α) (z : ℂ) (j : α) : ℂ :=
  if j = i then z + x j else x j

theorem shift_sum {α : Type} (x : α → ℂ) (z : ℂ) {B : Finset α} {i : α} (hi : i ∈ B) :
    (∑ j ∈ B, shiftEntry x i z j) = z + ∑ j ∈ B, x j := by
  have he (j : α) : shiftEntry x i z j = (if j = i then z else 0) + x j := by
    unfold shiftEntry
    split <;> simp
  simp_rw [he]
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left hi]

theorem shift_mark {α : Type} {s : Finset α} {p : ℕ} {P : Finset (Finset α)}
    (hP : P ∈ parts s p) (x : α → ℂ) (z : ℂ) (i : α) (hi : i ∈ s) :
    (∏ B ∈ P, blockW (shiftEntry x i z) B) =
      ∑ B ∈ P, if i ∈ B then
        (z + ∑ j ∈ B, x j)^(B.card-1) * ∏ D ∈ P.erase B, blockW x D else 0 := by
  rw [← sum_mark_at hP hi (shiftEntry x i z)]
  refine sum_congr rfl fun B hb => ?_
  by_cases h : i ∈ B
  · rw [ite_eq_left h, ite_eq_left h]
    unfold blockW
    rw [shift_sum x z h]
    congr 1
    refine prod_congr rfl fun D hd => ?_
    have he : ∀ j ∈ D, shiftEntry x i z j = x j := by
      intro j hj
      refine ite_eq_right ?_
      intro eq
      subst j
      exact (mem_erase.mp hd).1 (part_distinct hP (mem_erase.mp hd).2 hb hj h)
    rw [sum_congr rfl he]
  · simp [h]

theorem derivative_marked {α : Type} (s : Finset α) (p : ℕ) (x : α → ℂ) (z : ℂ) :
    (derivative (markedPoly s p x)).eval z =
      ∑ i ∈ s, forestSum s (p+1) (shiftEntry x i z) := by
  rw [marked_poly_split]
  simp only [map_add derivative, derivative_C, zero_add, map_sum derivative, derivative_mul, derivative_X_add_C_pow,
    mul_zero, add_zero,
    eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_X]
  unfold forestSum
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun P hp => ?_
  rw [sum_congr rfl (shift_mark hp x z), sum_comm (s := s)]
  refine sum_congr rfl fun B hb => ?_
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr ((parts_spec.mp hp).1 B hb)]
  simp only [sum_const, nsmul_eq_mul, mul_assoc]

theorem by_derivative {f g : Polynomial ℂ} (hz : f.eval 0 = g.eval 0)
    (hd : ∀ z, (derivative f).eval z = (derivative g).eval z) : f = g := by
  have h := Polynomial.funext hd
  ext k
  cases k with
  | zero => simpa only [coeff_zero_eq_eval_zero] using hz
  | succ k =>
    have e := congrArg (fun p : Polynomial ℂ => p.coeff k) h
    simp only [coeff_derivative] at e
    exact mul_right_cancel₀ (by exact_mod_cast (Nat.succ_ne_zero k)) e

theorem parts_zero {α : Type} (s : Finset α) (x : α → ℂ) :
    forestSum s 0 x = if s = ∅ then 1 else 0 := by
  by_cases hs : s = ∅
  · subst s
    have he : parts (∅ : Finset α) 0 = {∅} := by
      ext P
      simp only [parts_spec, card_eq_zero, mem_singleton]
      exact ⟨fun h => h.2.1, fun h => by simp [h]⟩
    simp [forestSum, he]
  · rw [ite_eq_right hs, forestSum]
    refine sum_eq_zero fun P hP => ?_
    obtain ⟨_, hc, _, he⟩ := parts_spec.mp hP
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hs
    obtain ⟨B, ⟨hb, _⟩, _⟩ := he i hi
    rw [card_eq_zero.mp hc] at hb
    exact (notMem_empty _ hb).elim

theorem no_extra_parts {α : Type} {s : Finset α} {p : ℕ} (hp : s.card < p) :
    parts s p = ∅ := by
  exact eq_empty_of_forall_notMem fun P hP => (Nat.not_le_of_gt hp) (parts_le hP)

def partitionLaw {α : Type} (s : Finset α) : Prop :=
  s.Nonempty → ∀ (x : α → ℂ) (p : ℕ), forestSum s (p+1) x =
    ((s.card-1).choose p : ℂ) * (∑ i ∈ s, x i)^(s.card-(p+1))

theorem marked_base {α : Type} {s : Finset α} (ih : partitionLaw s)
    (p : ℕ) (x : α → ℂ) :
    (markedPoly s p x).eval 0 = (s.card.choose p : ℂ)*(∑ i ∈ s, x i)^(s.card-p) := by
  rw [marked_zero]
  rcases s.eq_empty_or_nonempty with rfl | hs
  · cases p with
    | zero => simp [parts_zero]
    | succ p =>
      have he := no_extra_parts (s := (∅ : Finset α)) (p := p+1) (by simp)
      simp [forestSum, he]
  have hh := hs.card_pos
  have h₁ : (∑ i ∈ s, x i) * forestSum s (p+1) x =
      ((s.card-1).choose p : ℂ)*(∑ i ∈ s, x i)^(s.card-p) := by
    rw [ih hs]
    by_cases hlt : p < s.card
    · rw [show s.card-p = s.card-(p+1)+1 by omega, pow_succ]
      ring
    · rw [Nat.choose_eq_zero_of_lt (show s.card - 1 < p by omega)]
      simp
  rw [h₁]
  cases p with
  | zero => simp [parts_zero, hs.ne_empty]
  | succ p =>
    have hpas : s.card.choose (p+1) =
        (s.card-1).choose p + (s.card-1).choose (p+1) := by
      rw [← Nat.choose_succ_succ, show (s.card-1).succ = s.card by omega]
    rw [ih hs, hpas, Nat.cast_add, add_mul]

theorem marked_identity_step {α : Type} {s : Finset α} (ih : partitionLaw s)
    (p : ℕ) (x : α → ℂ) :
    markedPoly s p x = C (s.card.choose p : ℂ)*(X+C (∑ i ∈ s, x i))^(s.card-p) := by
  apply by_derivative
  · rw [marked_base ih]
    simp [eval_finsetSum]
  intro z
  rw [derivative_marked]
  simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_add_C_pow,
    eval_mul, eval_C, eval_pow, eval_add, eval_X]
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hc : ((s.card-1).choose p : ℂ)*s.card =
      (s.card.choose p : ℂ)*(s.card-p : ℕ) := by
    have hh := Nat.choose_mul_succ_eq (s.card-1) p
    rw [Nat.sub_add_cancel hs.card_pos] at hh
    exact_mod_cast hh
  have he (i : α) (hi : i ∈ s) :
      forestSum s (p+1) (shiftEntry x i z) =
        ((s.card-1).choose p : ℂ)*(z + ∑ j ∈ s, x j)^(s.card-(p+1)) := by
    rw [ih hs, shift_sum x z hi]
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul, ← mul_assoc,
    mul_comm (s.card : ℂ), hc, Nat.sub_sub, mul_assoc]

theorem partition_law {α : Type} (s : Finset α) : partitionLaw s := by
  induction s using Finset.induction_on with
  | empty => exact fun h => (not_nonempty_empty h).elim
  | @insert a s ha ih =>
    intro _ x p
    rw [attach_poly ha, marked_identity_step ih, card_insert_of_notMem ha, sum_insert ha]
    simp [eval_finsetSum]

theorem marked_identity {α : Type} (s : Finset α) (p : ℕ) (x : α → ℂ) :
    markedPoly s p x = C (s.card.choose p : ℂ)*(X+C (∑ i ∈ s, x i))^(s.card-p) :=
  marked_identity_step (partition_law s) p x

def claim_1 : Prop := ∀ m p : ℕ, 1 ≤ p → p ≤ m → ∀ x : Fin m → ℂ,
    forestSum univ p x = ((m-1).choose (p-1) : ℂ)*(∑ i, x i)^(m-p)

theorem prove_claim_1 : claim_1 := by
  rintro m (_ | p) hp hpm x
  · omega
  have hs : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  simpa using partition_law _ hs x p

noncomputable def markedTerm {α : Type} (s : Finset α) (p n : ℕ) (x : α → ℂ) : ℂ :=
  ∑ P ∈ parts s p, ∑ B ∈ P with n ≤ B.card,
    (B.card.choose n : ℂ)*(∑ i ∈ B, x i)^(B.card-n) * ∏ D ∈ P.erase B, blockW x D

theorem marked_coeff {α : Type} (s : Finset α) (p n : ℕ) (x : α → ℂ) :
    ((if n = 0 then forestSum s p x else 0) + markedTerm s (p+1) n x) =
      (s.card.choose p : ℂ)*((s.card-p).choose n : ℂ) * (∑ i ∈ s, x i)^(s.card-p-n) := by
  have h := congrArg (fun q : Polynomial ℂ => q.coeff n)
    ((marked_poly_split s p x).symm.trans (marked_identity s p x))
  simp only [coeff_add, coeff_C, finsetSum_coeff, coeff_mul_C, coeff_C_mul, coeff_X_add_C_pow] at h
  rw [mul_assoc, mul_comm (↑((s.card-p).choose n) : ℂ), ← h]
  congr 1
  unfold markedTerm
  refine sum_congr rfl fun P _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun B _ => ?_
  by_cases hb : n ≤ B.card
  · rw [ite_eq_left hb, mul_comm (↑(B.card.choose n) : ℂ)]
  · simp [hb, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hb)]

noncomputable def zeroMark {α : Type} (s : Finset α) (p : ℕ) (x : α → ℂ) : ℂ :=
  ∑ P ∈ parts s p, ∑ B ∈ P,
      (∑ i ∈ B, x i)^B.card * ∏ D ∈ P.erase B, blockW x D

theorem zero_as_term {α : Type} (s : Finset α) (p : ℕ) (x : α → ℂ) :
    zeroMark s p x = markedTerm s p 0 x := by simp [zeroMark, markedTerm]

def claim_2 : Prop := ∀ m p : ℕ, 1 ≤ p → p ≤ m+1 → ∀ x : Fin m → ℂ,
    forestSum univ (p-1) x + zeroMark univ p x =
        (m.choose (p-1) : ℂ) * (∑ i, x i)^(m+1-p)

theorem prove_claim_2 : claim_2 := by
  rintro m (_ | p) hp _ x
  · omega
  simpa [zero_as_term] using marked_coeff univ p 0 x

def claim_3 : Prop := ∀ m p n : ℕ, 1 ≤ p → p ≤ m+1 → 1 ≤ n → n ≤ m+1-p →
    ∀ x : Fin m → ℂ, markedTerm univ p n x =
      (m.choose (p-1) : ℂ)*((m+1-p).choose n : ℂ) * (∑ i, x i)^(m+1-p-n)

theorem prove_claim_3 : claim_3 := by
  rintro m (_ | p) n hp _ hn _ x
  · omega
  simpa [show n ≠ 0 by omega] using marked_coeff univ p n x

noncomputable def levelSet {α β : Type} [Fintype α] (f : α → β) (y : β) : Finset α :=
  univ.filter fun i => f i = y

theorem mem_level {α β : Type} [Fintype α] {f : α → β} {y : β} {i : α} :
    i ∈ levelSet f y ↔ f i = y := by simp [levelSet]

noncomputable def fibersOf {α β : Type} [Fintype α] (f : α → β) : Finset (Finset α) :=
  univ.image fun i => levelSet f (f i)

theorem fibers_iff {α β : Type} [Fintype α] {f : α → β} {B : Finset α} :
    B ∈ fibersOf f ↔ ∃ i, B = levelSet f (f i) := by
  simp [fibersOf, eq_comm]

theorem level_unique {α β : Type} [Fintype α] {f : α → β}
    {B : Finset α} (hb : B ∈ fibersOf f) {i : α} (hi : i ∈ B) :
    B = levelSet f (f i) := by
  obtain ⟨j, rfl⟩ := fibers_iff.mp hb
  rw [mem_level.mp hi]

theorem fibers_parts {α β : Type} [Fintype α] (f : α → β) :
    fibersOf f ∈ parts univ (fibersOf f).card := by
  refine parts_spec.mpr ⟨fun _ _ => subset_univ _, rfl, ?_, ?_⟩
  · intro B hb
    obtain ⟨i, rfl⟩ := fibers_iff.mp hb
    exact ⟨i, mem_level.mpr rfl⟩
  · intro i _
    exact ⟨levelSet f (f i), ⟨fibers_iff.mpr ⟨i, rfl⟩, mem_level.mpr rfl⟩,
      fun B hB => level_unique hB.1 hB.2⟩

theorem fibers_bound {α β : Type} [Fintype α] [Fintype β] [Nonempty α] (f : α → β) :
    (fibersOf f).card ∈ Icc 1 (min (Fintype.card α) (Fintype.card β)) := by
  refine mem_Icc.mpr ⟨?_, le_min ?_ ?_⟩
  · let i := Classical.arbitrary α
    exact card_pos.mpr ⟨_, fibers_iff.mpr ⟨i,rfl⟩⟩
  · simpa using parts_le (fibers_parts f)
  · have hs : fibersOf f ⊆ univ.image (levelSet f) := by
      intro B hb
      obtain ⟨i, rfl⟩ := fibers_iff.mp hb
      exact mem_image.mpr ⟨f i, mem_univ _, rfl⟩
    exact (card_le_card hs).trans (card_image_le.trans (le_of_eq card_univ))

noncomputable def blockAt {α : Type} [Fintype α] {p : ℕ} {P : Finset (Finset α)}
    (hP : P ∈ parts univ p) (i : α) : P :=
  let h := ((parts_spec.mp hP).2.2.2 i (mem_univ _)).exists
  ⟨h.choose, h.choose_spec.1⟩

theorem blockAt_mem {α : Type} [Fintype α] {p : ℕ} {P : Finset (Finset α)}
    (hP : P ∈ parts univ p) (i : α) : i ∈ (blockAt hP i).val :=
  ((parts_spec.mp hP).2.2.2 i (mem_univ _)).exists.choose_spec.2

theorem blockAt_iff {α : Type} [Fintype α] {p : ℕ} {P : Finset (Finset α)}
    (hP : P ∈ parts univ p) (i : α) (B : P) : blockAt hP i = B ↔ i ∈ B.val := by
  constructor
  · rintro rfl
    exact blockAt_mem hP i
  · exact fun h => Subtype.ext (part_distinct hP (blockAt hP i).property B.property
      (blockAt_mem hP i) h)

theorem blockAt_onto {α : Type} [Fintype α] {p : ℕ} {P : Finset (Finset α)}
    (hP : P ∈ parts univ p) : Function.Surjective (blockAt hP) := by
  intro B
  obtain ⟨i, hi⟩ := (parts_spec.mp hP).2.2.1 B.val B.property
  exact ⟨i, (blockAt_iff hP i B).mpr hi⟩

theorem blockAt_fibers {α β : Type} [Fintype α] {p : ℕ} {P : Finset (Finset α)}
    (hP : P ∈ parts univ p) (g : P ↪ β) : fibersOf (g ∘ blockAt hP) = P := by
  have he (i : α) : levelSet (g ∘ blockAt hP) (g (blockAt hP i)) = (blockAt hP i).val := by
    ext j
    rw [mem_level, Function.comp_apply, g.injective.eq_iff, blockAt_iff]
  ext B
  rw [fibers_iff]
  constructor
  · rintro ⟨i, rfl⟩
    rw [Function.comp_apply, he]
    exact (blockAt hP i).property
  · intro hb
    obtain ⟨i, hi⟩ := blockAt_onto hP ⟨B,hb⟩
    exact ⟨i, by rw [Function.comp_apply, he, hi]⟩

theorem factor_through_blocks {α β : Type} [Fintype α] {p : ℕ} {P : Finset (Finset α)}
    (hP : P ∈ parts univ p) (f : α → β) (hf : fibersOf f = P) :
    ∃ g : P ↪ β, g ∘ blockAt hP = f := by
  choose r hr using blockAt_onto hP
  have he (B : P) : B.val = levelSet f (f (r B)) :=
    level_unique (hf.symm ▸ B.property) ((blockAt_iff hP _ B).mp (hr B))
  have hinj : Function.Injective (fun B : P => f (r B)) := by
    intro B D h
    apply Subtype.ext
    rw [he B, he D, show f (r B) = f (r D) from h]
  refine ⟨⟨_,hinj⟩, ?_⟩
  funext i
  have h := blockAt_mem hP i
  rw [he] at h
  exact (mem_level.mp h).symm

theorem prod_over_parts {α R : Type} [CommMonoid R] {s : Finset α} {p : ℕ}
    {P : Finset (Finset α)} (hP : P ∈ parts s p) (g : α → R) :
    (∏ B ∈ P, ∏ i ∈ B, g i) = ∏ i ∈ s, g i := by
  have hsub (B : Finset α) (hB : B ∈ P) : (∏ i ∈ B, g i) =
      ∏ i ∈ s, if i ∈ B then g i else 1 := by
    rw [← prod_filter, filter_mem_eq_inter, inter_eq_right.mpr ((parts_spec.mp hP).1 B hB)]
  rw [prod_congr rfl hsub, prod_comm]
  refine prod_congr rfl fun i hi => ?_
  obtain ⟨B, ⟨hb, hiB⟩, hu⟩ := (parts_spec.mp hP).2.2.2 i hi
  rw [prod_eq_single_of_mem B hb, ite_eq_left hiB]
  exact fun D hd hn => ite_eq_right (fun hiD => hn (hu D ⟨hd, hiD⟩))

noncomputable def injectionSum {α β R : Type} [Fintype β] [CommSemiring R]
    (P : Finset (Finset α)) (x : β → R) : R :=
  ∑ g : P ↪ β, ∏ B : P, x (g B) ^ B.val.card

theorem injection_piece {α β R : Type} [Fintype α] [Fintype β] [CommSemiring R]
    {p : ℕ} {P : Finset (Finset α)} (hP : P ∈ parts univ p) (x : β → R) :
    injectionSum P x =
      ∑ f : α → β with fibersOf f = P, ∏ i, x (f i) := by
  unfold injectionSum
  refine sum_bij (fun g _ => g ∘ blockAt hP) ?_ ?_ ?_ ?_
  · exact fun g _ => mem_filter.mpr ⟨mem_univ _, blockAt_fibers hP g⟩
  · intro g _ h _ he
    exact Function.Embedding.ext (fun B => by
      obtain ⟨i, rfl⟩ := blockAt_onto hP B
      exact congrFun he i)
  · intro f hf
    obtain ⟨g,hg⟩ := factor_through_blocks hP f (mem_filter.mp hf).2
    exact ⟨g, mem_univ _, hg⟩
  · intro g _
    rw [← prod_over_parts hP (fun i => x ((g ∘ blockAt hP) i)), ← prod_attach P]
    change (∏ B ∈ P.attach, x (g B) ^ B.val.card) = _
    refine prod_congr rfl fun B _ => ?_
    rw [← prod_const]
    exact prod_congr rfl fun i hi => by rw [Function.comp_apply, (blockAt_iff hP i B).mpr hi]

noncomputable def tupleSum {α β R : Type} [Fintype α] [Fintype β] [CommSemiring R]
    (A : Finset α) (q : ℕ) (x : β → R) : R :=
  ∑ P ∈ parts A q, injectionSum P x

theorem tuple_piece {α β R : Type} [Fintype α] [Fintype β] [CommSemiring R]
    (q : ℕ) (x : β → R) :
    tupleSum (univ : Finset α) q x =
      ∑ f : α → β with (fibersOf f).card = q, ∏ i, x (f i) := by
  have hb : ∀ f ∈ (univ.filter (fun f : α → β => (fibersOf f).card = q)),
      fibersOf f ∈ parts univ q := by
    intro f hf
    rw [← (mem_filter.mp hf).2]
    exact fibers_parts f
  rw [← sum_fiberwise_of_maps_to hb]
  unfold tupleSum
  refine sum_congr rfl fun P hp => ?_
  rw [injection_piece hp, filter_filter]
  have he (f : α → β) : (fibersOf f).card = q ∧ fibersOf f = P ↔ fibersOf f = P :=
    ⟨And.right, fun h => ⟨by rw [h, (parts_spec.mp hp).2.1], h⟩⟩
  simp only [he]

theorem multinomial_blocks {α β R : Type} [Fintype α] [Fintype β] [Nonempty α]
    [CommSemiring R] (x : β → R) :
    (∑ q ∈ Icc 1 (min (Fintype.card α) (Fintype.card β)), tupleSum (univ : Finset α) q x) =
    (∑ b, x b) ^ Fintype.card α := by
  simp_rw [tuple_piece]
  rw [sum_fiberwise_of_maps_to (g := fun f : α → β => (fibersOf f).card)
    (fun f _ => fibers_bound f)]
  have h := Fintype.prod_sum (κ := fun _ : α => β) (fun _ b => x b)
  simpa only [prod_const, card_univ] using h.symm

def consistent_multinomial : Prop := ∀ m n : ℕ, 2 ≤ m → 1 ≤ n → ∀ x : Fin n → ℂ,
    (∑ q ∈ Icc 1 (min (m-1) n), tupleSum (univ : Finset (Fin (m-1))) q x) =
    (∑ j, x j)^(m-1)

theorem prove_consistent_multinomial : consistent_multinomial := by
  intro m n hm _ x
  have : Nonempty (Fin (m-1)) := ⟨⟨0,by omega⟩⟩
  simpa using multinomial_blocks (α := Fin (m-1)) x

def claim_4 : Prop := ∀ m n p : ℕ, 2 ≤ m → 1 ≤ p → ∀ hpn : p ≤ n, ∀ x : Fin n → ℂ,
    (∑ q ∈ Icc 1 (min (m-1) n), tupleSum (univ : Finset (Fin (m-1))) q
      (fun j : Fin p => x (j.castLE hpn))) =
    (∑ j, x j)^(m-1)

theorem refute_claim_4 : ¬ claim_4 := by
  intro h
  have h₁ := h 2 2 1 (by decide) (by decide) (by decide) (fun _ => 1)
  have h₂ := prove_consistent_multinomial 2 1 (by decide) (by decide) (fun _ => 1)
  have hx : (∑ _ : Fin 2, (1 : ℂ))^1 = (∑ _ : Fin 1, (1 : ℂ))^1 := h₁.symm.trans h₂
  norm_num at hx

open Matrix

def leadsToRoot {ι : Type} (f : ι → Option ι) : Prop :=
  ∀ A : Finset ι, A.Nonempty → ∃ i ∈ A, ∀ j ∈ A, f i ≠ some j

def trappedIn {ι : Type} (f : ι → Option ι) (i : ι) : Prop :=
  ∃ A : Finset ι, i ∈ A ∧ ∀ j ∈ A, ∃ k ∈ A, f j = some k

theorem trap_step {ι : Type} (f : ι → Option ι) (i : ι) :
    trappedIn f i ↔ ∃ j, f i = some j ∧ trappedIn f j := by
  constructor
  · rintro ⟨A, hi, hf⟩
    obtain ⟨j,hj,he⟩ := hf _ hi
    exact ⟨j, he, A, hj, hf⟩
  · rintro ⟨j,he,A,hj,hf⟩
    refine ⟨insert i A, mem_insert_self .., fun k hk => ?_⟩
    rcases mem_insert.mp hk with rfl | hh
    · exact ⟨j, mem_insert_of_mem hj, he⟩
    · obtain ⟨b, hb, hd⟩ := hf k hh
      exact ⟨b, mem_insert_of_mem hb, hd⟩

theorem rooted_iff_no_trap {ι : Type} (f : ι → Option ι) :
    leadsToRoot f ↔ ∀ i, ¬ trappedIn f i := by
  constructor
  · rintro h i ⟨A,hi,ha⟩
    obtain ⟨j, hj, hn⟩ := h A ⟨i, hi⟩
    obtain ⟨k, hk, he⟩ := ha j hj
    exact hn k hk he
  · intro h A ha
    by_contra! hn
    obtain ⟨i, hi⟩ := ha
    exact h i ⟨A,hi,hn⟩

theorem no_self_parent {ι : Type} {f : ι → Option ι} (h : leadsToRoot f) (i : ι) :
    f i ≠ some i := by
  simpa using h {i} (singleton_nonempty i)

noncomputable def routeRow {ι : Type} (i : ι) (r : Option ι) (j : ι) : ℂ :=
  (if i = j then 1 else 0) - if r = some j then 1 else 0

noncomputable def routeMatrix {ι : Type} (f : ι → Option ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j => routeRow i (f i) j

theorem route_dot {ι : Type} [Fintype ι] (f : ι → Option ι) (v : ι → ℂ) (i : ι) :
    (routeMatrix f *ᵥ v) i = v i - (f i).elim 0 v := by
  change (∑ j, routeRow i (f i) j * v j) = _
  cases he : f i with
  | none => simp [routeRow, ite_mul]
  | some b => simp [routeRow, sub_mul, ite_mul]

theorem det_trapped {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → Option ι}
    (h : ¬ leadsToRoot f) : (routeMatrix f).det = 0 := by
  rw [rooted_iff_no_trap] at h
  push Not at h
  obtain ⟨k,hk⟩ := h
  let v : ι → ℂ := fun i => if trappedIn f i then 1 else 0
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v, fun e => ?_, ?_⟩
  · have hk' := congrFun e k
    simp [v, hk] at hk'
  · ext i
    rw [route_dot]
    cases he : f i with
    | none =>
      have hn : ¬ trappedIn f i := by rw [trap_step, he]; simp
      simp [v, hn]
    | some b =>
      have hh : trappedIn f i ↔ trappedIn f b := by rw [trap_step, he]; simp
      simp [v, hh]

theorem det_rooted {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → Option ι}
    (h : leadsToRoot f) : (routeMatrix f).det = 1 := by
  rw [Matrix.det_apply', sum_eq_single_of_mem 1 (mem_univ _)]
  · simp [routeMatrix, routeRow, no_self_parent h]
  intro σ _ hne
  have hs : σ.support.Nonempty :=
    nonempty_iff_ne_empty.mpr (mt Equiv.Perm.support_eq_empty_iff.mp hne)
  obtain ⟨b, hb, hout⟩ := h σ.support hs
  obtain ⟨i,rfl⟩ := σ.surjective b
  have hi := Equiv.Perm.apply_mem_support.mp hb
  have hz : routeMatrix f (σ i) i = 0 := by
    simp [routeMatrix, routeRow, hout i hi, Equiv.Perm.mem_support.mp hi]
  rw [prod_eq_zero (f := fun j => routeMatrix f (σ j) j) (mem_univ i) hz, mul_zero]

theorem det_route {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → Option ι) :
    (routeMatrix f).det = if leadsToRoot f then 1 else 0 := by
  split
  · exact det_rooted ‹_›
  · exact det_trapped ‹_›

theorem direct_det {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    M.det = ∑ σ : Equiv.Perm ι,
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M i (σ.symm i) := by
  rw [Matrix.det_apply']
  refine sum_congr rfl fun σ _ => ?_
  rw [← Equiv.prod_comp σ (fun i => M i (σ.symm i))]
  simp

theorem row_expansion {ι : Type} [Fintype ι] [DecidableEq ι]
    {δ : ι → Type} [∀ i, Fintype (δ i)] (r : (i : ι) → δ i → Option ι)
    (w : (i : ι) → δ i → ℂ) :
    (Matrix.of fun i j => ∑ d : δ i, w i d * routeRow i (r i d) j).det =
    ∑ d : (i : ι) → δ i, if leadsToRoot (fun i => r i (d i)) then
        ∏ i, w i (d i) else 0 := by
  trans ∑ d : (i : ι) → δ i, (∏ i, w i (d i)) *
    (routeMatrix fun i => r i (d i)).det
  · simp only [direct_det, of_apply, Fintype.prod_sum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => sum_congr rfl fun σ _ => ?_
    simp only [routeMatrix, of_apply, prod_mul_distrib]
    ring
  · exact sum_congr rfl fun d _ => by rw [det_route]; split <;> simp

def upperLink {ι : Type} (f : ι → Option ι) (parent child : Option ι) : Prop :=
  ∃ i, child = some i ∧ f i = parent

theorem upper_wf {ι : Type} [Fintype ι] {f : ι → Option ι} (h : leadsToRoot f) :
    WellFounded (upperLink f) := by
  apply WellFounded.wellFounded_iff_has_min.mpr
  intro A ha
  by_cases ht : none ∈ A
  · exact ⟨none, ht, fun _ _ ⟨_,hne,_⟩ => by cases hne⟩
  let S := univ.filter fun i => some i ∈ A
  have hs : S.Nonempty := by
    obtain ⟨_ | i, hi⟩ := ha
    · exact (ht hi).elim
    · exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨i, hi, he⟩ := h S hs
  refine ⟨some i, (mem_filter.mp hi).2, ?_⟩
  rintro (_ | j) hj ⟨k, hk, hf⟩
  · exact ht hj
  · cases hk
    exact he j (mem_filter.mpr ⟨mem_univ _, hj⟩) hf

theorem upper_heights {ι : Type} [Fintype ι] {f : ι → Option ι} (h : leadsToRoot f) :
    ∃ d : Option ι → Ordinal.{0}, ∀ i, d (f i) < d (some i) := by
  have hw : WellFounded (upperLink f) := upper_wf h
  exact ⟨WellFounded.rank (upperLink f), fun i =>
    WellFounded.rank_lt_of_rel (show upperLink f (f i) (some i) from ⟨i,rfl,rfl⟩)⟩

def upwardGraph {V : Type} (R : V → V → Prop) (hir : ∀ i, ¬ R i i) : SimpleGraph V where
  Adj i j := R i j ∨ R j i
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun i h => h.elim (hir i) (hir i)⟩

theorem upward_forest {V : Type} {R : V → V → Prop} (hir : ∀ i, ¬ R i i)
    (hu : ∀ i j k, R i j → R i k → j = k)
    (d : V → Ordinal.{0}) (hd : ∀ i j, R i j → d j < d i) :
    (upwardGraph R hir).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_free_cycleGraph]
  rintro (_ | _ | _ | n) hn ⟨c⟩
  · omega
  · omega
  · omega
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun i => d (c.toHom i)) univ_nonempty
  have hz (j : Fin (n+3)) (hj : j ∈ (SimpleGraph.cycleGraph (n+3)).neighborFinset i) :
      R (c.toHom i) (c.toHom j) := by
    have hm := c.toHom.map_rel (show (SimpleGraph.cycleGraph (n+3)).Adj i j from by simpa using hj)
    exact (show R _ _ ∨ R _ _ from hm).resolve_right
      (fun h => (not_lt.mpr (hi j (mem_univ _))) (hd _ _ h))
  have he : ((SimpleGraph.cycleGraph (n+3)).neighborFinset i).card ≤ 1 :=
    card_le_one.mpr fun j hj k hk => c.injective' (hu _ _ _ (hz j hj) (hz k hk))
  rw [← SimpleGraph.degree, SimpleGraph.cycleGraph_degree_three_le] at he
  omega

theorem link_ne {ι : Type} {f : ι → Option ι} (h : leadsToRoot f)
    (i : Option ι) : ¬ upperLink f i i := by
  rintro ⟨j, rfl, h'⟩
  exact no_self_parent h _ h'

def reduced {ι : Type} {f : ι → Option ι} (h : leadsToRoot f) :
    SimpleGraph (Option ι) :=
  upwardGraph (fun i j => upperLink f j i) (link_ne h)

theorem to_the_root {ι : Type} [Fintype ι] {f : ι → Option ι} (h : leadsToRoot f)
    (i : Option ι) : (reduced h).Reachable i none := by
  induction i using (upper_wf h).induction with
  | h i ih =>
    cases i with
    | none => exact SimpleGraph.Reachable.refl _
    | some j =>
      have hj : upperLink f (f j) (some j) := ⟨j,rfl,rfl⟩
      have ha : (reduced h).Adj (some j) (f j) := Or.inl hj
      exact ha.reachable.trans (ih (f j) hj)

theorem reduced_tree {ι : Type} [Fintype ι] {f : ι → Option ι} (h : leadsToRoot f) :
    (reduced h).IsTree := by
  obtain ⟨d,hd⟩ := upper_heights h
  refine ⟨⟨fun i j => (to_the_root h i).trans (to_the_root h j).symm⟩,
    upward_forest (R := fun i j => upperLink f j i) (link_ne h) ?_ d ?_⟩
  · rintro i j k ⟨b,rfl,rfl⟩ ⟨c,hc,rfl⟩
    cases hc
    rfl
  · rintro i j ⟨b,rfl,rfl⟩
    exact hd b

abbrev Site {ι : Type} (v : Option ι → ℕ) := Σ b : Option ι, Fin (v b)

abbrev TipSet (m : ℕ) := {T : Finset (Fin m) // T.Nonempty}

abbrev Branch {ι : Type} (v : Option ι → ℕ) (i : ι) := Site v × TipSet (v (some i))

abbrev Branches {ι : Type} (v : Option ι → ℕ) := (i : ι) → Branch v i

def target {ι : Type} {v : Option ι → ℕ} (D : Branches v) (i : ι) : Option ι :=
  (D i).1.1

abbrev ForestCode {ι : Type} (v : Option ι → ℕ) :=
  {D : Branches v // leadsToRoot (target D)}

def joinsUp {ι : Type} {v : Option ι → ℕ} (D : Branches v) (s t : Site v) : Prop :=
  ∃ i, ∃ k ∈ (D i).2.val, s = (⟨some i, k⟩ : Site v) ∧ (D i).1 = t

theorem joins_blocks {ι : Type} {v : Option ι → ℕ} {D : Branches v}
    {s t : Site v} (h : joinsUp D s t) : upperLink (target D) t.1 s.1 := by
  obtain ⟨i,k,_,rfl,rfl⟩ := h
  exact ⟨i,rfl,rfl⟩

theorem joins_iff {ι : Type} {v : Option ι → ℕ} (D : Branches v)
    (i : ι) (k : Fin (v (some i))) (t : Site v) :
    joinsUp D ⟨some i,k⟩ t ↔ k ∈ (D i).2.val ∧ (D i).1 = t := by
  constructor
  · rintro ⟨j,l,hl,hk,ht⟩
    cases hk
    exact ⟨hl,ht⟩
  · exact fun h => ⟨i,k,h.1,rfl,h.2⟩

theorem joins_irrefl {ι : Type} {v : Option ι → ℕ} {D : Branches v}
    (h : leadsToRoot (target D)) (s : Site v) : ¬ joinsUp D s s :=
  fun he => link_ne h _ (joins_blocks he)

def decodeForest {ι : Type} {v : Option ι → ℕ} {D : Branches v}
    (h : leadsToRoot (target D)) : SimpleGraph (Site v) :=
  upwardGraph (joinsUp D) (joins_irrefl h)

theorem actual_forest {ι : Type} [Fintype ι] {v : Option ι → ℕ} {D : Branches v}
    (h : leadsToRoot (target D)) : (decodeForest h).IsAcyclic := by
  obtain ⟨d,hd⟩ := upper_heights h
  refine upward_forest (joins_irrefl h) ?_ (fun s => d s.1) ?_
  · rintro _ _ t ⟨i,k,_,rfl,rfl⟩ ht
    exact ((joins_iff D _ _ _).mp ht).2
  · rintro _ _ ⟨i,k,_,rfl,rfl⟩
    exact hd i

theorem code_projection {ι : Type} {v : Option ι → ℕ} {D : Branches v}
    (h : leadsToRoot (target D)) (i j : Option ι) :
    (reduced h).Adj i j ↔
      ∃ s t : Site v, s.1 = i ∧ t.1 = j ∧ (decodeForest h).Adj s t := by
  constructor
  · rintro (⟨b,rfl,rfl⟩ | ⟨b,rfl,rfl⟩)
    · obtain ⟨k,hk⟩ := (D b).2.property
      exact ⟨⟨some b,k⟩, (D b).1,rfl,rfl,Or.inl ⟨b,k,hk,rfl,rfl⟩⟩
    · obtain ⟨k,hk⟩ := (D b).2.property
      exact ⟨(D b).1,⟨some b,k⟩,rfl,rfl,Or.inr ⟨b,k,hk,rfl,rfl⟩⟩
  · rintro ⟨s,t,rfl,rfl,hst⟩
    exact Or.imp joins_blocks joins_blocks hst

theorem reverse_excluded {ι : Type} [Fintype ι] {f : ι → Option ι}
    (h : leadsToRoot f) {i j : Option ι} (he : upperLink f i j) : ¬ upperLink f j i := by
  obtain ⟨d,hd⟩ := upper_heights h
  have hl (b c : Option ι) : upperLink f b c → d b < d c := by
    rintro ⟨k,rfl,rfl⟩
    exact hd k
  exact fun h' => (hl _ _ he).asymm (hl _ _ h')

theorem orientation_unique {ι : Type} [Fintype ι] {f g : ι → Option ι}
    (h : leadsToRoot f) (h' : leadsToRoot g)
    (he : ∀ i j, (reduced h).Adj i j → (reduced h').Adj i j) : f = g := by
  have ha (i : Option ι) : ∀ b, upperLink f b i → upperLink g b i := by
    induction i using (upper_wf h).induction with
    | h i ih =>
      intro b hb
      rcases he _ _ (Or.inl hb) with hu | hu
      · exact hu
      · obtain ⟨j,rfl,hj⟩ := hu
        have hnext : upperLink f (f j) (some j) := ⟨j,rfl,rfl⟩
        have hback := ih _ hb _ hnext
        obtain ⟨k,hk,hg⟩ := hback
        cases hk
        subst i
        rw [hg] at hb
        exact (reverse_excluded h hb hnext).elim
  funext i
  obtain ⟨j,hj,hg⟩ := ha (some i) (f i) ⟨i,rfl,rfl⟩
  cases hj
  exact hg.symm

def asGraph {ι : Type} {v : Option ι → ℕ} (D : ForestCode v) : SimpleGraph (Site v) :=
  decodeForest D.property

theorem code_orient {ι : Type} [Fintype ι] {v : Option ι → ℕ} {D : Branches v}
    (h : leadsToRoot (target D)) {s t : Site v}
    (e : upperLink (target D) t.1 s.1) (a : (decodeForest h).Adj s t) :
    joinsUp D s t :=
  Or.resolve_right a fun b => reverse_excluded h e (joins_blocks b)

theorem graph_injective {ι : Type} [Fintype ι] (v : Option ι → ℕ) :
    Function.Injective (asGraph (v := v)) := by
  rintro ⟨D,h⟩ ⟨E,h'⟩ he
  change decodeForest h = decodeForest h' at he
  have hf : target D = target E := by
    refine orientation_unique h h' fun i j hij => ?_
    rw [code_projection, ← he, ← code_projection]
    exact hij
  have heq (s t : Site v) : joinsUp D s t ↔ joinsUp E s t := by
    constructor
    · intro hm
      have hd := joins_blocks hm
      rw [hf] at hd
      apply code_orient h' hd
      rw [← he]
      exact Or.inl hm
    · intro hm
      have hd := joins_blocks hm
      rw [← hf] at hd
      apply code_orient h hd
      rw [he]
      exact Or.inl hm
  apply Subtype.ext
  change D = E
  funext i
  obtain ⟨k,hk⟩ := (D i).2.property
  have hw := (joins_iff E i k (D i).1).mp ((heq _ _).mp
    ((joins_iff D i k (D i).1).mpr ⟨hk,rfl⟩))
  apply Prod.ext hw.2.symm
  apply Subtype.ext
  ext j
  simpa only [joins_iff, hw.2, and_true] using heq ⟨some i,j⟩ (D i).1

def rootForest {ι : Type} {v : Option ι → ℕ} (G : SimpleGraph (Site v)) : Prop :=
  G.IsAcyclic ∧ (∃ f : ι → Option ι, ∃ h : leadsToRoot f,
    (reduced h).IsTree ∧
    (∀ i j, (reduced h).Adj i j ↔
      ∃ s t : Site v, s.1 = i ∧ t.1 = j ∧ G.Adj s t) ∧
    ∀ i : ι, ∃ y : Site v, y.1 = f i ∧ ∀ s t : Site v,
      s.1 = some i → t.1 = f i → G.Adj s t → t = y)

theorem code_valid {ι : Type} [Fintype ι] {v : Option ι → ℕ} (D : ForestCode v) :
    rootForest (asGraph D) := by
  obtain ⟨D,h⟩ := D
  refine ⟨actual_forest h, target D, h, reduced_tree h, code_projection h, ?_⟩
  intro i
  refine ⟨(D i).1,rfl,?_⟩
  rintro ⟨b,k⟩ t hs ht hadj
  cases hs
  exact ((joins_iff D i k t).mp (code_orient h ⟨i,rfl,ht.symm⟩ hadj)).2.symm

theorem graph_onto {ι : Type} {v : Option ι → ℕ} {G : SimpleGraph (Site v)}
    (hG : rootForest G) : ∃ D : ForestCode v, asGraph D = G := by
  obtain ⟨_,f,hf,_,hp,hy⟩ := hG
  choose y hy using hy
  let ends (i : ι) := univ.filter fun k => G.Adj (⟨some i,k⟩ : Site v) (y i)
  have hn (i : ι) : (ends i).Nonempty := by
    have ha : (reduced hf).Adj (some i) (f i) := Or.inl ⟨i,rfl,rfl⟩
    obtain ⟨⟨b,k⟩,t,hb,ht,hst⟩ := (hp _ _).mp ha
    cases hb
    have ht' := (hy i).2 _ _ rfl ht hst
    exact ⟨k,mem_filter.mpr ⟨mem_univ _, ht' ▸ hst⟩⟩
  let D : Branches v := fun i => (y i, ⟨ends i, hn i⟩)
  have he : target D = f := funext fun i => (hy i).1
  have hd : leadsToRoot (target D) := he.symm ▸ hf
  have ha (s t : Site v) (h : joinsUp D s t) : G.Adj s t := by
    obtain ⟨i,k,hk,rfl,rfl⟩ := h
    exact (mem_filter.mp (show k ∈ ends i from hk)).2
  have hb (s t : Site v) (h : upperLink f t.1 s.1) (he' : G.Adj s t) :
      joinsUp D s t := by
    obtain ⟨b,k⟩ := s
    obtain ⟨i,hi,hf'⟩ := h
    cases hi
    have ht := (hy i).2 _ _ rfl hf'.symm he'
    subst t
    exact ⟨i,k,mem_filter.mpr ⟨mem_univ _,he'⟩,rfl,rfl⟩
  refine ⟨⟨D,hd⟩, SimpleGraph.ext ?_⟩
  funext s t
  apply propext
  constructor
  · rintro (h | h)
    · exact ha _ _ h
    · exact (ha _ _ h).symm
  · intro h
    rcases (hp s.1 t.1).mpr ⟨s,t,rfl,rfl,h⟩ with h' | h'
    · exact Or.inl (hb _ _ h' h)
    · exact Or.inr (hb _ _ h' h.symm)

noncomputable def graphEquiv {ι : Type} [Fintype ι] (v : Option ι → ℕ) :
    ForestCode v ≃ {G : SimpleGraph (Site v) // rootForest G} :=
  Equiv.ofBijective (fun D => ⟨asGraph D, code_valid D⟩)
    ⟨fun _ _ he => graph_injective v (congrArg Subtype.val he),
      fun ⟨_,h⟩ => by
        obtain ⟨D,hd⟩ := graph_onto h
        exact ⟨D,Subtype.ext hd⟩⟩

noncomputable def rhoForest (b : ℕ) (x : ℂ) : ℂ := (1+x)^b-1

theorem tip_sum (m : ℕ) (x : ℂ) :
    (∑ T : TipSet m, x ^ T.val.card) = rhoForest m x := by
  have h : (∑ T : Finset (Fin m), x ^ T.card) = (1+x)^m := by
    simpa using (prod_one_add (s := univ) (f := fun _ : Fin m => x)).symm
  have he : (univ.erase (∅ : Finset (Fin m))) =
      univ.filter (fun T => T.Nonempty) := by
    ext T
    simp [nonempty_iff_ne_empty]
  rw [← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin m))), he, sum_subtype _
    (show ∀ T : Finset (Fin m), T ∈ (univ.filter fun T => T.Nonempty) ↔ T.Nonempty by simp)] at h
  simp only [card_empty,pow_zero] at h
  unfold rhoForest
  rw [← h]
  ring

abbrev Blocks (k n : ℕ) := Fin k ⊕ Fin n

def counts {k : ℕ} (n : ℕ) (v : Option (Fin k) → ℕ) : Option (Blocks k n) → ℕ
  | none => v none
  | some (.inl i) => v (some i)
  | some (.inr _) => 1

def isOld {k n : ℕ} : Option (Blocks k n) → Prop
  | none => True
  | some (.inl _) => True
  | some (.inr _) => False

noncomputable def lineRate {k n : ℕ} (l a : ℂ) (i : Blocks k n)
    (b : Option (Blocks k n)) : ℂ :=
  if isOld (some i) ∨ isOld b then l else a

noncomputable def marker {k n : ℕ} (z : ℂ) (i : Blocks k n)
    (b : Option (Blocks k n)) : ℂ :=
  if isOld (some i) ∧ isOld b then z else 1

noncomputable def twigMass {k n : ℕ} (v : Option (Fin k) → ℕ) (l a z : ℂ)
    (i : Blocks k n) (d : Branch (counts n v) i) : ℂ :=
  marker z i d.1.1 * lineRate l a i d.1.1 ^ d.2.val.card

noncomputable def treeWeight {k : ℕ} (n : ℕ) (v : Option (Fin k) → ℕ)
    (l a z : ℂ) : ℂ :=
  ∑ D : ForestCode (counts n v), ∏ i, twigMass v l a z i (D.val i)

theorem weight_det {k : ℕ} (n : ℕ) (v : Option (Fin k) → ℕ)
    (l a z : ℂ) :
    treeWeight n v l a z =
      (Matrix.of fun i j : Blocks k n =>
        ∑ d : Branch (counts n v) i, twigMass v l a z i d * routeRow i d.1.1 j).det := by
  let bad := fun D : Branches (counts n v) => leadsToRoot (target D)
  have h := row_expansion (δ := Branch (counts n v)) (fun _ d => d.1.1)
    (fun i d => twigMass v l a z i d)
  rw [h]
  have he : ∀ D : Branches (counts n v), D ∈ univ.filter bad ↔ bad D := by simp
  unfold treeWeight
  rw [← sum_subtype _ he (fun D => ∏ i, twigMass v l a z i (D i)), sum_filter]
  rfl

noncomputable def entryTotal {k n : ℕ} (v : Option (Fin k) → ℕ)
    (l a z : ℂ) (i : Blocks k n) (b : Option (Blocks k n)) : ℂ :=
  counts n v b * (marker z i b * rhoForest (counts n v (some i)) (lineRate l a i b))

theorem aggregate {k n : ℕ} (v : Option (Fin k) → ℕ) (l a z : ℂ)
    (i j : Blocks k n) :
    (∑ d : Branch (counts n v) i, twigMass v l a z i d * routeRow i d.1.1 j) =
    ∑ b, entryTotal v l a z i b * routeRow i b j := by
  rw [Fintype.sum_prod_type, Fintype.sum_sigma]
  refine sum_congr rfl fun b _ => ?_
  simp only [twigMass, ← sum_mul, ← mul_sum, tip_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, entryTotal, mul_assoc]

theorem route_total {ι : Type} [Fintype ι] (i j : ι) (f : Option ι → ℂ) :
    (∑ b, f b * routeRow i b j) =
      (if i = j then ∑ b, f b else 0) - f (some j) := by
  simp only [routeRow, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero,
    sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true]

noncomputable def childScale {k n : ℕ} (v : Option (Fin k) → ℕ) (l : ℂ) :
    Blocks k n → ℂ
  | .inl i => rhoForest (v (some i)) l
  | .inr _ => 1

noncomputable def insideRate {k n : ℕ} (l z : ℂ) : Blocks k n → ℂ
  | .inl _ => z
  | .inr _ => l

noncomputable def outsideRate {k n : ℕ} (a : ℂ) : Blocks k n → ℂ
  | .inl _ => 1
  | .inr _ => a

noncomputable def linkTotal {k n : ℕ} (v : Option (Fin k) → ℕ)
    (l a z : ℂ) (i : Blocks k n) : Option (Blocks k n) → ℂ
  | none => insideRate l z i * v none
  | some (.inl b) => insideRate l z i * v (some b)
  | some (.inr _) => outsideRate a i

theorem entry_factor {k n : ℕ} (v : Option (Fin k) → ℕ)
    (l a z : ℂ) (i : Blocks k n) (b : Option (Blocks k n)) :
    entryTotal v l a z i b = childScale v l i * linkTotal v l a z i b := by
  rcases i with i | i <;> rcases b with _ | (j | j) <;>
    simp [entryTotal, linkTotal, insideRate, outsideRate, childScale, counts, marker,
      isOld, lineRate, rhoForest] <;> ring

def restV {k : ℕ} (v : Option (Fin k) → ℕ) : ℕ := ∑ i : Fin k, v (some i)

def totalV {k : ℕ} (v : Option (Fin k) → ℕ) : ℕ := v none + restV v

noncomputable def diagW {k n : ℕ} (S T : ℂ) : Blocks k n → ℂ
  | .inl _ => S
  | .inr _ => T

theorem all_links {k n : ℕ} (v : Option (Fin k) → ℕ) (l a z : ℂ) (i : Blocks k n) :
    (∑ b, linkTotal v l a z i b) =
    diagW (z * totalV v + n) (l * totalV v + n*a) i := by
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  rcases i with i|i <;>
    simp only [linkTotal, insideRate, outsideRate, diagW, totalV, restV,
      Nat.cast_add, Nat.cast_sum, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] <;> ring

noncomputable def smallM {k : ℕ} (n : ℕ) (v : Option (Fin k) → ℕ)
    (l a z : ℂ) : Matrix (Blocks k n) (Blocks k n) ℂ :=
  Matrix.of fun i j => (if i = j then diagW (z * totalV v + n) (l * totalV v + n*a) i else 0)
                        - linkTotal v l a z i (some j)

noncomputable def allRho {k : ℕ} (v : Option (Fin k) → ℕ) (l : ℂ) : ℂ :=
  ∏ i : Fin k, rhoForest (v (some i)) l

theorem core_det {k : ℕ} (n : ℕ) (v : Option (Fin k) → ℕ) (l a z : ℂ) :
    treeWeight n v l a z = allRho v l * (smallM n v l a z).det := by
  have hprod : (∏ i : Blocks k n, childScale v l i) = allRho v l := by
    rw [Fintype.prod_sum_type]
    simp [childScale, allRho]
  rw [weight_det, ← hprod, ← Matrix.det_mul_column]
  congr 1
  ext i j
  simp only [of_apply, aggregate, route_total, entry_factor, ← mul_sum, all_links,
    smallM, mul_sub, mul_ite, mul_zero]

noncomputable def leftPair {k n : ℕ} (l a z S T : ℂ) : Matrix (Blocks k n) (Fin 2) ℂ :=
  Matrix.of fun i b =>
    if b = 0 then insideRate l z i / diagW S T i else outsideRate a i / diagW S T i

noncomputable def rightPair {k : ℕ} (n : ℕ) (v : Option (Fin k) → ℕ) :
    Matrix (Fin 2) (Blocks k n) ℂ :=
  Matrix.of fun b j => match j with
    | .inl i => if b = 0 then (v (some i) : ℂ) else 0
    | .inr _ => if b = 0 then 0 else 1

theorem collapse_rows {k n : ℕ} (v : Option (Fin k) → ℕ) (l a z S T : ℂ)
    (hs : S ≠ 0) (ht : T ≠ 0) (i j : Blocks k n) :
    diagW S T i * (leftPair l a z S T * rightPair n v) i j = linkTotal v l a z i (some j) := by
  have hd : diagW S T i ≠ 0 := by cases i <;> assumption
  rcases j with j | j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, leftPair, rightPair, linkTotal] <;>
    field_simp

theorem collapse_small {k : ℕ} (n : ℕ) (v : Option (Fin k) → ℕ)
    (l a z : ℂ) (hs : z * totalV v + n ≠ 0) (ht : l * totalV v + n*a ≠ 0) :
    let S := z * totalV v + n
    let T := l * totalV v + n*a
    smallM n v l a z =
      diagonal (diagW S T) * (1 - leftPair l a z S T * rightPair n v) := by
  dsimp only
  ext i j
  rw [diagonal_mul, Matrix.sub_apply, mul_sub, collapse_rows v l a z _ _ hs ht i j]
  simp [Matrix.one_apply, smallM, mul_ite]

theorem second_product {k : ℕ} (n : ℕ) (v : Option (Fin k) → ℕ) (l a z S T : ℂ) :
    rightPair n v * leftPair l a z S T =
      !![(restV v : ℂ)*(z/S), (restV v : ℂ)*(1/S); (n : ℂ)*(l/T), (n : ℂ)*(a/T)] := by
  ext i j
  erw [Matrix.mul_apply, Fintype.sum_sum_type]
  fin_cases i <;> fin_cases j <;>
    simp [rightPair, leftPair, diagW, insideRate, outsideRate,
      restV, ← sum_mul, nsmul_eq_mul]

theorem pair_det {k : ℕ} (n : ℕ) (v : Option (Fin k) → ℕ)
    (l a z : ℂ) (hs : z * totalV v + n ≠ 0) (ht : l * totalV v + n*a ≠ 0) :
    let S := z * totalV v + n
    let T := l * totalV v + n*a
    (1 - rightPair n v * leftPair l a z S T : Matrix (Fin 2) (Fin 2) ℂ).det = l * v none / T := by
  dsimp only
  erw [second_product]
  rw [Matrix.det_fin_two]
  simp
  have ht' : (totalV v : ℂ) * l + n*a ≠ 0 := by rw [mul_comm]; exact ht
  field_simp [hs,ht,ht']
  unfold totalV
  push_cast
  ring

theorem collapsed_weight {k : ℕ} (n : ℕ) (v : Option (Fin k) → ℕ)
    (l a z : ℂ) (hs : z * totalV v + n ≠ 0) (ht : l * totalV v + n*a ≠ 0) :
    treeWeight n v l a z =
      l * v none * allRho v l * (z * totalV v + n)^k *
        (l * totalV v + n*a)^n / (l * totalV v + n*a) := by
  rw [core_det, collapse_small n v l a z hs ht, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_one_sub_mul_comm]
  erw [pair_det n v l a z hs ht]
  rw [Fintype.prod_sum_type]
  simp only [diagW, prod_const, card_univ, Fintype.card_fin]
  ring

noncomputable def Nm {k : ℕ} (v : Option (Fin k) → ℕ) : ℕ :=
  Nat.card {G : SimpleGraph (Site (counts 0 v)) // rootForest G}

theorem count_specialization {k : ℕ} (v : Option (Fin k) → ℕ) :
    (Nm v : ℂ) = treeWeight 0 v 1 1 1 := by
  rw [Nm, ← Nat.card_congr (graphEquiv (counts 0 v)), Nat.card_eq_fintype_card]
  simp [treeWeight, twigMass, marker, lineRate]

theorem no_empty_anchor {ι : Type} [Fintype ι] [Nonempty ι] {v : Option ι → ℕ}
    (h : v none = 0) : IsEmpty (ForestCode v) := by
  constructor
  rintro ⟨D,hD⟩
  obtain ⟨i,_,hi⟩ := hD univ univ_nonempty
  have he : target D i = none := by
    cases hx : target D i with
    | none => rfl
    | some j => exact (hi j (mem_univ _) hx).elim
  have hpos : 0 < v (target D i) := Nat.zero_lt_of_lt (D i).1.2.isLt
  rw [he,h] at hpos
  omega

theorem one_anchor {k : ℕ} (v : Option (Fin k) → ℕ) (hv : totalV v ≠ 0) :
    (Nm v : ℂ) = (v none : ℂ)*(totalV v : ℂ)^((k : ℤ)-1) * allRho v 1 := by
  have hn : (totalV v : ℂ) ≠ 0 := by exact_mod_cast hv
  have hs : (1 : ℂ)*totalV v + (0 : ℕ) ≠ 0 := by simpa using hn
  have ht : (1 : ℂ)*totalV v + (0 : ℕ)*1 ≠ 0 := by simpa using hn
  rw [count_specialization, collapsed_weight 0 v 1 1 1 hs ht, zpow_sub_one₀ hn, zpow_natCast]
  simp only [one_mul, Nat.cast_zero, mul_one, add_zero, pow_zero]
  ring

def claim_5 : Prop := ∀ (k : ℕ) (v : Option (Fin k) → ℕ), 0 < k ∨ 0 < totalV v →
    (Nm v : ℂ) = (v none : ℂ)*(totalV v : ℂ)^((k : ℤ)-1) *
      ∏ i : Fin k, ((2 : ℂ)^v (some i)-1)

theorem prove_claim_5 : claim_5 := by
  intro k v hk
  by_cases ht : totalV v = 0
  · have hp : 0 < k := by omega
    have h : v none = 0 := by unfold totalV at ht; omega
    have : Nonempty (Blocks k 0) := ⟨Sum.inl ⟨0,hp⟩⟩
    have : IsEmpty (ForestCode (counts 0 v)) := no_empty_anchor h
    rw [count_specialization]
    simp [h, treeWeight]
  · rw [one_anchor v ht]
    norm_num [allRho, rhoForest]

noncomputable def plainMass {k n : ℕ} {v : Option (Fin k) → ℕ}
    (l a : ℂ) (D : ForestCode (counts n v)) : ℂ :=
  ∏ i, lineRate l a i (target D.val i) ^ (D.val i).2.val.card

noncomputable def Qn {k : ℕ} (n : ℕ) (v : Option (Fin k) → ℕ)
    (l a : ℂ) : ℂ := ∑ D : ForestCode (counts n v), plainMass l a D

def separateOld {k n : ℕ} {v : Option (Fin k) → ℕ}
    (D : ForestCode (counts n v)) : Prop :=
  ∀ s t : Site (counts n v), isOld s.1 → isOld t.1 → ¬ (asGraph D).Adj s t

noncomputable def Qsep {k : ℕ} (n : ℕ) (v : Option (Fin k) → ℕ)
    (l a : ℂ) : ℂ :=
  ∑ D : ForestCode (counts n v) with separateOld D, plainMass l a D

theorem sep_targets {k n : ℕ} {v : Option (Fin k) → ℕ}
    (D : ForestCode (counts n v)) :
    separateOld D ↔ ∀ i, ¬(isOld (some i) ∧ isOld (target D.val i)) := by
  constructor
  · rintro h i ⟨hi,hj⟩
    obtain ⟨b,hb⟩ := (D.val i).2.property
    exact h ⟨some i,b⟩ (D.val i).1 hi hj (Or.inl ⟨i,b,hb,rfl,rfl⟩)
  · intro h s t hs ht hadj
    rcases hadj with ⟨i,b,_,rfl,rfl⟩ | ⟨i,b,_,rfl,rfl⟩
    · exact h i ⟨hs,ht⟩
    · exact h i ⟨ht,hs⟩

theorem count_unrestricted {k : ℕ} (n : ℕ) (v : Option (Fin k) → ℕ) (l a : ℂ) :
    Qn n v l a = treeWeight n v l a 1 := by
  simp [Qn, plainMass, treeWeight, twigMass, marker, target]

theorem count_restricted {k : ℕ} (n : ℕ) (v : Option (Fin k) → ℕ) (l a : ℂ) :
    Qsep n v l a = treeWeight n v l a 0 := by
  rw [Qsep, treeWeight, sum_filter]
  refine sum_congr rfl fun D _ => ?_
  rw [sep_targets]
  split
  next h =>
    refine prod_congr rfl fun i _ => ?_
    have he : ¬(isOld (some i) ∧ isOld (D.val i).1.1) := h i
    simp [twigMass, marker, he, target]
  next h =>
    push Not at h
    obtain ⟨i,hi,hj⟩ := h
    symm
    apply prod_eq_zero (mem_univ i)
    simp [twigMass, marker, hi, show isOld (D.val i).1.1 from hj]

theorem pos_rate {k : ℕ} {n : ℕ} (v : Option (Fin k) → ℕ) (hn : 0 < n ∨ 0 < totalV v)
    {l a : ℝ} (hl : 0 < l) (ha : 0 < a) :
    (l : ℂ) * totalV v + n*a ≠ 0 := by
  have hp : 0 < l * totalV v + n*a := by
    rcases hn with hn|hn <;> positivity
  exact_mod_cast (ne_of_gt hp)

abbrev TipIndices {ι : Type} {v : Option ι → ℕ} (D : ForestCode v) :=
  Σ i : ι, ↥(D.val i).2.val

def childVertex {ι : Type} {v : Option ι → ℕ} (D : ForestCode v)
    (x : TipIndices D) : Site v := ⟨some x.1, x.2.val⟩

def actualEdge {ι : Type} {v : Option ι → ℕ} (D : ForestCode v)
    (x : TipIndices D) : Sym2 (Site v) := s(childVertex D x, (D.val x.1).1)

theorem tip_joins {ι : Type} {v : Option ι → ℕ} (D : ForestCode v)
    (x : TipIndices D) : joinsUp D.val (childVertex D x) (D.val x.1).1 :=
  ⟨x.1,x.2.val,x.2.property,rfl,rfl⟩

theorem distinct_tips {ι : Type} [Fintype ι] {v : Option ι → ℕ} (D : ForestCode v) :
    Function.Injective (actualEdge D) := by
  intro x y e
  rcases Sym2.eq_iff.mp e with ⟨hc,_⟩ | ⟨hy,hx⟩
  · obtain ⟨i,⟨k,hk⟩⟩ := x
    obtain ⟨j,⟨m,hm⟩⟩ := y
    simp only [childVertex] at hc
    cases hc
    rfl
  · have hh := tip_joins D x
    rw [hy,hx] at hh
    exact (reverse_excluded D.property (joins_blocks (tip_joins D y)) (joins_blocks hh)).elim

theorem tip_onto {ι : Type} [Fintype ι] {v : Option ι → ℕ} (D : ForestCode v)
    {e : Sym2 (Site v)} (he : e ∈ (asGraph D).edgeFinset) :
    ∃ x, actualEdge D x = e := by
  induction e using Sym2.inductionOn with
  | _ s t =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    rcases he with ⟨i,b,hb,rfl,rfl⟩ | ⟨i,b,hb,rfl,rfl⟩
    · exact ⟨⟨i,⟨b,hb⟩⟩,rfl⟩
    · exact ⟨⟨i,⟨b,hb⟩⟩,Sym2.eq_swap⟩

noncomputable def costEdge {k n : ℕ} {v : Option (Fin k) → ℕ} (l a : ℂ) :
    Sym2 (Site (counts n v)) → ℂ :=
  Sym2.lift ⟨(fun x y => if isOld x.1 ∨ isOld y.1 then l else a),
    fun _ _ => ite_congr (propext or_comm) (fun _ => rfl) (fun _ => rfl)⟩

theorem costs_match {k n : ℕ} {v : Option (Fin k) → ℕ}
    (l a : ℂ) (D : ForestCode (counts n v)) :
    (∏ e ∈ (asGraph D).edgeFinset, costEdge l a e) = plainMass l a D := by
  have h₁ : (∏ x : TipIndices D, costEdge l a (actualEdge D x)) =
      ∏ e ∈ (asGraph D).edgeFinset, costEdge l a e := by
    refine prod_bij (fun x _ => actualEdge D x) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x _
      rw [actualEdge, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact Or.inl (tip_joins D x)
    · exact fun _ _ _ _ e => distinct_tips D e
    · intro e he
      obtain ⟨x,hx⟩ := tip_onto D he
      exact ⟨x,mem_univ _,hx⟩
  rw [← h₁, Fintype.prod_sigma]
  refine prod_congr rfl fun i _ => ?_
  change (∏ _ : ↥(D.val i).2.val, lineRate l a i (target D.val i)) = _
  rw [prod_const, card_univ, Fintype.card_coe]

noncomputable def graphQ {k : ℕ} (n : ℕ) (v : Option (Fin k) → ℕ) (l a : ℂ) : ℂ :=
  ∑ G : {G : SimpleGraph (Site (counts n v)) // rootForest G},
    ∏ e ∈ G.val.edgeFinset, costEdge l a e

theorem graph_weight {k : ℕ} (n : ℕ) (v : Option (Fin k) → ℕ) (l a : ℂ) :
    graphQ n v l a = Qn n v l a := by
  unfold graphQ
  rw [← Equiv.sum_comp (graphEquiv (counts n v))]
  exact sum_congr rfl fun D _ => costs_match l a D

def claim_6 : Prop := ∀ (k n : ℕ) (v : Option (Fin k) → ℕ) (l a : ℝ),
    0 < l → 0 < a → 0 < n ∨ 0 < totalV v →
    graphQ n v l a = (v none : ℂ)*l*allRho v l*(totalV v + (n : ℂ))^k *
      ((l : ℂ)*totalV v + n*a)^((n : ℤ)-1)

theorem prove_claim_6 : claim_6 := by
  intro k n v l a hl ha hn
  have ht := pos_rate v hn hl ha
  have hs : (1 : ℂ) * totalV v + n ≠ 0 := by
    rw [one_mul]
    exact_mod_cast (show totalV v + n ≠ 0 by omega)
  rw [graph_weight, count_unrestricted, collapsed_weight _ _ _ _ _ hs ht, zpow_sub_one₀ ht, zpow_natCast]
  ring

def claim_7 : Prop := ∀ (k n : ℕ) (v : Option (Fin k) → ℕ) (l a : ℝ),
    1 ≤ k → 1 ≤ n → 0 < l → 0 < a →
    Qsep n v l a = (l : ℂ)*v none*allRho v l*(n : ℂ)^k *
      ((l : ℂ)*totalV v + n*a)^(n-1)

theorem prove_claim_7 : claim_7 := by
  intro k n v l a _ hn hl ha
  have ht := pos_rate v (Or.inl hn) hl ha
  have hs : (0 : ℂ) * totalV v + n ≠ 0 := by
    rw [zero_mul, zero_add]
    exact_mod_cast (show n ≠ 0 by omega)
  rw [count_restricted, collapsed_weight _ _ _ _ _ hs ht, zero_mul, zero_add, mul_div_assoc,
    pow_sub₀ _ ht hn, pow_one, div_eq_mul_inv]

theorem partition_binomial {α : Type} {s : Finset α} (hs : s.Nonempty) (x : α → ℂ)
    (c : ℂ) :
    (∑ p ∈ Icc 1 s.card, c^(p-1) * forestSum s p x) =
      (c + ∑ i ∈ s, x i)^(s.card-1) := by
  have hi : Icc 1 s.card = Ico 1 (s.card+1) := by ext j; simp
  rw [hi, sum_Ico_eq_sum_range, Nat.add_sub_cancel, add_pow, Nat.sub_add_cancel hs.card_pos]
  refine sum_congr rfl fun p _ => ?_
  rw [Nat.add_comm 1, partition_law s hs, Nat.add_sub_cancel,
    show s.card-(p+1) = s.card-1-p by omega]
  ring

noncomputable def attachMass {n : ℕ} (I : Finset (Finset (Fin n))) (a : ℂ) : ℂ :=
  ∏ B ∈ I, (a * B.card)^(B.card-1)

theorem attachMass_eq {n : ℕ} (I : Finset (Finset (Fin n))) (a : ℂ) :
    attachMass I a = ∏ B ∈ I, blockW (fun _ => a) B := by
  simp [attachMass, blockW, nsmul_eq_mul, mul_comm]

theorem condensed_sum (n : ℕ) (hn : 1 ≤ n) (z a : ℂ) :
    (∑ p ∈ Icc 1 n, ∑ I ∈ parts (univ : Finset (Fin n)) p,
      z^(p-1)*attachMass I a) = (z+n*a)^(n-1) := by
  have hs : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩, mem_univ _⟩
  have he := partition_binomial hs (fun _ => a) z
  simp only [attachMass_eq, ← mul_sum]
  simpa [forestSum, nsmul_eq_mul] using he

theorem switch_triangle {R : Type} [AddCommMonoid R] (k n : ℕ) (g : ℕ → ℕ → R) :
    (∑ q ∈ Icc 1 k, ∑ p ∈ Icc q n, g q p) =
      ∑ p ∈ Icc 1 n, ∑ q ∈ Icc 1 (min k p), g q p := by
  trans ∑ q ∈ Icc 1 k, ∑ p ∈ Icc 1 n, if q ≤ p then g q p else 0
  · refine sum_congr rfl fun q hq => ?_
    have he : (Icc 1 n).filter (fun p => q ≤ p) = Icc q n := by
      ext p
      simp only [mem_filter, mem_Icc] at *
      omega
    rw [← sum_filter,he]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  have he : (Icc 1 k).filter (fun q => q ≤ p) = Icc 1 (min k p) := by
    ext q
    simp only [mem_filter, mem_Icc]
    omega
  rw [← sum_filter, he]

noncomputable def pickedCard {n : ℕ} (I : Finset (Finset (Fin n))) (B : I) : ℂ :=
  B.val.card

theorem tuple_all {n p : ℕ} {I : Finset (Finset (Fin n))}
    (hI : I ∈ parts univ p) {k : ℕ} (hk : 1 ≤ k) :
    (∑ q ∈ Icc 1 (min k p), tupleSum (univ : Finset (Fin k)) q (pickedCard I)) =
      (n : ℂ)^k := by
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have h := multinomial_blocks (α := Fin k) (pickedCard I)
  have he : ∑ B : I, pickedCard I B = (n : ℂ) := by
    have h₁ := sum_over_parts hI (fun _ => (1 : ℂ))
    simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin] at h₁
    exact (sum_attach I (fun B => (B.card : ℂ))).trans h₁
  rw [Fintype.card_fin, Fintype.card_coe, (parts_spec.mp hI).2.1, he] at h
  exact h

noncomputable def tupleExpansion (k n : ℕ) (z a : ℂ) : ℂ :=
  ∑ q ∈ Icc 1 k, ∑ J ∈ parts (univ : Finset (Fin k)) q,
    ∑ p ∈ Icc q n, ∑ I ∈ parts (univ : Finset (Fin n)) p,
      injectionSum J (pickedCard I) * z^(p-1) * attachMass I a

theorem tuple_expansion_total {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (z a : ℂ) :
    tupleExpansion k n z a = (n : ℂ)^k * (z+n*a)^(n-1) := by
  unfold tupleExpansion
  have haux (q : ℕ) :
      (∑ J ∈ parts (univ : Finset (Fin k)) q,
        ∑ p ∈ Icc q n, ∑ I ∈ parts (univ : Finset (Fin n)) p,
          injectionSum J (pickedCard I) * z^(p-1) * attachMass I a) =
      (∑ p ∈ Icc q n, ∑ I ∈ parts (univ : Finset (Fin n)) p,
        tupleSum (univ : Finset (Fin k)) q (pickedCard I) * (z^(p-1)*attachMass I a)) := by
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    simp only [tupleSum, ← sum_mul, mul_assoc]
  simp_rw [haux]
  rw [switch_triangle, ← condensed_sum n hn z a, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun I hi => ?_
  rw [← sum_mul, tuple_all hi hk]

def claim_8 : Prop := ∀ (k n : ℕ) (v : Option (Fin k) → ℕ) (l a : ℝ),
    1 ≤ k → 1 ≤ n → 0 < l → 0 < a →
    Qsep n v l a = (l : ℂ)*v none*allRho v l * tupleExpansion k n (l* (totalV v : ℂ)) a

theorem prove_claim_8 : claim_8 := by
  intro k n v l a hk hn hl ha
  rw [prove_claim_7 k n v l a hk hn hl ha, tuple_expansion_total hk hn]
  ring

def claim_9 : Prop := ∀ (n : ℕ) (v : Option (Fin 0) → ℕ) (l a : ℝ),
    1 ≤ n → 0 < l → 0 < a →
    Qn n v l a = ∑ p ∈ Icc 1 n, ∑ I ∈ parts (univ : Finset (Fin n)) p,
      ((l : ℂ)*v none)^p * attachMass I a

theorem prove_claim_9 : claim_9 := by
  intro n v l a hn hl ha
  have hv : totalV v = v none := by simp [totalV, restV]
  have hρ : allRho v l = 1 := by simp [allRho]
  rw [← graph_weight, prove_claim_6 0 n v l a hl ha (Or.inl hn), hv, hρ, mul_one, pow_zero, mul_one,
    ← Int.natCast_one, ← Nat.cast_sub hn, zpow_natCast,
    mul_comm (v none : ℂ), ← condensed_sum n hn, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [mul_sum]
  refine sum_congr rfl fun I _ => ?_
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (mem_Icc.mp hp).1]

noncomputable def oldLinks {k n : ℕ} {v : Option (Fin k) → ℕ} (D : ForestCode (counts n v)) : ℕ :=
  (univ.filter fun i => isOld (some i) ∧ isOld (target D.val i)).card

noncomputable def markPolynomial {k : ℕ} (n : ℕ) (v : Option (Fin k) → ℕ)
    (l a : ℂ) : Polynomial ℂ :=
  ∑ D : ForestCode (counts n v), C (plainMass l a D) * X^(oldLinks D)

theorem mark_eval {k : ℕ} (n : ℕ) (v : Option (Fin k) → ℕ) (l a z : ℂ) :
    (markPolynomial n v l a).eval z = treeWeight n v l a z := by
  simp only [markPolynomial, treeWeight, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  refine sum_congr rfl fun D _ => ?_
  rw [plainMass, mul_comm]
  simp only [twigMass, prod_mul_distrib, oldLinks, marker, target, ← prod_filter, prod_const]
  rfl

theorem coefficient_linear (x y : ℂ) (k r : ℕ) :
    ((C x * X + C y)^k).coeff r = (k.choose r : ℂ)*x^r*y^(k-r) := by
  rw [add_pow, finsetSum_coeff]
  by_cases hr : r ≤ k
  · have he (i : ℕ) :
        (C x * X)^i * C y^(k-i) * (k.choose i : Polynomial ℂ) =
        C ((k.choose i : ℂ)*x^i*y^(k-i)) * X^i := by
      rw [mul_pow, map_mul, map_mul, map_natCast, map_pow, map_pow]
      ring
    simp_rw [he, coeff_C_mul_X_pow]
    rw [sum_ite_eq, ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le hr))]
  · rw [Nat.choose_eq_zero_of_lt (by omega : k < r), Nat.cast_zero, zero_mul, zero_mul]
    refine sum_eq_zero fun i hi => ?_
    have he : (C x * X)^i * C y^(k-i) * (k.choose i : Polynomial ℂ) =
        C ((k.choose i : ℂ)*x^i*y^(k-i)) * X^i := by
      rw [mul_pow, map_mul, map_mul, map_natCast, map_pow, map_pow]
      ring
    rw [he, coeff_C_mul_X_pow, ite_eq_right (by have := mem_range.mp hi; omega)]

noncomputable def branchConstant {k : ℕ} (n : ℕ) (v : Option (Fin k) → ℕ) (l a : ℂ) : ℂ :=
  l * v none * allRho v l * (l * totalV v + n*a)^(n-1)

theorem weight_polynomial {k : ℕ} (n : ℕ) (v : Option (Fin k) → ℕ) (l a : ℂ)
    (hn : 1 ≤ n) (ht : l * totalV v + n*a ≠ 0) :
    markPolynomial n v l a = C (branchConstant n v l a) *
      (C (totalV v : ℂ) * X + C (n : ℂ))^k := by
  let m : Polynomial ℂ := C (totalV v : ℂ) * X + C (n : ℂ)
  have hm : m ≠ 0 := by
    intro e
    have hh := congrArg (Polynomial.eval 0) e
    simp [m] at hh
    omega
  apply mul_left_cancel₀ hm
  apply Polynomial.funext
  intro z
  simp only [m, eval_mul, eval_add, eval_C, eval_X, eval_pow]
  by_cases hs : z * totalV v + n = 0
  · rw [mul_comm (totalV v : ℂ), hs, zero_mul, zero_mul]
  rw [mark_eval, collapsed_weight n v l a z hs ht, branchConstant, pow_sub₀ _ ht hn, pow_one]
  ring

noncomputable def componentWeight {k : ℕ} (n q : ℕ) (v : Option (Fin k) → ℕ)
    (l a : ℂ) : ℂ :=
  ∑ D : ForestCode (counts n v) with oldLinks D = k+1-q, plainMass l a D

def claim_10 : Prop := ∀ (k n q : ℕ) (v : Option (Fin k) → ℕ) (l a : ℝ),
    1 ≤ n → 1 ≤ q → q ≤ k+1 → 0 < l → 0 < a →
    componentWeight n q v l a =
    (l : ℂ)*v none*allRho v l*(k.choose (q-1) : ℂ)*(totalV v : ℂ)^(k+1-q)*
      (n : ℂ)^(q-1)*((l : ℂ)*totalV v + n*a)^(n-1)

theorem prove_claim_10 : claim_10 := by
  intro k n q v l a hn hq hq' hl ha
  have ht := pos_rate v (Or.inl hn) hl ha
  have he := congrArg (fun P : Polynomial ℂ => P.coeff (k+1-q))
    (weight_polynomial n v l a hn ht)
  simp only [markPolynomial, finsetSum_coeff, coeff_X_pow, coeff_C_mul, mul_ite, mul_one, mul_zero,
    coefficient_linear] at he
  rw [componentWeight, sum_filter]
  simp_rw [eq_comm (a := oldLinks _) (b := k+1-q)]
  rw [he, Nat.choose_symm_of_eq_add (show k = (k+1-q)+(q-1) by omega),
    show k-(k+1-q) = q-1 by omega, branchConstant]
  ring

noncomputable def headValue {γ : Type} (b : γ) (s z r : ℂ) (c : γ) : ℂ :=
  s + if c = b then z*r else 0

noncomputable def arrow {γ : Type} [Fintype γ] [DecidableEq γ] (b : γ)
    (s z r l : ℂ) (R : γ → ℂ) : Matrix (γ ⊕ Unit) (γ ⊕ Unit) ℂ :=
  fromBlocks (diagonal (headValue b s z r)) (Matrix.of fun i _ => -R i)
    (Matrix.of fun _ _ => -(s*l)) (Matrix.of fun _ _ => l*(r + ∑ i, R i))

theorem arrow_det {γ : Type} [Fintype γ] [DecidableEq γ] (b : γ)
    (s z r l : ℂ) (R : γ → ℂ) (hs : s + z*r ≠ 0) :
    (arrow b s z r l R).det =
    l*r * (s + z*(r+R b)) * s^(Fintype.card γ-1) := by
  let d := headValue b s z r
  let B : Matrix γ Unit ℂ := Matrix.of fun i _ => -R i
  let C₁ : Matrix Unit γ ℂ := Matrix.of fun _ _ => -(s*l)
  let H : Matrix Unit Unit ℂ := Matrix.of fun _ _ => l*(r + ∑ i, R i)
  let w := l*z*r/(s+z*r)
  let L : Matrix Unit γ ℂ := Matrix.of fun _ i => l - if i = b then w else 0
  let E := fromBlocks (1 : Matrix γ γ ℂ) (0 : Matrix γ Unit ℂ) L 1
  have hE : E.det = 1 := by
    rw [show E = fromBlocks _ _ _ _ from rfl, det_fromBlocks_zero₁₂]
    simp
  have hL : L * diagonal d + C₁ = 0 := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_diagonal]
    simp only [L, C₁, of_apply, d, headValue, Matrix.zero_apply]
    by_cases hj : j = b
    · rw [ite_eq_left hj, ite_eq_left hj]
      unfold w
      field_simp
      ring
    · rw [ite_eq_right hj, ite_eq_right hj]
      ring
  have hD : (diagonal d).det = (s+z*r) * s^(Fintype.card γ-1) := by
    rw [det_diagonal, ← mul_prod_erase _ _ (mem_univ b)]
    have he : ∀ i ∈ univ.erase b, d i = s := by
      intro i hi
      simp [d,headValue,(mem_erase.mp hi).1]
    rw [prod_congr rfl he, prod_const, card_erase_of_mem (mem_univ _), card_univ]
    simp [d,headValue]
  have hB : (L * B + H).det = l*r + w*R b := by
    rw [Matrix.det_unique, Matrix.add_apply, Matrix.mul_apply]
    simp only [B,H,L,of_apply,sub_mul,ite_mul,zero_mul,sum_sub_distrib,← mul_sum,
      sum_ite_eq',mem_univ,ite_true,sum_neg_distrib]
    ring
  change (fromBlocks (diagonal d) B C₁ H).det = _
  rw [← one_mul (fromBlocks _ _ _ _).det, ← hE, ← Matrix.det_mul]
  unfold E
  rw [fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, hL, det_fromBlocks_zero₂₁, hD, hB]
  unfold w
  field_simp
  ring

def ownClass {k n : ℕ} {γ : Type} (g : Option (Fin k) → γ) (i : Blocks k n)
    (c : Option (Blocks k n)) : Prop :=
  match i,c with
  | .inl i, none => g (some i) = g none
  | .inl i, some (.inl j) => g (some i) = g (some j)
  | _, _ => True

def confined {k n : ℕ} {γ : Type} (g : Option (Fin k) → γ)
    {v : Option (Fin k) → ℕ} (D : ForestCode (counts n v)) : Prop :=
  ∀ i, ownClass g i (target D.val i)

noncomputable def restrictedPoly {k : ℕ} {γ : Type} (g : Option (Fin k) → γ)
    (n : ℕ) (v : Option (Fin k) → ℕ) (l a : ℂ) : Polynomial ℂ :=
  ∑ D : ForestCode (counts n v) with confined g D, C (plainMass l a D) * X^(oldLinks D)

noncomputable def linkClass {k n : ℕ} {γ : Type} (g : Option (Fin k) → γ)
    (v : Option (Fin k) → ℕ) (l a z : ℂ) (i : Blocks k n)
    (b : Option (Blocks k n)) : ℂ :=
  if ownClass g i b then linkTotal v l a z i b else 0

noncomputable def classM {k : ℕ} {γ : Type} (g : Option (Fin k) → γ)
    (n : ℕ) (v : Option (Fin k) → ℕ) (l a z : ℂ) : Matrix (Blocks k n) (Blocks k n) ℂ :=
  Matrix.of fun i j => ∑ b, linkClass g v l a z i b * routeRow i b j

theorem pay_filter {k n : ℕ} {γ : Type} (g : Option (Fin k) → γ)
    (v : Option (Fin k) → ℕ) (l a z : ℂ) (i j : Blocks k n) :
    (∑ d : Branch (counts n v) i,
      (if ownClass g i d.1.1 then twigMass v l a z i d else 0) * routeRow i d.1.1 j) =
      childScale v l i * classM g n v l a z i j := by
  rw [Fintype.sum_prod_type, Fintype.sum_sigma, classM, of_apply, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : ownClass g i b
  · simp only [hb, ite_true, twigMass, ← sum_mul, ← mul_sum, tip_sum, sum_const, card_univ,
      Fintype.card_fin,nsmul_eq_mul,linkClass,← mul_assoc]
    rw [← entry_factor, entryTotal]
    ring
  · simp [hb,linkClass]

theorem pay_product {k n : ℕ} {γ : Type} (g : Option (Fin k) → γ)
    (v : Option (Fin k) → ℕ) (l a z : ℂ) (D : ForestCode (counts n v)) :
    (∏ i, if ownClass g i (D.val i).1.1 then twigMass v l a z i (D.val i) else 0) =
      if confined g D then plainMass l a D * z^oldLinks D else 0 := by
  by_cases hc : confined g D
  · rw [ite_eq_left hc, plainMass, mul_comm]
    have he (i) : ownClass g i (D.val i).1.1 := hc i
    simp only [he, ite_true, twigMass, prod_mul_distrib, marker, oldLinks, target,
      ← prod_filter, prod_const]
    rfl
  · rw [ite_eq_right hc]
    unfold confined at hc
    push Not at hc
    obtain ⟨i,hi⟩ := hc
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem restricted_det {k : ℕ} {γ : Type} (g : Option (Fin k) → γ)
    (n : ℕ) (v : Option (Fin k) → ℕ) (l a z : ℂ) :
    (restrictedPoly g n v l a).eval z = allRho v l * (classM g n v l a z).det := by
  have hprod : (∏ i : Blocks k n, childScale v l i) = allRho v l := by
    rw [Fintype.prod_sum_type]
    simp [childScale, allRho]
  let good := fun D : Branches (counts n v) => leadsToRoot (target D)
  let w := fun (i : Blocks k n) (d : Branch (counts n v) i) =>
    if ownClass g i d.1.1 then twigMass v l a z i d else 0
  have h := row_expansion (δ := Branch (counts n v)) (fun _ d => d.1.1) w
  have he : ∀ D : Branches (counts n v), D ∈ univ.filter good ↔ good D := by simp
  simp only [w, pay_filter] at h
  rw [← hprod, ← Matrix.det_mul_column, h]
  simp only [restrictedPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  rw [sum_filter]
  simp_rw [← pay_product]
  rw [← sum_subtype _ he (fun D => ∏ i, w i (D i)), sum_filter]
  rfl

noncomputable def classRest {k : ℕ} {γ : Type} (g : Option (Fin k) → γ)
    (v : Option (Fin k) → ℕ) (b : γ) : ℂ :=
  ∑ i : Fin k, if g (some i) = b then (v (some i) : ℂ) else 0

noncomputable def classSum {k : ℕ} {γ : Type} (g : Option (Fin k) → γ)
    (v : Option (Fin k) → ℕ) (b : γ) : ℂ :=
  ∑ i : Option (Fin k), if g i = b then (v i : ℂ) else 0

theorem allClassRest {k : ℕ} {γ : Type} [Fintype γ] (g : Option (Fin k) → γ)
    (v : Option (Fin k) → ℕ) : (∑ b, classRest g v b) = restV v := by
  unfold classRest
  rw [sum_comm]
  simp [restV]

theorem class_decompose {k : ℕ} {γ : Type} (g : Option (Fin k) → γ)
    (v : Option (Fin k) → ℕ) (b : γ) :
    classSum g v b = (if b = g none then (v none : ℂ) else 0) + classRest g v b := by
  unfold classSum classRest
  rw [Fintype.sum_option, eq_comm (a := g none)]

noncomputable def sumWeight {k n : ℕ} {γ : Type} (S : γ → ℂ) (T : ℂ)
    (g : Option (Fin k) → γ) : Blocks k n → ℂ
  | .inl i => S (g (some i))
  | .inr _ => T

noncomputable def groupLeft {k n : ℕ} {γ : Type} (g : Option (Fin k) → γ)
    (l a z : ℂ) (S : γ → ℂ) (T : ℂ) : Matrix (Blocks k n) (γ ⊕ Unit) ℂ :=
  Matrix.of fun i b => (match b with
    | .inl c => match i with
      | .inl j => if g (some j) = c then z else 0
      | .inr _ => l
    | .inr _ => outsideRate a i) / sumWeight S T g i

noncomputable def groupRight {k : ℕ} {γ : Type} (g : Option (Fin k) → γ)
    (n : ℕ) (v : Option (Fin k) → ℕ) : Matrix (γ ⊕ Unit) (Blocks k n) ℂ :=
  Matrix.of fun b j => match b,j with
    | .inl c, .inl i => if g (some i) = c then (v (some i) : ℂ) else 0
    | .inr _, .inr _ => 1
    | _, _ => 0

theorem class_link_sum {k n : ℕ} {γ : Type} (g : Option (Fin k) → γ)
    (v : Option (Fin k) → ℕ) (l a z : ℂ) (i : Blocks k n) :
    (∑ b, linkClass g v l a z i b) =
      sumWeight (fun c => n + z*classSum g v c) (l * totalV v + n*a) g i := by
  cases i with
  | inl i =>
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    have hc (j : Fin k) : g (some i) = g (some j) ↔ g (some j) = g (some i) := eq_comm
    simp [linkClass, ownClass, linkTotal, insideRate, outsideRate, nsmul_eq_mul,
      sumWeight, class_decompose, classRest, mul_add, mul_sum, mul_ite, hc]
    ac_rfl
  | inr j =>
    exact (sum_congr rfl (fun b _ => by
      show linkClass g v l a z (.inr j) b = linkTotal v l a z (.inr j) b
      cases b <;> simp [linkClass,ownClass])).trans (all_links v l a z (.inr j))

theorem left_right {k n : ℕ} {γ : Type} [Fintype γ] (g : Option (Fin k) → γ)
    (v : Option (Fin k) → ℕ) (l a z : ℂ) (S : γ → ℂ) (T : ℂ)
    (hs : ∀ c, S c ≠ 0) (ht : T ≠ 0) (i j : Blocks k n) :
    sumWeight S T g i * (groupLeft g l a z S T * groupRight g n v) i j =
      linkClass g v l a z i (some j) := by
  have hd : sumWeight S T g i ≠ 0 := by
    cases i
    · apply hs
    · exact ht
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  rcases i with i | i <;> rcases j with j | j <;>
    simp [groupLeft,groupRight,ownClass,linkClass,linkTotal,insideRate,outsideRate,
      mul_ite, sum_ite_eq]
  all_goals (try split_ifs) <;> field_simp
  all_goals simp [*]

theorem determinant_classM {k n : ℕ} {γ : Type} [Fintype γ] [DecidableEq γ]
    (g : Option (Fin k) → γ) (v : Option (Fin k) → ℕ) (l a z : ℂ)
    (S : γ → ℂ) (T : ℂ)
    (he : ∀ b, S b = n + z*classSum g v b) (he' : T = l*totalV v+n*a)
    (hs : ∀ c, S c ≠ 0) (ht : T ≠ 0) :
    (classM g n v l a z).det = (∏ i : Blocks k n, sumWeight S T g i) *
      (1 - groupRight g n v * groupLeft g l a z S T : Matrix (γ ⊕ Unit) (γ ⊕ Unit) ℂ).det := by
  have hM : classM g n v l a z = diagonal (sumWeight S T g) *
      (1 - groupLeft g l a z S T * groupRight g n v) := by
    ext i j
    rw [diagonal_mul, Matrix.sub_apply, mul_sub, left_right g v l a z S T hs ht i j,
      classM, of_apply, route_total, class_link_sum, ← funext he, ← he']
    simp [Matrix.one_apply, mul_ite]
  rw [hM, det_mul, det_diagonal, det_one_sub_mul_comm]
  rfl

noncomputable def extraDiag {γ : Type} (S : γ → ℂ) (T : ℂ) : γ ⊕ Unit → ℂ
  | .inl b => S b
  | .inr _ => T

theorem cross_sum {k : ℕ} {γ : Type} (g : Option (Fin k) → γ)
    (v : Option (Fin k) → ℕ) (b : γ) (t : γ → ℂ) :
    (∑ i : Fin k, (if g (some i) = b then (v (some i) : ℂ) else 0) * t (g (some i))) =
    classRest g v b * t b := by
  rw [classRest, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : g (some i) = b <;> simp [h]

theorem group_term {k : ℕ} {γ : Type} (g : Option (Fin k) → γ)
    (v : Option (Fin k) → ℕ) (b c : γ) (S : γ → ℂ) (z : ℂ) :
    (∑ i : Fin k, (if g (some i) = b then (v (some i) : ℂ) else 0) *
       ((if g (some i) = c then z else 0) / S (g (some i)))) =
    classRest g v b * ((if b = c then z else 0) / S b) :=
  cross_sum g v b (fun d => (if d = c then z else 0) / S d)

theorem group_product {k n : ℕ} {γ : Type} [Fintype γ] [DecidableEq γ]
    (g : Option (Fin k) → γ) (v : Option (Fin k) → ℕ) (l a z : ℂ)
    (S : γ → ℂ) (T : ℂ)
    (he : ∀ b, S b = n + z*classSum g v b) (he' : T = l*totalV v+n*a)
    (hs : ∀ c, S c ≠ 0) (ht : T ≠ 0) :
    diagonal (extraDiag S T) * (1 - groupRight g n v * groupLeft g l a z S T) =
      arrow (g none) n z (v none) l (classRest g v) := by
  ext i j
  erw [diagonal_mul, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type]
  rcases i with b | b <;> rcases j with c | c <;>
    simp only [arrow, Matrix.one_apply, extraDiag, groupRight, groupLeft, of_apply, sumWeight,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      outsideRate, Sum.inl.injEq, diagonal_apply, zero_mul, one_mul,
      sum_const_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, add_zero, zero_add]
  · rw [group_term g v b c S z]
    by_cases hb : b = c
    · subst c
      simp only [ite_true]
      field_simp [hs b]
      rw [he, class_decompose, headValue]
      split <;> ring
    · simp [hb]
  · rw [cross_sum g v b (fun d => 1 / S d)]
    simp
    field_simp [hs b]
  · simp
    field_simp
  · simp [allClassRest]
    field_simp
    rw [he', totalV]
    push_cast
    ring

theorem diagonal_mass {k n : ℕ} {γ : Type}
    (g : Option (Fin k) → γ) (S : γ → ℂ) (T : ℂ) :
    (∏ i : Blocks k n, sumWeight S T g i) * S (g none) =
    (∏ i : Option (Fin k), S (g i)) * T^n := by
  rw [Fintype.prod_option, Fintype.prod_sum_type]
  simp only [sumWeight, prod_const, card_univ, Fintype.card_fin]
  ring

theorem group_core_det {k n : ℕ} {γ : Type} [Fintype γ] [DecidableEq γ]
    (g : Option (Fin k) → γ) (v : Option (Fin k) → ℕ) (l a z : ℂ)
    (S : γ → ℂ) (T : ℂ)
    (he : ∀ b, S b = n + z*classSum g v b) (he' : T = l*totalV v+n*a)
    (hs : ∀ c, S c ≠ 0) (ht : T ≠ 0)
    (hr : (n : ℂ) + z*v none ≠ 0) (hn : 1 ≤ n) :
    (classM g n v l a z).det * (∏ b, S b) =
      (l * v none * T^(n-1) * (n : ℂ)^(Fintype.card γ-1)) * ∏ i, S (g i) := by
  have hd := congrArg Matrix.det (group_product g v l a z S T he he' hs ht)
  have hdr : (n : ℂ) + z*((v none : ℂ) + classRest g v (g none)) = S (g none) := by
    rw [he, class_decompose]
    simp
  rw [det_mul, det_diagonal, arrow_det _ _ _ _ _ _ hr, hdr, Fintype.prod_sum_type] at hd
  simp only [extraDiag, Fintype.prod_unique] at hd
  rw [determinant_classM g v l a z S T he he' hs ht]
  apply mul_right_cancel₀ ht
  calc
    _ = (∏ i : Blocks k n, sumWeight S T g i) *
        ((∏ b, S b) * T *
        (1 - groupRight g n v * groupLeft g l a z S T : Matrix (γ ⊕ Unit) (γ ⊕ Unit) ℂ).det) := by ring
    _ = (l * v none * (n : ℂ)^(Fintype.card γ-1)) *
        ((∏ i : Blocks k n, sumWeight S T g i) * S (g none)) := by rw [hd]; ring
    _ = _ := by
      rw [diagonal_mass]
      have hx : T^n = T^(n-1)*T := by rw [← pow_succ, Nat.sub_add_cancel hn]
      rw [hx]
      ring

theorem class_from_partition {k q : ℕ} {P : Finset (Finset (Option (Fin k)))}
    (hp : P ∈ parts univ q) (v : Option (Fin k) → ℕ) (B : P) :
    classSum (blockAt hp) v B = ∑ i ∈ B.val, (v i : ℂ) := by
  unfold classSum
  simp_rw [blockAt_iff]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

theorem partition_product {α : Type} [Fintype α] {q : ℕ} {P : Finset (Finset α)}
    (hp : P ∈ parts univ q) (S : P → ℂ) :
    (∏ i, S (blockAt hp i)) = (∏ B : P, S B) * ∏ B : P, (S B)^(B.val.card-1) := by
  rw [← prod_over_parts hp (fun i => S (blockAt hp i)), ← prod_attach P,
    ← prod_mul_distrib]
  refine prod_congr rfl fun B _ => ?_
  have he (i : α) (hi : i ∈ B.val) : S (blockAt hp i) = S B := by
    rw [(blockAt_iff hp i B).mpr hi]
  rw [prod_congr rfl he,prod_const, ← pow_succ',
    Nat.sub_add_cancel ((parts_spec.mp hp).2.2.1 B.val B.property).card_pos]

noncomputable def cellWeight {k : ℕ} (v : Option (Fin k) → ℕ) (B : Finset (Option (Fin k))) :
    ℂ := ∑ i ∈ B, (v i : ℂ)

theorem fixed_eval {k q n : ℕ} {P : Finset (Finset (Option (Fin k)))}
    (hp : P ∈ parts univ q) (v : Option (Fin k) → ℕ) (l a : ℂ)
    (hn : 1 ≤ n) (ht : l*totalV v+n*a ≠ 0) (z : ℕ) :
    (restrictedPoly (blockAt hp) n v l a).eval (z : ℂ) =
      branchConstant n v l a * (n : ℂ)^(q-1) *
        ∏ B ∈ P, ((n : ℂ)+z*cellWeight v B)^(B.card-1) := by
  let S := fun B : P => (n : ℂ)+z*cellWeight v B.val
  have hs (B : P) : S B ≠ 0 := by
    have hpos : n + z*(∑ i ∈ B.val, v i) ≠ 0 := by omega
    unfold S cellWeight
    exact_mod_cast hpos
  have he (B : P) : S B = (n : ℂ) + z*classSum (blockAt hp) v B := by
    rw [class_from_partition]
    rfl
  have hr : (n : ℂ) + (z : ℂ)*v none ≠ 0 := by
    exact_mod_cast (show n+z*v none ≠ 0 by omega)
  have h := group_core_det (blockAt hp) v l a z S _ he rfl hs ht hr hn
  rw [partition_product hp, Fintype.card_coe, (parts_spec.mp hp).2.1] at h
  rw [restricted_det, ← prod_attach P]
  apply mul_right_cancel₀ (show (∏ b, S b) ≠ 0 from prod_ne_zero_iff.mpr (fun c _ => hs c))
  rw [mul_assoc, h, branchConstant]
  change _ = _ * (∏ B : P, S B ^ (B.val.card-1)) * _
  ring

theorem linear_product_top {α : Type} (P : Finset α) (c : α → ℂ) (n : ℂ) (d : α → ℕ) :
    (∏ i ∈ P, (C (c i) * X + C n)^(d i)).coeff (∑ i ∈ P, d i) =
      ∏ i ∈ P, (c i)^(d i) := by
  have hd (i : α) : natDegree ((C (c i)*X + C n)^(d i)) ≤ d i := by
    have hh : natDegree (C (c i)*X + C n) ≤ 1 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_C_mul_le _ _).trans (le_of_eq natDegree_X)
      · simp
    exact natDegree_pow_le.trans ((Nat.mul_le_mul_left _ hh).trans (by simp))
  induction P using Finset.induction_on with
  | empty => simp
  | @insert b P hb ih =>
    rw [prod_insert hb, prod_insert hb, sum_insert hb, coeff_mul_add_eq_of_natDegree_le
      (hd b) ((natDegree_prod_le P _).trans (sum_le_sum fun i _ => hd i)), ih, coefficient_linear]
    simp

theorem parts_excess {α : Type} {q : ℕ} {s : Finset α} {P : Finset (Finset α)}
    (hp : P ∈ parts s q) : (∑ B ∈ P, (B.card-1)) = s.card-q := by
  have h₁ := sum_over_parts hp (fun _ => (1 : ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at h₁
  have h₂ : (∑ B ∈ P, (B.card-1+1)) = s.card :=
    (sum_congr rfl fun B hb => Nat.sub_add_cancel
      ((parts_spec.mp hp).2.2.1 B hb).card_pos).trans h₁
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, (parts_spec.mp hp).2.1] at h₂
  omega

theorem fixed_poly {k q n : ℕ} {P : Finset (Finset (Option (Fin k)))}
    (hp : P ∈ parts univ q) (v : Option (Fin k) → ℕ) (l a : ℂ)
    (hn : 1 ≤ n) (ht : l*totalV v+n*a ≠ 0) :
    restrictedPoly (blockAt hp) n v l a =
      C (branchConstant n v l a * (n : ℂ)^(q-1)) *
        ∏ B ∈ P, (C (cellWeight v B)*X+C (n : ℂ))^(B.card-1) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono
  rintro _ ⟨z,rfl⟩
  simp only [Set.mem_ofPred_eq, fixed_eval hp v l a hn ht z, eval_mul, eval_C,
    Polynomial.eval_prod, eval_pow, eval_add, eval_X]
  congr 1
  exact prod_congr rfl fun B _ => by rw [mul_comm,add_comm]

noncomputable def constrainedWeight {k : ℕ} {γ : Type} (g : Option (Fin k) → γ)
    (q n : ℕ) (v : Option (Fin k) → ℕ) (l a : ℂ) : ℂ :=
  ∑ D : ForestCode (counts n v) with confined g D ∧ oldLinks D = k+1-q, plainMass l a D

theorem fixed_weight {k q n : ℕ} {P : Finset (Finset (Option (Fin k)))}
    (hp : P ∈ parts univ q) (v : Option (Fin k) → ℕ) (l a : ℂ)
    (hn : 1 ≤ n) (ht : l*totalV v+n*a ≠ 0) :
    constrainedWeight (blockAt hp) q n v l a =
      branchConstant n v l a * (n : ℂ)^(q-1) *
        ∏ B ∈ P, (cellWeight v B)^(B.card-1) := by
  have ee := parts_excess hp
  rw [card_univ, Fintype.card_option, Fintype.card_fin] at ee
  have h := congrArg (fun q' : Polynomial ℂ => q'.coeff (k+1-q))
    (fixed_poly hp v l a hn ht)
  simp only [restrictedPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite,
    mul_one, mul_zero] at h
  rw [constrainedWeight, ← filter_filter, sum_filter]
  simp_rw [eq_comm (a := oldLinks _) (b := k+1-q)]
  rw [h, ← ee, linear_product_top]

def oldTag {k : ℕ} (n : ℕ) : Option (Fin k) → Option (Blocks k n)
  | none => none
  | some i => some (.inl i)

def oldNext {k n : ℕ} {v : Option (Fin k) → ℕ} (D : ForestCode (counts n v)) :
    Option (Fin k) → Option (Option (Fin k))
  | none => none
  | some i => match target D.val (.inl i) with
    | none => some none
    | some (.inl j) => some (some j)
    | some (.inr _) => none

theorem oldNext_iff {k n : ℕ} {v : Option (Fin k) → ℕ} (D : ForestCode (counts n v))
    (i j : Option (Fin k)) :
    oldNext D i = some j ↔ upperLink (target D.val) (oldTag n j) (oldTag n i) := by
  rcases i with _ | i
  · simp [oldNext, upperLink, oldTag]
  cases j <;> simp only [oldNext, upperLink, oldTag] <;>
    rcases he : target D.val (.inl i) with _|(_|_) <;> simp [he]

theorem oldWf {k n : ℕ} {v : Option (Fin k) → ℕ} (D : ForestCode (counts n v)) :
    WellFounded (fun j i => oldNext D i = some j) := by
  have h : WellFounded (InvImage (upperLink (target D.val)) (oldTag n)) :=
    InvImage.wf _ (upper_wf D.property)
  exact h.mono (fun i j e => (oldNext_iff D j i).mp e)

def oldRelated {k n : ℕ} {v : Option (Fin k) → ℕ} (D : ForestCode (counts n v)) :=
  Relation.EqvGen (fun i j => oldNext D i = some j)

theorem preserving_rel {ι γ : Type} {f : ι → Option ι} (g : ι → γ)
    (h : ∀ i j, f i = some j → g i = g j) {i j : ι}
    (r : Relation.EqvGen (fun i j => f i = some j) i j) : g i = g j := by
  induction r with
  | rel i j he => exact h i j he
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

theorem has_terminals {ι : Type} {f : ι → Option ι}
    (hw : WellFounded (fun y x => f x = some y)) :
    ∃ u : ι → ι, (∀ i, f i = none → u i = i) ∧ (∀ i j, f i = some j → u i = u j) ∧
      ∀ i, f (u i) = none ∧ Relation.EqvGen (fun i j => f i = some j) i (u i) := by
  let act (i : ι) (g : ∀ j, f i = some j → ι) : ι :=
    match e : f i with
    | none => i
    | some j => g j e
  let u := hw.fix (C := fun _ => ι) act
  have hstep (i : ι) : u i = (f i).elim i u := by
    rw [show u i = act i (fun j _ => u j) from hw.fix_eq act i]
    unfold act
    split <;> simp [*]
  have hz (i) (e : f i = none) : u i = i := by rw [hstep, e]; rfl
  have hl (i j) (e : f i = some j) : u i = u j := by rw [hstep, e]; rfl
  refine ⟨u,hz,hl,fun i => ?_⟩
  induction i using hw.induction with
  | h i ih =>
    cases e : f i with
    | none =>
      rw [hz i e]
      exact ⟨e, Relation.EqvGen.refl _⟩
    | some j =>
      rw [hl i j e]
      exact ⟨(ih j e).1, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ e) (ih j e).2⟩

theorem terminal_test {ι γ : Type} [Fintype ι] [Fintype γ] {f : ι → Option ι}
    (hw : WellFounded (fun y x => f x = some y)) (g : ι → γ) (hg : Function.Surjective g) :
    (∀ i j, Relation.EqvGen (fun i j => f i = some j) i j ↔ g i = g j) ↔
      (∀ i j, f i = some j → g i = g j) ∧
        (univ.filter (fun i => f i = none)).card = Fintype.card γ := by
  let E := univ.filter fun i => f i = none
  obtain ⟨u,hz,hl,hr⟩ := has_terminals hw
  let q : E → γ := fun i => g i
  have hq (h : ∀ i j, f i = some j → g i = g j) : Function.Surjective q := by
    intro y
    obtain ⟨i,rfl⟩ := hg y
    exact ⟨⟨u i,mem_filter.mpr ⟨mem_univ _, (hr i).1⟩⟩,
      (preserving_rel g h (hr i).2).symm⟩
  constructor
  · intro hc
    have h (i j) (e : f i = some j) := (hc i j).mp (Relation.EqvGen.rel _ _ e)
    have hi : Function.Injective q := by
      intro i j he
      have ht := preserving_rel u hl ((hc i j).mpr he)
      rw [hz _ (mem_filter.mp i.property).2, hz _ (mem_filter.mp j.property).2] at ht
      exact Subtype.ext ht
    exact ⟨h, (Fintype.card_coe E).symm.trans (Fintype.card_congr (Equiv.ofBijective q ⟨hi,hq h⟩))⟩
  · rintro ⟨h,he⟩ i j
    refine ⟨preserving_rel g h,fun hg' => ?_⟩
    have hi := ((Fintype.bijective_iff_surjective_and_card q).mpr
      ⟨hq h,(Fintype.card_coe E).trans he⟩).1
    have hu (b : ι) : u b ∈ E := mem_filter.mpr ⟨mem_univ _,(hr b).1⟩
    have hij : (⟨u i,hu i⟩ : E) = ⟨u j,hu j⟩ :=
      hi ((preserving_rel g h (hr i).2).symm.trans (hg'.trans (preserving_rel g h (hr j).2)))
    have hh := (hr i).2
    rw [show u i = u j from congrArg Subtype.val hij] at hh
    exact Relation.EqvGen.trans _ _ _ hh (Relation.EqvGen.symm _ _ (hr j).2)

theorem confined_iff {k n : ℕ} {γ : Type} {v : Option (Fin k) → ℕ}
    (g : Option (Fin k) → γ) (D : ForestCode (counts n v)) :
    confined g D ↔ ∀ i j, oldNext D i = some j → g i = g j := by
  constructor
  · rintro h (_ | i) j he
    · cases he
    · have hh := h (.inl i)
      unfold ownClass at hh
      rw [oldNext] at he
      rcases h' : target D.val (.inl i) with _ | (b|b) <;>
        rw [h'] at hh he <;> cases he <;> exact hh
  · intro h
    rintro (i|j)
    · unfold ownClass
      rcases h' : target D.val (.inl i) with _ | (b | b)
      · exact h (some i) none (by simp [oldNext,h'])
      · exact h (some i) (some b) (by simp [oldNext,h'])
      · trivial
    · cases target D.val (.inr j) <;> trivial

theorem old_link_count {k n : ℕ} {v : Option (Fin k) → ℕ}
    (D : ForestCode (counts n v)) :
    (univ.filter fun i => oldNext D i = none).card + oldLinks D = k+1 := by
  have hc : oldLinks D = (univ.filter fun i => ¬oldNext D i = none).card := by
    simp only [oldLinks,card_filter,Fintype.sum_sum_type,Fintype.sum_option]
    have hz (j : Fin n) : ¬ (isOld (some (.inr j : Blocks k n)) ∧
        isOld (target D.val (.inr j))) := fun h => h.1
    simp only [hz, ite_false,sum_const_zero,add_zero,oldNext,not_true,zero_add]
    refine sum_congr rfl fun i _ => ?_
    refine ite_congr ?_ (fun _ => rfl) (fun _ => rfl)
    rcases h : target D.val (.inl i) with _ | (b|b) <;> simp [isOld]
  rw [hc, card_filter_add_card_filter_not, card_univ, Fintype.card_option, Fintype.card_fin]

theorem part_test {k n q : ℕ} {P : Finset (Finset (Option (Fin k)))}
    {v : Option (Fin k) → ℕ} (hp : P ∈ parts univ q)
    (D : ForestCode (counts n v)) :
    (∀ i j, oldRelated D i j ↔ blockAt hp i = blockAt hp j) ↔
      confined (blockAt hp) D ∧ oldLinks D = k+1-q := by
  unfold oldRelated
  rw [terminal_test (oldWf D) _ (blockAt_onto hp), Fintype.card_coe, (parts_spec.mp hp).2.1,
    ← confined_iff]
  have ht := old_link_count D
  have hs := parts_le hp
  rw [card_univ, Fintype.card_option, Fintype.card_fin] at hs
  refine and_congr_right fun _ => ?_
  omega

noncomputable def fixedPartition {k n q : ℕ} {P : Finset (Finset (Option (Fin k)))}
    (hp : P ∈ parts univ q) (v : Option (Fin k) → ℕ) (l a : ℂ) : ℂ :=
  ∑ D : ForestCode (counts n v) with
    ∀ i j, oldRelated D i j ↔ blockAt hp i = blockAt hp j, plainMass l a D

def claim_11 : Prop := ∀ (k n q : ℕ) (v : Option (Fin k) → ℕ) (l a : ℝ),
    1 ≤ n → 0 < l → 0 < a → ∀ P : Finset (Finset (Option (Fin k))),
    ∀ hp : P ∈ parts univ q,
    fixedPartition (n := n) hp v l a =
      (l : ℂ) * v none * allRho v l * (∏ B ∈ P, (cellWeight v B)^(B.card-1)) *
        (n : ℂ)^(q-1) * ((l : ℂ)*totalV v + n*a)^(n-1)

theorem prove_claim_11 : claim_11 := by
  intro k n q v l a hn hl ha P hp
  have he : fixedPartition (n := n) hp v l a =
      constrainedWeight (blockAt hp) q n v l a := by
    unfold fixedPartition constrainedWeight
    simp_rw [part_test hp]
  rw [he, fixed_weight hp v _ _ hn (pos_rate v (Or.inl hn) hl ha), branchConstant]
  ring

theorem rank_one_det {γ : Type} [Fintype γ] [DecidableEq γ]
    (c : γ → ℂ) (x : ℂ) (hn : 1 ≤ Fintype.card γ) :
    (Matrix.of (fun i j => (if i = j then x else 0) - c j) : Matrix γ γ ℂ).det =
    (x - ∑ j, c j) * x^(Fintype.card γ-1) := by
  by_cases hx : x = 0
  · subst x
    rcases hn.eq_or_lt with he | he
    · obtain ⟨j,hj⟩ := Fintype.card_eq_one_iff.mp he.symm
      let : Unique γ := ⟨⟨j⟩,hj⟩
      simp [Matrix.det_unique]
    · obtain ⟨i,j,hij⟩ := Fintype.one_lt_card_iff.mp he
      rw [Matrix.det_zero_of_row_eq hij (by ext; simp), zero_pow (by omega), mul_zero]
  let U : Matrix γ Unit ℂ := Matrix.of fun _ _ => x⁻¹
  let W : Matrix Unit γ ℂ := Matrix.of fun _ j => c j
  have he : Matrix.of (fun i j => (if i = j then x else 0) - c j) =
      diagonal (fun _ => x) * (1 - U * W) := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
      Fintype.sum_unique]
    simp [U,W,mul_sub,mul_ite,hx]
  rw [he,det_mul,det_diagonal,prod_const,card_univ,det_one_sub_mul_comm,
    Matrix.det_unique, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply]
  simp only [U,W,of_apply, ← sum_mul, ite_true]
  conv_lhs => lhs; rw [← Nat.sub_add_cancel hn,pow_succ]
  field_simp

noncomputable def activeSum {α γ : Type} [Fintype α] [Fintype γ]
    (g : α → γ) (w : Option α → ℂ) : ℂ :=
  ∑ parent : γ → Option α,
    if leadsToRoot (fun i => (parent i).map g) then ∏ i, w (parent i) else 0

theorem active_det {α γ : Type} [Fintype α] [Fintype γ] [Nonempty γ]
    (g : α → γ) (w : Option α → ℂ) :
    activeSum g w = w none * (∑ j, w j)^(Fintype.card γ-1) := by
  let c := fun j => ∑ b : Option α, if b.map g = some j then w b else 0
  have he (i j : γ) :
      (∑ b : Option α, w b * routeRow i (b.map g) j) =
      (if i = j then ∑ b, w b else 0) - c j := by
    simp only [routeRow,mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero,
      sum_ite_irrel,sum_const_zero,c]
  have hc : (∑ j, w j) - (∑ j, c j) = w none := by
    unfold c
    rw [sum_comm,Fintype.sum_option, Fintype.sum_option]
    simp
  rw [activeSum, ← row_expansion (δ := fun _ : γ => Option α) (fun _ b => b.map g) (fun _ b => w b)]
  simp_rw [he]
  rw [rank_one_det _ _ Fintype.card_pos, hc]

noncomputable def branchIndex {α γ : Type} [Fintype γ] (t : α) (f : γ → Option α) : ℕ :=
  (univ.filter fun b => f b = some t).card

noncomputable def activePolynomial {α γ : Type} [Fintype α] [Fintype γ]
    (g : α → γ) (w : Option α → ℂ) (t : α) : Polynomial ℂ :=
  ∑ f : γ → Option α with leadsToRoot (fun b => (f b).map g),
    C (∏ b, w (f b)) * X^(branchIndex t f)

noncomputable def wRest {α : Type} [Fintype α] (w : Option α → ℂ) (t : α) : ℂ :=
  ∑ i ∈ univ.erase (some t), w i

theorem active_marked {α γ : Type} [Fintype α] [Fintype γ] [Nonempty γ]
    (g : α → γ) (w : Option α → ℂ) (t : α) :
    activePolynomial g w t = C (w none) *
      (C (w (some t)) * X + C (wRest w t))^(Fintype.card γ-1) := by
  apply Polynomial.funext
  intro z
  let u := fun i => w i * if i = some t then z else 1
  have ht : (∑ i, u i) = w (some t)*z + wRest w t := by
    rw [← add_sum_erase _ _ (mem_univ (some t))]
    congr 1
    · simp [u]
    · exact sum_congr rfl fun i hi => by simp [u,(mem_erase.mp hi).1]
  have h₀ : u none = w none := by simp [u]
  have he := active_det g u
  rw [ht, h₀] at he
  simp only [activePolynomial,eval_finsetSum,eval_mul,eval_pow,eval_X,eval_C,eval_add]
  rw [← he,activeSum,sum_filter]
  refine sum_congr rfl fun f _ => ?_
  split
  · simp only [u,prod_mul_distrib,← prod_filter,prod_const,branchIndex]
  · rfl

noncomputable def activePart {α γ : Type} [Fintype α] [Fintype γ]
    (g : α → γ) (w : Option α → ℂ) (t : α) (r : ℕ) : ℂ :=
  ∑ f : γ → Option α with leadsToRoot (fun b => (f b).map g) ∧ branchIndex t f = r-1,
    ∏ b, w (f b)

theorem active_part {α γ : Type} [Fintype α] [Fintype γ] [Nonempty γ]
    (g : α → γ) (w : Option α → ℂ) (t : α) {r : ℕ} (hr : 1 ≤ r) :
    activePart g w t r = w none * (((Fintype.card γ-1).choose (r-1) : ℂ)*
      w (some t)^(r-1)*wRest w t^(Fintype.card γ-r)) := by
  have h := congrArg (fun p : Polynomial ℂ => p.coeff (r-1)) (active_marked g w t)
  simp only [activePolynomial,finsetSum_coeff,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero,
    coefficient_linear,show Fintype.card γ-1-(r-1) = Fintype.card γ-r by omega] at h
  rw [activePart, ← filter_filter, sum_filter]
  simp_rw [eq_comm (a := branchIndex t _) (b := r-1)]
  exact h

noncomputable def offer {k : ℕ} (v : Option (Fin k) → ℕ) (l : ℂ)
    (i : Option (Fin k)) : ℂ := l * v i

theorem sum_offer {k : ℕ} (v : Option (Fin k) → ℕ) (l : ℂ) :
    (∑ i, offer v l i) = l * totalV v := by
  simp only [offer, ← mul_sum, totalV, restV, Fintype.sum_option, Nat.cast_add, Nat.cast_sum]

noncomputable def twigOptions {k : ℕ} (J : Finset (Finset (Fin k)))
    (q n : ℕ) (x a : ℂ) : ℂ :=
  ∑ p ∈ Icc q n, ∑ I ∈ parts (univ : Finset (Fin n)) p,
      injectionSum J (pickedCard I) * x^(p-q) * attachMass I a

noncomputable def oldPartitionPart {k : ℕ} (n q : ℕ) (x a : ℂ) : ℂ :=
  ∑ J ∈ parts (univ : Finset (Fin k)) q, twigOptions J q n x a

noncomputable def groupWeight {k : ℕ} (n r : ℕ) (v : Option (Fin k) → ℕ)
    (l a : ℂ) (t : Fin k) : ℂ :=
  allRho v l * ∑ q ∈ Icc 1 k,
    ∑ J ∈ (parts (univ : Finset (Fin k)) q).attach,
      activePart (blockAt J.property) (offer v l) t r *
        twigOptions J.val q n (l*totalV v) a

theorem group_by_size {k : ℕ} (n r : ℕ) (v : Option (Fin k) → ℕ)
    (l a : ℂ) (t : Fin k) (hr : 1 ≤ r) :
    groupWeight n r v l a t = l*v none*allRho v l *
      ∑ q ∈ Icc r k, ((q-1).choose (r-1) : ℂ) * (l*v (some t))^(r-1) *
        wRest (offer v l) t^(q-r) * oldPartitionPart (k := k) n q (l*totalV v) a := by
  let b := fun q : ℕ => ((q-1).choose (r-1) : ℂ) * (l*v (some t))^(r-1) *
      wRest (offer v l) t^(q-r) * oldPartitionPart (k := k) n q (l*totalV v) a
  have he : Icc r k = (Icc 1 k).filter (fun q => r ≤ q) := by
    ext q
    simp only [mem_Icc,mem_filter]
    omega
  change _ = _ * ∑ q ∈ Icc r k, b q
  rw [groupWeight, he, sum_filter, mul_sum, mul_sum]
  refine sum_congr rfl fun q hq => ?_
  have hg : (if r ≤ q then b q else 0) = b q := by
    split
    · rfl
    · simp [b, Nat.choose_eq_zero_of_lt (show q-1 < r-1 by
        have := (mem_Icc.mp hq).1; omega)]
  rw [hg]
  unfold b oldPartitionPart
  rw [← sum_attach (parts (univ : Finset (Fin k)) q)]
  simp only [mul_sum]
  refine sum_congr rfl fun J _ => ?_
  have hj : Fintype.card ↥J.val = q := (Fintype.card_coe _).trans (parts_spec.mp J.property).2.1
  have : Nonempty ↥J.val := Fintype.card_pos_iff.mp (hj.symm ▸ (mem_Icc.mp hq).1)
  rw [active_part _ _ _ hr, hj]
  unfold offer
  ring

theorem split_binomial (x y : ℂ) {q : ℕ} (hq : 1 ≤ q) :
    (∑ r ∈ Icc 1 q, ((q-1).choose (r-1) : ℂ)*x^(r-1)*y^(q-r)) =
      (x+y)^(q-1) := by
  have he : Icc 1 q = Ico 1 (q+1) := by ext j; simp
  rw [he, sum_Ico_eq_sum_range, Nat.add_sub_cancel, add_pow, Nat.sub_add_cancel hq]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.add_comm 1, Nat.add_sub_cancel, show q-(i+1) = q-1-i by omega]
  ring

theorem rebalance_tuples (k n : ℕ) (x a : ℂ) :
    (∑ q ∈ Icc 1 k, x^(q-1)*oldPartitionPart (k := k) n q x a) =
      tupleExpansion k n x a := by
  unfold oldPartitionPart twigOptions tupleExpansion
  refine sum_congr rfl fun q hq => ?_
  simp only [mul_sum]
  refine sum_congr rfl fun J _ => sum_congr rfl fun p hp => sum_congr rfl fun I _ => ?_
  have hq' := (mem_Icc.mp hq).1
  have hp' := (mem_Icc.mp hp).1
  have he : x^(q-1)*x^(p-q) = x^(p-1) := by rw [← pow_add]; congr 1; omega
  rw [← he]
  ring

theorem wRest_full {α : Type} [Fintype α] (w : Option α → ℂ) (t : α) :
    w (some t) + wRest w t = ∑ i, w i :=
  add_sum_erase univ w (mem_univ _)

theorem sum_groups {k : ℕ} (n : ℕ) (v : Option (Fin k) → ℕ)
    (l a : ℂ) (t : Fin k) :
    (∑ r ∈ Icc 1 k, groupWeight n r v l a t) =
    l*v none*allRho v l * tupleExpansion k n (l*totalV v) a := by
  have he (r : ℕ) (hr : r ∈ Icc 1 k) := group_by_size n r v l a t (mem_Icc.mp hr).1
  rw [sum_congr rfl he, ← mul_sum, switch_triangle k k, ← rebalance_tuples]
  congr 1
  refine sum_congr rfl fun q hq => ?_
  rw [min_eq_right (mem_Icc.mp hq).2, ← sum_mul, split_binomial _ _ (mem_Icc.mp hq).1]
  have ht : l*v (some t) + wRest (offer v l) t = l*totalV v :=
    (wRest_full (offer v l) t).trans (sum_offer v l)
  rw [ht]

def claim_12 : Prop := ∀ k n r : ℕ, ∀ (t : Fin k) (v : Option (Fin k) → ℕ) (l a : ℝ),
    1 ≤ n → 1 ≤ r → r ≤ k → 0 < l → 0 < a →
    groupWeight n r v l a t = (l : ℂ)*v none*allRho v l *
      ∑ q ∈ Icc r k, ((q-1).choose (r-1) : ℂ) * ((l : ℂ)*v (some t))^(r-1) *
        wRest (offer v l) t^(q-r) * oldPartitionPart (k := k) n q ((l : ℂ)*totalV v) a

theorem prove_claim_12 : claim_12 := by
  intro k n r t v l a _ hr _ _ _
  exact group_by_size n r v l a t hr

def claim_13 : Prop := ∀ k n : ℕ, ∀ (t : Fin k) (v : Option (Fin k) → ℕ) (l a : ℝ),
    1 ≤ n → 0 < l → 0 < a →
    (∑ r ∈ Icc 1 k, groupWeight n r v l a t) = Qsep n v l a

theorem prove_claim_13 : claim_13 := by
  intro k n t v l a hn hl ha
  rw [sum_groups,prove_claim_8 k n v l a (Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt t.isLt)) hn hl ha]

theorem orient_tree {ι : Type} [Fintype ι] {G : SimpleGraph (Option ι)}
    (h : G.IsTree) : ∃ f : ι → Option ι, ∃ hf : leadsToRoot f, reduced hf = G := by
  have ht (i : ι) : ∃ j, G.Adj (some i) j ∧ G.dist j none < G.dist (some i) none := by
    obtain ⟨p,hp⟩ := h.connected.exists_walk_length_eq_dist (some i) none
    cases p with
    | cons h q =>
      exact ⟨_,h, (SimpleGraph.dist_le q).trans_lt (by rw [← hp, SimpleGraph.Walk.length_cons]; omega)⟩
  choose f hf using ht
  have hl : leadsToRoot f := by
    intro A hA
    obtain ⟨i,hi,hm⟩ := A.exists_min_image (fun i => G.dist (some i) none) hA
    refine ⟨i,hi,fun j hj he => ?_⟩
    have he' := (hf i).2
    rw [he] at he'
    exact (not_lt.mpr (hm j hj)) he'
  have he : reduced hl ≤ G := by
    rintro s t (⟨i,rfl,rfl⟩ | ⟨i,rfl,rfl⟩)
    · exact (hf i).1
    · exact (hf i).1.symm
  have hm := SimpleGraph.maximal_isAcyclic_iff_isTree.mpr (reduced_tree hl)
  exact ⟨f,hl,le_antisymm he (hm.2 h.isAcyclic he)⟩

noncomputable def orientEquiv (ι : Type) [Fintype ι] :
    {f : ι → Option ι // leadsToRoot f} ≃ {G : SimpleGraph (Option ι) // G.IsTree} :=
  Equiv.ofBijective (fun f => ⟨reduced f.property, reduced_tree f.property⟩) (by
    constructor
    · rintro ⟨f,h⟩ ⟨g,h'⟩ he
      have hh : reduced h = reduced h' := congrArg Subtype.val he
      exact Subtype.ext (orientation_unique h h' fun _ _ ha => hh ▸ ha)
    · rintro ⟨G,h⟩
      obtain ⟨f,hf,he⟩ := orient_tree h
      exact ⟨⟨f,hf⟩,Subtype.ext he⟩)

theorem count_routes (α : Type) [Fintype α] [Nonempty α] :
    (Nat.card {f : α → Option α // leadsToRoot f} : ℂ) =
      ((Fintype.card α : ℂ)+1)^(Fintype.card α-1) := by
  rw [Nat.card_eq_fintype_card]
  have h := active_det (id : α → α) (fun _ => 1)
  have he (f : α → Option α) :
      leadsToRoot (fun i => (f i).map id) = leadsToRoot f := by simp
  simp only [activeSum, he, prod_const_one, sum_const, card_univ,Fintype.card_option,
    nsmul_eq_mul,mul_one,one_mul] at h
  have hd : ∀ f : α → Option α,
      f ∈ univ.filter (fun f : α → Option α => leadsToRoot f) ↔ leadsToRoot f := by simp
  rw [← sum_filter] at h
  have hs := sum_subtype (F := inferInstanceAs (Fintype {f : α → Option α // leadsToRoot f})) _ hd (fun _ => (1 : ℂ))
  have hc := hs.symm.trans h
  simpa using hc

def claim_14 : Prop := ∀ k : ℕ,
    (Nat.card {G : SimpleGraph (Option (Fin k)) // G.IsTree} : ℂ) =
      ((k : ℂ)+1)^((k : ℤ)-1)

theorem prove_claim_14 : claim_14 := by
  intro k
  rw [← Nat.card_congr (orientEquiv (Fin k)), Nat.card_eq_fintype_card]
  by_cases hk : k = 0
  · subst k
    have he : Fintype.card {f : Fin 0 → Option (Fin 0) // leadsToRoot f} = 1 := by
      apply Fintype.card_eq_one_iff.mpr
      have h₀ : leadsToRoot (fun _ : Fin 0 => (none : Option (Fin 0))) := by
        rintro _ ⟨i,_⟩
        exact Fin.elim0 i
      exact ⟨⟨_,h₀⟩, fun y => Subtype.ext (funext fun i => Fin.elim0 i)⟩
    simp [he]
  have : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
  rw [← Int.natCast_one, ← Nat.cast_sub (by omega : 1 ≤ k), zpow_natCast]
  simpa [Nat.card_eq_fintype_card] using count_routes (Fin k)

def beforeLast {k : ℕ} (v : Option (Fin (k+1)) → ℕ) (i : Option (Fin k)) : ℕ :=
  v (i.map Fin.castSucc)

noncomputable def subsetFactor {k : ℕ} (v : Option (Fin k) → ℕ) (i : Option (Fin k)) : ℂ :=
  match i with
  | none => 1
  | some j => (2 : ℂ)^v (some j) - 1

noncomputable def plainExpansion {k : ℕ} (v : Option (Fin (k+1)) → ℕ) : ℂ :=
  let w := beforeLast v
  (v none : ℂ)*((2 : ℂ)^v (some (Fin.last k))-1) *
    ∑ p ∈ Icc 1 (k+1), (v (some (Fin.last k)) : ℂ)^(p-1) *
      ∑ P ∈ parts (univ : Finset (Option (Fin k))) p,
        ∏ B ∈ P, (cellWeight w B)^(B.card-1) * ∏ i ∈ B, subsetFactor w i

theorem expand_partition {k : ℕ} (v : Option (Fin k) → ℕ) (p : ℕ) :
    (∑ P ∈ parts (univ : Finset (Option (Fin k))) p,
      ∏ B ∈ P, (cellWeight v B)^(B.card-1) * ∏ i ∈ B, subsetFactor v i) =
      (∏ i, subsetFactor v i) * forestSum univ p (fun i => (v i : ℂ)) := by
  rw [forestSum,mul_sum]
  refine sum_congr rfl fun P hp => ?_
  rw [prod_mul_distrib,prod_over_parts hp, mul_comm]
  rfl

theorem last_volume {k : ℕ} (v : Option (Fin (k+1)) → ℕ) :
    (v (some (Fin.last k)) : ℂ) + (∑ i, (beforeLast v i : ℂ)) = (totalV v : ℂ) := by
  rw [Fintype.sum_option,totalV,restV,Fin.sum_univ_castSucc (fun i => v (some i))]
  simp [beforeLast]
  ring

def claim_15 : Prop := ∀ k : ℕ, ∀ v : Option (Fin (k+1)) → ℕ,
    (Nm v : ℂ) = plainExpansion v

theorem prove_claim_15 : claim_15 := by
  intro k v
  have hp := partition_binomial (univ_nonempty (α := Option (Fin k)))
    (fun i => (beforeLast v i : ℂ)) (v (some (Fin.last k)) : ℂ)
  rw [card_univ,Fintype.card_option,Fintype.card_fin, Nat.add_sub_cancel,last_volume] at hp
  have hρ : (∏ i, subsetFactor (beforeLast v) i) =
      ∏ i : Fin k, ((2 : ℂ)^v (some i.castSucc) - 1) := by
    rw [Fintype.prod_option]
    simp [subsetFactor,beforeLast]
  rw [prove_claim_5 (k+1) v (Or.inl (by omega)),plainExpansion]
  simp_rw [expand_partition, mul_left_comm _ (∏ i, subsetFactor (beforeLast v) i)]
  rw [← mul_sum, hp, hρ, Fin.prod_univ_castSucc (fun i => (2 : ℂ)^v (some i)-1)]
  rw [show ((k+1 : ℕ) : ℤ)-1 = (k : ℤ) by omega, zpow_natCast]
  ring

def claim_16 : Prop := ∀ n : ℕ, ∀ (v : Option (Fin 1) → ℕ) (l a : ℝ),
    1 ≤ n → 0 < l → 0 < a →
    Qsep n v l a = (l : ℂ)*v none*rhoForest (v (some 0)) l *
      ∑ p ∈ Icc 1 n, ∑ I ∈ parts (univ : Finset (Fin n)) p,
        ∑ B ∈ I, (B.card : ℂ) * ((l : ℂ)*totalV v)^(p-1) * attachMass I a

theorem prove_claim_16 : claim_16 := by
  intro n v l a hn hl ha
  rw [prove_claim_7 1 n v l a le_rfl hn hl ha, pow_one]
  have hh (p) (I : Finset (Finset (Fin n))) (hi : I ∈ parts univ p) :
      (∑ B ∈ I, (B.card : ℂ)) = n := by
    simpa [nsmul_eq_mul] using sum_over_parts hi (fun _ => (1 : ℂ))
  rw [← condensed_sum n hn, allRho, Fin.prod_univ_one, mul_assoc _ (n : ℂ), mul_sum]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun I hi => ?_
  rw [← sum_mul, ← sum_mul, hh p I hi, mul_assoc]

noncomputable def shiftBlock {α : Type} (x : α → ℂ) (i : α) (B : Finset α) :
    Polynomial ℂ :=
  if i ∈ B then (X+C (∑ j ∈ B,x j))^(B.card-1) else C (blockW x B)

noncomputable def shiftPartition {α : Type} (s : Finset α) (p : ℕ) (x : α → ℂ) (i : α) :
    Polynomial ℂ :=
  ∑ P ∈ parts s p, ∏ B ∈ P, shiftBlock x i B

theorem shift_evaluates {α : Type} (s : Finset α) (p : ℕ) (x : α → ℂ) (i : α) (z : ℂ) :
    (shiftPartition s p x i).eval z = forestSum s p (shiftEntry x i z) := by
  rw [shiftPartition, eval_finsetSum, forestSum]
  refine sum_congr rfl fun P _ => ?_
  rw [Polynomial.eval_prod]
  refine prod_congr rfl fun B _ => ?_
  by_cases hi : i ∈ B
  · rw [shiftBlock, ite_eq_left hi, blockW, shift_sum x z hi, eval_pow, eval_add,eval_X,eval_C]
  · have he : ∀ j ∈ B, shiftEntry x i z j = x j :=
      fun j hj => ite_eq_right (show j ≠ i from fun h => hi (h ▸ hj))
    rw [shiftBlock, ite_eq_right hi, eval_C, blockW, blockW, sum_congr rfl he]

noncomputable def diffZero (d : ℕ) (f : Polynomial ℂ) : ℂ :=
  (derivative^[d] f).eval 0

theorem partial_one {α : Type} {s : Finset α} {p : ℕ} {P : Finset (Finset α)}
    (hP : P ∈ parts s p) {B : Finset α} (hB : B ∈ P) {i : α} (hi : i ∈ B)
    (x : α → ℂ) (d : ℕ) :
    diffZero d (∏ D ∈ P, shiftBlock x i D) =
      (∏ D ∈ P.erase B, blockW x D) * diffZero d (shiftBlock x i B) := by
  have he : (∏ D ∈ P.erase B, shiftBlock x i D) = C (∏ D ∈ P.erase B, blockW x D) := by
    rw [map_prod]
    refine prod_congr rfl fun D hd => ?_
    exact ite_eq_right (fun hh => (mem_erase.mp hd).1
      (part_distinct hP (mem_erase.mp hd).2 hB hh hi))
  rw [← prod_erase_mul _ _ hB, he, diffZero, iterate_derivative_C_mul, eval_mul, eval_C]
  rfl

theorem partial_grouped {α : Type} (s : Finset α) (p : ℕ) (x : α → ℂ) (d : ℕ) :
    (∑ i ∈ s, diffZero d (shiftPartition s p x i)) =
      ∑ P ∈ parts s p, ∑ B ∈ P,
        (∏ D ∈ P.erase B, blockW x D) * ∑ i ∈ B, diffZero d (shiftBlock x i B) := by
  simp only [diffZero,shiftPartition,iterate_derivative_sum,eval_finsetSum]
  rw [sum_comm]
  refine sum_congr rfl fun P hp => ?_
  rw [← sum_over_parts hp (fun i => (derivative^[d] (∏ D ∈ P,shiftBlock x i D)).eval 0)]
  refine sum_congr rfl fun B hb => ?_
  rw [mul_sum]
  exact sum_congr rfl fun i hi => partial_one hp hb hi x d

noncomputable def groupedPartial {α : Type} (s : Finset α) (p d : ℕ) (x : α → ℂ) : ℂ :=
  ∑ P ∈ parts s p, ∑ B ∈ P,
    (∏ D ∈ P.erase B, blockW x D) * ∑ i ∈ B, diffZero d (shiftBlock x i B)

def claim_17 : Prop := ∀ m p n : ℕ, 1 ≤ p → p ≤ m → 2 ≤ n → n ≤ m+1-p →
    ∀ x : Fin m → ℂ,
    (∑ i, diffZero (n-1) (shiftPartition univ p x i)) =
      groupedPartial univ p (n-1) x

theorem prove_claim_17 : claim_17 := by
  intro m p n _ _ _ _ x
  exact partial_grouped univ p x (n-1)

theorem sum_derivative_formula {α : Type} (s : Finset α) (p d : ℕ) (x : α → ℂ) :
    (∑ i ∈ s, diffZero d (shiftPartition s (p+1) x i)) =
      ((d+1).factorial : ℂ) * markedTerm s (p+1) (d+1) x := by
  have h : (∑ i ∈ s, shiftPartition s (p+1) x i) = derivative (markedPoly s p x) := by
    apply Polynomial.funext
    intro z
    simp only [eval_finsetSum, shift_evaluates, derivative_marked]
  have hm : (markedPoly s p x).coeff (d+1) = markedTerm s (p+1) (d+1) x := by
    have he := marked_coeff s p (d+1) x
    simp only [Nat.succ_ne_zero,ite_false,zero_add] at he
    rw [marked_identity,coeff_C_mul,coeff_X_add_C_pow,he]
    ring
  simp only [diffZero, ← eval_finsetSum, ← iterate_derivative_sum]
  rw [h, ← Function.iterate_succ_apply, ← coeff_zero_eq_eval_zero, coeff_iterate_derivative,
    Nat.zero_add, Nat.descFactorial_self, nsmul_eq_mul,hm]

end Audit.A4012

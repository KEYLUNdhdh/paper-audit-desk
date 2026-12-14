import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3646

open Finset BigOperators
open Classical
noncomputable local instance auditDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-! Lemma 5.6 of 0808.3760 (Hypergraph Ramsey numbers):
    F_2(s) = T(s) for all positive integers s.

    Vertices are Fin s (paper's 1..s shifted by one).  For a < b,
    c a b = true  means edge {a,b} has colour I,
    c a b = false means edge {a,b} has colour II.
-/


/-- The tournament induced by a two-colouring: v -> u. -/
def out {s : ℕ} (c : Fin s → Fin s → Bool) (v u : Fin s) : Prop :=
  v ≠ u ∧ ((v < u ∧ c v u = true) ∨ (u < v ∧ c u v = false))

/-- An (I,I,II) triple a < b < d. -/
def good3 {s : ℕ} (c : Fin s → Fin s → Bool) (p : Fin s × Fin s × Fin s) : Prop :=
  p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧
    c p.1 p.2.1 = true ∧ c p.2.1 p.2.2 = true ∧ c p.1 p.2.2 = false

noncomputable def goodCount (s : ℕ) (c : Fin s → Fin s → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin s × Fin s × Fin s)).filter (good3 c)).card

noncomputable def F2 (s : ℕ) : ℕ :=
  (Finset.univ : Finset (Fin s → Fin s → Bool)).sup (fun c => goodCount s c)

def Tval (s : ℕ) : ℕ :=
  if s % 2 = 1 then (s + 1) * s * (s - 1) / 24 else (s + 2) * s * (s - 2) / 24

noncomputable def outNbr {s : ℕ} (c : Fin s → Fin s → Bool) (v : Fin s) : Finset (Fin s) :=
  Finset.univ.filter (fun u => out c v u)

abbrev GoodTy (s : ℕ) (c : Fin s → Fin s → Bool) := {p : Fin s × Fin s × Fin s // good3 c p}

abbrev SrcTy (s : ℕ) (c : Fin s → Fin s → Bool) :=
  Σ v : Fin s, {T : Finset (Fin s) // T ⊆ outNbr c v ∧ T.card = 2}

abbrev TriTy (s : ℕ) := {T : Finset (Fin s) // T.card = 3}

lemma out_not_self {s : ℕ} {c : Fin s → Fin s → Bool} {v : Fin s} : ¬ out c v v := by
  intro h
  exact h.1 rfl

lemma out_antisymm {s : ℕ} {c : Fin s → Fin s → Bool} {v u : Fin s}
    (h : out c v u) : ¬ out c u v := by
  intro h'
  rcases h with ⟨_, h₁ | h₂⟩
  · rcases h' with ⟨_, h₁' | h₂'⟩
    · exact (lt_asymm h₁.1 h₁'.1)
    · simp [h₁.2] at h₂'
  · rcases h' with ⟨_, h₁' | h₂'⟩
    · simp [h₂.2] at h₁'
    · exact (lt_asymm h₂.1 h₂'.1)

lemma good3_out {s : ℕ} {c : Fin s → Fin s → Bool} {p : Fin s × Fin s × Fin s}
    (h : good3 c p) : out c p.1 p.2.1 ∧ out c p.2.1 p.2.2 ∧ out c p.2.2 p.1 := by
  rcases p with ⟨a, b, d⟩
  rcases h with ⟨hab, hbd, hi1, hi2, hii⟩
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨ne_of_lt hab, Or.inl ⟨hab, hi1⟩⟩
  · exact ⟨ne_of_lt hbd, Or.inl ⟨hbd, hi2⟩⟩
  · exact ⟨ne_of_gt (lt_trans hab hbd), Or.inr ⟨lt_trans hab hbd, hii⟩⟩

/-- Map a good triple or a source-pair to the underlying 3-element set. -/
noncomputable def toTri {s : ℕ} (c : Fin s → Fin s → Bool) :
    GoodTy s c ⊕ SrcTy s c → TriTy s
  | Sum.inl ⟨⟨a, b, d⟩, h⟩ => ⟨{a, b, d}, by
      rcases h with ⟨hab, hbd, _, _, _⟩
      simp [hab.ne, hbd.ne, (lt_trans hab hbd).ne]⟩
  | Sum.inr ⟨v, ⟨T, hT⟩⟩ => ⟨insert v T, by
      have hvnot : v ∉ T := by
        intro hv
        have hout : out c v v := (Finset.mem_filter.mp (hT.1 hv)).2
        exact (out_antisymm hout) hout
      simp [hvnot, hT.2]⟩

/-- Minimum of a sorted triple is characterised by being the minimum element. -/
lemma min_three_eq {s : ℕ} (a b d a' : Fin s) (hab : a < b) (hbd : b < d)
    (hmem : a' ∈ ({a, b, d} : Finset (Fin s)))
    (hmin : ∀ x ∈ ({a, b, d} : Finset (Fin s)), a' ≤ x) : a' = a := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl
  · rfl
  · have haa : a' ≤ a := hmin a (by simp)
    omega
  · have haa : a' ≤ a := hmin a (by simp)
    omega

lemma no_good_eq_src {s : ℕ} {c : Fin s → Fin s → Bool}
    {a b d v : Fin s} {T : Finset (Fin s)}
    (hab : a < b) (hbd : b < d) (hg : good3 c (a, b, d))
    (hT : T ⊆ outNbr c v ∧ T.card = 2)
    (hset : ({a, b, d} : Finset (Fin s)) = insert v T) : False := by
  have hout := good3_out hg
  have hv_mem : v ∈ ({a, b, d} : Finset (Fin s)) := by
    rw [hset]
    simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
  rcases hv_mem with hva | hvb | hvd
  · have hdT : d ∈ T := by
      have hdins : d ∈ insert v T := by rw [← hset]; simp
      simpa [hva, ne_of_gt (lt_trans hab hbd)] using hdins
    have ho : out c a d := by
      have : out c v d := (Finset.mem_filter.mp (hT.1 hdT)).2
      simpa [hva] using this
    exact (out_antisymm hout.2.2) ho
  · have haT : a ∈ T := by
      have hains : a ∈ insert v T := by rw [← hset]; simp
      simpa [hvb, ne_of_lt hab] using hains
    have ho : out c b a := by
      have : out c v a := (Finset.mem_filter.mp (hT.1 haT)).2
      simpa [hvb] using this
    exact (out_antisymm hout.1) ho
  · have hbT : b ∈ T := by
      have hbins : b ∈ insert v T := by rw [← hset]; simp
      simpa [hvd, ne_of_lt hbd] using hbins
    have ho : out c d b := by
      have : out c v b := (Finset.mem_filter.mp (hT.1 hbT)).2
      simpa [hvd] using this
    exact (out_antisymm hout.2.1) ho

lemma toTri_inj {s : ℕ} (c : Fin s → Fin s → Bool) : Function.Injective (toTri c) := by
  intro x y hxy
  cases x with
  | inl g =>
      cases y with
      | inl g' =>
          rcases g with ⟨⟨a, b, d⟩, hg⟩
          rcases g' with ⟨⟨a', b', d'⟩, hg'⟩
          rcases hg with ⟨hab, hbd, _, _, _⟩
          rcases hg' with ⟨ha'b', hb'd', _, _, _⟩
          have hset : ({a, b, d} : Finset (Fin s)) = {a', b', d'} := by
            simpa [toTri] using congrArg Subtype.val hxy
          have hmin_a : ∀ x ∈ ({a, b, d} : Finset (Fin s)), a ≤ x := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact le_rfl
            · exact le_of_lt hab
            · exact le_trans (le_of_lt hab) (le_of_lt hbd)
          have hmin_a' : ∀ x ∈ ({a', b', d'} : Finset (Fin s)), a' ≤ x := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact le_rfl
            · exact le_of_lt ha'b'
            · exact le_trans (le_of_lt ha'b') (le_of_lt hb'd')
          have haa' : a = a' := by
            apply le_antisymm
            · apply hmin_a
              rw [hset]
              simp
            · apply hmin_a'
              rw [← hset]
              simp
          subst a'
          have hmin_b : ∀ x ∈ ({b, d} : Finset (Fin s)), b ≤ x := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact le_rfl
            · exact le_of_lt hbd
          have hmin_b' : ∀ x ∈ ({b', d'} : Finset (Fin s)), b' ≤ x := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact le_rfl
            · exact le_of_lt hb'd'
          have hb_mem : b ∈ ({b', d'} : Finset (Fin s)) := by
            have : b ∈ ({a, b', d'} : Finset (Fin s)) := by rw [← hset]; simp
            simpa [ne_of_gt hab] using this
          have hb'_mem : b' ∈ ({b, d} : Finset (Fin s)) := by
            have : b' ∈ ({a, b, d} : Finset (Fin s)) := by rw [hset]; simp
            simpa [ne_of_gt ha'b'] using this
          have hbb' : b = b' := le_antisymm (hmin_b b' hb'_mem) (hmin_b' b hb_mem)
          subst b'
          have hdd' : d = d' := by
            have hd_mem : d ∈ ({a, b, d'} : Finset (Fin s)) := by rw [← hset]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem
            rcases hd_mem with h | h | h
            · exact False.elim ((ne_of_gt (lt_trans hab hbd)) h)
            · exact False.elim ((ne_of_gt hbd) h)
            · exact h
          subst d'
          apply congrArg Sum.inl
          exact Subtype.ext (by rfl)
      | inr t' =>
          rcases g with ⟨⟨a, b, d⟩, hg⟩
          rcases t' with ⟨v, ⟨T, hT⟩⟩
          have hab : a < b := hg.1
          have hbd : b < d := hg.2.1
          have hset : ({a, b, d} : Finset (Fin s)) = insert v T := by
            simpa [toTri] using congrArg Subtype.val hxy
          exact False.elim (no_good_eq_src hab hbd hg hT hset)
  | inr t =>
      cases y with
      | inl g' =>
          rcases t with ⟨v, ⟨T, hT⟩⟩
          rcases g' with ⟨⟨a, b, d⟩, hg⟩
          have hab : a < b := hg.1
          have hbd : b < d := hg.2.1
          have hset : insert v T = ({a, b, d} : Finset (Fin s)) := by
            simpa [toTri] using congrArg Subtype.val hxy
          exact False.elim (no_good_eq_src hab hbd hg hT hset.symm)
      | inr t' =>
          rcases t with ⟨v, ⟨T, hT⟩⟩
          rcases t' with ⟨v', ⟨T', hT'⟩⟩
          have hset : insert v T = insert v' T' := by
            simpa [toTri] using congrArg Subtype.val hxy
          by_cases hvv' : v = v'
          · subst v'
            have hvnot : v ∉ T := by
              intro hv
              have hout : out c v v := (Finset.mem_filter.mp (hT.1 hv)).2
              exact (out_antisymm hout) hout
            have hvnot' : v ∉ T' := by
              intro hv
              have hout : out c v v := (Finset.mem_filter.mp (hT'.1 hv)).2
              exact (out_antisymm hout) hout
            have hTT : T = T' := by
              have hh := congrArg (fun U : Finset (Fin s) => U.erase v) hset
              simpa [hvnot, hvnot'] using hh
            subst T'
            apply congrArg Sum.inr
            apply Sigma.ext
            · rfl
            · simp
          · have hv_in_T' : v ∈ T' := by
              have : v ∈ insert v' T' := by rw [← hset]; simp
              simpa [hvv'] using this
            have hv'_in_T : v' ∈ T := by
              have : v' ∈ insert v T := by rw [hset]; simp
              simpa [hvv', eq_comm] using this
            have ho1 : out c v v' := (Finset.mem_filter.mp (hT.1 hv'_in_T)).2
            have ho2 : out c v' v := (Finset.mem_filter.mp (hT'.1 hv_in_T')).2
            exact False.elim ((out_antisymm ho1) ho2)

lemma card_GoodTy {s : ℕ} (c : Fin s → Fin s → Bool) :
    Fintype.card (GoodTy s c) = goodCount s c := by
  rw [Fintype.card_subtype]
  rfl

lemma card_TriTy (s : ℕ) : Fintype.card (TriTy s) = s.choose 3 := by
  rw [Fintype.card_subtype]
  have hset : ({T : Finset (Fin s) | T.card = 3} : Finset (Finset (Fin s))) =
      (Finset.univ : Finset (Fin s)).powersetCard 3 := by
    ext T
    simp [Finset.mem_powersetCard]
  rw [hset, Finset.card_powersetCard]
  simp

lemma card_SrcTy {s : ℕ} (c : Fin s → Fin s → Bool) :
    Fintype.card (SrcTy s c) = ∑ v : Fin s, (outNbr c v).card.choose 2 := by
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Fintype.card_subtype]
  have hset : ({T : Finset (Fin s) | T ⊆ outNbr c v ∧ T.card = 2} : Finset (Finset (Fin s))) =
      (outNbr c v).powersetCard 2 := by
    ext T
    simp [Finset.mem_powersetCard]
  rw [hset, Finset.card_powersetCard]

lemma injection_bound {s : ℕ} (c : Fin s → Fin s → Bool) :
    goodCount s c + ∑ v : Fin s, (outNbr c v).card.choose 2 ≤ s.choose 3 := by
  have h := Fintype.card_le_of_injective (toTri c) (toTri_inj c)
  rw [Fintype.card_sum, card_GoodTy, card_SrcTy, card_TriTy] at h
  exact h

lemma two_choose (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  have hdiv : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk]; refine ⟨k * (2*k - 1), ?_⟩; ring
    · rw [hk]; simp only [Nat.add_sub_cancel]; refine ⟨(2*k+1) * k, ?_⟩; ring
  omega

lemma six_choose_three (s : ℕ) : 6 * s.choose 3 = s*(s-1)*(s-2) := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  norm_num
  have h6 : 6 ∣ s*(s-1)*(s-2) := by
    have h2 : 2 ∣ s*(s-1)*(s-2) := by
      exact dvd_mul_of_dvd_left ⟨s.choose 2, (two_choose s).symm⟩ (s-2)
    have h3 : 3 ∣ s*(s-1)*(s-2) := by
      have hm : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
      rcases hm with h0 | h1 | h2'
      · simpa [mul_assoc] using (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) ((s-1)*(s-2)))
      · have h : 3 ∣ s - 1 := by omega
        simpa [mul_assoc] using (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h (s-2)) s)
      · have h : 3 ∣ s - 2 := by omega
        exact dvd_mul_of_dvd_right h (s*(s-1))
    have hc : Nat.Coprime 2 3 := by norm_num
    exact hc.mul_dvd_of_dvd_of_dvd h2 h3
  have h6' : 6 ∣ (s - 2) * ((s - 1) * s) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using h6
  rw [Nat.mul_div_cancel' h6']
  ring

lemma sum_ne_self_count (s : ℕ) (v : Fin s) : (∑ u : Fin s, if v = u then (0:ℕ) else 1) = s - 1 := by
  calc
    (∑ u : Fin s, if v = u then (0:ℕ) else 1) = ∑ u : Fin s, if u ≠ v then (1:ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro u hu
      by_cases h : u = v
      · simp [h]
      · simp [h, Ne.symm h]
    _ = (Finset.filter (fun u : Fin s => u ≠ v) Finset.univ).card := by
      have h := Finset.sum_boole (R := ℕ) (fun u : Fin s => u ≠ v) (Finset.univ : Finset (Fin s))
      simpa using h
    _ = s - 1 := by
      have hf : (Finset.filter (fun u : Fin s => u ≠ v) Finset.univ) = Finset.univ.erase v := by
        ext u
        simp [eq_comm]
      rw [hf, Finset.card_erase_of_mem]
      · simp
      · simp

lemma out_xor {s : ℕ} {c : Fin s → Fin s → Bool} {v u : Fin s} (hne : v ≠ u) :
    out c v u ∨ out c u v := by
  by_cases hlt : v < u
  · by_cases hc : c v u = true
    · exact Or.inl ⟨hne, Or.inl ⟨hlt, hc⟩⟩
    · have hcf : c v u = false := Bool.eq_false_of_ne_true hc
      exact Or.inr ⟨Ne.symm hne, Or.inr ⟨hlt, hcf⟩⟩
  · have hgt : u < v := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne)
    by_cases hc : c u v = true
    · exact Or.inr ⟨Ne.symm hne, Or.inl ⟨hgt, hc⟩⟩
    · have hcf : c u v = false := Bool.eq_false_of_ne_true hc
      exact Or.inl ⟨hne, Or.inr ⟨hgt, hcf⟩⟩

lemma out_indicator {s : ℕ} {c : Fin s → Fin s → Bool} (v u : Fin s) :
    (if out c v u then (1:ℕ) else 0) + (if out c u v then (1:ℕ) else 0) =
      if v = u then 0 else 1 := by
  by_cases hvu : v = u
  · subst u
    simp [out_not_self]
  · rcases out_xor (c := c) hvu with h | h
    · have hn := out_antisymm h
      simp [h, hn, hvu]
    · have hn := out_antisymm h
      simp [h, hn, hvu]

lemma sum_out_two {s : ℕ} (c : Fin s → Fin s → Bool) :
    2 * (∑ v : Fin s, (outNbr c v).card) = s * (s - 1) := by
  have hcard : (∑ v : Fin s, (outNbr c v).card) =
      ∑ v : Fin s, ∑ u : Fin s, (if out c v u then (1:ℕ) else 0) := by
    apply Finset.sum_congr rfl
    intro v hv
    simp [outNbr]
  rw [hcard]
  let S : ℕ := ∑ v : Fin s, ∑ u : Fin s, (if out c v u then (1:ℕ) else 0)
  have hswap : (∑ v : Fin s, ∑ u : Fin s, (if out c u v then (1:ℕ) else 0)) = S := by
    dsimp [S]
    rw [Finset.sum_comm]
  calc
    2 * S = S + S := by ring
    _ = S + (∑ v : Fin s, ∑ u : Fin s, (if out c u v then (1:ℕ) else 0)) := by rw [hswap]
    _ = ∑ v : Fin s, ∑ u : Fin s,
          ((if out c v u then (1:ℕ) else 0) + (if out c u v then (1:ℕ) else 0)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v hv
      rw [← Finset.sum_add_distrib]
    _ = ∑ v : Fin s, ∑ u : Fin s, (if v = u then (0:ℕ) else 1) := by
      apply Finset.sum_congr rfl
      intro v hv
      apply Finset.sum_congr rfl
      intro u hu
      rw [out_indicator]
    _ = ∑ v : Fin s, (s - 1) := by
      apply Finset.sum_congr rfl
      intro v hv
      exact sum_ne_self_count s v
    _ = s * (s - 1) := by simp

lemma goodCount_le_T {s : ℕ} (hs : 0 < s) (c : Fin s → Fin s → Bool) :
    goodCount s c ≤ Tval s := by
  let d : Fin s → ℕ := fun v => (outNbr c v).card
  have hs1 : 1 ≤ s := hs
  have hsumd_nat : 2 * (∑ v : Fin s, d v) = s * (s - 1) := by
    simpa [d] using sum_out_two c
  have hsumd : 2 * (∑ v : Fin s, (d v : ℤ)) = (s : ℤ) * ((s : ℤ) - 1) := by
    calc
      2 * (∑ v : Fin s, (d v : ℤ)) = ((2 * (∑ v : Fin s, d v) : ℕ) : ℤ) := by norm_num
      _ = ((s * (s - 1) : ℕ) : ℤ) := by rw [hsumd_nat]
      _ = (s : ℤ) * ((s : ℤ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub hs1]
        norm_num
  have hsrc_term : ∀ v : Fin s, (2 : ℤ) * ((d v).choose 2 : ℤ) =
      (d v : ℤ)^2 - (d v : ℤ) := by
    intro v
    by_cases hd : d v = 0
    · simp [hd]
    · have hd1 : 1 ≤ d v := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hd)
      have htc : ((d v * (d v - 1) : ℕ) : ℤ) = (2 : ℤ) * ((d v).choose 2 : ℤ) := by
        norm_num
        exact_mod_cast (two_choose (d v)).symm
      calc
        (2 : ℤ) * ((d v).choose 2 : ℤ) = ((d v * (d v - 1) : ℕ) : ℤ) := htc.symm
        _ = (d v : ℤ) * ((d v : ℤ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_sub hd1]
          norm_num
        _ = (d v : ℤ)^2 - (d v : ℤ) := by ring
  have hsrc : 2 * (∑ v : Fin s, (d v).choose 2 : ℤ) =
      (∑ v : Fin s, (d v : ℤ)^2) - (∑ v : Fin s, (d v : ℤ)) := by
    calc
      2 * (∑ v : Fin s, (d v).choose 2 : ℤ) =
          ∑ v : Fin s, (2 : ℤ) * ((d v).choose 2 : ℤ) := by rw [Finset.mul_sum]
      _ = ∑ v : Fin s, ((d v : ℤ)^2 - (d v : ℤ)) := by
        apply Finset.sum_congr rfl
        intro v hv
        exact hsrc_term v
      _ = (∑ v : Fin s, (d v : ℤ)^2) - (∑ v : Fin s, (d v : ℤ)) := by
        rw [Finset.sum_sub_distrib]
  have hinj : (goodCount s c : ℤ) + (∑ v : Fin s, (d v).choose 2 : ℤ) ≤
      (s.choose 3 : ℤ) := by
    exact_mod_cast (injection_bound c)
  have hchoose24 : 24 * (s.choose 3 : ℤ) =
      (4 : ℤ) * (s : ℤ) * ((s : ℤ) - 1) * ((s : ℤ) - 2) := by
    by_cases h2 : 2 ≤ s
    · have hc6 := six_choose_three s
      have hc6z : (6 : ℤ) * (s.choose 3 : ℤ) =
        (s : ℤ) * ((s : ℤ) - 1) * ((s : ℤ) - 2) := by
        have htmp : ((6 * s.choose 3 : ℕ) : ℤ) =
            ((s * (s - 1) * (s - 2) : ℕ) : ℤ) := by exact_mod_cast hc6
        norm_num at htmp
        rw [Nat.cast_sub hs1, Nat.cast_sub h2] at htmp
        ring_nf at htmp ⊢
        exact htmp
      nlinarith
    · have hs_eq : s = 1 := by omega
      subst s
      norm_num [Nat.choose]
  let D : Fin s → ℤ := fun v => 2 * (d v : ℤ) - ((s : ℤ) - 1)
  have hDsum : (∑ v : Fin s, D v) = 0 := by
    dsimp [D]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsumd]
    ring
  have hDexpand0 : (∑ v : Fin s, (D v)^2) =
      4 * (∑ v : Fin s, (d v : ℤ)^2) - 4 * ((s : ℤ) - 1) * (∑ v : Fin s, (d v : ℤ)) +
        (s : ℤ) * ((s : ℤ) - 1)^2 := by
    dsimp [D]
    calc
      (∑ v : Fin s, (2 * (d v : ℤ) - ((s : ℤ) - 1))^2)
          = ∑ v : Fin s, (4 * (d v : ℤ)^2 - (4 * ((s : ℤ) - 1)) * (d v : ℤ) +
              ((s : ℤ) - 1)^2) := by
        apply Finset.sum_congr rfl
        intro v hv
        ring
      _ = (∑ v : Fin s, 4 * (d v : ℤ)^2) -
            (∑ v : Fin s, (4 * ((s : ℤ) - 1)) * (d v : ℤ)) +
            (∑ v : Fin s, ((s : ℤ) - 1)^2) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = 4 * (∑ v : Fin s, (d v : ℤ)^2) -
            (4 * ((s : ℤ) - 1)) * (∑ v : Fin s, (d v : ℤ)) +
            (s : ℤ) * ((s : ℤ) - 1)^2 := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hDexpand : (∑ v : Fin s, (D v)^2) =
      4 * (∑ v : Fin s, (d v : ℤ)^2) - (s : ℤ) * ((s : ℤ) - 1)^2 := by
    rw [hDexpand0]
    have hh : (4 : ℤ) * ((s : ℤ) - 1) * (∑ v : Fin s, (d v : ℤ)) =
        (2 * ((s : ℤ) - 1)) * (2 * (∑ v : Fin s, (d v : ℤ))) := by ring
    rw [hh, hsumd]
    ring
  by_cases hodd : s % 2 = 1
  · have hsqnonneg : 0 ≤ ∑ v : Fin s, (D v)^2 :=
      Finset.sum_nonneg (fun v hv => sq_nonneg (D v))
    have hsq : (4 : ℤ) * (∑ v : Fin s, (d v : ℤ)^2) ≥
        (s : ℤ) * ((s : ℤ) - 1)^2 := by nlinarith [hDexpand, hsqnonneg]
    have hmain : (24 : ℤ) * (goodCount s c : ℤ) ≤
        (s : ℤ) * ((s : ℤ) - 1) * ((s : ℤ) + 1) := by
      nlinarith [hinj, hchoose24, hsrc, hsq, hsumd]
    have hprod : (((s + 1) * s * (s - 1) : ℕ) : ℤ) =
        (s : ℤ) * ((s : ℤ) - 1) * ((s : ℤ) + 1) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hs1]
      ring
    have hnat : 24 * goodCount s c ≤ (s + 1) * s * (s - 1) := by
      have : (24 : ℤ) * (goodCount s c : ℤ) ≤
          (((s + 1) * s * (s - 1) : ℕ) : ℤ) := by simpa [hprod] using hmain
      exact_mod_cast this
    rw [Tval, if_pos hodd]
    exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 24)).2 (by simpa [Nat.mul_comm] using hnat)
  · have hseven : ∃ k, s = k + k := by
      rcases Nat.even_or_odd s with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k, hk⟩
      · have : s % 2 = 1 := by omega
        exact False.elim (hodd this)
    have hDne : ∀ v : Fin s, D v ≠ 0 := by
      intro v hD0
      rcases hseven with ⟨k, hk⟩
      have hkz : (s : ℤ) = (k : ℤ) + (k : ℤ) := by exact_mod_cast hk
      have heq : 2 * (d v : ℤ) = (s : ℤ) - 1 := by
        dsimp [D] at hD0
        linarith
      omega
    have hsquares : (s : ℤ) ≤ ∑ v : Fin s, (D v)^2 := by
      calc
        (s : ℤ) = ∑ v : Fin s, (1 : ℤ) := by simp
        _ ≤ ∑ v : Fin s, (D v)^2 := by
          apply Finset.sum_le_sum
          intro v hv
          have hp : 0 < (D v)^2 := sq_pos_of_ne_zero (hDne v)
          omega
    have hsq : (4 : ℤ) * (∑ v : Fin s, (d v : ℤ)^2) ≥
        (s : ℤ) * ((s : ℤ) - 1)^2 + (s : ℤ) := by nlinarith [hDexpand, hsquares]
    have hmain : (24 : ℤ) * (goodCount s c : ℤ) ≤
        (s : ℤ) * ((s : ℤ) - 2) * ((s : ℤ) + 2) := by
      nlinarith [hinj, hchoose24, hsrc, hsq, hsumd]
    have hprod : (((s + 2) * s * (s - 2) : ℕ) : ℤ) =
        (s : ℤ) * ((s : ℤ) - 2) * ((s : ℤ) + 2) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add]
      have h2 : 2 ≤ s := by
        by_contra hh
        push_neg at hh
        interval_cases s <;> simp_all
      rw [Nat.cast_sub h2]
      ring
    have hnat : 24 * goodCount s c ≤ (s + 2) * s * (s - 2) := by
      have : (24 : ℤ) * (goodCount s c : ℤ) ≤
          (((s + 2) * s * (s - 2) : ℕ) : ℤ) := by simpa [hprod] using hmain
      exact_mod_cast this
    rw [Tval, if_neg hodd]
    exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 24)).2 (by simpa [Nat.mul_comm] using hnat)

def cPar {s : ℕ} (a b : Fin s) : Bool := decide ((a.val + b.val) % 2 = 1)

lemma good3_cPar {s : ℕ} {a b d : Fin s} (hab : a < b) (hbd : b < d) :
    good3 cPar (a, b, d) ↔ (a.val + b.val) % 2 = 1 ∧ (b.val + d.val) % 2 = 1 := by
  constructor
  · intro h
    exact ⟨by simpa [cPar] using h.2.2.1, by simpa [cPar] using h.2.2.2.1⟩
  · intro h
    refine ⟨hab, hbd, ?_, ?_, ?_⟩
    · simpa [cPar] using h.1
    · simpa [cPar] using h.2
    · have had : (a.val + d.val) % 2 = 0 := by omega
      simp [cPar, had]

lemma count_opposite_below (n : ℕ) :
    ((Finset.range n).filter (fun a => (a + n) % 2 = 1)).card = n / 2 + n % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      have hpar : (n + (n + 1)) % 2 = 1 := by omega
      have hcomp : ((Finset.range n).filter (fun a => (a + (n + 1)) % 2 = 1)).card =
          n - ((Finset.range n).filter (fun a => (a + n) % 2 = 1)).card := by
        have hdisj : Disjoint ((Finset.range n).filter (fun a => (a + n) % 2 = 1))
            ((Finset.range n).filter (fun a => (a + (n + 1)) % 2 = 1)) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_filter, Finset.mem_range] at hx1 hx2
          omega
        have hunion : ((Finset.range n).filter (fun a => (a + n) % 2 = 1)) ∪
            ((Finset.range n).filter (fun a => (a + (n + 1)) % 2 = 1)) = Finset.range n := by
          ext x
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
          omega
        have hcard := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_range] at hcard
        omega
      rw [if_pos hpar]
      have hnnot : n ∉ (Finset.range n).filter (fun a => (a + (n + 1)) % 2 = 1) := by simp
      rw [card_insert_of_notMem hnnot]
      rw [hcomp, ih]
      omega

abbrev LoTy (s : ℕ) (b : Fin s) := {a : Fin s // a < b ∧ (a.val + b.val) % 2 = 1}
abbrev HiTy (s : ℕ) (b : Fin s) := {d : Fin s // b < d ∧ (b.val + d.val) % 2 = 1}

def goodToSigma {s : ℕ} : {p : Fin s × Fin s × Fin s // good3 cPar p} →
    (Σ b : Fin s, LoTy s b × HiTy s b) := fun g =>
  let a := g.1.1; let b := g.1.2.1; let d := g.1.2.2
  ⟨b, (⟨a, by
      have h := (good3_cPar g.2.1 g.2.2.1).mp g.2
      exact ⟨g.2.1, h.1⟩⟩,
    ⟨d, by
      have h := (good3_cPar g.2.1 g.2.2.1).mp g.2
      exact ⟨g.2.2.1, h.2⟩⟩)⟩

def sigmaToGood {s : ℕ} : (Σ b : Fin s, LoTy s b × HiTy s b) →
    {p : Fin s × Fin s × Fin s // good3 cPar p} := fun g =>
  ⟨(g.2.1.1, g.1, g.2.2.1), by
    apply (good3_cPar g.2.1.2.1 g.2.2.2.1).2
    exact ⟨g.2.1.2.2, g.2.2.2.2⟩⟩

def goodSigmaEquiv {s : ℕ} : {p : Fin s × Fin s × Fin s // good3 cPar p} ≃
    (Σ b : Fin s, LoTy s b × HiTy s b) where
  toFun := goodToSigma
  invFun := sigmaToGood
  left_inv g := by
    apply Subtype.ext
    ext <;> rfl
  right_inv g := by
    rcases g with ⟨b, ⟨⟨a, ha⟩, ⟨d, hd⟩⟩⟩
    simp [goodToSigma, sigmaToGood]

lemma loCard_eq (s : ℕ) (b : Fin s) : Fintype.card (LoTy s b) = b.val / 2 + b.val % 2 := by
  classical
  have hbcard : Fintype.card (LoTy s b) =
      ((Finset.range b.val).filter (fun a => (a + b.val) % 2 = 1)).card := by
    rw [Fintype.card_subtype]
    let f : Fin s → ℕ := fun a => a.val
    have hset : ({a : Fin s | a < b ∧ (a.val + b.val) % 2 = 1} : Finset (Fin s)) =
        (Finset.univ.filter (fun a : Fin s => a < b ∧ (a.val + b.val) % 2 = 1)) := rfl
    have hb : ({a : Fin s | a < b ∧ (a.val + b.val) % 2 = 1} : Finset (Fin s)).card =
        ((Finset.range b.val).filter (fun a => (a + b.val) % 2 = 1)).card := by
      apply card_bij (fun a _ => a.val)
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        simp [ha.1, ha.2]
      · intro a₁ ha₁ a₂ ha₂ heq
        exact Fin.ext heq
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_range] at hn
        refine ⟨⟨n, by omega⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by exact hn.1, by exact hn.2⟩
    simpa [hset] using hb
  rw [hbcard]
  exact count_opposite_below b.val

lemma count_odd_range (s : ℕ) : ((Finset.range s).filter (fun d => d % 2 = 1)).card = s / 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases h : s % 2 = 1
      · simp [h, ih]
        omega
      · have hs0 : s % 2 = 0 := by omega
        simp [h, ih]
        omega

lemma count_even_range (s : ℕ) : ((Finset.range s).filter (fun d => d % 2 = 0)).card = s / 2 + s % 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases h : s % 2 = 0
      · simp [h, ih]
        omega
      · simp [h, ih]
        omega

lemma count_parity_total (s n : ℕ) :
    ((Finset.range s).filter (fun d => (n + d) % 2 = 1)).card = s / 2 + (n % 2) * (s % 2) := by
  have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hm with h0 | h1
  · have hf : (Finset.range s).filter (fun d => (n + d) % 2 = 1) =
        (Finset.range s).filter (fun d => d % 2 = 1) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf, count_odd_range, h0]
    simp
  · have hf : (Finset.range s).filter (fun d => (n + d) % 2 = 1) =
        (Finset.range s).filter (fun d => d % 2 = 0) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf, count_even_range, h1]
    simp

lemma hiCard_eq (s : ℕ) (b : Fin s) :
    Fintype.card (HiTy s b) = s / 2 + (b.val % 2) * (s % 2) - (b.val / 2 + b.val % 2) := by
  classical
  rw [Fintype.card_subtype]
  change ((Finset.univ : Finset (Fin s)).filter
      (fun d => b < d ∧ (b.val + d.val) % 2 = 1)).card = _
  have hbij : ((Finset.univ : Finset (Fin s)).filter
      (fun d => b < d ∧ (b.val + d.val) % 2 = 1)).card =
      ((Finset.range s).filter (fun d => b.val < d ∧ (b.val + d) % 2 = 1)).card := by
    apply card_bij (fun d _ => d.val)
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨d.isLt, hd⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      exact Fin.ext heq
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      refine ⟨⟨n, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by change b.val < n; exact hn.2.1, hn.2.2⟩
  rw [hbij]
  have htot := count_parity_total s b.val
  have hsmall : ((Finset.range (b.val + 1)).filter (fun d => (b.val + d) % 2 = 1)).card =
      b.val / 2 + b.val % 2 := by
    rw [Finset.range_add_one, Finset.filter_insert]
    have hself : (b.val + b.val) % 2 ≠ 1 := by omega
    simp [hself]
    simpa [Nat.add_comm] using (count_opposite_below b.val)
  have hsplit : (Finset.range s).filter (fun d => (b.val + d) % 2 = 1) =
      ((Finset.range s).filter (fun d => b.val < d ∧ (b.val + d) % 2 = 1)) ∪
      ((Finset.range (b.val + 1)).filter (fun d => (b.val + d) % 2 = 1)) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    omega
  have hdisj : Disjoint ((Finset.range s).filter (fun d => b.val < d ∧ (b.val + d) % 2 = 1))
      ((Finset.range (b.val + 1)).filter (fun d => (b.val + d) % 2 = 1)) := by
    rw [Finset.disjoint_left]
    intro d h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_range] at h₁ h₂
    omega
  have hc := card_union_of_disjoint hdisj
  rw [← hsplit] at hc
  rw [htot, hsmall] at hc
  omega

def K (n : ℕ) := n / 2 + n % 2

lemma K_even (m : ℕ) : K (2 * m) = m := by simp [K]
lemma K_odd (m : ℕ) : K (2 * m + 1) = m + 1 := by
  unfold K
  omega

lemma sum_K_even (m : ℕ) : (∑ n ∈ Finset.range (2 * m), K n) = m * m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by omega]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      rw [K_even m, K_odd m]
      ring

lemma sum_K_odd (m : ℕ) : (∑ n ∈ Finset.range (2 * m + 1), K n) = m * (m + 1) := by
  rw [Finset.sum_range_succ, sum_K_even, K_even m]
  ring

lemma K_le_of_lt (n m : ℕ) (hn : n < 2 * m) : K n ≤ m := by
  unfold K
  omega

lemma E_three (m : ℕ) :
    3 * (∑ n ∈ Finset.range (2 * m), K n * (m - K n)) = (m + 1) * m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by omega]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hsplit : (∑ n ∈ Finset.range (2 * m), K n * ((m + 1) - K n)) =
          (∑ n ∈ Finset.range (2 * m), K n * (m - K n)) +
          (∑ n ∈ Finset.range (2 * m), K n) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro n hn
        simp only [Finset.mem_range] at hn
        have hle := K_le_of_lt n m hn
        have hsucc : (m + 1) - K n = (m - K n) + 1 := by omega
        rw [hsucc]
        ring
      rw [hsplit, sum_K_even]
      rw [K_even m, K_odd m]
      have hm1 : m + 1 - m = 1 := by omega
      have hm2 : m + 1 - (m + 1) = 0 := by omega
      have hm3 : m + 1 - 1 = m := by omega
      rw [hm1, hm2, hm3]
      simp only [mul_one, mul_zero, add_zero]
      by_cases hm : m = 0
      · subst m
        simp
      · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
        have hm_eq : m = (m - 1) + 1 := by omega
        nlinarith [ih, hm_eq]

lemma O_six (m : ℕ) :
    6 * (∑ n ∈ Finset.range (2 * m + 1), K n * (m - n / 2)) = m * (m + 1) * (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hsplit : (∑ n ∈ Finset.range (2 * m + 1), K n * ((m + 1) - n / 2)) =
          (∑ n ∈ Finset.range (2 * m + 1), K n * (m - n / 2)) +
          (∑ n ∈ Finset.range (2 * m + 1), K n) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro n hn
        simp only [Finset.mem_range] at hn
        have hle : n / 2 ≤ m := by omega
        have hsucc : (m + 1) - n / 2 = (m - n / 2) + 1 := by omega
        rw [hsucc]
        ring
      rw [hsplit, sum_K_odd]
      have h2m1 : (2 * m + 1) / 2 = m := by omega
      simp only [K, h2m1]
      rw [Nat.add_mod, Nat.add_mod]
      norm_num
      have ih' : 6 * (∑ n ∈ Finset.range (2 * m + 1),
          (n / 2 + n % 2) * (m - n / 2)) = m * (m + 1) * (2 * m + 1) := by
        simpa [K] using ih
      nlinarith [ih']

lemma goodCount_cPar_sum (s : ℕ) :
    goodCount s cPar =
      ∑ b : Fin s, Fintype.card (LoTy s b) * Fintype.card (HiTy s b) := by
  have hcard := Fintype.card_congr (goodSigmaEquiv (s := s))
  have hleft : Fintype.card {p : Fin s × Fin s × Fin s // good3 cPar p} =
      goodCount s cPar := by
    rw [Fintype.card_subtype]
    rfl
  have hright : Fintype.card (Σ b : Fin s, LoTy s b × HiTy s b) =
      ∑ b : Fin s, Fintype.card (LoTy s b) * Fintype.card (HiTy s b) := by
    rw [Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro b hb
    simp [Fintype.card_prod]
  rw [hleft, hright] at hcard
  exact hcard

lemma goodCount_cPar_formula (s : ℕ) :
    goodCount s cPar =
      ∑ b : Fin s, K b.val * (s / 2 + (b.val % 2) * (s % 2) - K b.val) := by
  rw [goodCount_cPar_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [loCard_eq, hiCard_eq]
  simp [K]

lemma goodCount_cPar_even (m : ℕ) :
    goodCount (2 * m) cPar = ∑ n ∈ Finset.range (2 * m), K n * (m - K n) := by
  rw [goodCount_cPar_formula]
  rw [Fin.sum_univ_eq_sum_range
    (fun n => K n * (2 * m / 2 + (n % 2) * (2 * m % 2) - K n)) (2 * m)]
  apply Finset.sum_congr rfl
  intro n hn
  have hdiv : (2 * m) / 2 = m := by omega
  have hmod : (2 * m) % 2 = 0 := by omega
  rw [hdiv, hmod]
  simp

lemma goodCount_cPar_odd (m : ℕ) :
    goodCount (2 * m + 1) cPar =
      ∑ n ∈ Finset.range (2 * m + 1), K n * (m - n / 2) := by
  rw [goodCount_cPar_formula]
  rw [Fin.sum_univ_eq_sum_range
    (fun n => K n * ((2 * m + 1) / 2 + (n % 2) * ((2 * m + 1) % 2) - K n))
    (2 * m + 1)]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [Finset.mem_range] at hn
  have hdiv : (2 * m + 1) / 2 = m := by omega
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  rw [hdiv, hmod]
  simp only [mul_one]
  have hle : n / 2 + n % 2 ≤ m := by omega
  have hinner : m + n % 2 - K n = m - n / 2 := by
    unfold K
    omega
  rw [hinner]

lemma goodCount_cPar_even_val (m : ℕ) : goodCount (2 * m) cPar = Tval (2 * m) := by
  have h3 : 3 * goodCount (2 * m) cPar = (m + 1) * m * (m - 1) := by
    rw [goodCount_cPar_even]
    exact E_three m
  have hprod : (2 * m + 2) * (2 * m) * (2 * m - 2) =
      24 * goodCount (2 * m) cPar := by
    have hsub : 2 * m - 2 = 2 * (m - 1) := by omega
    rw [hsub]
    have h8 : (2 * m + 2) * (2 * m) * (2 * (m - 1)) =
        8 * ((m + 1) * m * (m - 1)) := by ring
    rw [h8, ← h3]
    ring
  rw [Tval]
  have hodd : (2 * m) % 2 ≠ 1 := by omega
  rw [if_neg hodd, hprod]
  simp

lemma goodCount_cPar_odd_val (m : ℕ) :
    goodCount (2 * m + 1) cPar = Tval (2 * m + 1) := by
  have h6 : 6 * goodCount (2 * m + 1) cPar = m * (m + 1) * (2 * m + 1) := by
    rw [goodCount_cPar_odd]
    exact O_six m
  have hprod : (2 * m + 1 + 1) * (2 * m + 1) * (2 * m + 1 - 1) =
      24 * goodCount (2 * m + 1) cPar := by
    have hsub : 2 * m + 1 - 1 = 2 * m := by omega
    rw [hsub]
    have h4 : (2 * m + 1 + 1) * (2 * m + 1) * (2 * m) =
        4 * (m * (m + 1) * (2 * m + 1)) := by ring
    rw [h4, ← h6]
    ring
  rw [Tval]
  have hodd : (2 * m + 1) % 2 = 1 := by omega
  rw [if_pos hodd, hprod]
  simp

lemma Tval_le_F2 (s : ℕ) : Tval s ≤ F2 s := by
  have hpar : Tval s = goodCount s cPar := by
    by_cases hodd : s % 2 = 1
    · have hsform : s = 2 * (s / 2) + 1 := by omega
      rw [hsform]
      exact (goodCount_cPar_odd_val (s / 2)).symm
    · have hsform : s = 2 * (s / 2) := by omega
      rw [hsform]
      exact (goodCount_cPar_even_val (s / 2)).symm
  rw [hpar]
  unfold F2
  exact Finset.le_sup (f := fun c : Fin s → Fin s → Bool => goodCount s c)
    (Finset.mem_univ cPar)

lemma F2_le_T {s : ℕ} (hs : 0 < s) : F2 s ≤ Tval s := by
  unfold F2
  apply Finset.sup_le
  intro c hc
  exact goodCount_le_T hs c

def claim_1 : Prop := ∀ s : ℕ, 0 < s → F2 s = Tval s

theorem prove_claim_1 : claim_1 := by
  intro s hs
  exact le_antisymm (F2_le_T hs) (Tval_le_F2 s)

end Audit.A3646

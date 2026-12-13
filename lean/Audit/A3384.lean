import Mathlib

set_option autoImplicit false

namespace Audit.A3384

noncomputable def tdist (a b : ℝ) : ℝ :=
  min (Int.fract (a - b)) (1 - Int.fract (a - b))

noncomputable def pairFN (x : ℕ → ℝ) (N : ℕ) (s : ℝ) : ℝ := by
  classical
  exact ((Finset.filter (fun p : ℕ × ℕ => p.1 ≠ p.2 ∧ tdist (x p.1) (x p.2) ≤ s / (N : ℝ))
    (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).card : ℝ) / (N : ℝ)

noncomputable def empFreq (x : ℕ → ℝ) (N : ℕ) (a b : ℝ) : ℝ := by
  classical
  exact ((Finset.filter (fun n => a ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ b)
    (Finset.Icc 1 N)).card : ℝ) / (N : ℝ)

noncomputable def cdfFreq (x : ℕ → ℝ) (N : ℕ) (t : ℝ) : ℝ := by
  classical
  exact ((Finset.filter (fun n => 0 ≤ x n ∧ x n ≤ t) (Finset.Icc 1 N)).card : ℝ) / (N : ℝ)

def Equidistributed (x : ℕ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
    Filter.Tendsto (fun N => empFreq x N a b) Filter.atTop (nhds (b - a))

def Poissonian (x : ℕ → ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s →
    Filter.Tendsto (fun N => pairFN x N s) Filter.atTop (nhds (2 * s))

def HN {M : ℕ} [NeZero M] (y : ZMod M → ℝ) (s : ℕ) : ℝ :=
  ∑ m : ZMod M, ∑ ℓ ∈ Finset.Icc (-(s : ℤ) + 1) ((s : ℤ) - 1), y m * y (m + (ℓ : ZMod M))

def AbsContCDF (G : ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, MeasureTheory.IntegrableOn g (Set.Icc 0 1) MeasureTheory.volume ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      G t = G 0 + ∫ x in Set.Icc (0 : ℝ) t, g x ∂MeasureTheory.volume

def HasAsympCDF (x : ℕ → ℝ) (G : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1,
    Filter.Tendsto (fun N => cdfFreq x N t) Filter.atTop (nhds (G t))

def HasPairLimit (x : ℕ → ℝ) (F : ℝ → ENNReal) : Prop :=
  ∀ s : ℝ, 0 < s →
    Filter.Tendsto (fun N => ENNReal.ofReal (pairFN x N s)) Filter.atTop (nhds (F s))

def claim_1 : Prop :=
  ∀ x : ℕ → ℝ, (∀ n : ℕ, 0 < n → x n ∈ Set.Icc (0 : ℝ) 1) →
    Poissonian x → Equidistributed x

def claim_2 : Prop :=
  ∀ (x : ℕ → ℝ) (G : ℝ → ℝ) (F : ℝ → ENNReal),
    (∀ n : ℕ, 0 < n → x n ∈ Set.Icc (0 : ℝ) 1) →
    HasAsympCDF x G → HasPairLimit x F →
    ((¬ AbsContCDF G → ∀ s : ℝ, 0 < s → F s = ⊤) ∧
     (∀ g : ℝ → ℝ, MeasureTheory.IntegrableOn g (Set.Icc 0 1) MeasureTheory.volume →
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          G t = G 0 + ∫ x in Set.Icc (0 : ℝ) t, g x ∂MeasureTheory.volume) →
        (∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((g x) ^ 2) ∂MeasureTheory.volume) ≤
          Filter.limsup (fun s : ℝ => F s / (2 * ENNReal.ofReal s)) Filter.atTop))

def claim_3 : Prop :=
  ∀ (M : ℕ) [NeZero M] (S : ℕ) (y : ZMod M → ℝ) (N : ℝ),
    1 ≤ S → 2 * S < M → (∀ m, 0 ≤ y m) → (∑ m : ZMod M, y m) = N →
    (S : ℝ) * N ^ 2 / (M : ℝ) ≤ (1 / (S : ℝ)) * ∑ s ∈ Finset.Icc 1 S, HN y s

def claim_4 : Prop :=
  ∀ a b : ℝ, tdist a a = 0 ∧ tdist (a + 1) b = tdist a b ∧ tdist a b = tdist b a

def claim_5 : Prop :=
  ∀ (x : ℕ → ℝ) (N : ℕ) (s t : ℝ), s ≤ t → pairFN x N s ≤ pairFN x N t

def claim_6 : Prop :=
  ∀ (x : ℕ → ℝ) (N : ℕ) (s : ℝ), 0 ≤ s →
    (N : ℝ) * pairFN x N s + (N : ℝ) =
      ((Finset.filter (fun p : ℕ × ℕ => tdist (x p.1) (x p.2) ≤ s / (N : ℝ))
        (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).card : ℝ)

def claim_7 : Prop :=
  ∀ S : ℕ, 1 ≤ S →
    (1 / (S : ℝ)) * ∑ s ∈ Finset.Icc 1 S, (2 * (s : ℝ) - 1) = (S : ℝ)

def claim_8 : Prop :=
  ∀ a b : ℝ, 0 < a → a < 1 →
    b ^ 2 / a + (1 - b) ^ 2 / (1 - a) = 1 + (b - a) ^ 2 / (a * (1 - a))

def claim_9 : Prop :=
  ∀ a b : ℝ, 0 < a → a < 1 → b ≠ a →
    1 < b ^ 2 / a + (1 - b) ^ 2 / (1 - a)

def claim_10 : Prop :=
  ∀ (F : ℕ → ℝ) (S : ℕ) (c : ℝ), 1 ≤ S →
    (S : ℝ) * (1 + c) * (1 + 1 / (S : ℝ)) ≤
      (1 / (S : ℝ)) * ∑ s ∈ Finset.Icc 1 S, F s →
    ∃ s ∈ Finset.Icc 1 S, (1 + c) * (2 * (s : ℝ)) ≤ F s

def claim_11 : Prop :=
  ∀ (M : ℕ) [NeZero M] (S : ℕ) (y : ZMod M → ℝ),
    (∑ t : ZMod M, ∑ a ∈ Finset.range S, y (t + (a : ZMod M))) =
      (S : ℝ) * ∑ t : ZMod M, y t

def claim_12 : Prop :=
  ∀ (M : ℕ) [NeZero M] (u : ZMod M → ℝ),
    (∑ t : ZMod M, u t) ^ 2 ≤ (M : ℝ) * ∑ t : ZMod M, (u t) ^ 2

def claim_13 : Prop :=
  ∀ (x : ℕ → ℝ) (N M : ℕ), 0 < M → (∀ n ∈ Finset.Icc 1 N, x n ∈ Set.Ico (0 : ℝ) 1) →
    ∑ m ∈ Finset.range M,
      ((Finset.filter (fun n => ⌊x n * (M : ℝ)⌋₊ = m) (Finset.Icc 1 N)).card : ℝ) = (N : ℝ)

theorem tdist_self_aux (a : ℝ) : tdist a a = 0 := by
  simp [tdist]

theorem prove_claim_4 : claim_4 := by
  intro a b
  refine ⟨tdist_self_aux a, ?_, ?_⟩
  · have h : a + 1 - b = (a - b) + 1 := by ring
    simp only [tdist, h, Int.fract_add_one]
  · by_cases h : Int.fract (a - b) = 0
    · have e : b - a = -(a - b) := by ring
      have h2 : Int.fract (b - a) = 0 := by
        rw [e]
        exact Int.fract_neg_eq_zero.mpr h
      simp only [tdist, h, h2]
    · have e : b - a = -(a - b) := by ring
      have h2 : Int.fract (b - a) = 1 - Int.fract (a - b) := by
        rw [e]
        exact Int.fract_neg h
      unfold tdist
      rw [h2]
      have h3 : (1 : ℝ) - (1 - Int.fract (a - b)) = Int.fract (a - b) := by ring
      rw [h3, min_comm]

theorem prove_claim_5 : claim_5 := by
  intro x N s t hst
  by_cases hN : N = 0
  · subst hN
    simp [pairFN]
  · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hcard : (Finset.filter (fun p : ℕ × ℕ => p.1 ≠ p.2 ∧ tdist (x p.1) (x p.2) ≤ s / (N : ℝ))
        (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).card ≤
        (Finset.filter (fun p : ℕ × ℕ => p.1 ≠ p.2 ∧ tdist (x p.1) (x p.2) ≤ t / (N : ℝ))
        (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).card := by
      apply Finset.card_le_card
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      refine ⟨hp.1, hp.2.1, le_trans hp.2.2 ?_⟩
      exact div_le_div_of_nonneg_right hst hNpos.le
    unfold pairFN
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) hNpos.le


theorem prove_claim_6 : claim_6 := by
  intro x N s hs
  classical
  by_cases hN : N = 0
  · subst hN
    simp [pairFN]
  · have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNposR
    have hdiagfilter : Finset.filter (fun p : ℕ × ℕ => ¬ p.1 ≠ p.2)
        (Finset.filter (fun p : ℕ × ℕ => tdist (x p.1) (x p.2) ≤ s / (N : ℝ))
          (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)) =
        Finset.filter (fun p : ℕ × ℕ => p.1 = p.2) (Finset.Icc 1 N ×ˢ Finset.Icc 1 N) := by
      ext p
      obtain ⟨i, j⟩ := p
      simp only [Finset.mem_filter, Finset.mem_product, not_not]
      constructor
      · intro h
        exact ⟨⟨h.1.1.1, h.1.1.2⟩, h.2⟩
      · intro h
        have hle : tdist (x i) (x j) ≤ s / (N : ℝ) := by
          rw [h.2, tdist_self_aux]
          exact div_nonneg hs hNposR.le
        exact ⟨⟨⟨h.1.1, h.1.2⟩, hle⟩, h.2⟩
    have hdiagcard : (Finset.filter (fun p : ℕ × ℕ => p.1 = p.2)
        (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).card = N := by
      have hbij : (Finset.filter (fun p : ℕ × ℕ => p.1 = p.2)
          (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).card = (Finset.Icc 1 N).card := by
        apply Finset.card_bij (fun p _ => p.1)
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product] at hp
          exact hp.1.1
        · intro p hp q hq h
          obtain ⟨i, j⟩ := p
          obtain ⟨k, l⟩ := q
          simp only [Finset.mem_filter, Finset.mem_product] at hp hq
          simp only [] at h
          obtain rfl : i = k := h
          obtain rfl : j = l := hp.2.symm.trans hq.2
          rfl
        · intro i hi
          exact ⟨(i, i), by simp [hi], rfl⟩
      rw [hbij]
      simp
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := Finset.filter (fun p : ℕ × ℕ => tdist (x p.1) (x p.2) ≤ s / (N : ℝ))
        (Finset.Icc 1 N ×ˢ Finset.Icc 1 N))
      (p := fun p : ℕ × ℕ => p.1 ≠ p.2)
    rw [hdiagfilter, hdiagcard] at hsplit
    have hoff : Finset.filter (fun p : ℕ × ℕ => p.1 ≠ p.2)
        (Finset.filter (fun p : ℕ × ℕ => tdist (x p.1) (x p.2) ≤ s / (N : ℝ))
          (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)) =
        Finset.filter (fun p : ℕ × ℕ => p.1 ≠ p.2 ∧ tdist (x p.1) (x p.2) ≤ s / (N : ℝ))
          (Finset.Icc 1 N ×ˢ Finset.Icc 1 N) := by
      rw [Finset.filter_filter]
      apply Finset.filter_congr
      intro p _
      simp [and_comm]
    rw [hoff] at hsplit
    have hsplitR : ((Finset.filter (fun p : ℕ × ℕ => p.1 ≠ p.2 ∧
        tdist (x p.1) (x p.2) ≤ s / (N : ℝ)) (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).card : ℝ) +
        (N : ℝ) =
        ((Finset.filter (fun p : ℕ × ℕ => tdist (x p.1) (x p.2) ≤ s / (N : ℝ))
          (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).card : ℝ) := by
      exact_mod_cast hsplit
    unfold pairFN
    have e : (N : ℝ) * (((Finset.filter (fun p : ℕ × ℕ => p.1 ≠ p.2 ∧
        tdist (x p.1) (x p.2) ≤ s / (N : ℝ)) (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).card : ℝ) /
        (N : ℝ)) =
        ((Finset.filter (fun p : ℕ × ℕ => p.1 ≠ p.2 ∧
          tdist (x p.1) (x p.2) ≤ s / (N : ℝ)) (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).card : ℝ) := by
      field_simp
    rw [e]
    exact hsplitR

theorem sum_odd_aux : ∀ S : ℕ,
    ∑ s ∈ Finset.Icc 1 S, (2 * (s : ℝ) - 1) = (S : ℝ) ^ 2 := by
  intro S
  induction S with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

theorem prove_claim_7 : claim_7 := by
  intro S hS
  rw [sum_odd_aux S]
  have hSne : (S : ℝ) ≠ 0 := by exact_mod_cast (by omega : S ≠ 0)
  field_simp

theorem identity_aux (a b : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    b ^ 2 / a + (1 - b) ^ 2 / (1 - a) = 1 + (b - a) ^ 2 / (a * (1 - a)) := by
  have h1 : a ≠ 0 := ne_of_gt ha
  have h2 : (1 - a) ≠ 0 := by linarith
  have h3 : a * (1 - a) ≠ 0 := mul_ne_zero h1 h2
  field_simp
  ring

theorem prove_claim_8 : claim_8 := by
  intro a b ha ha1
  exact identity_aux a b ha ha1

theorem prove_claim_9 : claim_9 := by
  intro a b ha ha1 hb
  rw [identity_aux a b ha ha1]
  have hpos : 0 < (b - a) ^ 2 / (a * (1 - a)) := by
    apply div_pos
    · exact sq_pos_of_ne_zero (sub_ne_zero.mpr hb)
    · exact mul_pos ha (by linarith)
  linarith

theorem sum_two_mul_aux : ∀ S : ℕ,
    ∑ s ∈ Finset.Icc 1 S, (2 * (s : ℝ)) = (S : ℝ) * ((S : ℝ) + 1) := by
  intro S
  induction S with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

theorem prove_claim_10 : claim_10 := by
  intro F S c hS havg
  by_contra hcon
  push Not at hcon
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
  have hne : (Finset.Icc 1 S).Nonempty := Finset.nonempty_Icc.mpr hS
  have hsumlt : ∑ s ∈ Finset.Icc 1 S, F s <
      ∑ s ∈ Finset.Icc 1 S, (1 + c) * (2 * (s : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty hne hcon
  have hsumr : ∑ s ∈ Finset.Icc 1 S, (1 + c) * (2 * (s : ℝ)) =
      (1 + c) * ((S : ℝ) * ((S : ℝ) + 1)) := by
    rw [← Finset.mul_sum, sum_two_mul_aux S]
  rw [hsumr] at hsumlt
  have hlt : (1 / (S : ℝ)) * ∑ s ∈ Finset.Icc 1 S, F s <
      (1 / (S : ℝ)) * ((1 + c) * ((S : ℝ) * ((S : ℝ) + 1))) :=
    mul_lt_mul_of_pos_left hsumlt (one_div_pos.mpr hSpos)
  have heq : (1 / (S : ℝ)) * ((1 + c) * ((S : ℝ) * ((S : ℝ) + 1))) =
      (S : ℝ) * (1 + c) * (1 + 1 / (S : ℝ)) := by
    have hSne : (S : ℝ) ≠ 0 := ne_of_gt hSpos
    field_simp
  rw [heq] at hlt
  exact (lt_irrefl _) (lt_of_le_of_lt havg hlt)

theorem window_total_aux {M : ℕ} [NeZero M] (S : ℕ) (y : ZMod M → ℝ) :
    (∑ t : ZMod M, ∑ a ∈ Finset.range S, y (t + (a : ZMod M))) =
      (S : ℝ) * ∑ t : ZMod M, y t := by
  rw [Finset.sum_comm]
  have hshift : ∀ a : ℕ, ∑ t : ZMod M, y (t + (a : ZMod M)) = ∑ t : ZMod M, y t := by
    intro a
    exact Equiv.sum_comp (Equiv.addRight (a : ZMod M)) y
  simp_rw [hshift]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem prove_claim_11 : claim_11 := by
  intro M _ S y
  exact window_total_aux S y

theorem cauchy_aux {M : ℕ} [NeZero M] (u : ZMod M → ℝ) :
    (∑ t : ZMod M, u t) ^ 2 ≤ (M : ℝ) * ∑ t : ZMod M, (u t) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card M, nsmul_eq_mul,
    mul_one] at h
  calc (∑ t : ZMod M, u t) ^ 2 ≤ (∑ t : ZMod M, (u t) ^ 2) * (M : ℝ) := h
    _ = (M : ℝ) * ∑ t : ZMod M, (u t) ^ 2 := by ring

theorem prove_claim_12 : claim_12 := by
  intro M _ u
  exact cauchy_aux u

theorem prove_claim_13 : claim_13 := by
  intro x N M hM hx
  classical
  have hfiber : (Finset.Icc 1 N).card =
      ∑ m ∈ Finset.range M,
        (Finset.filter (fun n => ⌊x n * (M : ℝ)⌋₊ = m) (Finset.Icc 1 N)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro n hn
    have hxn := hx n hn
    simp only [Set.mem_Ico] at hxn
    have hpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hnonneg : (0 : ℝ) ≤ x n * (M : ℝ) := mul_nonneg hxn.1 hpos.le
    have hlt : x n * (M : ℝ) < (M : ℝ) := by
      have := mul_lt_mul_of_pos_right hxn.2 hpos
      simpa using this
    have hfloor : ⌊x n * (M : ℝ)⌋₊ < M := (Nat.floor_lt hnonneg).mpr hlt
    exact Finset.mem_range.mpr hfloor
  have hcast : ((Finset.Icc 1 N).card : ℝ) =
      ∑ m ∈ Finset.range M,
        ((Finset.filter (fun n => ⌊x n * (M : ℝ)⌋₊ = m) (Finset.Icc 1 N)).card : ℝ) := by
    rw [hfiber]
    push_cast
    rfl
  rw [← hcast]
  simp

theorem window_le_aux {M : ℕ} [NeZero M] (S : ℕ) (y : ZMod M → ℝ) (hy : ∀ m, 0 ≤ y m) :
    (∑ t : ZMod M, (∑ a ∈ Finset.range S, y (t + (a : ZMod M))) ^ 2) ≤
      ∑ s ∈ Finset.Icc 1 S, HN y s := by
  classical
  set φ : ZMod M × ℕ × ℕ → Σ _s : ℕ, ZMod M × ℤ :=
    fun p => ⟨max p.2.1 p.2.2 + 1, (p.1 + (p.2.1 : ZMod M), (p.2.2 : ℤ) - (p.2.1 : ℤ))⟩ with hφdef
  set gterm : (Σ _s : ℕ, ZMod M × ℤ) → ℝ :=
    fun q => y q.2.1 * y (q.2.1 + (q.2.2 : ZMod M)) with hgdef
  set Pfin : Finset (ZMod M × ℕ × ℕ) :=
    Finset.univ ×ˢ (Finset.range S ×ˢ Finset.range S) with hPdef
  set Tfin : Finset (Σ _s : ℕ, ZMod M × ℤ) :=
    (Finset.Icc 1 S).sigma (fun s => Finset.univ ×ˢ Finset.Icc (-(s : ℤ) + 1) ((s : ℤ) - 1)) with hTdef
  have hterm : ∀ p ∈ Pfin,
      y (p.1 + (p.2.1 : ZMod M)) * y (p.1 + (p.2.2 : ZMod M)) = gterm (φ p) := by
    intro p _
    obtain ⟨t, a, b⟩ := p
    have hidx : (t + (a : ZMod M)) + (↑((b : ℤ) - (a : ℤ)) : ZMod M) =
        t + (b : ZMod M) := by
      push_cast
      abel
    simp only [hφdef, hgdef]
    rw [hidx]
  have hsubset : Pfin.image φ ⊆ Tfin := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨t, a, b⟩ := p
    rw [hPdef, Finset.mem_product, Finset.mem_product] at hp
    have ha : a < S := Finset.mem_range.mp hp.2.1
    have hb : b < S := Finset.mem_range.mp hp.2.2
    have hmaxS : max a b + 1 ≤ S := by
      have h : max a b < S := Nat.max_lt.mpr ⟨ha, hb⟩
      omega
    have haZ : (a : ℤ) ≤ ((max a b : ℕ) : ℤ) := by exact_mod_cast Nat.le_max_left a b
    have hbZ : (b : ℤ) ≤ ((max a b : ℕ) : ℤ) := by exact_mod_cast Nat.le_max_right a b
    have ha0 : (0 : ℤ) ≤ (a : ℤ) := Int.natCast_nonneg a
    have hb0 : (0 : ℤ) ≤ (b : ℤ) := Int.natCast_nonneg b
    have hcast : (((max a b + 1 : ℕ)) : ℤ) = ((max a b : ℕ) : ℤ) + 1 := by push_cast; ring
    simp only [hTdef, hφdef, Finset.mem_sigma, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_univ, true_and]
    rw [hcast]
    refine ⟨⟨by omega, hmaxS⟩, ?_, ?_⟩ <;> omega
  have hinj : Set.InjOn φ Pfin := by
    intro p hp q hq hpq
    obtain ⟨t, a, b⟩ := p
    obtain ⟨t', a', b'⟩ := q
    simp only [hφdef, Sigma.mk.inj_iff] at hpq
    obtain ⟨hmax, hheq⟩ := hpq
    have hpair : (t + (a : ZMod M), (b : ℤ) - (a : ℤ)) =
        (t' + (a' : ZMod M), (b' : ℤ) - (a' : ℤ)) := eq_of_heq hheq
    have hm : t + (a : ZMod M) = t' + (a' : ZMod M) := congrArg Prod.fst hpair
    have hl : (b : ℤ) - (a : ℤ) = (b' : ℤ) - (a' : ℤ) := congrArg Prod.snd hpair
    have hab : a = a' ∧ b = b' := by
      have h1 : max a b = max a' b' := by omega
      constructor <;> omega
    obtain ⟨rfl, rfl⟩ := hab
    have ht : t = t' := by
      have h := congrArg (fun z : ZMod M => z - (a : ZMod M)) hm
      simp only [add_sub_cancel_right] at h
      exact h
    rw [ht]
  have hwindow : (∑ t : ZMod M, (∑ a ∈ Finset.range S, y (t + (a : ZMod M))) ^ 2) =
      ∑ p ∈ Pfin, gterm (φ p) := by
    calc (∑ t : ZMod M, (∑ a ∈ Finset.range S, y (t + (a : ZMod M))) ^ 2)
        = ∑ t : ZMod M, ∑ a ∈ Finset.range S, ∑ b ∈ Finset.range S,
            y (t + (a : ZMod M)) * y (t + (b : ZMod M)) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [pow_two, Finset.sum_mul_sum]
      _ = ∑ p ∈ Pfin, y (p.1 + (p.2.1 : ZMod M)) * y (p.1 + (p.2.2 : ZMod M)) := by
          rw [hPdef, Finset.sum_product]
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.sum_product]
      _ = ∑ p ∈ Pfin, gterm (φ p) := by
          apply Finset.sum_congr rfl
          intro p hp
          exact hterm p hp
  have himage : (∑ p ∈ Pfin, gterm (φ p)) = ∑ q ∈ Pfin.image φ, gterm q :=
    (Finset.sum_image hinj).symm
  have hle1 : (∑ q ∈ Pfin.image φ, gterm q) ≤ ∑ q ∈ Tfin, gterm q := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
    intro q _ _
    simp only [hgdef]
    exact mul_nonneg (hy _) (hy _)
  have hTsum : (∑ q ∈ Tfin, gterm q) = ∑ s ∈ Finset.Icc 1 S, HN y s := by
    rw [hTdef, Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_product]
    unfold HN
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro ℓ _
    simp only [hgdef]
  rw [hwindow, himage]
  exact le_trans hle1 (le_of_eq hTsum)

theorem prove_claim_3 : claim_3 := by
  intro M _ S y N hS hSM hy hsumy
  have hSposR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hwin := window_le_aux S y hy
  have hcau := cauchy_aux (fun t : ZMod M => ∑ a ∈ Finset.range S, y (t + (a : ZMod M)))
  have hsumu : (∑ t : ZMod M, ∑ a ∈ Finset.range S, y (t + (a : ZMod M))) =
      (S : ℝ) * N := by
    rw [window_total_aux S y, hsumy]
  simp only [hsumu] at hcau
  have hkey : (S : ℝ) * N ^ 2 / (M : ℝ) ≤
      (∑ t : ZMod M, (∑ a ∈ Finset.range S, y (t + (a : ZMod M))) ^ 2) / (S : ℝ) := by
    rw [div_le_div_iff₀ hMposR hSposR]
    have e : (S : ℝ) * N ^ 2 * (S : ℝ) = ((S : ℝ) * N) ^ 2 := by ring
    rw [e]
    calc ((S : ℝ) * N) ^ 2 ≤
        (M : ℝ) * ∑ t : ZMod M, (∑ a ∈ Finset.range S, y (t + (a : ZMod M))) ^ 2 := hcau
      _ = (∑ t : ZMod M, (∑ a ∈ Finset.range S, y (t + (a : ZMod M))) ^ 2) * (M : ℝ) := by ring
  have hmono : (∑ t : ZMod M, (∑ a ∈ Finset.range S, y (t + (a : ZMod M))) ^ 2) / (S : ℝ) ≤
      (∑ s ∈ Finset.Icc 1 S, HN y s) / (S : ℝ) :=
    div_le_div_of_nonneg_right hwin hSposR.le
  calc (S : ℝ) * N ^ 2 / (M : ℝ) ≤
      (∑ t : ZMod M, (∑ a ∈ Finset.range S, y (t + (a : ZMod M))) ^ 2) / (S : ℝ) := hkey
    _ ≤ (∑ s ∈ Finset.Icc 1 S, HN y s) / (S : ℝ) := hmono
    _ = (1 / (S : ℝ)) * ∑ s ∈ Finset.Icc 1 S, HN y s := by ring

end Audit.A3384

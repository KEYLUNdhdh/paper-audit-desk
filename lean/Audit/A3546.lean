import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3546

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Real Set Filter Topology

/-! ### 1. Geometric row insertion and non-intersecting lattice paths (Section 2) -/

noncomputable def rowInsertXi (l : ℕ) (ξ b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    if k + 1 < l then 0
    else if k + 1 = l then b l * ξ l
    else b (k + 1) * (rowInsertXi l ξ b k + ξ (k + 1))

noncomputable def rowInsertB (l : ℕ) (ξ b : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k ≤ l then 0
  else b k * (ξ k * rowInsertXi l ξ b (k - 1)) / (ξ (k - 1) * rowInsertXi l ξ b k)

noncomputable def emptyRowInsertXi (l : ℕ) (b : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k < l then 0 else ∏ i ∈ Finset.Icc l k, b i

noncomputable def gRSKEmptyAux (n : ℕ) (z : ℕ → ℕ → ℝ) (b : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | 1 => b
  | l + 2 =>
    if l + 1 < n then rowInsertB (l + 1) (fun k => z k (l + 1)) (gRSKEmptyAux n z b (l + 1))
    else fun _ => 0

noncomputable def gRSKEmptyIter (d : ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0 => fun _ _ => 0
  | n + 1 => fun k l =>
    if 1 ≤ l ∧ l ≤ k ∧ l ≤ n + 1 then
      if l = n + 1 then
        emptyRowInsertXi (n + 1) (gRSKEmptyAux (n + 1) (gRSKEmptyIter d n) (d (n + 1)) (n + 1)) k
      else
        rowInsertXi l (fun r => gRSKEmptyIter d n r l)
          (gRSKEmptyAux (n + 1) (gRSKEmptyIter d n) (d (n + 1)) l) k
    else 0

noncomputable def rowInsertZeta (l : ℕ) (η b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    if k + 1 < l then 0
    else if k + 1 = l then b l
    else b (k + 1) * (1 + rowInsertZeta l η b k / η (k + 1))

noncomputable def rowInsertEtaOut (l : ℕ) (η b : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k ≤ l then 0
  else b k * (1 + η k / rowInsertZeta l η b (k - 1))

noncomputable def rowInsertBOut (l : ℕ) (η b : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k ≤ l then 0
  else ((rowInsertZeta l η b (k - 1))⁻¹ + (η k)⁻¹)⁻¹

lemma rowInsertXi_eq_self (l : ℕ) (hl : 1 ≤ l) (ξ b : ℕ → ℝ) :
    rowInsertXi l ξ b l = b l * ξ l := by
  cases l with
  | zero => omega
  | succ m =>
    simp [rowInsertXi]

lemma rowInsertXi_succ (l m : ℕ) (hm : l ≤ m) (ξ b : ℕ → ℝ) :
    rowInsertXi l ξ b (m + 1) = b (m + 1) * (rowInsertXi l ξ b m + ξ (m + 1)) := by
  have h1 : ¬ m + 1 < l := by omega
  have h2 : m + 1 ≠ l := by omega
  simp [rowInsertXi, h1, h2]

lemma rowInsertXi_pos (l N : ℕ) (hl : 1 ≤ l) (ξ b : ℕ → ℝ)
    (hξ : ∀ k, l ≤ k → k ≤ N → 0 < ξ k) (hb : ∀ k, l ≤ k → k ≤ N → 0 < b k) :
    ∀ k, l ≤ k → k ≤ N → 0 < rowInsertXi l ξ b k := by
  intro k hlk hkN
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hml : m + 1 = l
    · rw [hml, rowInsertXi_eq_self l hl]
      exact mul_pos (hb l le_rfl (by omega)) (hξ l le_rfl (by omega))
    · have hm : l ≤ m := by omega
      rw [rowInsertXi_succ l m hm]
      exact mul_pos (hb (m + 1) hlk hkN) (add_pos (ih hm (by omega)) (hξ (m + 1) hlk hkN))

/-- Lemma 3.12 (lm-NYalt): ratio-variable formulation of geometric row insertion. -/
def claim_4 : Prop :=
  ∀ (l N : ℕ), 1 ≤ l → l ≤ N →
    ∀ (ξ b : ℕ → ℝ),
      (∀ k, l ≤ k → k ≤ N → 0 < ξ k) →
      (∀ k, l ≤ k → k ≤ N → 0 < b k) →
      let ξ' := rowInsertXi l ξ b
      let b' := rowInsertB l ξ b
      let η := fun k => ξ k / ξ (k - 1)
      let η' := fun k => ξ' k / ξ' (k - 1)
      let ζ := fun k => ξ' k / ξ k
      ζ l = b l ∧
      ∀ k, l < k → k ≤ N →
        η' k = b k * (1 + η k / ζ (k - 1)) ∧
        ζ k = b k * (1 + ζ (k - 1) / η k) ∧
        b' k = ((ζ (k - 1))⁻¹ + (η k)⁻¹)⁻¹

theorem prove_claim_4 : claim_4 := by
  intro l N hl hlN ξ b hξ hb
  dsimp only
  have hξ'_pos := rowInsertXi_pos l N hl ξ b hξ hb
  constructor
  · rw [rowInsertXi_eq_self l hl]
    have hξl : ξ l ≠ 0 := (hξ l le_rfl hlN).ne'
    field_simp
  · intro k hlk hkN
    cases k with
    | zero => omega
    | succ m =>
      have hm : l ≤ m := by omega
      have hξm : ξ m ≠ 0 := (hξ m hm (by omega)).ne'
      have hξm1 : ξ (m + 1) ≠ 0 := (hξ (m + 1) (by omega) hkN).ne'
      have hξ'm : rowInsertXi l ξ b m ≠ 0 := (hξ'_pos m hm (by omega)).ne'
      have hξ'm1 : rowInsertXi l ξ b (m + 1) ≠ 0 := (hξ'_pos (m + 1) (by omega) hkN).ne'
      have hbm1 : b (m + 1) ≠ 0 := (hb (m + 1) (by omega) hkN).ne'
      have hrec : rowInsertXi l ξ b (m + 1) = b (m + 1) * (rowInsertXi l ξ b m + ξ (m + 1)) :=
        rowInsertXi_succ l m hm ξ b
      have hsum : rowInsertXi l ξ b m + ξ (m + 1) ≠ 0 :=
        (add_pos (hξ'_pos m hm (by omega)) (hξ (m + 1) (by omega) hkN)).ne'
      have hη_ne : ξ (m + 1) / ξ m ≠ 0 := div_ne_zero hξm1 hξm
      have hζ_ne : rowInsertXi l ξ b m / ξ m ≠ 0 := div_ne_zero hξ'm hξm
      refine ⟨?_, ?_, ?_⟩
      · simp only [Nat.add_sub_cancel, hrec]
        field_simp
      · simp only [Nat.add_sub_cancel, hrec]
        field_simp
        ring
      · have hnotle : ¬ m + 1 ≤ l := by omega
        simp only [rowInsertB, hnotle, ↓reduceIte, Nat.add_sub_cancel, hrec]
        have hinv : ((rowInsertXi l ξ b m / ξ m)⁻¹ + (ξ (m + 1) / ξ m)⁻¹) =
            ξ m * (rowInsertXi l ξ b m + ξ (m + 1)) / (rowInsertXi l ξ b m * ξ (m + 1)) := by
          field_simp
          ring
        rw [hinv]
        field_simp

/-! ### 2. Triangular arrays and Lemma 5.4 (F-lm) -/

abbrev TriArray (N : ℕ) := (k : Fin N) → Fin (k.1 + 1) → ℝ

def triGet {N : ℕ} (t : TriArray N) (k l : ℕ) (hk : k < N) (hl : l < k + 1) : ℝ :=
  t ⟨k, hk⟩ ⟨l, hl⟩

lemma triGet_congr {N : ℕ} (t : TriArray N) {k1 k2 l1 l2 : ℕ}
    {hk1 : k1 < N} {hk2 : k2 < N} {hl1 : l1 < k1 + 1} {hl2 : l2 < k2 + 1}
    (hk : k1 = k2) (hl : l1 = l2) :
    triGet t k1 l1 hk1 hl1 = triGet t k2 l2 hk2 hl2 := by
  subst hk; subst hl; rfl

lemma continuous_triGet {N : ℕ} (k l : ℕ) (hk : k < N) (hl : l < k + 1) :
    Continuous (fun t : TriArray N => triGet t k l hk hl) :=
  (continuous_apply (⟨l, hl⟩ : Fin (k + 1))).comp (continuous_apply (⟨k, hk⟩ : Fin N))

def W0 (N : ℕ) : Set (TriArray N) :=
  {t | ∀ (hN : 0 < N) (i : Fin N), triGet t (N - 1) i.1 (Nat.sub_lt hN Nat.one_pos) (by omega) = 0}

noncomputable def F0 (N : ℕ) (t : TriArray N) : ℝ :=
  - ∑ k : Fin (N - 1), ∑ l : Fin (k.1 + 1),
      (Real.exp (triGet t k.1 l.1 (by omega) l.2 - triGet t (k.1 + 1) l.1 (by omega) (by omega)) +
       Real.exp (triGet t (k.1 + 1) (l.1 + 1) (by omega) (by omega) - triGet t k.1 l.1 (by omega) l.2))

/-- Lemma 5.4 (F-lm): F_0 is strictly concave on W(0) and has a unique maximum t^0 with row sums 0. -/
def claim_8 : Prop :=
  ∀ (N : ℕ), 1 ≤ N →
    StrictConcaveOn ℝ (W0 N) (F0 N) ∧
    (∃! t0, t0 ∈ W0 N ∧ IsMaxOn (F0 N) (W0 N) t0) ∧
    (∀ t0, t0 ∈ W0 N → IsMaxOn (F0 N) (W0 N) t0 →
      ∀ k : Fin N, ∑ l : Fin (k.1 + 1), t0 k l = 0)

lemma W0_convex (N : ℕ) : Convex ℝ (W0 N) := by
  intro x hx y hy a b _ _ _ hN i
  simp only [triGet, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hxi := hx hN i
  have hyi := hy hN i
  simp only [triGet] at hxi hyi
  rw [hxi, hyi]
  ring

lemma tri_diff_zero_of_edge_eq {N : ℕ} (hN : 1 ≤ N) {d : TriArray N}
    (hbot : d ∈ W0 N)
    (h1 : ∀ (k : Fin (N - 1)) (l : Fin (k.1 + 1)),
      triGet d k.1 l.1 (by omega) l.2 = triGet d (k.1 + 1) l.1 (by omega) (by omega)) :
    d = 0 := by
  funext k l
  suffices ∀ m (hm : m < N) (k : Fin N), k.1 + m = N - 1 → ∀ l : Fin (k.1 + 1), d k l = 0 by
    exact this (N - 1 - k.1) (by omega) k (by omega) l
  intro m
  induction m with
  | zero =>
    intro _hm k hk l
    have hk_eq : k = ⟨N - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ := Fin.ext (by omega)
    subst hk_eq
    have hi : l.1 < N := by omega
    have hb := hbot (by omega) ⟨l.1, hi⟩
    simpa [triGet] using hb
  | succ m ih =>
    intro hm k hk l
    have hk_lt : k.1 < N - 1 := by omega
    have hstep := h1 ⟨k.1, hk_lt⟩ l
    have hnext := ih (by omega) ⟨k.1 + 1, by omega⟩ (by dsimp; omega) ⟨l.1, by dsimp; omega⟩
    simpa [triGet] using hstep.trans hnext

lemma F0_strictConcaveOn (N : ℕ) (hN : 1 ≤ N) : StrictConcaveOn ℝ (W0 N) (F0 N) := by
  refine ⟨W0_convex N, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  unfold F0
  simp only [smul_eq_mul]
  have hterm : ∀ (k : Fin (N - 1)) (l : Fin (k.1 + 1)),
      Real.exp (triGet (a • x + b • y) k.1 l.1 (by omega) l.2 -
                triGet (a • x + b • y) (k.1 + 1) l.1 (by omega) (by omega)) +
      Real.exp (triGet (a • x + b • y) (k.1 + 1) (l.1 + 1) (by omega) (by omega) -
                triGet (a • x + b • y) k.1 l.1 (by omega) l.2) ≤
      a * (Real.exp (triGet x k.1 l.1 (by omega) l.2 -
                     triGet x (k.1 + 1) l.1 (by omega) (by omega)) +
           Real.exp (triGet x (k.1 + 1) (l.1 + 1) (by omega) (by omega) -
                     triGet x k.1 l.1 (by omega) l.2)) +
      b * (Real.exp (triGet y k.1 l.1 (by omega) l.2 -
                     triGet y (k.1 + 1) l.1 (by omega) (by omega)) +
           Real.exp (triGet y (k.1 + 1) (l.1 + 1) (by omega) (by omega) -
                     triGet y k.1 l.1 (by omega) l.2)) := by
    intro k l
    have h1 : triGet (a • x + b • y) k.1 l.1 (by omega) l.2 -
        triGet (a • x + b • y) (k.1 + 1) l.1 (by omega) (by omega) =
        a * (triGet x k.1 l.1 (by omega) l.2 - triGet x (k.1 + 1) l.1 (by omega) (by omega)) +
        b * (triGet y k.1 l.1 (by omega) l.2 - triGet y (k.1 + 1) l.1 (by omega) (by omega)) := by
      simp only [triGet, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h2 : triGet (a • x + b • y) (k.1 + 1) (l.1 + 1) (by omega) (by omega) -
        triGet (a • x + b • y) k.1 l.1 (by omega) l.2 =
        a * (triGet x (k.1 + 1) (l.1 + 1) (by omega) (by omega) - triGet x k.1 l.1 (by omega) l.2) +
        b * (triGet y (k.1 + 1) (l.1 + 1) (by omega) (by omega) - triGet y k.1 l.1 (by omega) l.2) := by
      simp only [triGet, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h1, h2]
    have e1 := convexOn_exp.2
      (mem_univ (triGet x k.1 l.1 (by omega) l.2 - triGet x (k.1 + 1) l.1 (by omega) (by omega)))
      (mem_univ (triGet y k.1 l.1 (by omega) l.2 - triGet y (k.1 + 1) l.1 (by omega) (by omega)))
      ha.le hb.le hab
    have e2 := convexOn_exp.2
      (mem_univ (triGet x (k.1 + 1) (l.1 + 1) (by omega) (by omega) - triGet x k.1 l.1 (by omega) l.2))
      (mem_univ (triGet y (k.1 + 1) (l.1 + 1) (by omega) (by omega) - triGet y k.1 l.1 (by omega) l.2))
      ha.le hb.le hab
    simp only [smul_eq_mul] at e1 e2
    linarith
  have hex : ∃ (k : Fin (N - 1)) (l : Fin (k.1 + 1)),
      triGet x k.1 l.1 (by omega) l.2 - triGet x (k.1 + 1) l.1 (by omega) (by omega) ≠
      triGet y k.1 l.1 (by omega) l.2 - triGet y (k.1 + 1) l.1 (by omega) (by omega) := by
    by_contra hall
    push Not at hall
    have hd_mem : x - y ∈ W0 N := by
      intro hN' i
      simp only [triGet, Pi.sub_apply]
      have hxi := hx hN' i
      have hyi := hy hN' i
      simp only [triGet] at hxi hyi
      rw [hxi, hyi, sub_self]
    have hd_edge : ∀ (k : Fin (N - 1)) (l : Fin (k.1 + 1)),
        triGet (x - y) k.1 l.1 (by omega) l.2 =
        triGet (x - y) (k.1 + 1) l.1 (by omega) (by omega) := by
      intro k l
      have hk := hall k l
      simp only [triGet, Pi.sub_apply] at hk ⊢
      linarith
    have hd0 : x - y = 0 := tri_diff_zero_of_edge_eq hN hd_mem hd_edge
    exact hxy (sub_eq_zero.mp hd0)
  obtain ⟨k0, l0, hne⟩ := hex
  have hstrict_kl :
      Real.exp (triGet (a • x + b • y) k0.1 l0.1 (by omega) l0.2 -
                triGet (a • x + b • y) (k0.1 + 1) l0.1 (by omega) (by omega)) +
      Real.exp (triGet (a • x + b • y) (k0.1 + 1) (l0.1 + 1) (by omega) (by omega) -
                triGet (a • x + b • y) k0.1 l0.1 (by omega) l0.2) <
      a * (Real.exp (triGet x k0.1 l0.1 (by omega) l0.2 -
                     triGet x (k0.1 + 1) l0.1 (by omega) (by omega)) +
           Real.exp (triGet x (k0.1 + 1) (l0.1 + 1) (by omega) (by omega) -
                     triGet x k0.1 l0.1 (by omega) l0.2)) +
      b * (Real.exp (triGet y k0.1 l0.1 (by omega) l0.2 -
                     triGet y (k0.1 + 1) l0.1 (by omega) (by omega)) +
           Real.exp (triGet y (k0.1 + 1) (l0.1 + 1) (by omega) (by omega) -
                     triGet y k0.1 l0.1 (by omega) l0.2)) := by
    have h1 : triGet (a • x + b • y) k0.1 l0.1 (by omega) l0.2 -
        triGet (a • x + b • y) (k0.1 + 1) l0.1 (by omega) (by omega) =
        a * (triGet x k0.1 l0.1 (by omega) l0.2 - triGet x (k0.1 + 1) l0.1 (by omega) (by omega)) +
        b * (triGet y k0.1 l0.1 (by omega) l0.2 - triGet y (k0.1 + 1) l0.1 (by omega) (by omega)) := by
      simp only [triGet, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h2 : triGet (a • x + b • y) (k0.1 + 1) (l0.1 + 1) (by omega) (by omega) -
        triGet (a • x + b • y) k0.1 l0.1 (by omega) l0.2 =
        a * (triGet x (k0.1 + 1) (l0.1 + 1) (by omega) (by omega) - triGet x k0.1 l0.1 (by omega) l0.2) +
        b * (triGet y (k0.1 + 1) (l0.1 + 1) (by omega) (by omega) - triGet y k0.1 l0.1 (by omega) l0.2) := by
      simp only [triGet, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h1, h2]
    have e1 := strictConvexOn_exp.2
      (mem_univ (triGet x k0.1 l0.1 (by omega) l0.2 - triGet x (k0.1 + 1) l0.1 (by omega) (by omega)))
      (mem_univ (triGet y k0.1 l0.1 (by omega) l0.2 - triGet y (k0.1 + 1) l0.1 (by omega) (by omega)))
      hne ha hb hab
    have e2 := convexOn_exp.2
      (mem_univ (triGet x (k0.1 + 1) (l0.1 + 1) (by omega) (by omega) - triGet x k0.1 l0.1 (by omega) l0.2))
      (mem_univ (triGet y (k0.1 + 1) (l0.1 + 1) (by omega) (by omega) - triGet y k0.1 l0.1 (by omega) l0.2))
      ha.le hb.le hab
    simp only [smul_eq_mul] at e1 e2
    linarith
  have hsum_lt :
      ∑ k : Fin (N - 1), ∑ l : Fin (k.1 + 1),
        (Real.exp (triGet (a • x + b • y) k.1 l.1 (by omega) l.2 -
                   triGet (a • x + b • y) (k.1 + 1) l.1 (by omega) (by omega)) +
         Real.exp (triGet (a • x + b • y) (k.1 + 1) (l.1 + 1) (by omega) (by omega) -
                   triGet (a • x + b • y) k.1 l.1 (by omega) l.2)) <
      ∑ k : Fin (N - 1), ∑ l : Fin (k.1 + 1),
        (a * (Real.exp (triGet x k.1 l.1 (by omega) l.2 -
                        triGet x (k.1 + 1) l.1 (by omega) (by omega)) +
              Real.exp (triGet x (k.1 + 1) (l.1 + 1) (by omega) (by omega) -
                        triGet x k.1 l.1 (by omega) l.2)) +
         b * (Real.exp (triGet y k.1 l.1 (by omega) l.2 -
                        triGet y (k.1 + 1) l.1 (by omega) (by omega)) +
              Real.exp (triGet y (k.1 + 1) (l.1 + 1) (by omega) (by omega) -
                        triGet y k.1 l.1 (by omega) l.2))) := by
    apply Finset.sum_lt_sum
    · intro k _
      exact Finset.sum_le_sum fun l _ => hterm k l
    · refine ⟨k0, Finset.mem_univ k0, ?_⟩
      apply Finset.sum_lt_sum
      · intro l _
        exact hterm k0 l
      · exact ⟨l0, Finset.mem_univ l0, hstrict_kl⟩
  have hrhs :
      ∑ k : Fin (N - 1), ∑ l : Fin (k.1 + 1),
        (a * (Real.exp (triGet x k.1 l.1 (by omega) l.2 -
                        triGet x (k.1 + 1) l.1 (by omega) (by omega)) +
              Real.exp (triGet x (k.1 + 1) (l.1 + 1) (by omega) (by omega) -
                        triGet x k.1 l.1 (by omega) l.2)) +
         b * (Real.exp (triGet y k.1 l.1 (by omega) l.2 -
                        triGet y (k.1 + 1) l.1 (by omega) (by omega)) +
              Real.exp (triGet y (k.1 + 1) (l.1 + 1) (by omega) (by omega) -
                        triGet y k.1 l.1 (by omega) l.2))) =
      a * (∑ k : Fin (N - 1), ∑ l : Fin (k.1 + 1),
            (Real.exp (triGet x k.1 l.1 (by omega) l.2 -
                       triGet x (k.1 + 1) l.1 (by omega) (by omega)) +
             Real.exp (triGet x (k.1 + 1) (l.1 + 1) (by omega) (by omega) -
                       triGet x k.1 l.1 (by omega) l.2))) +
      b * (∑ k : Fin (N - 1), ∑ l : Fin (k.1 + 1),
            (Real.exp (triGet y k.1 l.1 (by omega) l.2 -
                       triGet y (k.1 + 1) l.1 (by omega) (by omega)) +
             Real.exp (triGet y (k.1 + 1) (l.1 + 1) (by omega) (by omega) -
                       triGet y k.1 l.1 (by omega) l.2))) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

lemma F0_continuous (N : ℕ) : Continuous (F0 N) := by
  unfold F0 triGet
  fun_prop

lemma W0_isClosed (N : ℕ) : IsClosed (W0 N) := by
  by_cases hN : 0 < N
  · have : W0 N = ⋂ i : Fin N, {t : TriArray N | triGet t (N - 1) i.1 (Nat.sub_lt hN Nat.one_pos) (by omega) = 0} := by
      ext t
      simp [W0, hN]
    rw [this]
    refine isClosed_iInter fun i => isClosed_eq ?_ continuous_const
    exact (continuous_apply _).comp (continuous_apply _)
  · have : W0 N = Set.univ := by
      ext t
      simp [W0, hN]
    rw [this]
    exact isClosed_univ

lemma F0_le_neg_exp_left {N : ℕ} (t : TriArray N) (k : Fin (N - 1)) (l : Fin (k.1 + 1)) :
    F0 N t ≤ - Real.exp (triGet t k.1 l.1 (by omega) l.2 - triGet t (k.1 + 1) l.1 (by omega) (by omega)) := by
  unfold F0
  have h1 : Real.exp (triGet t k.1 l.1 (by omega) l.2 - triGet t (k.1 + 1) l.1 (by omega) (by omega)) ≤
      Real.exp (triGet t k.1 l.1 (by omega) l.2 - triGet t (k.1 + 1) l.1 (by omega) (by omega)) +
      Real.exp (triGet t (k.1 + 1) (l.1 + 1) (by omega) (by omega) - triGet t k.1 l.1 (by omega) l.2) := by
    linarith [Real.exp_pos (triGet t (k.1 + 1) (l.1 + 1) (by omega) (by omega) - triGet t k.1 l.1 (by omega) l.2)]
  have h2 := Finset.single_le_sum (s := Finset.univ)
    (f := fun l' : Fin (k.1 + 1) =>
      Real.exp (triGet t k.1 l'.1 (by omega) l'.2 - triGet t (k.1 + 1) l'.1 (by omega) (by omega)) +
      Real.exp (triGet t (k.1 + 1) (l'.1 + 1) (by omega) (by omega) - triGet t k.1 l'.1 (by omega) l'.2))
    (fun l' _ => by positivity) (Finset.mem_univ l)
  have h3 := Finset.single_le_sum (s := Finset.univ)
    (f := fun k' : Fin (N - 1) => ∑ l' : Fin (k'.1 + 1),
      (Real.exp (triGet t k'.1 l'.1 (by omega) l'.2 - triGet t (k'.1 + 1) l'.1 (by omega) (by omega)) +
       Real.exp (triGet t (k'.1 + 1) (l'.1 + 1) (by omega) (by omega) - triGet t k'.1 l'.1 (by omega) l'.2)))
    (fun k' _ => Finset.sum_nonneg fun l' _ => by positivity) (Finset.mem_univ k)
  linarith

lemma F0_le_neg_exp_right {N : ℕ} (t : TriArray N) (k : Fin (N - 1)) (l : Fin (k.1 + 1)) :
    F0 N t ≤ - Real.exp (triGet t (k.1 + 1) (l.1 + 1) (by omega) (by omega) - triGet t k.1 l.1 (by omega) l.2) := by
  unfold F0
  have h1 : Real.exp (triGet t (k.1 + 1) (l.1 + 1) (by omega) (by omega) - triGet t k.1 l.1 (by omega) l.2) ≤
      Real.exp (triGet t k.1 l.1 (by omega) l.2 - triGet t (k.1 + 1) l.1 (by omega) (by omega)) +
      Real.exp (triGet t (k.1 + 1) (l.1 + 1) (by omega) (by omega) - triGet t k.1 l.1 (by omega) l.2) := by
    linarith [Real.exp_pos (triGet t k.1 l.1 (by omega) l.2 - triGet t (k.1 + 1) l.1 (by omega) (by omega))]
  have h2 := Finset.single_le_sum (s := Finset.univ)
    (f := fun l' : Fin (k.1 + 1) =>
      Real.exp (triGet t k.1 l'.1 (by omega) l'.2 - triGet t (k.1 + 1) l'.1 (by omega) (by omega)) +
      Real.exp (triGet t (k.1 + 1) (l'.1 + 1) (by omega) (by omega) - triGet t k.1 l'.1 (by omega) l'.2))
    (fun l' _ => by positivity) (Finset.mem_univ l)
  have h3 := Finset.single_le_sum (s := Finset.univ)
    (f := fun k' : Fin (N - 1) => ∑ l' : Fin (k'.1 + 1),
      (Real.exp (triGet t k'.1 l'.1 (by omega) l'.2 - triGet t (k'.1 + 1) l'.1 (by omega) (by omega)) +
       Real.exp (triGet t (k'.1 + 1) (l'.1 + 1) (by omega) (by omega) - triGet t k'.1 l'.1 (by omega) l'.2)))
    (fun k' _ => Finset.sum_nonneg fun l' _ => by positivity) (Finset.mem_univ k)
  linarith

lemma F0_coord_bound {N : ℕ} (hN : 1 ≤ N) (t : TriArray N) (C : ℝ) (hC : 0 < C)
    (hF : -C ≤ F0 N t) :
    ∀ (m : ℕ) (hm : m < N) (k : Fin N) (hk : k.1 + m = N - 1) (l : Fin (k.1 + 1)),
      triGet t k.1 l.1 k.2 l.2 - triGet t (N - 1) l.1 (by omega) (by omega) ≤ m * Real.log C ∧
      triGet t (N - 1) (l.1 + m) (by omega) (by omega) - triGet t k.1 l.1 k.2 l.2 ≤ m * Real.log C := by
  intro m
  induction m with
  | zero =>
    intro _hm k hk l
    have hk_eq : k.1 = N - 1 := by omega
    simp only [Nat.add_zero, Nat.cast_zero, zero_mul]
    rw [triGet_congr t (hk2 := by omega) (hl2 := by omega) hk_eq rfl, sub_self]
    exact ⟨le_rfl, le_rfl⟩
  | succ m ih =>
    intro hm k hk l
    have hk_lt : k.1 < N - 1 := by omega
    have hL := F0_le_neg_exp_left t ⟨k.1, hk_lt⟩ l
    have hR := F0_le_neg_exp_right t ⟨k.1, hk_lt⟩ l
    have heL : Real.exp (triGet t k.1 l.1 k.2 l.2 - triGet t (k.1 + 1) l.1 (by omega) (by omega)) ≤ C := by
      linarith
    have heR : Real.exp (triGet t (k.1 + 1) (l.1 + 1) (by omega) (by omega) - triGet t k.1 l.1 k.2 l.2) ≤ C := by
      linarith
    have hlogL : triGet t k.1 l.1 k.2 l.2 - triGet t (k.1 + 1) l.1 (by omega) (by omega) ≤ Real.log C := by
      rw [← Real.exp_le_exp, Real.exp_log hC]; exact heL
    have hlogR : triGet t (k.1 + 1) (l.1 + 1) (by omega) (by omega) - triGet t k.1 l.1 k.2 l.2 ≤ Real.log C := by
      rw [← Real.exp_le_exp, Real.exp_log hC]; exact heR
    have ih1 := (ih (by omega) ⟨k.1 + 1, by omega⟩ (by dsimp; omega) ⟨l.1, by dsimp; omega⟩).1
    have ih2 := (ih (by omega) ⟨k.1 + 1, by omega⟩ (by dsimp; omega) ⟨l.1 + 1, by dsimp; omega⟩).2
    have hcast : ((m + 1 : ℕ) : ℝ) * Real.log C = Real.log C + (m : ℝ) * Real.log C := by
      push_cast; ring
    have hidx : triGet t (N - 1) (l.1 + 1 + m) (by omega) (by omega) =
        triGet t (N - 1) (l.1 + (m + 1)) (by omega) (by omega) :=
      triGet_congr t rfl (by omega)
    constructor
    · linarith
    · rw [← hidx]
      linarith

def reflectTri (N : ℕ) (t : TriArray N) : TriArray N :=
  fun k l => - t k ⟨k.1 - l.1, by omega⟩

lemma reflectTri_mem_W0 (N : ℕ) {t : TriArray N} (ht : t ∈ W0 N) : reflectTri N t ∈ W0 N := by
  intro hN i
  simp only [triGet, reflectTri]
  have hi : N - 1 - i.1 < N := by omega
  have hb := ht hN ⟨N - 1 - i.1, hi⟩
  simp only [triGet] at hb
  simp [hb]

lemma triGet_reflectTri {N : ℕ} (t : TriArray N) (k l : ℕ) (hk : k < N) (hl : l < k + 1) :
    triGet (reflectTri N t) k l hk hl = - triGet t k (k - l) hk (by omega) := rfl

lemma F0_reflectTri (N : ℕ) (t : TriArray N) : F0 N (reflectTri N t) = F0 N t := by
  unfold F0
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro k _
  let e : Fin (k.1 + 1) ≃ Fin (k.1 + 1) :=
    { toFun := fun l => ⟨k.1 - l.1, by omega⟩
      invFun := fun l => ⟨k.1 - l.1, by omega⟩
      left_inv := fun l => Fin.ext (by dsimp; omega)
      right_inv := fun l => Fin.ext (by dsimp; omega) }
  refine Finset.sum_equiv e (by simp) fun l _ => ?_
  have h1 : triGet (reflectTri N t) k.1 l.1 (by omega) l.2 =
      - triGet t k.1 (e l).1 (by omega) (e l).2 :=
    (triGet_reflectTri t k.1 l.1 (by omega) l.2).trans (congrArg Neg.neg (triGet_congr t rfl rfl))
  have h2 : triGet (reflectTri N t) (k.1 + 1) l.1 (by omega) (by omega) =
      - triGet t (k.1 + 1) ((e l).1 + 1) (by omega) (by omega) :=
    (triGet_reflectTri t (k.1 + 1) l.1 (by omega) (by omega)).trans
      (congrArg Neg.neg (triGet_congr t rfl (by dsimp [e]; omega)))
  have h3 : triGet (reflectTri N t) (k.1 + 1) (l.1 + 1) (by omega) (by omega) =
      - triGet t (k.1 + 1) (e l).1 (by omega) (by omega) :=
    (triGet_reflectTri t (k.1 + 1) (l.1 + 1) (by omega) (by omega)).trans
      (congrArg Neg.neg (triGet_congr t rfl (by dsimp [e]; omega)))
  rw [add_comm]
  refine congrArg₂ (· + ·) (congrArg Real.exp ?_) (congrArg Real.exp ?_)
  · linarith
  · linarith

lemma sum_eq_zero_of_reflect_eq {N : ℕ} {t : TriArray N} (h : reflectTri N t = t) (k : Fin N) :
    ∑ l : Fin (k.1 + 1), t k l = 0 := by
  let e : Fin (k.1 + 1) ≃ Fin (k.1 + 1) :=
    { toFun := fun l => ⟨k.1 - l.1, by omega⟩
      invFun := fun l => ⟨k.1 - l.1, by omega⟩
      left_inv := fun l => Fin.ext (by dsimp; omega)
      right_inv := fun l => Fin.ext (by dsimp; omega) }
  have hsum : ∑ l : Fin (k.1 + 1), t k l = ∑ l : Fin (k.1 + 1), (- t k l) := by
    calc ∑ l : Fin (k.1 + 1), t k l
        = ∑ l : Fin (k.1 + 1), reflectTri N t k l := by rw [h]
      _ = ∑ l : Fin (k.1 + 1), (- t k (e l)) := rfl
      _ = ∑ l : Fin (k.1 + 1), (- t k l) := Equiv.sum_comp e (fun l => - t k l)
  rw [Finset.sum_neg_distrib] at hsum
  linarith

theorem prove_claim_8 : claim_8 := by
  intro N hN
  have hsc := F0_strictConcaveOn N hN
  refine ⟨hsc, ?_⟩
  have h0_mem : (0 : TriArray N) ∈ W0 N := by
    intro _ _
    rfl
  set C : ℝ := max 1 (- F0 N 0) with hC_def
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC_ge : -C ≤ F0 N 0 := by
    have : -F0 N 0 ≤ C := le_max_right _ _
    linarith
  set R : ℝ := (N : ℝ) * max 0 (Real.log C) + 1 with hR_def
  have hR_nonneg : 0 ≤ R := by
    have : 0 ≤ (N : ℝ) * max 0 (Real.log C) := mul_nonneg (Nat.cast_nonneg N) (le_max_left _ _)
    linarith
  let K : Set (TriArray N) := W0 N ∩ Metric.closedBall (0 : TriArray N) R
  have hK_compact : IsCompact K := (isCompact_closedBall (0 : TriArray N) R).inter_left (W0_isClosed N)
  have hK_nonempty : K.Nonempty := ⟨0, h0_mem, Metric.mem_closedBall_self hR_nonneg⟩
  obtain ⟨t0, ht0K, ht0_max⟩ := hK_compact.exists_isMaxOn hK_nonempty (F0_continuous N).continuousOn
  have ht0_W0 : t0 ∈ W0 N := ht0K.1
  have ht0_global : ∀ t ∈ W0 N, F0 N t ≤ F0 N t0 := by
    intro t ht
    by_cases hFt : F0 N t < F0 N 0
    · exact le_trans hFt.le (ht0_max ⟨h0_mem, Metric.mem_closedBall_self hR_nonneg⟩)
    · push Not at hFt
      have ht_ball : t ∈ Metric.closedBall (0 : TriArray N) R := by
        rw [Metric.mem_closedBall, dist_zero_right]
        rw [pi_norm_le_iff_of_nonneg hR_nonneg]
        intro k
        rw [pi_norm_le_iff_of_nonneg hR_nonneg]
        intro l
        have hb := F0_coord_bound hN t C hC_pos (by linarith) (N - 1 - k.1) (by omega) k (by omega) l
        have hbot1 := ht (by omega) ⟨l.1, by omega⟩
        have hbot2 := ht (by omega) ⟨l.1 + (N - 1 - k.1), by omega⟩
        rw [hbot1, hbot2] at hb
        have hm_le : ((N - 1 - k.1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : N - 1 - k.1 ≤ N)
        have hlog_le : ((N - 1 - k.1 : ℕ) : ℝ) * Real.log C ≤ R := by
          have h1 : ((N - 1 - k.1 : ℕ) : ℝ) * Real.log C ≤ ((N - 1 - k.1 : ℕ) : ℝ) * max 0 (Real.log C) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)
          have h2 : ((N - 1 - k.1 : ℕ) : ℝ) * max 0 (Real.log C) ≤ (N : ℝ) * max 0 (Real.log C) :=
            mul_le_mul_of_nonneg_right hm_le (le_max_left _ _)
          linarith
        rw [Real.norm_eq_abs, abs_le]
        simp only [triGet] at hb
        constructor <;> linarith
      exact ht0_max ⟨ht, ht_ball⟩
  have huniq : ∀ t1 ∈ W0 N, (∀ t ∈ W0 N, F0 N t ≤ F0 N t1) → t1 = t0 := by
    intro t1 ht1 hmax1
    by_contra hne
    have hmid_mem : ((1 / 2 : ℝ) • t1 + (1 / 2 : ℝ) • t0) ∈ W0 N :=
      W0_convex N ht1 ht0_W0 (by norm_num) (by norm_num) (by norm_num)
    have hstrict := hsc.2 ht1 ht0_W0 hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hle1 : F0 N ((1 / 2 : ℝ) • t1 + (1 / 2 : ℝ) • t0) ≤ F0 N t1 := hmax1 _ hmid_mem
    have hle0 : F0 N ((1 / 2 : ℝ) • t1 + (1 / 2 : ℝ) • t0) ≤ F0 N t0 := ht0_global _ hmid_mem
    simp only [smul_eq_mul] at hstrict
    linarith
  have hrefl_eq : reflectTri N t0 = t0 := by
    apply huniq (reflectTri N t0) (reflectTri_mem_W0 N ht0_W0)
    intro t ht
    rw [F0_reflectTri]
    exact ht0_global t ht
  refine ⟨⟨t0, ⟨ht0_W0, ht0_global⟩, fun t1 ⟨ht1_W0, ht1_max⟩ => huniq t1 ht1_W0 ht1_max⟩, ?_⟩
  intro t1 ht1_W0 ht1_max
  have heq : t1 = t0 := huniq t1 ht1_W0 ht1_max
  rw [heq]
  exact sum_eq_zero_of_reflect_eq hrefl_eq

/-! ### 3. Multiplicative Haar measure, Inverse-Gamma, and Lemma 3.13 (burkelm1) -/

noncomputable def haarPos : Measure ℝ :=
  Measure.map Real.exp volume

lemma haarPos_eq_withDensity :
    haarPos = (volume.restrict (Ioi (0 : ℝ))).withDensity (fun x => ENNReal.ofReal x⁻¹) := by
  ext s hs
  rw [haarPos, Measure.map_apply Real.continuous_exp.measurable hs]
  rw [withDensity_apply _ hs]
  have h1 : ∫⁻ x in s, ENNReal.ofReal x⁻¹ ∂(volume.restrict (Ioi 0)) =
      ∫⁻ x in Ioi (0 : ℝ), s.indicator (fun x => ENNReal.ofReal x⁻¹) x := by
    rw [← lintegral_indicator hs]
  rw [h1]
  have h2 := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn (s := univ) (f := Real.exp)
    (f' := Real.exp) MeasurableSet.univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    (Real.exp_monotone.monotoneOn _) (s.indicator (fun x => ENNReal.ofReal x⁻¹))
  rw [Set.image_univ, Real.range_exp] at h2
  rw [h2, Measure.restrict_univ]
  have h3 : ∀ x : ℝ, ENNReal.ofReal (Real.exp x) * s.indicator (fun y => ENNReal.ofReal y⁻¹) (Real.exp x) =
      (Real.exp ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    intro x
    by_cases hx : Real.exp x ∈ s
    · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ Real.exp ⁻¹' s from hx)]
      rw [← ENNReal.ofReal_mul (Real.exp_pos x).le, mul_inv_cancel₀ (Real.exp_pos x).ne', ENNReal.ofReal_one]
    · simp [Set.indicator_of_notMem hx, hx]
  simp_rw [h3]
  rw [lintegral_indicator (hs.preimage Real.continuous_exp.measurable), lintegral_const, one_mul,
    Measure.restrict_apply_univ]

lemma haarPos_map_div (C : ℝ) (hC : 0 < C) :
    Measure.map (fun x => C / x) haarPos = haarPos := by
  have hfun : (fun x : ℝ => C / x) ∘ Real.exp = Real.exp ∘ (fun t : ℝ => Real.log C - t) := by
    ext t
    simp only [Function.comp_apply, Real.exp_sub, Real.exp_log hC]
  have hmp : Measure.map (fun t : ℝ => Real.log C - t) (volume : Measure ℝ) = volume :=
    (Measure.measurePreserving_sub_left volume (Real.log C)).map_eq
  calc Measure.map (fun x => C / x) haarPos
      = Measure.map ((fun x => C / x) ∘ Real.exp) volume := by
          rw [haarPos, Measure.map_map (by fun_prop) Real.continuous_exp.measurable]
    _ = Measure.map (Real.exp ∘ (fun t : ℝ => Real.log C - t)) volume := by rw [hfun]
    _ = Measure.map Real.exp (Measure.map (fun t : ℝ => Real.log C - t) volume) :=
          (Measure.map_map Real.continuous_exp.measurable (by fun_prop)).symm
    _ = haarPos := by rw [hmp]; rfl

lemma haarPos_map_inv : Measure.map Inv.inv haarPos = haarPos := by
  simpa using haarPos_map_div 1 zero_lt_one

lemma haarPos_Ioi_compl : haarPos (Ioi (0 : ℝ))ᶜ = 0 := by
  rw [haarPos, Measure.map_apply Real.continuous_exp.measurable measurableSet_Ioi.compl]
  have : Real.exp ⁻¹' (Ioi (0 : ℝ))ᶜ = ∅ := by
    ext t
    simp [Real.exp_pos t]
  rw [this, measure_empty]

lemma lintegral_haarPos {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂haarPos = ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal x⁻¹ * f x := by
  rw [haarPos_eq_withDensity, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  rfl

noncomputable def invGammaPDFReal (θ x : ℝ) : ℝ :=
  if 0 < x then (Real.Gamma θ)⁻¹ * x ^ (-θ - 1) * Real.exp (-x⁻¹) else 0

noncomputable def invGammaMeasure (θ : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (invGammaPDFReal θ x))

lemma measurable_invGammaPDFReal (θ : ℝ) : Measurable (invGammaPDFReal θ) := by
  unfold invGammaPDFReal
  exact Measurable.ite measurableSet_Ioi
    (((measurable_id.pow_const _).const_mul _).mul measurable_id.inv.neg.exp)
    measurable_const

lemma Ioi_compl_ae_eq_Iio : (Ioi (0 : ℝ))ᶜ =ᵐ[volume] Iio (0 : ℝ) := by
  rw [compl_Ioi]
  exact Iio_ae_eq_Iic.symm

lemma invGammaMeasure_eq_map_gamma (θ : ℝ) (hθ : 0 < θ) :
    invGammaMeasure θ = Measure.map Inv.inv (gammaMeasure θ 1) := by
  ext s hs
  rw [Measure.map_apply measurable_inv hs]
  rw [invGammaMeasure, withDensity_apply _ hs]
  rw [gammaMeasure, withDensity_apply _ (hs.preimage measurable_inv)]
  have hL : ∫⁻ x in s, ENNReal.ofReal (invGammaPDFReal θ x) =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal x⁻¹ *
        (s.indicator (fun y => ENNReal.ofReal ((Real.Gamma θ)⁻¹ * y ^ (-θ) * Real.exp (-y⁻¹))) x) := by
    rw [← lintegral_indicator hs, ← lintegral_add_compl _ measurableSet_Ioi]
    have hcompl : ∫⁻ x in (Ioi (0 : ℝ))ᶜ, s.indicator (fun y => ENNReal.ofReal (invGammaPDFReal θ y)) x = 0 := by
      refine setLIntegral_eq_zero measurableSet_Ioi.compl fun x hx => ?_
      have hx' : ¬ 0 < x := hx
      by_cases hxs : x ∈ s <;> simp [Set.indicator, hxs, invGammaPDFReal, hx']
    rw [hcompl, add_zero]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    by_cases hxs : x ∈ s
    · simp only [Set.indicator_of_mem hxs, invGammaPDFReal, hx0, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hx0.le)]
      congr 1
      rw [Real.rpow_sub hx0, Real.rpow_one, div_eq_mul_inv]
      ring
    · rw [Set.indicator_of_notMem hxs, Set.indicator_of_notMem hxs, mul_zero]
  have hR : ∫⁻ x in Inv.inv ⁻¹' s, gammaPDF θ 1 x =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal x⁻¹ *
        ((Inv.inv ⁻¹' s).indicator (fun y => ENNReal.ofReal ((Real.Gamma θ)⁻¹ * y ^ θ * Real.exp (-y))) x) := by
    rw [← lintegral_indicator (hs.preimage measurable_inv), ← lintegral_add_compl _ measurableSet_Ioi]
    have hcompl : ∫⁻ x in (Ioi (0 : ℝ))ᶜ, (Inv.inv ⁻¹' s).indicator (gammaPDF θ 1) x = 0 := by
      rw [setLIntegral_congr Ioi_compl_ae_eq_Iio]
      refine setLIntegral_eq_zero measurableSet_Iio fun x hx => ?_
      by_cases hxs : x ∈ Inv.inv ⁻¹' s <;> simp [Set.indicator, hxs, gammaPDF_of_neg hx]
    rw [hcompl, add_zero]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    by_cases hxs : x ∈ Inv.inv ⁻¹' s
    · simp only [Set.indicator_of_mem hxs, gammaPDF_of_nonneg hx0.le]
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hx0.le)]
      congr 1
      have hpow : x ^ (θ - 1) = x⁻¹ * x ^ θ := by
        rw [Real.rpow_sub hx0, Real.rpow_one, div_eq_mul_inv, mul_comm]
      rw [hpow, Real.one_rpow, one_mul, one_div]
      ring
    · rw [Set.indicator_of_notMem hxs, Set.indicator_of_notMem hxs, mul_zero]
  have hm1 : Measurable (s.indicator (fun y : ℝ => ENNReal.ofReal ((Real.Gamma θ)⁻¹ * y ^ (-θ) * Real.exp (-y⁻¹)))) :=
    Measurable.indicator (by fun_prop) hs
  have hm2 : Measurable ((Inv.inv ⁻¹' s).indicator (fun y : ℝ => ENNReal.ofReal ((Real.Gamma θ)⁻¹ * y ^ θ * Real.exp (-y)))) :=
    Measurable.indicator (by fun_prop) (hs.preimage measurable_inv)
  rw [hL, hR, ← lintegral_haarPos hm1, ← lintegral_haarPos hm2]
  conv_rhs => rw [← haarPos_map_inv]
  rw [lintegral_map hm2 measurable_inv]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_iff.mpr haarPos_Ioi_compl] with x hx
  have hxpos : 0 < x := by simpa using hx
  by_cases hxs : x ∈ s
  · have hxs' : x⁻¹ ∈ Inv.inv ⁻¹' s := by simp [hxs]
    change s.indicator (fun y : ℝ => ENNReal.ofReal ((Real.Gamma θ)⁻¹ * y ^ (-θ) * Real.exp (-y⁻¹))) x =
      (Inv.inv ⁻¹' s).indicator (fun y : ℝ => ENNReal.ofReal ((Real.Gamma θ)⁻¹ * y ^ θ * Real.exp (-y))) x⁻¹
    rw [Set.indicator_of_mem hxs, Set.indicator_of_mem hxs', Real.inv_rpow hxpos.le, Real.rpow_neg hxpos.le]
  · have hxs' : x⁻¹ ∉ Inv.inv ⁻¹' s := by simp [hxs]
    change s.indicator (fun y : ℝ => ENNReal.ofReal ((Real.Gamma θ)⁻¹ * y ^ (-θ) * Real.exp (-y⁻¹))) x =
      (Inv.inv ⁻¹' s).indicator (fun y : ℝ => ENNReal.ofReal ((Real.Gamma θ)⁻¹ * y ^ θ * Real.exp (-y))) x⁻¹
    rw [Set.indicator_of_notMem hxs, Set.indicator_of_notMem hxs']

lemma isProbabilityMeasure_invGamma {θ : ℝ} (hθ : 0 < θ) :
    IsProbabilityMeasure (invGammaMeasure θ) := by
  rw [invGammaMeasure_eq_map_gamma θ hθ]
  have : IsProbabilityMeasure (gammaMeasure θ 1) := isProbabilityMeasure_gammaMeasure hθ zero_lt_one
  exact ⟨by rw [Measure.map_apply measurable_inv MeasurableSet.univ, preimage_univ, measure_univ]⟩

lemma lintegral_gammaMeasure_one {θ : ℝ} (hθ : 0 < θ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(gammaMeasure θ 1) =
      ENNReal.ofReal (Real.Gamma θ)⁻¹ *
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ (θ - 1) * Real.exp (-x)) * f x := by
  have hgm : Measurable (gammaPDF θ 1) := ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal θ 1)
  rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hgm hf]
  rw [← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ)))]
  simp only [Pi.mul_apply]
  have hcompl : ∫⁻ x in (Ioi (0 : ℝ))ᶜ, gammaPDF θ 1 x * f x = 0 := by
    rw [setLIntegral_congr Ioi_compl_ae_eq_Iio]
    refine setLIntegral_eq_zero measurableSet_Iio fun x hx => ?_
    simp [gammaPDF_of_neg hx]
  rw [hcompl, add_zero]
  conv_rhs => rw [← lintegral_const_mul' (ENNReal.ofReal (Real.Gamma θ)⁻¹) _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : 0 < x := hx
  rw [gammaPDF_of_nonneg hx0.le]
  have hG : 0 ≤ (Real.Gamma θ)⁻¹ := inv_nonneg.mpr (Real.Gamma_pos_of_pos hθ).le
  conv_rhs => rw [← mul_assoc, ← ENNReal.ofReal_mul hG]
  congr 2
  rw [Real.one_rpow, one_mul, one_div]
  ring

lemma lintegral_gamma_uv_to_st {β₀ α : ℝ} {h : ℝ → ℝ → ℝ≥0∞} (hh : Measurable (Function.uncurry h)) :
    ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ),
      ENNReal.ofReal (u ^ (β₀ - 1) * v ^ (α - 1) * Real.exp (-(u + v))) * h u v =
    ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (s ^ (β₀ + α - 1) * Real.exp (-s) * (1 - t) ^ (β₀ - 1) * t ^ (α - 1)) *
      h (s * (1 - t)) (s * t) := by
  have hstep1 : ∀ v : ℝ, 0 < v →
      ∫⁻ u in Ioi (0 : ℝ),
        ENNReal.ofReal (u ^ (β₀ - 1) * v ^ (α - 1) * Real.exp (-(u + v))) * h u v =
      ∫⁻ s in Ioi v,
        ENNReal.ofReal ((s - v) ^ (β₀ - 1) * v ^ (α - 1) * Real.exp (-s)) * h (s - v) v := by
    intro v hv
    have himg : (fun s : ℝ => s - v) '' Ioi v = Ioi (0 : ℝ) := by
      ext x
      simp only [mem_image, mem_Ioi]
      constructor
      · rintro ⟨s, hs, rfl⟩; linarith
      · intro hx; exact ⟨x + v, by linarith, by ring⟩
    rw [← himg]
    rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi
      (f := fun s : ℝ => s - v) (f' := fun _ => 1)
      (fun s _ => ((hasDerivAt_id s).sub_const v).hasDerivWithinAt)
      (fun a _ b _ hab => sub_le_sub_right hab v)
      (fun u => ENNReal.ofReal (u ^ (β₀ - 1) * v ^ (α - 1) * Real.exp (-(u + v))) * h u v)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    simp only [ENNReal.ofReal_one, one_mul, sub_add_cancel]
  have h1 :
      ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ),
        ENNReal.ofReal (u ^ (β₀ - 1) * v ^ (α - 1) * Real.exp (-(u + v))) * h u v =
      ∫⁻ v in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
        (if v < s then
          ENNReal.ofReal ((s - v) ^ (β₀ - 1) * v ^ (α - 1) * Real.exp (-s)) * h (s - v) v
         else 0) := by
    rw [lintegral_lintegral_swap]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
      rw [hstep1 v hv]
      have hsub : Ioi v = Ioi (0 : ℝ) ∩ Ioi v := by
        ext s; simp only [mem_inter_iff, mem_Ioi]; exact ⟨fun h => ⟨lt_trans hv h, h⟩, fun h => h.2⟩
      rw [hsub, inter_comm, ← Measure.restrict_restrict measurableSet_Ioi,
        ← lintegral_indicator measurableSet_Ioi]
      refine setLIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      by_cases hvs : v < s <;> simp [Set.indicator, hvs]
    · have hm : Measurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal (p.1 ^ (β₀ - 1) * p.2 ^ (α - 1) * Real.exp (-(p.1 + p.2))) * h p.1 p.2) := by
        refine Measurable.mul ?_ hh
        exact ENNReal.measurable_ofReal.comp
          ((((measurable_fst.pow_const _).mul (measurable_snd.pow_const _)).mul
            ((measurable_fst.add measurable_snd).neg.exp)))
      exact hm.aemeasurable
  rw [h1, lintegral_lintegral_swap]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have h2 : ∫⁻ v in Ioi (0 : ℝ),
        (if v < s then
          ENNReal.ofReal ((s - v) ^ (β₀ - 1) * v ^ (α - 1) * Real.exp (-s)) * h (s - v) v
         else 0) =
        ∫⁻ v in Ioo (0 : ℝ) s,
          ENNReal.ofReal ((s - v) ^ (β₀ - 1) * v ^ (α - 1) * Real.exp (-s)) * h (s - v) v := by
      have hsub : Ioo (0 : ℝ) s = Iio s ∩ Ioi (0 : ℝ) := by
        ext v; simp [and_comm]
      rw [hsub, ← Measure.restrict_restrict measurableSet_Iio, ← lintegral_indicator measurableSet_Iio]
      refine setLIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
      by_cases hvs : v < s <;> simp [Set.indicator, hvs]
    rw [h2]
    have himg : (fun t : ℝ => s * t) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) s := by
      ext v
      simp only [mem_image, mem_Ioo]
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        exact ⟨mul_pos hs ht0, mul_lt_of_lt_one_right hs ht1⟩
      · rintro ⟨hv0, hvs⟩
        exact ⟨v / s, ⟨div_pos hv0 hs, (div_lt_one hs).mpr hvs⟩, mul_div_cancel₀ v hs.ne'⟩
    rw [← himg]
    rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo
      (f := fun t : ℝ => s * t) (f' := fun _ => s)
      (fun t _ => by simpa using ((hasDerivAt_id t).const_mul s).hasDerivWithinAt)
      (fun a _ b _ hab => mul_le_mul_of_nonneg_left hab hs.le)
      (fun v => ENNReal.ofReal ((s - v) ^ (β₀ - 1) * v ^ (α - 1) * Real.exp (-s)) * h (s - v) v)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have hsub : s - s * t = s * (1 - t) := by ring
    rw [hsub, ← mul_assoc, ← ENNReal.ofReal_mul hs.le]
    congr 2
    rw [Real.mul_rpow hs.le ht1.le, Real.mul_rpow hs.le ht0.le]
    have hspow : s * (s ^ (β₀ - 1) * s ^ (α - 1)) = s ^ (β₀ + α - 1) := by
      rw [← Real.rpow_add hs]
      nth_rw 1 [← Real.rpow_one s]
      rw [← Real.rpow_add hs]
      congr 1; ring
    calc s * (s ^ (β₀ - 1) * (1 - t) ^ (β₀ - 1) * (s ^ (α - 1) * t ^ (α - 1)) * Real.exp (-s))
        = (s * (s ^ (β₀ - 1) * s ^ (α - 1))) * Real.exp (-s) * (1 - t) ^ (β₀ - 1) * t ^ (α - 1) := by ring
      _ = s ^ (β₀ + α - 1) * Real.exp (-s) * (1 - t) ^ (β₀ - 1) * t ^ (α - 1) := by rw [hspow]
  · have hm : Measurable (fun p : ℝ × ℝ =>
        if p.1 < p.2 then
          ENNReal.ofReal ((p.2 - p.1) ^ (β₀ - 1) * p.1 ^ (α - 1) * Real.exp (-p.2)) * h (p.2 - p.1) p.1
        else 0) := by
      refine Measurable.ite (measurableSet_lt measurable_fst measurable_snd) ?_ measurable_const
      refine Measurable.mul ?_ (hh.comp ((measurable_snd.sub measurable_fst).prodMk measurable_fst))
      exact ENNReal.measurable_ofReal.comp
        ((((measurable_snd.sub measurable_fst).pow_const _).mul (measurable_fst.pow_const _)).mul
          (measurable_snd.neg.exp))
    exact hm.aemeasurable

noncomputable def gammaLukacsMap (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.2.2 * p.1 / (p.1 + p.2.1), p.2.2 * p.2.1 / (p.1 + p.2.1), p.1 + p.2.1)

lemma measurable_gammaLukacsMap : Measurable gammaLukacsMap := by
  unfold gammaLukacsMap
  fun_prop

lemma gammaLukacsMap_measurePreserving {β₀ α : ℝ} (hβ : 0 < β₀) (hα : 0 < α) :
    MeasurePreserving gammaLukacsMap
      ((gammaMeasure β₀ 1).prod ((gammaMeasure α 1).prod (gammaMeasure (β₀ + α) 1)))
      ((gammaMeasure β₀ 1).prod ((gammaMeasure α 1).prod (gammaMeasure (β₀ + α) 1))) := by
  refine ⟨measurable_gammaLukacsMap, ?_⟩
  have hβα : 0 < β₀ + α := add_pos hβ hα
  have : IsProbabilityMeasure (gammaMeasure β₀ 1) := isProbabilityMeasure_gammaMeasure hβ zero_lt_one
  have : IsProbabilityMeasure (gammaMeasure α 1) := isProbabilityMeasure_gammaMeasure hα zero_lt_one
  have : IsProbabilityMeasure (gammaMeasure (β₀ + α) 1) := isProbabilityMeasure_gammaMeasure hβα zero_lt_one
  ext s hs
  rw [Measure.map_apply measurable_gammaLukacsMap hs]
  have h_eq : ∀ g : ℝ × ℝ × ℝ → ℝ≥0∞, Measurable g →
      ∫⁻ p, g (gammaLukacsMap p) ∂((gammaMeasure β₀ 1).prod ((gammaMeasure α 1).prod (gammaMeasure (β₀ + α) 1))) =
      ∫⁻ p, g p ∂((gammaMeasure β₀ 1).prod ((gammaMeasure α 1).prod (gammaMeasure (β₀ + α) 1))) := by
    intro g hg
    have hExpand : ∀ F : ℝ × ℝ × ℝ → ℝ≥0∞, Measurable F →
        ∫⁻ p, F p ∂((gammaMeasure β₀ 1).prod ((gammaMeasure α 1).prod (gammaMeasure (β₀ + α) 1))) =
        ENNReal.ofReal (Real.Gamma β₀)⁻¹ * ENNReal.ofReal (Real.Gamma α)⁻¹ *
          ENNReal.ofReal (Real.Gamma (β₀ + α))⁻¹ *
        ∫⁻ w in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (w ^ (β₀ + α - 1) * Real.exp (-w)) *
          ENNReal.ofReal (s ^ (β₀ + α - 1) * Real.exp (-s) * (1 - t) ^ (β₀ - 1) * t ^ (α - 1)) *
          F (s * (1 - t), s * t, w) := by
      intro F hF
      have hFint : Measurable (Function.uncurry fun u v : ℝ =>
          ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ (β₀ + α - 1) * Real.exp (-w)) * F (u, v, w)) := by
        have hm : Measurable (fun q : (ℝ × ℝ) × ℝ =>
            ENNReal.ofReal (q.2 ^ (β₀ + α - 1) * Real.exp (-q.2)) * F (q.1.1, q.1.2, q.2)) := by
          refine Measurable.mul ?_ (hF.comp ?_)
          · fun_prop
          · exact (measurable_fst.comp measurable_fst).prodMk
              ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
        exact hm.lintegral_prod_right'
      have hFint_v : ∀ u : ℝ, Measurable (fun v : ℝ =>
          ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ (β₀ + α - 1) * Real.exp (-w)) * F (u, v, w)) :=
        fun u => hFint.comp (measurable_const.prodMk measurable_id)
      have hFint_u : Measurable (fun u : ℝ =>
          ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (v ^ (α - 1) * Real.exp (-v)) *
            (ENNReal.ofReal (Real.Gamma (β₀ + α))⁻¹ *
              ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ (β₀ + α - 1) * Real.exp (-w)) * F (u, v, w))) := by
        have hm : Measurable (fun p : ℝ × ℝ =>
            ENNReal.ofReal (p.2 ^ (α - 1) * Real.exp (-p.2)) *
              (ENNReal.ofReal (Real.Gamma (β₀ + α))⁻¹ *
                (Function.uncurry fun u v => ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ (β₀ + α - 1) * Real.exp (-w)) * F (u, v, w)) p)) := by
          exact Measurable.mul (by fun_prop) (measurable_const.mul hFint)
        exact hm.lintegral_prod_right'
      rw [lintegral_prod _ hF.aemeasurable]
      have h_inner : ∀ u : ℝ,
          ∫⁻ q, F (u, q) ∂((gammaMeasure α 1).prod (gammaMeasure (β₀ + α) 1)) =
          ENNReal.ofReal (Real.Gamma α)⁻¹ *
            ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (v ^ (α - 1) * Real.exp (-v)) *
              (ENNReal.ofReal (Real.Gamma (β₀ + α))⁻¹ *
                ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ (β₀ + α - 1) * Real.exp (-w)) * F (u, v, w)) := by
        intro u
        have hFu : Measurable (fun q : ℝ × ℝ => F (u, q)) :=
          hF.comp (measurable_const.prodMk measurable_id)
        rw [lintegral_prod _ hFu.aemeasurable]
        have h_w : ∀ v : ℝ,
            ∫⁻ w, F (u, v, w) ∂(gammaMeasure (β₀ + α) 1) =
            ENNReal.ofReal (Real.Gamma (β₀ + α))⁻¹ *
              ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ (β₀ + α - 1) * Real.exp (-w)) * F (u, v, w) := by
          intro v
          exact lintegral_gammaMeasure_one hβα
            (hF.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
        simp_rw [h_w]
        exact lintegral_gammaMeasure_one hα (measurable_const.mul (hFint_v u))
      simp_rw [h_inner]
      rw [lintegral_gammaMeasure_one hβ (f := fun u => ENNReal.ofReal (Real.Gamma α)⁻¹ *
        ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (v ^ (α - 1) * Real.exp (-v)) *
          (ENNReal.ofReal (Real.Gamma (β₀ + α))⁻¹ *
            ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ (β₀ + α - 1) * Real.exp (-w)) * F (u, v, w)))
        (measurable_const.mul hFint_u)]
      have hpull : ∀ u : ℝ,
          ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (v ^ (α - 1) * Real.exp (-v)) *
            (ENNReal.ofReal (Real.Gamma (β₀ + α))⁻¹ *
              ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ (β₀ + α - 1) * Real.exp (-w)) * F (u, v, w)) =
          ENNReal.ofReal (Real.Gamma (β₀ + α))⁻¹ *
            ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (v ^ (α - 1) * Real.exp (-v)) *
              ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ (β₀ + α - 1) * Real.exp (-w)) * F (u, v, w) := by
        intro u
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
        ring
      simp_rw [hpull]
      have hpull2 :
          ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (β₀ - 1) * Real.exp (-u)) *
            (ENNReal.ofReal (Real.Gamma α)⁻¹ * (ENNReal.ofReal (Real.Gamma (β₀ + α))⁻¹ *
              ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (v ^ (α - 1) * Real.exp (-v)) *
                ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ (β₀ + α - 1) * Real.exp (-w)) * F (u, v, w))) =
          ENNReal.ofReal (Real.Gamma α)⁻¹ * ENNReal.ofReal (Real.Gamma (β₀ + α))⁻¹ *
            ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ),
              ENNReal.ofReal (u ^ (β₀ - 1) * v ^ (α - 1) * Real.exp (-(u + v))) *
              (∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ (β₀ + α - 1) * Real.exp (-w)) * F (u, v, w)) := by
        rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
        refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        have hu0 : 0 < u := hu
        rw [← mul_assoc (ENNReal.ofReal (Real.Gamma α)⁻¹),
            mul_comm (ENNReal.ofReal (u ^ (β₀ - 1) * Real.exp (-u))), mul_assoc]
        congr 1
        rw [mul_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
        have hv0 : 0 < v := hv
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [neg_add, Real.exp_add]
        ring
      rw [hpull2, ← mul_assoc, ← mul_assoc]
      congr 1
      rw [lintegral_gamma_uv_to_st hFint]
      have hswap1 : ∀ s : ℝ, s ∈ Ioi (0 : ℝ) →
          ∫⁻ t in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (s ^ (β₀ + α - 1) * Real.exp (-s) * (1 - t) ^ (β₀ - 1) * t ^ (α - 1)) *
            (∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ (β₀ + α - 1) * Real.exp (-w)) * F (s * (1 - t), s * t, w)) =
          ∫⁻ w in Ioi (0 : ℝ), ∫⁻ t in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (w ^ (β₀ + α - 1) * Real.exp (-w)) *
            ENNReal.ofReal (s ^ (β₀ + α - 1) * Real.exp (-s) * (1 - t) ^ (β₀ - 1) * t ^ (α - 1)) *
            F (s * (1 - t), s * t, w) := by
        intro s _
        have hpull_in : ∀ t : ℝ,
            ENNReal.ofReal (s ^ (β₀ + α - 1) * Real.exp (-s) * (1 - t) ^ (β₀ - 1) * t ^ (α - 1)) *
            (∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ (β₀ + α - 1) * Real.exp (-w)) * F (s * (1 - t), s * t, w)) =
            ∫⁻ w in Ioi (0 : ℝ),
              ENNReal.ofReal (w ^ (β₀ + α - 1) * Real.exp (-w)) *
              ENNReal.ofReal (s ^ (β₀ + α - 1) * Real.exp (-s) * (1 - t) ^ (β₀ - 1) * t ^ (α - 1)) *
              F (s * (1 - t), s * t, w) := by
          intro t
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
          ring
        simp_rw [hpull_in]
        rw [lintegral_lintegral_swap]
        have hm_sub : Measurable (fun p : ℝ × ℝ => (s * (1 - p.1), s * p.1, p.2)) := by fun_prop
        exact (((by fun_prop : Measurable fun p : ℝ × ℝ =>
            ENNReal.ofReal (p.2 ^ (β₀ + α - 1) * Real.exp (-p.2)) *
            ENNReal.ofReal (s ^ (β₀ + α - 1) * Real.exp (-s) * (1 - p.1) ^ (β₀ - 1) * p.1 ^ (α - 1))).mul
          (hF.comp hm_sub))).aemeasurable
      rw [setLIntegral_congr_fun measurableSet_Ioi hswap1]
      rw [lintegral_lintegral_swap]
      have hm_outer : Measurable (fun p : ℝ × ℝ =>
          ∫⁻ t in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (p.2 ^ (β₀ + α - 1) * Real.exp (-p.2)) *
            ENNReal.ofReal (p.1 ^ (β₀ + α - 1) * Real.exp (-p.1) * (1 - t) ^ (β₀ - 1) * t ^ (α - 1)) *
            F (p.1 * (1 - t), p.1 * t, p.2)) := by
        have hm_all : Measurable (fun q : (ℝ × ℝ) × ℝ =>
            ENNReal.ofReal (q.1.2 ^ (β₀ + α - 1) * Real.exp (-q.1.2)) *
            ENNReal.ofReal (q.1.1 ^ (β₀ + α - 1) * Real.exp (-q.1.1) * (1 - q.2) ^ (β₀ - 1) * q.2 ^ (α - 1)) *
            F (q.1.1 * (1 - q.2), q.1.1 * q.2, q.1.2)) := by
          have hm3 : Measurable (fun q : (ℝ × ℝ) × ℝ => (q.1.1 * (1 - q.2), q.1.1 * q.2, q.1.2)) := by fun_prop
          exact (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ =>
            ENNReal.ofReal (q.1.2 ^ (β₀ + α - 1) * Real.exp (-q.1.2)) *
            ENNReal.ofReal (q.1.1 ^ (β₀ + α - 1) * Real.exp (-q.1.1) * (1 - q.2) ^ (β₀ - 1) * q.2 ^ (α - 1))).mul
            (hF.comp hm3)
        exact hm_all.lintegral_prod_right'
      exact hm_outer.aemeasurable
    change ∫⁻ p, (g ∘ gammaLukacsMap) p ∂((gammaMeasure β₀ 1).prod ((gammaMeasure α 1).prod (gammaMeasure (β₀ + α) 1))) = _
    rw [hExpand (g ∘ gammaLukacsMap) (hg.comp measurable_gammaLukacsMap), hExpand g hg]
    congr 1
    rw [lintegral_lintegral_swap]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      have hw0 : 0 < w := hw
      have hs0 : 0 < s := hs
      have ht0 : 0 < t := ht.1
      have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
      have hmap : gammaLukacsMap (w * (1 - t), w * t, s) = (s * (1 - t), s * t, w) := by
        unfold gammaLukacsMap
        have hsum : w * (1 - t) + w * t = w := by ring
        rw [hsum]
        have hwne : w ≠ 0 := hw0.ne'
        refine Prod.ext ?_ (Prod.ext ?_ rfl)
        · field_simp
        · field_simp
      simp only [Function.comp_apply, hmap]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring
    · have hm_all : Measurable (fun q : (ℝ × ℝ) × ℝ =>
          ENNReal.ofReal (q.1.1 ^ (β₀ + α - 1) * Real.exp (-q.1.1)) *
          ENNReal.ofReal (q.1.2 ^ (β₀ + α - 1) * Real.exp (-q.1.2) * (1 - q.2) ^ (β₀ - 1) * q.2 ^ (α - 1)) *
          (g ∘ gammaLukacsMap) (q.1.2 * (1 - q.2), q.1.2 * q.2, q.1.1)) := by
        have hm3 : Measurable (fun q : (ℝ × ℝ) × ℝ => (q.1.2 * (1 - q.2), q.1.2 * q.2, q.1.1)) := by
          fun_prop
        exact (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ =>
          ENNReal.ofReal (q.1.1 ^ (β₀ + α - 1) * Real.exp (-q.1.1)) *
          ENNReal.ofReal (q.1.2 ^ (β₀ + α - 1) * Real.exp (-q.1.2) * (1 - q.2) ^ (β₀ - 1) * q.2 ^ (α - 1))).mul
          ((hg.comp measurable_gammaLukacsMap).comp hm3)
      exact hm_all.lintegral_prod_right'.aemeasurable
  have h1 := h_eq (s.indicator (fun _ => (1 : ℝ≥0∞))) (measurable_const.indicator hs)
  rw [lintegral_indicator hs, lintegral_const, one_mul, Measure.restrict_apply_univ] at h1
  have h2 : ∀ p, s.indicator (fun _ => (1 : ℝ≥0∞)) (gammaLukacsMap p) =
      (gammaLukacsMap ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) p := by
    intro p; by_cases hp : gammaLukacsMap p ∈ s <;> simp [Set.indicator, hp]
  simp_rw [h2] at h1
  rw [lintegral_indicator (hs.preimage measurable_gammaLukacsMap), lintegral_const, one_mul,
    Measure.restrict_apply_univ] at h1
  exact h1

noncomputable def burkeStep3 (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.2.2 * (1 + p.1 / p.2.1), p.2.2 * (1 + p.2.1 / p.1), (p.1⁻¹ + p.2.1⁻¹)⁻¹)

lemma measurable_burkeStep3 : Measurable burkeStep3 := by
  unfold burkeStep3
  fun_prop

lemma burkeStep3_measurePreserving {β₀ α : ℝ} (hβ : 0 < β₀) (hα : 0 < α) :
    MeasurePreserving burkeStep3
      ((invGammaMeasure β₀).prod ((invGammaMeasure α).prod (invGammaMeasure (β₀ + α))))
      ((invGammaMeasure β₀).prod ((invGammaMeasure α).prod (invGammaMeasure (β₀ + α)))) := by
  have hβα : 0 < β₀ + α := add_pos hβ hα
  have : IsProbabilityMeasure (gammaMeasure β₀ 1) := isProbabilityMeasure_gammaMeasure hβ zero_lt_one
  have : IsProbabilityMeasure (gammaMeasure α 1) := isProbabilityMeasure_gammaMeasure hα zero_lt_one
  have : IsProbabilityMeasure (gammaMeasure (β₀ + α) 1) := isProbabilityMeasure_gammaMeasure hβα zero_lt_one
  let inv3 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.1⁻¹, p.2.1⁻¹, p.2.2⁻¹)
  have hinv3_m : Measurable inv3 := by
    dsimp only [inv3]; fun_prop
  have hprod_eq :
      (invGammaMeasure β₀).prod ((invGammaMeasure α).prod (invGammaMeasure (β₀ + α))) =
      Measure.map inv3 ((gammaMeasure β₀ 1).prod ((gammaMeasure α 1).prod (gammaMeasure (β₀ + α) 1))) := by
    rw [invGammaMeasure_eq_map_gamma β₀ hβ, invGammaMeasure_eq_map_gamma α hα,
      invGammaMeasure_eq_map_gamma (β₀ + α) hβα]
    have h1 : (Measure.map Inv.inv (gammaMeasure α 1)).prod (Measure.map Inv.inv (gammaMeasure (β₀ + α) 1)) =
        Measure.map (Prod.map Inv.inv Inv.inv) ((gammaMeasure α 1).prod (gammaMeasure (β₀ + α) 1)) :=
      Measure.map_prod_map _ _ measurable_inv measurable_inv
    rw [h1]
    exact Measure.map_prod_map _ _ measurable_inv (measurable_inv.prodMap measurable_inv)
  refine ⟨measurable_burkeStep3, ?_⟩
  rw [hprod_eq, Measure.map_map measurable_burkeStep3 hinv3_m]
  have hconj : burkeStep3 ∘ inv3 =ᵐ[(gammaMeasure β₀ 1).prod ((gammaMeasure α 1).prod (gammaMeasure (β₀ + α) 1))]
      inv3 ∘ gammaLukacsMap := by
    have hpos : ∀ {θ : ℝ}, 0 < θ → ∀ᵐ x ∂(gammaMeasure θ 1), 0 < x := by
      intro θ _
      rw [ae_iff, gammaMeasure]
      have h2 : {a : ℝ | ¬ 0 < a} = (Ioi (0 : ℝ))ᶜ := rfl
      rw [h2, withDensity_apply _ measurableSet_Ioi.compl, setLIntegral_congr Ioi_compl_ae_eq_Iio]
      exact setLIntegral_eq_zero measurableSet_Iio fun x hx => gammaPDF_of_neg hx
    have h1 : ∀ᵐ p : ℝ × ℝ × ℝ ∂((gammaMeasure β₀ 1).prod ((gammaMeasure α 1).prod (gammaMeasure (β₀ + α) 1))),
        0 < p.1 := Measure.quasiMeasurePreserving_fst.ae (hpos hβ)
    have h2 : ∀ᵐ p : ℝ × ℝ × ℝ ∂((gammaMeasure β₀ 1).prod ((gammaMeasure α 1).prod (gammaMeasure (β₀ + α) 1))),
        0 < p.2.1 :=
      (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae (hpos hα)
    have h3 : ∀ᵐ p : ℝ × ℝ × ℝ ∂((gammaMeasure β₀ 1).prod ((gammaMeasure α 1).prod (gammaMeasure (β₀ + α) 1))),
        0 < p.2.2 :=
      (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd).ae (hpos hβα)
    filter_upwards [h1, h2, h3] with ⟨u, v, w⟩ hu hv hw
    simp only [Function.comp_apply, inv3, burkeStep3, gammaLukacsMap]
    have hune : u ≠ 0 := hu.ne'
    have hvne : v ≠ 0 := hv.ne'
    have hwne : w ≠ 0 := hw.ne'
    have huv : u + v ≠ 0 := (add_pos hu hv).ne'
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · field_simp
    · field_simp
      ring
    · simp only [inv_inv]
  rw [Measure.map_congr hconj, ← Measure.map_map hinv3_m measurable_gammaLukacsMap,
    (gammaLukacsMap_measurePreserving hβ hα).map_eq]

def splitLastEquiv (d : ℕ) : (Fin (d + 1) → ℝ) ≃ᵐ (Fin d → ℝ) × ℝ where
  toFun v := (Fin.init v, v (Fin.last d))
  invFun p := Fin.snoc p.1 p.2
  left_inv v := Fin.snoc_init_self v
  right_inv p := by
    refine Prod.ext (funext fun i => ?_) ?_
    · simp [Fin.snoc_castSucc]
    · simp [Fin.snoc_last]
  measurable_toFun := by
    refine Measurable.prodMk ?_ (measurable_pi_apply _)
    exact measurable_pi_iff.mpr fun i : Fin d => measurable_pi_apply (i.castSucc : Fin (d + 1))
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun i => ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change Measurable (fun p : (Fin d → ℝ) × ℝ => Fin.snoc (α := fun _ => ℝ) p.1 p.2 (Fin.last d))
      simp only [Fin.snoc_last]
      exact measurable_snd
    · change Measurable (fun p : (Fin d → ℝ) × ℝ => Fin.snoc (α := fun _ => ℝ) p.1 p.2 j.castSucc)
      simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply j).comp measurable_fst

lemma splitLastEquiv_measurePreserving {d : ℕ} (μ : Fin (d + 1) → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving (splitLastEquiv d) (Measure.pi μ)
      ((Measure.pi (fun i : Fin d => μ i.castSucc)).prod (μ (Fin.last d))) := by
  refine ⟨(splitLastEquiv d).measurable, ?_⟩
  have hinv : Measure.map (splitLastEquiv d).symm
      ((Measure.pi (fun i : Fin d => μ i.castSucc)).prod (μ (Fin.last d))) = Measure.pi μ := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (splitLastEquiv d).symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : (splitLastEquiv d).symm ⁻¹' Set.univ.pi s =
        (Set.univ.pi (fun i : Fin d => s i.castSucc)) ×ˢ (s (Fin.last d)) := by
      ext ⟨u, x⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, splitLastEquiv,
        MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk]
      constructor
      · intro h
        exact ⟨fun i => by simpa [Fin.snoc_castSucc] using h i.castSucc,
          by simpa [Fin.snoc_last] using h (Fin.last d)⟩
      · rintro ⟨hu, hx⟩ i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [Fin.snoc_last] using hx
        · simpa [Fin.snoc_castSucc] using hu j
    rw [hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_castSucc]
  rw [← hinv, Measure.map_map (splitLastEquiv d).measurable (splitLastEquiv d).symm.measurable]
  simp

lemma mp_prodAssoc {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (ρ : Measure γ) [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ] :
    MeasurePreserving (MeasurableEquiv.prodAssoc (α := α) (β := β) (γ := γ))
      ((μ.prod ν).prod ρ) (μ.prod (ν.prod ρ)) := by
  refine ⟨MeasurableEquiv.prodAssoc.measurable, ?_⟩
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply MeasurableEquiv.prodAssoc.measurable (hs.prod ht)]
  have h1 : ∀ _a : α, (ν.prod ρ) t = ∫⁻ b, ∫⁻ c, t.indicator (fun _ => 1) (b, c) ∂ρ ∂ν := by
    intro _; rw [← lintegral_prod _ (measurable_const.indicator ht).aemeasurable,
      lintegral_indicator ht, lintegral_const, one_mul, Measure.restrict_apply_univ]
  have hL : ((μ.prod ν).prod ρ) (MeasurableEquiv.prodAssoc ⁻¹' (s ×ˢ t)) =
      ∫⁻ p, ∫⁻ c, (s ×ˢ t).indicator (fun _ => (1 : ℝ≥0∞)) (p.1, (p.2, c)) ∂ρ ∂(μ.prod ν) := by
    have hcomp_m : Measurable (fun x : (α × β) × γ =>
        (s ×ˢ t).indicator (fun _ => (1 : ℝ≥0∞)) (MeasurableEquiv.prodAssoc x)) :=
      (measurable_const.indicator (hs.prod ht)).comp MeasurableEquiv.prodAssoc.measurable
    calc ((μ.prod ν).prod ρ) (MeasurableEquiv.prodAssoc ⁻¹' (s ×ˢ t))
        = ∫⁻ x, (MeasurableEquiv.prodAssoc ⁻¹' (s ×ˢ t)).indicator (fun _ => (1 : ℝ≥0∞)) x ∂((μ.prod ν).prod ρ) := by
          rw [lintegral_indicator ((hs.prod ht).preimage MeasurableEquiv.prodAssoc.measurable),
            lintegral_const, one_mul, Measure.restrict_apply_univ]
      _ = ∫⁻ x, (s ×ˢ t).indicator (fun _ => (1 : ℝ≥0∞)) (MeasurableEquiv.prodAssoc x) ∂((μ.prod ν).prod ρ) := by
          refine lintegral_congr fun x => ?_
          by_cases hx : MeasurableEquiv.prodAssoc x ∈ s ×ˢ t <;> simp [Set.indicator, hx]
      _ = ∫⁻ p, ∫⁻ c, (s ×ˢ t).indicator (fun _ => (1 : ℝ≥0∞)) (p.1, (p.2, c)) ∂ρ ∂(μ.prod ν) :=
          lintegral_prod _ hcomp_m.aemeasurable
  have hinner_m : Measurable (fun p : α × β =>
      ∫⁻ c, (s ×ˢ t).indicator (fun _ => (1 : ℝ≥0∞)) (p.1, (p.2, c)) ∂ρ) :=
    ((measurable_const.indicator (hs.prod ht)).comp MeasurableEquiv.prodAssoc.measurable).lintegral_prod_right'
  rw [hL, lintegral_prod _ hinner_m.aemeasurable]
  have hsplit : ∀ a : α,
      ∫⁻ b, ∫⁻ c, (s ×ˢ t).indicator (fun _ => (1 : ℝ≥0∞)) (a, (b, c)) ∂ρ ∂ν =
      s.indicator (fun _ => (ν.prod ρ) t) a := by
    intro a
    by_cases ha : a ∈ s
    · simp only [Set.indicator_of_mem ha]
      rw [h1 a]
      refine lintegral_congr fun b => lintegral_congr fun c => ?_
      by_cases hbc : (b, c) ∈ t <;> simp [Set.indicator, ha, hbc]
    · simp only [Set.indicator_of_notMem ha]
      have h0 : ∀ b c, (s ×ˢ t).indicator (fun _ => (1 : ℝ≥0∞)) (a, (b, c)) = 0 :=
        fun b c => Set.indicator_of_notMem (fun h => ha (Set.mem_prod.mp h).1) _
      simp [h0]
  simp_rw [hsplit]
  rw [lintegral_indicator hs, lintegral_const, mul_comm, Measure.restrict_apply_univ]

lemma mp_prodAssoc_symm {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (ρ : Measure γ) [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ] :
    MeasurePreserving (MeasurableEquiv.prodAssoc (α := α) (β := β) (γ := γ)).symm
      (μ.prod (ν.prod ρ)) ((μ.prod ν).prod ρ) :=
  (mp_prodAssoc μ ν ρ).symm

lemma mp_prodComm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν] :
    MeasurePreserving (MeasurableEquiv.prodComm (α := α) (β := β)) (μ.prod ν) (ν.prod μ) :=
  ⟨MeasurableEquiv.prodComm.measurable, Measure.prod_swap⟩

def midSwap {A B C D : Type*} (x : (A × B) × (C × D)) : (A × C) × (B × D) :=
  ((x.1.1, x.2.1), (x.1.2, x.2.2))

lemma mp_midSwap {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]
    (μA : Measure A) (μB : Measure B) (μC : Measure C) (μD : Measure D)
    [SigmaFinite μA] [SigmaFinite μB] [SigmaFinite μC] [SigmaFinite μD] :
    MeasurePreserving (midSwap (A := A) (B := B) (C := C) (D := D))
      ((μA.prod μB).prod (μC.prod μD)) ((μA.prod μC).prod (μB.prod μD)) := by
  have h1 := mp_prodAssoc μA μB (μC.prod μD)
  have h2 := (MeasurePreserving.id μA).prod (mp_prodAssoc_symm μB μC μD)
  have h3 := (MeasurePreserving.id μA).prod ((mp_prodComm μB μC).prod (MeasurePreserving.id μD))
  have h4 := (MeasurePreserving.id μA).prod (mp_prodAssoc μC μB μD)
  have h5 := mp_prodAssoc_symm μA μC (μB.prod μD)
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

noncomputable def burkeIter : (d : ℕ) → ℝ × (Fin d → ℝ) × (Fin d → ℝ) → ℝ × (Fin d → ℝ) × (Fin d → ℝ)
  | 0 => id
  | d + 1 => fun p =>
    let q := burkeIter d (p.1, Fin.init p.2.1, Fin.init p.2.2)
    let r := burkeStep3 (q.1, p.2.1 (Fin.last d), p.2.2 (Fin.last d))
    (r.1, Fin.snoc q.2.1 r.2.1, Fin.snoc q.2.2 r.2.2)

lemma measurable_burkeIter (d : ℕ) : Measurable (burkeIter d) := by
  induction d with
  | zero => exact measurable_id
  | succ d ih =>
    unfold burkeIter
    have hinit1 : Measurable (fun p : ℝ × (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) => Fin.init p.2.1) :=
      measurable_pi_iff.mpr fun i : Fin d =>
        (measurable_pi_apply (i.castSucc : Fin (d + 1))).comp (measurable_fst.comp measurable_snd)
    have hinit2 : Measurable (fun p : ℝ × (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) => Fin.init p.2.2) :=
      measurable_pi_iff.mpr fun i : Fin d =>
        (measurable_pi_apply (i.castSucc : Fin (d + 1))).comp (measurable_snd.comp measurable_snd)
    have hq : Measurable (fun p : ℝ × (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) =>
        burkeIter d (p.1, Fin.init p.2.1, Fin.init p.2.2)) :=
      ih.comp (measurable_fst.prodMk (hinit1.prodMk hinit2))
    have hlast1 : Measurable (fun p : ℝ × (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) => p.2.1 (Fin.last d)) :=
      (measurable_pi_apply (Fin.last d)).comp (measurable_fst.comp measurable_snd)
    have hlast2 : Measurable (fun p : ℝ × (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) => p.2.2 (Fin.last d)) :=
      (measurable_pi_apply (Fin.last d)).comp (measurable_snd.comp measurable_snd)
    have hr : Measurable (fun p : ℝ × (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) =>
        burkeStep3 ((burkeIter d (p.1, Fin.init p.2.1, Fin.init p.2.2)).1,
          p.2.1 (Fin.last d), p.2.2 (Fin.last d))) :=
      measurable_burkeStep3.comp ((measurable_fst.comp hq).prodMk (hlast1.prodMk hlast2))
    have hsnoc1 : Measurable (fun p : ℝ × (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) =>
        (splitLastEquiv d).symm ((burkeIter d (p.1, Fin.init p.2.1, Fin.init p.2.2)).2.1,
          (burkeStep3 ((burkeIter d (p.1, Fin.init p.2.1, Fin.init p.2.2)).1,
            p.2.1 (Fin.last d), p.2.2 (Fin.last d))).2.1)) :=
      (splitLastEquiv d).symm.measurable.comp
        ((measurable_fst.comp (measurable_snd.comp hq)).prodMk (measurable_fst.comp (measurable_snd.comp hr)))
    have hsnoc2 : Measurable (fun p : ℝ × (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) =>
        (splitLastEquiv d).symm ((burkeIter d (p.1, Fin.init p.2.1, Fin.init p.2.2)).2.2,
          (burkeStep3 ((burkeIter d (p.1, Fin.init p.2.1, Fin.init p.2.2)).1,
            p.2.1 (Fin.last d), p.2.2 (Fin.last d))).2.2)) :=
      (splitLastEquiv d).symm.measurable.comp
        ((measurable_snd.comp (measurable_snd.comp hq)).prodMk (measurable_snd.comp (measurable_snd.comp hr)))
    exact (measurable_fst.comp hr).prodMk (hsnoc1.prodMk hsnoc2)

lemma burkeIter_measurePreserving (d : ℕ) (β₀ : ℝ) (hβ : 0 < β₀)
    (α : Fin d → ℝ) (hα : ∀ i, 0 < α i) :
    MeasurePreserving (burkeIter d)
      ((invGammaMeasure β₀).prod
        ((Measure.pi fun i => invGammaMeasure (α i)).prod
          (Measure.pi fun i => invGammaMeasure (β₀ + α i))))
      ((invGammaMeasure β₀).prod
        ((Measure.pi fun i => invGammaMeasure (α i)).prod
          (Measure.pi fun i => invGammaMeasure (β₀ + α i)))) := by
  induction d with
  | zero => exact MeasurePreserving.id _
  | succ d ih =>
    have : IsProbabilityMeasure (invGammaMeasure β₀) := isProbabilityMeasure_invGamma hβ
    have : ∀ i : Fin (d + 1), IsProbabilityMeasure (invGammaMeasure (α i)) :=
      fun i => isProbabilityMeasure_invGamma (hα i)
    have : ∀ i : Fin (d + 1), IsProbabilityMeasure (invGammaMeasure (β₀ + α i)) :=
      fun i => isProbabilityMeasure_invGamma (add_pos hβ (hα i))
    let μβ := invGammaMeasure β₀
    let μα_init := Measure.pi (fun i : Fin d => invGammaMeasure (α i.castSucc))
    let μβα_init := Measure.pi (fun i : Fin d => invGammaMeasure (β₀ + α i.castSucc))
    let μα_last := invGammaMeasure (α (Fin.last d))
    let μβα_last := invGammaMeasure (β₀ + α (Fin.last d))
    -- Step 1: split both Fin (d+1) vectors into (init, last)
    have hsplit : MeasurePreserving
        (Prod.map id (Prod.map (splitLastEquiv d) (splitLastEquiv d)))
        (μβ.prod ((Measure.pi fun i => invGammaMeasure (α i)).prod
          (Measure.pi fun i => invGammaMeasure (β₀ + α i))))
        (μβ.prod ((μα_init.prod μα_last).prod (μβα_init.prod μβα_last))) :=
      (MeasurePreserving.id μβ).prod
        ((splitLastEquiv_measurePreserving (fun i => invGammaMeasure (α i))).prod
          (splitLastEquiv_measurePreserving (fun i => invGammaMeasure (β₀ + α i))))
    -- Step 2: swap middle two factors in (A × B) × (C × D) → (A × C) × (B × D)
    have hr1 : MeasurePreserving
        ((MeasurableEquiv.prodAssoc.symm : ℝ × ((Fin d → ℝ) × (Fin d → ℝ)) × (ℝ × ℝ) → _) ∘
          Prod.map id midSwap)
        (μβ.prod ((μα_init.prod μα_last).prod (μβα_init.prod μβα_last)))
        ((μβ.prod (μα_init.prod μβα_init)).prod (μα_last.prod μβα_last)) :=
      (mp_prodAssoc_symm μβ (μα_init.prod μβα_init) (μα_last.prod μβα_last)).comp
        ((MeasurePreserving.id μβ).prod (mp_midSwap μα_init μα_last μβα_init μβα_last))
    have hiter : MeasurePreserving (Prod.map (burkeIter d) id)
        ((μβ.prod (μα_init.prod μβα_init)).prod (μα_last.prod μβα_last))
        ((μβ.prod (μα_init.prod μβα_init)).prod (μα_last.prod μβα_last)) :=
      (ih (fun i => α i.castSucc) (fun i => hα i.castSucc)).prod (MeasurePreserving.id _)
    have hr2 : MeasurePreserving
        ((MeasurableEquiv.prodAssoc.symm : ℝ × (ℝ × ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) → _) ∘
          Prod.map id MeasurableEquiv.prodComm ∘
          (MeasurableEquiv.prodAssoc : (ℝ × ((Fin d → ℝ) × (Fin d → ℝ))) × (ℝ × ℝ) → _))
        ((μβ.prod (μα_init.prod μβα_init)).prod (μα_last.prod μβα_last))
        ((μβ.prod (μα_last.prod μβα_last)).prod (μα_init.prod μβα_init)) :=
      (mp_prodAssoc_symm μβ (μα_last.prod μβα_last) (μα_init.prod μβα_init)).comp
        (((MeasurePreserving.id μβ).prod (mp_prodComm (μα_init.prod μβα_init) (μα_last.prod μβα_last))).comp
          (mp_prodAssoc μβ (μα_init.prod μβα_init) (μα_last.prod μβα_last)))
    have hstep3 : MeasurePreserving (Prod.map burkeStep3 id)
        ((μβ.prod (μα_last.prod μβα_last)).prod (μα_init.prod μβα_init))
        ((μβ.prod (μα_last.prod μβα_last)).prod (μα_init.prod μβα_init)) :=
      (burkeStep3_measurePreserving hβ (hα (Fin.last d))).prod (MeasurePreserving.id _)
    have hr3 : MeasurePreserving
        (Prod.map id (Prod.map (splitLastEquiv d).symm (splitLastEquiv d).symm) ∘
          Prod.map id midSwap ∘
          Prod.map id MeasurableEquiv.prodComm ∘
          (MeasurableEquiv.prodAssoc : (ℝ × (ℝ × ℝ)) × ((Fin d → ℝ) × (Fin d → ℝ)) → _))
        ((μβ.prod (μα_last.prod μβα_last)).prod (μα_init.prod μβα_init))
        (μβ.prod ((Measure.pi fun i => invGammaMeasure (α i)).prod
          (Measure.pi fun i => invGammaMeasure (β₀ + α i)))) := by
      have hs1_inv := (splitLastEquiv_measurePreserving (fun i => invGammaMeasure (α i))).symm
      have hs2_inv := (splitLastEquiv_measurePreserving (fun i => invGammaMeasure (β₀ + α i))).symm
      have ha := mp_prodAssoc μβ (μα_last.prod μβα_last) (μα_init.prod μβα_init)
      have hb := (MeasurePreserving.id μβ).prod (mp_prodComm (μα_last.prod μβα_last) (μα_init.prod μβα_init))
      have hc := (MeasurePreserving.id μβ).prod (mp_midSwap μα_init μβα_init μα_last μβα_last)
      have hd := (MeasurePreserving.id μβ).prod (hs1_inv.prod hs2_inv)
      exact hd.comp (hc.comp (hb.comp ha))
    have hall := hr3.comp (hstep3.comp (hr2.comp (hiter.comp (hr1.comp hsplit))))
    have hfun_eq :
        (Prod.map id (Prod.map (splitLastEquiv d).symm (splitLastEquiv d).symm) ∘
          Prod.map id midSwap ∘
          Prod.map id MeasurableEquiv.prodComm ∘
          (MeasurableEquiv.prodAssoc : (ℝ × (ℝ × ℝ)) × ((Fin d → ℝ) × (Fin d → ℝ)) → _)) ∘
        Prod.map burkeStep3 id ∘
        ((MeasurableEquiv.prodAssoc.symm : ℝ × (ℝ × ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) → _) ∘
          Prod.map id MeasurableEquiv.prodComm ∘
          (MeasurableEquiv.prodAssoc : (ℝ × ((Fin d → ℝ) × (Fin d → ℝ))) × (ℝ × ℝ) → _)) ∘
        Prod.map (burkeIter d) id ∘
        ((MeasurableEquiv.prodAssoc.symm : ℝ × ((Fin d → ℝ) × (Fin d → ℝ)) × (ℝ × ℝ) → _) ∘
          Prod.map id midSwap) ∘
        Prod.map id (Prod.map (splitLastEquiv d) (splitLastEquiv d)) =
        burkeIter (d + 1) := by
      funext p
      rfl
    rwa [hfun_eq] at hall

abbrev BurkeInIdx (l N : ℕ) := {k : ℕ // k ∈ Finset.Ioc l N} ⊕ {k : ℕ // k ∈ Finset.Icc l N}
abbrev BurkeOutIdx (l N : ℕ) := {k : ℕ // k ∈ Finset.Ioc l N} ⊕ {k : ℕ // k ∈ Finset.Ioc l N} ⊕ Unit

/-- Lemma 3.13 (burkelm1): Burke property for a single geometric row insertion with inverse-gamma inputs. -/
def claim_5 : Prop :=
  ∀ (l N : ℕ), 1 ≤ l → l < N →
    ∀ (α β : ℕ → ℝ),
      (∀ k, l < k → k ≤ N → 0 < α k) →
      (∀ k, l ≤ k → k ≤ N → 0 < β k) →
      (∀ k, l < k → k ≤ N → β k = β l + α k) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (η b : ℕ → Ω → ℝ),
        (∀ k, l < k → k ≤ N → Measurable (η k)) →
        (∀ k, l ≤ k → k ≤ N → Measurable (b k)) →
        iIndepFun (fun (i : BurkeInIdx l N) (ω : Ω) =>
          (match i with | Sum.inl k => η k.1 ω | Sum.inr k => b k.1 ω : ℝ)) μ →
        (∀ k, l < k → k ≤ N → μ.map (η k) = invGammaMeasure (α k)) →
        (∀ k, l ≤ k → k ≤ N → μ.map (b k) = invGammaMeasure (β k)) →
        let η' := fun k ω => rowInsertEtaOut l (fun r => η r ω) (fun r => b r ω) k
        let b' := fun k ω => rowInsertBOut l (fun r => η r ω) (fun r => b r ω) k
        let ζN := fun ω => rowInsertZeta l (fun r => η r ω) (fun r => b r ω) N
        iIndepFun (fun (i : BurkeOutIdx l N) (ω : Ω) =>
          (match i with
          | Sum.inl k => η' k.1 ω
          | Sum.inr (Sum.inl k) => b' k.1 ω
          | Sum.inr (Sum.inr Unit.unit) => ζN ω : ℝ)) μ ∧
        (∀ k, l < k → k ≤ N → μ.map (η' k) = invGammaMeasure (α k)) ∧
        (∀ k, l < k → k ≤ N → μ.map (b' k) = invGammaMeasure (β k)) ∧
        μ.map ζN = invGammaMeasure (β l)

lemma burkeIter_eq_rowInsert (l : ℕ) (hl : 1 ≤ l) (η b : ℕ → ℝ) (d : ℕ) :
    let q := burkeIter d (b l, (fun i : Fin d => η (l + 1 + i.1)), (fun i : Fin d => b (l + 1 + i.1)))
    q.1 = rowInsertZeta l η b (l + d) ∧
    (∀ i : Fin d, q.2.1 i = rowInsertEtaOut l η b (l + 1 + i.1)) ∧
    (∀ i : Fin d, q.2.2 i = rowInsertBOut l η b (l + 1 + i.1)) := by
  induction d with
  | zero =>
    dsimp only [burkeIter, id_eq]
    refine ⟨?_, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    cases l with
    | zero => omega
    | succ m => simp [rowInsertZeta]
  | succ d ih =>
    have hinit1 : Fin.init (fun i : Fin (d + 1) => η (l + 1 + i.1)) =
        (fun i : Fin d => η (l + 1 + i.1)) := rfl
    have hinit2 : Fin.init (fun i : Fin (d + 1) => b (l + 1 + i.1)) =
        (fun i : Fin d => b (l + 1 + i.1)) := rfl
    obtain ⟨ihζ, ihη', ihb'⟩ := ih
    dsimp only [burkeIter]
    rw [hinit1, hinit2]
    set q := burkeIter d (b l, (fun i : Fin d => η (l + 1 + i.1)), (fun i : Fin d => b (l + 1 + i.1)))
    have hlast_idx : l + 1 + (Fin.last d).1 = l + (d + 1) := by dsimp [Fin.last]; omega
    have hnotlt : ¬ l + (d + 1) < l := by omega
    have hne : l + (d + 1) ≠ l := by omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [burkeStep3, hlast_idx, ihζ]
      rw [← add_assoc]
      have hnotlt' : ¬ l + d + 1 < l := by omega
      have hne' : l + d + 1 ≠ l := by omega
      simp only [rowInsertZeta, hnotlt', hne', ↓reduceIte]
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last, burkeStep3, hlast_idx, ihζ, rowInsertEtaOut]
        have h1 : ¬ l + (d + 1) ≤ l := by omega
        have h2 : l + (d + 1) - 1 = l + d := by omega
        simp only [h1, ↓reduceIte, h2]
      · simp only [Fin.snoc_castSucc]
        exact ihη' j
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last, burkeStep3, hlast_idx, ihζ, rowInsertBOut]
        have h1 : ¬ l + (d + 1) ≤ l := by omega
        have h2 : l + (d + 1) - 1 = l + d := by omega
        simp only [h1, ↓reduceIte, h2]
      · simp only [Fin.snoc_castSucc]
        exact ihb' j

theorem prove_claim_5 : claim_5 := by
  intro l N hl hlN α β hα hβ hβα Ω _ μ _ η b hηm hbm hind hηlaw hblaw
  dsimp only
  set d := N - l with hd_def
  have hld : l + d = N := by omega
  let inVec : Ω → BurkeInIdx l N → ℝ := fun ω i =>
    match i with | Sum.inl k => η k.1 ω | Sum.inr k => b k.1 ω
  let outVec : Ω → BurkeOutIdx l N → ℝ := fun ω i =>
    match i with
    | Sum.inl k => rowInsertEtaOut l (fun r => η r ω) (fun r => b r ω) k.1
    | Sum.inr (Sum.inl k) => rowInsertBOut l (fun r => η r ω) (fun r => b r ω) k.1
    | Sum.inr (Sum.inr ()) => rowInsertZeta l (fun r => η r ω) (fun r => b r ω) N
  let inMarg : BurkeInIdx l N → Measure ℝ := fun i =>
    match i with | Sum.inl k => invGammaMeasure (α k.1) | Sum.inr k => invGammaMeasure (β k.1)
  let outMarg : BurkeOutIdx l N → Measure ℝ := fun i =>
    match i with
    | Sum.inl k => invGammaMeasure (α k.1)
    | Sum.inr (Sum.inl k) => invGammaMeasure (β k.1)
    | Sum.inr (Sum.inr ()) => invGammaMeasure (β l)
  have h_in_prob : ∀ i : BurkeInIdx l N, IsProbabilityMeasure (inMarg i) := by
    rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · rw [Finset.mem_Ioc] at hk; exact isProbabilityMeasure_invGamma (hα k hk.1 hk.2)
    · rw [Finset.mem_Icc] at hk; exact isProbabilityMeasure_invGamma (hβ k hk.1 hk.2)
  have h_out_prob : ∀ i : BurkeOutIdx l N, IsProbabilityMeasure (outMarg i) := by
    rintro (⟨k, hk⟩ | ⟨k, hk⟩ | ⟨⟩)
    · rw [Finset.mem_Ioc] at hk; exact isProbabilityMeasure_invGamma (hα k hk.1 hk.2)
    · rw [Finset.mem_Ioc] at hk; exact isProbabilityMeasure_invGamma (hβ k hk.1.le hk.2)
    · exact isProbabilityMeasure_invGamma (hβ l le_rfl hlN.le)
  have h_in_meas : ∀ i : BurkeInIdx l N, Measurable (fun ω => inVec ω i) := by
    rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · rw [Finset.mem_Ioc] at hk; exact hηm k hk.1 hk.2
    · rw [Finset.mem_Icc] at hk; exact hbm k hk.1 hk.2
  have h_in_map : μ.map inVec = Measure.pi inMarg := by
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (h_in_meas i).aemeasurable)).mp hind
    rw [h1]
    congr 1
    funext i
    rcases i with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [Finset.mem_Ioc] at hk; exact hηlaw k hk.1 hk.2
    · rw [Finset.mem_Icc] at hk; exact hblaw k hk.1 hk.2
  let eIn : (BurkeInIdx l N → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) × (Fin d → ℝ) :=
    { toFun := fun f =>
        (f (Sum.inr ⟨l, Finset.mem_Icc.mpr ⟨le_rfl, hlN.le⟩⟩),
         (fun i : Fin d => f (Sum.inl ⟨l + 1 + i.1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩)),
         (fun i : Fin d => f (Sum.inr ⟨l + 1 + i.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)))
      invFun := fun p i =>
        match i with
        | Sum.inl ⟨k, hk⟩ => p.2.1 ⟨k - (l + 1), by rw [Finset.mem_Ioc] at hk; omega⟩
        | Sum.inr ⟨k, hk⟩ =>
          if hkl : k = l then p.1
          else p.2.2 ⟨k - (l + 1), by rw [Finset.mem_Icc] at hk; omega⟩
      left_inv := fun f => by
        funext i
        rcases i with ⟨k, hk⟩ | ⟨k, hk⟩
        · dsimp only
          have hk' := Finset.mem_Ioc.mp hk
          congr 2; exact Subtype.ext (by dsimp; omega)
        · dsimp only
          have hk' := Finset.mem_Icc.mp hk
          by_cases hkl : k = l
          · simp only [hkl, ↓reduceDIte]
          · simp only [hkl, ↓reduceDIte]
            congr 2; exact Subtype.ext (by dsimp; omega)
      right_inv := fun ⟨z, u, v⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp
        · funext i; dsimp only; congr 1; exact Fin.ext (by dsimp; omega)
        · funext i
          have hne : l + 1 + i.1 ≠ l := by omega
          simp only [hne, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
      measurable_toFun := by
        refine (measurable_pi_apply _).prodMk (Measurable.prodMk ?_ ?_)
        · exact measurable_pi_iff.mpr fun i => measurable_pi_apply _
        · exact measurable_pi_iff.mpr fun i => measurable_pi_apply _
      measurable_invFun := by
        refine measurable_pi_iff.mpr fun i => ?_
        rcases i with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact (measurable_pi_apply (⟨k - (l + 1), by rw [Finset.mem_Ioc] at hk; omega⟩ : Fin d)).comp
            (measurable_fst.comp measurable_snd)
        · change Measurable (fun p : ℝ × (Fin d → ℝ) × (Fin d → ℝ) =>
            if hkl : k = l then p.1 else p.2.2 ⟨k - (l + 1), by rw [Finset.mem_Icc] at hk; omega⟩)
          by_cases hkl : k = l
          · simp only [hkl, ↓reduceDIte]
            exact measurable_fst
          · simp only [hkl, ↓reduceDIte]
            exact (measurable_pi_apply (⟨k - (l + 1), by rw [Finset.mem_Icc] at hk; omega⟩ : Fin d)).comp
              (measurable_snd.comp measurable_snd) }
  let eOut : (ℝ × (Fin d → ℝ) × (Fin d → ℝ)) ≃ᵐ (BurkeOutIdx l N → ℝ) :=
    { toFun := fun p i =>
        match i with
        | Sum.inl ⟨k, hk⟩ => p.2.1 ⟨k - (l + 1), by rw [Finset.mem_Ioc] at hk; omega⟩
        | Sum.inr (Sum.inl ⟨k, hk⟩) => p.2.2 ⟨k - (l + 1), by rw [Finset.mem_Ioc] at hk; omega⟩
        | Sum.inr (Sum.inr ()) => p.1
      invFun := fun f =>
        (f (Sum.inr (Sum.inr ())),
         (fun i : Fin d => f (Sum.inl ⟨l + 1 + i.1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩)),
         (fun i : Fin d => f (Sum.inr (Sum.inl ⟨l + 1 + i.1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩))))
      left_inv := fun ⟨z, u, v⟩ => by
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · funext i; dsimp only; congr 1; exact Fin.ext (by dsimp; omega)
        · funext i; dsimp only; congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun f => by
        funext i
        rcases i with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨⟩
        · dsimp only; have hk' := Finset.mem_Ioc.mp hk; congr 2; exact Subtype.ext (by dsimp; omega)
        · dsimp only; have hk' := Finset.mem_Ioc.mp hk; congr 3; exact Subtype.ext (by dsimp; omega)
        · rfl
      measurable_toFun := by
        refine measurable_pi_iff.mpr fun i => ?_
        rcases i with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨⟩
        · exact (measurable_pi_apply (⟨k - (l + 1), by rw [Finset.mem_Ioc] at hk; omega⟩ : Fin d)).comp
            (measurable_fst.comp measurable_snd)
        · exact (measurable_pi_apply (⟨k - (l + 1), by rw [Finset.mem_Ioc] at hk; omega⟩ : Fin d)).comp
            (measurable_snd.comp measurable_snd)
        · exact measurable_fst
      measurable_invFun := by
        refine (measurable_pi_apply _).prodMk (Measurable.prodMk ?_ ?_)
        · exact measurable_pi_iff.mpr fun i => measurable_pi_apply _
        · exact measurable_pi_iff.mpr fun i => measurable_pi_apply _ }
  let αv : Fin d → ℝ := fun i => α (l + 1 + i.1)
  have hαv_pos : ∀ i : Fin d, 0 < αv i := fun i => hα (l + 1 + i.1) (by omega) (by omega)
  have hβv_eq : ∀ i : Fin d, β l + αv i = β (l + 1 + i.1) :=
    fun i => (hβα (l + 1 + i.1) (by omega) (by omega)).symm
  have : IsProbabilityMeasure (invGammaMeasure (β l)) := isProbabilityMeasure_invGamma (hβ l le_rfl hlN.le)
  have : ∀ i : Fin d, IsProbabilityMeasure (invGammaMeasure (αv i)) := fun i => isProbabilityMeasure_invGamma (hαv_pos i)
  have : ∀ i : Fin d, IsProbabilityMeasure (invGammaMeasure (β l + αv i)) :=
    fun i => isProbabilityMeasure_invGamma (add_pos (hβ l le_rfl hlN.le) (hαv_pos i))
  let prodMeas : Measure (ℝ × (Fin d → ℝ) × (Fin d → ℝ)) :=
    (invGammaMeasure (β l)).prod
      ((Measure.pi fun i : Fin d => invGammaMeasure (αv i)).prod
        (Measure.pi fun i : Fin d => invGammaMeasure (β l + αv i)))
  have h_eIn_mp : Measure.map eIn (Measure.pi inMarg) = prodMeas := by
    have hinv : Measure.map eIn.symm prodMeas = Measure.pi inMarg := by
      symm
      refine Measure.pi_eq fun s hs => ?_
      rw [Measure.map_apply eIn.symm.measurable (MeasurableSet.univ_pi hs)]
      let s0 : Set ℝ := s (Sum.inr ⟨l, Finset.mem_Icc.mpr ⟨le_rfl, hlN.le⟩⟩)
      let s1 : Fin d → Set ℝ := fun i => s (Sum.inl ⟨l + 1 + i.1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩)
      let s2 : Fin d → Set ℝ := fun i => s (Sum.inr ⟨l + 1 + i.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
      have hpre : eIn.symm ⁻¹' Set.univ.pi s = s0 ×ˢ ((Set.univ.pi s1) ×ˢ (Set.univ.pi s2)) := by
        ext ⟨z, u, v⟩
        simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, s0, s1, s2, eIn,
          MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk]
        constructor
        · intro h
          refine ⟨by simpa using h (Sum.inr ⟨l, Finset.mem_Icc.mpr ⟨le_rfl, hlN.le⟩⟩),
            fun i => by
              have hi := h (Sum.inl ⟨l + 1 + i.1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩)
              simpa [show l + 1 + i.1 - (l + 1) = i.1 by omega] using hi,
            fun i => by
              have hne : l + 1 + i.1 ≠ l := by omega
              have hi := h (Sum.inr ⟨l + 1 + i.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
              simpa [hne, show l + 1 + i.1 - (l + 1) = i.1 by omega] using hi⟩
        · rintro ⟨hz, hu, hv⟩ (⟨k, hk⟩ | ⟨k, hk⟩)
          · have hk' := Finset.mem_Ioc.mp hk
            have hi := hu ⟨k - (l + 1), by omega⟩
            have hkeq : l + 1 + (k - (l + 1)) = k := by omega
            have hsub : (⟨l + 1 + (k - (l + 1)), Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩ : {k : ℕ // k ∈ Finset.Ioc l N}) = ⟨k, hk⟩ :=
              Subtype.ext hkeq
            rwa [hsub] at hi
          · have hk' := Finset.mem_Icc.mp hk
            by_cases hkl : k = l
            · simp only [hkl, ↓reduceDIte]
              exact hz
            · simp only [hkl, ↓reduceDIte]
              have hi := hv ⟨k - (l + 1), by omega⟩
              have hkeq : l + 1 + (k - (l + 1)) = k := by omega
              have hsub : (⟨l + 1 + (k - (l + 1)), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ : {k : ℕ // k ∈ Finset.Icc l N}) = ⟨k, hk⟩ :=
                Subtype.ext hkeq
              rwa [hsub] at hi
      rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
      rw [Fintype.prod_sum_type]
      let eIoc : Fin d ≃ {k : ℕ // k ∈ Finset.Ioc l N} :=
        { toFun := fun i => ⟨l + 1 + i.1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
          invFun := fun k => ⟨k.1 - (l + 1), by have := Finset.mem_Ioc.mp k.2; omega⟩
          left_inv := fun i => Fin.ext (by dsimp; omega)
          right_inv := fun k => Subtype.ext (by have := Finset.mem_Ioc.mp k.2; dsimp; omega) }
      have hprod1 : ∏ k : {k : ℕ // k ∈ Finset.Ioc l N}, inMarg (Sum.inl k) (s (Sum.inl k)) =
          ∏ i : Fin d, invGammaMeasure (αv i) (s1 i) := by
        rw [← Equiv.prod_comp eIoc]
        rfl
      have hprod2 : ∏ k : {k : ℕ // k ∈ Finset.Icc l N}, inMarg (Sum.inr k) (s (Sum.inr k)) =
          invGammaMeasure (β l) s0 * ∏ i : Fin d, invGammaMeasure (β l + αv i) (s2 i) := by
        let k0 : {k : ℕ // k ∈ Finset.Icc l N} := ⟨l, Finset.mem_Icc.mpr ⟨le_rfl, hlN.le⟩⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)]
        congr 1
        refine Finset.prod_bij (fun k _ => ⟨k.1 - (l + 1), by
            have hk := Finset.mem_Icc.mp k.2
            have hne : k.1 ≠ l := fun h => by
              have hmem := (Finset.mem_erase.mp (by assumption)).1
              exact hmem (Subtype.ext h)
            omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b hb hab
          have ha' := Finset.mem_erase.mp ha
          have hb' := Finset.mem_erase.mp hb
          have ha1 : a.1 ≠ l := fun h => ha'.1 (Subtype.ext h)
          have hb1 : b.1 ≠ l := fun h => hb'.1 (Subtype.ext h)
          have ha2 := Finset.mem_Icc.mp a.2
          have hb2 := Finset.mem_Icc.mp b.2
          have hval : a.1 - (l + 1) = b.1 - (l + 1) := congrArg Fin.val hab
          exact Subtype.ext (by omega)
        · intro i _
          refine ⟨⟨l + 1 + i.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_, Fin.ext (by dsimp; omega)⟩
          exact Finset.mem_erase.mpr ⟨fun h => by have := congrArg Subtype.val h; dsimp [k0] at this; omega, Finset.mem_univ _⟩
        · intro k hk
          have hk1 := Finset.mem_erase.mp hk
          have hne : k.1 ≠ l := fun h => hk1.1 (Subtype.ext h)
          have hk2 := Finset.mem_Icc.mp k.2
          have hkeq : l + 1 + (k.1 - (l + 1)) = k.1 := by omega
          dsimp only [inMarg, s2]
          rw [hβv_eq]
          simp only [hkeq]
      rw [hprod1, hprod2]
      ring
    rw [← hinv, Measure.map_map eIn.measurable eIn.symm.measurable]
    simp
  have h_eOut_mp : Measure.map eOut prodMeas = Measure.pi outMarg := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply eOut.measurable (MeasurableSet.univ_pi hs)]
    let s0 : Set ℝ := s (Sum.inr (Sum.inr ()))
    let s1 : Fin d → Set ℝ := fun i => s (Sum.inl ⟨l + 1 + i.1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩)
    let s2 : Fin d → Set ℝ := fun i => s (Sum.inr (Sum.inl ⟨l + 1 + i.1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩))
    have hpre : eOut ⁻¹' Set.univ.pi s = s0 ×ˢ ((Set.univ.pi s1) ×ˢ (Set.univ.pi s2)) := by
      ext ⟨z, u, v⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, s0, s1, s2, eOut,
        MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      constructor
      · intro h
        refine ⟨h (Sum.inr (Sum.inr ())),
          fun i => by
            have hi := h (Sum.inl ⟨l + 1 + i.1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩)
            simpa [show l + 1 + i.1 - (l + 1) = i.1 by omega] using hi,
          fun i => by
            have hi := h (Sum.inr (Sum.inl ⟨l + 1 + i.1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩))
            simpa [show l + 1 + i.1 - (l + 1) = i.1 by omega] using hi⟩
      · rintro ⟨hz, hu, hv⟩ (⟨k, hk⟩ | ⟨k, hk⟩ | ⟨⟩)
        · have hk' := Finset.mem_Ioc.mp hk
          have hi := hu ⟨k - (l + 1), by omega⟩
          have hkeq : l + 1 + (k - (l + 1)) = k := by omega
          have hsub : (⟨l + 1 + (k - (l + 1)), Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩ : {k : ℕ // k ∈ Finset.Ioc l N}) = ⟨k, hk⟩ :=
            Subtype.ext hkeq
          rwa [hsub] at hi
        · have hk' := Finset.mem_Ioc.mp hk
          have hi := hv ⟨k - (l + 1), by omega⟩
          have hkeq : l + 1 + (k - (l + 1)) = k := by omega
          have hsub : (⟨l + 1 + (k - (l + 1)), Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩ : {k : ℕ // k ∈ Finset.Ioc l N}) = ⟨k, hk⟩ :=
            Subtype.ext hkeq
          rwa [hsub] at hi
        · exact hz
    rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit)]
    let eIoc : Fin d ≃ {k : ℕ // k ∈ Finset.Ioc l N} :=
      { toFun := fun i => ⟨l + 1 + i.1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
        invFun := fun k => ⟨k.1 - (l + 1), by have := Finset.mem_Ioc.mp k.2; omega⟩
        left_inv := fun i => Fin.ext (by dsimp; omega)
        right_inv := fun k => Subtype.ext (by have := Finset.mem_Ioc.mp k.2; dsimp; omega) }
    have hprod1 : ∏ k : {k : ℕ // k ∈ Finset.Ioc l N}, outMarg (Sum.inl k) (s (Sum.inl k)) =
        ∏ i : Fin d, invGammaMeasure (αv i) (s1 i) := by
      rw [← Equiv.prod_comp eIoc]; rfl
    have hprod2 : ∏ k : {k : ℕ // k ∈ Finset.Ioc l N}, outMarg (Sum.inr (Sum.inl k)) (s (Sum.inr (Sum.inl k))) =
        ∏ i : Fin d, invGammaMeasure (β l + αv i) (s2 i) := by
      rw [← Equiv.prod_comp eIoc]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [eIoc, outMarg, s2, Equiv.coe_fn_mk]
      rw [hβv_eq]
    rw [hprod1, hprod2]
    dsimp only [outMarg, s0]
    ring
  have hout_eq : outVec = eOut ∘ burkeIter d ∘ eIn ∘ inVec := by
    funext ω i
    have hbi := burkeIter_eq_rowInsert l hl (fun r => η r ω) (fun r => b r ω) d
    rcases i with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨⟩
    · have hk' := Finset.mem_Ioc.mp hk
      simp only [Function.comp_apply, outVec, eOut, eIn, inVec, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      have h2 := hbi.2.1 ⟨k - (l + 1), by omega⟩
      have hkeq : l + 1 + (k - (l + 1)) = k := by omega
      rw [h2, hkeq]
    · have hk' := Finset.mem_Ioc.mp hk
      simp only [Function.comp_apply, outVec, eOut, eIn, inVec, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      have h2 := hbi.2.2 ⟨k - (l + 1), by omega⟩
      have hkeq : l + 1 + (k - (l + 1)) = k := by omega
      rw [h2, hkeq]
    · simp only [Function.comp_apply, outVec, eOut, eIn, inVec, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      rw [hbi.1, hld]
  have h_inVec_meas : Measurable inVec := measurable_pi_iff.mpr h_in_meas
  have h_outVec_meas : Measurable outVec := by
    rw [hout_eq]
    exact eOut.measurable.comp ((measurable_burkeIter d).comp (eIn.measurable.comp h_inVec_meas))
  have h_out_map : μ.map outVec = Measure.pi outMarg := by
    rw [hout_eq, ← Measure.map_map eOut.measurable ((measurable_burkeIter d).comp (eIn.measurable.comp h_inVec_meas)),
      ← Measure.map_map (measurable_burkeIter d) (eIn.measurable.comp h_inVec_meas),
      ← Measure.map_map eIn.measurable h_inVec_meas,
      h_in_map, h_eIn_mp,
      (burkeIter_measurePreserving d (β l) (hβ l le_rfl hlN.le) αv hαv_pos).map_eq,
      h_eOut_mp]
  have h_eval_marg : ∀ i : BurkeOutIdx l N, μ.map (fun ω => outVec ω i) = outMarg i := by
    intro i
    calc μ.map (fun ω => outVec ω i)
        = (μ.map outVec).map (Function.eval i) := (Measure.map_map (measurable_pi_apply i) h_outVec_meas).symm
      _ = (Measure.pi outMarg).map (Function.eval i) := by rw [h_out_map]
      _ = outMarg i := (MeasureTheory.measurePreserving_eval outMarg i).map_eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · change iIndepFun (fun i ω => outVec ω i) μ
    rw [iIndepFun_iff_map_fun_eq_pi_map (f := fun i ω => outVec ω i)
      (fun i => ((measurable_pi_apply i).comp h_outVec_meas).aemeasurable)]
    rw [h_out_map]
    congr 1
    funext i
    exact (h_eval_marg i).symm
  · intro k hlk hkN
    exact h_eval_marg (Sum.inl ⟨k, Finset.mem_Ioc.mpr ⟨hlk, hkN⟩⟩)
  · intro k hlk hkN
    exact h_eval_marg (Sum.inr (Sum.inl ⟨k, Finset.mem_Ioc.mpr ⟨hlk, hkN⟩⟩))
  · exact h_eval_marg (Sum.inr (Sum.inr ()))

/-! ### 4. Kernels and intertwining relations (Lemma 5.1, Proposition 3.4, Corollary 3.6) -/

lemma sigmaFinite_haarPos : SigmaFinite haarPos := by
  refine ⟨⟨{
    set := fun n : ℕ => Ioo (Real.exp (-(n : ℝ))) (Real.exp (n : ℝ)) ∪ (Ioi (0 : ℝ))ᶜ
    set_mem := fun _ => trivial
    finite := fun n => by
      refine lt_of_le_of_lt (measure_union_le _ _) ?_
      rw [haarPos_Ioi_compl, add_zero, haarPos,
        Measure.map_apply Real.continuous_exp.measurable measurableSet_Ioo]
      have hpre : Real.exp ⁻¹' Ioo (Real.exp (-(n : ℝ))) (Real.exp (n : ℝ)) = Ioo (-(n : ℝ)) (n : ℝ) := by
        ext t; simp [Real.exp_lt_exp]
      rw [hpre, Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top
    spanning := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union, Set.mem_Ioo, Set.mem_compl_iff, Set.mem_Ioi,
        Set.mem_univ, iff_true]
      by_cases hx : 0 < x
      · obtain ⟨n, hn⟩ := exists_nat_gt |Real.log x|
        refine ⟨n, Or.inl ⟨?_, ?_⟩⟩
        · rw [← Real.exp_log hx, Real.exp_lt_exp]
          linarith [neg_abs_le (Real.log x)]
        · rw [← Real.exp_log hx, Real.exp_lt_exp]
          linarith [le_abs_self (Real.log x)]
      · exact ⟨0, Or.inr hx⟩
  }⟩⟩

noncomputable def haarProd (k : ℕ) : Measure (Fin k → ℝ) :=
  letI : SigmaFinite haarPos := sigmaFinite_haarPos
  Measure.pi (fun _ : Fin k => haarPos)

lemma sigmaFinite_haarProd (k : ℕ) : SigmaFinite (haarProd k) := by
  letI : SigmaFinite haarPos := sigmaFinite_haarPos
  unfold haarProd
  infer_instance

lemma haarProd_pos_ae (k : ℕ) : ∀ᵐ x ∂(haarProd k), ∀ i : Fin k, 0 < x i := by
  letI : SigmaFinite haarPos := sigmaFinite_haarPos
  have h1 : ∀ i : Fin k, ∀ᵐ x ∂(haarProd k), 0 < x i := by
    intro i
    rw [ae_iff]
    have hset : {x : Fin k → ℝ | ¬ 0 < x i} =
        Set.univ.pi (fun j : Fin k => if j = i then (Ioi (0 : ℝ))ᶜ else Set.univ) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_univ_pi, Set.mem_compl_iff, Set.mem_Ioi]
      constructor
      · intro hx j
        split_ifs with hji
        · subst hji; exact hx
        · trivial
      · intro h
        simpa using h i
    rw [hset, haarProd, Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [if_pos rfl, haarPos_Ioi_compl]
  exact ae_all_iff.mpr h1

lemma haarProd_map_div {k : ℕ} (C : Fin k → ℝ) (hC : ∀ i, 0 < C i) :
    Measure.map (fun x : Fin k → ℝ => fun i => C i / x i) (haarProd k) = haarProd k := by
  letI : SigmaFinite haarPos := sigmaFinite_haarPos
  unfold haarProd
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hm : Measurable (fun x : Fin k → ℝ => fun i => C i / x i) :=
    measurable_pi_iff.mpr fun i => measurable_const.div (measurable_pi_apply i)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun x : Fin k → ℝ => fun i => C i / x i) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => (fun t => C i / t) ⁻¹' s i) := by
    ext x; simp [Set.mem_univ_pi]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hdi : Measurable (fun t : ℝ => C i / t) := by fun_prop
  rw [← Measure.map_apply hdi (hs i), haarPos_map_div (C i) (hC i)]

def consEquiv (k : ℕ) : ℝ × (Fin k → ℝ) ≃ᵐ (Fin (k + 1) → ℝ) where
  toFun p := Fin.cons p.1 p.2
  invFun v := (v 0, Fin.tail v)
  left_inv p := by
    refine Prod.ext (by simp [Fin.cons_zero]) (funext fun i => by simp [Fin.cons_succ])
  right_inv v := Fin.cons_self_tail v
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · change Measurable (fun p : ℝ × (Fin k → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2 0)
      simp only [Fin.cons_zero]; exact measurable_fst
    · change Measurable (fun p : ℝ × (Fin k → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2 j.succ)
      simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd
  measurable_invFun :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun j : Fin k => measurable_pi_apply j.succ)

lemma consEquiv_measurePreserving (k : ℕ) :
    MeasurePreserving (consEquiv k) (haarPos.prod (haarProd k)) (haarProd (k + 1)) := by
  letI : SigmaFinite haarPos := sigmaFinite_haarPos
  letI : SigmaFinite (haarProd k) := sigmaFinite_haarProd k
  refine ⟨(consEquiv k).measurable, ?_⟩
  unfold haarProd
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (consEquiv k).measurable (MeasurableSet.univ_pi hs)]
  have hpre : (consEquiv k) ⁻¹' Set.univ.pi s =
      (s 0) ×ˢ Set.univ.pi (fun j : Fin k => s j.succ) := by
    ext ⟨a, v⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, consEquiv,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    constructor
    · intro h
      exact ⟨by simpa [Fin.cons_zero] using h 0, fun j => by simpa [Fin.cons_succ] using h j.succ⟩
    · rintro ⟨h0, hv⟩ i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [Fin.cons_zero] using h0
      · simpa [Fin.cons_succ] using hv j
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_succ]

noncomputable def PkerDensity (N : ℕ) (γ y y' : Fin N → ℝ) : ℝ :=
  (∏ i : Fin (N - 1), Real.exp (- y' ⟨i.1 + 1, by omega⟩ / y ⟨i.1, by omega⟩)) *
  (∏ j : Fin N, (Real.Gamma (γ j))⁻¹ * (y j / y' j) ^ (γ j) * Real.exp (- y j / y' j))

noncomputable def Pker (N : ℕ) (γ y : Fin N → ℝ) : Measure (Fin N → ℝ) :=
  (haarProd N).withDensity (fun y' => ENNReal.ofReal (PkerDensity N γ y y'))

noncomputable def LakerDensity (k : ℕ) (θ : Fin k → ℝ) (y : Fin k → ℝ) (x : Fin (k - 1) → ℝ) : ℝ :=
  if hk : 0 < k then
    (∏ l : Fin (k - 1),
      (x l / y ⟨l.1, by omega⟩) ^ (θ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ - θ ⟨l.1, by omega⟩)) *
    Real.exp (- ∑ l : Fin (k - 1), (x l / y ⟨l.1, by omega⟩ + y ⟨l.1 + 1, by omega⟩ / x l))
  else 1

noncomputable def Laker (k : ℕ) (θ : Fin k → ℝ) (y : Fin k → ℝ) : Measure (Fin (k - 1) → ℝ) :=
  (haarProd (k - 1)).withDensity (fun x => ENNReal.ofReal (LakerDensity k θ y x))

noncomputable def LkerMap (k : ℕ) (x : Fin (k - 1) → ℝ) (y : Fin k → ℝ)
    (x' : Fin (k - 1) → ℝ) (y1' : ℝ) (j : Fin k) : ℝ :=
  if hj0 : j.1 = 0 then y1'
  else if hjk : j.1 + 1 < k then
    (y ⟨j.1 - 1, by omega⟩ * x' ⟨j.1 - 1, by omega⟩ / x ⟨j.1 - 1, by omega⟩) *
    ((y j + x' ⟨j.1, by omega⟩) / (y ⟨j.1 - 1, by omega⟩ + x' ⟨j.1 - 1, by omega⟩))
  else
    y j * y ⟨j.1 - 1, by omega⟩ * x' ⟨j.1 - 1, by omega⟩ /
      (x ⟨j.1 - 1, by omega⟩ * (y ⟨j.1 - 1, by omega⟩ + x' ⟨j.1 - 1, by omega⟩))

noncomputable def Lker (k : ℕ) (γ_k : ℝ) (x : Fin (k - 1) → ℝ) (y : Fin k → ℝ)
    (x' : Fin (k - 1) → ℝ) : Measure (Fin k → ℝ) :=
  if hk : 2 ≤ k then
    Measure.map (LkerMap k x y x')
      (haarPos.withDensity fun y1' =>
        ENNReal.ofReal ((Real.Gamma γ_k)⁻¹ *
          ((y ⟨0, by omega⟩ + x' ⟨0, by omega⟩) / y1') ^ γ_k *
          Real.exp (-(y ⟨0, by omega⟩ + x' ⟨0, by omega⟩) / y1')))
  else 0

noncomputable def Rker (k : ℕ) (γ : Fin k → ℝ)
    (p : (Fin (k - 1) → ℝ) × (Fin k → ℝ)) : Measure ((Fin (k - 1) → ℝ) × (Fin k → ℝ)) :=
  if hk : 2 ≤ k then
    (Pker (k - 1) (fun i => γ ⟨i.1, by omega⟩) p.1).bind fun x' =>
      Measure.map (fun y' => (x', y')) (Lker k (γ ⟨k - 1, by omega⟩) p.1 p.2 x')
  else 0

lemma measurable_PkerDensity_pair (N : ℕ) (γ : Fin N → ℝ) :
    Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => PkerDensity N γ p.1 p.2) := by
  unfold PkerDensity
  have h1 : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
      ∏ i : Fin (N - 1), Real.exp (-p.2 ⟨i.1 + 1, by omega⟩ / p.1 ⟨i.1, by omega⟩)) :=
    Finset.measurable_prod Finset.univ fun i _ =>
      (((measurable_pi_apply (⟨i.1 + 1, by omega⟩ : Fin N)).comp measurable_snd).neg.div
        ((measurable_pi_apply (⟨i.1, by omega⟩ : Fin N)).comp measurable_fst)).exp
  have h2 : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
      ∏ j : Fin N, (Real.Gamma (γ j))⁻¹ * (p.1 j / p.2 j) ^ γ j * Real.exp (-p.1 j / p.2 j)) :=
    Finset.measurable_prod Finset.univ fun j _ => by
      have hpow : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => (p.1 j / p.2 j) ^ γ j) :=
        (((measurable_pi_apply j).comp measurable_fst).div
          ((measurable_pi_apply j).comp measurable_snd)).pow_const (γ j)
      have hexp : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => Real.exp (-p.1 j / p.2 j)) :=
        (((measurable_pi_apply j).comp measurable_fst).neg.div
          ((measurable_pi_apply j).comp measurable_snd)).exp
      exact (measurable_const.mul hpow).mul hexp
  exact h1.mul h2

lemma measurable_PkerDensity (N : ℕ) (γ y : Fin N → ℝ) :
    Measurable (PkerDensity N γ y) :=
  (measurable_PkerDensity_pair N γ).of_uncurry_left

lemma measurable_LakerDensity_pair (k : ℕ) (θ : Fin k → ℝ) :
    Measurable (fun p : (Fin k → ℝ) × (Fin (k - 1) → ℝ) => LakerDensity k θ p.1 p.2) := by
  unfold LakerDensity
  by_cases hk : 0 < k
  · simp only [hk, ↓reduceDIte]
    have h1 : Measurable (fun p : (Fin k → ℝ) × (Fin (k - 1) → ℝ) =>
        ∏ l : Fin (k - 1),
          (p.2 l / p.1 ⟨l.1, by omega⟩) ^ (θ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ - θ ⟨l.1, by omega⟩)) :=
      Finset.measurable_prod Finset.univ fun l _ =>
        (((measurable_pi_apply l).comp measurable_snd).div
          ((measurable_pi_apply (⟨l.1, by omega⟩ : Fin k)).comp measurable_fst)).pow_const
            (θ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ - θ ⟨l.1, by omega⟩)
    have h2 : Measurable (fun p : (Fin k → ℝ) × (Fin (k - 1) → ℝ) =>
        Real.exp (- ∑ l : Fin (k - 1), (p.2 l / p.1 ⟨l.1, by omega⟩ + p.1 ⟨l.1 + 1, by omega⟩ / p.2 l))) :=
      Real.continuous_exp.measurable.comp (Measurable.neg (Finset.measurable_sum Finset.univ fun l _ =>
        (((measurable_pi_apply l).comp measurable_snd).div
          ((measurable_pi_apply (⟨l.1, by omega⟩ : Fin k)).comp measurable_fst)).add
          (((measurable_pi_apply (⟨l.1 + 1, by omega⟩ : Fin k)).comp measurable_fst).div
            ((measurable_pi_apply l).comp measurable_snd))))
    exact h1.mul h2
  · simp only [hk, ↓reduceDIte]
    exact measurable_const

lemma measurable_LakerDensity (k : ℕ) (θ y : Fin k → ℝ) :
    Measurable (LakerDensity k θ y) :=
  (measurable_LakerDensity_pair k θ).of_uncurry_left

lemma measurable_LkerMap_all (k : ℕ) (y : Fin k → ℝ) :
    Measurable (fun q : ((Fin (k - 1) → ℝ) × (Fin (k - 1) → ℝ)) × ℝ => LkerMap k q.1.1 y q.1.2 q.2) := by
  refine measurable_pi_iff.mpr fun j => ?_
  unfold LkerMap
  by_cases hj0 : j.1 = 0
  · simp only [hj0, ↓reduceDIte]; exact measurable_snd
  · simp only [hj0, ↓reduceDIte]
    by_cases hjk : j.1 + 1 < k
    · simp only [hjk, ↓reduceDIte]
      have ha : Measurable (fun q : ((Fin (k - 1) → ℝ) × (Fin (k - 1) → ℝ)) × ℝ =>
          y ⟨j.1 - 1, by omega⟩ * q.1.2 ⟨j.1 - 1, by omega⟩ / q.1.1 ⟨j.1 - 1, by omega⟩) :=
        (measurable_const.mul
          ((measurable_pi_apply (⟨j.1 - 1, by omega⟩ : Fin (k - 1))).comp (measurable_snd.comp measurable_fst))).div
          ((measurable_pi_apply (⟨j.1 - 1, by omega⟩ : Fin (k - 1))).comp (measurable_fst.comp measurable_fst))
      have hb : Measurable (fun q : ((Fin (k - 1) → ℝ) × (Fin (k - 1) → ℝ)) × ℝ =>
          (y j + q.1.2 ⟨j.1, by omega⟩) / (y ⟨j.1 - 1, by omega⟩ + q.1.2 ⟨j.1 - 1, by omega⟩)) :=
        (measurable_const.add
          ((measurable_pi_apply (⟨j.1, by omega⟩ : Fin (k - 1))).comp (measurable_snd.comp measurable_fst))).div
          (measurable_const.add
          ((measurable_pi_apply (⟨j.1 - 1, by omega⟩ : Fin (k - 1))).comp (measurable_snd.comp measurable_fst)))
      exact ha.mul hb
    · simp only [hjk, ↓reduceDIte]
      have hnum : Measurable (fun q : ((Fin (k - 1) → ℝ) × (Fin (k - 1) → ℝ)) × ℝ =>
          y j * y ⟨j.1 - 1, by omega⟩ * q.1.2 ⟨j.1 - 1, by omega⟩) :=
        measurable_const.mul
          ((measurable_pi_apply (⟨j.1 - 1, by omega⟩ : Fin (k - 1))).comp (measurable_snd.comp measurable_fst))
      have hden : Measurable (fun q : ((Fin (k - 1) → ℝ) × (Fin (k - 1) → ℝ)) × ℝ =>
          q.1.1 ⟨j.1 - 1, by omega⟩ * (y ⟨j.1 - 1, by omega⟩ + q.1.2 ⟨j.1 - 1, by omega⟩)) :=
        ((measurable_pi_apply (⟨j.1 - 1, by omega⟩ : Fin (k - 1))).comp (measurable_fst.comp measurable_fst)).mul
          (measurable_const.add
          ((measurable_pi_apply (⟨j.1 - 1, by omega⟩ : Fin (k - 1))).comp (measurable_snd.comp measurable_fst)))
      exact hnum.div hden

lemma measurable_LkerMap (k : ℕ) (x : Fin (k - 1) → ℝ) (y : Fin k → ℝ) (x' : Fin (k - 1) → ℝ) :
    Measurable (LkerMap k x y x') := by
  have hmk : Measurable (fun y1' : ℝ => ((x, x'), y1')) := measurable_prodMk_left
  exact (measurable_LkerMap_all k y).comp hmk

/-- Lemma 5.1 (lm:2l-int): two-row intertwining equality of measures on Y_{N-1} × Y_N. -/
def claim_6 : Prop :=
  ∀ (N : ℕ), 2 ≤ N →
    ∀ (θ_hat : ℕ → ℝ) (θ : Fin N → ℝ),
      (∀ n, 1 ≤ n → ∀ j : Fin N, 0 < θ_hat n + θ j) →
      ∀ (n : ℕ), 1 ≤ n →
        ∀ (y : Fin N → ℝ), (∀ j : Fin N, 0 < y j) →
          (Pker N (fun j => θ_hat n + θ j) y).bind
            (fun zN => Measure.map (fun zNm1 => (zNm1, zN)) (Laker N θ zN)) =
          (Laker N θ y).bind (fun xhat => Rker N (fun j => θ_hat n + θ j) (xhat, y))

lemma measurable_Laker_eval (k : ℕ) (θ : Fin k → ℝ) {s : Set ((Fin (k - 1) → ℝ) × (Fin k → ℝ))}
    (hs : MeasurableSet s) :
    Measurable (fun zN : Fin k → ℝ =>
      Measure.map (fun zNm1 => (zNm1, zN)) (Laker k θ zN) s) := by
  have hm : ∀ zN : Fin k → ℝ,
      Measure.map (fun zNm1 => (zNm1, zN)) (Laker k θ zN) s =
      ∫⁻ x, ENNReal.ofReal (LakerDensity k θ zN x) *
        s.indicator (fun _ => (1 : ℝ≥0∞)) (x, zN) ∂(haarProd (k - 1)) := by
    intro zN
    rw [Measure.map_apply measurable_prodMk_right hs, Laker,
      withDensity_apply _ (hs.preimage measurable_prodMk_right),
      ← lintegral_indicator (hs.preimage measurable_prodMk_right)]
    refine lintegral_congr fun x => ?_
    by_cases hx : (x, zN) ∈ s
    · have hx' : x ∈ (fun zNm1 => (zNm1, zN)) ⁻¹' s := hx
      simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hx', mul_one]
    · have hx' : x ∉ (fun zNm1 => (zNm1, zN)) ⁻¹' s := hx
      simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx', mul_zero]
  simp_rw [hm]
  letI : SigmaFinite (haarProd (k - 1)) := sigmaFinite_haarProd (k - 1)
  have hall : Measurable (fun p : (Fin k → ℝ) × (Fin (k - 1) → ℝ) =>
      ENNReal.ofReal (LakerDensity k θ p.1 p.2) * s.indicator (fun _ => (1 : ℝ≥0∞)) (p.2, p.1)) :=
    (ENNReal.measurable_ofReal.comp (measurable_LakerDensity_pair k θ)).mul
      ((measurable_const.indicator hs).comp (measurable_snd.prodMk measurable_fst))
  exact hall.lintegral_prod_right'

lemma measurable_Lker_eval (k : ℕ) (γ_k : ℝ) (x : Fin (k - 1) → ℝ) (y : Fin k → ℝ)
    {s : Set ((Fin (k - 1) → ℝ) × (Fin k → ℝ))} (hs : MeasurableSet s) :
    Measurable (fun x' : Fin (k - 1) → ℝ =>
      Measure.map (fun y' => (x', y')) (Lker k γ_k x y x') s) := by
  by_cases hk : 2 ≤ k
  · have hm : ∀ x' : Fin (k - 1) → ℝ,
        Measure.map (fun y' => (x', y')) (Lker k γ_k x y x') s =
        ∫⁻ y1', ENNReal.ofReal ((Real.Gamma γ_k)⁻¹ *
            ((y ⟨0, by omega⟩ + x' ⟨0, by omega⟩) / y1') ^ γ_k *
            Real.exp (-(y ⟨0, by omega⟩ + x' ⟨0, by omega⟩) / y1')) *
          s.indicator (fun _ => (1 : ℝ≥0∞)) (x', LkerMap k x y x' y1') ∂haarPos := by
      intro x'
      rw [Measure.map_apply measurable_prodMk_left hs, Lker, dif_pos hk,
        Measure.map_apply (measurable_LkerMap k x y x') (hs.preimage measurable_prodMk_left),
        withDensity_apply _ ((hs.preimage measurable_prodMk_left).preimage (measurable_LkerMap k x y x')),
        ← lintegral_indicator ((hs.preimage measurable_prodMk_left).preimage (measurable_LkerMap k x y x'))]
      refine lintegral_congr fun y1' => ?_
      by_cases hmem : (x', LkerMap k x y x' y1') ∈ s
      · have hmem' : y1' ∈ LkerMap k x y x' ⁻¹' ((fun y' => (x', y')) ⁻¹' s) := hmem
        simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem', mul_one]
      · have hmem' : y1' ∉ LkerMap k x y x' ⁻¹' ((fun y' => (x', y')) ⁻¹' s) := hmem
        simp only [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem', mul_zero]
    simp_rw [hm]
    letI : SigmaFinite haarPos := sigmaFinite_haarPos
    have hmap_all : Measurable (fun p : (Fin (k - 1) → ℝ) × ℝ => LkerMap k x y p.1 p.2) :=
      (measurable_LkerMap_all k y).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have hdens : Measurable (fun p : (Fin (k - 1) → ℝ) × ℝ =>
        ENNReal.ofReal ((Real.Gamma γ_k)⁻¹ *
          ((y ⟨0, by omega⟩ + p.1 ⟨0, by omega⟩) / p.2) ^ γ_k *
          Real.exp (-(y ⟨0, by omega⟩ + p.1 ⟨0, by omega⟩) / p.2))) := by
      have hs1 : Measurable (fun p : (Fin (k - 1) → ℝ) × ℝ => y ⟨0, by omega⟩ + p.1 ⟨0, by omega⟩) :=
        measurable_const.add ((measurable_pi_apply (⟨0, by omega⟩ : Fin (k - 1))).comp measurable_fst)
      exact ENNReal.measurable_ofReal.comp
        ((measurable_const.mul ((hs1.div measurable_snd).pow_const γ_k)).mul
          ((hs1.neg.div measurable_snd).exp))
    have hall : Measurable (fun p : (Fin (k - 1) → ℝ) × ℝ =>
        ENNReal.ofReal ((Real.Gamma γ_k)⁻¹ *
          ((y ⟨0, by omega⟩ + p.1 ⟨0, by omega⟩) / p.2) ^ γ_k *
          Real.exp (-(y ⟨0, by omega⟩ + p.1 ⟨0, by omega⟩) / p.2)) *
        s.indicator (fun _ => (1 : ℝ≥0∞)) (p.1, LkerMap k x y p.1 p.2)) :=
      hdens.mul ((measurable_const.indicator hs).comp (measurable_fst.prodMk hmap_all))
    exact hall.lintegral_prod_right'
  · simp [Lker, hk]

lemma measurable_Rker_eval (k : ℕ) (γ : Fin k → ℝ) (y : Fin k → ℝ)
    {s : Set ((Fin (k - 1) → ℝ) × (Fin k → ℝ))} (hs : MeasurableSet s) :
    Measurable (fun xhat : Fin (k - 1) → ℝ => Rker k γ (xhat, y) s) := by
  by_cases hk : 2 ≤ k
  · have hm : ∀ xhat : Fin (k - 1) → ℝ,
        Rker k γ (xhat, y) s =
        ∫⁻ x', ENNReal.ofReal (PkerDensity (k - 1) (fun i => γ ⟨i.1, by omega⟩) xhat x') *
          ∫⁻ y1', ENNReal.ofReal ((Real.Gamma (γ ⟨k - 1, by omega⟩))⁻¹ *
              ((y ⟨0, by omega⟩ + x' ⟨0, by omega⟩) / y1') ^ (γ ⟨k - 1, by omega⟩) *
              Real.exp (-(y ⟨0, by omega⟩ + x' ⟨0, by omega⟩) / y1')) *
            s.indicator (fun _ => (1 : ℝ≥0∞)) (x', LkerMap k xhat y x' y1') ∂haarPos ∂(haarProd (k - 1)) := by
      intro xhat
      rw [Rker, dif_pos hk]
      have hae : AEMeasurable (fun x' => Measure.map (fun y' => (x', y')) (Lker k (γ ⟨k - 1, by omega⟩) xhat y x'))
          (Pker (k - 1) (fun i => γ ⟨i.1, by omega⟩) xhat) :=
        (Measure.measurable_of_measurable_coe _ fun t ht => measurable_Lker_eval k _ xhat y ht).aemeasurable
      rw [Measure.bind_apply hs hae, Pker,
        lintegral_withDensity_eq_lintegral_mul _
          (measurable_PkerDensity _ _ _).ennreal_ofReal
          (measurable_Lker_eval k _ xhat y hs)]
      refine lintegral_congr fun x' => ?_
      dsimp only [Pi.mul_apply]
      congr 1
      rw [Measure.map_apply measurable_prodMk_left hs, Lker, dif_pos hk,
        Measure.map_apply (measurable_LkerMap k xhat y x') (hs.preimage measurable_prodMk_left),
        withDensity_apply _ ((hs.preimage measurable_prodMk_left).preimage (measurable_LkerMap k xhat y x')),
        ← lintegral_indicator ((hs.preimage measurable_prodMk_left).preimage (measurable_LkerMap k xhat y x'))]
      refine lintegral_congr fun y1' => ?_
      by_cases hmem : (x', LkerMap k xhat y x' y1') ∈ s
      · have hmem' : y1' ∈ LkerMap k xhat y x' ⁻¹' ((fun y' => (x', y')) ⁻¹' s) := hmem
        simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem', mul_one]
      · have hmem' : y1' ∉ LkerMap k xhat y x' ⁻¹' ((fun y' => (x', y')) ⁻¹' s) := hmem
        simp only [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem', mul_zero]
    simp_rw [hm]
    letI : SigmaFinite haarPos := sigmaFinite_haarPos
    letI : SigmaFinite (haarProd (k - 1)) := sigmaFinite_haarProd (k - 1)
    have hinner : Measurable (fun p : (Fin (k - 1) → ℝ) × (Fin (k - 1) → ℝ) =>
        ∫⁻ y1', ENNReal.ofReal ((Real.Gamma (γ ⟨k - 1, by omega⟩))⁻¹ *
            ((y ⟨0, by omega⟩ + p.2 ⟨0, by omega⟩) / y1') ^ (γ ⟨k - 1, by omega⟩) *
            Real.exp (-(y ⟨0, by omega⟩ + p.2 ⟨0, by omega⟩) / y1')) *
          s.indicator (fun _ => (1 : ℝ≥0∞)) (p.2, LkerMap k p.1 y p.2 y1') ∂haarPos) := by
      have hdens_in : Measurable (fun q : ((Fin (k - 1) → ℝ) × (Fin (k - 1) → ℝ)) × ℝ =>
          ENNReal.ofReal ((Real.Gamma (γ ⟨k - 1, by omega⟩))⁻¹ *
            ((y ⟨0, by omega⟩ + q.1.2 ⟨0, by omega⟩) / q.2) ^ (γ ⟨k - 1, by omega⟩) *
            Real.exp (-(y ⟨0, by omega⟩ + q.1.2 ⟨0, by omega⟩) / q.2))) := by
        have hs1 : Measurable (fun q : ((Fin (k - 1) → ℝ) × (Fin (k - 1) → ℝ)) × ℝ =>
            y ⟨0, by omega⟩ + q.1.2 ⟨0, by omega⟩) :=
          measurable_const.add
            ((measurable_pi_apply (⟨0, by omega⟩ : Fin (k - 1))).comp (measurable_snd.comp measurable_fst))
        exact ENNReal.measurable_ofReal.comp
          ((measurable_const.mul ((hs1.div measurable_snd).pow_const (γ ⟨k - 1, by omega⟩))).mul
            ((hs1.neg.div measurable_snd).exp))
      have hm_in : Measurable (fun q : ((Fin (k - 1) → ℝ) × (Fin (k - 1) → ℝ)) × ℝ =>
          ENNReal.ofReal ((Real.Gamma (γ ⟨k - 1, by omega⟩))⁻¹ *
            ((y ⟨0, by omega⟩ + q.1.2 ⟨0, by omega⟩) / q.2) ^ (γ ⟨k - 1, by omega⟩) *
            Real.exp (-(y ⟨0, by omega⟩ + q.1.2 ⟨0, by omega⟩) / q.2)) *
          s.indicator (fun _ => (1 : ℝ≥0∞)) (q.1.2, LkerMap k q.1.1 y q.1.2 q.2)) :=
        hdens_in.mul
          ((measurable_const.indicator hs).comp ((measurable_snd.comp measurable_fst).prodMk (measurable_LkerMap_all k y)))
      exact hm_in.lintegral_prod_right'
    have hP_all : Measurable (fun p : (Fin (k - 1) → ℝ) × (Fin (k - 1) → ℝ) =>
        ENNReal.ofReal (PkerDensity (k - 1) (fun i => γ ⟨i.1, by omega⟩) p.1 p.2)) :=
      ENNReal.measurable_ofReal.comp (measurable_PkerDensity_pair (k - 1) (fun i => γ ⟨i.1, by omega⟩))
    exact (hP_all.mul hinner).lintegral_prod_right'
  · simp [Rker, hk]

lemma LkerMap_two_row_eq (m : ℕ) (y : Fin (m + 2) → ℝ) (x' : Fin (m + 1) → ℝ)
    (y1' : ℝ) (ytail : Fin (m + 1) → ℝ)
    (hy : ∀ j, 0 < y j) (hx' : ∀ l, 0 < x' l) (hytail : ∀ l, 0 < ytail l) :
    let C : Fin (m + 1) → ℝ := fun l =>
      if hl : l.1 < m then
        y l.castSucc * x' l * (y l.succ + x' ⟨l.1 + 1, by omega⟩) / (y l.castSucc + x' l)
      else
        y (Fin.last (m + 1)) * y (Fin.last m).castSucc * x' (Fin.last m) /
          (y (Fin.last m).castSucc + x' (Fin.last m))
    LkerMap (m + 2) (fun l => C l / ytail l) y x' y1' = Fin.cons y1' ytail := by
  intro C
  funext j
  refine Fin.cases ?_ (fun l => ?_) j
  · simp [LkerMap, Fin.cons_zero]
  · simp only [Fin.cons_succ]
    unfold LkerMap
    have hne0 : ¬ (l.succ : Fin (m + 2)).1 = 0 := by simp
    rw [dif_neg hne0]
    by_cases hlm : l.1 < m
    · have hjk : (l.succ : Fin (m + 2)).1 + 1 < m + 2 := by simp; omega
      rw [dif_pos hjk]
      have hidx : (⟨(l.succ : Fin (m + 2)).1 - 1, by simp; omega⟩ : Fin (m + 1)) = l := Fin.ext (by simp)
      have hidx2 : (⟨(l.succ : Fin (m + 2)).1 - 1, by simp; omega⟩ : Fin (m + 2)) = l.castSucc := Fin.ext (by simp)
      have hidx3 : (⟨(l.succ : Fin (m + 2)).1, by simp; omega⟩ : Fin (m + 1)) = ⟨l.1 + 1, by omega⟩ := Fin.ext (by simp)
      simp only [hidx, hidx2, hidx3, C, dif_pos hlm]
      have h1 : y l.castSucc ≠ 0 := (hy _).ne'
      have h2 : x' l ≠ 0 := (hx' _).ne'
      have h3 : y l.succ + x' ⟨l.1 + 1, by omega⟩ ≠ 0 := (add_pos (hy _) (hx' _)).ne'
      have h4 : y l.castSucc + x' l ≠ 0 := (add_pos (hy _) (hx' _)).ne'
      have h5 : ytail l ≠ 0 := (hytail l).ne'
      field_simp
    · have hjk : ¬ (l.succ : Fin (m + 2)).1 + 1 < m + 2 := by simp; omega
      rw [dif_neg hjk]
      have hl_eq : l = Fin.last m := Fin.ext (by dsimp [Fin.last]; omega)
      subst hl_eq
      have hidx : (⟨((Fin.last m).succ : Fin (m + 2)).1 - 1, by simp⟩ : Fin (m + 1)) = Fin.last m :=
        Fin.ext (by simp)
      have hidx2 : (⟨((Fin.last m).succ : Fin (m + 2)).1 - 1, by simp⟩ : Fin (m + 2)) = (Fin.last m).castSucc :=
        Fin.ext (by simp)
      have hidx3 : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
      simp only [hidx, hidx2]
      rw [hidx3]
      simp only [C, dif_neg (show ¬ (Fin.last m).1 < m by simp)]
      have h1 : y (Fin.last (m + 1)) ≠ 0 := (hy _).ne'
      have h2 : y (Fin.last m).castSucc ≠ 0 := (hy _).ne'
      have h3 : x' (Fin.last m) ≠ 0 := (hx' _).ne'
      have h4 : y (Fin.last m).castSucc + x' (Fin.last m) ≠ 0 := (add_pos (hy _) (hx' _)).ne'
      have h5 : ytail (Fin.last m) ≠ 0 := (hytail _).ne'
      field_simp

lemma prod_C_telescope (m : ℕ) (y : Fin (m + 2) → ℝ) (x' : Fin (m + 1) → ℝ)
    (hy : ∀ j, 0 < y j) (hx' : ∀ l, 0 < x' l) :
    let C : Fin (m + 1) → ℝ := fun l =>
      if hl : l.1 < m then
        y l.castSucc * x' l * (y l.succ + x' ⟨l.1 + 1, by omega⟩) / (y l.castSucc + x' l)
      else
        y (Fin.last (m + 1)) * y (Fin.last m).castSucc * x' (Fin.last m) /
          (y (Fin.last m).castSucc + x' (Fin.last m))
    (y 0 + x' 0) * (∏ l : Fin (m + 1), C l) =
      y (Fin.last (m + 1)) * (∏ l : Fin (m + 1), y l.castSucc * x' l) := by
  intro C
  have hfac : ∀ l : Fin (m + 1), C l =
      (y l.castSucc * x' l) *
      (if hl : l.1 < m then (y l.succ + x' ⟨l.1 + 1, by omega⟩) / (y l.castSucc + x' l)
       else y (Fin.last (m + 1)) / (y (Fin.last m).castSucc + x' (Fin.last m))) := by
    intro l
    dsimp only [C]
    split_ifs with hl
    · ring
    · have hl_eq : l = Fin.last m := Fin.ext (by dsimp [Fin.last]; omega)
      subst hl_eq; ring
  have hprodC : ∏ l : Fin (m + 1), C l =
      (∏ l : Fin (m + 1), y l.castSucc * x' l) *
      (∏ l : Fin (m + 1),
        if hl : l.1 < m then (y l.succ + x' ⟨l.1 + 1, by omega⟩) / (y l.castSucc + x' l)
        else y (Fin.last (m + 1)) / (y (Fin.last m).castSucc + x' (Fin.last m))) := by
    rw [Finset.prod_congr rfl fun l _ => hfac l, Finset.prod_mul_distrib]
  rw [hprodC]
  have htel : (y 0 + x' 0) * (∏ l : Fin (m + 1),
      (if hl : l.1 < m then (y l.succ + x' ⟨l.1 + 1, by omega⟩) / (y l.castSucc + x' l)
       else y (Fin.last (m + 1)) / (y (Fin.last m).castSucc + x' (Fin.last m)))) =
      y (Fin.last (m + 1)) := by
    have hsplit : ∏ l : Fin (m + 1),
        (if hl : l.1 < m then (y l.succ + x' ⟨l.1 + 1, by omega⟩) / (y l.castSucc + x' l)
         else y (Fin.last (m + 1)) / (y (Fin.last m).castSucc + x' (Fin.last m))) =
        (∏ l : Fin m, (y l.castSucc.succ + x' l.succ) / (y l.castSucc.castSucc + x' l.castSucc)) *
        (y (Fin.last (m + 1)) / (y (Fin.last m).castSucc + x' (Fin.last m))) := by
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun l _ => ?_
        have hlt : (l.castSucc : Fin (m + 1)).1 < m := l.isLt
        rw [dif_pos hlt]
        rfl
      · rw [dif_neg (show ¬ (Fin.last m).1 < m by simp)]
    rw [hsplit]
    let g : Fin (m + 1) → ℝ := fun l => y l.castSucc + x' l
    have hg_pos : ∀ l : Fin (m + 1), 0 < g l := fun l => add_pos (hy _) (hx' _)
    have hratio : ∏ l : Fin m, (y l.castSucc.succ + x' l.succ) / (y l.castSucc.castSucc + x' l.castSucc) =
        g (Fin.last m) / g 0 := by
      have h1 : ∀ k : ℕ, (hk : k ≤ m) →
          ∏ l : Fin k, g ⟨l.1 + 1, by omega⟩ / g ⟨l.1, by omega⟩ = g ⟨k, by omega⟩ / g 0 := by
        intro k
        induction k with
        | zero =>
          intro _
          simp [(hg_pos 0).ne']
        | succ k ih =>
          intro hk
          rw [Fin.prod_univ_castSucc]
          simp only [Fin.coe_castSucc, Fin.val_last]
          rw [ih (by omega)]
          have hgne : g ⟨k, by omega⟩ ≠ 0 := (hg_pos _).ne'
          have hg0ne : g 0 ≠ 0 := (hg_pos 0).ne'
          field_simp
      have h2 := h1 m le_rfl
      convert h2 using 1
      · refine Finset.prod_congr rfl fun l _ => ?_
        dsimp only [g]
        congr 1 <;> congr 1
      · rfl
    rw [hratio]
    dsimp only [g]
    have h0ne : y (0 : Fin (m + 1)).castSucc + x' 0 ≠ 0 := (add_pos (hy _) (hx' _)).ne'
    have hmne : y (Fin.last m).castSucc + x' (Fin.last m) ≠ 0 := (add_pos (hy _) (hx' _)).ne'
    have h0eq : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
    rw [h0eq] at h0ne ⊢
    field_simp
  have hmul :
      (y 0 + x' 0) * ((∏ l : Fin (m + 1), y l.castSucc * x' l) *
        ∏ l : Fin (m + 1),
          if hl : l.1 < m then (y l.succ + x' ⟨l.1 + 1, by omega⟩) / (y l.castSucc + x' l)
          else y (Fin.last (m + 1)) / (y (Fin.last m).castSucc + x' (Fin.last m))) =
      ((y 0 + x' 0) * ∏ l : Fin (m + 1),
          if hl : l.1 < m then (y l.succ + x' ⟨l.1 + 1, by omega⟩) / (y l.castSucc + x' l)
          else y (Fin.last (m + 1)) / (y (Fin.last m).castSucc + x' (Fin.last m))) *
        (∏ l : Fin (m + 1), y l.castSucc * x' l) := by ring
  rw [hmul, htel]

lemma two_row_density_eq (m : ℕ) (θ_hat : ℝ) (θ : Fin (m + 2) → ℝ)
    (y : Fin (m + 2) → ℝ) (x' : Fin (m + 1) → ℝ)
    (y1' : ℝ) (ytail : Fin (m + 1) → ℝ)
    (hy : ∀ j, 0 < y j) (hx' : ∀ l, 0 < x' l) (hy1' : 0 < y1') (hytail : ∀ l, 0 < ytail l) :
    let γ : Fin (m + 2) → ℝ := fun j => θ_hat + θ j
    let y' : Fin (m + 2) → ℝ := Fin.cons y1' ytail
    let C : Fin (m + 1) → ℝ := fun l =>
      if hl : l.1 < m then
        y l.castSucc * x' l * (y l.succ + x' ⟨l.1 + 1, by omega⟩) / (y l.castSucc + x' l)
      else
        y (Fin.last (m + 1)) * y (Fin.last m).castSucc * x' (Fin.last m) /
          (y (Fin.last m).castSucc + x' (Fin.last m))
    let xhat : Fin (m + 1) → ℝ := fun l => C l / ytail l
    LakerDensity (m + 2) θ y xhat *
      PkerDensity (m + 1) (fun i => γ i.castSucc) xhat x' *
      ((Real.Gamma (γ (Fin.last (m + 1))))⁻¹ *
        ((y 0 + x' 0) / y1') ^ (γ (Fin.last (m + 1))) *
        Real.exp (-(y 0 + x' 0) / y1')) =
    PkerDensity (m + 2) γ y y' * LakerDensity (m + 2) θ y' x' := by
  intro γ y' C xhat
  have hC_pos : ∀ l : Fin (m + 1), 0 < C l := by
    intro l; dsimp only [C]; split_ifs
    · exact div_pos (mul_pos (mul_pos (hy _) (hx' _)) (add_pos (hy _) (hx' _))) (add_pos (hy _) (hx' _))
    · exact div_pos (mul_pos (mul_pos (hy _) (hy _)) (hx' _)) (add_pos (hy _) (hx' _))
  have hxhat_pos : ∀ l : Fin (m + 1), 0 < xhat l := fun l => div_pos (hC_pos l) (hytail l)
  have hy'_pos : ∀ j : Fin (m + 2), 0 < y' j := by
    intro j; refine Fin.cases ?_ (fun l => ?_) j
    · simpa [y', Fin.cons_zero] using hy1'
    · simpa [y', Fin.cons_succ] using hytail l
  -- 1. Check exponent identity
  have hexp_eq :
      (-(∑ l : Fin (m + 1), (xhat l / y l.castSucc + y l.succ / xhat l))) +
      (∑ i : Fin m, (- x' i.succ / xhat i.castSucc)) +
      (∑ j : Fin (m + 1), (- xhat j / x' j)) +
      (-(y 0 + x' 0) / y1') =
      (∑ i : Fin (m + 1), (- y' i.succ / y i.castSucc)) +
      (∑ j : Fin (m + 2), (- y j / y' j)) +
      (-(∑ l : Fin (m + 1), (x' l / y' l.castSucc + y' l.succ / x' l))) := by
    have hA : ∀ l : Fin (m + 1),
        xhat l / y l.castSucc + xhat l / x' l =
        if hl : l.1 < m then (y l.succ + x' ⟨l.1 + 1, by omega⟩) / ytail l
        else y (Fin.last (m + 1)) / ytail (Fin.last m) := by
      intro l
      dsimp only [xhat, C]
      split_ifs with hl
      · have h1 : y l.castSucc ≠ 0 := (hy _).ne'
        have h2 : x' l ≠ 0 := (hx' _).ne'
        have h3 : y l.castSucc + x' l ≠ 0 := (add_pos (hy _) (hx' _)).ne'
        have h4 : ytail l ≠ 0 := (hytail l).ne'
        field_simp
        ring
      · have hl_eq : l = Fin.last m := Fin.ext (by dsimp [Fin.last]; omega)
        subst hl_eq
        have h1 : y (Fin.last m).castSucc ≠ 0 := (hy _).ne'
        have h2 : x' (Fin.last m) ≠ 0 := (hx' _).ne'
        have h3 : y (Fin.last m).castSucc + x' (Fin.last m) ≠ 0 := (add_pos (hy _) (hx' _)).ne'
        have h4 : ytail (Fin.last m) ≠ 0 := (hytail _).ne'
        field_simp
        ring
    have hB : ∀ l : Fin (m + 1),
        (if hl : l.1 < m then (y l.succ + x' ⟨l.1 + 1, by omega⟩) / xhat l
         else y (Fin.last (m + 1)) / xhat (Fin.last m)) =
        ytail l / y l.castSucc + ytail l / x' l := by
      intro l
      by_cases hl : l.1 < m
      · rw [dif_pos hl]
        dsimp only [xhat, C]
        rw [dif_pos hl]
        have h1 : y l.castSucc ≠ 0 := (hy _).ne'
        have h2 : x' l ≠ 0 := (hx' _).ne'
        have h3 : y l.castSucc + x' l ≠ 0 := (add_pos (hy _) (hx' _)).ne'
        have h4 : y l.succ + x' ⟨l.1 + 1, by omega⟩ ≠ 0 := (add_pos (hy _) (hx' _)).ne'
        have h5 : ytail l ≠ 0 := (hytail l).ne'
        field_simp
        ring
      · rw [dif_neg hl]
        have hl_eq : l = Fin.last m := Fin.ext (by dsimp [Fin.last]; omega)
        subst hl_eq
        dsimp only [xhat, C]
        rw [dif_neg (show ¬ (Fin.last m).1 < m by simp)]
        have h1 : y (Fin.last (m + 1)) ≠ 0 := (hy _).ne'
        have h2 : y (Fin.last m).castSucc ≠ 0 := (hy _).ne'
        have h3 : x' (Fin.last m) ≠ 0 := (hx' _).ne'
        have h4 : y (Fin.last m).castSucc + x' (Fin.last m) ≠ 0 := (add_pos (hy _) (hx' _)).ne'
        have h5 : ytail (Fin.last m) ≠ 0 := (hytail _).ne'
        field_simp
        ring
    have hsumA :
        (y 0 + x' 0) / y1' + ∑ l : Fin (m + 1), (xhat l / y l.castSucc + xhat l / x' l) =
        (∑ j : Fin (m + 2), y j / y' j) + (∑ l : Fin (m + 1), x' l / y' l.castSucc) := by
      simp_rw [hA]
      rw [Fin.sum_univ_castSucc]
      have hlast : (if hl : (Fin.last m).1 < m then
          (y (Fin.last m).succ + x' ⟨(Fin.last m).1 + 1, by omega⟩) / ytail (Fin.last m)
          else y (Fin.last (m + 1)) / ytail (Fin.last m)) =
          y (Fin.last (m + 1)) / ytail (Fin.last m) := by
        rw [dif_neg (show ¬ (Fin.last m).1 < m by simp)]
      rw [hlast]
      have hinit : ∑ i : Fin m,
          (if hl : (i.castSucc : Fin (m + 1)).1 < m then
            (y i.castSucc.succ + x' ⟨(i.castSucc : Fin (m + 1)).1 + 1, by omega⟩) / ytail i.castSucc
           else y (Fin.last (m + 1)) / ytail (Fin.last m)) =
          (∑ i : Fin m, y i.castSucc.succ / ytail i.castSucc) +
          (∑ i : Fin m, x' i.succ / ytail i.castSucc) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [dif_pos (show (i.castSucc : Fin (m + 1)).1 < m from i.isLt), add_div]
        rfl
      rw [hinit]
      have hR1 : ∑ j : Fin (m + 2), y j / y' j =
          y 0 / y1' + (∑ i : Fin m, y i.castSucc.succ / ytail i.castSucc) +
          y (Fin.last (m + 1)) / ytail (Fin.last m) := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
        simp only [y', Fin.cons_zero, Fin.cons_succ]
        rw [Fin.succ_last]
        ring
      have hR2 : ∑ l : Fin (m + 1), x' l / y' l.castSucc =
          x' 0 / y1' + ∑ i : Fin m, x' i.succ / ytail i.castSucc := by
        rw [Fin.sum_univ_succ]
        have h0eq : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
        simp only [h0eq, y', Fin.cons_zero, Fin.succ_castSucc, Fin.cons_succ]
        rfl
      rw [hR1, hR2, add_div]
      ring
    have hsumB :
        (∑ l : Fin (m + 1), y l.succ / xhat l) + (∑ i : Fin m, x' i.succ / xhat i.castSucc) =
        ∑ l : Fin (m + 1), (ytail l / y l.castSucc + ytail l / x' l) := by
      simp_rw [← hB]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      rw [dif_neg (show ¬ (Fin.last m).1 < m by simp)]
      have hinit : ∑ i : Fin m,
          (if hl : (i.castSucc : Fin (m + 1)).1 < m then
            (y i.castSucc.succ + x' ⟨(i.castSucc : Fin (m + 1)).1 + 1, by omega⟩) / xhat i.castSucc
           else y (Fin.last (m + 1)) / xhat (Fin.last m)) =
          (∑ i : Fin m, y i.castSucc.succ / xhat i.castSucc) +
          (∑ i : Fin m, x' i.succ / xhat i.castSucc) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [dif_pos (show (i.castSucc : Fin (m + 1)).1 < m from i.isLt), add_div]
        rfl
      rw [hinit]
      have hlast_eq : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext (by simp)
      rw [hlast_eq]
      ring
    simp only [neg_div, Finset.sum_neg_distrib, Finset.sum_add_distrib]
    have hy'succ : ∀ l : Fin (m + 1), y' l.succ = ytail l := fun l => by simp [y']
    simp_rw [hy'succ]
    rw [Finset.sum_add_distrib] at hsumA hsumB
    linarith
  -- 2. Check power identity
  have hpow_eq :
      (∏ l : Fin (m + 1), (xhat l / y l.castSucc) ^ (θ (Fin.last (m + 1)) - θ l.castSucc)) *
      (∏ j : Fin (m + 1), (xhat j / x' j) ^ (γ j.castSucc)) *
      ((y 0 + x' 0) / y1') ^ (γ (Fin.last (m + 1))) =
      (∏ j : Fin (m + 2), (y j / y' j) ^ (γ j)) *
      (∏ l : Fin (m + 1), (x' l / y' l.castSucc) ^ (θ (Fin.last (m + 1)) - θ l.castSucc)) := by
    have hL1 : ∏ l : Fin (m + 1), (xhat l / y l.castSucc) ^ (θ (Fin.last (m + 1)) - θ l.castSucc) *
        (xhat l / x' l) ^ (γ l.castSucc) =
        (∏ l : Fin (m + 1), (C l) ^ (γ (Fin.last (m + 1)))) *
        (∏ l : Fin (m + 1), (ytail l) ^ (- γ (Fin.last (m + 1)))) *
        (∏ l : Fin (m + 1), (y l.castSucc) ^ (-(θ (Fin.last (m + 1)) - θ l.castSucc))) *
        (∏ l : Fin (m + 1), (x' l) ^ (- γ l.castSucc)) := by
      simp only [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      have hexp : θ (Fin.last (m + 1)) - θ l.castSucc + γ l.castSucc = γ (Fin.last (m + 1)) := by
        dsimp only [γ]; ring
      rw [Real.div_rpow (hxhat_pos l).le (hy _).le, Real.div_rpow (hxhat_pos l).le (hx' l).le]
      rw [div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg (hy _).le, ← Real.rpow_neg (hx' l).le]
      have hxh : (xhat l) ^ (θ (Fin.last (m + 1)) - θ l.castSucc) * (xhat l) ^ (γ l.castSucc) =
          (C l) ^ (γ (Fin.last (m + 1))) * (ytail l) ^ (- γ (Fin.last (m + 1))) := by
        rw [← Real.rpow_add (hxhat_pos l), hexp]
        dsimp only [xhat]
        rw [Real.div_rpow (hC_pos l).le (hytail l).le, div_eq_mul_inv, ← Real.rpow_neg (hytail l).le]
      calc (xhat l) ^ (θ (Fin.last (m + 1)) - θ l.castSucc) * (y l.castSucc) ^ (-(θ (Fin.last (m + 1)) - θ l.castSucc)) *
            ((xhat l) ^ (γ l.castSucc) * (x' l) ^ (-γ l.castSucc))
          = ((xhat l) ^ (θ (Fin.last (m + 1)) - θ l.castSucc) * (xhat l) ^ (γ l.castSucc)) *
            (y l.castSucc) ^ (-(θ (Fin.last (m + 1)) - θ l.castSucc)) * (x' l) ^ (-γ l.castSucc) := by ring
        _ = (C l) ^ (γ (Fin.last (m + 1))) * (ytail l) ^ (-γ (Fin.last (m + 1))) *
            (y l.castSucc) ^ (-(θ (Fin.last (m + 1)) - θ l.castSucc)) * (x' l) ^ (-γ l.castSucc) := by rw [hxh]
    rw [← Finset.prod_mul_distrib, hL1]
    have finset_prod_rpow : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ) (p : ℝ),
        (∀ i ∈ s, 0 ≤ f i) → (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
      intro ι s f p hf
      classical
      induction s using Finset.induction_on with
      | empty => simp [Real.one_rpow]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (hf a (Finset.mem_insert_self a s))
            (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
          ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
    have hC_rpow : (∏ l : Fin (m + 1), C l) ^ (γ (Fin.last (m + 1))) =
        ∏ l : Fin (m + 1), (C l) ^ (γ (Fin.last (m + 1))) :=
      finset_prod_rpow (Finset.univ : Finset (Fin (m + 1))) C (γ (Fin.last (m + 1))) (fun l _ => (hC_pos l).le)
    have hyx_rpow : (∏ l : Fin (m + 1), y l.castSucc * x' l) ^ (γ (Fin.last (m + 1))) =
        ∏ l : Fin (m + 1), (y l.castSucc * x' l) ^ (γ (Fin.last (m + 1))) :=
      finset_prod_rpow (Finset.univ : Finset (Fin (m + 1))) (fun l => y l.castSucc * x' l)
        (γ (Fin.last (m + 1))) (fun l _ => mul_nonneg (hy _).le (hx' l).le)
    have htel := prod_C_telescope m y x' hy hx'
    have htel_pow : (y 0 + x' 0) ^ (γ (Fin.last (m + 1))) * (∏ l : Fin (m + 1), (C l) ^ (γ (Fin.last (m + 1)))) =
        (y (Fin.last (m + 1))) ^ (γ (Fin.last (m + 1))) *
        (∏ l : Fin (m + 1), (y l.castSucc) ^ (γ (Fin.last (m + 1))) * (x' l) ^ (γ (Fin.last (m + 1)))) := by
      rw [← hC_rpow]
      rw [← Real.mul_rpow (add_pos (hy 0) (hx' 0)).le (Finset.prod_nonneg fun l _ => (hC_pos l).le)]
      rw [htel]
      rw [Real.mul_rpow (hy _).le (Finset.prod_nonneg fun l _ => mul_nonneg (hy _).le (hx' l).le)]
      congr 1
      rw [hyx_rpow]
      refine Finset.prod_congr rfl fun l _ => Real.mul_rpow (hy _).le (hx' l).le
    have h_y'prod : (y1') ^ (- γ (Fin.last (m + 1))) * (∏ l : Fin (m + 1), (ytail l) ^ (- γ (Fin.last (m + 1)))) =
        ∏ j : Fin (m + 2), (y' j) ^ (- γ (Fin.last (m + 1))) := by
      symm
      rw [Fin.prod_univ_succ]
      simp [y']
    have hRHS_expand :
        (∏ j : Fin (m + 2), (y j / y' j) ^ (γ j)) *
        (∏ l : Fin (m + 1), (x' l / y' l.castSucc) ^ (θ (Fin.last (m + 1)) - θ l.castSucc)) =
        (y (Fin.last (m + 1))) ^ (γ (Fin.last (m + 1))) *
        (∏ j : Fin (m + 2), (y' j) ^ (- γ (Fin.last (m + 1)))) *
        (∏ l : Fin (m + 1), (y l.castSucc) ^ (γ l.castSucc) * (x' l) ^ (θ (Fin.last (m + 1)) - θ l.castSucc)) := by
      rw [Fin.prod_univ_castSucc (f := fun j : Fin (m + 2) => (y j / y' j) ^ (γ j))]
      rw [Fin.prod_univ_castSucc (f := fun j : Fin (m + 2) => (y' j) ^ (- γ (Fin.last (m + 1))))]
      rw [Real.div_rpow (hy _).le (hy'_pos _).le, div_eq_mul_inv, ← Real.rpow_neg (hy'_pos _).le]
      have hmid :
          (∏ l : Fin (m + 1), (y l.castSucc / y' l.castSucc) ^ (γ l.castSucc)) *
          (∏ l : Fin (m + 1), (x' l / y' l.castSucc) ^ (θ (Fin.last (m + 1)) - θ l.castSucc)) =
          (∏ l : Fin (m + 1), (y' l.castSucc) ^ (- γ (Fin.last (m + 1)))) *
          (∏ l : Fin (m + 1), (y l.castSucc) ^ (γ l.castSucc) * (x' l) ^ (θ (Fin.last (m + 1)) - θ l.castSucc)) := by
        simp only [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun l _ => ?_
        rw [Real.div_rpow (hy _).le (hy'_pos _).le, Real.div_rpow (hx' l).le (hy'_pos _).le]
        rw [div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg (hy'_pos _).le, ← Real.rpow_neg (hy'_pos _).le]
        have hexp : -γ l.castSucc + -(θ (Fin.last (m + 1)) - θ l.castSucc) = -γ (Fin.last (m + 1)) := by
          dsimp only [γ]; ring
        calc (y l.castSucc) ^ (γ l.castSucc) * (y' l.castSucc) ^ (-γ l.castSucc) *
              ((x' l) ^ (θ (Fin.last (m + 1)) - θ l.castSucc) * (y' l.castSucc) ^ (-(θ (Fin.last (m + 1)) - θ l.castSucc)))
            = ((y' l.castSucc) ^ (-γ l.castSucc) * (y' l.castSucc) ^ (-(θ (Fin.last (m + 1)) - θ l.castSucc))) *
              ((y l.castSucc) ^ (γ l.castSucc) * (x' l) ^ (θ (Fin.last (m + 1)) - θ l.castSucc)) := by ring
          _ = (y' l.castSucc) ^ (-γ (Fin.last (m + 1))) *
              ((y l.castSucc) ^ (γ l.castSucc) * (x' l) ^ (θ (Fin.last (m + 1)) - θ l.castSucc)) := by
              rw [← Real.rpow_add (hy'_pos _), hexp]
      calc (∏ l : Fin (m + 1), (y l.castSucc / y' l.castSucc) ^ (γ l.castSucc)) *
            ((y (Fin.last (m + 1))) ^ (γ (Fin.last (m + 1))) * (y' (Fin.last (m + 1))) ^ (-γ (Fin.last (m + 1)))) *
            (∏ l : Fin (m + 1), (x' l / y' l.castSucc) ^ (θ (Fin.last (m + 1)) - θ l.castSucc))
          = (y (Fin.last (m + 1))) ^ (γ (Fin.last (m + 1))) * (y' (Fin.last (m + 1))) ^ (-γ (Fin.last (m + 1))) *
            ((∏ l : Fin (m + 1), (y l.castSucc / y' l.castSucc) ^ (γ l.castSucc)) *
             (∏ l : Fin (m + 1), (x' l / y' l.castSucc) ^ (θ (Fin.last (m + 1)) - θ l.castSucc))) := by ring
        _ = (y (Fin.last (m + 1))) ^ (γ (Fin.last (m + 1))) *
            ((∏ l : Fin (m + 1), (y' l.castSucc) ^ (-γ (Fin.last (m + 1)))) *
              (y' (Fin.last (m + 1))) ^ (-γ (Fin.last (m + 1)))) *
            (∏ l : Fin (m + 1), (y l.castSucc) ^ (γ l.castSucc) * (x' l) ^ (θ (Fin.last (m + 1)) - θ l.castSucc)) := by
            rw [hmid]; ring
    rw [hRHS_expand, Real.div_rpow (add_pos (hy 0) (hx' 0)).le hy1'.le, div_eq_mul_inv,
      ← Real.rpow_neg hy1'.le]
    have hcombine :
        (∏ l : Fin (m + 1), (y l.castSucc) ^ (γ (Fin.last (m + 1))) * (x' l) ^ (γ (Fin.last (m + 1)))) *
        (∏ l : Fin (m + 1), (y l.castSucc) ^ (-(θ (Fin.last (m + 1)) - θ l.castSucc))) *
        (∏ l : Fin (m + 1), (x' l) ^ (- γ l.castSucc)) =
        ∏ l : Fin (m + 1), (y l.castSucc) ^ (γ l.castSucc) * (x' l) ^ (θ (Fin.last (m + 1)) - θ l.castSucc) := by
      simp only [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      have he1 : γ (Fin.last (m + 1)) + -(θ (Fin.last (m + 1)) - θ l.castSucc) = γ l.castSucc := by
        dsimp only [γ]; ring
      have he2 : γ (Fin.last (m + 1)) + -γ l.castSucc = θ (Fin.last (m + 1)) - θ l.castSucc := by
        dsimp only [γ]; ring
      calc (y l.castSucc) ^ (γ (Fin.last (m + 1))) * (x' l) ^ (γ (Fin.last (m + 1))) *
            (y l.castSucc) ^ (-(θ (Fin.last (m + 1)) - θ l.castSucc)) * (x' l) ^ (-γ l.castSucc)
          = ((y l.castSucc) ^ (γ (Fin.last (m + 1))) * (y l.castSucc) ^ (-(θ (Fin.last (m + 1)) - θ l.castSucc))) *
            ((x' l) ^ (γ (Fin.last (m + 1))) * (x' l) ^ (-γ l.castSucc)) := by ring
        _ = (y l.castSucc) ^ (γ l.castSucc) * (x' l) ^ (θ (Fin.last (m + 1)) - θ l.castSucc) := by
            rw [← Real.rpow_add (hy _), ← Real.rpow_add (hx' l), he1, he2]
    calc (∏ l : Fin (m + 1), (C l) ^ (γ (Fin.last (m + 1)))) *
          (∏ l : Fin (m + 1), (ytail l) ^ (-γ (Fin.last (m + 1)))) *
          (∏ l : Fin (m + 1), (y l.castSucc) ^ (-(θ (Fin.last (m + 1)) - θ l.castSucc))) *
          (∏ l : Fin (m + 1), (x' l) ^ (-γ l.castSucc)) *
          ((y 0 + x' 0) ^ (γ (Fin.last (m + 1))) * y1' ^ (-γ (Fin.last (m + 1))))
        = ((y 0 + x' 0) ^ (γ (Fin.last (m + 1))) * (∏ l : Fin (m + 1), (C l) ^ (γ (Fin.last (m + 1))))) *
          (y1' ^ (-γ (Fin.last (m + 1))) * (∏ l : Fin (m + 1), (ytail l) ^ (-γ (Fin.last (m + 1))))) *
          (∏ l : Fin (m + 1), (y l.castSucc) ^ (-(θ (Fin.last (m + 1)) - θ l.castSucc))) *
          (∏ l : Fin (m + 1), (x' l) ^ (-γ l.castSucc)) := by ring
      _ = (y (Fin.last (m + 1))) ^ (γ (Fin.last (m + 1))) *
          (∏ j : Fin (m + 2), (y' j) ^ (-γ (Fin.last (m + 1)))) *
          ((∏ l : Fin (m + 1), (y l.castSucc) ^ (γ (Fin.last (m + 1))) * (x' l) ^ (γ (Fin.last (m + 1)))) *
           (∏ l : Fin (m + 1), (y l.castSucc) ^ (-(θ (Fin.last (m + 1)) - θ l.castSucc))) *
           (∏ l : Fin (m + 1), (x' l) ^ (-γ l.castSucc))) := by
          rw [htel_pow, h_y'prod]; ring
      _ = _ := by rw [hcombine]
  -- 3. Combine Gamma, power, and exponential factors
  unfold LakerDensity PkerDensity
  simp only [Nat.succ_pos', ↓reduceDIte]
  have hP1 : ∏ j : Fin (m + 1), (Real.Gamma (γ j.castSucc))⁻¹ * (xhat j / x' j) ^ (γ j.castSucc) * Real.exp (-xhat j / x' j) =
      (∏ j : Fin (m + 1), (Real.Gamma (γ j.castSucc))⁻¹) *
      (∏ j : Fin (m + 1), (xhat j / x' j) ^ (γ j.castSucc)) *
      Real.exp (∑ j : Fin (m + 1), (-xhat j / x' j)) := by
    simp only [Finset.prod_mul_distrib, Real.exp_sum]
  have hP2 : ∏ j : Fin (m + 2), (Real.Gamma (γ j))⁻¹ * (y j / y' j) ^ (γ j) * Real.exp (-y j / y' j) =
      (∏ j : Fin (m + 2), (Real.Gamma (γ j))⁻¹) *
      (∏ j : Fin (m + 2), (y j / y' j) ^ (γ j)) *
      Real.exp (∑ j : Fin (m + 2), (-y j / y' j)) := by
    simp only [Finset.prod_mul_distrib, Real.exp_sum]
  have hE1 : ∏ i : Fin (m + 1 - 1), Real.exp (-x' ⟨i.1 + 1, by omega⟩ / xhat ⟨i.1, by omega⟩) =
      Real.exp (∑ i : Fin m, (-x' i.succ / xhat i.castSucc)) := by
    rw [Real.exp_sum]; rfl
  have hE2 : ∏ i : Fin (m + 2 - 1), Real.exp (-y' ⟨i.1 + 1, by omega⟩ / y ⟨i.1, by omega⟩) =
      Real.exp (∑ i : Fin (m + 1), (-y' i.succ / y i.castSucc)) := by
    rw [Real.exp_sum]; rfl
  rw [hP1, hP2, hE1, hE2]
  have hGamma : (∏ j : Fin (m + 1), (Real.Gamma (γ j.castSucc))⁻¹) * (Real.Gamma (γ (Fin.last (m + 1))))⁻¹ =
      ∏ j : Fin (m + 2), (Real.Gamma (γ j))⁻¹ :=
    (Fin.prod_univ_castSucc (fun j : Fin (m + 2) => (Real.Gamma (γ j))⁻¹)).symm
  have hExpAll :
      Real.exp (-(∑ l : Fin (m + 1), (xhat l / y l.castSucc + y l.succ / xhat l))) *
      Real.exp (∑ i : Fin m, (-x' i.succ / xhat i.castSucc)) *
      Real.exp (∑ j : Fin (m + 1), (-xhat j / x' j)) *
      Real.exp (-(y 0 + x' 0) / y1') =
      Real.exp (∑ i : Fin (m + 1), (-y' i.succ / y i.castSucc)) *
      Real.exp (∑ j : Fin (m + 2), (-y j / y' j)) *
      Real.exp (-(∑ l : Fin (m + 1), (x' l / y' l.castSucc + y' l.succ / x' l))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hexp_eq]
  have hL1_eq : (∏ l : Fin (m + 2 - 1), (xhat l / y ⟨l.1, by omega⟩) ^
        (θ ⟨m + 2 - 1, Nat.sub_lt Nat.succ_pos' Nat.one_pos⟩ - θ ⟨l.1, by omega⟩)) =
      ∏ l : Fin (m + 1), (xhat l / y l.castSucc) ^ (θ (Fin.last (m + 1)) - θ l.castSucc) := rfl
  have hL2_eq : Real.exp (-∑ l : Fin (m + 2 - 1), (xhat l / y ⟨l.1, by omega⟩ + y ⟨l.1 + 1, by omega⟩ / xhat l)) =
      Real.exp (-(∑ l : Fin (m + 1), (xhat l / y l.castSucc + y l.succ / xhat l))) := rfl
  have hR1_eq : (∏ l : Fin (m + 2 - 1), (x' l / y' ⟨l.1, by omega⟩) ^
        (θ ⟨m + 2 - 1, Nat.sub_lt Nat.succ_pos' Nat.one_pos⟩ - θ ⟨l.1, by omega⟩)) =
      ∏ l : Fin (m + 1), (x' l / y' l.castSucc) ^ (θ (Fin.last (m + 1)) - θ l.castSucc) := rfl
  have hR2_eq : Real.exp (-∑ l : Fin (m + 2 - 1), (x' l / y' ⟨l.1, by omega⟩ + y' ⟨l.1 + 1, by omega⟩ / x' l)) =
      Real.exp (-(∑ l : Fin (m + 1), (x' l / y' l.castSucc + y' l.succ / x' l))) := rfl
  rw [hL1_eq, hL2_eq, hR1_eq, hR2_eq]
  calc (∏ l : Fin (m + 1), (xhat l / y l.castSucc) ^ (θ (Fin.last (m + 1)) - θ l.castSucc)) *
        Real.exp (-(∑ l : Fin (m + 1), (xhat l / y l.castSucc + y l.succ / xhat l))) *
        (Real.exp (∑ i : Fin m, (-x' i.succ / xhat i.castSucc)) *
          ((∏ j : Fin (m + 1), (Real.Gamma (γ j.castSucc))⁻¹) *
            (∏ j : Fin (m + 1), (xhat j / x' j) ^ (γ j.castSucc)) *
            Real.exp (∑ j : Fin (m + 1), (-xhat j / x' j)))) *
        ((Real.Gamma (γ (Fin.last (m + 1))))⁻¹ *
          ((y 0 + x' 0) / y1') ^ (γ (Fin.last (m + 1))) *
          Real.exp (-(y 0 + x' 0) / y1'))
      = ((∏ j : Fin (m + 1), (Real.Gamma (γ j.castSucc))⁻¹) * (Real.Gamma (γ (Fin.last (m + 1))))⁻¹) *
        ((∏ l : Fin (m + 1), (xhat l / y l.castSucc) ^ (θ (Fin.last (m + 1)) - θ l.castSucc)) *
          (∏ j : Fin (m + 1), (xhat j / x' j) ^ (γ j.castSucc)) *
          ((y 0 + x' 0) / y1') ^ (γ (Fin.last (m + 1)))) *
        (Real.exp (-(∑ l : Fin (m + 1), (xhat l / y l.castSucc + y l.succ / xhat l))) *
          Real.exp (∑ i : Fin m, (-x' i.succ / xhat i.castSucc)) *
          Real.exp (∑ j : Fin (m + 1), (-xhat j / x' j)) *
          Real.exp (-(y 0 + x' 0) / y1')) := by ring
    _ = (∏ j : Fin (m + 2), (Real.Gamma (γ j))⁻¹) *
        ((∏ j : Fin (m + 2), (y j / y' j) ^ (γ j)) *
          (∏ l : Fin (m + 1), (x' l / y' l.castSucc) ^ (θ (Fin.last (m + 1)) - θ l.castSucc))) *
        (Real.exp (∑ i : Fin (m + 1), (-y' i.succ / y i.castSucc)) *
          Real.exp (∑ j : Fin (m + 2), (-y j / y' j)) *
          Real.exp (-(∑ l : Fin (m + 1), (x' l / y' l.castSucc + y' l.succ / x' l)))) := by
          rw [hGamma, hpow_eq, hExpAll]
    _ = _ := by ring

lemma PkerDensity_nonneg {N : ℕ} {γ y y' : Fin N → ℝ}
    (hγ : ∀ j, 0 < γ j) (hy : ∀ j, 0 < y j) (hy' : ∀ j, 0 < y' j) :
    0 ≤ PkerDensity N γ y y' := by
  unfold PkerDensity
  refine mul_nonneg (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)
    (Finset.prod_nonneg fun j _ => ?_)
  have h1 : 0 < Real.Gamma (γ j) := Real.Gamma_pos_of_pos (hγ j)
  have h2 : 0 < y j / y' j := div_pos (hy j) (hy' j)
  positivity

lemma LakerDensity_nonneg {k : ℕ} {θ y : Fin k → ℝ} {x : Fin (k - 1) → ℝ}
    (hy : ∀ j, 0 < y j) (hx : ∀ l, 0 < x l) :
    0 ≤ LakerDensity k θ y x := by
  unfold LakerDensity
  split_ifs
  · refine mul_nonneg (Finset.prod_nonneg fun l _ => ?_) (Real.exp_pos _).le
    have h1 : 0 < x l / y ⟨l.1, by omega⟩ := div_pos (hx l) (hy _)
    positivity
  · exact zero_le_one

theorem prove_claim_6 : claim_6 := by
  intro N hN θ_hat θ hγ_pos n hn y hy
  cases N with
  | zero => omega
  | succ m' =>
    cases m' with
    | zero => omega
    | succ m =>
      letI : SigmaFinite haarPos := sigmaFinite_haarPos
      letI : SigmaFinite (haarProd (m + 2)) := sigmaFinite_haarProd (m + 2)
      letI : SigmaFinite (haarProd (m + 1)) := sigmaFinite_haarProd (m + 1)
      set γ : Fin (m + 2) → ℝ := fun j => θ_hat n + θ j
      have hγp : ∀ j : Fin (m + 2), 0 < γ j := fun j => hγ_pos n hn j
      ext s hs
      have hL_ae : AEMeasurable (fun zN => Measure.map (fun zNm1 => (zNm1, zN)) (Laker (m + 2) θ zN)) (Pker (m + 2) γ y) :=
        (Measure.measurable_of_measurable_coe _ fun t ht => measurable_Laker_eval (m + 2) θ ht).aemeasurable
      have hR_ae : AEMeasurable (fun xhat => Rker (m + 2) γ (xhat, y)) (Laker (m + 2) θ y) :=
        (Measure.measurable_of_measurable_coe _ fun t ht => measurable_Rker_eval (m + 2) γ y ht).aemeasurable
      rw [Measure.bind_apply hs hL_ae, Measure.bind_apply hs hR_ae]
      -- Step 1: Expand LHS as triple integral over (x', y1', ytail)
      have hLHS_step1 :
          ∫⁻ zN, Measure.map (fun zNm1 => (zNm1, zN)) (Laker (m + 2) θ zN) s ∂(Pker (m + 2) γ y) =
          ∫⁻ zN, ∫⁻ x', ENNReal.ofReal (PkerDensity (m + 2) γ y zN * LakerDensity (m + 2) θ zN x') *
            s.indicator (fun _ => (1 : ℝ≥0∞)) (x', zN) ∂(haarProd (m + 1)) ∂(haarProd (m + 2)) := by
        rw [Pker, lintegral_withDensity_eq_lintegral_mul _
          (measurable_PkerDensity (m + 2) γ y).ennreal_ofReal
          (measurable_Laker_eval (m + 2) θ hs)]
        refine lintegral_congr_ae ?_
        filter_upwards [haarProd_pos_ae (m + 2)] with zN hzN
        dsimp only [Pi.mul_apply]
        rw [Measure.map_apply measurable_prodMk_right hs, Laker,
          withDensity_apply _ (hs.preimage measurable_prodMk_right),
          ← lintegral_indicator (hs.preimage measurable_prodMk_right),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr_ae ?_
        filter_upwards [haarProd_pos_ae (m + 1)] with x' hx'
        by_cases hmem : (x', zN) ∈ s
        · have hmem' : x' ∈ (fun zNm1 => (zNm1, zN)) ⁻¹' s := hmem
          simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem', mul_one]
          rw [← ENNReal.ofReal_mul (PkerDensity_nonneg hγp hy hzN)]
        · have hmem' : x' ∉ (fun zNm1 => (zNm1, zN)) ⁻¹' s := hmem
          simp only [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem', mul_zero]
      have hm_LHS_pair : Measurable (fun p : (Fin (m + 2) → ℝ) × (Fin (m + 1) → ℝ) =>
          ENNReal.ofReal (PkerDensity (m + 2) γ y p.1 * LakerDensity (m + 2) θ p.1 p.2) *
          s.indicator (fun _ => (1 : ℝ≥0∞)) (p.2, p.1)) :=
        (ENNReal.measurable_ofReal.comp (((measurable_PkerDensity (m + 2) γ y).comp measurable_fst).mul
          (measurable_LakerDensity_pair (m + 2) θ))).mul
          ((measurable_const.indicator hs).comp (measurable_snd.prodMk measurable_fst))
      have hLHS :
          ∫⁻ zN, Measure.map (fun zNm1 => (zNm1, zN)) (Laker (m + 2) θ zN) s ∂(Pker (m + 2) γ y) =
          ∫⁻ x', ∫⁻ y1', ∫⁻ ytail,
            ENNReal.ofReal (PkerDensity (m + 2) γ y (Fin.cons y1' ytail) *
              LakerDensity (m + 2) θ (Fin.cons y1' ytail) x') *
            s.indicator (fun _ => (1 : ℝ≥0∞)) (x', Fin.cons y1' ytail)
            ∂(haarProd (m + 1)) ∂haarPos ∂(haarProd (m + 1)) := by
        rw [hLHS_step1, lintegral_lintegral_swap hm_LHS_pair.aemeasurable]
        refine lintegral_congr fun x' => ?_
        rw [← (consEquiv_measurePreserving (m + 1)).map_eq]
        have hm_zN : Measurable (fun zN : Fin (m + 2) → ℝ =>
            ENNReal.ofReal (PkerDensity (m + 2) γ y zN * LakerDensity (m + 2) θ zN x') *
            s.indicator (fun _ => (1 : ℝ≥0∞)) (x', zN)) := by
          have hmL : Measurable (fun zN : Fin (m + 2) → ℝ => LakerDensity (m + 2) θ zN x') :=
            (measurable_LakerDensity_pair (m + 2) θ).of_uncurry_right
          exact ((measurable_PkerDensity (m + 2) γ y).mul hmL).ennreal_ofReal.mul
            ((measurable_const.indicator hs).comp measurable_prodMk_left)
        rw [lintegral_map hm_zN (consEquiv (m + 1)).measurable]
        have hm_zN_cons : Measurable (fun p : ℝ × (Fin (m + 1) → ℝ) =>
            ENNReal.ofReal (PkerDensity (m + 2) γ y (Fin.cons p.1 p.2) *
              LakerDensity (m + 2) θ (Fin.cons p.1 p.2) x') *
            s.indicator (fun _ => (1 : ℝ≥0∞)) (x', Fin.cons p.1 p.2)) := by
          have hc := hm_zN.comp (consEquiv (m + 1)).measurable
          simpa [Function.comp_def, consEquiv] using hc
        exact lintegral_prod _ hm_zN_cons.aemeasurable
      -- Step 2: Expand RHS as triple integral over (x', y1', xhat)
      have hRHS_step1 :
          ∫⁻ xhat, Rker (m + 2) γ (xhat, y) s ∂(Laker (m + 2) θ y) =
          ∫⁻ xhat, ∫⁻ x', ∫⁻ y1',
            ENNReal.ofReal (LakerDensity (m + 2) θ y xhat *
              PkerDensity (m + 1) (fun i => γ i.castSucc) xhat x' *
              ((Real.Gamma (γ (Fin.last (m + 1))))⁻¹ *
                ((y 0 + x' 0) / y1') ^ (γ (Fin.last (m + 1))) *
                Real.exp (-(y 0 + x' 0) / y1'))) *
            s.indicator (fun _ => (1 : ℝ≥0∞)) (x', LkerMap (m + 2) xhat y x' y1')
            ∂haarPos ∂(haarProd (m + 1)) ∂(haarProd (m + 1)) := by
        rw [Laker, lintegral_withDensity_eq_lintegral_mul _
          (measurable_LakerDensity (m + 2) θ y).ennreal_ofReal
          (measurable_Rker_eval (m + 2) γ y hs)]
        refine lintegral_congr_ae ?_
        filter_upwards [haarProd_pos_ae (m + 1)] with xhat hxhat
        dsimp only [Pi.mul_apply]
        rw [Rker, dif_pos (by omega : 2 ≤ m + 2)]
        have hae_L : AEMeasurable
            (fun x' => Measure.map (fun y' => (x', y')) (Lker (m + 2) (γ ⟨m + 2 - 1, by omega⟩) xhat y x'))
            (Pker (m + 2 - 1) (fun i => γ ⟨i.1, by omega⟩) xhat) :=
          (Measure.measurable_of_measurable_coe _ fun t ht => measurable_Lker_eval (m + 2) _ xhat y ht).aemeasurable
        rw [Measure.bind_apply hs hae_L, Pker,
          lintegral_withDensity_eq_lintegral_mul _
            (measurable_PkerDensity (m + 2 - 1) _ xhat).ennreal_ofReal
            (measurable_Lker_eval (m + 2) _ xhat y hs),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr_ae ?_
        filter_upwards [haarProd_pos_ae (m + 1)] with x' hx'
        dsimp only [Pi.mul_apply]
        rw [Measure.map_apply measurable_prodMk_left hs, Lker, dif_pos (by omega : 2 ≤ m + 2),
          Measure.map_apply (measurable_LkerMap (m + 2) xhat y x') (hs.preimage measurable_prodMk_left),
          withDensity_apply _ ((hs.preimage measurable_prodMk_left).preimage (measurable_LkerMap (m + 2) xhat y x')),
          ← lintegral_indicator ((hs.preimage measurable_prodMk_left).preimage (measurable_LkerMap (m + 2) xhat y x'))]
        rw [← mul_assoc, ← ENNReal.ofReal_mul (LakerDensity_nonneg hy hxhat),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_iff.mpr haarPos_Ioi_compl] with y1' hy1'
        have hLP_nn : 0 ≤ LakerDensity (m + 2) θ y xhat *
            PkerDensity (m + 1) (fun i => γ i.castSucc) xhat x' :=
          mul_nonneg (LakerDensity_nonneg hy hxhat)
            (PkerDensity_nonneg (fun i => hγp i.castSucc) hxhat hx')
        by_cases hmem : (x', LkerMap (m + 2) xhat y x' y1') ∈ s
        · have hmem' : y1' ∈ LkerMap (m + 2) xhat y x' ⁻¹' ((fun y' => (x', y')) ⁻¹' s) := hmem
          simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem', mul_one]
          exact (ENNReal.ofReal_mul hLP_nn).symm
        · have hmem' : y1' ∉ LkerMap (m + 2) xhat y x' ⁻¹' ((fun y' => (x', y')) ⁻¹' s) := hmem
          simp only [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem', mul_zero]
      -- Step 3: Swap integrals on RHS to (x', y1', xhat) and apply haarProd_map_div!
      have hm_RHS_3 : Measurable (fun q : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) × ℝ =>
          ENNReal.ofReal (LakerDensity (m + 2) θ y q.1.1 *
            PkerDensity (m + 1) (fun i => γ i.castSucc) q.1.1 q.1.2 *
            ((Real.Gamma (γ (Fin.last (m + 1))))⁻¹ *
              ((y 0 + q.1.2 0) / q.2) ^ (γ (Fin.last (m + 1))) *
              Real.exp (-(y 0 + q.1.2 0) / q.2))) *
          s.indicator (fun _ => (1 : ℝ≥0∞)) (q.1.2, LkerMap (m + 2) q.1.1 y q.1.2 q.2)) := by
        have hm_tail : Measurable (fun q : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) × ℝ =>
            (Real.Gamma (γ (Fin.last (m + 1))))⁻¹ *
              ((y 0 + q.1.2 0) / q.2) ^ (γ (Fin.last (m + 1))) *
              Real.exp (-(y 0 + q.1.2 0) / q.2)) := by
          have hs0 : Measurable (fun q : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) × ℝ => y 0 + q.1.2 0) :=
            measurable_const.add ((measurable_pi_apply (0 : Fin (m + 1))).comp (measurable_snd.comp measurable_fst))
          exact (measurable_const.mul ((hs0.div measurable_snd).pow_const (γ (Fin.last (m + 1))))).mul
            ((hs0.neg.div measurable_snd).exp)
        have hm_L : Measurable (fun q : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) × ℝ =>
            LakerDensity (m + 2) θ y q.1.1) :=
          (measurable_LakerDensity (m + 2) θ y).comp (measurable_fst.comp measurable_fst)
        have hm_P : Measurable (fun q : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) × ℝ =>
            PkerDensity (m + 1) (fun i => γ i.castSucc) q.1.1 q.1.2) :=
          (measurable_PkerDensity_pair (m + 1) (fun i => γ i.castSucc)).comp measurable_fst
        have hm1 : Measurable (fun q : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) × ℝ =>
            LakerDensity (m + 2) θ y q.1.1 *
            PkerDensity (m + 1) (fun i => γ i.castSucc) q.1.1 q.1.2 *
            ((Real.Gamma (γ (Fin.last (m + 1))))⁻¹ *
              ((y 0 + q.1.2 0) / q.2) ^ (γ (Fin.last (m + 1))) *
              Real.exp (-(y 0 + q.1.2 0) / q.2))) :=
          (hm_L.mul hm_P).mul hm_tail
        exact (ENNReal.measurable_ofReal.comp hm1).mul
          ((measurable_const.indicator hs).comp ((measurable_snd.comp measurable_fst).prodMk (measurable_LkerMap_all (m + 2) y)))
      rw [hLHS, hRHS_step1]
      conv_rhs => rw [lintegral_lintegral_swap hm_RHS_3.lintegral_prod_right'.aemeasurable]
      refine lintegral_congr_ae ?_
      filter_upwards [haarProd_pos_ae (m + 1)] with x' hx'
      have hm_in_swap : Measurable (fun p : (Fin (m + 1) → ℝ) × ℝ =>
          ENNReal.ofReal (LakerDensity (m + 2) θ y p.1 *
            PkerDensity (m + 1) (fun i => γ i.castSucc) p.1 x' *
            ((Real.Gamma (γ (Fin.last (m + 1))))⁻¹ *
              ((y 0 + x' 0) / p.2) ^ (γ (Fin.last (m + 1))) *
              Real.exp (-(y 0 + x' 0) / p.2))) *
          s.indicator (fun _ => (1 : ℝ≥0∞)) (x', LkerMap (m + 2) p.1 y x' p.2)) := by
        have hmL : Measurable (fun p : (Fin (m + 1) → ℝ) × ℝ => LakerDensity (m + 2) θ y p.1) :=
          (measurable_LakerDensity (m + 2) θ y).comp measurable_fst
        have hmP0 : Measurable (fun xhat : Fin (m + 1) → ℝ => PkerDensity (m + 1) (fun i => γ i.castSucc) xhat x') :=
          (measurable_PkerDensity_pair (m + 1) (fun i => γ i.castSucc)).of_uncurry_right
        have hmP : Measurable (fun p : (Fin (m + 1) → ℝ) × ℝ => PkerDensity (m + 1) (fun i => γ i.castSucc) p.1 x') :=
          hmP0.comp measurable_fst
        have hmTail : Measurable (fun p : (Fin (m + 1) → ℝ) × ℝ =>
            (Real.Gamma (γ (Fin.last (m + 1))))⁻¹ *
              ((y 0 + x' 0) / p.2) ^ (γ (Fin.last (m + 1))) *
              Real.exp (-(y 0 + x' 0) / p.2)) :=
          (measurable_const.mul ((measurable_const.div measurable_snd).pow_const (γ (Fin.last (m + 1))))).mul
            ((measurable_const.div measurable_snd).exp)
        have hmMap : Measurable (fun p : (Fin (m + 1) → ℝ) × ℝ => LkerMap (m + 2) p.1 y x' p.2) := by
          have h1 : Measurable (fun p : (Fin (m + 1) → ℝ) × ℝ => ((p.1, x'), p.2)) :=
            (measurable_fst.prodMk measurable_const).prodMk measurable_snd
          exact (measurable_LkerMap_all (m + 2) y).comp h1
        exact ((hmL.mul hmP).mul hmTail).ennreal_ofReal.mul
          ((measurable_const.indicator hs).comp (measurable_const.prodMk hmMap))
      conv_rhs => rw [lintegral_lintegral_swap hm_in_swap.aemeasurable]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_iff.mpr haarPos_Ioi_compl] with y1' hy1'
      have hy1'0 : 0 < y1' := by simpa using hy1'
      let C : Fin (m + 1) → ℝ := fun l =>
        if hl : l.1 < m then
          y l.castSucc * x' l * (y l.succ + x' ⟨l.1 + 1, by omega⟩) / (y l.castSucc + x' l)
        else
          y (Fin.last (m + 1)) * y (Fin.last m).castSucc * x' (Fin.last m) /
            (y (Fin.last m).castSucc + x' (Fin.last m))
      have hC_pos : ∀ l : Fin (m + 1), 0 < C l := by
        intro l; dsimp only [C]; split_ifs
        · exact div_pos (mul_pos (mul_pos (hy _) (hx' _)) (add_pos (hy _) (hx' _))) (add_pos (hy _) (hx' _))
        · exact div_pos (mul_pos (mul_pos (hy _) (hy _)) (hx' _)) (add_pos (hy _) (hx' _))
      have hdiv_meas : Measurable (fun ytail : Fin (m + 1) → ℝ => fun l => C l / ytail l) :=
        measurable_pi_iff.mpr fun l => measurable_const.div (measurable_pi_apply l)
      have hm_xhat : Measurable (fun xhat : Fin (m + 1) → ℝ =>
          ENNReal.ofReal (LakerDensity (m + 2) θ y xhat *
            PkerDensity (m + 1) (fun i => γ i.castSucc) xhat x' *
            ((Real.Gamma (γ (Fin.last (m + 1))))⁻¹ *
              ((y 0 + x' 0) / y1') ^ (γ (Fin.last (m + 1))) *
              Real.exp (-(y 0 + x' 0) / y1'))) *
          s.indicator (fun _ => (1 : ℝ≥0∞)) (x', LkerMap (m + 2) xhat y x' y1')) := by
        have hmP : Measurable (fun xhat : Fin (m + 1) → ℝ => PkerDensity (m + 1) (fun i => γ i.castSucc) xhat x') :=
          (measurable_PkerDensity_pair (m + 1) (fun i => γ i.castSucc)).of_uncurry_right
        have hmMap : Measurable (fun xhat : Fin (m + 1) → ℝ => LkerMap (m + 2) xhat y x' y1') := by
          have h1 : Measurable (fun xhat : Fin (m + 1) → ℝ => ((xhat, x'), y1')) :=
            (measurable_prodMk_right).prodMk measurable_const
          exact (measurable_LkerMap_all (m + 2) y).comp h1
        exact (((measurable_LakerDensity (m + 2) θ y).mul hmP).mul measurable_const).ennreal_ofReal.mul
          ((measurable_const.indicator hs).comp (measurable_const.prodMk hmMap))
      conv_rhs => rw [← haarProd_map_div C hC_pos]
      rw [lintegral_map hm_xhat hdiv_meas]
      refine lintegral_congr_ae ?_
      filter_upwards [haarProd_pos_ae (m + 1)] with ytail hytail
      have hL := LkerMap_two_row_eq m y x' y1' ytail hy hx' hytail
      have hD := two_row_density_eq m (θ_hat n) θ y x' y1' ytail hy hx' hy1'0 hytail
      exact congrArg₂ (· * ·) (congrArg ENNReal.ofReal hD.symm)
        (congrArg (s.indicator fun _ => (1 : ℝ≥0∞)) (Prod.ext rfl hL.symm))


abbrev TriRow (N : ℕ) : Type := (k : Fin N) → Fin (k.1 + 1) → ℝ

def triRowOneEquiv : (Fin 1 → ℝ) ≃ᵐ TriRow 1 where
  toFun y := fun k j => y ⟨j.1, by have := k.isLt; have := j.isLt; omega⟩
  invFun z := z 0
  left_inv y := by
    funext j
    congr 1
  right_inv z := by
    funext k j
    have hk : k = 0 := Fin.ext (by omega)
    subst hk
    congr 1
  measurable_toFun :=
    measurable_pi_iff.mpr fun k =>
      measurable_pi_iff.mpr fun j =>
        measurable_pi_apply (⟨j.1, by have := k.isLt; have := j.isLt; omega⟩ : Fin 1)
  measurable_invFun := measurable_pi_apply (0 : Fin 1)

def triInit {N : ℕ} (z : TriRow (N + 1)) : TriRow N := fun k => z k.castSucc

def triBot {N : ℕ} (z : TriRow (N + 1)) : Fin (N + 1) → ℝ := z (Fin.last N)

def triJoin {N : ℕ} (z' : TriRow N) (y : Fin (N + 1) → ℝ) : TriRow (N + 1) :=
  fun k => if hk : k.1 < N then z' ⟨k.1, hk⟩ else fun j => y ⟨j.1, by have := k.isLt; have := j.isLt; omega⟩

lemma triInit_triJoin {N : ℕ} (z' : TriRow N) (y : Fin (N + 1) → ℝ) :
    triInit (triJoin z' y) = z' := by
  funext k j
  simp only [triInit, triJoin, Fin.coe_castSucc, k.isLt, ↓reduceDIte]

lemma triBot_triJoin {N : ℕ} (z' : TriRow N) (y : Fin (N + 1) → ℝ) :
    triBot (triJoin z' y) = y := by
  funext j
  simp only [triBot, triJoin, Fin.val_last, lt_self_iff_false, ↓reduceDIte]

lemma triBot_triRowOneEquiv (y : Fin 1 → ℝ) :
    triBot (triRowOneEquiv y) = y := by
  funext j
  simp only [triBot, triRowOneEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]

lemma measurable_triInit (N : ℕ) : Measurable (triInit (N := N)) :=
  measurable_pi_iff.mpr fun k => measurable_pi_apply k.castSucc

lemma measurable_triBot (N : ℕ) : Measurable (triBot (N := N)) :=
  measurable_pi_apply (Fin.last N)

lemma measurable_triJoin_pair (N : ℕ) :
    Measurable (fun p : TriRow N × (Fin (N + 1) → ℝ) => triJoin p.1 p.2) := by
  refine measurable_pi_iff.mpr fun k => ?_
  unfold triJoin
  by_cases hk : k.1 < N
  · simp only [hk, ↓reduceDIte]
    exact (measurable_pi_apply (⟨k.1, hk⟩ : Fin N)).comp measurable_fst
  · simp only [hk, ↓reduceDIte]
    refine measurable_pi_iff.mpr fun j => ?_
    exact (measurable_pi_apply (⟨j.1, by have := k.isLt; have := j.isLt; omega⟩ : Fin (N + 1))).comp measurable_snd

noncomputable def Kker : (N : ℕ) → (Fin N → ℝ) → (Fin N → ℝ) → Measure (TriRow N)
  | 0, _, _ => 0
  | 1, _, y => Measure.dirac (triRowOneEquiv y)
  | m + 2, θ, y =>
    (Laker (m + 2) θ y).bind fun x =>
      Measure.map (fun z' => triJoin z' y) (Kker (m + 1) (fun i => θ i.castSucc) x)

noncomputable def Piker : (N : ℕ) → (Fin N → ℝ) → TriRow N → Measure (TriRow N)
  | 0, _, _ => 0
  | 1, γ, z => Measure.map triRowOneEquiv (Pker 1 γ (z 0))
  | m + 2, γ, z =>
    (Piker (m + 1) (fun i => γ i.castSucc) (triInit z)).bind fun z' =>
      Measure.map (fun y' => triJoin z' y')
        (Lker (m + 2) (γ (Fin.last (m + 1))) (triBot (triInit z)) (triBot z) (triBot z'))

noncomputable def wfunc (N : ℕ) (θ : Fin N → ℝ) (y : Fin N → ℝ) : ℝ :=
  (Kker N θ y Set.univ).toReal

noncomputable def Pbarker (N : ℕ) (θ γ : Fin N → ℝ) (y : Fin N → ℝ) : Measure (Fin N → ℝ) :=
  (Pker N γ y).withDensity (fun y' => ENNReal.ofReal (wfunc N θ y' / wfunc N θ y))

noncomputable def Kbarker (N : ℕ) (θ : Fin N → ℝ) (y : Fin N → ℝ) : Measure (TriRow N) :=
  ENNReal.ofReal (wfunc N θ y)⁻¹ • Kker N θ y

/-- Proposition 3.4 (itpr1): unnormalized intertwining P^N K^N = K^N Pi^N. -/
def claim_2 : Prop :=
  ∀ (N : ℕ), 1 ≤ N →
    ∀ (θ_hat : ℕ → ℝ) (θ : Fin N → ℝ),
      (∀ n, 1 ≤ n → ∀ j : Fin N, 0 < θ_hat n + θ j) →
      ∀ (n : ℕ), 1 ≤ n →
        ∀ (y : Fin N → ℝ), (∀ j : Fin N, 0 < y j) →
          (Pker N (fun j => θ_hat n + θ j) y).bind (Kker N θ) =
          (Kker N θ y).bind (Piker N (fun j => θ_hat n + θ j))

/-- Corollary 3.6 (itpr2): normalized intertwining Pbar^N Kbar^N = Kbar^N Pi^N. -/
def claim_3 : Prop :=
  ∀ (N : ℕ), 1 ≤ N →
    ∀ (θ_hat : ℕ → ℝ) (θ : Fin N → ℝ),
      (∀ n, 1 ≤ n → ∀ j : Fin N, 0 < θ_hat n + θ j) →
      ∀ (n : ℕ), 1 ≤ n →
        ∀ (y : Fin N → ℝ), (∀ j : Fin N, 0 < y j) →
          (Pbarker N θ (fun j => θ_hat n + θ j) y).bind (Kbarker N θ) =
          (Kbarker N θ y).bind (Piker N (fun j => θ_hat n + θ j))

lemma measurable_curry_left {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : α × β → γ} (hf : Measurable f) (a : α) : Measurable (fun b => f (a, b)) :=
  hf.comp measurable_prodMk_left

lemma measurable_curry_right {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : α × β → γ} (hf : Measurable f) (b : β) : Measurable (fun a => f (a, b)) :=
  hf.comp measurable_prodMk_right

lemma measurable_comp_eq {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : β → γ} {g : α → β} {h : α → γ}
    (hf : Measurable f) (hg : Measurable g) (heq : ∀ x, f (g x) = h x) : Measurable h := by
  have hEq : h = f ∘ g := funext fun x => (heq x).symm
  rw [hEq]
  exact hf.comp hg

lemma measurableSet_not_all_pos (k : ℕ) :
    MeasurableSet {x : Fin k → ℝ | ¬ ∀ j, 0 < x j} := by
  have h : {x : Fin k → ℝ | ¬ ∀ j, 0 < x j} = (⋂ j : Fin k, {x : Fin k → ℝ | 0 < x j})ᶜ := by
    ext x; simp
  rw [h]
  exact (MeasurableSet.iInter fun j => measurableSet_lt measurable_const (measurable_pi_apply j)).compl

lemma measurable_PkerDensity_comp {β : Type*} [MeasurableSpace β] (N : ℕ) (γ : Fin N → ℝ)
    {f g : β → Fin N → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => PkerDensity N γ (f x) (g x)) := by
  unfold PkerDensity
  have h1 : Measurable (fun x : β =>
      ∏ i : Fin (N - 1), Real.exp (-g x ⟨i.1 + 1, by omega⟩ / f x ⟨i.1, by omega⟩)) :=
    Finset.measurable_prod Finset.univ fun i _ =>
      (((measurable_pi_apply (⟨i.1 + 1, by omega⟩ : Fin N)).comp hg).neg.div
        ((measurable_pi_apply (⟨i.1, by omega⟩ : Fin N)).comp hf)).exp
  have h2 : Measurable (fun x : β =>
      ∏ j : Fin N, (Real.Gamma (γ j))⁻¹ * (f x j / g x j) ^ γ j * Real.exp (-f x j / g x j)) :=
    Finset.measurable_prod Finset.univ fun j _ => by
      have hpow : Measurable (fun x : β => (f x j / g x j) ^ γ j) :=
        (((measurable_pi_apply j).comp hf).div ((measurable_pi_apply j).comp hg)).pow_const (γ j)
      have hexp : Measurable (fun x : β => Real.exp (-f x j / g x j)) :=
        (((measurable_pi_apply j).comp hf).neg.div ((measurable_pi_apply j).comp hg)).exp
      exact (measurable_const.mul hpow).mul hexp
  exact h1.mul h2

lemma measurable_LkerMap_all4 (k : ℕ) :
    Measurable (fun q : ((Fin (k - 1) → ℝ) × (Fin k → ℝ) × (Fin (k - 1) → ℝ)) × ℝ =>
      LkerMap k q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  refine measurable_pi_iff.mpr fun j => ?_
  unfold LkerMap
  by_cases hj0 : j.1 = 0
  · simp only [hj0, ↓reduceDIte]; exact measurable_snd
  · simp only [hj0, ↓reduceDIte]
    have hx : Measurable (fun q : ((Fin (k - 1) → ℝ) × (Fin k → ℝ) × (Fin (k - 1) → ℝ)) × ℝ => q.1.1) :=
      measurable_fst.comp measurable_fst
    have hy : Measurable (fun q : ((Fin (k - 1) → ℝ) × (Fin k → ℝ) × (Fin (k - 1) → ℝ)) × ℝ => q.1.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_fst)
    have hx' : Measurable (fun q : ((Fin (k - 1) → ℝ) × (Fin k → ℝ) × (Fin (k - 1) → ℝ)) × ℝ => q.1.2.2) :=
      measurable_snd.comp (measurable_snd.comp measurable_fst)
    by_cases hjk : j.1 + 1 < k
    · simp only [hjk, ↓reduceDIte]
      have ha : Measurable (fun q : ((Fin (k - 1) → ℝ) × (Fin k → ℝ) × (Fin (k - 1) → ℝ)) × ℝ =>
          q.1.2.1 ⟨j.1 - 1, by omega⟩ * q.1.2.2 ⟨j.1 - 1, by omega⟩ / q.1.1 ⟨j.1 - 1, by omega⟩) :=
        (((measurable_pi_apply (⟨j.1 - 1, by omega⟩ : Fin k)).comp hy).mul
          ((measurable_pi_apply (⟨j.1 - 1, by omega⟩ : Fin (k - 1))).comp hx')).div
          ((measurable_pi_apply (⟨j.1 - 1, by omega⟩ : Fin (k - 1))).comp hx)
      have hb : Measurable (fun q : ((Fin (k - 1) → ℝ) × (Fin k → ℝ) × (Fin (k - 1) → ℝ)) × ℝ =>
          (q.1.2.1 j + q.1.2.2 ⟨j.1, by omega⟩) /
            (q.1.2.1 ⟨j.1 - 1, by omega⟩ + q.1.2.2 ⟨j.1 - 1, by omega⟩)) :=
        (((measurable_pi_apply j).comp hy).add
          ((measurable_pi_apply (⟨j.1, by omega⟩ : Fin (k - 1))).comp hx')).div
          (((measurable_pi_apply (⟨j.1 - 1, by omega⟩ : Fin k)).comp hy).add
            ((measurable_pi_apply (⟨j.1 - 1, by omega⟩ : Fin (k - 1))).comp hx'))
      exact ha.mul hb
    · simp only [hjk, ↓reduceDIte]
      have hnum : Measurable (fun q : ((Fin (k - 1) → ℝ) × (Fin k → ℝ) × (Fin (k - 1) → ℝ)) × ℝ =>
          q.1.2.1 j * q.1.2.1 ⟨j.1 - 1, by omega⟩ * q.1.2.2 ⟨j.1 - 1, by omega⟩) :=
        (((measurable_pi_apply j).comp hy).mul
          ((measurable_pi_apply (⟨j.1 - 1, by omega⟩ : Fin k)).comp hy)).mul
          ((measurable_pi_apply (⟨j.1 - 1, by omega⟩ : Fin (k - 1))).comp hx')
      have hden : Measurable (fun q : ((Fin (k - 1) → ℝ) × (Fin k → ℝ) × (Fin (k - 1) → ℝ)) × ℝ =>
          q.1.1 ⟨j.1 - 1, by omega⟩ *
            (q.1.2.1 ⟨j.1 - 1, by omega⟩ + q.1.2.2 ⟨j.1 - 1, by omega⟩)) :=
        ((measurable_pi_apply (⟨j.1 - 1, by omega⟩ : Fin (k - 1))).comp hx).mul
          (((measurable_pi_apply (⟨j.1 - 1, by omega⟩ : Fin k)).comp hy).add
            ((measurable_pi_apply (⟨j.1 - 1, by omega⟩ : Fin (k - 1))).comp hx'))
      exact hnum.div hden

lemma measurable_lintegral_Lker (k : ℕ) (γ_k : ℝ) :
    ∀ {α : Type} [MeasurableSpace α] {f : α × (Fin k → ℝ) → ℝ≥0∞},
      Measurable f →
      Measurable (fun p : α × ((Fin (k - 1) → ℝ) × (Fin k → ℝ) × (Fin (k - 1) → ℝ)) =>
        ∫⁻ y', f (p.1, y') ∂(Lker k γ_k p.2.1 p.2.2.1 p.2.2.2)) := by
  intro α _ f hf
  by_cases hk : 2 ≤ k
  · have heq : ∀ p : α × ((Fin (k - 1) → ℝ) × (Fin k → ℝ) × (Fin (k - 1) → ℝ)),
        ∫⁻ y', f (p.1, y') ∂(Lker k γ_k p.2.1 p.2.2.1 p.2.2.2) =
        ∫⁻ y1', ENNReal.ofReal ((Real.Gamma γ_k)⁻¹ *
            ((p.2.2.1 ⟨0, by omega⟩ + p.2.2.2 ⟨0, by omega⟩) / y1') ^ γ_k *
            Real.exp (-(p.2.2.1 ⟨0, by omega⟩ + p.2.2.2 ⟨0, by omega⟩) / y1')) *
          f (p.1, LkerMap k p.2.1 p.2.2.1 p.2.2.2 y1') ∂haarPos := by
      intro p
      rw [Lker, dif_pos hk]
      have hf1 : Measurable (fun y' : Fin k → ℝ => f (p.1, y')) := measurable_curry_left hf p.1
      rw [lintegral_map hf1 (measurable_LkerMap k p.2.1 p.2.2.1 p.2.2.2)]
      have hdens_m : Measurable (fun y1' : ℝ =>
          ENNReal.ofReal ((Real.Gamma γ_k)⁻¹ *
            ((p.2.2.1 ⟨0, by omega⟩ + p.2.2.2 ⟨0, by omega⟩) / y1') ^ γ_k *
            Real.exp (-(p.2.2.1 ⟨0, by omega⟩ + p.2.2.2 ⟨0, by omega⟩) / y1'))) :=
        ((measurable_const.mul ((measurable_const.div measurable_id).pow_const γ_k)).mul
          ((measurable_const.div measurable_id).exp)).ennreal_ofReal
      have hf2 : Measurable (fun y1' : ℝ => f (p.1, LkerMap k p.2.1 p.2.2.1 p.2.2.2 y1')) :=
        hf1.comp (measurable_LkerMap k p.2.1 p.2.2.1 p.2.2.2)
      rw [lintegral_withDensity_eq_lintegral_mul _ hdens_m hf2]
      refine lintegral_congr fun y1' => ?_
      dsimp only [Pi.mul_apply]
    simp_rw [heq]
    letI : SigmaFinite haarPos := sigmaFinite_haarPos
    have hs0 : Measurable (fun q : (α × ((Fin (k - 1) → ℝ) × (Fin k → ℝ) × (Fin (k - 1) → ℝ))) × ℝ =>
        q.1.2.2.1 ⟨0, by omega⟩ + q.1.2.2.2 ⟨0, by omega⟩) :=
      ((measurable_pi_apply (⟨0, by omega⟩ : Fin k)).comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))).add
        ((measurable_pi_apply (⟨0, by omega⟩ : Fin (k - 1))).comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))
    have hdens_all : Measurable (fun q : (α × ((Fin (k - 1) → ℝ) × (Fin k → ℝ) × (Fin (k - 1) → ℝ))) × ℝ =>
        ENNReal.ofReal ((Real.Gamma γ_k)⁻¹ * ((q.1.2.2.1 ⟨0, by omega⟩ + q.1.2.2.2 ⟨0, by omega⟩) / q.2) ^ γ_k *
          Real.exp (-(q.1.2.2.1 ⟨0, by omega⟩ + q.1.2.2.2 ⟨0, by omega⟩) / q.2))) :=
      ((measurable_const.mul ((hs0.div measurable_snd).pow_const γ_k)).mul
        ((hs0.neg.div measurable_snd).exp)).ennreal_ofReal
    have hmap_all : Measurable (fun q : (α × ((Fin (k - 1) → ℝ) × (Fin k → ℝ) × (Fin (k - 1) → ℝ))) × ℝ =>
        LkerMap k q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) :=
      (measurable_LkerMap_all4 k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hf_all : Measurable (fun q : (α × ((Fin (k - 1) → ℝ) × (Fin k → ℝ) × (Fin (k - 1) → ℝ))) × ℝ =>
        f (q.1.1, LkerMap k q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)) :=
      hf.comp ((measurable_fst.comp measurable_fst).prodMk hmap_all)
    exact (hdens_all.mul hf_all).lintegral_prod_right'
  · simp [Lker, hk]

lemma measurable_Lker (k : ℕ) (γ_k : ℝ) :
    Measurable (fun p : (Fin (k - 1) → ℝ) × (Fin k → ℝ) × (Fin (k - 1) → ℝ) => Lker k γ_k p.1 p.2.1 p.2.2) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hf : Measurable (fun q : Unit × (Fin k → ℝ) => s.indicator (fun _ => (1 : ℝ≥0∞)) q.2) :=
    (measurable_const.indicator hs).comp measurable_snd
  have hm := measurable_curry_left (measurable_lintegral_Lker k γ_k hf) ()
  have heq : (fun p : (Fin (k - 1) → ℝ) × (Fin k → ℝ) × (Fin (k - 1) → ℝ) => Lker k γ_k p.1 p.2.1 p.2.2 s) =
      fun p => ∫⁻ y', s.indicator (fun _ => (1 : ℝ≥0∞)) y' ∂(Lker k γ_k p.1 p.2.1 p.2.2) := by
    funext p
    rw [lintegral_indicator hs, lintegral_one, Measure.restrict_apply_univ]
  rw [heq]
  exact hm

lemma measurable_lintegral_Kker :
    ∀ (N : ℕ) (θ : Fin N → ℝ) {α : Type} [MeasurableSpace α] {f : α × TriRow N → ℝ≥0∞},
      Measurable f →
      Measurable (fun p : α × (Fin N → ℝ) => ∫⁻ z, f (p.1, z) ∂(Kker N θ p.2))
  | 0, _, _, _, _, _ => by simp [Kker]
  | 1, θ, α, _, f, hf => by
    have heq : (fun p : α × (Fin 1 → ℝ) => ∫⁻ z, f (p.1, z) ∂(Kker 1 θ p.2)) =
        fun p => f (p.1, triRowOneEquiv p.2) := by
      funext p
      rw [Kker, lintegral_dirac' _ (measurable_curry_left hf p.1)]
    rw [heq]
    exact hf.comp (measurable_fst.prodMk (triRowOneEquiv.measurable.comp measurable_snd))
  | m + 2, θ, α, _, f, hf => by
    let θ' : Fin (m + 1) → ℝ := fun i => θ i.castSucc
    have hK_m : Measurable (Kker (m + 1) θ') := by
      refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
      have hf0 : Measurable (fun q : Unit × TriRow (m + 1) => s.indicator (fun _ => (1 : ℝ≥0∞)) q.2) :=
        (measurable_const.indicator hs).comp measurable_snd
      have hm := measurable_curry_left (measurable_lintegral_Kker (m + 1) θ' hf0) ()
      have heq : (fun x : Fin (m + 1) → ℝ => Kker (m + 1) θ' x s) =
          fun x => ∫⁻ z, s.indicator (fun _ => (1 : ℝ≥0∞)) z ∂(Kker (m + 1) θ' x) := by
        funext x
        rw [lintegral_indicator hs, lintegral_one, Measure.restrict_apply_univ]
      rw [heq]
      exact hm
    have heq : ∀ p : α × (Fin (m + 2) → ℝ),
        ∫⁻ z, f (p.1, z) ∂(Kker (m + 2) θ p.2) =
        ∫⁻ x, ENNReal.ofReal (LakerDensity (m + 2) θ p.2 x) *
          (∫⁻ z', f (p.1, triJoin z' p.2) ∂(Kker (m + 1) θ' x)) ∂(haarProd (m + 1)) := by
      intro p
      have hjoin_m : Measurable (fun z' : TriRow (m + 1) => triJoin z' p.2) :=
        measurable_curry_right (measurable_triJoin_pair (m + 1)) p.2
      have hmap_K_m : Measurable (fun x : Fin (m + 2 - 1) → ℝ =>
          Measure.map (fun z' => triJoin z' p.2) (Kker (m + 1) (fun i => θ i.castSucc) x)) :=
        (Measure.measurable_map _ hjoin_m).comp hK_m
      have hf1 : Measurable (fun z : TriRow (m + 2) => f (p.1, z)) := measurable_curry_left hf p.1
      rw [Kker, Measure.lintegral_bind hmap_K_m.aemeasurable hf1.aemeasurable]
      have hinner_m : Measurable (fun x : Fin (m + 1) → ℝ =>
          ∫⁻ z, f (p.1, z) ∂(Measure.map (fun z' => triJoin z' p.2) (Kker (m + 1) θ' x))) := by
        have h1 : (fun x : Fin (m + 1) → ℝ =>
            ∫⁻ z, f (p.1, z) ∂(Measure.map (fun z' => triJoin z' p.2) (Kker (m + 1) θ' x))) =
            fun x => ∫⁻ z', f (p.1, triJoin z' p.2) ∂(Kker (m + 1) θ' x) := by
          funext x; exact lintegral_map hf1 hjoin_m
        rw [h1]
        have hg : Measurable (fun q : Unit × TriRow (m + 1) => f (p.1, triJoin q.2 p.2)) :=
          hf1.comp (hjoin_m.comp measurable_snd)
        exact measurable_curry_left (measurable_lintegral_Kker (m + 1) θ' hg) ()
      rw [Laker, lintegral_withDensity_eq_lintegral_mul _ (measurable_LakerDensity (m + 2) θ p.2).ennreal_ofReal hinner_m]
      refine lintegral_congr fun x => ?_
      dsimp only [Pi.mul_apply]
      rw [lintegral_map hf1 hjoin_m]
    simp_rw [heq]
    letI : SigmaFinite (haarProd (m + 1)) := sigmaFinite_haarProd (m + 1)
    have hg : Measurable (fun q : (α × (Fin (m + 2) → ℝ)) × TriRow (m + 1) =>
        f (q.1.1, triJoin q.2 q.1.2)) :=
      hf.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_triJoin_pair (m + 1)).comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
    have hinner_all := measurable_lintegral_Kker (m + 1) θ' hg
    have hL_all : Measurable (fun q : (α × (Fin (m + 2) → ℝ)) × (Fin (m + 1) → ℝ) =>
        ENNReal.ofReal (LakerDensity (m + 2) θ q.1.2 q.2)) :=
      ((measurable_LakerDensity_pair (m + 2) θ).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal
    exact (hL_all.mul hinner_all).lintegral_prod_right'

lemma measurable_Kker (N : ℕ) (θ : Fin N → ℝ) : Measurable (Kker N θ) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hf : Measurable (fun q : Unit × TriRow N => s.indicator (fun _ => (1 : ℝ≥0∞)) q.2) :=
    (measurable_const.indicator hs).comp measurable_snd
  have hm := measurable_curry_left (measurable_lintegral_Kker N θ hf) ()
  have heq : (fun y : Fin N → ℝ => Kker N θ y s) =
      fun y => ∫⁻ z, s.indicator (fun _ => (1 : ℝ≥0∞)) z ∂(Kker N θ y) := by
    funext y
    rw [lintegral_indicator hs, lintegral_one, Measure.restrict_apply_univ]
  rw [heq]
  exact hm

lemma measurable_Pker (N : ℕ) (γ : Fin N → ℝ) : Measurable (Pker N γ) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  letI : SigmaFinite (haarProd N) := sigmaFinite_haarProd N
  have heq : (fun y : Fin N → ℝ => Pker N γ y s) =
      fun y => ∫⁻ y', ENNReal.ofReal (PkerDensity N γ y y') * s.indicator (fun _ => (1 : ℝ≥0∞)) y' ∂(haarProd N) := by
    funext y
    rw [Pker, withDensity_apply _ hs, ← lintegral_indicator hs]
    refine lintegral_congr fun y' => ?_
    by_cases h : y' ∈ s <;> simp [Set.indicator, h]
  rw [heq]
  have hall : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
      ENNReal.ofReal (PkerDensity N γ p.1 p.2) * s.indicator (fun _ => (1 : ℝ≥0∞)) p.2) :=
    (measurable_PkerDensity_pair N γ).ennreal_ofReal.mul ((measurable_const.indicator hs).comp measurable_snd)
  exact hall.lintegral_prod_right'

lemma measurable_lintegral_Piker :
    ∀ (N : ℕ) (γ : Fin N → ℝ) {α : Type} [MeasurableSpace α] {f : α × TriRow N → ℝ≥0∞},
      Measurable f →
      Measurable (fun p : α × TriRow N => ∫⁻ z', f (p.1, z') ∂(Piker N γ p.2))
  | 0, _, _, _, _, _ => by simp [Piker]
  | 1, γ, α, _, f, hf => by
    letI : SigmaFinite (haarProd 1) := sigmaFinite_haarProd 1
    have heq : ∀ p : α × TriRow 1,
        ∫⁻ z', f (p.1, z') ∂(Piker 1 γ p.2) =
        ∫⁻ y', ENNReal.ofReal (PkerDensity 1 γ (p.2 0) y') * f (p.1, triRowOneEquiv y') ∂(haarProd 1) := by
      intro p
      have hf1 : Measurable (fun z' : TriRow 1 => f (p.1, z')) := measurable_curry_left hf p.1
      have hf2 : Measurable (fun y' : Fin 1 → ℝ => f (p.1, triRowOneEquiv y')) :=
        hf1.comp triRowOneEquiv.measurable
      rw [Piker, lintegral_map hf1 triRowOneEquiv.measurable, Pker,
        lintegral_withDensity_eq_lintegral_mul _ (measurable_PkerDensity 1 γ (p.2 0)).ennreal_ofReal hf2]
      refine lintegral_congr fun y' => ?_
      dsimp only [Pi.mul_apply]
    simp_rw [heq]
    have hP : Measurable (fun q : (α × TriRow 1) × (Fin 1 → ℝ) =>
        ENNReal.ofReal (PkerDensity 1 γ (q.1.2 0) q.2)) :=
      (measurable_PkerDensity_comp 1 γ
        ((measurable_pi_apply (0 : Fin 1)).comp (measurable_snd.comp measurable_fst))
        measurable_snd).ennreal_ofReal
    have hf_all : Measurable (fun q : (α × TriRow 1) × (Fin 1 → ℝ) => f (q.1.1, triRowOneEquiv q.2)) :=
      hf.comp ((measurable_fst.comp measurable_fst).prodMk (triRowOneEquiv.measurable.comp measurable_snd))
    exact (hP.mul hf_all).lintegral_prod_right'
  | m + 2, γ, α, _, f, hf => by
    let γ' : Fin (m + 1) → ℝ := fun i => γ i.castSucc
    have heq : ∀ p : α × TriRow (m + 2),
        ∫⁻ z', f (p.1, z') ∂(Piker (m + 2) γ p.2) =
        ∫⁻ z', ∫⁻ y', f (p.1, triJoin z' y') ∂(Lker (m + 2) (γ (Fin.last (m + 1))) (triBot (triInit p.2)) (triBot p.2) (triBot z'))
          ∂(Piker (m + 1) γ' (triInit p.2)) := by
      intro p
      have hf1 : Measurable (fun z' : TriRow (m + 2) => f (p.1, z')) := measurable_curry_left hf p.1
      have hmapL : Measurable (fun z' : TriRow (m + 1) =>
          Measure.map (fun y' => triJoin z' y')
            (Lker (m + 2) (γ (Fin.last (m + 1))) (triBot (triInit p.2)) (triBot p.2) (triBot z'))) := by
        refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
        have hg : Measurable (fun q : TriRow (m + 1) × (Fin (m + 2) → ℝ) =>
            s.indicator (fun _ => (1 : ℝ≥0∞)) (triJoin q.1 q.2)) :=
          (measurable_const.indicator hs).comp (measurable_triJoin_pair (m + 1))
        have hmL := measurable_lintegral_Lker (m + 2) (γ (Fin.last (m + 1))) hg
        have hcomp : Measurable (fun z' : TriRow (m + 1) =>
            ∫⁻ y', s.indicator (fun _ => (1 : ℝ≥0∞)) (triJoin z' y')
              ∂(Lker (m + 2) (γ (Fin.last (m + 1))) (triBot (triInit p.2)) (triBot p.2) (triBot z'))) :=
          measurable_comp_eq hmL
            (measurable_id.prodMk (measurable_const.prodMk (measurable_const.prodMk (measurable_triBot m))))
            (fun _ => rfl)
        have h1 : (fun z' : TriRow (m + 1) =>
            Measure.map (fun y' => triJoin z' y')
              (Lker (m + 2) (γ (Fin.last (m + 1))) (triBot (triInit p.2)) (triBot p.2) (triBot z')) s) =
            fun z' => ∫⁻ y', s.indicator (fun _ => (1 : ℝ≥0∞)) (triJoin z' y')
              ∂(Lker (m + 2) (γ (Fin.last (m + 1))) (triBot (triInit p.2)) (triBot p.2) (triBot z')) := by
          funext z'
          have hjm : Measurable (fun y' : Fin (m + 2) → ℝ => triJoin z' y') :=
            measurable_curry_left (measurable_triJoin_pair (m + 1)) z'
          rw [Measure.map_apply hjm hs]
          have h2 : ∫⁻ y', s.indicator (fun _ => (1 : ℝ≥0∞)) (triJoin z' y')
                ∂(Lker (m + 2) (γ (Fin.last (m + 1))) (triBot (triInit p.2)) (triBot p.2) (triBot z')) =
              ∫⁻ y', ((fun y' => triJoin z' y') ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) y'
                ∂(Lker (m + 2) (γ (Fin.last (m + 1))) (triBot (triInit p.2)) (triBot p.2) (triBot z')) := by
            refine lintegral_congr fun y' => ?_
            by_cases hmem : triJoin z' y' ∈ s
            · have hmem' : y' ∈ (fun y' => triJoin z' y') ⁻¹' s := hmem
              simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
            · have hmem' : y' ∉ (fun y' => triJoin z' y') ⁻¹' s := hmem
              simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
          rw [h2, lintegral_indicator (hs.preimage hjm), lintegral_one, Measure.restrict_apply_univ]
        rw [h1]
        exact hcomp
      rw [Piker, Measure.lintegral_bind hmapL.aemeasurable hf1.aemeasurable]
      refine lintegral_congr fun z' => ?_
      exact lintegral_map hf1 (measurable_curry_left (measurable_triJoin_pair (m + 1)) z')
    simp_rw [heq]
    have hg1 : Measurable (fun q : ((α × TriRow (m + 2)) × TriRow (m + 1)) × (Fin (m + 2) → ℝ) =>
        f (q.1.1.1, triJoin q.1.2 q.2)) :=
      hf.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_triJoin_pair (m + 1)).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have hL_all := measurable_lintegral_Lker (m + 2) (γ (Fin.last (m + 1))) hg1
    have harg : Measurable (fun q : (α × TriRow (m + 2)) × TriRow (m + 1) =>
        (q, (triBot (triInit q.1.2), triBot q.1.2, triBot q.2))) :=
      measurable_id.prodMk
        (((measurable_triBot m).comp ((measurable_triInit (m + 1)).comp (measurable_snd.comp measurable_fst))).prodMk
          (((measurable_triBot (m + 1)).comp (measurable_snd.comp measurable_fst)).prodMk
            ((measurable_triBot m).comp measurable_snd)))
    have hinner : Measurable (fun q : (α × TriRow (m + 2)) × TriRow (m + 1) =>
        ∫⁻ y', f (q.1.1, triJoin q.2 y')
          ∂(Lker (m + 2) (γ (Fin.last (m + 1))) (triBot (triInit q.1.2)) (triBot q.1.2) (triBot q.2))) :=
      measurable_comp_eq hL_all harg (fun _ => rfl)
    have houter := measurable_lintegral_Piker (m + 1) γ' hinner
    exact measurable_comp_eq houter
      (measurable_id.prodMk ((measurable_triInit (m + 1)).comp measurable_snd))
      (fun _ => rfl)

lemma measurable_Piker (N : ℕ) (γ : Fin N → ℝ) : Measurable (Piker N γ) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hf : Measurable (fun q : Unit × TriRow N => s.indicator (fun _ => (1 : ℝ≥0∞)) q.2) :=
    (measurable_const.indicator hs).comp measurable_snd
  have hm := measurable_curry_left (measurable_lintegral_Piker N γ hf) ()
  have heq : (fun z : TriRow N => Piker N γ z s) =
      fun z => ∫⁻ z', s.indicator (fun _ => (1 : ℝ≥0∞)) z' ∂(Piker N γ z) := by
    funext z
    rw [lintegral_indicator hs, lintegral_one, Measure.restrict_apply_univ]
  rw [heq]
  exact hm

lemma haarPos_map_mul {a : ℝ} (ha : 0 < a) :
    Measure.map (fun t : ℝ => a * t) haarPos = haarPos := by
  rw [haarPos, Measure.map_map (measurable_const_mul a) Real.continuous_exp.measurable]
  have hcomp : (fun t : ℝ => a * t) ∘ Real.exp = Real.exp ∘ (fun u : ℝ => u + Real.log a) := by
    funext u
    simp only [Function.comp_apply, Real.exp_add, Real.exp_log ha]
    ring
  have hmp : Measure.map (fun u : ℝ => u + Real.log a) (volume : Measure ℝ) = volume :=
    (measurePreserving_add_right (volume : Measure ℝ) (Real.log a)).map_eq
  rw [hcomp, ← Measure.map_map Real.continuous_exp.measurable (measurable_add_const (Real.log a)), hmp]

lemma lintegral_rpow_exp_haarPos {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    ∫⁻ x, ENNReal.ofReal (x ^ r * Real.exp (-x / a)) ∂haarPos =
      ENNReal.ofReal (Real.Gamma r * a ^ r) := by
  have h1 : ∫⁻ x, ENNReal.ofReal (x ^ r * Real.exp (-x)) ∂haarPos = ENNReal.ofReal (Real.Gamma r) := by
    have hm : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ r * Real.exp (-x))) :=
      ((measurable_id.pow_const r).mul measurable_id.neg.exp).ennreal_ofReal
    rw [lintegral_haarPos hm]
    have hgm := lintegral_gammaMeasure_one hr (f := fun _ => (1 : ℝ≥0∞)) measurable_const
    haveI : IsProbabilityMeasure (gammaMeasure r 1) := isProbabilityMeasure_gammaMeasure hr zero_lt_one
    simp only [lintegral_const, one_mul, measure_univ, mul_one] at hgm
    have hcongr : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal x⁻¹ * ENNReal.ofReal (x ^ r * Real.exp (-x)) =
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ (r - 1) * Real.exp (-x)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx0 : 0 < x := hx
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hx0.le)]
      congr 1
      rw [Real.rpow_sub hx0, Real.rpow_one, div_eq_mul_inv]
      ring
    rw [hcongr]
    have hGpos : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr
    have hmul : ENNReal.ofReal (Real.Gamma r) * 1 =
        ENNReal.ofReal (Real.Gamma r) *
          (ENNReal.ofReal (Real.Gamma r)⁻¹ * ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ (r - 1) * Real.exp (-x))) :=
      congrArg (ENNReal.ofReal (Real.Gamma r) * ·) hgm
    rw [mul_one, ← mul_assoc, ← ENNReal.ofReal_mul hGpos.le, mul_inv_cancel₀ hGpos.ne',
      ENNReal.ofReal_one, one_mul] at hmul
    exact hmul.symm
  have hm_a : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ r * Real.exp (-x / a))) :=
    ((measurable_id.pow_const r).mul (measurable_id.neg.div measurable_const).exp).ennreal_ofReal
  conv_lhs => rw [← haarPos_map_mul ha]
  rw [lintegral_map hm_a (measurable_const_mul a)]
  have hcongr : ∀ᵐ u ∂haarPos,
      ENNReal.ofReal ((a * u) ^ r * Real.exp (-(a * u) / a)) =
      ENNReal.ofReal (a ^ r) * ENNReal.ofReal (u ^ r * Real.exp (-u)) := by
    filter_upwards [ae_iff.mpr haarPos_Ioi_compl] with u hu
    have hu0 : 0 < u := by simpa using hu
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le r)]
    congr 1
    rw [Real.mul_rpow ha.le hu0.le]
    have hexp : -(a * u) / a = -u := by field_simp [ha.ne']
    rw [hexp]; ring
  rw [lintegral_congr_ae hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le r), mul_comm (a ^ r)]

lemma lintegral_invGamma_haarPos {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∫⁻ x, ENNReal.ofReal ((Real.Gamma r)⁻¹ * (c / x) ^ r * Real.exp (-c / x)) ∂haarPos = 1 := by
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal ((Real.Gamma r)⁻¹ * (c / x) ^ r * Real.exp (-c / x))) :=
    ((measurable_const.mul ((measurable_const.div measurable_id).pow_const r)).mul
      ((measurable_const.div measurable_id).exp)).ennreal_ofReal
  conv_lhs => rw [← haarPos_map_div c hc]
  rw [lintegral_map hm (by fun_prop : Measurable fun x : ℝ => c / x)]
  have hcongr : ∀ᵐ u ∂haarPos,
      ENNReal.ofReal ((Real.Gamma r)⁻¹ * (c / (c / u)) ^ r * Real.exp (-c / (c / u))) =
      ENNReal.ofReal (Real.Gamma r)⁻¹ * ENNReal.ofReal (u ^ r * Real.exp (-u / 1)) := by
    filter_upwards [ae_iff.mpr haarPos_Ioi_compl] with u hu
    have hu0 : 0 < u := by simpa using hu
    have hG : 0 ≤ (Real.Gamma r)⁻¹ := inv_nonneg.mpr (Real.Gamma_pos_of_pos hr).le
    rw [← ENNReal.ofReal_mul hG]
    congr 1
    have h1 : c / (c / u) = u := by field_simp [hc.ne', hu0.ne']
    have h2 : -c / (c / u) = -u / 1 := by field_simp [hc.ne', hu0.ne']
    rw [h1, h2]; ring
  rw [lintegral_congr_ae hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_rpow_exp_haarPos hr zero_lt_one, Real.one_rpow, mul_one,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.Gamma_pos_of_pos hr).le),
    inv_mul_cancel₀ (Real.Gamma_pos_of_pos hr).ne', ENNReal.ofReal_one]

lemma Lker_univ {k : ℕ} (hk : 2 ≤ k) {γ_k : ℝ} (hγ : 0 < γ_k)
    (x : Fin (k - 1) → ℝ) (y : Fin k → ℝ) (x' : Fin (k - 1) → ℝ)
    (hpos : 0 < y ⟨0, by omega⟩ + x' ⟨0, by omega⟩) :
    Lker k γ_k x y x' Set.univ = 1 := by
  rw [Lker, dif_pos hk, Measure.map_apply (measurable_LkerMap k x y x') MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_invGamma_haarPos hγ hpos

lemma lintegral_prod_haarProd :
    ∀ (k : ℕ) (f : Fin k → ℝ → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∫⁻ x, (∏ i : Fin k, f i (x i)) ∂(haarProd k) = ∏ i : Fin k, ∫⁻ t, f i t ∂haarPos
  | 0, _, _ => by
    letI : SigmaFinite haarPos := sigmaFinite_haarPos
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul]
    unfold haarProd
    have hpi := Measure.pi_pi (fun _ : Fin 0 => haarPos) (fun _ : Fin 0 => (Set.univ : Set ℝ))
    have huniv : (Set.univ.pi fun _ : Fin 0 => (Set.univ : Set ℝ)) = Set.univ := by ext; simp
    simpa [huniv] using hpi
  | k + 1, f, hf => by
    letI : SigmaFinite haarPos := sigmaFinite_haarPos
    letI : SigmaFinite (haarProd k) := sigmaFinite_haarProd k
    rw [← (consEquiv_measurePreserving k).map_eq]
    have hprod_m : Measurable (fun x : Fin (k + 1) → ℝ => ∏ i : Fin (k + 1), f i (x i)) :=
      Finset.measurable_prod Finset.univ fun i _ => (hf i).comp (measurable_pi_apply i)
    rw [lintegral_map hprod_m (consEquiv k).measurable]
    have hcomp_m : Measurable (fun p : ℝ × (Fin k → ℝ) =>
        ∏ i : Fin (k + 1), f i ((consEquiv k p) i)) :=
      hprod_m.comp (consEquiv k).measurable
    rw [lintegral_prod _ hcomp_m.aemeasurable]
    have hsplit : ∀ a : ℝ, ∀ v : Fin k → ℝ,
        (∏ i : Fin (k + 1), f i ((consEquiv k (a, v)) i)) =
        f 0 a * ∏ j : Fin k, f j.succ (v j) := by
      intro a v
      rw [Fin.prod_univ_succ]
      simp [consEquiv]
    simp_rw [hsplit]
    have htail_m : Measurable (fun v : Fin k → ℝ => ∏ j : Fin k, f j.succ (v j)) :=
      Finset.measurable_prod Finset.univ fun j _ => (hf j.succ).comp (measurable_pi_apply j)
    have h1 : ∀ a : ℝ, ∫⁻ v, f 0 a * (∏ j : Fin k, f j.succ (v j)) ∂(haarProd k) =
        f 0 a * ∫⁻ v, (∏ j : Fin k, f j.succ (v j)) ∂(haarProd k) :=
      fun a => lintegral_const_mul (f 0 a) htail_m
    simp_rw [h1]
    rw [lintegral_mul_const _ (hf 0), lintegral_prod_haarProd k (fun j => f j.succ) (fun j => hf j.succ),
      Fin.prod_univ_succ]

lemma rpow_le_rpow_add_neg {x q r : ℝ} (hx : 0 < x) (hqr : |q| ≤ r) :
    x ^ q ≤ x ^ r + x ^ (-r) := by
  by_cases hx1 : 1 ≤ x
  · exact le_trans (Real.rpow_le_rpow_of_exponent_le hx1 (le_trans (le_abs_self q) hqr))
      (le_add_of_nonneg_right (Real.rpow_nonneg hx.le _))
  · push Not at hx1
    exact le_trans (Real.rpow_le_rpow_of_exponent_ge hx hx1.le (by linarith [neg_abs_le q]))
      (le_add_of_nonneg_left (Real.rpow_nonneg hx.le _))

lemma rpow_add_neg_ge_two {x r : ℝ} (hx : 0 < x) : 2 ≤ x ^ r + x ^ (-r) := by
  have h1 : x ^ r * x ^ (-r) = 1 := by rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
  have hsq : 0 ≤ (x ^ r - x ^ (-r)) ^ 2 := sq_nonneg _
  have hpos : 0 < x ^ r + x ^ (-r) := add_pos (Real.rpow_pos_of_pos hx r) (Real.rpow_pos_of_pos hx (-r))
  nlinarith

lemma rpow_add_neg_sq_le {x r : ℝ} (hx : 0 < x) :
    (x ^ r + x ^ (-r)) ^ 2 ≤ 2 * (x ^ (2 * r) + x ^ (-(2 * r))) := by
  have h1 : x ^ r * x ^ (-r) = 1 := by rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
  have h2 : (x ^ r) ^ 2 = x ^ (2 * r) := by rw [sq, ← Real.rpow_add hx]; congr 1; ring
  have h3 : (x ^ (-r)) ^ 2 = x ^ (-(2 * r)) := by rw [sq, ← Real.rpow_add hx]; congr 1; ring
  have hge := rpow_add_neg_ge_two hx (r := 2 * r)
  nlinarith

lemma lintegral_double_exp_bound (p M a b : ℝ) (hM : 0 ≤ M) (ha : 0 < a) (hb : 0 < b) :
    let r : ℝ := |p| + M + 1
    let R : ℝ := 2 * r
    ∫⁻ x, ENNReal.ofReal ((x ^ M + x ^ (-M)) * (x / a) ^ p * Real.exp (-(x / a + b / x))) ∂haarPos ≤
      ENNReal.ofReal (8 * Real.Gamma r * (a ^ R + a ^ (-R)) * (b ^ R + b ^ (-R))) := by
  intro r R
  have hr_pos : 0 < r := by dsimp only [r]; linarith [abs_nonneg p]
  have hpt : ∀ᵐ x ∂haarPos,
      ENNReal.ofReal ((x ^ M + x ^ (-M)) * (x / a) ^ p * Real.exp (-(x / a + b / x))) ≤
      ENNReal.ofReal (2 * a ^ (-p)) *
        (ENNReal.ofReal (x ^ r * Real.exp (-x / a)) + ENNReal.ofReal (x ^ (-r) * Real.exp (-b / x))) := by
    filter_upwards [ae_iff.mpr haarPos_Ioi_compl] with x hx
    have hx0 : 0 < x := by simpa using hx
    have hcoeff : 0 ≤ 2 * a ^ (-p) := mul_nonneg zero_le_two (Real.rpow_nonneg ha.le _)
    rw [← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.exp_pos _).le)
      (mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.exp_pos _).le),
      ← ENNReal.ofReal_mul hcoeff]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiv : (x / a) ^ p = a ^ (-p) * x ^ p := by
      rw [Real.div_rpow hx0.le ha.le, div_eq_mul_inv, ← Real.rpow_neg ha.le, mul_comm]
    have hmul : (x ^ M + x ^ (-M)) * x ^ p = x ^ (p + M) + x ^ (p - M) := by
      rw [add_mul, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
      congr 1 <;> congr 1 <;> ring
    have hq1 : |p + M| ≤ r := by
      dsimp only [r]
      have := abs_add_le p M
      rw [abs_of_nonneg hM] at this
      linarith
    have hq2 : |p - M| ≤ r := by
      dsimp only [r]
      have := abs_sub p M
      rw [abs_of_nonneg hM] at this
      linarith
    have hsum_le : x ^ (p + M) + x ^ (p - M) ≤ 2 * (x ^ r + x ^ (-r)) := by
      have h1 := rpow_le_rpow_add_neg hx0 hq1
      have h2 := rpow_le_rpow_add_neg hx0 hq2
      linarith
    have hexp1 : Real.exp (-(x / a + b / x)) ≤ Real.exp (-x / a) := by
      rw [Real.exp_le_exp, neg_div]
      have : 0 < b / x := div_pos hb hx0
      linarith
    have hexp2 : Real.exp (-(x / a + b / x)) ≤ Real.exp (-b / x) := by
      rw [Real.exp_le_exp, neg_div]
      have : 0 < x / a := div_pos hx0 ha
      linarith
    have hepos : 0 ≤ Real.exp (-(x / a + b / x)) := (Real.exp_pos _).le
    have hap : 0 ≤ a ^ (-p) := Real.rpow_nonneg ha.le _
    calc (x ^ M + x ^ (-M)) * (x / a) ^ p * Real.exp (-(x / a + b / x))
        = a ^ (-p) * ((x ^ M + x ^ (-M)) * x ^ p) * Real.exp (-(x / a + b / x)) := by rw [hdiv]; ring
      _ ≤ a ^ (-p) * (2 * (x ^ r + x ^ (-r))) * Real.exp (-(x / a + b / x)) := by
          rw [hmul]; gcongr
      _ = 2 * a ^ (-p) * (x ^ r * Real.exp (-(x / a + b / x)) + x ^ (-r) * Real.exp (-(x / a + b / x))) := by ring
      _ ≤ 2 * a ^ (-p) * (x ^ r * Real.exp (-x / a) + x ^ (-r) * Real.exp (-b / x)) := by
          gcongr
  have hm1 : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ r * Real.exp (-x / a))) :=
    ((measurable_id.pow_const r).mul (measurable_id.neg.div measurable_const).exp).ennreal_ofReal
  have hm2 : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ (-r) * Real.exp (-b / x))) :=
    ((measurable_id.pow_const (-r)).mul (measurable_const.div measurable_id).exp).ennreal_ofReal
  have hint2 : ∫⁻ x, ENNReal.ofReal (x ^ (-r) * Real.exp (-b / x)) ∂haarPos =
      ENNReal.ofReal (Real.Gamma r * b ^ (-r)) := by
    conv_lhs => rw [← haarPos_map_inv]
    rw [lintegral_map hm2 measurable_inv]
    have hcongr : ∀ᵐ u ∂haarPos,
        ENNReal.ofReal ((u⁻¹) ^ (-r) * Real.exp (-b / u⁻¹)) =
        ENNReal.ofReal (u ^ r * Real.exp (-u / b⁻¹)) := by
      filter_upwards [ae_iff.mpr haarPos_Ioi_compl] with u hu
      have hu0 : 0 < u := by simpa using hu
      congr 1
      rw [Real.inv_rpow hu0.le, ← Real.rpow_neg hu0.le, neg_neg]
      have hexp : -b / u⁻¹ = -u / b⁻¹ := by field_simp [hb.ne', hu0.ne']
      rw [hexp]
    rw [lintegral_congr_ae hcongr, lintegral_rpow_exp_haarPos hr_pos (inv_pos.mpr hb),
      Real.inv_rpow hb.le, ← Real.rpow_neg hb.le]
  calc ∫⁻ x, ENNReal.ofReal ((x ^ M + x ^ (-M)) * (x / a) ^ p * Real.exp (-(x / a + b / x))) ∂haarPos
      ≤ ∫⁻ x, ENNReal.ofReal (2 * a ^ (-p)) *
          (ENNReal.ofReal (x ^ r * Real.exp (-x / a)) + ENNReal.ofReal (x ^ (-r) * Real.exp (-b / x))) ∂haarPos :=
        lintegral_mono_ae hpt
    _ = ENNReal.ofReal (2 * a ^ (-p)) *
          ((∫⁻ x, ENNReal.ofReal (x ^ r * Real.exp (-x / a)) ∂haarPos) +
            (∫⁻ x, ENNReal.ofReal (x ^ (-r) * Real.exp (-b / x)) ∂haarPos)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm1]
    _ = ENNReal.ofReal (2 * a ^ (-p)) *
          (ENNReal.ofReal (Real.Gamma r * a ^ r) + ENNReal.ofReal (Real.Gamma r * b ^ (-r))) := by
        rw [lintegral_rpow_exp_haarPos hr_pos ha, hint2]
    _ = ENNReal.ofReal (2 * Real.Gamma r * a ^ (-p) * (a ^ r + b ^ (-r))) := by
        have hG : 0 ≤ Real.Gamma r := (Real.Gamma_pos_of_pos hr_pos).le
        rw [← ENNReal.ofReal_add (mul_nonneg hG (Real.rpow_nonneg ha.le _)) (mul_nonneg hG (Real.rpow_nonneg hb.le _)),
          ← ENNReal.ofReal_mul (mul_nonneg zero_le_two (Real.rpow_nonneg ha.le _))]
        congr 1; ring
    _ ≤ ENNReal.ofReal (8 * Real.Gamma r * (a ^ R + a ^ (-R)) * (b ^ R + b ^ (-R))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hG : 0 ≤ Real.Gamma r := (Real.Gamma_pos_of_pos hr_pos).le
        have ha1 : a ^ (-p) ≤ a ^ r + a ^ (-r) :=
          rpow_le_rpow_add_neg ha (by rw [abs_neg]; dsimp only [r]; linarith)
        have har : 0 ≤ a ^ r := Real.rpow_nonneg ha.le _
        have hbr : 0 ≤ b ^ (-r) := Real.rpow_nonneg hb.le _
        have hA2 : 2 ≤ a ^ r + a ^ (-r) := rpow_add_neg_ge_two ha
        have hB2 : 2 ≤ b ^ r + b ^ (-r) := rpow_add_neg_ge_two hb
        have hAB : a ^ r + b ^ (-r) ≤ (a ^ r + a ^ (-r)) * (b ^ r + b ^ (-r)) := by
          have : 0 ≤ a ^ (-r) := Real.rpow_nonneg ha.le _
          have : 0 ≤ b ^ r := Real.rpow_nonneg hb.le _
          nlinarith
        have hAsq : (a ^ r + a ^ (-r)) * (a ^ r + a ^ (-r)) ≤ 2 * (a ^ R + a ^ (-R)) := by
          simpa [sq, R] using rpow_add_neg_sq_le ha (r := r)
        have hBR : b ^ r + b ^ (-r) ≤ 2 * (b ^ R + b ^ (-R)) := by
          have h1 : b ^ r ≤ b ^ R + b ^ (-R) :=
            rpow_le_rpow_add_neg hb (by rw [abs_of_pos hr_pos]; dsimp only [R]; linarith)
          have h2 : b ^ (-r) ≤ b ^ R + b ^ (-R) :=
            rpow_le_rpow_add_neg hb (by rw [abs_neg, abs_of_pos hr_pos]; dsimp only [R]; linarith)
          linarith
        have hstep1 : a ^ (-p) * (a ^ r + b ^ (-r)) ≤
            (a ^ r + a ^ (-r)) * ((a ^ r + a ^ (-r)) * (b ^ r + b ^ (-r))) :=
          mul_le_mul ha1 hAB (add_nonneg har hbr) (by linarith)
        have hstep2 : (a ^ r + a ^ (-r)) * ((a ^ r + a ^ (-r)) * (b ^ r + b ^ (-r))) =
            ((a ^ r + a ^ (-r)) * (a ^ r + a ^ (-r))) * (b ^ r + b ^ (-r)) := by ring
        have hstep3 : ((a ^ r + a ^ (-r)) * (a ^ r + a ^ (-r))) * (b ^ r + b ^ (-r)) ≤
            (2 * (a ^ R + a ^ (-R))) * (2 * (b ^ R + b ^ (-R))) :=
          mul_le_mul hAsq hBR (by linarith) (by linarith [rpow_add_neg_ge_two ha (r := R)])
        have hfinal : a ^ (-p) * (a ^ r + b ^ (-r)) ≤ 4 * (a ^ R + a ^ (-R)) * (b ^ R + b ^ (-R)) := by
          linarith
        nlinarith

lemma real_finset_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

lemma Kker_poly_step_alg {m : ℕ} {C' R0 : ℝ} {r : Fin (m + 1) → ℝ} {y : Fin (m + 2) → ℝ}
    (hC' : 0 < C') (hr_pos : ∀ l, 0 < r l) (h2r_le : ∀ l, 2 * r l ≤ R0) (hy : ∀ j, 0 < y j) :
    ENNReal.ofReal C' *
      ∏ l : Fin (m + 1), ENNReal.ofReal (8 * Real.Gamma (r l) *
        (y l.castSucc ^ (2 * r l) + y l.castSucc ^ (-(2 * r l))) *
        (y l.succ ^ (2 * r l) + y l.succ ^ (-(2 * r l)))) ≤
    ENNReal.ofReal ((C' * (∏ l : Fin (m + 1), (32 * Real.Gamma (r l))) * (2 : ℝ) ^ (m + 2)) *
      ∏ j : Fin (m + 2), (y j ^ (2 * R0) + y j ^ (-(2 * R0)))) := by
  have hnn : ∀ l : Fin (m + 1), 0 ≤ 8 * Real.Gamma (r l) *
      (y l.castSucc ^ (2 * r l) + y l.castSucc ^ (-(2 * r l))) *
      (y l.succ ^ (2 * r l) + y l.succ ^ (-(2 * r l))) := fun l => by
    have hG := (Real.Gamma_pos_of_pos (hr_pos l)).le
    have hA := rpow_add_neg_ge_two (hy l.castSucc) (r := 2 * r l)
    have hB := rpow_add_neg_ge_two (hy l.succ) (r := 2 * r l)
    positivity
  rw [← ENNReal.ofReal_prod_of_nonneg (fun l _ => hnn l), ← ENNReal.ofReal_mul hC'.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hstep_l : ∀ l : Fin (m + 1),
      8 * Real.Gamma (r l) *
        (y l.castSucc ^ (2 * r l) + y l.castSucc ^ (-(2 * r l))) *
        (y l.succ ^ (2 * r l) + y l.succ ^ (-(2 * r l))) ≤
      (32 * Real.Gamma (r l)) *
        (y l.castSucc ^ R0 + y l.castSucc ^ (-R0)) *
        (y l.succ ^ R0 + y l.succ ^ (-R0)) := by
    intro l
    have hA : y l.castSucc ^ (2 * r l) + y l.castSucc ^ (-(2 * r l)) ≤
        2 * (y l.castSucc ^ R0 + y l.castSucc ^ (-R0)) := by
      have h1 := rpow_le_rpow_add_neg (hy l.castSucc) (q := 2 * r l) (r := R0)
        (by rw [abs_of_pos (by linarith [hr_pos l])]; exact h2r_le l)
      have h2 := rpow_le_rpow_add_neg (hy l.castSucc) (q := -(2 * r l)) (r := R0)
        (by rw [abs_neg, abs_of_pos (by linarith [hr_pos l])]; exact h2r_le l)
      linarith
    have hB : y l.succ ^ (2 * r l) + y l.succ ^ (-(2 * r l)) ≤
        2 * (y l.succ ^ R0 + y l.succ ^ (-R0)) := by
      have h1 := rpow_le_rpow_add_neg (hy l.succ) (q := 2 * r l) (r := R0)
        (by rw [abs_of_pos (by linarith [hr_pos l])]; exact h2r_le l)
      have h2 := rpow_le_rpow_add_neg (hy l.succ) (q := -(2 * r l)) (r := R0)
        (by rw [abs_neg, abs_of_pos (by linarith [hr_pos l])]; exact h2r_le l)
      linarith
    have hG := (Real.Gamma_pos_of_pos (hr_pos l)).le
    have hA0 : 0 ≤ y l.castSucc ^ (2 * r l) + y l.castSucc ^ (-(2 * r l)) := by
      linarith [rpow_add_neg_ge_two (hy l.castSucc) (r := 2 * r l)]
    have hB0 : 0 ≤ y l.succ ^ (2 * r l) + y l.succ ^ (-(2 * r l)) := by
      linarith [rpow_add_neg_ge_two (hy l.succ) (r := 2 * r l)]
    have hA' : 0 ≤ y l.castSucc ^ R0 + y l.castSucc ^ (-R0) := by
      linarith [rpow_add_neg_ge_two (hy l.castSucc) (r := R0)]
    have hmul := mul_le_mul hA hB hB0 (by linarith)
    nlinarith
  have hprod1 : ∏ l : Fin (m + 1), (8 * Real.Gamma (r l) *
        (y l.castSucc ^ (2 * r l) + y l.castSucc ^ (-(2 * r l))) *
        (y l.succ ^ (2 * r l) + y l.succ ^ (-(2 * r l)))) ≤
      (∏ l : Fin (m + 1), (32 * Real.Gamma (r l))) *
      (∏ l : Fin (m + 1), (y l.castSucc ^ R0 + y l.castSucc ^ (-R0))) *
      (∏ l : Fin (m + 1), (y l.succ ^ R0 + y l.succ ^ (-R0))) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact real_finset_prod_le_prod Finset.univ (fun l _ => hnn l) (fun l _ => hstep_l l)
  let g : Fin (m + 2) → ℝ := fun j => y j ^ R0 + y j ^ (-R0)
  have hg1 : ∀ j, 1 ≤ g j := fun j => by linarith [rpow_add_neg_ge_two (hy j) (r := R0)]
  have hP_cast : ∏ l : Fin (m + 1), g l.castSucc ≤ ∏ j : Fin (m + 2), g j := by
    conv_rhs => rw [Fin.prod_univ_castSucc]
    exact le_mul_of_one_le_right (Finset.prod_nonneg fun l _ => by linarith [hg1 l.castSucc]) (hg1 _)
  have hP_succ : ∏ l : Fin (m + 1), g l.succ ≤ ∏ j : Fin (m + 2), g j := by
    conv_rhs => rw [Fin.prod_univ_succ]
    exact le_mul_of_one_le_left (Finset.prod_nonneg fun l _ => by linarith [hg1 l.succ]) (hg1 0)
  have hP_sq : (∏ j : Fin (m + 2), g j) * (∏ j : Fin (m + 2), g j) ≤
      (2 : ℝ) ^ (m + 2) * ∏ j : Fin (m + 2), (y j ^ (2 * R0) + y j ^ (-(2 * R0))) := by
    rw [← Finset.prod_mul_distrib]
    have h2pow : (2 : ℝ) ^ (m + 2) = ∏ _j : Fin (m + 2), (2 : ℝ) := by simp
    rw [h2pow, ← Finset.prod_mul_distrib]
    refine real_finset_prod_le_prod Finset.univ
      (fun j _ => mul_nonneg (by linarith [hg1 j]) (by linarith [hg1 j])) fun j _ => ?_
    simpa [sq, g] using rpow_add_neg_sq_le (hy j) (r := R0)
  have hGprod : 0 ≤ ∏ l : Fin (m + 1), (32 * Real.Gamma (r l)) :=
    Finset.prod_nonneg fun l _ => mul_nonneg (by norm_num) (Real.Gamma_pos_of_pos (hr_pos l)).le
  have hprod2 : (∏ l : Fin (m + 1), g l.castSucc) * (∏ l : Fin (m + 1), g l.succ) ≤
      (2 : ℝ) ^ (m + 2) * ∏ j : Fin (m + 2), (y j ^ (2 * R0) + y j ^ (-(2 * R0))) :=
    le_trans (mul_le_mul hP_cast hP_succ (Finset.prod_nonneg fun l _ => by linarith [hg1 l.succ])
      (Finset.prod_nonneg fun j _ => by linarith [hg1 j])) hP_sq
  have hcomb : C' * (∏ l : Fin (m + 1), (8 * Real.Gamma (r l) *
        (y l.castSucc ^ (2 * r l) + y l.castSucc ^ (-(2 * r l))) *
        (y l.succ ^ (2 * r l) + y l.succ ^ (-(2 * r l))))) ≤
      C' * ((∏ l : Fin (m + 1), (32 * Real.Gamma (r l))) *
        ((2 : ℝ) ^ (m + 2) * ∏ j : Fin (m + 2), (y j ^ (2 * R0) + y j ^ (-(2 * R0))))) := by
    refine mul_le_mul_of_nonneg_left ?_ hC'.le
    calc _ ≤ (∏ l : Fin (m + 1), (32 * Real.Gamma (r l))) *
            ((∏ l : Fin (m + 1), g l.castSucc) * (∏ l : Fin (m + 1), g l.succ)) := by
            simpa [g, mul_assoc] using hprod1
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod2 hGprod
  simpa [mul_assoc] using hcomb

lemma Kker_univ_poly_bound :
    ∀ (N : ℕ), 1 ≤ N → ∀ (θ : Fin N → ℝ),
      ∃ (C M : ℝ), 0 < C ∧ 0 ≤ M ∧
        ∀ (y : Fin N → ℝ), (∀ j, 0 < y j) →
          Kker N θ y Set.univ ≤ ENNReal.ofReal (C * ∏ j : Fin N, (y j ^ M + y j ^ (-M))) := by
  intro N
  induction N with
  | zero => intro hN; omega
  | succ k ih =>
    cases k with
    | zero =>
      intro _ _
      refine ⟨1, 0, zero_lt_one, le_rfl, fun y _ => ?_⟩
      simp only [Kker, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
        Real.rpow_zero, neg_zero, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    | succ m =>
      intro _ θ
      let θ' : Fin (m + 1) → ℝ := fun i => θ i.castSucc
      obtain ⟨C', M', hC', hM', hIH⟩ := ih (by omega) θ'
      let r : Fin (m + 1) → ℝ := fun l => |θ (Fin.last (m + 1)) - θ l.castSucc| + M' + 1
      let R0 : ℝ := 2 * (∑ l : Fin (m + 1), r l)
      have hr_pos : ∀ l, 0 < r l := fun l => by dsimp only [r]; linarith [abs_nonneg (θ (Fin.last (m + 1)) - θ l.castSucc)]
      have h2r_le : ∀ l, 2 * r l ≤ R0 := fun l => by
        dsimp only [R0]
        have hle : r l ≤ ∑ i : Fin (m + 1), r i :=
          Finset.single_le_sum (fun i _ => (hr_pos i).le) (Finset.mem_univ l)
        linarith
      have hR0_pos : 0 < R0 := by
        dsimp only [R0]
        have : 0 < ∑ l : Fin (m + 1), r l :=
          Finset.sum_pos (fun l _ => hr_pos l) ⟨0, Finset.mem_univ 0⟩
        linarith
      have hC_pos : 0 < C' * (∏ l : Fin (m + 1), (32 * Real.Gamma (r l))) * (2 : ℝ) ^ (m + 2) := by
        refine mul_pos (mul_pos hC' ?_) (by positivity)
        exact Finset.prod_pos fun l _ => mul_pos (by norm_num) (Real.Gamma_pos_of_pos (hr_pos l))
      refine ⟨C' * (∏ l : Fin (m + 1), (32 * Real.Gamma (r l))) * (2 : ℝ) ^ (m + 2), 2 * R0,
        hC_pos, by linarith, fun y hy => ?_⟩
      have hjoin_m : Measurable (fun z' : TriRow (m + 1) => triJoin z' y) :=
        measurable_curry_right (measurable_triJoin_pair (m + 1)) y
      have hmap_K_m : Measurable (fun x : Fin (m + 2 - 1) → ℝ =>
          Measure.map (fun z' => triJoin z' y) (Kker (m + 1) (fun i => θ i.castSucc) x)) :=
        measurable_comp_eq (Measure.measurable_map _ hjoin_m) (measurable_Kker (m + 1) θ') (fun _ => rfl)
      rw [Kker, Measure.bind_apply MeasurableSet.univ hmap_K_m.aemeasurable]
      have hmap_univ : ∀ x : Fin (m + 2 - 1) → ℝ,
          Measure.map (fun z' => triJoin z' y) (Kker (m + 1) (fun i => θ i.castSucc) x) Set.univ =
            Kker (m + 1) θ' x Set.univ := fun x => by
        rw [Measure.map_apply hjoin_m MeasurableSet.univ, Set.preimage_univ]
      simp_rw [hmap_univ]
      have hK_eval_m : Measurable (fun x : Fin (m + 2 - 1) → ℝ => Kker (m + 1) θ' x Set.univ) :=
        measurable_comp_eq (Measure.measurable_coe MeasurableSet.univ) (measurable_Kker (m + 1) θ') (fun _ => rfl)
      rw [Laker, lintegral_withDensity_eq_lintegral_mul _ (measurable_LakerDensity (m + 2) θ y).ennreal_ofReal hK_eval_m]
      have hle_prod : ∀ᵐ x ∂(haarProd (m + 2 - 1)),
          ((fun x : Fin (m + 2 - 1) → ℝ => ENNReal.ofReal (LakerDensity (m + 2) θ y x)) *
            (fun x : Fin (m + 2 - 1) → ℝ => Kker (m + 1) θ' x Set.univ)) x ≤
          ENNReal.ofReal C' *
            ∏ l : Fin (m + 1), ENNReal.ofReal ((x l ^ M' + x l ^ (-M')) *
              (x l / y l.castSucc) ^ (θ (Fin.last (m + 1)) - θ l.castSucc) *
              Real.exp (-(x l / y l.castSucc + y l.succ / x l))) := by
        filter_upwards [haarProd_pos_ae (m + 1)] with x hx
        dsimp only [Pi.mul_apply]
        calc ENNReal.ofReal (LakerDensity (m + 2) θ y x) * Kker (m + 1) θ' x Set.univ
            ≤ ENNReal.ofReal (LakerDensity (m + 2) θ y x) *
                ENNReal.ofReal (C' * ∏ l : Fin (m + 1), (x l ^ M' + x l ^ (-M'))) := by
              gcongr; exact hIH x hx
          _ = ENNReal.ofReal C' *
                ENNReal.ofReal (∏ l : Fin (m + 1), ((x l ^ M' + x l ^ (-M')) *
                  (x l / y l.castSucc) ^ (θ (Fin.last (m + 1)) - θ l.castSucc) *
                  Real.exp (-(x l / y l.castSucc + y l.succ / x l)))) := by
              rw [← ENNReal.ofReal_mul (LakerDensity_nonneg hy hx), ← ENNReal.ofReal_mul hC'.le]
              congr 1
              unfold LakerDensity
              simp only [Nat.succ_pos', ↓reduceDIte]
              have hL1 : (∏ l : Fin (m + 2 - 1), (x l / y ⟨l.1, by omega⟩) ^
                    (θ ⟨m + 2 - 1, Nat.sub_lt Nat.succ_pos' Nat.one_pos⟩ - θ ⟨l.1, by omega⟩)) =
                  ∏ l : Fin (m + 1), (x l / y l.castSucc) ^ (θ (Fin.last (m + 1)) - θ l.castSucc) := rfl
              have hL2 : Real.exp (-∑ l : Fin (m + 2 - 1), (x l / y ⟨l.1, by omega⟩ + y ⟨l.1 + 1, by omega⟩ / x l)) =
                  ∏ l : Fin (m + 1), Real.exp (-(x l / y l.castSucc + y l.succ / x l)) := by
                rw [← Real.exp_sum, ← Finset.sum_neg_distrib]; rfl
              rw [hL1, hL2]
              simp only [Finset.prod_mul_distrib]
              ring
          _ = ENNReal.ofReal C' *
                ∏ l : Fin (m + 1), ENNReal.ofReal ((x l ^ M' + x l ^ (-M')) *
                  (x l / y l.castSucc) ^ (θ (Fin.last (m + 1)) - θ l.castSucc) *
                  Real.exp (-(x l / y l.castSucc + y l.succ / x l))) := by
              congr 1
              rw [ENNReal.ofReal_prod_of_nonneg]
              intro l _
              have h1 : 0 ≤ x l ^ M' + x l ^ (-M') := add_nonneg (Real.rpow_nonneg (hx l).le _) (Real.rpow_nonneg (hx l).le _)
              have h2 : 0 ≤ (x l / y l.castSucc) ^ (θ (Fin.last (m + 1)) - θ l.castSucc) :=
                Real.rpow_nonneg (div_pos (hx l) (hy _)).le _
              exact mul_nonneg (mul_nonneg h1 h2) (Real.exp_pos _).le
      let fprod : Fin (m + 2 - 1) → ℝ → ℝ≥0∞ := fun l t =>
        ENNReal.ofReal ((t ^ M' + t ^ (-M')) *
          (t / y ⟨l.1, by omega⟩) ^ (θ (Fin.last (m + 1)) - θ ⟨l.1, by omega⟩) *
          Real.exp (-(t / y ⟨l.1, by omega⟩ + y ⟨l.1 + 1, by omega⟩ / t)))
      have hfm : ∀ l : Fin (m + 2 - 1), Measurable (fprod l) := by
        intro l
        have h1 : Measurable (fun t : ℝ => t ^ M' + t ^ (-M')) := by fun_prop
        have h2 : Measurable (fun t : ℝ => (t / y ⟨l.1, by omega⟩) ^ (θ (Fin.last (m + 1)) - θ ⟨l.1, by omega⟩)) := by fun_prop
        have h3 : Measurable (fun t : ℝ => Real.exp (-(t / y ⟨l.1, by omega⟩ + y ⟨l.1 + 1, by omega⟩ / t))) := by fun_prop
        exact ((h1.mul h2).mul h3).ennreal_ofReal
      calc ∫⁻ x, ((fun x : Fin (m + 2 - 1) → ℝ => ENNReal.ofReal (LakerDensity (m + 2) θ y x)) *
              (fun x : Fin (m + 2 - 1) → ℝ => Kker (m + 1) θ' x Set.univ)) x ∂(haarProd (m + 2 - 1))
          ≤ ∫⁻ x, ENNReal.ofReal C' *
              ∏ l : Fin (m + 2 - 1), fprod l (x l) ∂(haarProd (m + 2 - 1)) :=
            lintegral_mono_ae hle_prod
        _ = ENNReal.ofReal C' *
              ∏ l : Fin (m + 2 - 1), ∫⁻ t, fprod l t ∂haarPos := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact congrArg (ENNReal.ofReal C' * ·) (lintegral_prod_haarProd (m + 2 - 1) fprod hfm)
        _ ≤ ENNReal.ofReal C' *
              ∏ l : Fin (m + 1), ENNReal.ofReal (8 * Real.Gamma (r l) *
                (y l.castSucc ^ (2 * r l) + y l.castSucc ^ (-(2 * r l))) *
                (y l.succ ^ (2 * r l) + y l.succ ^ (-(2 * r l)))) := by
            have hpeq : (∏ l : Fin (m + 2 - 1), ∫⁻ t, fprod l t ∂haarPos) =
                ∏ l : Fin (m + 1), ∫⁻ t, ENNReal.ofReal ((t ^ M' + t ^ (-M')) *
                  (t / y l.castSucc) ^ (θ (Fin.last (m + 1)) - θ l.castSucc) *
                  Real.exp (-(t / y l.castSucc + y l.succ / t))) ∂haarPos := rfl
            rw [hpeq]
            gcongr with l
            exact lintegral_double_exp_bound (θ (Fin.last (m + 1)) - θ l.castSucc) M'
              (y l.castSucc) (y l.succ) hM' (hy _) (hy _)
        _ ≤ ENNReal.ofReal ((C' * (∏ l : Fin (m + 1), (32 * Real.Gamma (r l))) * (2 : ℝ) ^ (m + 2)) *
              ∏ j : Fin (m + 2), (y j ^ (2 * R0) + y j ^ (-(2 * R0)))) :=
            Kker_poly_step_alg hC' hr_pos h2r_le hy

lemma Kker_univ_lt_top {N : ℕ} (hN : 1 ≤ N) (θ : Fin N → ℝ) {y : Fin N → ℝ} (hy : ∀ j, 0 < y j) :
    Kker N θ y Set.univ < ⊤ := by
  obtain ⟨C, M, _, _, hbd⟩ := Kker_univ_poly_bound N hN θ
  exact lt_of_le_of_lt (hbd y hy) ENNReal.ofReal_lt_top

lemma haarProd_univ_ne_zero (k : ℕ) : haarProd k Set.univ ≠ 0 := by
  have : SigmaFinite haarPos := sigmaFinite_haarPos
  unfold haarProd
  have hpi := Measure.pi_pi (fun _ : Fin k => haarPos) (fun _ : Fin k => Ioo (1 : ℝ) 2)
  have hle : haarPos (Ioo (1 : ℝ) 2) ^ k ≤ Measure.pi (fun _ : Fin k => haarPos) Set.univ := by
    calc haarPos (Ioo (1 : ℝ) 2) ^ k
        = ∏ _i : Fin k, haarPos (Ioo (1 : ℝ) 2) := by simp
      _ = Measure.pi (fun _ : Fin k => haarPos) (Set.univ.pi fun _ => Ioo (1 : ℝ) 2) := hpi.symm
      _ ≤ Measure.pi (fun _ : Fin k => haarPos) Set.univ := measure_mono (Set.subset_univ _)
  have hpos1 : 0 < haarPos (Ioo (1 : ℝ) 2) := by
    rw [haarPos, Measure.map_apply Real.continuous_exp.measurable measurableSet_Ioo]
    have hpre : Real.exp ⁻¹' Ioo (1 : ℝ) 2 = Ioo 0 (Real.log 2) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by rwa [← Real.exp_zero, Real.exp_lt_exp] at h1,
          by rwa [← Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_lt_exp] at h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by rwa [← Real.exp_zero, Real.exp_lt_exp],
          by rwa [← Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_lt_exp]⟩
    rw [hpre, Real.volume_Ioo, sub_zero, ENNReal.ofReal_pos]
    exact Real.log_pos one_lt_two
  exact (lt_of_lt_of_le (pos_iff_ne_zero.mpr (pow_ne_zero k hpos1.ne')) hle).ne'

lemma LakerDensity_pos {k : ℕ} {θ y : Fin k → ℝ} {x : Fin (k - 1) → ℝ}
    (hy : ∀ j, 0 < y j) (hx : ∀ l, 0 < x l) :
    0 < LakerDensity k θ y x := by
  unfold LakerDensity
  split_ifs
  · exact mul_pos (Finset.prod_pos fun l _ => Real.rpow_pos_of_pos (div_pos (hx l) (hy _)) _)
      (Real.exp_pos _)
  · exact zero_lt_one

lemma Kker_univ_pos :
    ∀ (N : ℕ), 1 ≤ N → ∀ (θ : Fin N → ℝ) (y : Fin N → ℝ), (∀ j, 0 < y j) →
      0 < Kker N θ y Set.univ
  | 0, hN, _, _, _ => by omega
  | 1, _, _, y, _ => by
    simp [Kker]
  | m + 2, _, θ, y, hy => by
    let θ' : Fin (m + 1) → ℝ := fun i => θ i.castSucc
    have hjoin_m : Measurable (fun z' : TriRow (m + 1) => triJoin z' y) :=
      measurable_curry_right (measurable_triJoin_pair (m + 1)) y
    have hmap_K_m : Measurable (fun x : Fin (m + 2 - 1) → ℝ =>
        Measure.map (fun z' => triJoin z' y) (Kker (m + 1) (fun i => θ i.castSucc) x)) :=
      measurable_comp_eq (Measure.measurable_map _ hjoin_m) (measurable_Kker (m + 1) θ') (fun _ => rfl)
    rw [Kker, Measure.bind_apply MeasurableSet.univ hmap_K_m.aemeasurable]
    have hmap_univ : ∀ x : Fin (m + 2 - 1) → ℝ,
        Measure.map (fun z' => triJoin z' y) (Kker (m + 1) (fun i => θ i.castSucc) x) Set.univ =
          Kker (m + 1) θ' x Set.univ := fun x => by
      rw [Measure.map_apply hjoin_m MeasurableSet.univ, Set.preimage_univ]
    simp_rw [hmap_univ]
    have hK_eval_m : Measurable (fun x : Fin (m + 2 - 1) → ℝ => Kker (m + 1) θ' x Set.univ) :=
      measurable_comp_eq (Measure.measurable_coe MeasurableSet.univ) (measurable_Kker (m + 1) θ') (fun _ => rfl)
    rw [Laker, lintegral_withDensity_eq_lintegral_mul _ (measurable_LakerDensity (m + 2) θ y).ennreal_ofReal hK_eval_m]
    rw [pos_iff_ne_zero]
    intro hzero
    have hae0 := (lintegral_eq_zero_iff ((measurable_LakerDensity (m + 2) θ y).ennreal_ofReal.mul hK_eval_m)).mp hzero
    have hpos_ae : ∀ᵐ x ∂(haarProd (m + 2 - 1)),
        0 < ((fun x : Fin (m + 2 - 1) → ℝ => ENNReal.ofReal (LakerDensity (m + 2) θ y x)) *
          (fun x : Fin (m + 2 - 1) → ℝ => Kker (m + 1) θ' x Set.univ)) x := by
      filter_upwards [haarProd_pos_ae (m + 1)] with x hx
      dsimp only [Pi.mul_apply]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (LakerDensity_pos hy hx)).ne'
        (Kker_univ_pos (m + 1) (by omega) θ' x hx).ne'
    have hfalse : ∀ᵐ x ∂(haarProd (m + 2 - 1)), False := by
      filter_upwards [hae0, hpos_ae] with x hx0 hxp
      simp only [Pi.zero_apply] at hx0
      rw [hx0] at hxp
      exact lt_irrefl 0 hxp
    rw [ae_iff] at hfalse
    have huniv : {x : Fin (m + 2 - 1) → ℝ | ¬ False} = Set.univ := by ext x; simp
    rw [huniv] at hfalse
    exact haarProd_univ_ne_zero (m + 2 - 1) hfalse

lemma wfunc_pos {N : ℕ} (hN : 1 ≤ N) (θ : Fin N → ℝ) {y : Fin N → ℝ} (hy : ∀ j, 0 < y j) :
    0 < wfunc N θ y :=
  ENNReal.toReal_pos (Kker_univ_pos N hN θ y hy).ne' (Kker_univ_lt_top hN θ hy).ne

lemma ofReal_wfunc {N : ℕ} (hN : 1 ≤ N) (θ : Fin N → ℝ) {y : Fin N → ℝ} (hy : ∀ j, 0 < y j) :
    ENNReal.ofReal (wfunc N θ y) = Kker N θ y Set.univ :=
  ENNReal.ofReal_toReal (Kker_univ_lt_top hN θ hy).ne

lemma measurable_wfunc (N : ℕ) (θ : Fin N → ℝ) : Measurable (wfunc N θ) :=
  ENNReal.measurable_toReal.comp ((Measure.measurable_coe MeasurableSet.univ).comp (measurable_Kker N θ))

lemma Kker_triBot_ae :
    ∀ (m : ℕ) (θ : Fin (m + 1) → ℝ) (y : Fin (m + 1) → ℝ),
      ∀ᵐ z ∂(Kker (m + 1) θ y), triBot z = y
  | 0, _, y => by
    rw [Kker, ae_dirac_iff (measurableSet_eq_fun (measurable_triBot 0) measurable_const)]
    exact triBot_triRowOneEquiv y
  | m + 1, θ, y => by
    let θ' : Fin (m + 1) → ℝ := fun i => θ i.castSucc
    have hjoin_m : Measurable (fun z' : TriRow (m + 1) => triJoin z' y) :=
      measurable_curry_right (measurable_triJoin_pair (m + 1)) y
    have hmap_K_m : Measurable (fun x : Fin (m + 2 - 1) → ℝ =>
        Measure.map (fun z' => triJoin z' y) (Kker (m + 1) (fun i => θ i.castSucc) x)) :=
      (Measure.measurable_map _ hjoin_m).comp (measurable_Kker (m + 1) θ')
    have hs : MeasurableSet {z : TriRow (m + 2) | triBot z ≠ y} :=
      (measurableSet_eq_fun (measurable_triBot (m + 1)) measurable_const).compl
    rw [ae_iff, Kker, Measure.bind_apply hs hmap_K_m.aemeasurable]
    have h0 : ∀ x : Fin (m + 2 - 1) → ℝ,
        Measure.map (fun z' => triJoin z' y) (Kker (m + 1) (fun i => θ i.castSucc) x) {z | triBot z ≠ y} = 0 := by
      intro x
      rw [Measure.map_apply hjoin_m hs]
      have hemp : (fun z' : TriRow (m + 1) => triJoin z' y) ⁻¹' {z | triBot z ≠ y} = ∅ := by
        ext z'
        simp [triBot_triJoin]
      rw [hemp, measure_empty]
    simp [h0]

lemma bind_map_comm {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν]
    (f : α → β → γ) (hf : Measurable (fun p : α × β => f p.1 p.2)) :
    μ.bind (fun a => Measure.map (fun b => f a b) ν) =
    ν.bind (fun b => Measure.map (fun a => f a b) μ) := by
  have hm1 : Measurable (fun a : α => Measure.map (fun b => f a b) ν) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have heq : (fun a : α => Measure.map (fun b => f a b) ν s) =
        fun a => ∫⁻ b, s.indicator (fun _ => (1 : ℝ≥0∞)) (f a b) ∂ν := by
      funext a
      have hfa : Measurable (fun b => f a b) := measurable_curry_left hf a
      rw [Measure.map_apply hfa hs]
      have h2 : ∫⁻ b, s.indicator (fun _ => (1 : ℝ≥0∞)) (f a b) ∂ν =
          ∫⁻ b, ((fun b => f a b) ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) b ∂ν := by
        refine lintegral_congr fun b => ?_
        by_cases hmem : f a b ∈ s
        · have hmem' : b ∈ (fun b => f a b) ⁻¹' s := hmem
          simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
        · have hmem' : b ∉ (fun b => f a b) ⁻¹' s := hmem
          simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
      rw [h2, lintegral_indicator (hs.preimage hfa), lintegral_one, Measure.restrict_apply_univ]
    rw [heq]
    exact ((measurable_const.indicator hs).comp hf).lintegral_prod_right'
  have hm2 : Measurable (fun b : β => Measure.map (fun a => f a b) μ) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have heq : (fun b : β => Measure.map (fun a => f a b) μ s) =
        fun b => ∫⁻ a, s.indicator (fun _ => (1 : ℝ≥0∞)) (f a b) ∂μ := by
      funext b
      have hfb : Measurable (fun a => f a b) := measurable_curry_right hf b
      rw [Measure.map_apply hfb hs]
      have h2 : ∫⁻ a, s.indicator (fun _ => (1 : ℝ≥0∞)) (f a b) ∂μ =
          ∫⁻ a, ((fun a => f a b) ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) a ∂μ := by
        refine lintegral_congr fun a => ?_
        by_cases hmem : f a b ∈ s
        · have hmem' : a ∈ (fun a => f a b) ⁻¹' s := hmem
          simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
        · have hmem' : a ∉ (fun a => f a b) ⁻¹' s := hmem
          simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
      rw [h2, lintegral_indicator (hs.preimage hfb), lintegral_one, Measure.restrict_apply_univ]
    rw [heq]
    exact ((measurable_const.indicator hs).comp hf).lintegral_prod_left'
  ext s hs
  rw [Measure.bind_apply hs hm1.aemeasurable, Measure.bind_apply hs hm2.aemeasurable]
  have hL : ∀ a : α, Measure.map (fun b => f a b) ν s =
      ∫⁻ b, s.indicator (fun _ => (1 : ℝ≥0∞)) (f a b) ∂ν := by
    intro a
    have hfa : Measurable (fun b => f a b) := measurable_curry_left hf a
    rw [Measure.map_apply hfa hs]
    have h2 : ∫⁻ b, s.indicator (fun _ => (1 : ℝ≥0∞)) (f a b) ∂ν =
        ∫⁻ b, ((fun b => f a b) ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) b ∂ν := by
      refine lintegral_congr fun b => ?_
      by_cases hmem : f a b ∈ s
      · have hmem' : b ∈ (fun b => f a b) ⁻¹' s := hmem
        simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
      · have hmem' : b ∉ (fun b => f a b) ⁻¹' s := hmem
        simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
    rw [h2, lintegral_indicator (hs.preimage hfa), lintegral_one, Measure.restrict_apply_univ]
  have hR : ∀ b : β, Measure.map (fun a => f a b) μ s =
      ∫⁻ a, s.indicator (fun _ => (1 : ℝ≥0∞)) (f a b) ∂μ := by
    intro b
    have hfb : Measurable (fun a => f a b) := measurable_curry_right hf b
    rw [Measure.map_apply hfb hs]
    have h2 : ∫⁻ a, s.indicator (fun _ => (1 : ℝ≥0∞)) (f a b) ∂μ =
        ∫⁻ a, ((fun a => f a b) ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) a ∂μ := by
      refine lintegral_congr fun a => ?_
      by_cases hmem : f a b ∈ s
      · have hmem' : a ∈ (fun a => f a b) ⁻¹' s := hmem
        simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
      · have hmem' : a ∉ (fun a => f a b) ⁻¹' s := hmem
        simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
    rw [h2, lintegral_indicator (hs.preimage hfb), lintegral_one, Measure.restrict_apply_univ]
  simp_rw [hL, hR]
  exact lintegral_lintegral_swap ((measurable_const.indicator hs).comp hf).aemeasurable

lemma intertwining_unnorm :
    ∀ (N : ℕ), 1 ≤ N →
      ∀ (θ_hat : ℕ → ℝ) (θ : Fin N → ℝ),
        (∀ n, 1 ≤ n → ∀ j : Fin N, 0 < θ_hat n + θ j) →
        ∀ (n : ℕ), 1 ≤ n →
          ∀ (y : Fin N → ℝ), (∀ j : Fin N, 0 < y j) →
            (Pker N (fun j => θ_hat n + θ j) y).bind (Kker N θ) =
            (Kker N θ y).bind (Piker N (fun j => θ_hat n + θ j))
  | 0, hN, _, _, _, _, _, _, _ => by omega
  | 1, _, θ_hat, θ, _, n, _, y, _ => by
    set γ : Fin 1 → ℝ := fun j => θ_hat n + θ j
    change (Pker 1 γ y).bind (fun y' => Measure.dirac (triRowOneEquiv y')) =
      (Measure.dirac (triRowOneEquiv y)).bind (Piker 1 γ)
    rw [Measure.bind_dirac_eq_map _ triRowOneEquiv.measurable,
      Measure.dirac_bind (measurable_Piker 1 γ) _]
    rw [Piker]
    have h0 : (triRowOneEquiv y) 0 = y := triRowOneEquiv.left_inv y
    rw [h0]
  | m + 2, _, θ_hat, θ, hγ_pos, n, hn, y, hy => by
    set γ : Fin (m + 2) → ℝ := fun j => θ_hat n + θ j
    let θ' : Fin (m + 1) → ℝ := fun i => θ i.castSucc
    let γ' : Fin (m + 1) → ℝ := fun i => γ i.castSucc
    have hγ'_pos : ∀ n', 1 ≤ n' → ∀ i : Fin (m + 1), 0 < θ_hat n' + θ' i :=
      fun n' hn' i => hγ_pos n' hn' i.castSucc
    let F : (Fin (m + 1) → ℝ) × (Fin (m + 2) → ℝ) → Measure (TriRow (m + 2)) :=
      fun p => Measure.map (fun z' => triJoin z' p.2) (Kker (m + 1) θ' p.1)
    have hF_m : Measurable F := by
      refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
      have heq : (fun p : (Fin (m + 1) → ℝ) × (Fin (m + 2) → ℝ) => F p s) =
          fun p => ∫⁻ z', s.indicator (fun _ => (1 : ℝ≥0∞)) (triJoin z' p.2) ∂(Kker (m + 1) θ' p.1) := by
        funext p
        have hjm : Measurable (fun z' : TriRow (m + 1) => triJoin z' p.2) :=
          measurable_curry_right (measurable_triJoin_pair (m + 1)) p.2
        rw [Measure.map_apply hjm hs]
        have h2 : ∫⁻ z', s.indicator (fun _ => (1 : ℝ≥0∞)) (triJoin z' p.2) ∂(Kker (m + 1) θ' p.1) =
            ∫⁻ z', ((fun z' => triJoin z' p.2) ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) z' ∂(Kker (m + 1) θ' p.1) := by
          refine lintegral_congr fun z' => ?_
          by_cases hmem : triJoin z' p.2 ∈ s
          · have hmem' : z' ∈ (fun z' => triJoin z' p.2) ⁻¹' s := hmem
            simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
          · have hmem' : z' ∉ (fun z' => triJoin z' p.2) ⁻¹' s := hmem
            simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
        rw [h2, lintegral_indicator (hs.preimage hjm), lintegral_one, Measure.restrict_apply_univ]
      rw [heq]
      have hg : Measurable (fun q : (Fin (m + 2) → ℝ) × TriRow (m + 1) =>
          s.indicator (fun _ => (1 : ℝ≥0∞)) (triJoin q.2 q.1)) :=
        (measurable_const.indicator hs).comp
          ((measurable_triJoin_pair (m + 1)).comp (measurable_snd.prodMk measurable_fst))
      exact measurable_comp_eq (measurable_lintegral_Kker (m + 1) θ' hg)
        (measurable_snd.prodMk measurable_fst) (fun _ => rfl)
    have hLaker_m : Measurable (fun zN : Fin (m + 2) → ℝ =>
        Measure.map (fun x' => (x', zN)) (Laker (m + 2) θ zN)) :=
      Measure.measurable_of_measurable_coe _ fun s hs => measurable_Laker_eval (m + 2) θ hs
    have hRker_m : Measurable (fun xhat : Fin (m + 2 - 1) → ℝ => Rker (m + 2) γ (xhat, y)) :=
      Measure.measurable_of_measurable_coe _ fun s hs => measurable_Rker_eval (m + 2) γ y hs
    have hK_eq_bind : ∀ zN : Fin (m + 2) → ℝ,
        Kker (m + 2) θ zN = (Measure.map (fun x' => (x', zN)) (Laker (m + 2) θ zN)).bind F := by
      intro zN
      have hmk : Measurable (fun x' : Fin (m + 2 - 1) → ℝ => (x', zN)) := measurable_prodMk_right
      exact (Measure.bind_map hmk.aemeasurable hF_m.aemeasurable).symm
    have hLHS1 : (Pker (m + 2) γ y).bind (Kker (m + 2) θ) =
        ((Pker (m + 2) γ y).bind (fun zN => Measure.map (fun x' => (x', zN)) (Laker (m + 2) θ zN))).bind F := by
      rw [Measure.bind_bind hLaker_m.aemeasurable hF_m.aemeasurable]
      congr 1; funext zN; exact hK_eq_bind zN
    have htwo := prove_claim_6 (m + 2) (by omega) θ_hat θ hγ_pos n hn y hy
    have hStep2 : (Pker (m + 2) γ y).bind (Kker (m + 2) θ) =
        (Laker (m + 2) θ y).bind (fun xhat => (Rker (m + 2) γ (xhat, y)).bind F) := by
      rw [hLHS1, htwo, Measure.bind_bind hRker_m.aemeasurable hF_m.aemeasurable]
    have hLaker_pos_ae : ∀ᵐ xhat ∂(Laker (m + 2) θ y), ∀ i : Fin (m + 2 - 1), 0 < xhat i := by
      rw [Laker, ae_iff, withDensity_apply _ (measurableSet_not_all_pos (m + 2 - 1))]
      have h0 : haarProd (m + 2 - 1) {x : Fin (m + 2 - 1) → ℝ | ¬ ∀ i, 0 < x i} = 0 :=
        ae_iff.mp (haarProd_pos_ae (m + 2 - 1))
      rw [Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]
    have hinner : ∀ᵐ xhat ∂(Laker (m + 2) θ y),
        (Rker (m + 2) γ (xhat, y)).bind F =
        (Measure.map (fun ztilde' => triJoin ztilde' y) (Kker (m + 1) θ' xhat)).bind (Piker (m + 2) γ) := by
      filter_upwards [hLaker_pos_ae] with xhat hxhat
      have hmap_L_m : Measurable (fun x' : Fin (m + 1) → ℝ =>
          Measure.map (fun zN => (x', zN)) (Lker (m + 2) (γ (Fin.last (m + 1))) xhat y x')) :=
        Measure.measurable_of_measurable_coe _ fun s hs => measurable_Lker_eval (m + 2) _ xhat y hs
      have hR_unfold : Rker (m + 2) γ (xhat, y) =
          (Pker (m + 1) γ' xhat).bind fun x' =>
            Measure.map (fun zN => (x', zN)) (Lker (m + 2) (γ (Fin.last (m + 1))) xhat y x') := by
        rw [Rker, dif_pos (by omega : 2 ≤ m + 2)]
        rfl
      rw [hR_unfold, Measure.bind_bind hmap_L_m.aemeasurable hF_m.aemeasurable]
      have hPker_pos_ae : ∀ᵐ x' ∂(Pker (m + 1) γ' xhat), ∀ i : Fin (m + 1), 0 < x' i := by
        rw [Pker, ae_iff, withDensity_apply _ (measurableSet_not_all_pos (m + 1))]
        have h0 : haarProd (m + 1) {x : Fin (m + 1) → ℝ | ¬ ∀ i, 0 < x i} = 0 :=
          ae_iff.mp (haarProd_pos_ae (m + 1))
        rw [Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]
      let G : TriRow (m + 1) → Measure (TriRow (m + 2)) := fun z' =>
        Measure.map (fun zN => triJoin z' zN) (Lker (m + 2) (γ (Fin.last (m + 1))) xhat y (triBot z'))
      have hG_m : Measurable G := by
        refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
        have hg : Measurable (fun q : TriRow (m + 1) × (Fin (m + 2) → ℝ) =>
            s.indicator (fun _ => (1 : ℝ≥0∞)) (triJoin q.1 q.2)) :=
          (measurable_const.indicator hs).comp (measurable_triJoin_pair (m + 1))
        have hmL := measurable_lintegral_Lker (m + 2) (γ (Fin.last (m + 1))) hg
        have heq : (fun z' : TriRow (m + 1) => G z' s) =
            fun z' => ∫⁻ zN, s.indicator (fun _ => (1 : ℝ≥0∞)) (triJoin z' zN)
              ∂(Lker (m + 2) (γ (Fin.last (m + 1))) xhat y (triBot z')) := by
          funext z'
          have hjm : Measurable (fun zN : Fin (m + 2) → ℝ => triJoin z' zN) :=
            measurable_curry_left (measurable_triJoin_pair (m + 1)) z'
          rw [Measure.map_apply hjm hs]
          have h2 : ∫⁻ zN, s.indicator (fun _ => (1 : ℝ≥0∞)) (triJoin z' zN)
                ∂(Lker (m + 2) (γ (Fin.last (m + 1))) xhat y (triBot z')) =
              ∫⁻ zN, ((fun zN => triJoin z' zN) ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) zN
                ∂(Lker (m + 2) (γ (Fin.last (m + 1))) xhat y (triBot z')) := by
            refine lintegral_congr fun zN => ?_
            by_cases hmem : triJoin z' zN ∈ s
            · have hmem' : zN ∈ (fun zN => triJoin z' zN) ⁻¹' s := hmem
              simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
            · have hmem' : zN ∉ (fun zN => triJoin z' zN) ⁻¹' s := hmem
              simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
          rw [h2, lintegral_indicator (hs.preimage hjm), lintegral_one, Measure.restrict_apply_univ]
        rw [heq]
        exact measurable_comp_eq hmL
          (measurable_id.prodMk (measurable_const.prodMk (measurable_const.prodMk (measurable_triBot m))))
          (fun _ => rfl)
      have hswap : ∀ᵐ x' ∂(Pker (m + 1) γ' xhat),
          (Measure.map (fun zN => (x', zN)) (Lker (m + 2) (γ (Fin.last (m + 1))) xhat y x')).bind F =
          (Kker (m + 1) θ' x').bind G := by
        filter_upwards [hPker_pos_ae] with x' hx'
        rw [Measure.bind_map measurable_prodMk_left.aemeasurable hF_m.aemeasurable]
        have : IsFiniteMeasure (Lker (m + 2) (γ (Fin.last (m + 1))) xhat y x') :=
          ⟨by
            rw [Lker_univ (by omega) (hγ_pos n hn (Fin.last (m + 1))) xhat y x' (add_pos (hy _) (hx' _))]
            exact ENNReal.one_lt_top⟩
        have : IsFiniteMeasure (Kker (m + 1) θ' x') :=
          ⟨Kker_univ_lt_top (by omega) θ' hx'⟩
        have hcomm := bind_map_comm
          (Lker (m + 2) (γ (Fin.last (m + 1))) xhat y x') (Kker (m + 1) θ' x')
          (fun zN z' => triJoin z' zN)
          ((measurable_triJoin_pair (m + 1)).comp (measurable_snd.prodMk measurable_fst))
        rw [hcomm]
        refine Measure.bind_congr_right ?_
        filter_upwards [Kker_triBot_ae m θ' x'] with z' hz'
        dsimp only [G]
        rw [hz']
      calc (Pker (m + 1) γ' xhat).bind (fun x' =>
              (Measure.map (fun zN => (x', zN)) (Lker (m + 2) (γ (Fin.last (m + 1))) xhat y x')).bind F)
          = (Pker (m + 1) γ' xhat).bind (fun x' => (Kker (m + 1) θ' x').bind G) :=
            Measure.bind_congr_right hswap
        _ = ((Pker (m + 1) γ' xhat).bind (Kker (m + 1) θ')).bind G :=
            (Measure.bind_bind (measurable_Kker (m + 1) θ').aemeasurable hG_m.aemeasurable).symm
        _ = ((Kker (m + 1) θ' xhat).bind (Piker (m + 1) γ')).bind G := by
            rw [intertwining_unnorm (m + 1) (by omega) θ_hat θ' hγ'_pos n hn xhat hxhat]
        _ = (Kker (m + 1) θ' xhat).bind (fun ztilde' => (Piker (m + 1) γ' ztilde').bind G) :=
            Measure.bind_bind (measurable_Piker (m + 1) γ').aemeasurable hG_m.aemeasurable
        _ = (Kker (m + 1) θ' xhat).bind (fun ztilde' => Piker (m + 2) γ (triJoin ztilde' y)) := by
            refine Measure.bind_congr_right ?_
            filter_upwards [Kker_triBot_ae m θ' xhat] with ztilde' hzt
            rw [Piker, triInit_triJoin, triBot_triJoin, hzt]
        _ = (Measure.map (fun ztilde' => triJoin ztilde' y) (Kker (m + 1) θ' xhat)).bind (Piker (m + 2) γ) :=
            (Measure.bind_map (measurable_curry_right (measurable_triJoin_pair (m + 1)) y).aemeasurable
              (measurable_Piker (m + 2) γ).aemeasurable).symm
    have hmap_K_m : Measurable (fun xhat : Fin (m + 2 - 1) → ℝ =>
        Measure.map (fun ztilde' => triJoin ztilde' y) (Kker (m + 1) θ' xhat)) :=
      (Measure.measurable_map _ (measurable_curry_right (measurable_triJoin_pair (m + 1)) y)).comp
        (measurable_Kker (m + 1) θ')
    rw [hStep2, Measure.bind_congr_right hinner,
      ← Measure.bind_bind hmap_K_m.aemeasurable (measurable_Piker (m + 2) γ).aemeasurable]
    rfl

theorem prove_claim_2 : claim_2 := intertwining_unnorm

theorem prove_claim_3 : claim_3 := by
  intro N hN θ_hat θ hγ_pos n hn y hy
  set γ : Fin N → ℝ := fun j => θ_hat n + θ j
  have hKbar_m : Measurable (Kbarker N θ) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have heq : (fun y' : Fin N → ℝ => Kbarker N θ y' s) =
        fun y' => ENNReal.ofReal (wfunc N θ y')⁻¹ * Kker N θ y' s := by
      funext y'; simp [Kbarker]
    rw [heq]
    exact ((measurable_wfunc N θ).inv.ennreal_ofReal).mul
      ((Measure.measurable_coe hs).comp (measurable_Kker N θ))
  have hPker_pos_ae : ∀ᵐ y' ∂(Pker N γ y), ∀ j : Fin N, 0 < y' j := by
    rw [Pker, ae_iff, withDensity_apply _ (measurableSet_not_all_pos N)]
    have h0 : haarProd N {x : Fin N → ℝ | ¬ ∀ j, 0 < x j} = 0 := ae_iff.mp (haarProd_pos_ae N)
    rw [Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]
  have hwy : 0 < wfunc N θ y := wfunc_pos hN θ hy
  ext s hs
  have hKbar_eval : Measurable (fun y' : Fin N → ℝ => Kbarker N θ y' s) :=
    (Measure.measurable_coe hs).comp hKbar_m
  have hdens_w : Measurable (fun y' : Fin N → ℝ => ENNReal.ofReal (wfunc N θ y' / wfunc N θ y)) :=
    ((measurable_wfunc N θ).div measurable_const).ennreal_ofReal
  rw [Measure.bind_apply hs hKbar_m.aemeasurable, Pbarker,
    lintegral_withDensity_eq_lintegral_mul _ hdens_w hKbar_eval]
  have hcongr : ∀ᵐ y' ∂(Pker N γ y),
      ((fun y' => ENNReal.ofReal (wfunc N θ y' / wfunc N θ y)) * (fun y' => Kbarker N θ y' s)) y' =
      ENNReal.ofReal (wfunc N θ y)⁻¹ * Kker N θ y' s := by
    filter_upwards [hPker_pos_ae] with y' hy'
    dsimp only [Pi.mul_apply, Kbarker]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg (wfunc_pos hN θ hy').le hwy.le)]
    have hcancel : (wfunc N θ y' / wfunc N θ y) * (wfunc N θ y')⁻¹ = (wfunc N θ y)⁻¹ := by
      field_simp [(wfunc_pos hN θ hy').ne', hwy.ne']
    rw [hcancel]
  rw [lintegral_congr_ae hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← Measure.bind_apply hs (measurable_Kker N θ).aemeasurable,
    intertwining_unnorm N hN θ_hat θ hγ_pos n hn y hy,
    Kbarker, Measure.bind_smul _ _ (measurable_Piker N γ).aemeasurable,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

/-! ### 5. L^2 bound for the transition density ratio (Lemma 5.2) -/

noncomputable def PsiFunc (N : ℕ) (θ y : Fin N → ℝ) : ℝ :=
  (∏ i : Fin N, (y i) ^ (-θ i)) * wfunc N θ y

noncomputable def pHaarDensity (N : ℕ) (θ_hat : ℕ → ℝ) (θ : Fin N → ℝ) :
    ℕ → (Fin N → ℝ) → (Fin N → ℝ) → ℝ≥0∞
  | 0 => fun _ _ => 0
  | 1 => fun y0 y => ENNReal.ofReal (PkerDensity N (fun j => θ_hat 1 + θ j) y0 y)
  | n + 2 => fun y0 y =>
      ∫⁻ y', pHaarDensity N θ_hat θ (n + 1) y0 y' *
        ENNReal.ofReal (PkerDensity N (fun j => θ_hat (n + 2) + θ j) y' y) ∂(haarProd N)

noncomputable def muHaarDensity (N : ℕ) (θ_hat : ℕ → ℝ) (θ : Fin N → ℝ) :
    ℕ → (Fin N → ℝ) → (Fin N → ℝ) → ℝ≥0∞
  | 0 => fun _ _ => 0
  | 1 => fun y0 y =>
      ENNReal.ofReal ((wfunc N θ y / wfunc N θ y0) * PkerDensity N (fun j => θ_hat 1 + θ j) y0 y)
  | n + 2 => fun y0 y =>
      ∫⁻ y', muHaarDensity N θ_hat θ (n + 1) y0 y' *
        ENNReal.ofReal ((wfunc N θ y / wfunc N θ y') * PkerDensity N (fun j => θ_hat (n + 2) + θ j) y' y)
        ∂(haarProd N)

noncomputable def muLebDensity (N : ℕ) (θ_hat : ℕ → ℝ) (θ : Fin N → ℝ)
    (n : ℕ) (y0 y : Fin N → ℝ) : ℝ :=
  (muHaarDensity N θ_hat θ n y0 y).toReal * ∏ i : Fin N, (y i)⁻¹

/-- Lemma 5.2 (unlabeled, Section 5.2): L^2 membership of (mu_n^N(y^0, y) / Psi_theta^N(y)) * prod_i y_i. -/
def claim_7 : Prop :=
  ∀ (N : ℕ), 1 ≤ N →
    ∀ (θ_hat : ℕ → ℝ) (θ : Fin N → ℝ),
      (∀ i, 1 ≤ i → ∀ j : Fin N, 0 < θ_hat i + θ j) →
      (∀ i, 1 ≤ i → ∀ j : Fin N, θ j - θ_hat i < 0 ∧ 0 < θ_hat i) →
      ∀ (y0 : Fin N → ℝ), (∀ j : Fin N, 0 < y0 j) →
        ∀ (n : ℕ), 1 ≤ n →
          MemLp (fun y : Fin N → ℝ =>
            muLebDensity N θ_hat θ n y0 y / PsiFunc N θ y * ∏ i : Fin N, y i)
            2 (haarProd N)

lemma measurable_muHaarDensity (N : ℕ) (θ_hat : ℕ → ℝ) (θ : Fin N → ℝ) :
    ∀ n : ℕ, Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => muHaarDensity N θ_hat θ n p.1 p.2)
  | 0 => measurable_const
  | 1 => by
    have h1 : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => wfunc N θ p.2 / wfunc N θ p.1) :=
      ((measurable_wfunc N θ).comp measurable_snd).div ((measurable_wfunc N θ).comp measurable_fst)
    exact (h1.mul (measurable_PkerDensity_pair N (fun j => θ_hat 1 + θ j))).ennreal_ofReal
  | n + 2 => by
    have : SigmaFinite (haarProd N) := sigmaFinite_haarProd N
    have hprev : Measurable (fun q : ((Fin N → ℝ) × (Fin N → ℝ)) × (Fin N → ℝ) =>
        muHaarDensity N θ_hat θ (n + 1) q.1.1 q.2) :=
      measurable_comp_eq (measurable_muHaarDensity N θ_hat θ (n + 1))
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd) (fun _ => rfl)
    have hratio : Measurable (fun q : ((Fin N → ℝ) × (Fin N → ℝ)) × (Fin N → ℝ) =>
        wfunc N θ q.1.2 / wfunc N θ q.2) :=
      ((measurable_wfunc N θ).comp (measurable_snd.comp measurable_fst)).div
        ((measurable_wfunc N θ).comp measurable_snd)
    have hP : Measurable (fun q : ((Fin N → ℝ) × (Fin N → ℝ)) × (Fin N → ℝ) =>
        PkerDensity N (fun j => θ_hat (n + 2) + θ j) q.2 q.1.2) :=
      measurable_PkerDensity_comp N (fun j => θ_hat (n + 2) + θ j)
        measurable_snd (measurable_snd.comp measurable_fst)
    exact (hprev.mul (hratio.mul hP).ennreal_ofReal).lintegral_prod_right'

lemma muHaarDensity_eq_ratio_mul_pHaarDensity {N : ℕ} (hN : 1 ≤ N)
    (θ_hat : ℕ → ℝ) (θ : Fin N → ℝ) :
    ∀ (k : ℕ) (y0 y : Fin N → ℝ), (∀ j, 0 < y0 j) → (∀ j, 0 < y j) →
      muHaarDensity N θ_hat θ (k + 1) y0 y =
        ENNReal.ofReal (wfunc N θ y / wfunc N θ y0) * pHaarDensity N θ_hat θ (k + 1) y0 y
  | 0, y0, y, hy0, hy => by
    simp only [muHaarDensity, pHaarDensity]
    rw [ENNReal.ofReal_mul (div_nonneg (wfunc_pos hN θ hy).le (wfunc_pos hN θ hy0).le)]
  | k + 1, y0, y, hy0, hy => by
    simp only [muHaarDensity, pHaarDensity]
    have hwy : 0 < wfunc N θ y := wfunc_pos hN θ hy
    have hwy0 : 0 < wfunc N θ y0 := wfunc_pos hN θ hy0
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [haarProd_pos_ae N] with y' hy'
    have hwy' : 0 < wfunc N θ y' := wfunc_pos hN θ hy'
    rw [muHaarDensity_eq_ratio_mul_pHaarDensity hN θ_hat θ k y0 y' hy0 hy',
      ENNReal.ofReal_mul (div_nonneg hwy.le hwy'.le)]
    have hcancel : ENNReal.ofReal (wfunc N θ y' / wfunc N θ y0) * ENNReal.ofReal (wfunc N θ y / wfunc N θ y') =
        ENNReal.ofReal (wfunc N θ y / wfunc N θ y0) := by
      rw [← ENNReal.ofReal_mul (div_nonneg hwy'.le hwy0.le)]
      congr 1
      field_simp [hwy'.ne', hwy0.ne']
    calc ENNReal.ofReal (wfunc N θ y' / wfunc N θ y0) * pHaarDensity N θ_hat θ (k + 1) y0 y' *
          (ENNReal.ofReal (wfunc N θ y / wfunc N θ y') *
            ENNReal.ofReal (PkerDensity N (fun j => θ_hat (k + 2) + θ j) y' y))
        = (ENNReal.ofReal (wfunc N θ y' / wfunc N θ y0) * ENNReal.ofReal (wfunc N θ y / wfunc N θ y')) *
          (pHaarDensity N θ_hat θ (k + 1) y0 y' *
            ENNReal.ofReal (PkerDensity N (fun j => θ_hat (k + 2) + θ j) y' y)) := by ring
      _ = ENNReal.ofReal (wfunc N θ y / wfunc N θ y0) *
          (pHaarDensity N θ_hat θ (k + 1) y0 y' *
            ENNReal.ofReal (PkerDensity N (fun j => θ_hat (k + 2) + θ j) y' y)) := by rw [hcancel]

noncomputable def rHaar (α u v : ℝ) : ℝ :=
  (Real.Gamma α)⁻¹ * (u / v) ^ α * Real.exp (-u / v)

noncomputable def RHaar (α : ℕ → ℝ) : ℕ → ℝ → ℝ → ℝ≥0∞
  | 0 => fun _ _ => 0
  | 1 => fun u v => ENNReal.ofReal (rHaar (α 1) u v)
  | n + 2 => fun u v =>
      ∫⁻ w, RHaar α (n + 1) u w * ENNReal.ofReal (rHaar (α (n + 2)) w v) ∂haarPos

lemma measurable_rHaar_pair (α : ℝ) :
    Measurable (fun p : ℝ × ℝ => rHaar α p.1 p.2) := by
  unfold rHaar
  fun_prop

lemma measurable_RHaar (α : ℕ → ℝ) :
    ∀ n : ℕ, Measurable (fun p : ℝ × ℝ => RHaar α n p.1 p.2)
  | 0 => measurable_const
  | 1 => (measurable_rHaar_pair (α 1)).ennreal_ofReal
  | n + 2 => by
    have : SigmaFinite haarPos := sigmaFinite_haarPos
    have hprev : Measurable (fun q : (ℝ × ℝ) × ℝ => RHaar α (n + 1) q.1.1 q.2) :=
      measurable_comp_eq (measurable_RHaar α (n + 1))
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd) (fun _ => rfl)
    have hstep : Measurable (fun q : (ℝ × ℝ) × ℝ => ENNReal.ofReal (rHaar (α (n + 2)) q.2 q.1.2)) :=
      ((measurable_rHaar_pair (α (n + 2))).comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).ennreal_ofReal
    exact (hprev.mul hstep).lintegral_prod_right'

lemma rHaar_nonneg {α u v : ℝ} (hα : 0 < α) (hu : 0 < u) (hv : 0 < v) :
    0 ≤ rHaar α u v := by
  unfold rHaar
  have h1 : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have h2 : 0 < u / v := div_pos hu hv
  positivity

lemma PkerDensity_le_prod_rHaar {N : ℕ} {γ u v : Fin N → ℝ}
    (hγ : ∀ j, 0 < γ j) (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j) :
    PkerDensity N γ u v ≤ ∏ j : Fin N, rHaar (γ j) (u j) (v j) := by
  unfold PkerDensity rHaar
  have hkill : ∏ i : Fin (N - 1), Real.exp (-v ⟨i.1 + 1, by omega⟩ / u ⟨i.1, by omega⟩) ≤ 1 := by
    have h1 : (1 : ℝ) = ∏ _i : Fin (N - 1), (1 : ℝ) := by simp
    rw [h1]
    refine real_finset_prod_le_prod Finset.univ (fun i _ => (Real.exp_pos _).le) fun i _ => ?_
    rw [Real.exp_le_one_iff, neg_div]
    linarith [div_pos (hv ⟨i.1 + 1, by omega⟩) (hu ⟨i.1, by omega⟩)]
  have hprod_nn : 0 ≤ ∏ j : Fin N, (Real.Gamma (γ j))⁻¹ * (u j / v j) ^ γ j * Real.exp (-u j / v j) :=
    Finset.prod_nonneg fun j _ => rHaar_nonneg (hγ j) (hu j) (hv j)
  calc _ ≤ 1 * ∏ j : Fin N, (Real.Gamma (γ j))⁻¹ * (u j / v j) ^ γ j * Real.exp (-u j / v j) :=
        mul_le_mul_of_nonneg_right hkill hprod_nn
    _ = _ := one_mul _

lemma pHaarDensity_le_prod_RHaar {N : ℕ} (θ_hat : ℕ → ℝ) (θ : Fin N → ℝ)
    (hγ : ∀ i, 1 ≤ i → ∀ j : Fin N, 0 < θ_hat i + θ j) :
    ∀ (k : ℕ) (y0 y : Fin N → ℝ), (∀ j, 0 < y0 j) → (∀ j, 0 < y j) →
      pHaarDensity N θ_hat θ (k + 1) y0 y ≤
        ∏ j : Fin N, RHaar (fun i => θ_hat i + θ j) (k + 1) (y0 j) (y j)
  | 0, y0, y, hy0, hy => by
    simp only [pHaarDensity, RHaar]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => rHaar_nonneg (hγ 1 le_rfl j) (hy0 j) (hy j))]
    exact ENNReal.ofReal_le_ofReal (PkerDensity_le_prod_rHaar (hγ 1 le_rfl) hy0 hy)
  | k + 1, y0, y, hy0, hy => by
    simp only [pHaarDensity, RHaar]
    have hpt : ∀ᵐ y' ∂(haarProd N),
        pHaarDensity N θ_hat θ (k + 1) y0 y' *
          ENNReal.ofReal (PkerDensity N (fun j => θ_hat (k + 2) + θ j) y' y) ≤
        ∏ j : Fin N, (RHaar (fun i => θ_hat i + θ j) (k + 1) (y0 j) (y' j) *
          ENNReal.ofReal (rHaar (θ_hat (k + 2) + θ j) (y' j) (y j))) := by
      filter_upwards [haarProd_pos_ae N] with y' hy'
      rw [Finset.prod_mul_distrib]
      refine mul_le_mul' (pHaarDensity_le_prod_RHaar θ_hat θ hγ k y0 y' hy0 hy') ?_
      rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => rHaar_nonneg (hγ (k + 2) (by omega) j) (hy' j) (hy j))]
      exact ENNReal.ofReal_le_ofReal (PkerDensity_le_prod_rHaar (hγ (k + 2) (by omega)) hy' hy)
    have hfm : ∀ j : Fin N, Measurable (fun w : ℝ =>
        RHaar (fun i => θ_hat i + θ j) (k + 1) (y0 j) w *
          ENNReal.ofReal (rHaar (θ_hat (k + 2) + θ j) w (y j))) := fun j =>
      (measurable_curry_left (measurable_RHaar _ (k + 1)) (y0 j)).mul
        ((measurable_curry_right (measurable_rHaar_pair _) (y j)).ennreal_ofReal)
    calc ∫⁻ y', pHaarDensity N θ_hat θ (k + 1) y0 y' *
            ENNReal.ofReal (PkerDensity N (fun j => θ_hat (k + 2) + θ j) y' y) ∂(haarProd N)
        ≤ ∫⁻ y', ∏ j : Fin N, (RHaar (fun i => θ_hat i + θ j) (k + 1) (y0 j) (y' j) *
            ENNReal.ofReal (rHaar (θ_hat (k + 2) + θ j) (y' j) (y j))) ∂(haarProd N) :=
          lintegral_mono_ae hpt
      _ = ∏ j : Fin N, ∫⁻ w, RHaar (fun i => θ_hat i + θ j) (k + 1) (y0 j) w *
            ENNReal.ofReal (rHaar (θ_hat (k + 2) + θ j) w (y j)) ∂haarPos :=
          lintegral_prod_haarProd N _ hfm

lemma lintegral_RHaar_eq_one (α : ℕ → ℝ) (hα : ∀ i, 1 ≤ i → 0 < α i) :
    ∀ (k : ℕ) (u : ℝ), 0 < u → ∫⁻ v, RHaar α (k + 1) u v ∂haarPos = 1
  | 0, u, hu => by
    simp only [RHaar, rHaar]
    exact lintegral_invGamma_haarPos (hα 1 le_rfl) hu
  | k + 1, u, hu => by
    have : SigmaFinite haarPos := sigmaFinite_haarPos
    simp only [RHaar]
    have hm : Measurable (fun p : ℝ × ℝ =>
        RHaar α (k + 1) u p.2 * ENNReal.ofReal (rHaar (α (k + 2)) p.2 p.1)) :=
      ((measurable_curry_left (measurable_RHaar α (k + 1)) u).comp measurable_snd).mul
        (((measurable_rHaar_pair (α (k + 2))).comp (measurable_snd.prodMk measurable_fst)).ennreal_ofReal)
    rw [lintegral_lintegral_swap hm.aemeasurable]
    have hinner : ∀ᵐ w ∂haarPos,
        ∫⁻ v, RHaar α (k + 1) u w * ENNReal.ofReal (rHaar (α (k + 2)) w v) ∂haarPos =
        RHaar α (k + 1) u w := by
      filter_upwards [ae_iff.mpr haarPos_Ioi_compl] with w hw
      have hw0 : 0 < w := by simpa using hw
      rw [lintegral_const_mul _ ((measurable_curry_left (measurable_rHaar_pair _) w).ennreal_ofReal)]
      have h1 : ∫⁻ v, ENNReal.ofReal (rHaar (α (k + 2)) w v) ∂haarPos = 1 :=
        lintegral_invGamma_haarPos (hα (k + 2) (by omega)) hw0
      rw [h1, mul_one]
    rw [lintegral_congr_ae hinner]
    exact lintegral_RHaar_eq_one α hα k u hu

lemma lintegral_sq_le_of_prob {p f : ℝ → ℝ≥0∞} (hp : Measurable p) (hf : Measurable f)
    (hp1 : ∫⁻ w, p w ∂haarPos = 1) :
    (∫⁻ w, p w * f w ∂haarPos) ^ (2 : ℝ) ≤ ∫⁻ w, p w * f w ^ (2 : ℝ) ∂haarPos := by
  have h1 : ∫⁻ w, p w * f w ∂haarPos =
      ∫⁻ w, ((fun w => p w ^ (1 / 2 : ℝ)) * (fun w => p w ^ (1 / 2 : ℝ) * f w)) w ∂haarPos := by
    refine lintegral_congr fun w => ?_
    dsimp only [Pi.mul_apply]
    conv_rhs => rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)]
    norm_num
  rw [h1]
  have hp_half : Measurable (fun w => p w ^ (1 / 2 : ℝ)) := hp.pow_const (1 / 2 : ℝ)
  have hpf_half : Measurable (fun w => p w ^ (1 / 2 : ℝ) * f w) := hp_half.mul hf
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq haarPos Real.HolderConjugate.two_two
    hp_half.aemeasurable hpf_half.aemeasurable
  have hp_sq : ∫⁻ w, (p w ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂haarPos = 1 := by
    have hcongr : ∀ w, (p w ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = p w := fun w => by
      rw [← ENNReal.rpow_mul]; norm_num
    simp_rw [hcongr]; exact hp1
  have hpf_sq : ∫⁻ w, (p w ^ (1 / 2 : ℝ) * f w) ^ (2 : ℝ) ∂haarPos =
      ∫⁻ w, p w * f w ^ (2 : ℝ) ∂haarPos := by
    refine lintegral_congr fun w => ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
    norm_num
  rw [hp_sq, hpf_sq, ENNReal.one_rpow, one_mul] at hH
  have hsq := ENNReal.rpow_le_rpow hH (by norm_num : (0 : ℝ) ≤ 2)
  rw [← ENNReal.rpow_mul] at hsq
  simpa using hsq

lemma lintegral_rHaar_sq {a b w : ℝ} (ha : 0 < a) (hab : 0 < a + b) (hw : 0 < w) :
    ∫⁻ v, ENNReal.ofReal (v ^ (2 * b)) * (ENNReal.ofReal (rHaar (a + b) w v)) ^ (2 : ℝ) ∂haarPos =
      ENNReal.ofReal ((Real.Gamma (a + b))⁻¹ ^ 2 * (2 : ℝ) ^ (-(2 * a)) * Real.Gamma (2 * a)) *
        ENNReal.ofReal (w ^ (2 * b)) := by
  have hm : Measurable (fun v : ℝ =>
      ENNReal.ofReal (v ^ (2 * b)) * (ENNReal.ofReal (rHaar (a + b) w v)) ^ (2 : ℝ)) :=
    ((measurable_id'.pow_const (2 * b)).ennreal_ofReal).mul
      (((measurable_curry_left (measurable_rHaar_pair (a + b)) w).ennreal_ofReal).pow_const (2 : ℝ))
  have h2w : 0 < 2 * w := by positivity
  conv_lhs => rw [← haarPos_map_div (2 * w) h2w]
  rw [lintegral_map hm (by fun_prop : Measurable fun x : ℝ => 2 * w / x)]
  have hCnn : 0 ≤ (Real.Gamma (a + b))⁻¹ ^ 2 * (2 : ℝ) ^ (-(2 * a)) * w ^ (2 * b) := by
    have hG := (Real.Gamma_pos_of_pos hab).le
    have h2 : 0 ≤ (2 : ℝ) ^ (-(2 * a)) := Real.rpow_nonneg zero_le_two _
    have hw' : 0 ≤ w ^ (2 * b) := Real.rpow_nonneg hw.le _
    positivity
  have hcongr : ∀ᵐ t ∂haarPos,
      ENNReal.ofReal ((2 * w / t) ^ (2 * b)) *
        (ENNReal.ofReal (rHaar (a + b) w (2 * w / t))) ^ (2 : ℝ) =
      ENNReal.ofReal ((Real.Gamma (a + b))⁻¹ ^ 2 * (2 : ℝ) ^ (-(2 * a)) * w ^ (2 * b)) *
        ENNReal.ofReal (t ^ (2 * a) * Real.exp (-t / 1)) := by
    filter_upwards [ae_iff.mpr haarPos_Ioi_compl] with t ht
    have ht0 : 0 < t := by simpa using ht
    have hv0 : 0 < 2 * w / t := div_pos h2w ht0
    have hrnn : 0 ≤ rHaar (a + b) w (2 * w / t) := rHaar_nonneg hab hw hv0
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow hrnn 2,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hv0.le _),
      ← ENNReal.ofReal_mul hCnn]
    congr 1
    unfold rHaar
    have hratio : w / (2 * w / t) = t / 2 := by field_simp [hw.ne', ht0.ne']
    have hexp : -w / (2 * w / t) = -(t / 2) := by field_simp [hw.ne', ht0.ne']
    rw [hratio, hexp]
    have hsq_exp : (Real.exp (-(t / 2))) ^ 2 = Real.exp (-t / 1) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hsq_rpow : ((t / 2) ^ (a + b)) ^ 2 = (t / 2) ^ (2 * (a + b)) := by
      rw [sq, ← Real.rpow_add (div_pos ht0 zero_lt_two)]; congr 1; ring
    have hv_split : (2 * w / t) ^ (2 * b) = w ^ (2 * b) * (t / 2) ^ (-(2 * b)) := by
      have heq : 2 * w / t = w * (t / 2)⁻¹ := by field_simp [ht0.ne']
      rw [heq, Real.mul_rpow hw.le (inv_nonneg.mpr (div_pos ht0 zero_lt_two).le),
        Real.inv_rpow (div_pos ht0 zero_lt_two).le, ← Real.rpow_neg (div_pos ht0 zero_lt_two).le]
    have ht_comb : (t / 2) ^ (-(2 * b)) * (t / 2) ^ (2 * (a + b)) = (2 : ℝ) ^ (-(2 * a)) * t ^ (2 * a) := by
      rw [← Real.rpow_add (div_pos ht0 zero_lt_two)]
      have hex : -(2 * b) + 2 * (a + b) = 2 * a := by ring
      rw [hex, Real.div_rpow ht0.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two, mul_comm]
    calc (2 * w / t) ^ (2 * b) * ((Real.Gamma (a + b))⁻¹ * (t / 2) ^ (a + b) * Real.exp (-(t / 2))) ^ 2
        = (Real.Gamma (a + b))⁻¹ ^ 2 * (2 * w / t) ^ (2 * b) * ((t / 2) ^ (a + b)) ^ 2 *
          (Real.exp (-(t / 2))) ^ 2 := by ring
      _ = (Real.Gamma (a + b))⁻¹ ^ 2 * (w ^ (2 * b) * (t / 2) ^ (-(2 * b))) * (t / 2) ^ (2 * (a + b)) *
          Real.exp (-t / 1) := by rw [hv_split, hsq_rpow, hsq_exp]
      _ = (Real.Gamma (a + b))⁻¹ ^ 2 * w ^ (2 * b) * ((t / 2) ^ (-(2 * b)) * (t / 2) ^ (2 * (a + b))) *
          Real.exp (-t / 1) := by ring
      _ = (Real.Gamma (a + b))⁻¹ ^ 2 * w ^ (2 * b) * ((2 : ℝ) ^ (-(2 * a)) * t ^ (2 * a)) *
          Real.exp (-t / 1) := by rw [ht_comb]
      _ = _ := by ring
  rw [lintegral_congr_ae hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_rpow_exp_haarPos (by linarith) zero_lt_one, Real.one_rpow, mul_one,
    ← ENNReal.ofReal_mul hCnn,
    ← ENNReal.ofReal_mul (by
      have hG1 := (Real.Gamma_pos_of_pos hab).le
      have hG2 := (Real.Gamma_pos_of_pos (by linarith : 0 < 2 * a)).le
      have h2 := Real.rpow_nonneg zero_le_two (-(2 * a))
      positivity)]
  congr 1; ring

lemma lintegral_rHaar_moment {a b u : ℝ} (hab : 0 < a + b) (hsub : 0 < a - b) (hu : 0 < u) :
    ∫⁻ w, ENNReal.ofReal (w ^ (2 * b)) * ENNReal.ofReal (rHaar (a + b) u w) ∂haarPos =
      ENNReal.ofReal (Real.Gamma (a - b) / Real.Gamma (a + b)) * ENNReal.ofReal (u ^ (2 * b)) := by
  have hm : Measurable (fun w : ℝ =>
      ENNReal.ofReal (w ^ (2 * b)) * ENNReal.ofReal (rHaar (a + b) u w)) :=
    ((measurable_id'.pow_const (2 * b)).ennreal_ofReal).mul
      ((measurable_curry_left (measurable_rHaar_pair (a + b)) u).ennreal_ofReal)
  conv_lhs => rw [← haarPos_map_div u hu]
  rw [lintegral_map hm (by fun_prop : Measurable fun x : ℝ => u / x)]
  have hCnn : 0 ≤ (Real.Gamma (a + b))⁻¹ * u ^ (2 * b) :=
    mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos hab).le) (Real.rpow_nonneg hu.le _)
  have hcongr : ∀ᵐ t ∂haarPos,
      ENNReal.ofReal ((u / t) ^ (2 * b)) * ENNReal.ofReal (rHaar (a + b) u (u / t)) =
      ENNReal.ofReal ((Real.Gamma (a + b))⁻¹ * u ^ (2 * b)) *
        ENNReal.ofReal (t ^ (a - b) * Real.exp (-t / 1)) := by
    filter_upwards [ae_iff.mpr haarPos_Ioi_compl] with t ht
    have ht0 : 0 < t := by simpa using ht
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (div_pos hu ht0).le _),
      ← ENNReal.ofReal_mul hCnn]
    congr 1
    unfold rHaar
    have hr1 : u / (u / t) = t := by field_simp [hu.ne', ht0.ne']
    have hr2 : -u / (u / t) = -t / 1 := by field_simp [hu.ne', ht0.ne']
    rw [hr1, hr2, Real.div_rpow hu.le ht0.le, div_eq_mul_inv, ← Real.rpow_neg ht0.le]
    have htpow : t ^ (-(2 * b)) * t ^ (a + b) = t ^ (a - b) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    calc u ^ (2 * b) * t ^ (-(2 * b)) * ((Real.Gamma (a + b))⁻¹ * t ^ (a + b) * Real.exp (-t / 1))
        = (Real.Gamma (a + b))⁻¹ * u ^ (2 * b) * (t ^ (-(2 * b)) * t ^ (a + b)) * Real.exp (-t / 1) := by ring
      _ = _ := by rw [htpow]; ring
  rw [lintegral_congr_ae hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_rpow_exp_haarPos hsub zero_lt_one, Real.one_rpow, mul_one,
    ← ENNReal.ofReal_mul hCnn,
    ← ENNReal.ofReal_mul (div_nonneg (Real.Gamma_pos_of_pos hsub).le (Real.Gamma_pos_of_pos hab).le)]
  congr 1; ring

lemma lintegral_RHaar_moment (θ_hat : ℕ → ℝ) (θ_j : ℝ)
    (hγ : ∀ i, 1 ≤ i → 0 < θ_hat i + θ_j) (hsub : ∀ i, 1 ≤ i → 0 < θ_hat i - θ_j) :
    ∀ (k : ℕ), ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 < u →
      ∫⁻ w, ENNReal.ofReal (w ^ (2 * θ_j)) * RHaar (fun i => θ_hat i + θ_j) (k + 1) u w ∂haarPos =
        ENNReal.ofReal C * ENNReal.ofReal (u ^ (2 * θ_j))
  | 0 => by
    refine ⟨Real.Gamma (θ_hat 1 - θ_j) / Real.Gamma (θ_hat 1 + θ_j),
      div_pos (Real.Gamma_pos_of_pos (hsub 1 le_rfl)) (Real.Gamma_pos_of_pos (hγ 1 le_rfl)),
      fun u hu => ?_⟩
    exact lintegral_rHaar_moment (hγ 1 le_rfl) (hsub 1 le_rfl) hu
  | k + 1 => by
    have : SigmaFinite haarPos := sigmaFinite_haarPos
    obtain ⟨C', hC', hIH⟩ := lintegral_RHaar_moment θ_hat θ_j hγ hsub k
    let cstep : ℝ := Real.Gamma (θ_hat (k + 2) - θ_j) / Real.Gamma (θ_hat (k + 2) + θ_j)
    have hcstep : 0 < cstep :=
      div_pos (Real.Gamma_pos_of_pos (hsub (k + 2) (by omega))) (Real.Gamma_pos_of_pos (hγ (k + 2) (by omega)))
    refine ⟨cstep * C', mul_pos hcstep hC', fun u hu => ?_⟩
    simp only [RHaar]
    have hpull : ∀ w : ℝ, ENNReal.ofReal (w ^ (2 * θ_j)) *
        (∫⁻ z, RHaar (fun i => θ_hat i + θ_j) (k + 1) u z *
          ENNReal.ofReal (rHaar (θ_hat (k + 2) + θ_j) z w) ∂haarPos) =
        ∫⁻ z, RHaar (fun i => θ_hat i + θ_j) (k + 1) u z *
          (ENNReal.ofReal (w ^ (2 * θ_j)) * ENNReal.ofReal (rHaar (θ_hat (k + 2) + θ_j) z w)) ∂haarPos := by
      intro w
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun z => by ring
    simp_rw [hpull]
    have hm : Measurable (fun p : ℝ × ℝ =>
        RHaar (fun i => θ_hat i + θ_j) (k + 1) u p.2 *
          (ENNReal.ofReal (p.1 ^ (2 * θ_j)) * ENNReal.ofReal (rHaar (θ_hat (k + 2) + θ_j) p.2 p.1))) :=
      ((measurable_curry_left (measurable_RHaar _ (k + 1)) u).comp measurable_snd).mul
        ((((measurable_fst.pow_const (2 * θ_j)).ennreal_ofReal)).mul
          (((measurable_rHaar_pair _).comp (measurable_snd.prodMk measurable_fst)).ennreal_ofReal))
    rw [lintegral_lintegral_swap hm.aemeasurable]
    have hinner : ∀ᵐ z ∂haarPos,
        ∫⁻ w, RHaar (fun i => θ_hat i + θ_j) (k + 1) u z *
          (ENNReal.ofReal (w ^ (2 * θ_j)) * ENNReal.ofReal (rHaar (θ_hat (k + 2) + θ_j) z w)) ∂haarPos =
        ENNReal.ofReal cstep * (ENNReal.ofReal (z ^ (2 * θ_j)) * RHaar (fun i => θ_hat i + θ_j) (k + 1) u z) := by
      filter_upwards [ae_iff.mpr haarPos_Ioi_compl] with z hz
      have hz0 : 0 < z := by simpa using hz
      have hm_w : Measurable (fun w : ℝ =>
          ENNReal.ofReal (w ^ (2 * θ_j)) * ENNReal.ofReal (rHaar (θ_hat (k + 2) + θ_j) z w)) :=
        ((measurable_id'.pow_const (2 * θ_j)).ennreal_ofReal).mul
          ((measurable_curry_left (measurable_rHaar_pair _) z).ennreal_ofReal)
      rw [lintegral_const_mul _ hm_w, lintegral_rHaar_moment (hγ (k + 2) (by omega)) (hsub (k + 2) (by omega)) hz0]
      ring
    rw [lintegral_congr_ae hinner, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hIH u hu,
      ← mul_assoc, ← ENNReal.ofReal_mul hcstep.le]

lemma lintegral_RHaar_sq_lt_top (θ_hat : ℕ → ℝ) (θ_j : ℝ)
    (hγ : ∀ i, 1 ≤ i → 0 < θ_hat i + θ_j)
    (hcond : ∀ i, 1 ≤ i → θ_j - θ_hat i < 0 ∧ 0 < θ_hat i)
    (u : ℝ) (hu : 0 < u) :
    ∀ (k : ℕ), ∫⁻ v, ENNReal.ofReal (v ^ (2 * θ_j)) *
      (RHaar (fun i => θ_hat i + θ_j) (k + 1) u v) ^ (2 : ℝ) ∂haarPos < ⊤
  | 0 => by
    simp only [RHaar]
    rw [lintegral_rHaar_sq (hcond 1 le_rfl).2 (hγ 1 le_rfl) hu]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  | k + 1 => by
    have : SigmaFinite haarPos := sigmaFinite_haarPos
    have hprob := lintegral_RHaar_eq_one (fun i => θ_hat i + θ_j) hγ k u hu
    have hpt : ∀ v : ℝ,
        ENNReal.ofReal (v ^ (2 * θ_j)) * (RHaar (fun i => θ_hat i + θ_j) (k + 2) u v) ^ (2 : ℝ) ≤
        ∫⁻ w, RHaar (fun i => θ_hat i + θ_j) (k + 1) u w *
          (ENNReal.ofReal (v ^ (2 * θ_j)) * (ENNReal.ofReal (rHaar (θ_hat (k + 2) + θ_j) w v)) ^ (2 : ℝ))
          ∂haarPos := by
      intro v
      simp only [RHaar]
      have hj := lintegral_sq_le_of_prob
        (measurable_curry_left (measurable_RHaar (fun i => θ_hat i + θ_j) (k + 1)) u)
        ((measurable_curry_right (measurable_rHaar_pair (θ_hat (k + 2) + θ_j)) v).ennreal_ofReal) hprob
      calc ENNReal.ofReal (v ^ (2 * θ_j)) *
            (∫⁻ w, RHaar (fun i => θ_hat i + θ_j) (k + 1) u w *
              ENNReal.ofReal (rHaar (θ_hat (k + 2) + θ_j) w v) ∂haarPos) ^ (2 : ℝ)
          ≤ ENNReal.ofReal (v ^ (2 * θ_j)) *
            ∫⁻ w, RHaar (fun i => θ_hat i + θ_j) (k + 1) u w *
              (ENNReal.ofReal (rHaar (θ_hat (k + 2) + θ_j) w v)) ^ (2 : ℝ) ∂haarPos := by gcongr
        _ = ∫⁻ w, RHaar (fun i => θ_hat i + θ_j) (k + 1) u w *
              (ENNReal.ofReal (v ^ (2 * θ_j)) * (ENNReal.ofReal (rHaar (θ_hat (k + 2) + θ_j) w v)) ^ (2 : ℝ))
              ∂haarPos := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_congr fun w => by ring
    have hm : Measurable (fun p : ℝ × ℝ =>
        RHaar (fun i => θ_hat i + θ_j) (k + 1) u p.2 *
          (ENNReal.ofReal (p.1 ^ (2 * θ_j)) * (ENNReal.ofReal (rHaar (θ_hat (k + 2) + θ_j) p.2 p.1)) ^ (2 : ℝ))) :=
      ((measurable_curry_left (measurable_RHaar _ (k + 1)) u).comp measurable_snd).mul
        (((measurable_fst.pow_const (2 * θ_j)).ennreal_ofReal).mul
          ((((measurable_rHaar_pair _).comp (measurable_snd.prodMk measurable_fst)).ennreal_ofReal).pow_const (2 : ℝ)))
    let csq : ℝ := (Real.Gamma (θ_hat (k + 2) + θ_j))⁻¹ ^ 2 * (2 : ℝ) ^ (-(2 * θ_hat (k + 2))) *
      Real.Gamma (2 * θ_hat (k + 2))
    have hinner : ∀ᵐ w ∂haarPos,
        ∫⁻ v, RHaar (fun i => θ_hat i + θ_j) (k + 1) u w *
          (ENNReal.ofReal (v ^ (2 * θ_j)) * (ENNReal.ofReal (rHaar (θ_hat (k + 2) + θ_j) w v)) ^ (2 : ℝ))
          ∂haarPos =
        ENNReal.ofReal csq * (ENNReal.ofReal (w ^ (2 * θ_j)) * RHaar (fun i => θ_hat i + θ_j) (k + 1) u w) := by
      filter_upwards [ae_iff.mpr haarPos_Ioi_compl] with w hw
      have hw0 : 0 < w := by simpa using hw
      have hm_v : Measurable (fun v : ℝ =>
          ENNReal.ofReal (v ^ (2 * θ_j)) * (ENNReal.ofReal (rHaar (θ_hat (k + 2) + θ_j) w v)) ^ (2 : ℝ)) :=
        ((measurable_id'.pow_const (2 * θ_j)).ennreal_ofReal).mul
          (((measurable_curry_left (measurable_rHaar_pair _) w).ennreal_ofReal).pow_const (2 : ℝ))
      rw [lintegral_const_mul _ hm_v, lintegral_rHaar_sq (hcond (k + 2) (by omega)).2 (hγ (k + 2) (by omega)) hw0]
      dsimp only [csq]; ring
    obtain ⟨C, _, hmom⟩ := lintegral_RHaar_moment θ_hat θ_j hγ (fun i hi => by linarith [(hcond i hi).1]) k
    calc ∫⁻ v, ENNReal.ofReal (v ^ (2 * θ_j)) * (RHaar (fun i => θ_hat i + θ_j) (k + 2) u v) ^ (2 : ℝ) ∂haarPos
        ≤ ∫⁻ v, ∫⁻ w, RHaar (fun i => θ_hat i + θ_j) (k + 1) u w *
            (ENNReal.ofReal (v ^ (2 * θ_j)) * (ENNReal.ofReal (rHaar (θ_hat (k + 2) + θ_j) w v)) ^ (2 : ℝ))
            ∂haarPos ∂haarPos := lintegral_mono hpt
      _ = ∫⁻ w, ∫⁻ v, RHaar (fun i => θ_hat i + θ_j) (k + 1) u w *
            (ENNReal.ofReal (v ^ (2 * θ_j)) * (ENNReal.ofReal (rHaar (θ_hat (k + 2) + θ_j) w v)) ^ (2 : ℝ))
            ∂haarPos ∂haarPos := lintegral_lintegral_swap hm.aemeasurable
      _ = ENNReal.ofReal csq *
            ∫⁻ w, ENNReal.ofReal (w ^ (2 * θ_j)) * RHaar (fun i => θ_hat i + θ_j) (k + 1) u w ∂haarPos := by
          rw [lintegral_congr_ae hinner, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal csq * (ENNReal.ofReal C * ENNReal.ofReal (u ^ (2 * θ_j))) := by rw [hmom u hu]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

theorem prove_claim_7 : claim_7 := by
  intro N hN θ_hat θ hγ hcond y0 hy0 n hn
  cases n with
  | zero => omega
  | succ k =>
    let f : (Fin N → ℝ) → ℝ := fun y =>
      muLebDensity N θ_hat θ (k + 1) y0 y / PsiFunc N θ y * ∏ i : Fin N, y i
    have hf_meas : Measurable f := by
      have hmu : Measurable (fun y : Fin N → ℝ => muLebDensity N θ_hat θ (k + 1) y0 y) :=
        (ENNReal.measurable_toReal.comp (measurable_curry_left (measurable_muHaarDensity N θ_hat θ (k + 1)) y0)).mul
          (Finset.measurable_prod Finset.univ fun i _ => (measurable_pi_apply i).inv)
      have hpsi : Measurable (fun y : Fin N → ℝ => PsiFunc N θ y) :=
        (Finset.measurable_prod Finset.univ fun i _ => (measurable_pi_apply i).pow_const (-θ i)).mul
          (measurable_wfunc N θ)
      have hprod : Measurable (fun y : Fin N → ℝ => ∏ i : Fin N, y i) :=
        Finset.measurable_prod Finset.univ fun i _ => measurable_pi_apply i
      exact (hmu.div hpsi).mul hprod
    rw [memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable]
    refine ⟨(hf_meas.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hpt : ∀ᵐ y ∂(haarProd N),
        ‖f y ^ 2‖ₑ ≤ ENNReal.ofReal ((wfunc N θ y0)⁻¹ ^ 2) *
          ∏ j : Fin N, (ENNReal.ofReal (y j ^ (2 * θ j)) *
            (RHaar (fun i => θ_hat i + θ j) (k + 1) (y0 j) (y j)) ^ (2 : ℝ)) := by
      filter_upwards [haarProd_pos_ae N] with y hy
      have hwy : 0 < wfunc N θ y := wfunc_pos hN θ hy
      have hwy0 : 0 < wfunc N θ y0 := wfunc_pos hN θ hy0
      have hprod_cancel : (∏ i : Fin N, (y i)⁻¹) * (∏ i : Fin N, y i) = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun i _ => inv_mul_cancel₀ (hy i).ne'
      have hpsi_pos : 0 < PsiFunc N θ y :=
        mul_pos (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hy i) _) hwy
      have hf_eq : f y = (muHaarDensity N θ_hat θ (k + 1) y0 y).toReal *
          ((wfunc N θ y)⁻¹ * ∏ i : Fin N, (y i) ^ (θ i)) := by
        dsimp only [f, muLebDensity, PsiFunc]
        have hinv_prod : (∏ i : Fin N, (y i) ^ (-θ i))⁻¹ = ∏ i : Fin N, (y i) ^ (θ i) := by
          rw [← Finset.prod_inv_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← Real.rpow_neg (hy i).le, neg_neg]
        calc (muHaarDensity N θ_hat θ (k + 1) y0 y).toReal * (∏ i : Fin N, (y i)⁻¹) /
              ((∏ i : Fin N, (y i) ^ (-θ i)) * wfunc N θ y) * (∏ i : Fin N, y i)
            = (muHaarDensity N θ_hat θ (k + 1) y0 y).toReal * ((∏ i : Fin N, (y i)⁻¹) * (∏ i : Fin N, y i)) *
              ((∏ i : Fin N, (y i) ^ (-θ i))⁻¹ * (wfunc N θ y)⁻¹) := by ring
          _ = _ := by rw [hprod_cancel, hinv_prod]; ring
      have hf_nn : 0 ≤ f y := by
        rw [hf_eq]
        exact mul_nonneg ENNReal.toReal_nonneg
          (mul_nonneg (inv_nonneg.mpr hwy.le) (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (hy i) _).le))
      have hnorm : ‖f y ^ 2‖ₑ = (ENNReal.ofReal (f y)) ^ (2 : ℝ) := by
        rw [Real.eNorm_eq_ofReal (sq_nonneg _), ENNReal.ofReal_pow hf_nn 2, ENNReal.rpow_two]
      rw [hnorm]
      have hfy_le : ENNReal.ofReal (f y) ≤
          ENNReal.ofReal (wfunc N θ y0)⁻¹ *
            (∏ j : Fin N, ENNReal.ofReal ((y j) ^ (θ j))) *
            pHaarDensity N θ_hat θ (k + 1) y0 y := by
        rw [hf_eq, ENNReal.ofReal_mul ENNReal.toReal_nonneg]
        calc ENNReal.ofReal (muHaarDensity N θ_hat θ (k + 1) y0 y).toReal *
              ENNReal.ofReal ((wfunc N θ y)⁻¹ * ∏ i : Fin N, (y i) ^ (θ i))
            ≤ muHaarDensity N θ_hat θ (k + 1) y0 y *
              ENNReal.ofReal ((wfunc N θ y)⁻¹ * ∏ i : Fin N, (y i) ^ (θ i)) := by
              gcongr; exact ENNReal.ofReal_toReal_le
          _ = ENNReal.ofReal (wfunc N θ y / wfunc N θ y0) * pHaarDensity N θ_hat θ (k + 1) y0 y *
              (ENNReal.ofReal (wfunc N θ y)⁻¹ * ∏ j : Fin N, ENNReal.ofReal ((y j) ^ (θ j))) := by
              rw [muHaarDensity_eq_ratio_mul_pHaarDensity hN θ_hat θ k y0 y hy0 hy,
                ENNReal.ofReal_mul (inv_nonneg.mpr hwy.le),
                ENNReal.ofReal_prod_of_nonneg (fun j _ => (Real.rpow_pos_of_pos (hy j) _).le)]
          _ = (ENNReal.ofReal (wfunc N θ y / wfunc N θ y0) * ENNReal.ofReal (wfunc N θ y)⁻¹) *
              (∏ j : Fin N, ENNReal.ofReal ((y j) ^ (θ j))) * pHaarDensity N θ_hat θ (k + 1) y0 y := by ring
          _ = ENNReal.ofReal (wfunc N θ y0)⁻¹ * (∏ j : Fin N, ENNReal.ofReal ((y j) ^ (θ j))) *
              pHaarDensity N θ_hat θ (k + 1) y0 y := by
              rw [← ENNReal.ofReal_mul (div_nonneg hwy.le hwy0.le)]
              have hc : (wfunc N θ y / wfunc N θ y0) * (wfunc N θ y)⁻¹ = (wfunc N θ y0)⁻¹ := by
                field_simp [hwy.ne', hwy0.ne']
              rw [hc]
      have hfy_le2 : ENNReal.ofReal (f y) ≤
          ENNReal.ofReal (wfunc N θ y0)⁻¹ *
            ∏ j : Fin N, (ENNReal.ofReal ((y j) ^ (θ j)) * RHaar (fun i => θ_hat i + θ j) (k + 1) (y0 j) (y j)) := by
        calc ENNReal.ofReal (f y)
            ≤ ENNReal.ofReal (wfunc N θ y0)⁻¹ * (∏ j : Fin N, ENNReal.ofReal ((y j) ^ (θ j))) *
              ∏ j : Fin N, RHaar (fun i => θ_hat i + θ j) (k + 1) (y0 j) (y j) := by
              calc _ ≤ _ := hfy_le
                _ ≤ _ := by gcongr; exact pHaarDensity_le_prod_RHaar θ_hat θ hγ k y0 y hy0 hy
          _ = ENNReal.ofReal (wfunc N θ y0)⁻¹ *
              ∏ j : Fin N, (ENNReal.ofReal ((y j) ^ (θ j)) * RHaar (fun i => θ_hat i + θ j) (k + 1) (y0 j) (y j)) := by
              rw [mul_assoc, Finset.prod_mul_distrib]
      have hsq := ENNReal.rpow_le_rpow hfy_le2 (by norm_num : (0 : ℝ) ≤ 2)
      refine le_trans hsq (le_of_eq ?_)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.rpow_two, ENNReal.rpow_two, ← ENNReal.ofReal_pow (inv_nonneg.mpr hwy0.le) 2,
        ← Finset.prod_pow]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [mul_pow, ← ENNReal.ofReal_pow (Real.rpow_pos_of_pos (hy j) _).le 2, ENNReal.rpow_two]
      congr 2
      rw [sq, ← Real.rpow_add (hy j)]
      congr 1; ring
    have hfm : ∀ j : Fin N, Measurable (fun v : ℝ =>
        ENNReal.ofReal (v ^ (2 * θ j)) *
          (RHaar (fun i => θ_hat i + θ j) (k + 1) (y0 j) v) ^ (2 : ℝ)) := fun j =>
      ((measurable_id'.pow_const (2 * θ j)).ennreal_ofReal).mul
        ((measurable_curry_left (measurable_RHaar _ (k + 1)) (y0 j)).pow_const (2 : ℝ))
    calc ∫⁻ y, ‖f y ^ 2‖ₑ ∂(haarProd N)
        ≤ ∫⁻ y, ENNReal.ofReal ((wfunc N θ y0)⁻¹ ^ 2) *
            ∏ j : Fin N, (ENNReal.ofReal (y j ^ (2 * θ j)) *
              (RHaar (fun i => θ_hat i + θ j) (k + 1) (y0 j) (y j)) ^ (2 : ℝ)) ∂(haarProd N) :=
          lintegral_mono_ae hpt
      _ = ENNReal.ofReal ((wfunc N θ y0)⁻¹ ^ 2) *
            ∏ j : Fin N, ∫⁻ v, ENNReal.ofReal (v ^ (2 * θ j)) *
              (RHaar (fun i => θ_hat i + θ j) (k + 1) (y0 j) v) ^ (2 : ℝ) ∂haarPos := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_prod_haarProd N _ hfm]
      _ < ⊤ := by
          refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
          exact ENNReal.prod_lt_top fun j _ =>
            lintegral_RHaar_sq_lt_top θ_hat (θ j) (fun i hi => hγ i hi j) (fun i hi => hcond i hi j) (y0 j) (hy0 j) k

/-! ### 6. Non-intersecting lattice paths and geometric RSK (Proposition 2.5) -/

def pathCoord (r : ℕ) {L : ℕ} (steps : Fin L → Bool) (t : Fin (L + 1)) : ℕ × ℕ :=
  (1 + (Finset.univ.filter (fun s : Fin L => s.1 < t.1 ∧ steps s = true)).card,
   r + (Finset.univ.filter (fun s : Fin L => s.1 < t.1 ∧ steps s = false)).card)

def pathVertices (r : ℕ) {L : ℕ} (steps : Fin L → Bool) : Finset (ℕ × ℕ) :=
  Finset.univ.image (pathCoord r steps)

noncomputable def pathWeight (d : ℕ → ℕ → ℝ) (r : ℕ) {L : ℕ} (steps : Fin L → Bool) : ℝ :=
  ∏ t : Fin (L + 1), d (pathCoord r steps t).1 (pathCoord r steps t).2

def NonIntersectingPaths (n k l : ℕ) (s : Fin l → (Fin ((n - 1) + (k - l)) → Bool)) : Prop :=
  (∀ r : Fin l, (Finset.univ.filter (fun t => s r t = true)).card = n - 1) ∧
  (∀ r₁ r₂ : Fin l, r₁ ≠ r₂ → Disjoint (pathVertices (r₁.1 + 1) (s r₁)) (pathVertices (r₂.1 + 1) (s r₂)))

noncomputable def tauPath (d : ℕ → ℕ → ℝ) (n k l : ℕ) : ℝ :=
  if l = 0 then 1
  else
    letI : DecidablePred (NonIntersectingPaths n k l) := Classical.decPred _
    ∑ p : {s : Fin l → (Fin ((n - 1) + (k - l)) → Bool) // NonIntersectingPaths n k l s},
      ∏ r : Fin l, pathWeight d (r.1 + 1) (p.1 r)

noncomputable def pathArrayP (d : ℕ → ℕ → ℝ) (n k l : ℕ) : ℝ :=
  tauPath d n k l / tauPath d n k (l - 1)

/-- Proposition 2.5 (NYrecprop): equality of non-intersecting lattice path array P_{n,N}(d^{[1,n]})
and iterated geometric row insertion into the empty array. -/
def claim_1 : Prop :=
  ∀ (n N : ℕ), 1 ≤ n → 1 ≤ N →
    ∀ (d : ℕ → ℕ → ℝ), (∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ N → 0 < d i j) →
      ∀ (k l : ℕ), 1 ≤ l → l ≤ k → k ≤ N → l ≤ n →
        pathArrayP d n k l = gRSKEmptyIter d n k l

/-! ### 7. Asymptotic limit of geometric RSK from scaled Whittaker initial data (Lemma 5.5) -/

noncomputable def gRSKStepB (z : ℕ → ℕ → ℝ) (b : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | 1 => b
  | l + 2 => rowInsertB (l + 1) (fun k => z k (l + 1)) (gRSKStepB z b (l + 1))

noncomputable def gRSKStep (z : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (k l : ℕ) : ℝ :=
  if 1 ≤ l ∧ l ≤ k then rowInsertXi l (fun r => z r l) (gRSKStepB z b l) k else 0

noncomputable def gRSKIter (z0 : ℕ → ℕ → ℝ) (d : ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0 => z0
  | m + 1 => gRSKStep (gRSKIter z0 d m) (d (m + 1))

noncomputable def rhoShift (k l : ℕ) : ℝ :=
  ((k : ℝ) - 1) / 2 - (l : ℝ) + 1

noncomputable def initArrFromT (N : ℕ) (M : ℝ) (t : TriArray N) (k l : ℕ) : ℝ :=
  if h : 1 ≤ l ∧ l ≤ k ∧ k ≤ N then
    Real.exp (triGet t (k - 1) (l - 1) (by omega) (by omega) - M * rhoShift k l)
  else 0

/-- Lemma 5.5 (M-lim13-lm): limit of z_{k, m+1}(m) as M -> infty and t -> t^0 within W(0),
where t^0 is the unique maximizer of F_0 on W(0) from Lemma 5.4. -/
def claim_9 : Prop :=
  ∀ (N : ℕ), 1 ≤ N →
    ∃ t0 : TriArray N,
      t0 ∈ W0 N ∧ IsMaxOn (F0 N) (W0 N) t0 ∧
      (∀ t ∈ W0 N, IsMaxOn (F0 N) (W0 N) t → t = t0) ∧
      ∀ (n m k : ℕ), 1 ≤ m + 1 → m + 1 ≤ k → k ≤ N → m < n →
        ∀ (d : ℕ → ℕ → ℝ), (∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ N → 0 < d i j) →
          Filter.Tendsto
            (fun p : ℝ × TriArray N => gRSKIter (initArrFromT N p.1 p.2) d m k (m + 1))
            (atTop ×ˢ nhdsWithin t0 (W0 N))
            (nhds (if k = m + 1 then (1 : ℝ) else 0))

/-! ### 8. Weak convergence from scaled Whittaker initial data to empty initial array (Proposition 5.3) -/

abbrev CoordIdx (n N : ℕ) : Type :=
  {p : ℕ × ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ n ∧ 1 ≤ p.2.2 ∧ p.2.2 ≤ p.2.1 ∧ p.2.1 ≤ N ∧ p.2.2 ≤ p.1}

abbrev PosCoords (n N : ℕ) : Type :=
  {x : CoordIdx n N → ℝ // ∀ i, 0 < x i}

noncomputable def weightMeasure (n N : ℕ) (θ_hat : ℕ → ℝ) (θ : Fin N → ℝ)
    (hγ : ∀ i, 1 ≤ i → ∀ j : Fin N, 0 < θ_hat i + θ j) : Measure (Fin n × Fin N → ℝ) :=
  letI : ∀ p : Fin n × Fin N, IsProbabilityMeasure (invGammaMeasure (θ_hat (p.1.1 + 1) + θ p.2)) :=
    fun p => isProbabilityMeasure_invGamma (hγ (p.1.1 + 1) (Nat.succ_pos _) p.2)
  Measure.pi (fun p : Fin n × Fin N => invGammaMeasure (θ_hat (p.1.1 + 1) + θ p.2))

def weightMat {n N : ℕ} (w : Fin n × Fin N → ℝ) (i j : ℕ) : ℝ :=
  if hi : 1 ≤ i ∧ i ≤ n then
    if hj : 1 ≤ j ∧ j ≤ N then
      w (⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩)
    else 1
  else 1

def triRowToArr {N : ℕ} (z : TriRow N) (k l : ℕ) : ℝ :=
  if hk : 1 ≤ k ∧ k ≤ N then
    if hl : 1 ≤ l ∧ l ≤ k then
      triGet z (k - 1) (l - 1) (by omega) (by omega)
    else 0
  else 0

noncomputable def y0M (N : ℕ) (M : ℝ) : Fin N → ℝ :=
  fun j => Real.exp (-M * rhoShift N (j.1 + 1))

/-- Proposition 5.3 (M-lim-pr): convergence of expectations from scaled Whittaker initial data
to the empty initial array dynamics. -/
def claim_10 : Prop :=
  ∀ (N n : ℕ), 1 ≤ N → 1 ≤ n →
    ∀ (θ_hat : ℕ → ℝ) (θ : Fin N → ℝ),
      ∀ (hγ : ∀ i, 1 ≤ i → ∀ j : Fin N, 0 < θ_hat i + θ j),
        ∀ (f : PosCoords n N → ℝ), Continuous f → (∃ B : ℝ, ∀ x : PosCoords n N, |f x| ≤ B) →
          let fExt : (CoordIdx n N → ℝ) → ℝ := fun x =>
            letI : Decidable (∀ i, 0 < x i) := Classical.propDecidable _
            if hx : ∀ i, 0 < x i then f ⟨x, hx⟩ else 0
          Filter.Tendsto
            (fun M : ℝ =>
              ∫ z, (∫ w, fExt (fun p => gRSKIter (triRowToArr z) (weightMat w) p.1.1 p.1.2.1 p.1.2.2)
                ∂(weightMeasure n N θ_hat θ hγ)) ∂(Kbarker N θ (y0M N M)))
            atTop
            (nhds (∫ w, fExt (fun p => gRSKEmptyIter (weightMat w) p.1.1 p.1.2.1 p.1.2.2)
              ∂(weightMeasure n N θ_hat θ hγ)))

end Audit.A3546

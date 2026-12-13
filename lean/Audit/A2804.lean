import Mathlib

set_option autoImplicit false

namespace Audit.A2804

open MeasureTheory Filter Topology Complex Real
open scoped BigOperators ENNReal

/-! Formalization of selected conclusions from arXiv:1302.6445
(Graphical functions and single-valued multiple polylogarithms, O. Schnetz). -/

/-- Completion predicate for Lemma 3.18 (Definition 3.17):
`w'` on `Option V` (`none` is infinity, `some v` is `v`) completes the weighted graph `w` on `V`
with distinguished vertices `v0`, `v1`, `vz` in dimension `d > 2`. -/
def IsGraphCompletion {V : Type} [Fintype V] [DecidableEq V]
    (d : ℝ) (v0 v1 vz : V) (w : V → V → ℝ) (w' : Option V → Option V → ℝ) : Prop :=
  (∀ a b, w' a b = w' b a) ∧
  (∀ a, w' a a = 0) ∧
  (∀ u v : V, ¬((u = v0 ∧ v = v1) ∨ (u = v1 ∧ v = v0)) → w' (some u) (some v) = w u v) ∧
  (∀ v : V, v ≠ v0 → v ≠ v1 → v ≠ vz → ∑ u : Option V, w' (some v) u = 2 * d / (d - 2)) ∧
  (∑ u : Option V, w' (some v0) u = 0) ∧
  (∑ u : Option V, w' (some v1) u = 0) ∧
  (∑ u : Option V, w' (some vz) u = 0) ∧
  (∑ u : Option V, w' none u = 0)

/-- Lemma 3.18: Unique completion of a graph with three labeled vertices `0, 1, z`
and integrality of completed weights in dimensions 3 and 4. -/
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (v0 v1 vz : V),
    v0 ≠ v1 → v0 ≠ vz → v1 ≠ vz →
    ∀ (w : V → V → ℝ), (∀ u v, w u v = w v u) → (∀ u, w u u = 0) →
      (∀ (d : ℝ), 2 < d → ∃! w' : Option V → Option V → ℝ, IsGraphCompletion d v0 v1 vz w w') ∧
      (∀ (d : ℝ), (d = 3 ∨ d = 4) → (∀ u v, ∃ k : ℤ, w u v = k) →
        ∀ w' : Option V → Option V → ℝ, IsGraphCompletion d v0 v1 vz w w' →
          ∀ a b, ∃ k : ℤ, w' a b = k)

/-- First standard basis vector `e_1 = (1, 0, ..., 0)` in `ℝ^d`. -/
noncomputable def vecE1 (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d => if i.val = 0 then (1 : ℝ) else 0)

/-- Embedding of `z ∈ ℂ` into `ℝ^d` (Eq. 3.3). -/
noncomputable def vecEmb (d : ℕ) (z : ℂ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d =>
    if i.val = 0 then z.re
    else if i.val = 1 then z.im
    else 0)

/-- Sequential graphical function `f_2^{(lam)}(z)` in dimension `d = 2*lam + 2` (Def 3.1, Ex 3.2). -/
noncomputable def f2Graphical (lam : ℕ) (z : ℂ) : ℝ :=
  (1 / Real.pi ^ (lam + 1)) *
    ∫ x : EuclideanSpace ℝ (Fin (2 * lam + 2)),
      1 / (‖x‖ ^ (2 * lam) *
           ‖x - vecE1 (2 * lam + 2)‖ ^ (2 * lam) *
           ‖x - vecEmb (2 * lam + 2) z‖ ^ (2 * lam))

/-- Example 3.10 (Closed form of `f_2^{(2)}`): for `lam = 2` (`d = 6`),
`f_2^{(2)}(z) = 1 / (z * conj z * (z - 1) * (conj z - 1))`. -/
def claim_2 : Prop :=
  ∀ z : ℂ, z ≠ 0 → z ≠ 1 →
    (f2Graphical 2 z : ℂ) = 1 / (z * star z * (z - 1) * (star z - 1))

/-- Example 3.10 (Closed form of `f_2^{(3)}`, as printed): for `lam = 3` (`d = 8`),
`f_2^{(3)}(z) = (2 z conj z - z - conj z + 2) / (2 (z conj z (z - 1) (conj z - 1))^2)`. -/
def claim_3 : Prop :=
  ∀ z : ℂ, z ≠ 0 → z ≠ 1 →
    (f2Graphical 3 z : ℂ) =
      (2 * z * star z - z - star z + 2) /
        (2 * (z * star z * (z - 1) * (star z - 1)) ^ 2)

/-- Complex counterpart coordinate `r * exp(i * phi_1)` from `x ∈ ℝ^d` (`d ≥ 3`). -/
noncomputable def toComplexCoord {d : ℕ} (hd : 3 ≤ d) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.mk (x ⟨0, by omega⟩) (Real.sqrt (‖x‖ ^ 2 - (x ⟨0, by omega⟩) ^ 2))

/-- Lemma 3.34 (as printed, for all integer `d ≥ 3`). -/
def claim_4 : Prop :=
  ∀ (d : ℕ) (hd : 3 ≤ d) (f : EuclideanSpace ℝ (Fin d) → ℝ) (fC : ℂ → ℝ),
    Integrable f →
    (∀ z : ℂ, fC (star z) = fC z) →
    (∀ x : EuclideanSpace ℝ (Fin d), f x = fC (toComplexCoord hd x)) →
    (((1 / Real.pi ^ ((d : ℝ) / 2)) * ∫ x : EuclideanSpace ℝ (Fin d), f x : ℝ) : ℂ) =
      (1 / ((2 * Complex.I) ^ (d - 2) * (Real.sqrt Real.pi : ℂ) *
        (Real.Gamma (((d : ℝ) - 1) / 2) : ℂ))) *
        ∫ z : ℂ, (fC z : ℂ) * (z - star z) ^ (d - 2)

/-- Proposition 5.2: One-vertex two-dimensional disk integrals. -/
def claim_5 : Prop :=
  (∀ (a : ℂ) (R : ℝ), ‖a‖ < R →
    (1 / (Real.pi : ℂ)) * (∫ x in Metric.ball (0 : ℂ) R, 1 / (x - a)) = -star a) ∧
  (∀ (a b : ℂ), a ≠ b →
    (fun R : ℝ =>
      (1 / (Real.pi : ℂ)) * (∫ x in Metric.ball (0 : ℂ) R, 1 / ((x - a) * (star x - star b))) -
        (Real.log (R ^ 2 / ‖a - b‖ ^ 2) : ℂ)) =O[Filter.atTop]
      (fun R : ℝ => (R ^ 2)⁻¹))

/-! ## Proof of claim_1 (Lemma 3.18) -/

private lemma even_sum_symm_zero_diag {α : Type*} [DecidableEq α]
    (s : Finset α) (M : α → α → ℤ) (hsym : ∀ a b, M a b = M b a) (hdiag : ∀ a, M a a = 0) :
    Even (∑ a ∈ s, ∑ b ∈ s, M a b) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    have hstep : ∑ a ∈ insert x s, ∑ b ∈ insert x s, M a b =
        (∑ a ∈ s, ∑ b ∈ s, M a b) + 2 * (∑ b ∈ s, M x b) := by
      rw [Finset.sum_insert hx]
      simp_rw [Finset.sum_insert hx]
      rw [hdiag x, zero_add, Finset.sum_add_distrib]
      have hswap : ∑ a ∈ s, M a x = ∑ b ∈ s, M x b :=
        Finset.sum_congr rfl fun a _ => hsym a x
      linarith
    rw [hstep]
    exact ih.add (even_two_mul _)

theorem prove_claim_1 : claim_1 := by
  intro V _ _ v0 v1 vz h01 h0z h1z w hsym hdiag
  let deg : V → ℝ := fun v => ∑ u : V, w v u
  let n0 : ℝ := ∑ v : V, if v = v1 then 0 else w v0 v
  let n1 : ℝ := ∑ v : V, if v = v0 then 0 else w v1 v
  let einf : ℝ → V → ℝ := fun d v =>
    if v = v0 ∨ v = v1 then 0
    else if v = vz then -deg vz
    else 2 * d / (d - 2) - deg v
  let ninf : ℝ → ℝ := fun d => ∑ v : V, einf d v
  let nu01 : ℝ → ℝ := fun d => (-n0 - n1 + ninf d) / 2
  let nu0inf : ℝ → ℝ := fun d => (-n0 + n1 - ninf d) / 2
  let nu1inf : ℝ → ℝ := fun d => (n0 - n1 - ninf d) / 2
  let constr : ℝ → Option V → Option V → ℝ := fun d a b =>
    match a, b with
    | none, none => 0
    | none, some v =>
      if v = v0 then nu0inf d
      else if v = v1 then nu1inf d
      else einf d v
    | some v, none =>
      if v = v0 then nu0inf d
      else if v = v1 then nu1inf d
      else einf d v
    | some u, some v =>
      if (u = v0 ∧ v = v1) ∨ (u = v1 ∧ v = v0) then nu01 d
      else w u v
  have hconstr_is : ∀ d : ℝ, 2 < d → IsGraphCompletion d v0 v1 vz w (constr d) := by
    intro d hd
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b
      cases a <;> cases b
      · rfl
      · rfl
      · rfl
      · rename_i u v
        dsimp only [constr]
        by_cases h : (u = v0 ∧ v = v1) ∨ (u = v1 ∧ v = v0)
        · have h' : (v = v0 ∧ u = v1) ∨ (v = v1 ∧ u = v0) := by tauto
          simp [h, h']
        · have h' : ¬((v = v0 ∧ u = v1) ∨ (v = v1 ∧ u = v0)) := by tauto
          simp [h, h', hsym u v]
    · intro a
      cases a with
      | none => rfl
      | some u =>
        dsimp only [constr]
        have h : ¬((u = v0 ∧ u = v1) ∨ (u = v1 ∧ u = v0)) := by
          rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
          · exact h01 h
          · exact h01 h.symm
        simp [h, hdiag u]
    · intro u v h
      dsimp only [constr]
      simp [h]
    · intro v hv0 hv1 hvz
      rw [Fintype.sum_option]
      dsimp only [constr]
      have hsum : ∑ x : V, (if (v = v0 ∧ x = v1) ∨ (v = v1 ∧ x = v0) then nu01 d else w v x) = deg v := by
        apply Finset.sum_congr rfl
        intro x _
        have : ¬((v = v0 ∧ x = v1) ∨ (v = v1 ∧ x = v0)) := by tauto
        simp [this]
      rw [hsum]
      simp only [einf, hv0, hv1, hvz, or_self, ↓reduceIte]
      ring
    · rw [Fintype.sum_option]
      dsimp only [constr]
      have hsum : ∑ x : V, (if (v0 = v0 ∧ x = v1) ∨ (v0 = v1 ∧ x = v0) then nu01 d else w v0 x) =
          nu01 d + n0 := by
        have h1 : ∀ x : V, (if (v0 = v0 ∧ x = v1) ∨ (v0 = v1 ∧ x = v0) then nu01 d else w v0 x) =
            (if x = v1 then nu01 d else 0) + (if x = v1 then 0 else w v0 x) := by
          intro x
          by_cases hx : x = v1 <;> simp [hx, h01]
        rw [Finset.sum_congr rfl fun x _ => h1 x]
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rfl
      rw [hsum]
      simp only [ite_true]
      dsimp only [nu01, nu0inf]; ring
    · rw [Fintype.sum_option]
      dsimp only [constr]
      have hsum : ∑ x : V, (if (v1 = v0 ∧ x = v1) ∨ (v1 = v1 ∧ x = v0) then nu01 d else w v1 x) =
          nu01 d + n1 := by
        have h1 : ∀ x : V, (if (v1 = v0 ∧ x = v1) ∨ (v1 = v1 ∧ x = v0) then nu01 d else w v1 x) =
            (if x = v0 then nu01 d else 0) + (if x = v0 then 0 else w v1 x) := by
          intro x
          by_cases hx : x = v0 <;> simp [hx, h01.symm]
        rw [Finset.sum_congr rfl fun x _ => h1 x]
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rfl
      rw [hsum]
      simp only [h01.symm, ite_false, ite_true]
      dsimp only [nu01, nu1inf]; ring
    · rw [Fintype.sum_option]
      dsimp only [constr]
      have hsum : ∑ x : V, (if (vz = v0 ∧ x = v1) ∨ (vz = v1 ∧ x = v0) then nu01 d else w vz x) =
          deg vz := by
        apply Finset.sum_congr rfl
        intro x _
        have : ¬((vz = v0 ∧ x = v1) ∨ (vz = v1 ∧ x = v0)) := by
          rintro (⟨h, _⟩ | ⟨h, _⟩)
          · exact h0z h.symm
          · exact h1z h.symm
        simp [this]
      rw [hsum]
      simp only [einf, h0z.symm, h1z.symm, or_self, ↓reduceIte]
      ring
    · rw [Fintype.sum_option]
      dsimp only [constr]
      simp only [zero_add]
      have hsplit : ∀ x : V,
          (if x = v0 then nu0inf d else if x = v1 then nu1inf d else einf d x) =
          (if x = v0 then nu0inf d else 0) + (if x = v1 then nu1inf d else 0) + einf d x := by
        intro x
        by_cases hx0 : x = v0
        · subst hx0; simp [h01, einf]
        · by_cases hx1 : x = v1
          · subst hx1; simp [h01.symm, einf]
          · simp [hx0, hx1]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      change nu0inf d + nu1inf d + ninf d = 0
      dsimp only [nu0inf, nu1inf]; ring
  have huniq : ∀ (d : ℝ) (w1 w2 : Option V → Option V → ℝ),
      IsGraphCompletion d v0 v1 vz w w1 → IsGraphCompletion d v0 v1 vz w w2 → w1 = w2 := by
    intro d w1 w2 h1 h2
    rcases h1 with ⟨hs1, hd1, hm1, hint1, h0_1, h1_1, hz_1, hinf_1⟩
    rcases h2 with ⟨hs2, hd2, hm2, hint2, h0_2, h1_2, hz_2, hinf_2⟩
    have hnone_int : ∀ v : V, v ≠ v0 → v ≠ v1 → v ≠ vz → w1 (some v) none = w2 (some v) none := by
      intro v hv0 hv1 hvz
      have e1 := hint1 v hv0 hv1 hvz
      have e2 := hint2 v hv0 hv1 hvz
      rw [Fintype.sum_option] at e1 e2
      have hsm : ∑ x : V, w1 (some v) (some x) = ∑ x : V, w2 (some v) (some x) := by
        apply Finset.sum_congr rfl
        intro x _
        have hn : ¬((v = v0 ∧ x = v1) ∨ (v = v1 ∧ x = v0)) := by tauto
        rw [hm1 v x hn, hm2 v x hn]
      linarith
    have hnone_z : w1 (some vz) none = w2 (some vz) none := by
      rw [Fintype.sum_option] at hz_1 hz_2
      have hsm : ∑ x : V, w1 (some vz) (some x) = ∑ x : V, w2 (some vz) (some x) := by
        apply Finset.sum_congr rfl
        intro x _
        have hn : ¬((vz = v0 ∧ x = v1) ∨ (vz = v1 ∧ x = v0)) := by
          rintro (⟨h, _⟩ | ⟨h, _⟩)
          · exact h0z h.symm
          · exact h1z h.symm
        rw [hm1 vz x hn, hm2 vz x hn]
      linarith
    have hsys0 : w1 (some v0) none + w1 (some v0) (some v1) =
        w2 (some v0) none + w2 (some v0) (some v1) := by
      rw [Fintype.sum_option] at h0_1 h0_2
      have hs : ∑ x : V, w1 (some v0) (some x) - w1 (some v0) (some v1) =
          ∑ x : V, w2 (some v0) (some x) - w2 (some v0) (some v1) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v1), add_sub_cancel_right]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v1), add_sub_cancel_right]
        apply Finset.sum_congr rfl
        intro x hx
        have hxv1 : x ≠ v1 := (Finset.mem_erase.mp hx).1
        have hn : ¬((v0 = v0 ∧ x = v1) ∨ (v0 = v1 ∧ x = v0)) := by tauto
        rw [hm1 v0 x hn, hm2 v0 x hn]
      linarith
    have hsys1 : w1 (some v1) none + w1 (some v0) (some v1) =
        w2 (some v1) none + w2 (some v0) (some v1) := by
      rw [Fintype.sum_option] at h1_1 h1_2
      have hs : ∑ x : V, w1 (some v1) (some x) - w1 (some v1) (some v0) =
          ∑ x : V, w2 (some v1) (some x) - w2 (some v1) (some v0) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v0), add_sub_cancel_right]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v0), add_sub_cancel_right]
        apply Finset.sum_congr rfl
        intro x hx
        have hxv0 : x ≠ v0 := (Finset.mem_erase.mp hx).1
        have hn : ¬((v1 = v0 ∧ x = v1) ∨ (v1 = v1 ∧ x = v0)) := by tauto
        rw [hm1 v1 x hn, hm2 v1 x hn]
      rw [hs1 (some v1) (some v0), hs2 (some v1) (some v0)] at hs
      linarith
    have hsysinf : w1 (some v0) none + w1 (some v1) none =
        w2 (some v0) none + w2 (some v1) none := by
      rw [Fintype.sum_option, hd1 none, zero_add] at hinf_1
      rw [Fintype.sum_option, hd2 none, zero_add] at hinf_2
      have hs : ∑ x ∈ (Finset.univ.erase v0).erase v1, w1 none (some x) =
          ∑ x ∈ (Finset.univ.erase v0).erase v1, w2 none (some x) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hx1 : x ≠ v1 := (Finset.mem_erase.mp hx).1
        have hx0 : x ≠ v0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        rw [hs1 none (some x), hs2 none (some x)]
        by_cases hxz : x = vz
        · subst hxz; exact hnone_z
        · exact hnone_int x hx0 hx1 hxz
      have h1e : ∑ x : V, w1 none (some x) =
          w1 none (some v0) + w1 none (some v1) +
            ∑ x ∈ (Finset.univ.erase v0).erase v1, w1 none (some x) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v0)]
        have hv1m : v1 ∈ Finset.univ.erase v0 := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ v1⟩
        rw [← Finset.sum_erase_add _ _ hv1m]
        ring
      have h2e : ∑ x : V, w2 none (some x) =
          w2 none (some v0) + w2 none (some v1) +
            ∑ x ∈ (Finset.univ.erase v0).erase v1, w2 none (some x) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v0)]
        have hv1m : v1 ∈ Finset.univ.erase v0 := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ v1⟩
        rw [← Finset.sum_erase_add _ _ hv1m]
        ring
      rw [hs1 none (some v0), hs1 none (some v1)] at h1e
      rw [hs2 none (some v0), hs2 none (some v1)] at h2e
      linarith
    have h01eq : w1 (some v0) (some v1) = w2 (some v0) (some v1) := by linarith
    have h0ieq : w1 (some v0) none = w2 (some v0) none := by linarith
    have h1ieq : w1 (some v1) none = w2 (some v1) none := by linarith
    funext a b
    cases a <;> cases b
    · rw [hd1 none, hd2 none]
    · rename_i v
      rw [hs1 none (some v), hs2 none (some v)]
      by_cases hv0 : v = v0
      · subst hv0; exact h0ieq
      · by_cases hv1 : v = v1
        · subst hv1; exact h1ieq
        · by_cases hvz : v = vz
          · subst hvz; exact hnone_z
          · exact hnone_int v hv0 hv1 hvz
    · rename_i v
      by_cases hv0 : v = v0
      · subst hv0; exact h0ieq
      · by_cases hv1 : v = v1
        · subst hv1; exact h1ieq
        · by_cases hvz : v = vz
          · subst hvz; exact hnone_z
          · exact hnone_int v hv0 hv1 hvz
    · rename_i u v
      by_cases h : (u = v0 ∧ v = v1) ∨ (u = v1 ∧ v = v0)
      · rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rw [hu, hv]; exact h01eq
        · rw [hu, hv, hs1 (some v1) (some v0), hs2 (some v1) (some v0)]; exact h01eq
      · rw [hm1 u v h, hm2 u v h]
  constructor
  · intro d hd
    exact ⟨constr d, hconstr_is d hd, fun w' hw' => huniq d w' (constr d) hw' (hconstr_is d hd)⟩
  · intro d hd hint w' hw'
    have hd2 : 2 < d := by rcases hd with rfl | rfl <;> norm_num
    have hweq : w' = constr d := huniq d w' (constr d) hw' (hconstr_is d hd2)
    subst hweq
    choose wz hwz using hint
    have hwsym : ∀ u v, wz u v = wz v u := fun u v => by
      have : (wz u v : ℝ) = wz v u := by rw [← hwz u v, ← hwz v u, hsym u v]
      exact_mod_cast this
    have hwdiag : ∀ u, wz u u = 0 := fun u => by
      have : (wz u u : ℝ) = (0 : ℤ) := by simp [← hwz u u, hdiag u]
      exact_mod_cast this
    let cZ : ℤ := if d = 3 then 6 else 4
    have hcZ : (cZ : ℝ) = 2 * d / (d - 2) := by
      rcases hd with rfl | rfl <;> norm_num [cZ]
    have hcZeven : Even cZ := by
      rcases hd with rfl | rfl
      · exact ⟨3, by norm_num [cZ]⟩
      · exact ⟨2, by norm_num [cZ]⟩
    let degZ : V → ℤ := fun v => ∑ u : V, wz v u
    have hdegZ : ∀ v, (degZ v : ℝ) = deg v := fun v => by
      simp [degZ, deg, hwz]
    let einfZ : V → ℤ := fun v =>
      if v = v0 ∨ v = v1 then 0 else if v = vz then -degZ vz else cZ - degZ v
    have heinfZ : ∀ v, (einfZ v : ℝ) = einf d v := by
      intro v
      dsimp only [einfZ, einf]
      by_cases h1 : v = v0 ∨ v = v1
      · simp [h1]
      · by_cases h2 : v = vz
        · simp [h1, h2, hdegZ]
        · simp [h1, h2, hdegZ, hcZ]
    let M : Option V → Option V → ℤ := fun a b =>
      match a, b with
      | none, none => 0
      | none, some v => einfZ v
      | some v, none => einfZ v
      | some u, some v => if (u = v0 ∧ v = v1) ∨ (u = v1 ∧ v = v0) then 0 else wz u v
    have hMsym : ∀ a b, M a b = M b a := by
      intro a b
      cases a <;> cases b <;> simp only [M]
      rename_i u v
      by_cases h : (u = v0 ∧ v = v1) ∨ (u = v1 ∧ v = v0)
      · have h' : (v = v0 ∧ u = v1) ∨ (v = v1 ∧ u = v0) := by tauto
        simp [h, h']
      · have h' : ¬((v = v0 ∧ u = v1) ∨ (v = v1 ∧ u = v0)) := by tauto
        simp [h, h', hwsym u v]
    have hMdiag : ∀ a, M a a = 0 := by
      intro a
      cases a with
      | none => rfl
      | some u =>
        have h : ¬((u = v0 ∧ u = v1) ∨ (u = v1 ∧ u = v0)) := by
          rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
          · exact h01 h
          · exact h01 h.symm
        simp [M, h, hwdiag u]
    have hMeven : Even (∑ a : Option V, ∑ b : Option V, M a b) :=
      even_sum_symm_zero_diag Finset.univ M hMsym hMdiag
    let n0Z : ℤ := ∑ v : V, if v = v1 then 0 else wz v0 v
    let n1Z : ℤ := ∑ v : V, if v = v0 then 0 else wz v1 v
    let ninfZ : ℤ := ∑ v : V, einfZ v
    have hn0Z : (n0Z : ℝ) = n0 := by
      simp only [n0Z, n0, Int.cast_sum]
      apply Finset.sum_congr rfl
      intro v _; split_ifs <;> simp [hwz]
    have hn1Z : (n1Z : ℝ) = n1 := by
      simp only [n1Z, n1, Int.cast_sum]
      apply Finset.sum_congr rfl
      intro v _; split_ifs <;> simp [hwz]
    have hninfZ : (ninfZ : ℝ) = ninf d := by
      simp only [ninfZ, ninf, Int.cast_sum]
      exact Finset.sum_congr rfl fun v _ => heinfZ v
    have hMsum : ∑ a : Option V, ∑ b : Option V, M a b =
        ninfZ + n0Z + n1Z + ∑ v : V, if v = v0 ∨ v = v1 ∨ v = vz then 0 else cZ := by
      rw [Fintype.sum_option]
      have hnone : ∑ b : Option V, M none b = ninfZ := by
        rw [Fintype.sum_option]; simp [M, ninfZ]
      rw [hnone]
      have hsome : ∀ v : V, ∑ b : Option V, M (some v) b =
          (if v = v0 then n0Z else 0) + (if v = v1 then n1Z else 0) +
          (if v = v0 ∨ v = v1 ∨ v = vz then 0 else cZ) := by
        intro v
        rw [Fintype.sum_option]
        by_cases hv0 : v = v0
        · rw [hv0]
          simp only [M, einfZ, true_or, or_true, ↓reduceIte, zero_add, h01, add_zero]
          dsimp only [n0Z]
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : x = v1 <;> simp [hx, h01]
        · by_cases hv1 : v = v1
          · rw [hv1]
            simp only [M, einfZ, true_or, or_true, ↓reduceIte, zero_add, h01.symm, add_zero]
            dsimp only [n1Z]
            apply Finset.sum_congr rfl
            intro x _
            by_cases hx : x = v0 <;> simp [hx, h01.symm]
          · by_cases hvz : v = vz
            · rw [hvz]
              simp only [M, einfZ, h0z.symm, h1z.symm, false_and, or_self, or_true, ↓reduceIte, add_zero]
              change -degZ vz + degZ vz = 0
              ring
            · simp only [M, einfZ, hv0, hv1, hvz, false_and, or_self, ↓reduceIte, zero_add]
              change cZ - degZ v + degZ v = cZ
              ring
      simp_rw [hsome]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hceven : Even (∑ v : V, if v = v0 ∨ v = v1 ∨ v = vz then (0 : ℤ) else cZ) := by
      refine Finset.even_sum _ fun v _ => ?_
      split_ifs
      · exact Even.zero
      · exact hcZeven
    rw [hMsum] at hMeven
    have hsum_even : Even (ninfZ + n0Z + n1Z) := by
      rcases hMeven with ⟨k, hk⟩
      rcases hceven with ⟨m, hm⟩
      exact ⟨k - m, by linarith⟩
    rcases hsum_even with ⟨t, ht⟩
    have hnu01 : ∃ k : ℤ, nu01 d = k := by
      refine ⟨t - n0Z - n1Z, ?_⟩
      dsimp only [nu01]
      rw [← hn0Z, ← hn1Z, ← hninfZ]
      have : (ninfZ : ℝ) + n0Z + n1Z = 2 * (t : ℝ) := by exact_mod_cast (by linarith : ninfZ + n0Z + n1Z = 2 * t)
      push_cast; linarith
    have hnu0inf : ∃ k : ℤ, nu0inf d = k := by
      refine ⟨n1Z - t, ?_⟩
      dsimp only [nu0inf]
      rw [← hn0Z, ← hn1Z, ← hninfZ]
      have : (ninfZ : ℝ) + n0Z + n1Z = 2 * (t : ℝ) := by exact_mod_cast (by linarith : ninfZ + n0Z + n1Z = 2 * t)
      push_cast; linarith
    have hnu1inf : ∃ k : ℤ, nu1inf d = k := by
      refine ⟨n0Z - t, ?_⟩
      dsimp only [nu1inf]
      rw [← hn0Z, ← hn1Z, ← hninfZ]
      have : (ninfZ : ℝ) + n0Z + n1Z = 2 * (t : ℝ) := by exact_mod_cast (by linarith : ninfZ + n0Z + n1Z = 2 * t)
      push_cast; linarith
    intro a b
    cases a <;> cases b <;> dsimp only [constr]
    · exact ⟨0, by norm_num⟩
    · rename_i v
      split_ifs
      · exact hnu0inf
      · exact hnu1inf
      · exact ⟨einfZ v, by rw [heinfZ v]⟩
    · rename_i v
      split_ifs
      · exact hnu0inf
      · exact hnu1inf
      · exact ⟨einfZ v, by rw [heinfZ v]⟩
    · rename_i u v
      split_ifs
      · exact hnu01
      · exact ⟨wz u v, hwz u v⟩

/-! ## Helpers and proofs for claim_2 and claim_3 (Example 3.10) -/

private lemma lintegral_inv_pow_eq_gamma (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal (1 / a ^ (k + 1)) =
      ENNReal.ofReal (1 / (Nat.factorial k : ℝ)) *
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ k * Real.exp (-(a * t))) := by
  have hint_eq : ∫ t in Set.Ioi (0 : ℝ), t ^ k * Real.exp (-(a * t)) =
      (1 / a ^ (k + 1)) * (Nat.factorial k : ℝ) := by
    have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := ((k + 1 : ℕ) : ℝ)) (r := a) (by positivity) ha
    have h2 : ∫ t in Set.Ioi (0 : ℝ), t ^ k * Real.exp (-(a * t)) =
        ∫ t in Set.Ioi (0 : ℝ), t ^ (((k + 1 : ℕ) : ℝ) - 1) * Real.exp (-(a * t)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [Nat.cast_add_one, add_sub_cancel_right, Real.rpow_natCast]
    rw [h2, h1, Real.rpow_natCast, one_div_pow, Nat.cast_add_one, Real.Gamma_nat_eq_factorial]
  have hint_int : IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-(a * t))) (Set.Ioi 0) := by
    have hg := Real.GammaIntegral_convergent (s := (k + 1 : ℝ)) (by positivity)
    have hg' : IntegrableOn (fun u : ℝ => u ^ (k : ℝ) * Real.exp (-u)) (Set.Ioi (a * 0)) := by
      simpa [mul_zero, add_sub_cancel_right, mul_comm] using hg
    have hscale : IntegrableOn (fun t : ℝ => (a * t) ^ (k : ℝ) * Real.exp (-(a * t))) (Set.Ioi 0) :=
      (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
        (fun u : ℝ => u ^ (k : ℝ) * Real.exp (-u)) 0 ha).mpr hg'
    refine (hscale.const_mul ((a ^ (k : ℝ))⁻¹)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    rw [Real.mul_rpow ha.le ht0.le, Real.rpow_natCast]
    have hapos : a ^ (k : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
    rw [Real.rpow_natCast]
    field_simp [hapos]
  have hl : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ k * Real.exp (-(a * t))) =
      ENNReal.ofReal ((1 / a ^ (k + 1)) * (Nat.factorial k : ℝ)) := by
    rw [← hint_eq, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_int]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    positivity
  rw [hl, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hfac]

private lemma lintegral_comp_mul_left_Ioi {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Set.Ioi (0 : ℝ), f x =
      ENNReal.ofReal c * ∫⁻ u in Set.Ioi (0 : ℝ), f (c * u) := by
  have h1 : ∫⁻ x in Set.Ioi (0 : ℝ), f x = ∫⁻ x : ℝ, (Set.Ioi (0 : ℝ)).indicator f x :=
    (lintegral_indicator measurableSet_Ioi f).symm
  have h2 : ∫⁻ u in Set.Ioi (0 : ℝ), f (c * u) =
      ∫⁻ u : ℝ, (Set.Ioi (0 : ℝ)).indicator f (c * u) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    congr 1; funext u
    by_cases hu : 0 < u
    · have hcu : 0 < c * u := mul_pos hc hu
      simp [Set.mem_Ioi, hu, hcu]
    · have hcu : ¬(0 < c * u) := fun h => hu (pos_of_mul_pos_right h hc.le)
      simp [Set.mem_Ioi, hu, hcu]
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.smul (Units.mk0 c hc.ne')).toMeasurableEquiv
  have he_eq : (e : ℝ → ℝ) = fun x => c * x := funext fun _ => rfl
  have hmap : Measure.map e volume = ENNReal.ofReal c⁻¹ • (volume : Measure ℝ) := by
    rw [he_eq]
    have hm := Measure.map_addHaar_smul (volume : Measure ℝ) hc.ne'
    simpa [abs_of_pos (inv_pos.mpr hc)] using hm
  have heq : ∫⁻ u : ℝ, (Set.Ioi (0 : ℝ)).indicator f (c * u) =
      ENNReal.ofReal c⁻¹ * ∫⁻ x : ℝ, (Set.Ioi (0 : ℝ)).indicator f x := by
    have hme : ∫⁻ u : ℝ, (Set.Ioi (0 : ℝ)).indicator f (e u) =
        ∫⁻ x : ℝ, (Set.Ioi (0 : ℝ)).indicator f x ∂(Measure.map e volume) :=
      (lintegral_map_equiv _ e).symm
    rw [hmap, lintegral_smul_measure, smul_eq_mul] at hme
    exact hme
  rw [h1, h2, heq, ← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne',
    ENNReal.ofReal_one, one_mul]

private lemma lintegral_fin_prod : ∀ (d : ℕ) (f : Fin d → ℝ → ℝ≥0∞),
    (∀ i, Measurable (f i)) →
    ∫⁻ x : Fin d → ℝ, ∏ i : Fin d, f i (x i) = ∏ i : Fin d, ∫⁻ u : ℝ, f i u := by
  intro d
  induction d with
  | zero =>
    intro f _
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const]
    have h1 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      rw [Measure.volume_pi_eq_dirac 0]; simp
    rw [h1, one_mul]
  | succ n ih =>
    intro f hf
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    rw [← hmp.symm.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurableEmbedding]
    have hrew : ∀ p : ℝ × (Fin n → ℝ),
        (∏ i : Fin (n + 1), f i ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm p i)) =
        f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j) := by
      intro ⟨t, y⟩
      rw [Fin.prod_univ_succ]
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp_rw [hrew]
    have hmeas_g : Measurable (fun y : Fin n → ℝ => ∏ j : Fin n, f j.succ (y j)) :=
      Finset.measurable_prod Finset.univ fun (j : Fin n) _ => (hf j.succ).comp (measurable_pi_apply j)
    rw [Measure.volume_eq_prod]
    rw [MeasureTheory.lintegral_prod_mul (f := f 0)
      (g := fun y : Fin n → ℝ => ∏ j : Fin n, f j.succ (y j))
      (hf 0).aemeasurable hmeas_g.aemeasurable]
    rw [ih (fun j => f j.succ) (fun j => hf j.succ), Fin.prod_univ_succ]

private lemma lintegral_gaussian_euclidean (d : ℕ) {s : ℝ} (hs : 0 < s) (μ : Fin d → ℝ) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (Real.exp (-(s * ∑ i : Fin d, (x i - μ i) ^ 2))) =
      ENNReal.ofReal ((Real.sqrt (Real.pi / s)) ^ d) := by
  have hmp := (PiLp.volume_preserving_toLp (Fin d))
  have h1 : ∫⁻ x : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (Real.exp (-(s * ∑ i : Fin d, (x i - μ i) ^ 2))) =
      ∫⁻ x : Fin d → ℝ, ∏ i : Fin d, ENNReal.ofReal (Real.exp (-(s * (x i - μ i) ^ 2))) := by
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
    congr 1; funext x
    simp only [MeasurableEquiv.coe_toLp, WithLp.ofLp_toLp]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]
  rw [h1, lintegral_fin_prod d
    (fun i u => ENNReal.ofReal (Real.exp (-(s * (u - μ i) ^ 2)))) (fun i => by fun_prop)]
  have h1d : ∀ i : Fin d,
      ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-(s * (u - μ i) ^ 2))) =
        ENNReal.ofReal (Real.sqrt (Real.pi / s)) := by
    intro i
    have hg : Integrable (fun u : ℝ => Real.exp (-(s * (u - μ i) ^ 2))) volume := by
      simpa [sub_eq_add_neg, neg_mul] using (integrable_exp_neg_mul_sq hs).comp_add_right (-μ i)
    have hval : ∫ u : ℝ, Real.exp (-(s * (u - μ i) ^ 2)) = Real.sqrt (Real.pi / s) := by
      rw [MeasureTheory.integral_sub_right_eq_self (fun u : ℝ => Real.exp (-(s * u ^ 2))) (μ i)]
      simpa [neg_mul] using integral_gaussian s
    rw [← hval, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  simp_rw [h1d]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (Real.sqrt_nonneg _)]

private lemma integral_inv_linear_pow_Ioi (m : ℕ) (hm : 2 ≤ m) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IntegrableOn (fun x : ℝ => 1 / (p + q * x) ^ m) (Set.Ioi 0) ∧
    ∫ x in Set.Ioi (0 : ℝ), 1 / (p + q * x) ^ m =
      1 / (((m - 1 : ℕ) : ℝ) * q * p ^ (m - 1)) := by
  let k : ℕ := m - 1
  have hk1 : 1 ≤ k := by omega
  have hkm : k + 1 = m := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  let F : ℝ → ℝ := fun x => -1 / ((k : ℝ) * q * (p + q * x) ^ k)
  have hpos : ∀ x ∈ Set.Ici (0 : ℝ), 0 < p + q * x := fun x hx => by
    have : 0 ≤ q * x := mul_nonneg hq.le hx
    linarith
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt F (1 / (p + q * x) ^ m) x := by
    intro x hx
    have hpx : p + q * x ≠ 0 := (hpos x hx).ne'
    have h1 : HasDerivAt (fun y : ℝ => p + q * y) q x := by
      have hmul : HasDerivAt (fun y : ℝ => q * y) q x := by
        simpa using (hasDerivAt_id x).const_mul q
      exact hmul.const_add p
    have h2 : HasDerivAt (fun y : ℝ => (p + q * y) ^ k) ((k : ℝ) * (p + q * x) ^ (k - 1) * q) x :=
      h1.pow k
    have h3 : HasDerivAt (fun y : ℝ => (k : ℝ) * q * (p + q * y) ^ k)
        ((k : ℝ) * q * ((k : ℝ) * (p + q * x) ^ (k - 1) * q)) x :=
      h2.const_mul ((k : ℝ) * q)
    have hden : (k : ℝ) * q * (p + q * x) ^ k ≠ 0 := by positivity
    have h4 : HasDerivAt (fun y : ℝ => (-1 : ℝ) / ((k : ℝ) * q * (p + q * y) ^ k))
        ((0 * ((k : ℝ) * q * (p + q * x) ^ k) -
          (-1) * ((k : ℝ) * q * ((k : ℝ) * (p + q * x) ^ (k - 1) * q))) /
          ((k : ℝ) * q * (p + q * x) ^ k) ^ 2) x :=
      (hasDerivAt_const x (-1 : ℝ)).div h3 hden
    convert h4 using 1
    have hpow : (p + q * x) ^ m = (p + q * x) ^ (k - 1) * (p + q * x) ^ 2 := by
      rw [← pow_add]; congr 1; omega
    have hpowk : (p + q * x) ^ k = (p + q * x) ^ (k - 1) * (p + q * x) := by
      rw [← pow_succ]; congr 1; omega
    rw [hpow, hpowk]
    field_simp [hpx, hkpos.ne', hq.ne']
    ring
  have htend : Tendsto F atTop (nhds 0) := by
    have hlin : Tendsto (fun x : ℝ => p + q * x) atTop atTop :=
      tendsto_atTop_add_const_left atTop p (Tendsto.const_mul_atTop hq tendsto_id)
    have hpow : Tendsto (fun x : ℝ => (p + q * x) ^ k) atTop atTop :=
      (tendsto_pow_atTop (by omega : k ≠ 0)).comp hlin
    have hmul : Tendsto (fun x : ℝ => (k : ℝ) * q * (p + q * x) ^ k) atTop atTop :=
      Tendsto.const_mul_atTop (mul_pos hkpos hq) hpow
    exact tendsto_const_nhds.div_atTop hmul
  have hnonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ 1 / (p + q * x) ^ m := fun x hx => by
    have := hpos x hx.out.le; positivity
  have hcont : ContinuousWithinAt F (Set.Ici 0) 0 :=
    (hderiv 0 Set.self_mem_Ici).continuousAt.continuousWithinAt
  have hint : IntegrableOn (fun x : ℝ => 1 / (p + q * x) ^ m) (Set.Ioi 0) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hcont
      (fun x hx => hderiv x hx.out.le) hnonneg htend
  refine ⟨hint, ?_⟩
  have heq := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  rw [heq]
  simp only [F, mul_zero, add_zero, zero_sub, neg_div, neg_neg, k]

private lemma integral_pow_div_linear_pow_Ioi :
    ∀ (k m : ℕ), k + 2 ≤ m → ∀ {p q : ℝ}, 0 < p → 0 < q →
      IntegrableOn (fun x : ℝ => x ^ k / (p + q * x) ^ m) (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ), x ^ k / (p + q * x) ^ m =
        ((Nat.factorial k : ℝ) * (Nat.factorial (m - k - 2) : ℝ)) /
          ((Nat.factorial (m - 1) : ℝ) * q ^ (k + 1) * p ^ (m - k - 1)) := by
  intro k
  induction k with
  | zero =>
    intro m hm p q hp hq
    obtain ⟨hi, hv⟩ := integral_inv_linear_pow_Ioi m (by omega) hp hq
    refine ⟨by simpa using hi, ?_⟩
    simpa [Nat.factorial] using hv.trans (by
      have hfac : (Nat.factorial (m - 1) : ℝ) = ((m - 1 : ℕ) : ℝ) * (Nat.factorial (m - 2) : ℝ) := by
        have : m - 1 = (m - 2) + 1 := by omega
        rw [this, Nat.factorial_succ]; push_cast; rfl
      have hfac_ne : (Nat.factorial (m - 2) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hm1_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hfac]
      field_simp [hfac_ne, hm1_ne, hp.ne', hq.ne'])
  | succ k ih =>
    intro m hm p q hp hq
    obtain ⟨hi1, hv1⟩ := ih (m - 1) (by omega) hp hq
    obtain ⟨hi2, hv2⟩ := ih m (by omega) hp hq
    have hsplit : ∀ x ∈ Set.Ioi (0 : ℝ),
        x ^ (k + 1) / (p + q * x) ^ m =
          (1 / q) * (x ^ k / (p + q * x) ^ (m - 1) - p * (x ^ k / (p + q * x) ^ m)) := by
      intro x hx
      have hx0 : 0 < x := hx
      have hpx : p + q * x ≠ 0 := (add_pos hp (mul_pos hq hx0)).ne'
      have hpm : (p + q * x) ^ m = (p + q * x) ^ (m - 1) * (p + q * x) := by
        rw [← pow_succ]; congr 1; omega
      rw [hpm, pow_succ]
      field_simp [hq.ne', hpx]
      ring
    have hint : IntegrableOn (fun x : ℝ => x ^ (k + 1) / (p + q * x) ^ m) (Set.Ioi 0) := by
      refine ((hi1.sub (hi2.const_mul p)).const_mul (1 / q)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (hsplit x hx).symm
    refine ⟨hint, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hsplit, integral_const_mul,
      integral_sub hi1 (hi2.const_mul p), integral_const_mul, hv1, hv2]
    have h1 : m - 1 - 1 = m - 2 := by omega
    have h2 : m - 1 - k - 2 = m - (k + 1) - 2 := by omega
    have h3 : m - 1 - k - 1 = m - (k + 1) - 1 := by omega
    have h4 : m - k - 2 = (m - (k + 1) - 2) + 1 := by omega
    have h5 : m - k - 1 = (m - (k + 1) - 1) + 1 := by omega
    have h6 : m - 1 = (m - 2) + 1 := by omega
    rw [h1, h2, h3, h4, h5, h6]
    simp only [Nat.factorial_succ, pow_succ]
    push_cast
    have hfm : (Nat.factorial (m - 2) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfm1 : (((m - 2 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    have hrel : (((m - 2 : ℕ) : ℝ) + 1) - (((m - (k + 1) - 2 : ℕ) : ℝ) + 1) = (k : ℝ) + 1 := by
      have hn : (m - 2 : ℕ) = (m - (k + 1) - 2) + (k + 1) := by omega
      have hr : ((m - 2 : ℕ) : ℝ) = ((m - (k + 1) - 2 : ℕ) : ℝ) + (k : ℝ) + 1 := by
        exact_mod_cast hn
      linarith
    field_simp [hq.ne', hp.ne', hfm, hfm1]
    nlinarith [hrel]

set_option maxHeartbeats 800000 in
private lemma f2Graphical_lintegral_reduction (lam : ℕ) (hlam : 2 ≤ lam) (z : ℂ)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    ∫⁻ x : EuclideanSpace ℝ (Fin (2 * lam + 2)),
      ENNReal.ofReal (1 / (‖x‖ ^ (2 * lam) *
        ‖x - vecE1 (2 * lam + 2)‖ ^ (2 * lam) *
        ‖x - vecEmb (2 * lam + 2) z‖ ^ (2 * lam))) =
    ENNReal.ofReal (Real.pi ^ (lam + 1) *
      ((Nat.factorial (2 * lam - 2) : ℝ) / (Nat.factorial (lam - 1) : ℝ) ^ 3)) *
      ∫⁻ v in Set.Ioi (0 : ℝ), ∫⁻ u in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((u * v) ^ (lam - 1) * (1 + u + v) ^ (lam - 2) /
          (u + v * ‖z‖ ^ 2 + u * v * ‖z - 1‖ ^ 2) ^ (2 * lam - 1)) := by
  let d := 2 * lam + 2
  let e1 := vecE1 d
  let ez := vecEmb d z
  let A : ℝ := ‖z‖ ^ 2
  let B : ℝ := ‖z - 1‖ ^ 2
  have hA : 0 < A := sq_pos_of_pos (norm_pos_iff.mpr hz0)
  have hB : 0 < B := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz1))
  have hlam1 : lam = (lam - 1) + 1 := by omega
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have he1_sq : ∑ i : Fin d, (e1 i) ^ 2 = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have hrest : ∑ i ∈ Finset.univ.erase i0, (e1 i) ^ 2 = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      have hne : i.val ≠ 0 := fun hv => (Finset.mem_erase.mp hi).1 (Fin.ext hv)
      simp only [e1, vecE1, WithLp.ofLp_toLp, hne, ↓reduceIte, zero_pow two_ne_zero]
    rw [hrest, add_zero]
    simp only [e1, vecE1, WithLp.ofLp_toLp, i0, ↓reduceIte, one_pow]
  have hez_sq : ∑ i : Fin d, (ez i) ^ 2 = A := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have hm1 : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hm1]
    have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, (ez i) ^ 2 = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      have hv1 : i.val ≠ 1 := fun hv => (Finset.mem_erase.mp hi).1 (Fin.ext hv)
      have hv0 : i.val ≠ 0 := fun hv => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext hv)
      simp only [ez, vecEmb, WithLp.ofLp_toLp, hv0, hv1, ↓reduceIte, zero_pow two_ne_zero]
    rw [hrest, add_zero]
    simp only [ez, vecEmb, WithLp.ofLp_toLp, i0, i1, ↓reduceIte, one_ne_zero]
    rw [show A = ‖z‖ ^ 2 from rfl, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hdiff_sq : ∑ i : Fin d, (e1 i - ez i) ^ 2 = B := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have hm1 : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hm1]
    have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, (e1 i - ez i) ^ 2 = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      have hv1 : i.val ≠ 1 := fun hv => (Finset.mem_erase.mp hi).1 (Fin.ext hv)
      have hv0 : i.val ≠ 0 := fun hv => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext hv)
      simp only [e1, vecE1, ez, vecEmb, WithLp.ofLp_toLp, hv0, hv1, ↓reduceIte, sub_self, zero_pow two_ne_zero]
    rw [hrest, add_zero]
    simp only [e1, vecE1, ez, vecEmb, WithLp.ofLp_toLp, i0, i1, ↓reduceIte, one_ne_zero]
    rw [show B = ‖z - 1‖ ^ 2 from rfl, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    ring
  -- Step 1: Rewrite integrand via 3 Schwinger parameters a.e.
  have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (1 / (‖x‖ ^ (2 * lam) * ‖x - e1‖ ^ (2 * lam) * ‖x - ez‖ ^ (2 * lam))) =
      ENNReal.ofReal (1 / (Nat.factorial (lam - 1) : ℝ) ^ 3) *
        ∫⁻ α in Set.Ioi (0 : ℝ), ∫⁻ β in Set.Ioi (0 : ℝ), ∫⁻ γ in Set.Ioi (0 : ℝ),
          ENNReal.ofReal ((α * β * γ) ^ (lam - 1) *
            Real.exp (-(α * ‖x‖ ^ 2 + β * ‖x - e1‖ ^ 2 + γ * ‖x - ez‖ ^ 2))) := by
    have hnull : volume ({(0 : EuclideanSpace ℝ (Fin d)), e1, ez} : Set _) = 0 := by
      simp [Set.Finite.measure_zero (Set.toFinite _)]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    rcases hx with ⟨hx0, hxe1, hxez⟩
    have ha1 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
    have ha2 : 0 < ‖x - e1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxe1))
    have ha3 : 0 < ‖x - ez‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxez))
    have hpow : 1 / (‖x‖ ^ (2 * lam) * ‖x - e1‖ ^ (2 * lam) * ‖x - ez‖ ^ (2 * lam)) =
        (1 / (‖x‖ ^ 2) ^ lam) * (1 / (‖x - e1‖ ^ 2) ^ lam) * (1 / (‖x - ez‖ ^ 2) ^ lam) := by
      simp only [← pow_mul, one_div, ← mul_inv]
    rw [hpow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    have g1 := lintegral_inv_pow_eq_gamma (lam - 1) ha1
    have g2 := lintegral_inv_pow_eq_gamma (lam - 1) ha2
    have g3 := lintegral_inv_pow_eq_gamma (lam - 1) ha3
    rw [← hlam1] at g1 g2 g3
    rw [g1, g2, g3]
    have hfac3 : ENNReal.ofReal (1 / (Nat.factorial (lam - 1) : ℝ)) *
        ENNReal.ofReal (1 / (Nat.factorial (lam - 1) : ℝ)) *
        ENNReal.ofReal (1 / (Nat.factorial (lam - 1) : ℝ)) =
        ENNReal.ofReal (1 / (Nat.factorial (lam - 1) : ℝ) ^ 3) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    let fA : ℝ → ℝ≥0∞ := fun α => ENNReal.ofReal (α ^ (lam - 1) * Real.exp (-(‖x‖ ^ 2 * α)))
    let fB : ℝ → ℝ≥0∞ := fun β => ENNReal.ofReal (β ^ (lam - 1) * Real.exp (-(‖x - e1‖ ^ 2 * β)))
    let fC : ℝ → ℝ≥0∞ := fun γ => ENNReal.ofReal (γ ^ (lam - 1) * Real.exp (-(‖x - ez‖ ^ 2 * γ)))
    have hcomb : (∫⁻ α in Set.Ioi (0 : ℝ), fA α) *
        ((∫⁻ β in Set.Ioi (0 : ℝ), fB β) * (∫⁻ γ in Set.Ioi (0 : ℝ), fC γ)) =
        ∫⁻ α in Set.Ioi (0 : ℝ), ∫⁻ β in Set.Ioi (0 : ℝ), ∫⁻ γ in Set.Ioi (0 : ℝ),
          ENNReal.ofReal ((α * β * γ) ^ (lam - 1) *
            Real.exp (-(α * ‖x‖ ^ 2 + β * ‖x - e1‖ ^ 2 + γ * ‖x - ez‖ ^ 2))) := by
      rw [← lintegral_mul_const _ (by fun_prop : Measurable fA)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun α hα => ?_
      rw [← lintegral_mul_const _ (by fun_prop : Measurable fB),
        ← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun β hβ => ?_
      rw [← lintegral_const_mul _ (by fun_prop : Measurable fC),
        ← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun γ hγ => ?_
      have hα' : 0 ≤ α := hα.out.le
      have hβ' : 0 ≤ β := hβ.out.le
      have hγ' : 0 ≤ γ := hγ.out.le
      dsimp only [fA, fB, fC]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      calc α ^ (lam - 1) * Real.exp (-(‖x‖ ^ 2 * α)) *
            (β ^ (lam - 1) * Real.exp (-(‖x - e1‖ ^ 2 * β)) *
              (γ ^ (lam - 1) * Real.exp (-(‖x - ez‖ ^ 2 * γ))))
          = (α ^ (lam - 1) * β ^ (lam - 1) * γ ^ (lam - 1)) *
            (Real.exp (-(‖x‖ ^ 2 * α)) * Real.exp (-(‖x - e1‖ ^ 2 * β)) *
              Real.exp (-(‖x - ez‖ ^ 2 * γ))) := by ring
        _ = (α * β * γ) ^ (lam - 1) *
            Real.exp (-(α * ‖x‖ ^ 2 + β * ‖x - e1‖ ^ 2 + γ * ‖x - ez‖ ^ 2)) := by
            rw [mul_pow, mul_pow, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    calc
      (ENNReal.ofReal (1 / (Nat.factorial (lam - 1) : ℝ)) * ∫⁻ α in Set.Ioi (0 : ℝ), fA α) *
        (ENNReal.ofReal (1 / (Nat.factorial (lam - 1) : ℝ)) * ∫⁻ β in Set.Ioi (0 : ℝ), fB β) *
        (ENNReal.ofReal (1 / (Nat.factorial (lam - 1) : ℝ)) * ∫⁻ γ in Set.Ioi (0 : ℝ), fC γ)
        = ENNReal.ofReal (1 / (Nat.factorial (lam - 1) : ℝ) ^ 3) *
          ((∫⁻ α in Set.Ioi (0 : ℝ), fA α) *
           ((∫⁻ β in Set.Ioi (0 : ℝ), fB β) * (∫⁻ γ in Set.Ioi (0 : ℝ), fC γ))) := by
            rw [← hfac3]; ring
      _ = _ := by rw [hcomb]
  rw [lintegral_congr_ae hae, lintegral_const_mul _ (by fun_prop)]
  -- Step 2: Swap x inside (α, β, γ) by Tonelli
  have hswap1 : ∫⁻ x : EuclideanSpace ℝ (Fin d),
      ∫⁻ α in Set.Ioi (0 : ℝ), ∫⁻ β in Set.Ioi (0 : ℝ), ∫⁻ γ in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((α * β * γ) ^ (lam - 1) *
          Real.exp (-(α * ‖x‖ ^ 2 + β * ‖x - e1‖ ^ 2 + γ * ‖x - ez‖ ^ 2))) =
      ∫⁻ α in Set.Ioi (0 : ℝ), ∫⁻ β in Set.Ioi (0 : ℝ), ∫⁻ γ in Set.Ioi (0 : ℝ),
        ∫⁻ x : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal ((α * β * γ) ^ (lam - 1) *
            Real.exp (-(α * ‖x‖ ^ 2 + β * ‖x - e1‖ ^ 2 + γ * ‖x - ez‖ ^ 2))) := by
    rw [lintegral_lintegral_swap (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun α _ => ?_
    rw [lintegral_lintegral_swap (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun β _ => ?_
    rw [lintegral_lintegral_swap (by fun_prop)]
  rw [hswap1]
  -- Step 3: Evaluate the inner d-dimensional Gaussian integral
  have hgauss : ∀ α ∈ Set.Ioi (0 : ℝ), ∀ β ∈ Set.Ioi (0 : ℝ), ∀ γ ∈ Set.Ioi (0 : ℝ),
      ∫⁻ x : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal ((α * β * γ) ^ (lam - 1) *
          Real.exp (-(α * ‖x‖ ^ 2 + β * ‖x - e1‖ ^ 2 + γ * ‖x - ez‖ ^ 2))) =
      ENNReal.ofReal (Real.pi ^ (lam + 1)) *
        ENNReal.ofReal ((α * β * γ) ^ (lam - 1) / (α + β + γ) ^ (lam + 1) *
          Real.exp (-((α * β + α * γ * A + β * γ * B) / (α + β + γ)))) := by
    intro α hα β hβ γ hγ
    have hα0 : 0 < α := hα
    have hβ0 : 0 < β := hβ
    have hγ0 : 0 < γ := hγ
    have hs : 0 < α + β + γ := by linarith
    let s := α + β + γ
    let μ : Fin d → ℝ := fun i => (β * e1 i + γ * ez i) / s
    have hquad : ∀ x : EuclideanSpace ℝ (Fin d),
        α * ‖x‖ ^ 2 + β * ‖x - e1‖ ^ 2 + γ * ‖x - ez‖ ^ 2 =
        s * (∑ i : Fin d, (x i - μ i) ^ 2) + (α * β + α * γ * A + β * γ * B) / s := by
      intro x
      rw [EuclideanSpace.real_norm_sq_eq x, EuclideanSpace.real_norm_sq_eq (x - e1),
        EuclideanSpace.real_norm_sq_eq (x - ez)]
      have hcoord : ∀ i : Fin d,
          α * (x i) ^ 2 + β * (x i - e1 i) ^ 2 + γ * (x i - ez i) ^ 2 =
          s * (x i - μ i) ^ 2 +
            (α * β * (e1 i) ^ 2 + α * γ * (ez i) ^ 2 + β * γ * (e1 i - ez i) ^ 2) / s := by
        intro i
        have hs' : s ≠ 0 := hs.ne'
        dsimp only [μ]
        field_simp [hs']
        dsimp only [s]; ring
      calc α * ∑ i, (x i) ^ 2 + β * ∑ i, ((x - e1) i) ^ 2 + γ * ∑ i, ((x - ez) i) ^ 2
          = ∑ i : Fin d, (α * (x i) ^ 2 + β * (x i - e1 i) ^ 2 + γ * (x i - ez i) ^ 2) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib, PiLp.sub_apply]
        _ = ∑ i : Fin d, (s * (x i - μ i) ^ 2 +
              (α * β * (e1 i) ^ 2 + α * γ * (ez i) ^ 2 + β * γ * (e1 i - ez i) ^ 2) / s) :=
            Finset.sum_congr rfl fun i _ => hcoord i
        _ = s * ∑ i, (x i - μ i) ^ 2 +
              (α * β * ∑ i, (e1 i) ^ 2 + α * γ * ∑ i, (ez i) ^ 2 +
               β * γ * ∑ i, (e1 i - ez i) ^ 2) / s := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
              Finset.sum_add_distrib, Finset.sum_add_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = s * ∑ i, (x i - μ i) ^ 2 + (α * β + α * γ * A + β * γ * B) / s := by
            rw [he1_sq, hez_sq, hdiff_sq, mul_one]
    have hsplit : ∀ x : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal ((α * β * γ) ^ (lam - 1) *
          Real.exp (-(α * ‖x‖ ^ 2 + β * ‖x - e1‖ ^ 2 + γ * ‖x - ez‖ ^ 2))) =
        ENNReal.ofReal ((α * β * γ) ^ (lam - 1) *
          Real.exp (-((α * β + α * γ * A + β * γ * B) / s))) *
          ENNReal.ofReal (Real.exp (-(s * ∑ i : Fin d, (x i - μ i) ^ 2))) := by
      intro x
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [hquad x, neg_add, Real.exp_add]
      ring
    simp_rw [hsplit]
    rw [lintegral_const_mul _ (by fun_prop), lintegral_gaussian_euclidean d hs μ]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hsqrt : (Real.sqrt (Real.pi / s)) ^ d = Real.pi ^ (lam + 1) / s ^ (lam + 1) := by
      have hd2 : d = 2 * (lam + 1) := by omega
      rw [hd2, pow_mul, Real.sq_sqrt (by positivity), div_pow]
    rw [hsqrt]
    ring
  have hstep3 : ∫⁻ α in Set.Ioi (0 : ℝ), ∫⁻ β in Set.Ioi (0 : ℝ), ∫⁻ γ in Set.Ioi (0 : ℝ),
        ∫⁻ x : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal ((α * β * γ) ^ (lam - 1) *
            Real.exp (-(α * ‖x‖ ^ 2 + β * ‖x - e1‖ ^ 2 + γ * ‖x - ez‖ ^ 2))) =
      ENNReal.ofReal (Real.pi ^ (lam + 1)) *
        ∫⁻ α in Set.Ioi (0 : ℝ), ∫⁻ β in Set.Ioi (0 : ℝ), ∫⁻ γ in Set.Ioi (0 : ℝ),
          ENNReal.ofReal ((α * β * γ) ^ (lam - 1) / (α + β + γ) ^ (lam + 1) *
            Real.exp (-((α * β + α * γ * A + β * γ * B) / (α + β + γ)))) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun α hα => ?_
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun β hβ => ?_
    rw [← lintegral_const_mul _ (by fun_prop)]
    exact setLIntegral_congr_fun measurableSet_Ioi fun γ hγ => hgauss α hα β hβ γ hγ
  rw [hstep3]
  -- Step 4: Rescale β = α * u, γ = α * v and integrate out α
  have hstep4 : ∫⁻ α in Set.Ioi (0 : ℝ), ∫⁻ β in Set.Ioi (0 : ℝ), ∫⁻ γ in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((α * β * γ) ^ (lam - 1) / (α + β + γ) ^ (lam + 1) *
          Real.exp (-((α * β + α * γ * A + β * γ * B) / (α + β + γ)))) =
      ENNReal.ofReal (Nat.factorial (2 * lam - 2) : ℝ) *
        ∫⁻ v in Set.Ioi (0 : ℝ), ∫⁻ u in Set.Ioi (0 : ℝ),
          ENNReal.ofReal ((u * v) ^ (lam - 1) * (1 + u + v) ^ (lam - 2) /
            (u + v * A + u * v * B) ^ (2 * lam - 1)) := by
    have hscale : ∀ α ∈ Set.Ioi (0 : ℝ),
        ∫⁻ β in Set.Ioi (0 : ℝ), ∫⁻ γ in Set.Ioi (0 : ℝ),
          ENNReal.ofReal ((α * β * γ) ^ (lam - 1) / (α + β + γ) ^ (lam + 1) *
            Real.exp (-((α * β + α * γ * A + β * γ * B) / (α + β + γ)))) =
        ∫⁻ v in Set.Ioi (0 : ℝ), ∫⁻ u in Set.Ioi (0 : ℝ),
          ENNReal.ofReal ((u * v) ^ (lam - 1) / (1 + u + v) ^ (lam + 1) *
            (α ^ (2 * lam - 2) * Real.exp (-(((u + v * A + u * v * B) / (1 + u + v)) * α)))) := by
      intro α hα
      have hα0 : 0 < α := hα
      rw [lintegral_comp_mul_left_Ioi hα0]
      rw [← lintegral_const_mul _ (by fun_prop)]
      have hswap_uv : ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal α *
            ∫⁻ γ in Set.Ioi (0 : ℝ),
              ENNReal.ofReal ((α * (α * u) * γ) ^ (lam - 1) / (α + α * u + γ) ^ (lam + 1) *
                Real.exp (-((α * (α * u) + α * γ * A + (α * u) * γ * B) / (α + α * u + γ)))) =
          ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioi (0 : ℝ),
            ENNReal.ofReal ((u * v) ^ (lam - 1) / (1 + u + v) ^ (lam + 1) *
              (α ^ (2 * lam - 2) * Real.exp (-(((u + v * A + u * v * B) / (1 + u + v)) * α)))) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        rw [lintegral_comp_mul_left_Ioi hα0]
        rw [← mul_assoc, ← lintegral_const_mul _ (by fun_prop)]
        refine setLIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
        have hu0 : 0 < u := hu
        have hv0 : 0 < v := hv
        rw [← ENNReal.ofReal_mul hα0.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hden : 1 + u + v ≠ 0 := by linarith
        have hpow_a : α * α * α ^ (3 * (lam - 1)) / α ^ (lam + 1) = α ^ (2 * lam - 2) := by
          have hexp : 2 + 3 * (lam - 1) = (2 * lam - 2) + (lam + 1) := by omega
          have h1 : α * α * α ^ (3 * (lam - 1)) = α ^ (2 + 3 * (lam - 1)) := by
            rw [pow_add, sq]
          rw [h1, hexp, pow_add, mul_div_cancel_right₀ _ (pow_ne_zero _ hα0.ne')]
        have hnum : (α * (α * u) * (α * v)) ^ (lam - 1) = α ^ (3 * (lam - 1)) * (u * v) ^ (lam - 1) := by
          rw [show α * (α * u) * (α * v) = α ^ 3 * (u * v) by ring, mul_pow, ← pow_mul]
        have hden2 : (α + α * u + α * v) ^ (lam + 1) = α ^ (lam + 1) * (1 + u + v) ^ (lam + 1) := by
          rw [show α + α * u + α * v = α * (1 + u + v) by ring, mul_pow]
        have hexp2 : (α * (α * u) + α * (α * v) * A + (α * u) * (α * v) * B) / (α + α * u + α * v) =
            ((u + v * A + u * v * B) / (1 + u + v)) * α := by
          have hden_a : α + α * u + α * v ≠ 0 := by nlinarith
          field_simp [hα0.ne', hden, hden_a]
        rw [hnum, hden2, hexp2]
        calc α * α * (α ^ (3 * (lam - 1)) * (u * v) ^ (lam - 1) /
              (α ^ (lam + 1) * (1 + u + v) ^ (lam + 1)) *
              Real.exp (-(((u + v * A + u * v * B) / (1 + u + v)) * α)))
            = (α * α * α ^ (3 * (lam - 1)) / α ^ (lam + 1)) *
              ((u * v) ^ (lam - 1) / (1 + u + v) ^ (lam + 1) *
              Real.exp (-(((u + v * A + u * v * B) / (1 + u + v)) * α))) := by
              simp only [div_eq_mul_inv, mul_inv]; ring
          _ = (u * v) ^ (lam - 1) / (1 + u + v) ^ (lam + 1) *
              (α ^ (2 * lam - 2) * Real.exp (-(((u + v * A + u * v * B) / (1 + u + v)) * α))) := by
              rw [hpow_a]; ring
      rw [hswap_uv]
      exact lintegral_lintegral_swap ((by fun_prop : Measurable (Function.uncurry fun u v : ℝ =>
        ENNReal.ofReal ((u * v) ^ (lam - 1) / (1 + u + v) ^ (lam + 1) *
          (α ^ (2 * lam - 2) * Real.exp (-(((u + v * A + u * v * B) / (1 + u + v)) * α)))))).aemeasurable)
    rw [setLIntegral_congr_fun measurableSet_Ioi hscale]
    rw [lintegral_lintegral_swap ((by fun_prop : Measurable (Function.uncurry fun α v : ℝ =>
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal ((u * v) ^ (lam - 1) / (1 + u + v) ^ (lam + 1) *
        (α ^ (2 * lam - 2) * Real.exp (-(((u + v * A + u * v * B) / (1 + u + v)) * α)))))).aemeasurable)]
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    rw [lintegral_lintegral_swap (by fun_prop)]
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : 0 < u := hu
    have hv0 : 0 < v := hv
    have hQ : 0 < (u + v * A + u * v * B) / (1 + u + v) := by positivity
    have hsplit : ∀ α ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((u * v) ^ (lam - 1) / (1 + u + v) ^ (lam + 1) *
          (α ^ (2 * lam - 2) * Real.exp (-(((u + v * A + u * v * B) / (1 + u + v)) * α)))) =
        ENNReal.ofReal ((u * v) ^ (lam - 1) / (1 + u + v) ^ (lam + 1)) *
          ENNReal.ofReal (α ^ (2 * lam - 2) *
            Real.exp (-(((u + v * A + u * v * B) / (1 + u + v)) * α))) := by
      intro α hα
      exact ENNReal.ofReal_mul (by positivity)
    rw [setLIntegral_congr_fun measurableSet_Ioi hsplit, lintegral_const_mul _ (by fun_prop)]
    have hg := lintegral_inv_pow_eq_gamma (2 * lam - 2) hQ
    have h2l : (2 * lam - 2) + 1 = 2 * lam - 1 := by omega
    rw [h2l] at hg
    have hint_α : ∫⁻ α in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (α ^ (2 * lam - 2) *
          Real.exp (-(((u + v * A + u * v * B) / (1 + u + v)) * α))) =
        ENNReal.ofReal (Nat.factorial (2 * lam - 2) : ℝ) *
          ENNReal.ofReal (1 / ((u + v * A + u * v * B) / (1 + u + v)) ^ (2 * lam - 1)) := by
      have hfac : (Nat.factorial (2 * lam - 2) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac_pos : (0 : ℝ) < Nat.factorial (2 * lam - 2) := by positivity
      calc ∫⁻ α in Set.Ioi (0 : ℝ), ENNReal.ofReal (α ^ (2 * lam - 2) *
              Real.exp (-(((u + v * A + u * v * B) / (1 + u + v)) * α)))
          = ENNReal.ofReal (Nat.factorial (2 * lam - 2) : ℝ) *
            (ENNReal.ofReal (1 / (Nat.factorial (2 * lam - 2) : ℝ)) *
              ∫⁻ α in Set.Ioi (0 : ℝ), ENNReal.ofReal (α ^ (2 * lam - 2) *
                Real.exp (-(((u + v * A + u * v * B) / (1 + u + v)) * α)))) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hfac_pos.le,
              mul_one_div_cancel hfac, ENNReal.ofReal_one, one_mul]
        _ = ENNReal.ofReal (Nat.factorial (2 * lam - 2) : ℝ) *
            ENNReal.ofReal (1 / ((u + v * A + u * v * B) / (1 + u + v)) ^ (2 * lam - 1)) := by
            rw [← hg]
    rw [hint_α]
    rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    have hden1 : 1 + u + v ≠ 0 := by linarith
    have hexp : 2 * lam - 1 = (lam - 2) + (lam + 1) := by omega
    have hpow_den : (1 + u + v) ^ (2 * lam - 1) =
        (1 + u + v) ^ (lam - 2) * (1 + u + v) ^ (lam + 1) := by
      rw [hexp, pow_add]
    rw [div_pow, one_div_div, hpow_den]
    field_simp [hden1]
  rw [hstep4]
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

private lemma f2Graphical_two_val (z : ℂ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    f2Graphical 2 z = 1 / (‖z‖ ^ 2 * ‖z - 1‖ ^ 2) := by
  let A : ℝ := ‖z‖ ^ 2
  let B : ℝ := ‖z - 1‖ ^ 2
  have hA : 0 < A := sq_pos_of_pos (norm_pos_iff.mpr hz0)
  have hB : 0 < B := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz1))
  have hred := f2Graphical_lintegral_reduction 2 (by norm_num) z hz0 hz1
  have hinner : ∀ v ∈ Set.Ioi (0 : ℝ),
      ∫⁻ u in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((u * v) ^ 1 * (1 + u + v) ^ 0 / (u + v * A + u * v * B) ^ 3) =
      ENNReal.ofReal (1 / (2 * A * (1 + v * B) ^ 2)) := by
    intro v hv
    have hv0 : 0 < v := hv
    have hp : 0 < v * A := mul_pos hv0 hA
    have hq : 0 < 1 + v * B := by positivity
    obtain ⟨hi, hval⟩ := integral_pow_div_linear_pow_Ioi 1 3 (by norm_num) hp hq
    have hrewrite : ∀ u ∈ Set.Ioi (0 : ℝ),
        (u * v) ^ 1 * (1 + u + v) ^ 0 / (u + v * A + u * v * B) ^ 3 =
        v * (u ^ 1 / (v * A + (1 + v * B) * u) ^ 3) := by
      intro u _
      have hlin : u + v * A + u * v * B = v * A + (1 + v * B) * u := by ring
      rw [hlin]; ring
    have hint : IntegrableOn (fun u : ℝ => (u * v) ^ 1 * (1 + u + v) ^ 0 /
        (u + v * A + u * v * B) ^ 3) (Set.Ioi 0) := by
      refine (hi.const_mul v).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact (hrewrite u hu).symm
    have hnn : ∀ᵐ u ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        0 ≤ (u * v) ^ 1 * (1 + u + v) ^ 0 / (u + v * A + u * v * B) ^ 3 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      positivity
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn]
    rw [setIntegral_congr_fun measurableSet_Ioi hrewrite, integral_const_mul, hval]
    congr 1
    simp only [Nat.factorial]
    field_simp [hv0.ne', hA.ne', hq.ne']
    ring
  have houter : ∫⁻ v in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / (2 * A * (1 + v * B) ^ 2)) =
      ENNReal.ofReal (1 / (2 * A * B)) := by
    obtain ⟨hi, hval⟩ := integral_inv_linear_pow_Ioi 2 (by norm_num) zero_lt_one hB
    have hrewrite : ∀ v ∈ Set.Ioi (0 : ℝ),
        1 / (2 * A * (1 + v * B) ^ 2) = (1 / (2 * A)) * (1 / (1 + B * v) ^ 2) := by
      intro v _; simp only [div_eq_mul_inv, mul_inv]; ring
    have hint : IntegrableOn (fun v : ℝ => 1 / (2 * A * (1 + v * B) ^ 2)) (Set.Ioi 0) := by
      refine (hi.const_mul (1 / (2 * A))).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      exact (hrewrite v hv).symm
    have hnn : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 ≤ 1 / (2 * A * (1 + v * B) ^ 2) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv0 : 0 < v := hv
      positivity
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn]
    rw [setIntegral_congr_fun measurableSet_Ioi hrewrite, integral_const_mul, hval]
    congr 1
    field_simp [hA.ne', hB.ne']
    ring
  have hlint : ∫⁻ x : EuclideanSpace ℝ (Fin (2 * 2 + 2)),
      ENNReal.ofReal (1 / (‖x‖ ^ (2 * 2) * ‖x - vecE1 (2 * 2 + 2)‖ ^ (2 * 2) *
        ‖x - vecEmb (2 * 2 + 2) z‖ ^ (2 * 2))) =
      ENNReal.ofReal (Real.pi ^ 3 * (1 / (A * B))) := by
    refine hred.trans ?_
    simp only [Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner, houter]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [Nat.factorial]
    field_simp [hA.ne', hB.ne']
    ring
  have hboch : ∫ x : EuclideanSpace ℝ (Fin (2 * 2 + 2)),
      1 / (‖x‖ ^ (2 * 2) * ‖x - vecE1 (2 * 2 + 2)‖ ^ (2 * 2) *
        ‖x - vecEmb (2 * 2 + 2) z‖ ^ (2 * 2)) =
      Real.pi ^ 3 * (1 / (A * B)) := by
    have hden_cont : Continuous (fun x : EuclideanSpace ℝ (Fin (2 * 2 + 2)) =>
        ‖x‖ ^ (2 * 2) * ‖x - vecE1 (2 * 2 + 2)‖ ^ (2 * 2) * ‖x - vecEmb (2 * 2 + 2) z‖ ^ (2 * 2)) :=
      ((continuous_norm.pow _).mul ((continuous_id.sub continuous_const).norm.pow _)).mul
        ((continuous_id.sub continuous_const).norm.pow _)
    have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin (2 * 2 + 2)) =>
        1 / (‖x‖ ^ (2 * 2) * ‖x - vecE1 (2 * 2 + 2)‖ ^ (2 * 2) *
          ‖x - vecEmb (2 * 2 + 2) z‖ ^ (2 * 2))) volume :=
      (Measurable.div measurable_const hden_cont.measurable).aestronglyMeasurable
    have hnn : 0 ≤ᵐ[volume] (fun x : EuclideanSpace ℝ (Fin (2 * 2 + 2)) =>
        1 / (‖x‖ ^ (2 * 2) * ‖x - vecE1 (2 * 2 + 2)‖ ^ (2 * 2) *
          ‖x - vecEmb (2 * 2 + 2) z‖ ^ (2 * 2))) :=
      Filter.Eventually.of_forall fun x => by positivity
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae hnn hmeas, hlint,
      ENNReal.toReal_ofReal (by positivity)]
  dsimp only [f2Graphical]
  rw [hboch]
  dsimp only [A, B]
  rw [show (2 : ℕ) + 1 = 3 from rfl]
  have hpi : Real.pi ^ 3 ≠ 0 := pow_ne_zero 3 Real.pi_ne_zero
  field_simp [hpi]

private lemma f2Graphical_three_val (z : ℂ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    f2Graphical 3 z = (‖z‖ ^ 2 + ‖z - 1‖ ^ 2 + 1) / (8 * (‖z‖ ^ 2 * ‖z - 1‖ ^ 2) ^ 2) := by
  let A : ℝ := ‖z‖ ^ 2
  let B : ℝ := ‖z - 1‖ ^ 2
  have hA : 0 < A := sq_pos_of_pos (norm_pos_iff.mpr hz0)
  have hB : 0 < B := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz1))
  have hred := f2Graphical_lintegral_reduction 3 (by norm_num) z hz0 hz1
  have hinner : ∀ v ∈ Set.Ioi (0 : ℝ),
      ∫⁻ u in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((u * v) ^ 2 * (1 + u + v) ^ 1 / (u + v * A + u * v * B) ^ 5) =
      ENNReal.ofReal ((1 + v) / (12 * A ^ 2 * (1 + v * B) ^ 3) +
        v / (4 * A * (1 + v * B) ^ 4)) := by
    intro v hv
    have hv0 : 0 < v := hv
    have hp : 0 < v * A := mul_pos hv0 hA
    have hq : 0 < 1 + v * B := by positivity
    obtain ⟨hi2, hval2⟩ := integral_pow_div_linear_pow_Ioi 2 5 (by norm_num) hp hq
    obtain ⟨hi3, hval3⟩ := integral_pow_div_linear_pow_Ioi 3 5 (by norm_num) hp hq
    have hrewrite : ∀ u ∈ Set.Ioi (0 : ℝ),
        (u * v) ^ 2 * (1 + u + v) ^ 1 / (u + v * A + u * v * B) ^ 5 =
        (v ^ 2 * (1 + v)) * (u ^ 2 / (v * A + (1 + v * B) * u) ^ 5) +
        v ^ 2 * (u ^ 3 / (v * A + (1 + v * B) * u) ^ 5) := by
      intro u _
      have hlin : u + v * A + u * v * B = v * A + (1 + v * B) * u := by ring
      rw [hlin]; ring
    have hint : IntegrableOn (fun u : ℝ => (u * v) ^ 2 * (1 + u + v) ^ 1 /
        (u + v * A + u * v * B) ^ 5) (Set.Ioi 0) := by
      refine ((hi2.const_mul (v ^ 2 * (1 + v))).add (hi3.const_mul (v ^ 2))).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact (hrewrite u hu).symm
    have hnn : ∀ᵐ u ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        0 ≤ (u * v) ^ 2 * (1 + u + v) ^ 1 / (u + v * A + u * v * B) ^ 5 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      positivity
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn]
    rw [setIntegral_congr_fun measurableSet_Ioi hrewrite,
      integral_add (hi2.const_mul _) (hi3.const_mul _),
      integral_const_mul, integral_const_mul, hval2, hval3]
    congr 1
    simp only [Nat.factorial]
    field_simp [hv0.ne', hA.ne', hq.ne']
    ring
  have houter : ∫⁻ v in Set.Ioi (0 : ℝ),
      ENNReal.ofReal ((1 + v) / (12 * A ^ 2 * (1 + v * B) ^ 3) +
        v / (4 * A * (1 + v * B) ^ 4)) =
      ENNReal.ofReal ((A + B + 1) / (24 * (A * B) ^ 2)) := by
    obtain ⟨hi03, hv03⟩ := integral_pow_div_linear_pow_Ioi 0 3 (by norm_num) zero_lt_one hB
    obtain ⟨hi13, hv13⟩ := integral_pow_div_linear_pow_Ioi 1 3 (by norm_num) zero_lt_one hB
    obtain ⟨hi14, hv14⟩ := integral_pow_div_linear_pow_Ioi 1 4 (by norm_num) zero_lt_one hB
    have hrewrite : ∀ v ∈ Set.Ioi (0 : ℝ),
        (1 + v) / (12 * A ^ 2 * (1 + v * B) ^ 3) + v / (4 * A * (1 + v * B) ^ 4) =
        ((1 / (12 * A ^ 2)) * (v ^ 0 / (1 + B * v) ^ 3) +
        (1 / (12 * A ^ 2)) * (v ^ 1 / (1 + B * v) ^ 3)) +
        (1 / (4 * A)) * (v ^ 1 / (1 + B * v) ^ 4) := by
      intro v _; simp only [pow_zero, pow_one, div_eq_mul_inv, mul_inv]; ring
    have ha1 : IntegrableOn (fun v : ℝ => (1 / (12 * A ^ 2)) * (v ^ 0 / (1 + B * v) ^ 3)) (Set.Ioi 0) :=
      hi03.const_mul (1 / (12 * A ^ 2))
    have ha2 : IntegrableOn (fun v : ℝ => (1 / (12 * A ^ 2)) * (v ^ 1 / (1 + B * v) ^ 3)) (Set.Ioi 0) :=
      hi13.const_mul (1 / (12 * A ^ 2))
    have ha3 : IntegrableOn (fun v : ℝ => (1 / (4 * A)) * (v ^ 1 / (1 + B * v) ^ 4)) (Set.Ioi 0) :=
      hi14.const_mul (1 / (4 * A))
    have ha12 : IntegrableOn (fun v : ℝ =>
        (1 / (12 * A ^ 2)) * (v ^ 0 / (1 + B * v) ^ 3) +
        (1 / (12 * A ^ 2)) * (v ^ 1 / (1 + B * v) ^ 3)) (Set.Ioi 0) := ha1.add ha2
    have hint : IntegrableOn (fun v : ℝ =>
        (1 + v) / (12 * A ^ 2 * (1 + v * B) ^ 3) + v / (4 * A * (1 + v * B) ^ 4)) (Set.Ioi 0) := by
      refine (ha12.add ha3).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      exact (hrewrite v hv).symm
    have hnn : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        0 ≤ (1 + v) / (12 * A ^ 2 * (1 + v * B) ^ 3) + v / (4 * A * (1 + v * B) ^ 4) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv0 : 0 < v := hv
      positivity
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn]
    rw [setIntegral_congr_fun measurableSet_Ioi hrewrite,
      integral_add ha12 ha3, integral_add ha1 ha2,
      integral_const_mul, integral_const_mul, integral_const_mul, hv03, hv13, hv14]
    congr 1
    simp only [Nat.factorial]
    field_simp [hA.ne', hB.ne']
    ring
  have hlint : ∫⁻ x : EuclideanSpace ℝ (Fin (2 * 3 + 2)),
      ENNReal.ofReal (1 / (‖x‖ ^ (2 * 3) * ‖x - vecE1 (2 * 3 + 2)‖ ^ (2 * 3) *
        ‖x - vecEmb (2 * 3 + 2) z‖ ^ (2 * 3))) =
      ENNReal.ofReal (Real.pi ^ 4 * ((A + B + 1) / (8 * (A * B) ^ 2))) := by
    refine hred.trans ?_
    simp only [Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner, houter]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [Nat.factorial]
    field_simp [hA.ne', hB.ne']
    ring
  have hboch : ∫ x : EuclideanSpace ℝ (Fin (2 * 3 + 2)),
      1 / (‖x‖ ^ (2 * 3) * ‖x - vecE1 (2 * 3 + 2)‖ ^ (2 * 3) *
        ‖x - vecEmb (2 * 3 + 2) z‖ ^ (2 * 3)) =
      Real.pi ^ 4 * ((A + B + 1) / (8 * (A * B) ^ 2)) := by
    have hden_cont : Continuous (fun x : EuclideanSpace ℝ (Fin (2 * 3 + 2)) =>
        ‖x‖ ^ (2 * 3) * ‖x - vecE1 (2 * 3 + 2)‖ ^ (2 * 3) * ‖x - vecEmb (2 * 3 + 2) z‖ ^ (2 * 3)) :=
      ((continuous_norm.pow _).mul ((continuous_id.sub continuous_const).norm.pow _)).mul
        ((continuous_id.sub continuous_const).norm.pow _)
    have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin (2 * 3 + 2)) =>
        1 / (‖x‖ ^ (2 * 3) * ‖x - vecE1 (2 * 3 + 2)‖ ^ (2 * 3) *
          ‖x - vecEmb (2 * 3 + 2) z‖ ^ (2 * 3))) volume :=
      (Measurable.div measurable_const hden_cont.measurable).aestronglyMeasurable
    have hnn : 0 ≤ᵐ[volume] (fun x : EuclideanSpace ℝ (Fin (2 * 3 + 2)) =>
        1 / (‖x‖ ^ (2 * 3) * ‖x - vecE1 (2 * 3 + 2)‖ ^ (2 * 3) *
          ‖x - vecEmb (2 * 3 + 2) z‖ ^ (2 * 3))) :=
      Filter.Eventually.of_forall fun x => by positivity
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae hnn hmeas, hlint,
      ENNReal.toReal_ofReal (by positivity)]
  dsimp only [f2Graphical]
  rw [hboch]
  dsimp only [A, B]
  rw [show (3 : ℕ) + 1 = 4 from rfl]
  have hpi : Real.pi ^ 4 ≠ 0 := pow_ne_zero 4 Real.pi_ne_zero
  field_simp [hpi]

private lemma complex_mul_star_eq_norm_sq (w : ℂ) :
    w * star w = ((‖w‖ : ℂ) ^ 2) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; rfl

theorem prove_claim_2 : claim_2 := by
  intro z hz0 hz1
  rw [f2Graphical_two_val z hz0 hz1]
  have h1 : z * star z = ((‖z‖ : ℂ) ^ 2) := complex_mul_star_eq_norm_sq z
  have h2 : (z - 1) * (star z - 1) = ((‖z - 1‖ : ℂ) ^ 2) := by
    simpa [star_sub, star_one] using complex_mul_star_eq_norm_sq (z - 1)
  have hprod : z * star z * (z - 1) * (star z - 1) = ((‖z‖ ^ 2 * ‖z - 1‖ ^ 2 : ℝ) : ℂ) := by
    calc z * star z * (z - 1) * (star z - 1)
        = (z * star z) * ((z - 1) * (star z - 1)) := by ring
      _ = ((‖z‖ : ℂ) ^ 2) * ((‖z - 1‖ : ℂ) ^ 2) := by rw [h1, h2]
      _ = ((‖z‖ ^ 2 * ‖z - 1‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hprod]
  push_cast
  rfl

theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  have h1 := h (-1) (by norm_num) (by norm_num)
  have h2 := f2Graphical_three_val (-1) (by norm_num) (by norm_num)
  rw [h2] at h1
  norm_num [star_neg, star_one] at h1

/-! ## Proof for claim_4 (Refutation of Lemma 3.34) -/

theorem refute_claim_4 : ¬ claim_4 := by
  intro h
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => Real.exp (-(‖x‖ ^ 2))
  let fC : ℂ → ℝ := fun z => Real.exp (-(‖z‖ ^ 2))
  have hlint_f : ∫⁻ x : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (f x) =
      ENNReal.ofReal (Real.sqrt Real.pi ^ 3) := by
    have hg := lintegral_gaussian_euclidean 3 zero_lt_one (fun _ => 0)
    have hrew : (fun x : EuclideanSpace ℝ (Fin 3) => ENNReal.ofReal (f x)) =
        (fun x : EuclideanSpace ℝ (Fin 3) =>
          ENNReal.ofReal (Real.exp (-(1 * ∑ i : Fin 3, (x i - 0) ^ 2)))) := by
      funext x
      dsimp only [f]
      rw [EuclideanSpace.real_norm_sq_eq]
      simp
    rw [hrew, hg, div_one]
  have hf_int : Integrable f := by
    refine ⟨(by fun_prop : Continuous f).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hrew : (fun x : EuclideanSpace ℝ (Fin 3) => ‖f x‖ₑ) =
        (fun x : EuclideanSpace ℝ (Fin 3) => ENNReal.ofReal (f x)) := by
      funext x
      rw [← ofReal_norm_eq_enorm, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hrew, hlint_f]
    exact ENNReal.ofReal_lt_top
  have hsym : ∀ z : ℂ, fC (star z) = fC z := fun z => by
    dsimp only [fC]; rw [norm_star]
  have hcoord : ∀ x : EuclideanSpace ℝ (Fin 3), f x = fC (toComplexCoord (by norm_num) x) := by
    intro x
    dsimp only [f, fC, toComplexCoord]
    congr 2
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only
    have hle : (x ⟨0, by norm_num⟩) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ _)
    rw [Real.mul_self_sqrt (sub_nonneg.mpr hle)]
    ring
  have hclaim := h 3 (by norm_num) f fC hf_int hsym hcoord
  have hlhs : ∫ x : EuclideanSpace ℝ (Fin 3), f x = Real.sqrt Real.pi ^ 3 := by
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)
      (by fun_prop : Continuous f).aestronglyMeasurable,
      hlint_f, ENNReal.toReal_ofReal (by positivity)]
  have hlhs_val : (1 / Real.pi ^ ((3 : ℝ) / 2)) * ∫ x : EuclideanSpace ℝ (Fin 3), f x = 1 := by
    rw [hlhs]
    have hpi : Real.pi ^ ((3 : ℝ) / 2) = Real.sqrt Real.pi ^ 3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
      norm_num
    rw [hpi, one_div_mul_cancel (pow_ne_zero 3 (Real.sqrt_pos.mpr Real.pi_pos).ne')]
  -- Evaluate RHS = 0
  have hrhs : ∫ z : ℂ, (fC z : ℂ) * (z - star z) ^ (3 - 2) = 0 := by
    have hmp := Complex.volume_preserving_equiv_real_prod.symm
    rw [← hmp.integral_comp Complex.measurableEquivRealProd.symm.measurableEmbedding]
    have hrew : (fun p : ℝ × ℝ => (fC (Complex.measurableEquivRealProd.symm p) : ℂ) *
        (Complex.measurableEquivRealProd.symm p - star (Complex.measurableEquivRealProd.symm p)) ^ 1) =
        (fun p : ℝ × ℝ => (Real.exp (-p.1 ^ 2) : ℂ) *
          ((Real.exp (-p.2 ^ 2) : ℂ) * (2 * Complex.I * (p.2 : ℂ)))) := by
      funext ⟨x, y⟩
      have hmk : Complex.measurableEquivRealProd.symm (x, y) = Complex.mk x y := rfl
      rw [hmk]
      dsimp only [fC]
      rw [pow_one, Complex.sq_norm, Complex.normSq_apply]
      have hsub : (Complex.mk x y - star (Complex.mk x y)) = 2 * Complex.I * (y : ℂ) := by
        apply Complex.ext <;> simp <;> ring
      rw [hsub]
      simp only [show -(x * x + y * y) = -x ^ 2 + -y ^ 2 by ring, Real.exp_add]
      push_cast; ring
    rw [show 3 - 2 = 1 from rfl, hrew, Measure.volume_eq_prod]
    rw [MeasureTheory.integral_prod_mul
      (f := fun x : ℝ => (Real.exp (-x ^ 2) : ℂ))
      (g := fun y : ℝ => (Real.exp (-y ^ 2) : ℂ) * (2 * Complex.I * (y : ℂ)))]
    have hodd : ∫ y : ℝ, (Real.exp (-y ^ 2) : ℂ) * (2 * Complex.I * (y : ℂ)) = 0 := by
      have hneg := MeasureTheory.integral_neg_eq_self
        (fun y : ℝ => (Real.exp (-y ^ 2) : ℂ) * (2 * Complex.I * (y : ℂ))) volume
      have hflip : ∫ y : ℝ, (Real.exp (-(-y) ^ 2) : ℂ) * (2 * Complex.I * ((-y : ℝ) : ℂ)) =
          -∫ y : ℝ, (Real.exp (-y ^ 2) : ℂ) * (2 * Complex.I * (y : ℂ)) := by
        rw [← integral_neg]
        congr 1; funext y
        simp only [neg_sq, Complex.ofReal_neg]; ring
      rw [hflip] at hneg
      have h2 : (2 : ℂ) * ∫ y : ℝ, (Real.exp (-y ^ 2) : ℂ) * (2 * Complex.I * (y : ℂ)) = 0 := by
        linear_combination -hneg
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [hodd, mul_zero]
  simp only [Nat.cast_ofNat] at hclaim
  rw [hlhs_val, hrhs, mul_zero] at hclaim
  norm_num at hclaim

/-! ## Helpers and proof for claim_5 (Proposition 5.2) -/

private lemma hasDerivAt_comp_ofReal {e : ℂ → ℂ} {e' : ℂ} {r : ℝ} (h : HasDerivAt e e' (r : ℂ)) :
    HasDerivAt (fun t : ℝ => e (t : ℂ)) e' r := by
  have A : HasFDerivAt ((↑) : ℝ → ℂ) Complex.ofRealCLM r := Complex.ofRealCLM.hasFDerivAt
  have B : HasFDerivAt e ((ContinuousLinearMap.smulRight 1 e' : ℂ →L[ℂ] ℂ).restrictScalars ℝ) (r : ℂ) :=
    h.hasFDerivAt.restrictScalars ℝ
  simpa [Function.comp_def] using (B.comp r A).hasDerivAt

private lemma continuous_complex_polarCoord_symm :
    Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
  have h : (fun p : ℝ × ℝ => Complex.polarCoord.symm p) =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) := by
    funext ⟨r, θ⟩; simp [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
  rw [h]; fun_prop

private lemma integrableOn_inv_sub_ball (a : ℂ) (R : ℝ) :
    IntegrableOn (fun x : ℂ => (x - a)⁻¹) (Metric.ball 0 R) := by
  have hS : IntegrableOn (fun y : ℂ => y⁻¹) (Metric.ball 0 (max R 0 + ‖a‖)) := by
    let S : ℝ := max R 0 + ‖a‖
    have hmeas : AEStronglyMeasurable (fun y : ℂ => y⁻¹) (volume.restrict (Metric.ball 0 S)) := by
      fun_prop
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral, ← lintegral_indicator measurableSet_ball]
    rw [← Complex.lintegral_comp_polarCoord_symm]
    have hle : ∀ p ∈ polarCoord.target,
        ENNReal.ofReal p.1 • (Metric.ball (0 : ℂ) S).indicator (fun y => ‖y⁻¹‖ₑ)
          (Complex.polarCoord.symm p) ≤
        (Set.Ioo 0 S ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator (fun _ => (1 : ℝ≥0∞)) p := by
      intro p hp
      rcases p with ⟨r, θ⟩
      have hr : 0 < r := hp.1
      have hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi := hp.2
      by_cases hrS : r < S
      · have hmem : Complex.polarCoord.symm (r, θ) ∈ Metric.ball (0 : ℂ) S := by
          simp [Metric.mem_ball, Complex.norm_polarCoord_symm, abs_of_pos hr, hrS]
        have hmem2 : (r, θ) ∈ Set.Ioo 0 S ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hr, hrS⟩, hθ⟩
        have hnz : Complex.polarCoord.symm (r, θ) ≠ 0 := by
          intro h0
          have := congrArg norm h0
          rw [Complex.norm_polarCoord_symm, abs_of_pos hr, norm_zero] at this
          exact hr.ne' this
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem2, smul_eq_mul, enorm_inv hnz,
          ← ofReal_norm_eq_enorm, Complex.norm_polarCoord_symm, abs_of_pos hr,
          ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top]
      · have hnmem : Complex.polarCoord.symm (r, θ) ∉ Metric.ball (0 : ℂ) S := by
          simp [Metric.mem_ball, Complex.norm_polarCoord_symm, abs_of_pos hr, hrS]
        rw [Set.indicator_of_notMem hnmem, smul_zero]
        exact zero_le'
    calc ∫⁻ p in polarCoord.target,
            ENNReal.ofReal p.1 • (Metric.ball (0 : ℂ) S).indicator (fun y => ‖y⁻¹‖ₑ)
              (Complex.polarCoord.symm p)
        ≤ ∫⁻ p in polarCoord.target,
            (Set.Ioo 0 S ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator (fun _ => (1 : ℝ≥0∞)) p :=
          setLIntegral_mono_ae
            ((measurable_const.indicator (measurableSet_Ioo.prod measurableSet_Ioo)).aemeasurable)
            (ae_of_all _ hle)
      _ ≤ ∫⁻ p : ℝ × ℝ,
            (Set.Ioo 0 S ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator (fun _ => (1 : ℝ≥0∞)) p :=
          setLIntegral_le_lintegral _ _
      _ = volume (Set.Ioo 0 S ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
          rw [lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo), setLIntegral_one]
      _ < ⊤ := by
          rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hshift : IntegrableOn (fun x : ℂ => (x - a)⁻¹) (Metric.ball a (max R 0 + ‖a‖)) := by
    have hind : Integrable ((Metric.ball (0 : ℂ) (max R 0 + ‖a‖)).indicator (fun y : ℂ => y⁻¹)) :=
      (integrable_indicator_iff measurableSet_ball).mpr hS
    have hcomp : Integrable (fun x : ℂ =>
        (Metric.ball (0 : ℂ) (max R 0 + ‖a‖)).indicator (fun y : ℂ => y⁻¹) (x - a)) :=
      hind.comp_sub_right a
    rw [← integrable_indicator_iff measurableSet_ball]
    refine hcomp.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hx : x ∈ Metric.ball a (max R 0 + ‖a‖)
    · have hx' : x - a ∈ Metric.ball (0 : ℂ) (max R 0 + ‖a‖) := by
        simpa [Metric.mem_ball, dist_eq_norm] using hx
      rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx]
    · have hx' : x - a ∉ Metric.ball (0 : ℂ) (max R 0 + ‖a‖) := by
        simpa [Metric.mem_ball, dist_eq_norm] using hx
      rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
  refine hshift.mono_set ?_
  intro x hx
  simp only [Metric.mem_ball, dist_eq_norm, sub_zero] at hx ⊢
  calc ‖x - a‖ ≤ ‖x‖ + ‖a‖ := norm_sub_le x a
    _ < R + ‖a‖ := by linarith
    _ ≤ max R 0 + ‖a‖ := by linarith [le_max_left R 0]

private lemma integrableOn_polar_of_ball {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : IntegrableOn g (Metric.ball 0 R)) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 • g (Complex.polarCoord.symm p))
      (Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
  have hind : Integrable ((Metric.ball (0 : ℂ) R).indicator g) :=
    (integrable_indicator_iff measurableSet_ball).mpr hg
  have hq : Measure.QuasiMeasurePreserving (fun p : ℝ × ℝ => Complex.polarCoord.symm p)
      (volume.restrict polarCoord.target) volume := by
    refine ⟨continuous_complex_polarCoord_symm.measurable.aemeasurable, ?_⟩
    rw [Measure.AbsolutelyContinuous]
    intro s h0
    obtain ⟨t, hst, ht_meas, ht0⟩ := exists_measurable_superset_of_null h0
    refine measure_mono_null hst ?_
    have hlint : ∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 • t.indicator (fun _ => (1 : ℝ≥0∞))
          (Complex.polarCoord.symm p) = 0 := by
      rw [Complex.lintegral_comp_polarCoord_symm, lintegral_indicator ht_meas, setLIntegral_one, ht0]
    have hzero := (lintegral_eq_zero_iff (by
      exact (ENNReal.measurable_ofReal.comp measurable_fst).mul
        ((measurable_const.indicator ht_meas).comp continuous_complex_polarCoord_symm.measurable))).mp hlint
    rw [Measure.map_apply continuous_complex_polarCoord_symm.measurable ht_meas,
      Measure.restrict_apply (ht_meas.preimage continuous_complex_polarCoord_symm.measurable)]
    have hsub : (fun p : ℝ × ℝ => Complex.polarCoord.symm p) ⁻¹' t ∩ polarCoord.target ⊆
        {p ∈ polarCoord.target | ENNReal.ofReal p.1 •
          t.indicator (fun _ => (1 : ℝ≥0∞)) (Complex.polarCoord.symm p) ≠ 0} := by
      intro p ⟨hp1, hp2⟩
      refine ⟨hp2, ?_⟩
      have h1 : t.indicator (fun _ => (1 : ℝ≥0∞)) (Complex.polarCoord.symm p) = 1 :=
        Set.indicator_of_mem (s := t) (f := fun _ => (1 : ℝ≥0∞)) (Set.mem_preimage.mp hp1)
      rw [h1, smul_eq_mul, mul_one]
      exact (ENNReal.ofReal_pos.mpr hp2.1).ne'
    have hmeas0 : volume ((fun p : ℝ × ℝ => Complex.polarCoord.symm p) ⁻¹' t ∩ polarCoord.target) ≤
        volume {p ∈ polarCoord.target | ENNReal.ofReal p.1 •
          t.indicator (fun _ => (1 : ℝ≥0∞)) (Complex.polarCoord.symm p) ≠ 0} :=
      measure_mono hsub
    have hzero2 : volume {p ∈ polarCoord.target | ENNReal.ofReal p.1 •
        t.indicator (fun _ => (1 : ℝ≥0∞)) (Complex.polarCoord.symm p) ≠ 0} = 0 := by
      have hzero' : ∀ᵐ p ∂(volume.restrict polarCoord.target),
          ENNReal.ofReal p.1 • t.indicator (fun _ => (1 : ℝ≥0∞)) (Complex.polarCoord.symm p) = 0 :=
        hzero
      rw [ae_restrict_iff' polarCoord.open_target.measurableSet] at hzero'
      exact measure_mono_null (fun p ⟨hp1, hp2⟩ => fun h => hp2 (h hp1)) hzero'
    exact le_antisymm (hmeas0.trans_eq hzero2) (zero_le')
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => p.1 • g (Complex.polarCoord.symm p))
      (volume.restrict (Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi)) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => p.1 • (Metric.ball (0 : ℂ) R).indicator g
        (Complex.polarCoord.symm p)) (volume.restrict polarCoord.target) :=
      continuous_fst.aestronglyMeasurable.smul (hind.aestronglyMeasurable.comp_quasiMeasurePreserving hq)
    have hsub : Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
      intro ⟨r, θ⟩ ⟨hr, hθ⟩; exact ⟨hr.1, hθ⟩
    refine (h1.mono_set hsub).congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    have hmem : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) R := by
      simp [Metric.mem_ball, Complex.norm_polarCoord_symm, abs_of_pos hp.1.1, hp.1.2]
    rw [Set.indicator_of_mem hmem]
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  have hfin : ∫⁻ p in polarCoord.target,
      ENNReal.ofReal p.1 • ‖(Metric.ball (0 : ℂ) R).indicator g (Complex.polarCoord.symm p)‖ₑ < ⊤ := by
    have hlin := Complex.lintegral_comp_polarCoord_symm (fun z => ‖(Metric.ball (0 : ℂ) R).indicator g z‖ₑ)
    rw [hlin]
    exact hind.hasFiniteIntegral
  refine lt_of_le_of_lt ?_ hfin
  have hsub : Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
    intro ⟨r, θ⟩ ⟨hr, hθ⟩; exact ⟨hr.1, hθ⟩
  calc ∫⁻ p in Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ‖p.1 • g (Complex.polarCoord.symm p)‖ₑ
      = ∫⁻ p in Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal p.1 • ‖(Metric.ball (0 : ℂ) R).indicator g (Complex.polarCoord.symm p)‖ₑ := by
        refine setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => ?_
        have hmem : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) R := by
          simp [Metric.mem_ball, Complex.norm_polarCoord_symm, abs_of_pos hp.1.1, hp.1.2]
        rw [Set.indicator_of_mem hmem, enorm_smul, Real.enorm_eq_ofReal hp.1.1.le, smul_eq_mul]
    _ ≤ ∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 • ‖(Metric.ball (0 : ℂ) R).indicator g (Complex.polarCoord.symm p)‖ₑ :=
        lintegral_mono_set hsub

private lemma integral_ball_polar {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : IntegrableOn g (Metric.ball 0 R)) :
    ∫ x in Metric.ball (0 : ℂ) R, g x =
      ∫ r in Set.Ioo 0 R, r • ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 r θ) := by
  have h1 : ∫ x in Metric.ball (0 : ℂ) R, g x =
      ∫ x : ℂ, (Metric.ball (0 : ℂ) R).indicator g x :=
    (integral_indicator measurableSet_ball).symm
  rw [h1, ← Complex.integral_comp_polarCoord_symm]
  have hdom : ∫ p in polarCoord.target,
        p.1 • (Metric.ball (0 : ℂ) R).indicator g (Complex.polarCoord.symm p) =
      ∫ p in Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 • g (Complex.polarCoord.symm p) := by
    have hsub : Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
      intro ⟨r, θ⟩ ⟨hr, hθ⟩; exact ⟨hr.1, hθ⟩
    rw [MeasureTheory.setIntegral_congr_fun polarCoord.open_target.measurableSet
      (g := (Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
        (fun p : ℝ × ℝ => p.1 • g (Complex.polarCoord.symm p))) (fun p hp => ?_)]
    · rw [MeasureTheory.setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
      rw [Set.inter_eq_right.mpr hsub]
    · have hp1 : 0 < p.1 := hp.1
      by_cases hp' : p.1 < R
      · have hmem : p ∈ Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hp1, hp'⟩, hp.2⟩
        have hball : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) R := by
          simp [Metric.mem_ball, Complex.norm_polarCoord_symm, abs_of_pos hp1, hp']
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hball]
      · have hnmem : p ∉ Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hp' h.1.2
        have hnball : Complex.polarCoord.symm p ∉ Metric.ball (0 : ℂ) R := by
          simp [Metric.mem_ball, Complex.norm_polarCoord_symm, abs_of_pos hp1, hp']
        rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hnball, smul_zero]
  rw [hdom]
  have hpi := integrableOn_polar_of_ball hR hg
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hpi]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  rw [integral_smul]
  congr 1
  have hper : Function.Periodic (fun θ : ℝ => g (circleMap 0 r θ)) (2 * Real.pi) := by
    intro θ
    simp [circleMap, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I]
  have hcm : ∀ θ : ℝ, Complex.polarCoord.symm (r, θ) = circleMap 0 r θ := by
    intro θ
    simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]
  simp_rw [hcm]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
  simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using hshift

private lemma circleIntegral_inv_sub_eq_zero_of_lt {w : ℂ} {r : ℝ} (hr : 0 < r) (hw : r < ‖w‖) :
    (∮ z in C(0, r), (z - w)⁻¹) = 0 := by
  have hdiff : DiffContOnCl ℂ (fun z : ℂ => (z - w)⁻¹) (Metric.ball 0 r) := by
    refine DifferentiableOn.diffContOnCl ?_
    intro z hz
    rw [closure_ball (0 : ℂ) hr.ne'] at hz
    have hne : z - w ≠ 0 := by
      intro heq
      have : z = w := sub_eq_zero.mp heq
      subst this
      have : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall] using hz
      linarith
    exact ((differentiableAt_id.sub_const w).inv hne).differentiableWithinAt
  exact hdiff.circleIntegral_eq_zero hr.le

private lemma angular_int_inv_sub {a : ℂ} {r : ℝ} (hr : 0 < r) (hne : r ≠ ‖a‖) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (circleMap 0 r θ - a)⁻¹ =
      if r < ‖a‖ then -(2 * (Real.pi : ℂ)) / a else 0 := by
  have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), (circleMap 0 r θ - a)⁻¹ =
      Complex.I⁻¹ * ∮ z in C(0, r), (z * (z - a))⁻¹ := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hz : circleMap 0 r θ ≠ 0 := by simp [circleMap, hr.ne', Complex.exp_ne_zero]
    rw [deriv_circleMap, smul_eq_mul]
    field_simp [hz, Complex.I_ne_zero]
  rw [h1]
  by_cases ha0 : a = 0
  · subst ha0
    have hnot : ¬(r < ‖(0 : ℂ)‖) := by simp [hr.le]
    rw [if_neg hnot]
    have hci : (∮ z in C(0, r), (z * (z - 0))⁻¹) = 0 := by
      have hrew : (fun z : ℂ => (z * (z - 0))⁻¹) = (fun z : ℂ => (z - 0) ^ (-2 : ℤ)) := by
        funext z; simp [zpow_neg, sq, mul_inv]
      rw [hrew]
      exact circleIntegral.integral_sub_zpow_of_ne (by norm_num) 0 0 r
    rw [hci, mul_zero]
  · have hpf : ∀ z ∈ Metric.sphere (0 : ℂ) r,
        (z * (z - a))⁻¹ = a⁻¹ * ((z - a)⁻¹ - (z - 0)⁻¹) := by
      intro z hz
      have hz0 : z ≠ 0 := by
        intro h; subst h; simp [Metric.mem_sphere] at hz; linarith
      have hza : z - a ≠ 0 := by
        intro h
        have : z = a := sub_eq_zero.mp h
        subst this
        simp [Metric.mem_sphere] at hz
        exact hne hz.symm
      field_simp [ha0, hz0, hza]
      ring
    have hint_a : CircleIntegrable (fun z : ℂ => (z - a)⁻¹) 0 r := by
      refine ContinuousOn.circleIntegrable hr.le ?_
      intro z hz
      have hza : z - a ≠ 0 := by
        intro h; have : z = a := sub_eq_zero.mp h; subst this
        simp [Metric.mem_sphere] at hz; exact hne hz.symm
      exact ((continuousAt_id.sub continuousAt_const).inv₀ hza).continuousWithinAt
    have hint_0 : CircleIntegrable (fun z : ℂ => (z - 0)⁻¹) 0 r := by
      refine ContinuousOn.circleIntegrable hr.le ?_
      intro z hz
      have hz0 : z - 0 ≠ 0 := by
        simp only [sub_zero]; intro h; subst h; simp [Metric.mem_sphere] at hz; linarith
      exact ((continuousAt_id.sub continuousAt_const).inv₀ hz0).continuousWithinAt
    rw [circleIntegral.integral_congr hr.le hpf, circleIntegral.integral_const_mul,
      circleIntegral.integral_sub hint_a hint_0]
    have hc0 : (∮ z in C(0, r), (z - 0)⁻¹) = 2 * Real.pi * Complex.I :=
      circleIntegral.integral_sub_inv_of_mem_ball (by simpa [Metric.mem_ball] using hr)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [if_pos hlt, circleIntegral_inv_sub_eq_zero_of_lt hr hlt, hc0]
      field_simp [ha0, Complex.I_ne_zero]
      ring
    · rw [if_neg (not_lt.mpr hgt.le)]
      have hca : (∮ z in C(0, r), (z - a)⁻¹) = 2 * Real.pi * Complex.I :=
        circleIntegral.integral_sub_inv_of_mem_ball (by simpa [Metric.mem_ball] using hgt)
      rw [hca, hc0, sub_self, mul_zero, mul_zero]

private lemma part1_claim_5 (a : ℂ) (R : ℝ) (hR : ‖a‖ < R) :
    (1 / (Real.pi : ℂ)) * (∫ x in Metric.ball (0 : ℂ) R, 1 / (x - a)) = -star a := by
  have hRpos : 0 < R := lt_of_le_of_lt (norm_nonneg a) hR
  have hint := integrableOn_inv_sub_ball a R
  have h1 : (fun x : ℂ => 1 / (x - a)) = (fun x : ℂ => (x - a)⁻¹) := by funext x; simp [one_div]
  rw [h1, integral_ball_polar hRpos hint]
  have hae : ∀ᵐ r ∂(volume.restrict (Set.Ioo 0 R)),
      r • (∫ θ in (0 : ℝ)..(2 * Real.pi), (circleMap 0 r θ - a)⁻¹) =
      (if r < ‖a‖ then (r : ℂ) * (-(2 * (Real.pi : ℂ)) / a) else 0) := by
    have hnull : volume ({‖a‖} : Set ℝ) = 0 := measure_singleton _
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with r hr hne
    have hne' : r ≠ ‖a‖ := by simpa using hne
    rw [angular_int_inv_sub hr.1 hne']
    split_ifs <;> simp [Complex.real_smul]
  rw [integral_congr_ae hae]
  by_cases ha0 : a = 0
  · subst ha0
    have hzero : ∀ r ∈ Set.Ioo (0 : ℝ) R,
        (if r < ‖(0 : ℂ)‖ then (r : ℂ) * (-(2 * (Real.pi : ℂ)) / 0) else 0) = 0 := by
      intro r hr; rw [norm_zero, if_neg (not_lt.mpr hr.1.le)]
    rw [setIntegral_congr_fun measurableSet_Ioo hzero]
    simp
  · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    have hsplit : ∫ r in Set.Ioo (0 : ℝ) R,
        (if r < ‖a‖ then (r : ℂ) * (-(2 * (Real.pi : ℂ)) / a) else 0) =
        ∫ r in Set.Ioo (0 : ℝ) ‖a‖, (r : ℂ) * (-(2 * (Real.pi : ℂ)) / a) := by
      have hind : ∀ r ∈ Set.Ioo (0 : ℝ) R,
          (if r < ‖a‖ then (r : ℂ) * (-(2 * (Real.pi : ℂ)) / a) else 0) =
          (Set.Ioo (0 : ℝ) ‖a‖).indicator (fun r => (r : ℂ) * (-(2 * (Real.pi : ℂ)) / a)) r := by
        intro r hr
        by_cases hlt : r < ‖a‖
        · simp [hlt, Set.mem_Ioo, hr.1]
        · simp [hlt, Set.mem_Ioo]
      rw [setIntegral_congr_fun measurableSet_Ioo hind,
        MeasureTheory.setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_right hR.le)]
    rw [hsplit, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ha_pos.le,
      intervalIntegral.integral_mul_const]
    have hr_int : ∫ r in (0 : ℝ)..‖a‖, (r : ℂ) = ((‖a‖ ^ 2 / 2 : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_ofReal]
      congr 1
      have := integral_id (a := (0 : ℝ)) (b := ‖a‖)
      simpa using this
    rw [hr_int]
    have hnorm : ((‖a‖ : ℂ) ^ 2) = a * star a := (complex_mul_star_eq_norm_sq a).symm
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    rw [hnorm]
    field_simp [hpi, ha0]

private lemma integrableOn_inv_prod_ball {a b : ℂ} (hab : a ≠ b) (R : ℝ) :
    IntegrableOn (fun x : ℂ => ((x - a) * (star x - star b))⁻¹) (Metric.ball 0 R) := by
  let δ : ℝ := ‖a - b‖ / 2
  have hδ : 0 < δ := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab))
  have hdom : IntegrableOn (fun x : ℂ => δ⁻¹ * (‖(x - a)⁻¹‖ + ‖(x - b)⁻¹‖)) (Metric.ball 0 R) :=
    ((integrableOn_inv_sub_ball a R).norm.add (integrableOn_inv_sub_ball b R).norm).const_mul δ⁻¹
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards with x
  have hstar : ‖star x - star b‖ = ‖x - b‖ := by
    rw [← star_sub, norm_star]
  rw [norm_inv, norm_mul, hstar]
  by_cases hxa : x = a
  · subst hxa; simp; positivity
  · by_cases hxb : x = b
    · subst hxb; simp; positivity
    · have ha_pos : 0 < ‖x - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxa)
      have hb_pos : 0 < ‖x - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxb)
      have htri : 2 * δ ≤ ‖x - a‖ + ‖x - b‖ := by
        have h1 : ‖a - b‖ = ‖(x - b) - (x - a)‖ := by congr 1; ring
        have h2 : ‖(x - b) - (x - a)‖ ≤ ‖x - b‖ + ‖x - a‖ := norm_sub_le _ _
        dsimp only [δ]; linarith
      rcases le_or_gt δ ‖x - a‖ with h1 | h1
      · calc (‖x - a‖ * ‖x - b‖)⁻¹
            = ‖x - a‖⁻¹ * ‖x - b‖⁻¹ := mul_inv _ _
          _ ≤ δ⁻¹ * ‖x - b‖⁻¹ := by gcongr
          _ ≤ δ⁻¹ * (‖(x - a)⁻¹‖ + ‖(x - b)⁻¹‖) := by
              rw [norm_inv, norm_inv]
              exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
      · have h2 : δ ≤ ‖x - b‖ := by linarith
        calc (‖x - a‖ * ‖x - b‖)⁻¹
            = ‖x - b‖⁻¹ * ‖x - a‖⁻¹ := by rw [mul_inv, mul_comm]
          _ ≤ δ⁻¹ * ‖x - a‖⁻¹ := by gcongr
          _ ≤ δ⁻¹ * (‖(x - a)⁻¹‖ + ‖(x - b)⁻¹‖) := by
              rw [norm_inv, norm_inv]
              exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

private lemma complex_log_re_pos_of_norm_le_one {w : ℂ} (hw : ‖w‖ ≤ 1) (hne : w ≠ 1) :
    0 < (1 - w).re := by
  simp only [Complex.sub_re, Complex.one_re, sub_pos]
  by_contra hle
  push_neg at hle
  have hre : w.re = 1 := le_antisymm ((Complex.re_le_norm w).trans hw) hle
  have him : w.im = 0 := by
    have hsq : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
      have : ‖w‖ ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith [norm_nonneg w]) hw
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      nlinarith
    rw [hre] at hsq
    nlinarith [sq_nonneg w.im]
  exact hne (Complex.ext hre him)

private lemma complex_log_add_log_star {u : ℂ} (hu : 0 < u.re) :
    Complex.log u + Complex.log (star u) = (Real.log (‖u‖ ^ 2) : ℂ) := by
  have harg : u.arg ≠ Real.pi := by
    intro h
    have hneg := (Complex.arg_eq_pi_iff.mp h).1
    linarith
  have hstar : Complex.log (star u) = star (Complex.log u) := by
    rw [Complex.star_def, Complex.log_conj u harg]
  rw [hstar, Complex.star_def, Complex.add_conj]
  simp only [Complex.log_re, Real.log_pow]
  push_cast; ring

private lemma angular_int_inv_prod {a b : ℂ} {r : ℝ} (hr : 0 < r)
    (hna : r ≠ ‖a‖) (hnb : r ≠ ‖b‖) (hnab : r ^ 2 ≠ ‖a‖ * ‖b‖) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((circleMap 0 r θ - a) * (star (circleMap 0 r θ) - star b))⁻¹ =
      if r < min ‖a‖ ‖b‖ then -(2 * (Real.pi : ℂ)) / ((r : ℂ) ^ 2 - a * star b)
      else if max ‖a‖ ‖b‖ < r then (2 * (Real.pi : ℂ)) / ((r : ℂ) ^ 2 - a * star b)
      else 0 := by
  have hden : (r : ℂ) ^ 2 - a * star b ≠ 0 := by
    intro h
    have heq : (r : ℂ) ^ 2 = a * star b := sub_eq_zero.mp h
    have hnorm := congrArg norm heq
    simp only [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le, norm_mul, norm_star] at hnorm
    exact hnab hnorm
  have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((circleMap 0 r θ - a) * (star (circleMap 0 r θ) - star b))⁻¹ =
      Complex.I⁻¹ * ∮ z in C(0, r), ((z - a) * ((r : ℂ) ^ 2 - star b * z))⁻¹ := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hz : circleMap 0 r θ ≠ 0 := by simp [circleMap, hr.ne', Complex.exp_ne_zero]
    have hstar : circleMap 0 r θ * star (circleMap 0 r θ) = (r : ℂ) ^ 2 := by
      rw [complex_mul_star_eq_norm_sq, norm_circleMap_zero, abs_of_pos hr]
    rw [deriv_circleMap, smul_eq_mul]
    have hfac : (r : ℂ) ^ 2 - star b * circleMap 0 r θ =
        circleMap 0 r θ * (star (circleMap 0 r θ) - star b) := by
      rw [mul_sub, hstar, mul_comm (circleMap 0 r θ) (star b)]
    have hza : circleMap 0 r θ - a ≠ 0 := by
      intro h; have : circleMap 0 r θ = a := sub_eq_zero.mp h
      have hn := congrArg norm this
      rw [norm_circleMap_zero, abs_of_pos hr] at hn; exact hna hn
    have hzb : star (circleMap 0 r θ) - star b ≠ 0 := by
      intro h; have : star (circleMap 0 r θ) = star b := sub_eq_zero.mp h
      have hn := congrArg norm this
      rw [norm_star, norm_star, norm_circleMap_zero, abs_of_pos hr] at hn; exact hnb hn
    rw [hfac]
    field_simp [Complex.I_ne_zero, hz, hza, hzb]
  rw [h1]
  by_cases hb0 : b = 0
  · subst hb0
    have hnotmin : ¬(r < min ‖a‖ ‖(0 : ℂ)‖) := by simp [hr.le]
    rw [if_neg hnotmin]
    have hmax : max ‖a‖ ‖(0 : ℂ)‖ = ‖a‖ := by simp [norm_nonneg]
    rw [hmax]
    have hrew : (fun z : ℂ => ((z - a) * ((r : ℂ) ^ 2 - star (0 : ℂ) * z))⁻¹) =
        (fun z : ℂ => ((r : ℂ) ^ 2)⁻¹ * (z - a)⁻¹) := by
      funext z; simp [mul_inv, mul_comm]
    rw [hrew, circleIntegral.integral_const_mul]
    rcases lt_or_gt_of_ne hna with hlt | hgt
    · rw [if_neg (not_lt.mpr hlt.le), circleIntegral_inv_sub_eq_zero_of_lt hr hlt,
        mul_zero, mul_zero]
    · rw [if_pos hgt, circleIntegral.integral_sub_inv_of_mem_ball (by simpa [Metric.mem_ball] using hgt)]
      simp only [star_zero, mul_zero, sub_zero]
      field_simp [Complex.I_ne_zero, (Complex.ofReal_ne_zero.mpr hr.ne')]
  · have hsb : star b ≠ 0 := star_ne_zero.mpr hb0
    let w : ℂ := (r : ℂ) ^ 2 / star b
    have hw_norm : ‖w‖ = r ^ 2 / ‖b‖ := by
      simp [w, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le, norm_star]
    have hpf : ∀ z ∈ Metric.sphere (0 : ℂ) r,
        ((z - a) * ((r : ℂ) ^ 2 - star b * z))⁻¹ =
        ((r : ℂ) ^ 2 - a * star b)⁻¹ * ((z - a)⁻¹ - (z - w)⁻¹) := by
      intro z hz
      have hza : z - a ≠ 0 := by
        intro h; have : z = a := sub_eq_zero.mp h; subst this
        simp [Metric.mem_sphere] at hz; exact hna hz.symm
      have hzw : z - w ≠ 0 := by
        intro h; have : z = w := sub_eq_zero.mp h; subst this
        simp [Metric.mem_sphere] at hz
        rw [hw_norm] at hz
        have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb0
        have heq : r ^ 2 = r * ‖b‖ := by
          have := (div_eq_iff hbpos.ne').mp hz
          linarith
        exact hnb (by nlinarith)
      have hfac : (r : ℂ) ^ 2 - star b * z = -(star b * (z - w)) := by
        dsimp only [w]; field_simp [hsb]; ring
      rw [hfac]
      field_simp [hden, hza, hzw, hsb]
      dsimp only [w]; field_simp [hsb]; ring
    have hint_a : CircleIntegrable (fun z : ℂ => (z - a)⁻¹) 0 r := by
      refine ContinuousOn.circleIntegrable hr.le ?_
      intro z hz
      have hza : z - a ≠ 0 := by
        intro h; have : z = a := sub_eq_zero.mp h; subst this
        simp [Metric.mem_sphere] at hz; exact hna hz.symm
      exact ((continuousAt_id.sub continuousAt_const).inv₀ hza).continuousWithinAt
    have hint_w : CircleIntegrable (fun z : ℂ => (z - w)⁻¹) 0 r := by
      refine ContinuousOn.circleIntegrable hr.le ?_
      intro z hz
      have hzw : z - w ≠ 0 := by
        intro h; have : z = w := sub_eq_zero.mp h; subst this
        simp [Metric.mem_sphere] at hz
        rw [hw_norm] at hz
        have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb0
        have heq : r ^ 2 = r * ‖b‖ := by
          have := (div_eq_iff hbpos.ne').mp hz
          linarith
        exact hnb (by nlinarith)
      exact ((continuousAt_id.sub continuousAt_const).inv₀ hzw).continuousWithinAt
    rw [circleIntegral.integral_congr hr.le hpf, circleIntegral.integral_const_mul,
      circleIntegral.integral_sub hint_a hint_w]
    have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb0
    have hw_lt : ‖w‖ < r ↔ r < ‖b‖ := by
      rw [hw_norm, div_lt_iff₀ hbpos]; constructor <;> intro h <;> nlinarith
    have hw_gt : r < ‖w‖ ↔ ‖b‖ < r := by
      rw [hw_norm, lt_div_iff₀ hbpos]; constructor <;> intro h <;> nlinarith
    rcases lt_or_gt_of_ne hna with hlt_a | hgt_a <;> rcases lt_or_gt_of_ne hnb with hlt_b | hgt_b
    · have hmin : r < min ‖a‖ ‖b‖ := lt_min hlt_a hlt_b
      rw [if_pos hmin, circleIntegral_inv_sub_eq_zero_of_lt hr hlt_a,
        circleIntegral.integral_sub_inv_of_mem_ball (by simpa [Metric.mem_ball] using hw_lt.mpr hlt_b)]
      field_simp [Complex.I_ne_zero, hden]; ring
    · have hnotmin : ¬(r < min ‖a‖ ‖b‖) := not_lt.mpr ((min_le_right _ _).trans hgt_b.le)
      have hnotmax : ¬(max ‖a‖ ‖b‖ < r) := not_lt.mpr (hlt_a.le.trans (le_max_left _ _))
      rw [if_neg hnotmin, if_neg hnotmax, circleIntegral_inv_sub_eq_zero_of_lt hr hlt_a,
        circleIntegral_inv_sub_eq_zero_of_lt hr (hw_gt.mpr hgt_b)]
      simp
    · have hnotmin : ¬(r < min ‖a‖ ‖b‖) := not_lt.mpr ((min_le_left _ _).trans hgt_a.le)
      have hnotmax : ¬(max ‖a‖ ‖b‖ < r) := not_lt.mpr (hlt_b.le.trans (le_max_right _ _))
      rw [if_neg hnotmin, if_neg hnotmax,
        circleIntegral.integral_sub_inv_of_mem_ball (by simpa [Metric.mem_ball] using hgt_a),
        circleIntegral.integral_sub_inv_of_mem_ball (by simpa [Metric.mem_ball] using hw_lt.mpr hlt_b)]
      simp
    · have hnotmin : ¬(r < min ‖a‖ ‖b‖) := not_lt.mpr ((min_le_left _ _).trans hgt_a.le)
      have hmax : max ‖a‖ ‖b‖ < r := max_lt hgt_a hgt_b
      rw [if_neg hnotmin, if_pos hmax,
        circleIntegral.integral_sub_inv_of_mem_ball (by simpa [Metric.mem_ball] using hgt_a),
        circleIntegral_inv_sub_eq_zero_of_lt hr (hw_gt.mpr hgt_b)]
      field_simp [Complex.I_ne_zero, hden]; ring

private lemma part2_exact_formula {a b : ℂ} (hab : a ≠ b) {R : ℝ} (hR : max ‖a‖ ‖b‖ < R) :
    (1 / (Real.pi : ℂ)) * (∫ x in Metric.ball (0 : ℂ) R, 1 / ((x - a) * (star x - star b))) -
      (Real.log (R ^ 2 / ‖a - b‖ ^ 2) : ℂ) =
    Complex.log (1 - a * star b / (R : ℂ) ^ 2) := by
  let m : ℝ := min ‖a‖ ‖b‖
  let M : ℝ := max ‖a‖ ‖b‖
  have hm_nonneg : 0 ≤ m := le_min (norm_nonneg a) (norm_nonneg b)
  have hmM : m ≤ M := min_le_max
  have hMR : M < R := hR
  have hRpos : 0 < R := lt_of_le_of_lt (hm_nonneg.trans hmM) hMR
  have h1 : (fun x : ℂ => 1 / ((x - a) * (star x - star b))) =
      (fun x : ℂ => ((x - a) * (star x - star b))⁻¹) := by funext x; simp [one_div]
  rw [h1, integral_ball_polar hRpos (integrableOn_inv_prod_ball hab R)]
  have hae : ∀ᵐ r ∂(volume.restrict (Set.Ioo 0 R)),
      r • (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((circleMap 0 r θ - a) * (star (circleMap 0 r θ) - star b))⁻¹) =
      (Set.Ioo 0 m).indicator (fun r => -(2 * (Real.pi : ℂ)) * (r : ℂ) / ((r : ℂ) ^ 2 - a * star b)) r +
      (Set.Ioo M R).indicator (fun r => (2 * (Real.pi : ℂ)) * (r : ℂ) / ((r : ℂ) ^ 2 - a * star b)) r := by
    have hnull : volume ({‖a‖, ‖b‖, Real.sqrt (‖a‖ * ‖b‖)} : Set ℝ) = 0 := by
      simp [Set.Finite.measure_zero (Set.toFinite _)]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with r hr hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    rcases hne with ⟨hna, hnb, hnsq⟩
    have hnab : r ^ 2 ≠ ‖a‖ * ‖b‖ := by
      intro heq
      apply hnsq
      rw [← heq, Real.sqrt_sq hr.1.le]
    rw [angular_int_inv_prod hr.1 hna hnb hnab]
    by_cases hlt : r < m
    · have hnotgt : ¬(M < r) := not_lt.mpr (hlt.le.trans hmM)
      have hm_mem : r ∈ Set.Ioo 0 m := ⟨hr.1, hlt⟩
      have hM_nmem : r ∉ Set.Ioo M R := fun h => hnotgt h.1
      rw [if_pos hlt, Set.indicator_of_mem hm_mem, Set.indicator_of_notMem hM_nmem,
        add_zero, Complex.real_smul]
      ring
    · by_cases hgt : M < r
      · have hm_nmem : r ∉ Set.Ioo 0 m := fun h => hlt h.2
        have hM_mem : r ∈ Set.Ioo M R := ⟨hgt, hr.2⟩
        rw [if_neg hlt, if_pos hgt, Set.indicator_of_notMem hm_nmem, Set.indicator_of_mem hM_mem,
          zero_add, Complex.real_smul]
        ring
      · have hm_nmem : r ∉ Set.Ioo 0 m := fun h => hlt h.2
        have hM_nmem : r ∉ Set.Ioo M R := fun h => hgt h.1
        rw [if_neg hlt, if_neg hgt, Set.indicator_of_notMem hm_nmem, Set.indicator_of_notMem hM_nmem,
          smul_zero, add_zero]
  rw [integral_congr_ae hae]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  -- Case 1: a = 0 or b = 0
  by_cases hab0 : a = 0 ∨ b = 0
  · have hab_mul : a * star b = 0 := by rcases hab0 with rfl | rfl <;> simp
    have hm0 : m = 0 := by
      rcases hab0 with rfl | rfl <;> simp [m, norm_nonneg]
    have hMpos : 0 < M := by
      rcases hab0 with rfl | rfl
      · have hb : b ≠ 0 := hab.symm
        simpa [M] using norm_pos_iff.mpr hb
      · have ha : a ≠ 0 := hab
        simpa [M] using norm_pos_iff.mpr ha
    have hMab : M = ‖a - b‖ := by
      rcases hab0 with rfl | rfl <;> simp [M, norm_nonneg]
    have hI1 : Set.Ioo (0 : ℝ) m = ∅ := by rw [hm0]; exact Set.Ioo_self 0
    have hrew : ∀ r ∈ Set.Ioo (0 : ℝ) R,
        (Set.Ioo 0 m).indicator (fun r => -(2 * (Real.pi : ℂ)) * (r : ℂ) / ((r : ℂ) ^ 2 - a * star b)) r +
        (Set.Ioo M R).indicator (fun r => (2 * (Real.pi : ℂ)) * (r : ℂ) / ((r : ℂ) ^ 2 - a * star b)) r =
        (Set.Ioo M R).indicator (fun r => (2 * (Real.pi : ℂ)) * ((r⁻¹ : ℝ) : ℂ)) r := by
      intro r hr
      rw [hI1, Set.indicator_empty, zero_add]
      by_cases hmem : r ∈ Set.Ioo M R
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, hab_mul, sub_zero]
        have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
        push_cast; field_simp [hr0]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
    rw [setIntegral_congr_fun measurableSet_Ioo hrew,
      MeasureTheory.setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_left hMpos.le),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hMR.le,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    have hlog := integral_inv_of_pos hMpos hRpos
    rw [hlog, hab_mul, zero_div, sub_zero, Complex.log_one]
    have hlog2 : Real.log (R ^ 2 / ‖a - b‖ ^ 2) = 2 * Real.log (R / M) := by
      rw [← hMab, ← div_pow, Real.log_pow]; push_cast; rfl
    rw [hlog2]
    push_cast
    field_simp [hpi]
    ring
  · push_neg at hab0
    rcases hab0 with ⟨ha0, hb0⟩
    have hm_pos : 0 < m := lt_min (norm_pos_iff.mpr ha0) (norm_pos_iff.mpr hb0)
    have hM_pos : 0 < M := lt_of_lt_of_le hm_pos hmM
    have hprod_ne : a * star b ≠ 0 := mul_ne_zero ha0 (star_ne_zero.mpr hb0)
    have hprod_norm : ‖a * star b‖ = m * M := by
      rw [norm_mul, norm_star]
      dsimp only [m, M]
      exact (min_mul_max ‖a‖ ‖b‖).symm
    have hF1_deriv : ∀ r ∈ Set.Icc (0 : ℝ) m,
        HasDerivAt (fun t : ℝ => -Complex.log (1 - (t : ℂ) ^ 2 / (a * star b)))
          (-2 * (r : ℂ) / ((r : ℂ) ^ 2 - a * star b)) r := by
      intro r hr
      have hw_norm : ‖(r : ℂ) ^ 2 / (a * star b)‖ ≤ 1 := by
        rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1, hprod_norm,
          div_le_one (mul_pos hm_pos hM_pos)]
        nlinarith [hr.1, hr.2, hmM]
      have hw_ne1 : (r : ℂ) ^ 2 / (a * star b) ≠ 1 := by
        intro heq
        have heq2 : (r : ℂ) ^ 2 = a * star b := (div_eq_one_iff_eq hprod_ne).mp heq
        have hn := congrArg norm heq2
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1, hprod_norm] at hn
        have hrm : r = m := by nlinarith [hr.1, hr.2, hmM]
        have hmMeq : m = M := by nlinarith [hr.1, hr.2, hmM, hrm]
        have hna_nb : ‖a‖ = ‖b‖ := by
          dsimp only [m, M] at hmMeq
          rcases le_total ‖a‖ ‖b‖ with h | h
          · rwa [min_eq_left h, max_eq_right h] at hmMeq
          · exact (by rwa [min_eq_right h, max_eq_left h] at hmMeq : ‖b‖ = ‖a‖).symm
        have ha_eq : (r : ℂ) ^ 2 = a * star a := by
          rw [complex_mul_star_eq_norm_sq, hrm]
          have : m = ‖a‖ := by dsimp only [m]; rw [hna_nb, min_self]
          rw [this]
        have : a * star a = a * star b := ha_eq.symm.trans heq2
        have : star a = star b := mul_left_cancel₀ ha0 this
        exact hab (star_injective this)
      have hslit : 1 - (r : ℂ) ^ 2 / (a * star b) ∈ Complex.slitPlane :=
        Or.inl (complex_log_re_pos_of_norm_le_one hw_norm hw_ne1)
      have hc_deriv : HasDerivAt (fun w : ℂ => -Complex.log (1 - w ^ 2 / (a * star b)))
          (-2 * (r : ℂ) / ((r : ℂ) ^ 2 - a * star b)) (r : ℂ) := by
        have h1 : HasDerivAt (fun w : ℂ => w ^ 2) (2 * (r : ℂ)) (r : ℂ) := by
          simpa using (hasDerivAt_pow 2 (r : ℂ))
        have h2 : HasDerivAt (fun w : ℂ => 1 - w ^ 2 / (a * star b))
            (-(2 * (r : ℂ) / (a * star b))) (r : ℂ) := by
          simpa using (h1.div_const (a * star b)).const_sub 1
        have h3 : HasDerivAt (fun w : ℂ => Complex.log (1 - w ^ 2 / (a * star b)))
            ((1 - (r : ℂ) ^ 2 / (a * star b))⁻¹ * (-(2 * (r : ℂ) / (a * star b)))) (r : ℂ) := by
          simpa [Function.comp_def] using (Complex.hasDerivAt_log hslit).comp (r : ℂ) h2
        have h4 : HasDerivAt (fun w : ℂ => -Complex.log (1 - w ^ 2 / (a * star b)))
            (-((1 - (r : ℂ) ^ 2 / (a * star b))⁻¹ * (-(2 * (r : ℂ) / (a * star b))))) (r : ℂ) := h3.neg
        have hval : -((1 - (r : ℂ) ^ 2 / (a * star b))⁻¹ * (-(2 * (r : ℂ) / (a * star b)))) =
            -2 * (r : ℂ) / ((r : ℂ) ^ 2 - a * star b) := by
          have hden1 : (r : ℂ) ^ 2 - a * star b ≠ 0 := by
            intro h; exact hw_ne1 (by rw [sub_eq_zero.mp h, div_self hprod_ne])
          have hden1' : a * star b - (r : ℂ) ^ 2 ≠ 0 := by
            intro h; exact hden1 (by linear_combination -h)
          have hrew1 : 1 - (r : ℂ) ^ 2 / (a * star b) = (a * star b - (r : ℂ) ^ 2) / (a * star b) := by
            rw [sub_div, div_self hprod_ne]
          rw [hrew1, inv_div, mul_neg, neg_neg, div_mul_div_comm,
            mul_comm (a * star b) (2 * (r : ℂ)),
            mul_div_mul_right (2 * (r : ℂ)) (a * star b - (r : ℂ) ^ 2) hprod_ne,
            show a * star b - (r : ℂ) ^ 2 = -((r : ℂ) ^ 2 - a * star b) by ring,
            div_neg]
          ring
        rwa [hval] at h4
      exact hasDerivAt_comp_ofReal hc_deriv
    have hF2_deriv : ∀ r ∈ Set.Icc M R,
        HasDerivAt (fun t : ℝ => 2 * (Real.log t : ℂ) + Complex.log (1 - a * star b / (t : ℂ) ^ 2))
          (2 * (r : ℂ) / ((r : ℂ) ^ 2 - a * star b)) r := by
      intro r hr
      have hrpos : 0 < r := lt_of_lt_of_le hM_pos hr.1
      have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
      have hw_norm : ‖a * star b / (r : ℂ) ^ 2‖ ≤ 1 := by
        rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hrpos.le, hprod_norm,
          div_le_one (sq_pos_of_pos hrpos)]
        nlinarith [hr.1, hmM, hm_pos]
      have hw_ne1 : a * star b / (r : ℂ) ^ 2 ≠ 1 := by
        intro heq
        have heq2 : a * star b = (r : ℂ) ^ 2 := (div_eq_one_iff_eq (pow_ne_zero 2 hrc)).mp heq
        have hn := congrArg norm heq2
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hrpos.le, hprod_norm] at hn
        have hrM : r = M := by nlinarith [hr.1, hmM, hm_pos]
        have hmMeq : m = M := by nlinarith [hr.1, hmM, hm_pos, hrM]
        have hna_nb : ‖a‖ = ‖b‖ := by
          dsimp only [m, M] at hmMeq
          rcases le_total ‖a‖ ‖b‖ with h | h
          · rwa [min_eq_left h, max_eq_right h] at hmMeq
          · exact (by rwa [min_eq_right h, max_eq_left h] at hmMeq : ‖b‖ = ‖a‖).symm
        have ha_eq : (r : ℂ) ^ 2 = a * star a := by
          rw [complex_mul_star_eq_norm_sq, hrM]
          have : M = ‖a‖ := by dsimp only [M]; rw [hna_nb, max_self]
          rw [this]
        have : a * star a = a * star b := ha_eq.symm.trans heq2.symm
        exact hab (star_injective (mul_left_cancel₀ ha0 this))
      have hslit : 1 - a * star b / (r : ℂ) ^ 2 ∈ Complex.slitPlane :=
        Or.inl (complex_log_re_pos_of_norm_le_one hw_norm hw_ne1)
      have hd_logr : HasDerivAt (fun t : ℝ => 2 * (Real.log t : ℂ)) (2 / (r : ℂ)) r := by
        have h1 : HasDerivAt Real.log r⁻¹ r := Real.hasDerivAt_log hrpos.ne'
        have h2 : HasDerivAt (fun t : ℝ => (Real.log t : ℂ)) ((r⁻¹ : ℝ) : ℂ) r := by
          simpa [Function.comp_def] using (Complex.ofRealCLM.hasFDerivAt.comp r h1.hasFDerivAt).hasDerivAt
        simpa [div_eq_mul_inv] using h2.const_mul 2
      have hc_log2 : HasDerivAt (fun w : ℂ => Complex.log (1 - a * star b / w ^ 2))
          ((2 * a * star b / (r : ℂ) ^ 3) / (1 - a * star b / (r : ℂ) ^ 2)) (r : ℂ) := by
        have h1 : HasDerivAt (fun w : ℂ => w ^ 2) (2 * (r : ℂ)) (r : ℂ) := by
          simpa using (hasDerivAt_pow 2 (r : ℂ))
        have h1i : HasDerivAt (fun w : ℂ => (w ^ 2)⁻¹) (-(2 * (r : ℂ)) / ((r : ℂ) ^ 2) ^ 2) (r : ℂ) :=
          h1.inv (pow_ne_zero 2 hrc)
        have h2 : HasDerivAt (fun w : ℂ => a * star b / w ^ 2)
            (a * star b * (-(2 * (r : ℂ)) / ((r : ℂ) ^ 2) ^ 2)) (r : ℂ) := by
          simpa [div_eq_mul_inv] using h1i.const_mul (a * star b)
        have h3 : HasDerivAt (fun w : ℂ => 1 - a * star b / w ^ 2)
            (2 * a * star b / (r : ℂ) ^ 3) (r : ℂ) := by
          have h3' := h2.const_sub 1
          have hval : -(a * star b * (-(2 * (r : ℂ)) / ((r : ℂ) ^ 2) ^ 2)) =
              2 * a * star b / (r : ℂ) ^ 3 := by
            field_simp [hrc]
          rwa [hval] at h3'
        have h4 : HasDerivAt (fun w : ℂ => Complex.log (1 - a * star b / w ^ 2))
            ((1 - a * star b / (r : ℂ) ^ 2)⁻¹ * (2 * a * star b / (r : ℂ) ^ 3)) (r : ℂ) := by
          simpa [Function.comp_def] using (Complex.hasDerivAt_log hslit).comp (r : ℂ) h3
        have hval : (1 - a * star b / (r : ℂ) ^ 2)⁻¹ * (2 * a * star b / (r : ℂ) ^ 3) =
            (2 * a * star b / (r : ℂ) ^ 3) / (1 - a * star b / (r : ℂ) ^ 2) := by ring
        rwa [hval] at h4
      have hd_log2 := hasDerivAt_comp_ofReal hc_log2
      have hd_sum := hd_logr.add hd_log2
      have hval : 2 / (r : ℂ) + (2 * a * star b / (r : ℂ) ^ 3) / (1 - a * star b / (r : ℂ) ^ 2) =
          2 * (r : ℂ) / ((r : ℂ) ^ 2 - a * star b) := by
        have hden1 : (r : ℂ) ^ 2 - a * star b ≠ 0 := by
          intro h; exact hw_ne1 (by rw [← sub_eq_zero.mp h, div_self (pow_ne_zero 2 hrc)])
        have hden2 : 1 - a * star b / (r : ℂ) ^ 2 ≠ 0 := by
          intro h; exact hw_ne1 (sub_eq_zero.mp h).symm
        field_simp [hrc, hden1, hden2]
        ring
      rwa [hval] at hd_sum
    have hc1 : ContinuousOn (fun r : ℝ => -(2 * (Real.pi : ℂ)) * (r : ℂ) / ((r : ℂ) ^ 2 - a * star b))
        (Set.Icc 0 m) := by
      intro r hr
      have hden : (r : ℂ) ^ 2 - a * star b ≠ 0 := by
        intro h
        have h1 : (r : ℂ) ^ 2 = a * star b := sub_eq_zero.mp h
        have hn := congrArg norm h1
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1, hprod_norm] at hn
        have hrm : r = m := by nlinarith [hr.1, hr.2, hmM]
        have hmMeq : m = M := by nlinarith [hr.1, hr.2, hmM, hrm]
        have hna_nb : ‖a‖ = ‖b‖ := by
          dsimp only [m, M] at hmMeq
          rcases le_total ‖a‖ ‖b‖ with h | h
          · rwa [min_eq_left h, max_eq_right h] at hmMeq
          · exact (by rwa [min_eq_right h, max_eq_left h] at hmMeq : ‖b‖ = ‖a‖).symm
        have ha_eq : (r : ℂ) ^ 2 = a * star a := by
          rw [complex_mul_star_eq_norm_sq, hrm]
          have : m = ‖a‖ := by dsimp only [m]; rw [hna_nb, min_self]
          rw [this]
        exact hab (star_injective (mul_left_cancel₀ ha0 (ha_eq.symm.trans h1)))
      exact ((continuousAt_const.mul Complex.continuous_ofReal.continuousAt).div
        ((Complex.continuous_ofReal.continuousAt.pow 2).sub continuousAt_const) hden).continuousWithinAt
    have hc2 : ContinuousOn (fun r : ℝ => (2 * (Real.pi : ℂ)) * (r : ℂ) / ((r : ℂ) ^ 2 - a * star b))
        (Set.Icc M R) := by
      intro r hr
      have hrpos : 0 < r := lt_of_lt_of_le hM_pos hr.1
      have hden : (r : ℂ) ^ 2 - a * star b ≠ 0 := by
        intro h
        have h1 : (r : ℂ) ^ 2 = a * star b := sub_eq_zero.mp h
        have hn := congrArg norm h1
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hrpos.le, hprod_norm] at hn
        have hrM : r = M := by nlinarith [hr.1, hmM, hm_pos]
        have hmMeq : m = M := by nlinarith [hr.1, hmM, hm_pos, hrM]
        have hna_nb : ‖a‖ = ‖b‖ := by
          dsimp only [m, M] at hmMeq
          rcases le_total ‖a‖ ‖b‖ with h | h
          · rwa [min_eq_left h, max_eq_right h] at hmMeq
          · exact (by rwa [min_eq_right h, max_eq_left h] at hmMeq : ‖b‖ = ‖a‖).symm
        have ha_eq : (r : ℂ) ^ 2 = a * star a := by
          rw [complex_mul_star_eq_norm_sq, hrM]
          have : M = ‖a‖ := by dsimp only [M]; rw [hna_nb, max_self]
          rw [this]
        exact hab (star_injective (mul_left_cancel₀ ha0 (ha_eq.symm.trans h1)))
      exact ((continuousAt_const.mul Complex.continuous_ofReal.continuousAt).div
        ((Complex.continuous_ofReal.continuousAt.pow 2).sub continuousAt_const) hden).continuousWithinAt
    have hi1 : IntegrableOn ((Set.Ioo 0 m).indicator (fun r : ℝ =>
        -(2 * (Real.pi : ℂ)) * (r : ℂ) / ((r : ℂ) ^ 2 - a * star b))) (Set.Ioo 0 R) := by
      rw [integrableOn_indicator_iff (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) m)).nullMeasurableSet,
        Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_right (hmM.trans hMR.le))]
      exact (hc1.integrableOn_Icc (μ := volume)).mono_set Set.Ioo_subset_Icc_self
    have hi2 : IntegrableOn ((Set.Ioo M R).indicator (fun r : ℝ =>
        (2 * (Real.pi : ℂ)) * (r : ℂ) / ((r : ℂ) ^ 2 - a * star b))) (Set.Ioo 0 R) := by
      rw [integrableOn_indicator_iff (measurableSet_Ioo : MeasurableSet (Set.Ioo M R)).nullMeasurableSet,
        Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_left hM_pos.le)]
      exact (hc2.integrableOn_Icc (μ := volume)).mono_set Set.Ioo_subset_Icc_self
    rw [integral_add hi1 hi2,
      MeasureTheory.setIntegral_indicator measurableSet_Ioo,
      MeasureTheory.setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_right (hmM.trans hMR.le)),
      Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_left hM_pos.le)]
    have hval1 : ∫ r in Set.Ioo (0 : ℝ) m,
        -(2 * (Real.pi : ℂ)) * (r : ℂ) / ((r : ℂ) ^ 2 - a * star b) =
        -(Real.pi : ℂ) * Complex.log (1 - (m : ℂ) ^ 2 / (a * star b)) := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hm_pos.le]
      have hrew : (fun r : ℝ => -(2 * (Real.pi : ℂ)) * (r : ℂ) / ((r : ℂ) ^ 2 - a * star b)) =
          (fun r : ℝ => (Real.pi : ℂ) * (-2 * (r : ℂ) / ((r : ℂ) ^ 2 - a * star b))) := by
        funext r; ring
      rw [hrew, intervalIntegral.integral_const_mul]
      have hint_iv : IntervalIntegrable (fun r : ℝ => -2 * (r : ℂ) / ((r : ℂ) ^ 2 - a * star b)) volume 0 m := by
        have hc1' : ContinuousOn (fun r : ℝ => -2 * (r : ℂ) / ((r : ℂ) ^ 2 - a * star b)) (Set.Icc 0 m) := by
          have : (fun r : ℝ => -2 * (r : ℂ) / ((r : ℂ) ^ 2 - a * star b)) =
              (fun r : ℝ => (Real.pi : ℂ)⁻¹ * (-(2 * (Real.pi : ℂ)) * (r : ℂ) / ((r : ℂ) ^ 2 - a * star b))) := by
            funext r; field_simp [hpi]
          rw [this]; exact continuousOn_const.mul hc1
        exact hc1'.intervalIntegrable_of_Icc hm_pos.le
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr => hF1_deriv r (by rwa [Set.uIcc_of_le hm_pos.le] at hr)) hint_iv
      rw [hftc]
      simp [Complex.log_one]
    have hval2 : ∫ r in Set.Ioo M R,
        (2 * (Real.pi : ℂ)) * (r : ℂ) / ((r : ℂ) ^ 2 - a * star b) =
        (Real.pi : ℂ) * (2 * (Real.log R : ℂ) - 2 * (Real.log M : ℂ) +
          Complex.log (1 - a * star b / (R : ℂ) ^ 2) - Complex.log (1 - a * star b / (M : ℂ) ^ 2)) := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hMR.le]
      have hrew : (fun r : ℝ => (2 * (Real.pi : ℂ)) * (r : ℂ) / ((r : ℂ) ^ 2 - a * star b)) =
          (fun r : ℝ => (Real.pi : ℂ) * (2 * (r : ℂ) / ((r : ℂ) ^ 2 - a * star b))) := by
        funext r; ring
      rw [hrew, intervalIntegral.integral_const_mul]
      have hint_iv : IntervalIntegrable (fun r : ℝ => 2 * (r : ℂ) / ((r : ℂ) ^ 2 - a * star b)) volume M R := by
        have hc2' : ContinuousOn (fun r : ℝ => 2 * (r : ℂ) / ((r : ℂ) ^ 2 - a * star b)) (Set.Icc M R) := by
          have : (fun r : ℝ => 2 * (r : ℂ) / ((r : ℂ) ^ 2 - a * star b)) =
              (fun r : ℝ => (Real.pi : ℂ)⁻¹ * ((2 * (Real.pi : ℂ)) * (r : ℂ) / ((r : ℂ) ^ 2 - a * star b))) := by
            funext r; field_simp [hpi]
          rw [this]; exact continuousOn_const.mul hc2
        exact hc2'.intervalIntegrable_of_Icc hMR.le
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr => hF2_deriv r (by rwa [Set.uIcc_of_le hMR.le] at hr)) hint_iv
      rw [hftc]; ring
    rw [hval1, hval2]
    have hlog_pair : Complex.log (1 - (m : ℂ) ^ 2 / (a * star b)) +
        Complex.log (1 - a * star b / (M : ℂ) ^ 2) =
        (Real.log (‖a - b‖ ^ 2 / M ^ 2) : ℂ) := by
      rcases le_total ‖a‖ ‖b‖ with hle | hle
      · have hm_eq : m = ‖a‖ := min_eq_left hle
        have hM_eq : M = ‖b‖ := max_eq_right hle
        have hu1 : 1 - (m : ℂ) ^ 2 / (a * star b) = star (1 - a / b) := by
          rw [hm_eq, ← complex_mul_star_eq_norm_sq a, star_sub, star_one, star_div₀]
          field_simp [ha0, star_ne_zero.mpr hb0]
        have hu2 : 1 - a * star b / (M : ℂ) ^ 2 = 1 - a / b := by
          rw [hM_eq, ← complex_mul_star_eq_norm_sq b]
          field_simp [hb0, star_ne_zero.mpr hb0]
        rw [hu1, hu2, add_comm]
        have hre : 0 < (1 - a / b).re := by
          refine complex_log_re_pos_of_norm_le_one ?_ ?_
          · rw [norm_div, div_le_one (norm_pos_iff.mpr hb0)]; exact hle
          · intro h; exact hab ((div_eq_one_iff_eq hb0).mp h)
        rw [complex_log_add_log_star hre]
        congr 1; congr 1
        have hnorm_u : ‖1 - a / b‖ = ‖a - b‖ / M := by
          rw [hM_eq, show 1 - a / b = (b - a) / b by field_simp [hb0], norm_div, norm_sub_rev]
        rw [hnorm_u, div_pow]
      · have hm_eq : m = ‖b‖ := min_eq_right hle
        have hM_eq : M = ‖a‖ := max_eq_left hle
        have hu1 : 1 - (m : ℂ) ^ 2 / (a * star b) = 1 - b / a := by
          rw [hm_eq, ← complex_mul_star_eq_norm_sq b, mul_div_mul_right b a (star_ne_zero.mpr hb0)]
        have hu2 : 1 - a * star b / (M : ℂ) ^ 2 = star (1 - b / a) := by
          rw [hM_eq, ← complex_mul_star_eq_norm_sq a, star_sub, star_one, star_div₀]
          field_simp [ha0, star_ne_zero.mpr ha0]
        rw [hu1, hu2]
        have hre : 0 < (1 - b / a).re := by
          refine complex_log_re_pos_of_norm_le_one ?_ ?_
          · rw [norm_div, div_le_one (norm_pos_iff.mpr ha0)]; exact hle
          · intro h; exact hab ((div_eq_one_iff_eq ha0).mp h).symm
        rw [complex_log_add_log_star hre]
        congr 1; congr 1
        have hnorm_u : ‖1 - b / a‖ = ‖a - b‖ / M := by
          rw [hM_eq, show 1 - b / a = (a - b) / a by field_simp [ha0], norm_div]
        rw [hnorm_u, div_pow]
    have hlog_real : (Real.log (R ^ 2 / ‖a - b‖ ^ 2) : ℂ) =
        2 * (Real.log R : ℂ) - 2 * (Real.log M : ℂ) - (Real.log (‖a - b‖ ^ 2 / M ^ 2) : ℂ) := by
      have hab_pos : 0 < ‖a - b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab))
      have h1 : Real.log (R ^ 2 / ‖a - b‖ ^ 2) =
          2 * Real.log R - 2 * Real.log M - Real.log (‖a - b‖ ^ 2 / M ^ 2) := by
        rw [Real.log_div (sq_pos_of_pos hRpos).ne' hab_pos.ne',
          Real.log_div hab_pos.ne' (sq_pos_of_pos hM_pos).ne',
          Real.log_pow, Real.log_pow, Real.log_pow]
        push_cast; ring
      rw [h1]; push_cast; ring
    rw [hlog_real]
    have hcancel : (1 / (Real.pi : ℂ)) *
        (-(Real.pi : ℂ) * Complex.log (1 - (m : ℂ) ^ 2 / (a * star b)) +
          (Real.pi : ℂ) * (2 * (Real.log R : ℂ) - 2 * (Real.log M : ℂ) +
            Complex.log (1 - a * star b / (R : ℂ) ^ 2) - Complex.log (1 - a * star b / (M : ℂ) ^ 2))) =
        2 * (Real.log R : ℂ) - 2 * (Real.log M : ℂ) +
          Complex.log (1 - a * star b / (R : ℂ) ^ 2) -
          (Complex.log (1 - (m : ℂ) ^ 2 / (a * star b)) + Complex.log (1 - a * star b / (M : ℂ) ^ 2)) := by
      field_simp [hpi]; ring
    rw [hcancel, hlog_pair]
    ring

theorem prove_claim_5 : claim_5 := by
  refine ⟨part1_claim_5, ?_⟩
  intro a b hab
  have hev : (fun R : ℝ =>
      (1 / (Real.pi : ℂ)) * (∫ x in Metric.ball (0 : ℂ) R, 1 / ((x - a) * (star x - star b))) -
        (Real.log (R ^ 2 / ‖a - b‖ ^ 2) : ℂ)) =ᶠ[Filter.atTop]
      (fun R : ℝ => Complex.log (1 - a * star b / (R : ℂ) ^ 2)) := by
    filter_upwards [Filter.eventually_gt_atTop (max ‖a‖ ‖b‖)] with R hR
    exact part2_exact_formula hab hR
  rw [Asymptotics.isBigO_congr hev Filter.EventuallyEq.rfl]
  have hd : HasDerivAt (fun w : ℂ => Complex.log (1 + w)) 1 (0 : ℂ) := by
    have h1 : HasDerivAt (fun w : ℂ => (1 : ℂ) + w) 1 (0 : ℂ) := (hasDerivAt_id (0 : ℂ)).const_add 1
    have h2 : HasDerivAt Complex.log (1 : ℂ)⁻¹ ((1 : ℂ) + 0) := by
      simpa using Complex.hasDerivAt_log (z := (1 : ℂ)) (Or.inl (by norm_num))
    have hc := h2.comp (0 : ℂ) h1
    simpa [Function.comp_def] using hc
  have hbig : (fun w : ℂ => Complex.log (1 + w) - Complex.log (1 + 0)) =O[nhds 0] (fun w : ℂ => w - 0) :=
    hd.isBigO_sub
  simp only [add_zero, Complex.log_one, sub_zero] at hbig
  have htend : Tendsto (fun R : ℝ => -(a * star b) / (R : ℂ) ^ 2) Filter.atTop (nhds 0) := by
    have h1 : Tendsto (fun R : ℝ => (R ^ 2 : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    have h2 : Tendsto (fun R : ℝ => -(a * star b) * (((R ^ 2 : ℝ)⁻¹ : ℝ) : ℂ)) Filter.atTop (nhds (-(a * star b) * 0)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp h1).const_mul _
    simpa [div_eq_mul_inv] using h2
  have hcomp := hbig.comp_tendsto htend
  have hrew : (fun R : ℝ => Complex.log (1 - a * star b / (R : ℂ) ^ 2)) =
      (fun R : ℝ => Complex.log (1 + -(a * star b) / (R : ℂ) ^ 2)) := by
    funext R; congr 1; ring
  rw [hrew]
  refine hcomp.trans ?_
  rw [Asymptotics.isBigO_iff]
  refine ⟨‖a * star b‖, Filter.Eventually.of_forall fun R => ?_⟩
  simp only [Function.comp_apply, div_eq_mul_inv, norm_mul, norm_neg, norm_inv, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact le_rfl

end Audit.A2804

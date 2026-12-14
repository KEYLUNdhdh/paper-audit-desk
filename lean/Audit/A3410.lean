import Mathlib

set_option autoImplicit false

namespace Audit.A3410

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

/-- First standard basis vector `e_1 = (1, 0, ..., 0) in `ℝ^d`. -/
noncomputable def vecE1 (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d => if i.val = 0 then (1 : ℝ) else 0)

/-- Embedding of `z ∈ ℂ` into `ℝ^d` (Eq. 3.3). -/
noncomputable def vecEmb (d : ℕ) (z : ℂ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d =>
    if i.val = 0 then z.re
    else if i.val = 1 then z.im
    else 0)

/-- Sequential graphical function `f_2^{(lam)}(z) in dimension `d = 2*lam + 2` (Def 3.1, Ex 3.2). -/
noncomputable def f2Graphical (lam : ℕ) (z : ℂ) : ℝ :=
  (1 / Real.pi ^ (lam + 1)) *
    ∫ x : EuclideanSpace ℝ (Fin (2 * lam + 2)),
      1 / (‖x‖ ^ (2 * lam) *
           ‖x - vecE1 (2 * lam + 2)‖ ^ (2 * lam) *
           ‖x - vecEmb (2 * lam + 2) z‖ ^ (2 * lam))

/-- Example 3.10 (Closed form of `f_2^{(2)}`): for `lam = 2` (`d = 6`),
`f_2^{(2)}(z) = 1 / (z * conj z * (z - 1) * (conj z - 1)). -/
def claim_2 : Prop :=
  ∀ z : ℂ, z ≠ 0 → z ≠ 1 →
    (f2Graphical 2 z : ℂ) = 1 / (z * star z * (z - 1) * (star z - 1))

/-- Example 3.10 (Closed form of `f_2^{(3)}`, as printed): for `lam = 3` (`d = 8`),
`f_2^{(3)}(z) = (2 z conj z - z - conj z + 2) / (2 (z conj z (z - 1) (conj z - 1))^2). -/
def claim_3 : Prop :=
  ∀ z : ℂ, z ≠ 0 → z ≠ 1 →
    (f2Graphical 3 z : ℂ) =
      (2 * z * star z - z - star z + 2) /
        (2 * (z * star z * (z - 1) * (star z - 1)) ^ 2)

/-- Complex counterpart coordinate `r * exp(i * phi_1) from `x ∈ ℝ^d` (`d ≥ 3`). -/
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


/-! ## Additional definitions and claims covering all numbered results of arXiv:1302.6445 -/

/-- Uncompleted multigraph with `m` edges on vertex type `V` and three distinguished vertices `v0, v1, vz`. -/
noncomputable def uncompPos {V : Type*} [DecidableEq V] (d : ℕ) (v0 v1 vz : V) (z : ℂ)
    (x : { v : V // v ≠ v0 ∧ v ≠ v1 ∧ v ≠ vz } → EuclideanSpace ℝ (Fin d)) (v : V) :
    EuclideanSpace ℝ (Fin d) :=
  if h0 : v = v0 then 0
  else if h1 : v = v1 then vecE1 d
  else if hz : v = vz then vecEmb d z
  else x ⟨v, h0, h1, hz⟩

/-- Integrand of the uncompleted graphical function `f_G^{(lam)}(z) (Definition 3.1, Eq. 3.2). -/
noncomputable def uncompIntegrand {V : Type*} [DecidableEq V] (d m : ℕ) (v0 v1 vz : V)
    (ep : Fin m → V × V) (z : ℂ)
    (x : { v : V // v ≠ v0 ∧ v ≠ v1 ∧ v ≠ vz } → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ e : Fin m, (‖uncompPos d v0 v1 vz z x (ep e).1 - uncompPos d v0 v1 vz z x (ep e).2‖ ^
    ((d : ℝ) - 2))⁻¹

/-- Uncompleted graphical function `f_G^{(lam)}(z) in dimension `d >= 3` (Definition 3.1). -/
noncomputable def uncompGraphFn {V : Type*} [Fintype V] [DecidableEq V] (d m : ℕ) (v0 v1 vz : V)
    (ep : Fin m → V × V) (z : ℂ) : ℝ :=
  (1 / Real.pi ^ ((d : ℝ) / 2)) ^ (Fintype.card { v : V // v ≠ v0 ∧ v ≠ v1 ∧ v ≠ vz }) *
    ∫ x : { v : V // v ≠ v0 ∧ v ≠ v1 ∧ v ≠ vz } → EuclideanSpace ℝ (Fin d),
      uncompIntegrand d m v0 v1 vz ep z x

/-- Internal vertices of a subgraph (Vg, Eg) of `G` (Definition 3.3). -/
def subgraphInternal {V : Type*} [DecidableEq V] {m : ℕ} (v0 v1 vz : V)
    (ep : Fin m → V × V) (Vg : Finset V) (Eg : Finset (Fin m)) : Finset V :=
  Vg.filter (fun v => v ≠ v0 ∧ v ≠ v1 ∧ v ≠ vz ∧
    ∀ e : Fin m, (ep e).1 = v ∨ (ep e).2 = v → e ∈ Eg)

/-- Lemma 3.4 (as printed): convergence of `f_G^{(lam)}` iff IR and UV finite on subgraphs with `N_g > 0`. -/
def claim_6 : Prop :=
  ∀ (d : ℕ), 3 ≤ d →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (v0 v1 vz : V),
    v0 ≠ v1 → v0 ≠ vz → v1 ≠ vz →
  ∀ (m : ℕ) (ep : Fin m → V × V), (∀ e, (ep e).1 ≠ (ep e).2) →
  ∀ (z : ℂ), z ≠ 0 → z ≠ 1 →
    (Integrable (uncompIntegrand d m v0 v1 vz ep z) ↔
      (∀ (Vg : Finset V) (Eg : Finset (Fin m)),
        (∀ e ∈ Eg, (ep e).1 ∈ Vg ∧ (ep e).2 ∈ Vg) → 0 < Eg.card →
        (d : ℝ) * ((subgraphInternal v0 v1 vz ep Vg Eg).card : ℝ) <
          ((d : ℝ) - 2) * (Eg.card : ℝ)) ∧
      (∀ (Vg : Finset V) (Eg : Finset (Fin m)),
        (∀ e ∈ Eg, (ep e).1 ∈ Vg ∧ (ep e).2 ∈ Vg) → 0 < Eg.card →
        (Vg.filter (fun v => v = v0 ∨ v = v1 ∨ v = vz)).card ≤ 1 →
        ((d : ℝ) - 2) * (Eg.card : ℝ) < (d : ℝ) * ((Vg.card : ℝ) - 1)))

theorem refute_claim_6 : ¬ claim_6 := by
  intro hmain
  have hiff := hmain 4 (by omega) (Fin 4) (0 : Fin 4) (1 : Fin 4) (2 : Fin 4)
    (by decide) (by decide) (by decide) 0 Fin.elim0 (fun e => Fin.elim0 e)
    Complex.I Complex.I_ne_zero (by intro h; have := congr_arg Complex.im h; simp at this)
  have hcond :
      (∀ (Vg : Finset (Fin 4)) (Eg : Finset (Fin 0)),
        (∀ e ∈ Eg, (Fin.elim0 e : Fin 4 × Fin 4).1 ∈ Vg ∧ (Fin.elim0 e : Fin 4 × Fin 4).2 ∈ Vg) →
        0 < Eg.card →
        (4 : ℝ) * ((subgraphInternal (0 : Fin 4) 1 2 Fin.elim0 Vg Eg).card : ℝ) <
          ((4 : ℝ) - 2) * (Eg.card : ℝ)) ∧
      (∀ (Vg : Finset (Fin 4)) (Eg : Finset (Fin 0)),
        (∀ e ∈ Eg, (Fin.elim0 e : Fin 4 × Fin 4).1 ∈ Vg ∧ (Fin.elim0 e : Fin 4 × Fin 4).2 ∈ Vg) →
        0 < Eg.card →
        (Vg.filter (fun v => v = 0 ∨ v = 1 ∨ v = 2)).card ≤ 1 →
        ((4 : ℝ) - 2) * (Eg.card : ℝ) < (4 : ℝ) * ((Vg.card : ℝ) - 1)) := by
    constructor <;> (intro Vg Eg _ hpos; obtain ⟨e, _⟩ := Finset.card_pos.mp hpos; exact Fin.elim0 e)
  have hint : Integrable (uncompIntegrand 4 0 (0 : Fin 4) 1 2 Fin.elim0 Complex.I) :=
    hiff.mpr hcond
  have hconst : uncompIntegrand 4 0 (0 : Fin 4) 1 2 Fin.elim0 Complex.I = fun _ => (1 : ℝ) := by
    funext x; simp [uncompIntegrand]
  rw [hconst, integrable_const_iff] at hint
  rcases hint with h10 | hfin
  · norm_num at h10
  · let Vint := { v : Fin 4 // v ≠ 0 ∧ v ≠ 1 ∧ v ≠ 2 }
    haveI : Nonempty Vint := ⟨⟨3, by decide, by decide, by decide⟩⟩
    haveI : Nontrivial (Vint → EuclideanSpace ℝ (Fin 4)) := by
      refine ⟨⟨fun _ => 0, fun _ => vecE1 4, fun h => ?_⟩⟩
      have h0 := congr_fun h ⟨3, by decide, by decide, by decide⟩
      have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 4) => v ⟨0, by omega⟩) h0
      simp [vecE1] at hc
    have hball_vol : ∀ r : ℝ, 0 < r →
        ENNReal.ofReal (r ^ (Module.finrank ℝ (Vint → EuclideanSpace ℝ (Fin 4)))) *
          volume (Metric.ball (0 : Vint → EuclideanSpace ℝ (Fin 4)) 1) ≤
          (volume : Measure (Vint → EuclideanSpace ℝ (Fin 4))) Set.univ := by
      intro r hr
      rw [← Measure.addHaar_ball (volume : Measure (Vint → EuclideanSpace ℝ (Fin 4))) 0 hr.le]
      exact measure_mono (Set.subset_univ _)
    have hdim : 0 < Module.finrank ℝ (Vint → EuclideanSpace ℝ (Fin 4)) := by
      have h1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := by simp
      have h2 : Module.finrank ℝ (Vint → EuclideanSpace ℝ (Fin 4)) = Fintype.card Vint * 4 := by
        rw [Module.finrank_pi_fintype]
        simp [h1]
      have hcard : 0 < Fintype.card Vint := Fintype.card_pos
      omega
    have hcpos : 0 < (volume (Metric.ball (0 : Vint → EuclideanSpace ℝ (Fin 4)) 1)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
        (MeasureTheory.measure_ball_lt_top).ne
    have hfin_u : (volume : Measure (Vint → EuclideanSpace ℝ (Fin 4))) Set.univ ≠ ⊤ :=
      hfin.measure_univ_lt_top.ne
    let U : ℝ := ((volume : Measure (Vint → EuclideanSpace ℝ (Fin 4))) Set.univ).toReal
    let r : ℝ := max 1 (U / (volume (Metric.ball (0 : Vint → EuclideanSpace ℝ (Fin 4)) 1)).toReal + 1)
    have hr1 : 1 ≤ r := le_max_left _ _
    have hrpos : 0 < r := by linarith
    have hle := ENNReal.toReal_mono hfin_u (hball_vol r hrpos)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hle
    have hrpow : r ≤ r ^ Module.finrank ℝ (Vint → EuclideanSpace ℝ (Fin 4)) := by
      calc r = r ^ 1 := (pow_one r).symm
        _ ≤ r ^ Module.finrank ℝ (Vint → EuclideanSpace ℝ (Fin 4)) :=
          pow_le_pow_right₀ hr1 hdim
    have hru : U / (volume (Metric.ball (0 : Vint → EuclideanSpace ℝ (Fin 4)) 1)).toReal + 1 ≤ r :=
      le_max_right _ _
    have hmul : U + (volume (Metric.ball (0 : Vint → EuclideanSpace ℝ (Fin 4)) 1)).toReal ≤
        r * (volume (Metric.ball (0 : Vint → EuclideanSpace ℝ (Fin 4)) 1)).toReal := by
      have := mul_le_mul_of_nonneg_right hru hcpos.le
      rw [add_mul, div_mul_cancel₀ _ hcpos.ne', one_mul] at this
      exact this
    nlinarith

/-- Integrand of the 4D sequential graphical function `f_w^{(1)}(z) (Example 3.2, Section 1.2). -/
noncomputable def seqGraphIntegrand (w : List (Fin 3)) (z : ℂ)
    (x : Fin w.length → EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (∏ i : Fin w.length,
    if w[i] = 0 then (‖x i‖ ^ 2)⁻¹
    else if w[i] = 1 then (‖x i - vecE1 4‖ ^ 2)⁻¹
    else (‖x i‖ ^ 2 * ‖x i - vecE1 4‖ ^ 2)⁻¹) *
  (∏ i : Fin (w.length - 1), (‖x ⟨i.val, by omega⟩ - x ⟨i.val + 1, by omega⟩‖ ^ 2)⁻¹) *
  (if h : 0 < w.length then (‖x ⟨w.length - 1, by omega⟩ - vecEmb 4 z‖ ^ 2)⁻¹ else 1)

/-- 4D sequential graphical function `f_w^{(1)}(z). -/
noncomputable def seqGraphFn (w : List (Fin 3)) (z : ℂ) : ℝ :=
  (1 / Real.pi ^ 2) ^ w.length * ∫ x : Fin w.length → EuclideanSpace ℝ (Fin 4), seqGraphIntegrand w z x

/-- Integrand of the 4D sequential period `P(G_w) (Definition 1.2, Eq. 1.2). -/
noncomputable def seqPeriodIntegrand (w : List (Fin 3))
    (x : Fin w.length → EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (∏ i : Fin w.length,
    if w[i] = 0 then (‖x i‖ ^ 2)⁻¹
    else if w[i] = 1 then (‖x i - vecE1 4‖ ^ 2)⁻¹
    else (‖x i‖ ^ 2 * ‖x i - vecE1 4‖ ^ 2)⁻¹) *
  (∏ i : Fin (w.length - 1), (‖x ⟨i.val, by omega⟩ - x ⟨i.val + 1, by omega⟩‖ ^ 2)⁻¹)

/-- 4D sequential period `P(G_w) (Eq. 1.2). -/
noncomputable def seqPeriod (w : List (Fin 3)) : ℝ :=
  (1 / Real.pi ^ 2) ^ w.length * ∫ x : Fin w.length → EuclideanSpace ℝ (Fin 4), seqPeriodIntegrand w x

/-- Lemma 3.6: `f_w^{(1)}(z) of a non-empty word `w` is well-defined in `d = 4` iff `w` begins with `2`. -/
def claim_7 : Prop :=
  ∀ (w : List (Fin 3)), w ≠ [] →
    (∀ z : ℂ, z ≠ 0 → z ≠ 1 → Integrable (seqGraphIntegrand w z)) ↔ w.head? = some 2

/-- Corollary 3.7 (as printed): `P(G_w) of a non-empty word `w` is well-defined in `d = 4` iff `w` begins and ends in `2`. -/
def claim_8 : Prop :=
  ∀ (w : List (Fin 3)), w ≠ [] →
    (Integrable (seqPeriodIntegrand w) ↔ w.head? = some 2 ∧ w.getLast? = some 2)

private lemma not_integrable_inv_sq_norm_sub_e1_r4 :
    ¬ Integrable (fun x : EuclideanSpace ℝ (Fin 4) => (‖x‖ ^ 2 * ‖x - vecE1 4‖ ^ 2)⁻¹) := by
  intro hint
  let f : EuclideanSpace ℝ (Fin 4) → ℝ := fun x => (‖x‖ ^ 2 * ‖x - vecE1 4‖ ^ 2)⁻¹
  have hf_nn : ∀ x, 0 ≤ f x := fun x => inv_nonneg.mpr (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have he1_norm : ‖vecE1 4‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have : ∑ i : Fin 4, ‖(vecE1 4) i‖ ^ 2 = 1 := by
      simp [vecE1, Fin.sum_univ_four]
    rw [this, Real.sqrt_one]
  let A : ℕ → Set (EuclideanSpace ℝ (Fin 4)) := fun k =>
    Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) ((2 : ℝ) ^ (k + 2)) \
      Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) ((2 : ℝ) ^ (k + 1))
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k =>
    Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    simp only [A, Set.mem_diff, Metric.mem_ball, dist_zero_right, not_lt] at hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hpow : (2 : ℝ) ^ (i + 2) ≤ (2 : ℝ) ^ (j + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [hxi.1, hxj.2]
    · have hpow : (2 : ℝ) ^ (j + 2) ≤ (2 : ℝ) ^ (i + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [hxj.1, hxi.2]
  have hball_vol : ∀ r : ℝ, 0 ≤ r →
      (volume : Measure (EuclideanSpace ℝ (Fin 4))) (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) r) =
        ENNReal.ofReal (r ^ 4) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    intro r hr
    have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := by simp
    simpa [hfr] using Measure.addHaar_ball (volume : Measure (EuclideanSpace ℝ (Fin 4))) 0 hr
  have hc4_pos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      (MeasureTheory.measure_ball_lt_top).ne
  have hshell_lower : ∀ k : ℕ,
      (15 / 64 : ℝ) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1)).toReal ≤
        ∫ x in A k, f x := by
    intro k
    let R : ℝ := (2 : ℝ) ^ (k + 1)
    have hR_ge2 : 2 ≤ R := by
      dsimp [R]
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hR_pos : 0 < R := by linarith
    have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) R ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (2 * R) :=
      Metric.ball_subset_ball (by linarith)
    have hAeq : A k = Metric.ball 0 (2 * R) \ Metric.ball 0 R := by
      dsimp [A, R]; rw [pow_succ, mul_comm]
    have hvolA : (volume (A k)).toReal =
        15 * R ^ 4 * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1)).toReal := by
      rw [hAeq, measure_diff hsub Metric.isOpen_ball.nullMeasurableSet
        (MeasureTheory.measure_ball_lt_top).ne, hball_vol (2 * R) (by linarith),
        hball_vol R hR_pos.le]
      have hfin1 : ENNReal.ofReal ((2 * R) ^ 4) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (MeasureTheory.measure_ball_lt_top).ne
      have hfin2 : ENNReal.ofReal (R ^ 4) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (MeasureTheory.measure_ball_lt_top).ne
      rw [ENNReal.toReal_sub_of_le (by gcongr; nlinarith) hfin1,
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
      ring
    have hpt : ∀ x ∈ A k, (64 * R ^ 4)⁻¹ ≤ f x := by
      intro x hx
      rw [hAeq] at hx
      simp only [Set.mem_diff, Metric.mem_ball, dist_zero_right, not_lt] at hx
      have hx_le : ‖x‖ ≤ 2 * R := hx.1.le
      have hx_sub : ‖x - vecE1 4‖ ≤ 4 * R := by
        calc ‖x - vecE1 4‖ ≤ ‖x‖ + ‖vecE1 4‖ := norm_sub_le x (vecE1 4)
          _ = ‖x‖ + 1 := by rw [he1_norm]
          _ ≤ 2 * R + R := by linarith
          _ ≤ 4 * R := by linarith
      have hprod_le : ‖x‖ ^ 2 * ‖x - vecE1 4‖ ^ 2 ≤ 64 * R ^ 4 := by
        have h1 : ‖x‖ ^ 2 ≤ (2 * R) ^ 2 := by nlinarith [norm_nonneg x]
        have h2 : ‖x - vecE1 4‖ ^ 2 ≤ (4 * R) ^ 2 := by nlinarith [norm_nonneg (x - vecE1 4)]
        nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖x - vecE1 4‖]
      have hprod_pos : 0 < ‖x‖ ^ 2 * ‖x - vecE1 4‖ ^ 2 := by
        have hxpos : 0 < ‖x‖ := by linarith [hx.2]
        have hxsubpos : 0 < ‖x - vecE1 4‖ := by
          have : ‖x‖ - ‖vecE1 4‖ ≤ ‖x - vecE1 4‖ := norm_sub_norm_le x (vecE1 4)
          rw [he1_norm] at this; linarith [hx.2]
        positivity
      exact inv_anti₀ hprod_pos hprod_le
    have hfinA : volume (A k) < ⊤ :=
      lt_of_le_of_lt (measure_mono (by rw [hAeq]; exact Set.diff_subset))
        MeasureTheory.measure_ball_lt_top
    have hint_c : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 4) => (64 * R ^ 4)⁻¹) (A k) :=
      integrableOn_const hfinA.ne
    have hmono := setIntegral_mono_on hint_c hint.integrableOn (hA_meas k) hpt
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvolA] at hmono
    have heq : 15 * R ^ 4 * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1)).toReal *
        (64 * R ^ 4)⁻¹ =
        (15 / 64 : ℝ) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1)).toReal := by
      field_simp [hR_pos.ne']
    linarith
  have hsum_le : ∀ N : ℕ,
      (N : ℝ) * ((15 / 64 : ℝ) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1)).toReal) ≤
        ∫ x, f x := by
    intro N
    have h1 : (N : ℝ) * ((15 / 64 : ℝ) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1)).toReal) ≤
        ∑ k ∈ Finset.range N, ∫ x in A k, f x := by
      calc (N : ℝ) * ((15 / 64 : ℝ) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1)).toReal)
          = ∑ _k ∈ Finset.range N,
              (15 / 64 : ℝ) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1)).toReal := by
            simp [Finset.sum_const]
        _ ≤ ∑ k ∈ Finset.range N, ∫ x in A k, f x := Finset.sum_le_sum fun k _ => hshell_lower k
    have h2 : ∑ k ∈ Finset.range N, ∫ x in A k, f x =
        ∫ x in ⋃ k ∈ Finset.range N, A k, f x := by
      symm
      exact integral_biUnion_finset (Finset.range N) (fun k _ => hA_meas k)
        (fun i _ j _ hij => hA_disj hij) (fun k _ => hint.integrableOn)
    have h3 : ∫ x in ⋃ k ∈ Finset.range N, A k, f x ≤ ∫ x, f x :=
      setIntegral_le_integral hint (Filter.Eventually.of_forall hf_nn)
    linarith
  let c0 : ℝ := (15 / 64 : ℝ) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1)).toReal
  have hc0 : 0 < c0 := by dsimp [c0]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ x, f x) / c0)
  have hlt : ∫ x, f x < (N : ℝ) * c0 := (div_lt_iff₀ hc0).mp hN
  have hleN := hsum_le N
  dsimp only [c0] at hlt
  linarith

theorem refute_claim_8 : ¬ claim_8 := by
  intro hmain
  have hiff := hmain [(2 : Fin 3)] (by simp)
  have hint : Integrable (seqPeriodIntegrand [(2 : Fin 3)]) := hiff.mpr (by simp)
  let e : (Fin 1 → EuclideanSpace ℝ (Fin 4)) ≃ᵐ EuclideanSpace ℝ (Fin 4) :=
    MeasurableEquiv.funUnique (Fin 1) (EuclideanSpace ℝ (Fin 4))
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) (EuclideanSpace ℝ (Fin 4))
  have hcomp : Integrable ((fun x : EuclideanSpace ℝ (Fin 4) => (‖x‖ ^ 2 * ‖x - vecE1 4‖ ^ 2)⁻¹) ∘ e) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 4) => (‖x‖ ^ 2 * ‖x - vecE1 4‖ ^ 2)⁻¹) ∘ e =
        seqPeriodIntegrand [(2 : Fin 3)] := by
      funext x
      simp [seqPeriodIntegrand, e]
    rw [heq]; exact hint
  have hint1 : Integrable (fun x : EuclideanSpace ℝ (Fin 4) => (‖x‖ ^ 2 * ‖x - vecE1 4‖ ^ 2)⁻¹) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mp hcomp
  exact not_integrable_inv_sq_norm_sub_e1_r4 hint1

/-- Lemma 3.8: General properties (G1)-(G3) of graphical functions on `ℂ \ {0, 1}`. -/
def claim_9 : Prop :=
  ∀ (d : ℕ), 3 ≤ d →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (v0 v1 vz : V),
    v0 ≠ v1 → v0 ≠ vz → v1 ≠ vz →
  ∀ (m : ℕ) (ep : Fin m → V × V), (∀ e, (ep e).1 ≠ (ep e).2) →
    (∀ z : ℂ, z ≠ 0 → z ≠ 1 → Integrable (uncompIntegrand d m v0 v1 vz ep z)) →
    (∀ z : ℂ, z ≠ 0 → z ≠ 1 →
      uncompGraphFn d m v0 v1 vz ep z = uncompGraphFn d m v0 v1 vz ep (star z)) ∧
    AnalyticOn ℝ (uncompGraphFn d m v0 v1 vz ep) { z : ℂ | z ≠ 0 ∧ z ≠ 1 }

/-- Corollary 3.9: For any word `w` in `0, 1, 2` beginning with `2`, `f_w^{(1)}` is real analytic on `ℂ \ {0, 1}`. -/
def claim_10 : Prop :=
  ∀ (w : List (Fin 3)), w.head? = some 2 →
    AnalyticOn ℝ (seqGraphFn w) { z : ℂ | z ≠ 0 ∧ z ≠ 1 }

/-- Completed weighted graph in dimension `d >= 3` on `Fin 4 ⊕ Fin m` (`0, 1, z, inf` plus `m` internal vertices)
(Definition 3.17). -/
def IsCompletedWeighted (d m : ℕ) (w : (Fin 4 ⊕ Fin m) → (Fin 4 ⊕ Fin m) → ℝ) : Prop :=
  (∀ a b, w a b = w b a) ∧
  (∀ a, w a a = 0) ∧
  (∀ i : Fin m, ∑ u : Fin 4 ⊕ Fin m, w (Sum.inr i) u = 2 * (d : ℝ) / ((d : ℝ) - 2)) ∧
  (∀ a : Fin 4, ∑ u : Fin 4 ⊕ Fin m, w (Sum.inl a) u = 0)

/-- Internal-vertex integrand of a completed graphical function `f_Gamma^{(lam)}(z) (Eq. 3.20, Eq. 3.24). -/
noncomputable def completedIntIntegrand (d m : ℕ) (w : (Fin 4 ⊕ Fin m) → (Fin 4 ⊕ Fin m) → ℝ)
    (z : ℂ) (x : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∏ i : Fin m,
    ‖x i‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 0))) *
    ‖x i - vecE1 d‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 1))) *
    ‖x i - vecEmb d z‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 2)))) *
  (∏ i : Fin m, ∏ j : Fin m,
    if i < j then ‖x i - x j‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inr j))) else 1)

/-- Completed graphical function `f_Gamma^{(lam)}(z) (Definition 3.17, Eq. 3.20). -/
noncomputable def completedGraphFn (d m : ℕ) (w : (Fin 4 ⊕ Fin m) → (Fin 4 ⊕ Fin m) → ℝ)
    (z : ℂ) : ℝ :=
  ‖vecEmb d z‖ ^ (-(((d : ℝ) - 2) * w (Sum.inl 0) (Sum.inl 2))) *
  ‖vecEmb d z - vecE1 d‖ ^ (-(((d : ℝ) - 2) * w (Sum.inl 1) (Sum.inl 2))) *
  (1 / Real.pi ^ ((d : ℝ) / 2)) ^ m *
  ∫ x : Fin m → EuclideanSpace ℝ (Fin d), completedIntIntegrand d m w z x

/-- Weighted edge sum of a subgraph on vertex set `S` with edge indicator `E` on `Fin 4 ⊕ Fin m`. -/
noncomputable def subgraphWeightSum {m : ℕ} (w : (Fin 4 ⊕ Fin m) → (Fin 4 ⊕ Fin m) → ℝ)
    (S : Finset (Fin 4 ⊕ Fin m)) (E : (Fin 4 ⊕ Fin m) → (Fin 4 ⊕ Fin m) → Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ u ∈ S, ∑ v ∈ S, if E u v then w u v else 0

/-- Lemma 3.19: Convergence criterion for a completed graph `Gamma`. -/
def claim_11 : Prop :=
  ∀ (d m : ℕ), 3 ≤ d →
  ∀ (w : (Fin 4 ⊕ Fin m) → (Fin 4 ⊕ Fin m) → ℝ),
    IsCompletedWeighted d m w →
    ∀ (z : ℂ), z ≠ 0 → z ≠ 1 →
      (Integrable (completedIntIntegrand d m w z) ↔
        ∀ (S : Finset (Fin 4 ⊕ Fin m)) (E : (Fin 4 ⊕ Fin m) → (Fin 4 ⊕ Fin m) → Bool),
          2 ≤ S.card →
          (S.filter (fun u => u.isLeft)).card ≤ 1 →
          (∀ u v, E u v = E v u) →
          (∀ u, E u u = false) →
          ((d : ℝ) - 2) * subgraphWeightSum w S E < (d : ℝ) * ((S.card : ℝ) - 1))

/-- Permutation of the four labeled labels `0, 1, z, inf` on `Fin 4 ⊕ Fin m`. -/
def permExt {m : ℕ} (σ : Equiv.Perm (Fin 4)) : (Fin 4 ⊕ Fin m) → (Fin 4 ⊕ Fin m)
  | Sum.inl a => Sum.inl (σ.symm a)
  | Sum.inr i => Sum.inr i

/-- Action of `σ ∈ S_4` on the edge weights of a completed graph. -/
def permWeight {m : ℕ} (σ : Equiv.Perm (Fin 4))
    (w : (Fin 4 ⊕ Fin m) → (Fin 4 ⊕ Fin m) → ℝ) :
    (Fin 4 ⊕ Fin m) → (Fin 4 ⊕ Fin m) → ℝ :=
  fun u v => w (permExt σ u) (permExt σ v)

/-- Cross-ratio homomorphism `φ : S_4 → S_3` acting by Mobius transformations on `ℂ \ {0, 1}` (Eq. 3.22). -/
noncomputable def evalExtP (z : ℂ) : Fin 4 → Option ℂ
  | 0 => some 0
  | 1 => some 1
  | 2 => some z
  | 3 => none

noncomputable def mobiusPhi (σ : Equiv.Perm (Fin 4)) (z : ℂ) : ℂ :=
  match evalExtP z (σ.symm 0), evalExtP z (σ.symm 1), evalExtP z (σ.symm 2), evalExtP z (σ.symm 3) with
  | some a, some b, some c, none => (c - a) / (b - a)
  | some a, some b, none, some d => (b - d) / (b - a)
  | some a, none, some c, some d => (c - a) / (c - d)
  | none, some b, some c, some d => (b - d) / (c - d)
  | _, _, _, _ => 0

/-- Theorem 3.20: Invariance of completed graphical functions under `S_4` label permutations and Mobius maps. -/
def claim_12 : Prop :=
  ∀ (d m : ℕ), 3 ≤ d →
  ∀ (w : (Fin 4 ⊕ Fin m) → (Fin 4 ⊕ Fin m) → ℝ),
    IsCompletedWeighted d m w →
    ∀ (σ : Equiv.Perm (Fin 4)) (z : ℂ), z ≠ 0 → z ≠ 1 →
      completedGraphFn d m w z = completedGraphFn d m (permWeight σ w) (mobiusPhi σ z)

/-! ### Proof of claim_12 (Theorem 3.20) -/

private lemma mobiusPhi_ne_zero_one (σ : Equiv.Perm (Fin 4)) {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    mobiusPhi σ z ≠ 0 ∧ mobiusPhi σ z ≠ 1 := by
  have hz01 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hcr : ∀ (a b c d : Fin 4), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      let val : ℂ := match evalExtP z a, evalExtP z b, evalExtP z c, evalExtP z d with
        | some x, some y, some u, none => (u - x) / (y - x)
        | some x, some y, none, some v => (y - v) / (y - x)
        | some x, none, some u, some v => (u - x) / (u - v)
        | none, some y, some u, some v => (y - v) / (u - v)
        | _, _, _, _ => 0
      val ≠ 0 ∧ val ≠ 1 := by
    intro a b c d hab hac had hbc hbd hcd
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      first
      | exact absurd rfl hab
      | exact absurd rfl hac
      | exact absurd rfl had
      | exact absurd rfl hbc
      | exact absurd rfl hbd
      | exact absurd rfl hcd
      | (dsimp only [evalExtP];
         have hne : ∀ (u v : ℂ), u ≠ 0 → v ≠ 0 → u ≠ v → u / v ≠ 0 ∧ u / v ≠ 1 :=
           fun u v hu hv huv => ⟨div_ne_zero hu hv, fun h => huv ((div_eq_one_iff_eq hv).mp h)⟩;
         refine hne _ _ ?_ ?_ ?_ <;>
           (intro hk; first
             | exact hz0 (by linear_combination hk)
             | exact hz0 (by linear_combination -hk)
             | exact hz1 (by linear_combination hk)
             | exact hz1 (by linear_combination -hk)
             | exact one_ne_zero (by linear_combination hk)
             | exact one_ne_zero (by linear_combination -hk)
             | norm_num at hk))
  exact hcr (σ.symm 0) (σ.symm 1) (σ.symm 2) (σ.symm 3)
    (σ.symm.injective.ne (by decide)) (σ.symm.injective.ne (by decide))
    (σ.symm.injective.ne (by decide)) (σ.symm.injective.ne (by decide))
    (σ.symm.injective.ne (by decide)) (σ.symm.injective.ne (by decide))

private lemma mobiusPhi_one (z : ℂ) : mobiusPhi 1 z = z := by
  have h0 : (1 : Equiv.Perm (Fin 4)).symm 0 = 0 := rfl
  have h1 : (1 : Equiv.Perm (Fin 4)).symm 1 = 1 := rfl
  have h2 : (1 : Equiv.Perm (Fin 4)).symm 2 = 2 := rfl
  have h3 : (1 : Equiv.Perm (Fin 4)).symm 3 = 3 := rfl
  unfold mobiusPhi; rw [h0, h1, h2, h3]; dsimp [evalExtP]; simp

private lemma mobiusPhi_swap01 (z : ℂ) : mobiusPhi (Equiv.swap 0 1) z = 1 - z := by
  have h0 : (Equiv.swap (0 : Fin 4) 1).symm 0 = 1 := by decide
  have h1 : (Equiv.swap (0 : Fin 4) 1).symm 1 = 0 := by decide
  have h2 : (Equiv.swap (0 : Fin 4) 1).symm 2 = 2 := by decide
  have h3 : (Equiv.swap (0 : Fin 4) 1).symm 3 = 3 := by decide
  unfold mobiusPhi; rw [h0, h1, h2, h3]; dsimp [evalExtP]; ring

private lemma mobiusPhi_swap03 (z : ℂ) : mobiusPhi (Equiv.swap 0 3) z = z⁻¹ := by
  have h0 : (Equiv.swap (0 : Fin 4) 3).symm 0 = 3 := by decide
  have h1 : (Equiv.swap (0 : Fin 4) 3).symm 1 = 1 := by decide
  have h2 : (Equiv.swap (0 : Fin 4) 3).symm 2 = 2 := by decide
  have h3 : (Equiv.swap (0 : Fin 4) 3).symm 3 = 0 := by decide
  unfold mobiusPhi; rw [h0, h1, h2, h3]; dsimp [evalExtP]; simp

private lemma mobiusPhi_swap12 (z : ℂ) : mobiusPhi (Equiv.swap 1 2) z = z⁻¹ := by
  have h0 : (Equiv.swap (1 : Fin 4) 2).symm 0 = 0 := by decide
  have h1 : (Equiv.swap (1 : Fin 4) 2).symm 1 = 2 := by decide
  have h2 : (Equiv.swap (1 : Fin 4) 2).symm 2 = 1 := by decide
  have h3 : (Equiv.swap (1 : Fin 4) 2).symm 3 = 3 := by decide
  unfold mobiusPhi; rw [h0, h1, h2, h3]; dsimp [evalExtP]; simp

private lemma perm_fin4_induction (P : Equiv.Perm (Fin 4) → Prop)
    (h1 : P 1)
    (h01 : ∀ ρ, P ρ → P (Equiv.swap (0 : Fin 4) 1 * ρ))
    (h03 : ∀ ρ, P ρ → P (Equiv.swap (0 : Fin 4) 3 * ρ))
    (h12 : ∀ ρ, P ρ → P (Equiv.swap (1 : Fin 4) 2 * ρ)) :
    ∀ σ : Equiv.Perm (Fin 4), P σ := by
  let S : Subgroup (Equiv.Perm (Fin 4)) :=
    Subgroup.closure ({Equiv.swap (0 : Fin 4) 1, Equiv.swap 0 3, Equiv.swap 1 2} :
      Set (Equiv.Perm (Fin 4)))
  have h01S : Equiv.swap (0 : Fin 4) 1 ∈ S := Subgroup.subset_closure (by simp)
  have h03S : Equiv.swap (0 : Fin 4) 3 ∈ S := Subgroup.subset_closure (by simp)
  have h12S : Equiv.swap (1 : Fin 4) 2 ∈ S := Subgroup.subset_closure (by simp)
  have h02S : Equiv.swap (0 : Fin 4) 2 ∈ S := by
    have : Equiv.swap (0 : Fin 4) 2 = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by
      ext x; fin_cases x <;> decide
    rw [this]; exact S.mul_mem (S.mul_mem h01S h12S) h01S
  have h13S : Equiv.swap (1 : Fin 4) 3 ∈ S := by
    have : Equiv.swap (1 : Fin 4) 3 = Equiv.swap 0 1 * Equiv.swap 0 3 * Equiv.swap 0 1 := by
      ext x; fin_cases x <;> decide
    rw [this]; exact S.mul_mem (S.mul_mem h01S h03S) h01S
  have h23S : Equiv.swap (2 : Fin 4) 3 ∈ S := by
    have : Equiv.swap (2 : Fin 4) 3 = Equiv.swap 0 2 * Equiv.swap 0 3 * Equiv.swap 0 2 := by
      ext x; fin_cases x <;> decide
    rw [this]; exact S.mul_mem (S.mul_mem h02S h03S) h02S
  have hmem : ∀ σ : Equiv.Perm (Fin 4), σ ∈ S := by
    intro σ
    refine Equiv.Perm.swap_induction_on σ S.one_mem ?_
    intro f x y hxy hf
    have hsw : Equiv.swap x y ∈ S := by
      fin_cases x <;> fin_cases y <;>
        first
        | exact absurd rfl hxy
        | exact h01S | exact h02S | exact h03S | exact h12S | exact h13S | exact h23S
        | (rw [Equiv.swap_comm];
           first | exact h01S | exact h02S | exact h03S | exact h12S | exact h13S | exact h23S)
    exact S.mul_mem hsw hf
  have hclosed : ∀ σ ∈ S, ∀ ρ, P ρ → P (σ * ρ) := by
    intro σ hσ
    refine Subgroup.closure_induction (p := fun σ _ => ∀ ρ, P ρ → P (σ * ρ)) ?_ ?_ ?_ ?_ hσ
    · intro g hg ρ hρ
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · exact h01 ρ hρ
      · exact h03 ρ hρ
      · exact h12 ρ hρ
    · intro ρ hρ; simpa using hρ
    · intro x y _ _ ihx ihy ρ hρ
      rw [mul_assoc]; exact ihx (y * ρ) (ihy ρ hρ)
    · intro x hx ihx ρ hρ
      have hinv : x⁻¹ ∈ S := S.inv_mem hx
      have hfin : ∃ n : ℕ, 0 < n ∧ x ^ n = 1 := by
        have hord := isOfFinOrder_of_finite x
        exact ⟨orderOf x, orderOf_pos x, pow_orderOf_eq_one x⟩
      rcases hfin with ⟨n, hn, hxn⟩
      have hpow : ∀ k : ℕ, ∀ r, P r → P (x ^ k * r) := by
        intro k
        induction k with
        | zero => intro r hr; simpa using hr
        | succ k ihk =>
          intro r hr
          rw [pow_succ', mul_assoc]
          exact ihx (x ^ k * r) (ihk r hr)
      have hinv_eq : x⁻¹ = x ^ (n - 1) := by
        apply mul_left_cancel (a := x)
        rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel hn, hxn]
      rw [hinv_eq]
      exact hpow (n - 1) ρ hρ
  intro σ
  simpa using hclosed σ (hmem σ) 1 h1

private lemma mobiusPhi_gen_mul (g : Equiv.Perm (Fin 4))
    (hg : g = Equiv.swap 0 1 ∨ g = Equiv.swap 0 3 ∨ g = Equiv.swap 1 2)
    (ρ : Equiv.Perm (Fin 4)) {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    mobiusPhi (g * ρ) z = mobiusPhi g (mobiusPhi ρ z) := by
  have hz01 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have h01 := ρ.symm.injective.ne (show (0 : Fin 4) ≠ 1 by decide)
  have h02 := ρ.symm.injective.ne (show (0 : Fin 4) ≠ 2 by decide)
  have h03 := ρ.symm.injective.ne (show (0 : Fin 4) ≠ 3 by decide)
  have h12 := ρ.symm.injective.ne (show (1 : Fin 4) ≠ 2 by decide)
  have h13 := ρ.symm.injective.ne (show (1 : Fin 4) ≠ 3 by decide)
  have h23 := ρ.symm.injective.ne (show (2 : Fin 4) ≠ 3 by decide)
  rcases hg with rfl | rfl | rfl
  · rw [mobiusPhi_swap01]
    unfold mobiusPhi
    have hmul : ∀ k : Fin 4, (Equiv.swap (0 : Fin 4) 1 * ρ).symm k = ρ.symm ((Equiv.swap (0 : Fin 4) 1).symm k) :=
      fun _ => rfl
    have hs0 : (Equiv.swap (0 : Fin 4) 1 * ρ).symm 0 = ρ.symm 1 := by
      rw [hmul]; congr 1
    have hs1 : (Equiv.swap (0 : Fin 4) 1 * ρ).symm 1 = ρ.symm 0 := by
      rw [hmul]; congr 1
    have hs2 : (Equiv.swap (0 : Fin 4) 1 * ρ).symm 2 = ρ.symm 2 := by
      rw [hmul]; congr 1
    have hs3 : (Equiv.swap (0 : Fin 4) 1 * ρ).symm 3 = ρ.symm 3 := by
      rw [hmul]; congr 1
    rw [hs0, hs1, hs2, hs3]
    generalize ρ.symm 0 = a at h01 h02 h03
    generalize ρ.symm 1 = b at h01 h12 h13
    generalize ρ.symm 2 = c at h02 h12 h23
    generalize ρ.symm 3 = d at h03 h13 h23
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      first | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h03
            | exact absurd rfl h12 | exact absurd rfl h13 | exact absurd rfl h23
            | (dsimp only [evalExtP]; field_simp [hz0, hz01, h1z]; try ring)
  · rw [mobiusPhi_swap03]
    unfold mobiusPhi
    have hmul : ∀ k : Fin 4, (Equiv.swap (0 : Fin 4) 3 * ρ).symm k = ρ.symm ((Equiv.swap (0 : Fin 4) 3).symm k) :=
      fun _ => rfl
    have hs0 : (Equiv.swap (0 : Fin 4) 3 * ρ).symm 0 = ρ.symm 3 := by
      rw [hmul]; congr 1
    have hs1 : (Equiv.swap (0 : Fin 4) 3 * ρ).symm 1 = ρ.symm 1 := by
      rw [hmul]; congr 1
    have hs2 : (Equiv.swap (0 : Fin 4) 3 * ρ).symm 2 = ρ.symm 2 := by
      rw [hmul]; congr 1
    have hs3 : (Equiv.swap (0 : Fin 4) 3 * ρ).symm 3 = ρ.symm 0 := by
      rw [hmul]; congr 1
    rw [hs0, hs1, hs2, hs3]
    generalize ρ.symm 0 = a at h01 h02 h03
    generalize ρ.symm 1 = b at h01 h12 h13
    generalize ρ.symm 2 = c at h02 h12 h23
    generalize ρ.symm 3 = d at h03 h13 h23
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      first | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h03
            | exact absurd rfl h12 | exact absurd rfl h13 | exact absurd rfl h23
            | (dsimp only [evalExtP]; field_simp [hz0, hz01, h1z]; try ring)
  · rw [mobiusPhi_swap12]
    unfold mobiusPhi
    have hmul : ∀ k : Fin 4, (Equiv.swap (1 : Fin 4) 2 * ρ).symm k = ρ.symm ((Equiv.swap (1 : Fin 4) 2).symm k) :=
      fun _ => rfl
    have hs0 : (Equiv.swap (1 : Fin 4) 2 * ρ).symm 0 = ρ.symm 0 := by
      rw [hmul]; congr 1
    have hs1 : (Equiv.swap (1 : Fin 4) 2 * ρ).symm 1 = ρ.symm 2 := by
      rw [hmul]; congr 1
    have hs2 : (Equiv.swap (1 : Fin 4) 2 * ρ).symm 2 = ρ.symm 1 := by
      rw [hmul]; congr 1
    have hs3 : (Equiv.swap (1 : Fin 4) 2 * ρ).symm 3 = ρ.symm 3 := by
      rw [hmul]; congr 1
    rw [hs0, hs1, hs2, hs3]
    generalize ρ.symm 0 = a at h01 h02 h03
    generalize ρ.symm 1 = b at h01 h12 h13
    generalize ρ.symm 2 = c at h02 h12 h23
    generalize ρ.symm 3 = d at h03 h13 h23
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      first | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h03
            | exact absurd rfl h12 | exact absurd rfl h13 | exact absurd rfl h23
            | (dsimp only [evalExtP]; field_simp [hz0, hz01, h1z]; try ring)

private lemma permWeight_isCompleted {d m : ℕ} {w : (Fin 4 ⊕ Fin m) → (Fin 4 ⊕ Fin m) → ℝ}
    (hw : IsCompletedWeighted d m w) (σ : Equiv.Perm (Fin 4)) :
    IsCompletedWeighted d m (permWeight σ w) := by
  let e : (Fin 4 ⊕ Fin m) ≃ (Fin 4 ⊕ Fin m) := Equiv.sumCongr σ.symm (Equiv.refl (Fin m))
  have he : ∀ u, permExt σ u = e u := by
    intro u; cases u <;> rfl
  refine ⟨fun a b => hw.1 _ _, fun a => hw.2.1 _, fun i => ?_, fun a => ?_⟩
  · simp only [permWeight, he]
    exact (Equiv.sum_comp e (fun u => w (Sum.inr i) u)).trans (hw.2.2.1 i)
  · simp only [permWeight, he]
    exact (Equiv.sum_comp e (fun u => w (Sum.inl (σ.symm a)) u)).trans (hw.2.2.2 (σ.symm a))

private lemma permWeight_mul {m : ℕ} (τ σ : Equiv.Perm (Fin 4))
    (w : (Fin 4 ⊕ Fin m) → (Fin 4 ⊕ Fin m) → ℝ) :
    permWeight (τ * σ) w = permWeight τ (permWeight σ w) := by
  funext u v
  cases u <;> cases v <;> simp [permWeight, permExt, Equiv.Perm.mul_def]

private lemma permWeight_one {m : ℕ} (w : (Fin 4 ⊕ Fin m) → (Fin 4 ⊕ Fin m) → ℝ) :
    permWeight 1 w = w := by
  funext u v; cases u <;> cases v <;> rfl

private lemma measure_pi_eval_preimage_eq_zero {E : Type*}
    [MeasureSpace E] [SigmaFinite (volume : Measure E)] {m : ℕ}
    {t : Set E} (ht : volume t = 0) (i : Fin m) :
    (volume : Measure (Fin m → E)) ((fun x : Fin m → E => x i) ⁻¹' t) = 0 := by
  have heq : (fun x : Fin m → E => x i) ⁻¹' t =
      Set.univ.pi (fun j : Fin m => if j = i then t else Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro hx j; split_ifs with hji
      · subst hji; exact hx
      · trivial
    · intro h; simpa using h i
  rw [heq, show (volume : Measure (Fin m → E)) = Measure.pi (fun _ : Fin m => (volume : Measure E)) from rfl,
    Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ht])

/-- General coordinatewise change-of-variables lemma on `Fin m → E` via `LinearMap.det_pi`. -/
private lemma integral_pi_change_of_vars {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {s₀ : Set E} (hs₀ : MeasurableSet s₀)
    (hs₀_null : volume s₀ᶜ = 0)
    {f : E → E} {f' : E → E →L[ℝ] E}
    (hf' : ∀ x ∈ s₀, HasFDerivAt f (f' x) x)
    (hinj : Set.InjOn f s₀)
    (himg : f '' s₀ = s₀)
    (g : (Fin m → E) → F) :
    ∫ y : Fin m → E, g y =
      ∫ x : Fin m → E, (∏ i : Fin m, |(f' (x i)).det|) • g (fun i => f (x i)) := by
  let s : Set (Fin m → E) := { x | ∀ i : Fin m, x i ∈ s₀ }
  have hs_meas : MeasurableSet s := by
    have : s = ⋂ i : Fin m, (fun x : Fin m → E => x i) ⁻¹' s₀ := by ext x; simp [s]
    rw [this]
    exact MeasurableSet.iInter fun i => hs₀.preimage (measurable_pi_apply i)
  have hs_null : volume sᶜ = 0 := by
    have hsub : sᶜ ⊆ ⋃ i : Fin m, (fun x : Fin m → E => x i) ⁻¹' s₀ᶜ := by
      intro x hx
      simp only [s, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall] at hx
      rcases hx with ⟨i, hi⟩
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    exact measure_mono_null hsub (measure_iUnion_null fun i =>
      measure_pi_eval_preimage_eq_zero hs₀_null i)
  let Fmap : (Fin m → E) → (Fin m → E) := fun x i => f (x i)
  let Fderiv : (Fin m → E) → (Fin m → E) →L[ℝ] (Fin m → E) :=
    fun x => ContinuousLinearMap.pi fun i => (f' (x i)).comp (ContinuousLinearMap.proj i)
  have hFimg : Fmap '' s = s := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ i
      exact himg ▸ Set.mem_image_of_mem f (hx i)
    · intro hy
      have hex : ∀ i : Fin m, ∃ x ∈ s₀, f x = y i := fun i => by
        have := hy i
        rw [← himg] at this
        exact this
      choose x hx₀ hfx using hex
      exact ⟨x, hx₀, funext hfx⟩
  have hFinj : Set.InjOn Fmap s := by
    intro x₁ hx₁ x₂ hx₂ heq
    funext i
    exact hinj (hx₁ i) (hx₂ i) (congr_fun heq i)
  have hFd : ∀ x ∈ s, HasFDerivWithinAt Fmap (Fderiv x) s x := by
    intro x hx
    refine (hasFDerivAt_pi.mpr fun i => ?_).hasFDerivWithinAt
    exact (hf' (x i) (hx i)).comp x (hasFDerivAt_apply i x)
  have hdet : ∀ x : Fin m → E, |(Fderiv x).det| = ∏ i : Fin m, |(f' (x i)).det| := by
    intro x
    have hlin : (Fderiv x).toLinearMap = LinearMap.pi fun i => (f' (x i)).toLinearMap ∘ₗ LinearMap.proj i := by
      ext v i; rfl
    change |LinearMap.det (Fderiv x).toLinearMap| = ∏ i : Fin m, |LinearMap.det (f' (x i)).toLinearMap|
    rw [hlin, LinearMap.det_pi, Finset.abs_prod]
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume hs_meas hFd hFinj g
  rw [hFimg] at hcov
  have hrestr : ∀ (h : (Fin m → E) → F), ∫ x in s, h x = ∫ x, h x := fun h => by
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    filter_upwards [compl_mem_ae_iff.mpr hs_null] with x hx
    intro hns
    exact absurd (by simpa using hx) hns
  rw [hrestr g, hrestr _] at hcov
  rw [hcov]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only [Fmap]
  rw [hdet x]

/-- Reflection flipping coordinate `1` in `ℝ^d` (`d ≥ 3`). -/
private noncomputable def reflectCoord1 (d : ℕ) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp
    ((LinearMap.pi fun i : Fin d =>
      if i.val = 1 then -(LinearMap.proj i) else LinearMap.proj i).comp
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap)
    |>.toContinuousLinearMap

private lemma reflectCoord1_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    reflectCoord1 d x i = if i.val = 1 then -(x i) else x i := by
  simp [reflectCoord1]
  split_ifs <;> rfl

private lemma reflectCoord1_invol {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    reflectCoord1 d (reflectCoord1 d x) = x := by
  ext i
  rw [reflectCoord1_apply, reflectCoord1_apply]
  split_ifs <;> simp

private lemma reflectCoord1_norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖reflectCoord1 d x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [reflectCoord1_apply]
  split_ifs <;> simp

private lemma reflectCoord1_vecE1 {d : ℕ} : reflectCoord1 d (vecE1 d) = vecE1 d := by
  ext i; rw [reflectCoord1_apply]; simp [vecE1]; split_ifs <;> simp_all

private lemma reflectCoord1_vecEmb {d : ℕ} (z : ℂ) :
    reflectCoord1 d (vecEmb d z) = vecEmb d (star z) := by
  ext i
  rw [reflectCoord1_apply]
  simp only [vecEmb, WithLp.ofLp_toLp]
  split_ifs with h1 h0 h2 <;> simp_all

private lemma reflectCoord1_abs_det {d : ℕ} : |(reflectCoord1 d).det| = 1 := by
  have hcomp : (reflectCoord1 d).toLinearMap.comp (reflectCoord1 d).toLinearMap = LinearMap.id := by
    apply LinearMap.ext; intro x
    change reflectCoord1 d (reflectCoord1 d x) = x
    exact reflectCoord1_invol x
  have hsq : (reflectCoord1 d).det * (reflectCoord1 d).det = 1 := by
    change LinearMap.det (reflectCoord1 d).toLinearMap * LinearMap.det (reflectCoord1 d).toLinearMap = 1
    rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have habs : |(reflectCoord1 d).det| ^ 2 = 1 := by rw [sq_abs, sq, hsq]
  nlinarith [abs_nonneg (reflectCoord1 d).det]

/-- 2D complex multiplication similarity on coordinates (0, 1) and scaling by `‖z‖` on coords `≥ 2` in `ℝ^d`. -/
private noncomputable def simZLinear (d : ℕ) (hd : 3 ≤ d) (z : ℂ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  let L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    LinearMap.pi fun i : Fin d =>
      if i.val = 0 then
        z.re • LinearMap.proj ⟨0, by omega⟩ - z.im • LinearMap.proj ⟨1, by omega⟩
      else if i.val = 1 then
        z.im • LinearMap.proj ⟨0, by omega⟩ + z.re • LinearMap.proj ⟨1, by omega⟩
      else
        ‖z‖ • LinearMap.proj i
  ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp
    (L.comp (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap)).toContinuousLinearMap

private lemma simZLinear_apply {d : ℕ} (hd : 3 ≤ d) (z : ℂ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    simZLinear d hd z x i =
      if i.val = 0 then z.re * x ⟨0, by omega⟩ - z.im * x ⟨1, by omega⟩
      else if i.val = 1 then z.im * x ⟨0, by omega⟩ + z.re * x ⟨1, by omega⟩
      else ‖z‖ * x i := by
  unfold simZLinear
  dsimp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearEquiv.coe_coe,
    WithLp.linearEquiv_symm_apply, WithLp.linearEquiv_apply, WithLp.ofLp_toLp, LinearMap.pi_apply]
  by_cases h0 : i.val = 0
  · simp [h0, smul_eq_mul]
  · by_cases h1 : i.val = 1
    · simp [h0, h1, smul_eq_mul]
    · simp [h0, h1, smul_eq_mul]

private lemma simZLinear_norm {d : ℕ} (hd : 3 ≤ d) (z : ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖simZLinear d hd z x‖ = ‖z‖ * ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  have hz_nn : 0 ≤ ‖z‖ := norm_nonneg z
  have hsum : ∑ i : Fin d, ‖simZLinear d hd z x i‖ ^ 2 = ‖z‖ ^ 2 * ∑ i : Fin d, ‖x i‖ ^ 2 := by
    have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by intro h; simp [Fin.ext_iff] at h
    have hsplit : ∀ f : Fin d → ℝ,
        ∑ i : Fin d, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ +
          ∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, f i := by
      intro f
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ ⟨0, by omega⟩)]
      have h1mem : (⟨1, by omega⟩ : Fin d) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
        Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ f h1mem]
      ring
    rw [hsplit, hsplit, mul_add, mul_add]
    have hpair : ‖simZLinear d hd z x ⟨0, by omega⟩‖ ^ 2 + ‖simZLinear d hd z x ⟨1, by omega⟩‖ ^ 2 =
        ‖z‖ ^ 2 * (‖x ⟨0, by omega⟩‖ ^ 2 + ‖x ⟨1, by omega⟩‖ ^ 2) := by
      rw [simZLinear_apply, simZLinear_apply]
      simp only [ite_true, ite_false, show (1 : ℕ) ≠ 0 by omega, Real.norm_eq_abs, sq_abs]
      have hz2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hz2]; ring
    have hrest : ∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩,
          ‖simZLinear d hd z x i‖ ^ 2 =
        ‖z‖ ^ 2 * ∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, ‖x i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi1 : i.val ≠ 1 := by
        intro h; exact (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have hi0 : i.val ≠ 0 := by
        intro h; exact (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
      rw [simZLinear_apply]
      simp only [hi0, hi1, ite_false, Real.norm_eq_abs, sq_abs]
      ring
    linarith
  rw [hsum, Real.sqrt_mul (sq_nonneg ‖z‖), Real.sqrt_sq hz_nn]

private lemma simZLinear_vecE1 {d : ℕ} (hd : 3 ≤ d) (z : ℂ) :
    simZLinear d hd z (vecE1 d) = vecEmb d z := by
  ext i
  rw [simZLinear_apply]
  have he0 : vecE1 d ⟨0, by omega⟩ = 1 := by simp [vecE1]
  have he1 : vecE1 d ⟨1, by omega⟩ = 0 := by simp [vecE1]
  rw [he0, he1]
  by_cases h0 : i.val = 0
  · simp [h0, vecEmb]
  · by_cases h1 : i.val = 1
    · simp [h0, h1, vecEmb]
    · simp [h0, h1, vecEmb, vecE1]

private lemma simZLinear_vecEmb_inv {d : ℕ} (hd : 3 ≤ d) {z : ℂ} (hz : z ≠ 0) :
    simZLinear d hd z (vecEmb d z⁻¹) = vecE1 d := by
  have hz2 : z.re ^ 2 + z.im ^ 2 ≠ 0 := by
    have hpos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
    rw [Complex.normSq_apply] at hpos; linarith
  ext i
  rw [simZLinear_apply]
  simp only [vecEmb, vecE1, WithLp.ofLp_toLp, ite_true, show (1 : ℕ) ≠ 0 by omega, ite_false,
    Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
  by_cases h0 : i.val = 0
  · simp only [h0, ite_true]; field_simp [hz2]; ring
  · by_cases h1 : i.val = 1
    · simp only [h0, h1, ite_false, ite_true, show (1 : ℕ) ≠ 0 by omega]; field_simp [hz2]; ring
    · simp [h0, h1]

private lemma simZLinear_abs_det {d : ℕ} (hd : 3 ≤ d) {z : ℂ} (hz : z ≠ 0) :
    |(simZLinear d hd z).det| = ‖z‖ ^ d := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let R : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    ‖z‖⁻¹ • (simZLinear d hd z).toLinearMap
  have hR_norm : ∀ x, ‖R x‖ = ‖x‖ := by
    intro x
    simp only [R, LinearMap.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzpos),
      ContinuousLinearMap.coe_coe, simZLinear_norm hd z x]
    field_simp [hzpos.ne']
  have hR_orth : ∀ x y, @inner ℝ _ _ (R x) (R y) = @inner ℝ _ _ x y := by
    intro x y
    have hadd := hR_norm (x + y)
    have hsub := hR_norm (x - y)
    have h1 : ‖R x + R y‖ ^ 2 - ‖R x - R y‖ ^ 2 = 4 * @inner ℝ _ _ (R x) (R y) := by
      rw [norm_add_sq_real, norm_sub_sq_real]; ring
    have h2 : ‖x + y‖ ^ 2 - ‖x - y‖ ^ 2 = 4 * @inner ℝ _ _ x y := by
      rw [norm_add_sq_real, norm_sub_sq_real]; ring
    rw [← map_add, hadd, ← map_sub, hsub] at h1
    linarith
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let M : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix b b R
  have hMorth : M.transpose * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ k : Fin d, M.transpose i k * M k j = @inner ℝ _ _ (R (b i)) (R (b j)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [Matrix.transpose_apply, dotProduct, star_trivial]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : M k i = R (b i) k := by
        simpa [M, b, LinearMap.toMatrix_apply] using
          (EuclideanSpace.basisFun (Fin d) ℝ).repr_apply_apply (R (b i)) k
      have h2 : M k j = R (b j) k := by
        simpa [M, b, LinearMap.toMatrix_apply] using
          (EuclideanSpace.basisFun (Fin d) ℝ).repr_apply_apply (R (b j)) k
      rw [h1, h2, mul_comm]
    rw [hsum, hR_orth]
    by_cases hij : i = j
    · subst hij
      simpa [b] using (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i
    · simp only [hij, ite_false]
      exact (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.2 hij
  have hRdet_sq : LinearMap.det R ^ 2 = 1 := by
    rw [← LinearMap.det_toMatrix b R]
    have := congr_arg Matrix.det hMorth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    nlinarith
  have hRabs : |LinearMap.det R| = 1 := by
    have : |LinearMap.det R| ^ 2 = 1 := by rw [sq_abs, hRdet_sq]
    nlinarith [abs_nonneg (LinearMap.det R)]
  have hT_eq : (simZLinear d hd z).toLinearMap = ‖z‖ • R := by
    ext x; simp [R, smul_smul, mul_inv_cancel₀ hzpos.ne']
  change |LinearMap.det (simZLinear d hd z).toLinearMap| = ‖z‖ ^ d
  rw [hT_eq, LinearMap.det_smul, abs_mul, hRabs, mul_one]
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  rw [hfr, abs_of_pos (pow_pos hzpos d)]

/-- Inversion map `x ↦ ‖x‖^{-2} • x` on `ℝ^d`. -/
private noncomputable def invVec (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (‖x‖ ^ 2)⁻¹ • x

private lemma invVec_invol {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    invVec d (invVec d x) = x := by
  have hnpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  unfold invVec
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hnpos)), smul_smul]
  have : (((‖x‖ ^ 2)⁻¹ * ‖x‖) ^ 2)⁻¹ * (‖x‖ ^ 2)⁻¹ = 1 := by field_simp [hnpos.ne']
  rw [this, one_smul]

private lemma invVec_norm {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ‖invVec d x‖ = ‖x‖⁻¹ := by
  have hnpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  unfold invVec
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hnpos))]
  field_simp [hnpos.ne']

private lemma invVec_sub_norm {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖invVec d x - invVec d y‖ = ‖x - y‖ / (‖x‖ * ‖y‖) := by
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hyp : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hsq : ‖invVec d x - invVec d y‖ ^ 2 = (‖x - y‖ / (‖x‖ * ‖y‖)) ^ 2 := by
    rw [div_pow, norm_sub_sq_real, norm_sub_sq_real, invVec_norm hx, invVec_norm hy]
    unfold invVec
    rw [inner_smul_left, inner_smul_right]
    simp only [starRingEnd_apply, star_trivial]
    field_simp [hxp.ne', hyp.ne']
    ring
  have hnn1 : 0 ≤ ‖invVec d x - invVec d y‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖x - y‖ / (‖x‖ * ‖y‖) := div_nonneg (norm_nonneg _) (mul_pos hxp hyp).le
  nlinarith [sq_nonneg (‖invVec d x - invVec d y‖ - ‖x - y‖ / (‖x‖ * ‖y‖))]

private lemma hasFDerivAt_invVec {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    HasFDerivAt (invVec d)
      ((‖x‖ ^ 2)⁻¹ • (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
        ((2 / ‖x‖ ^ 2) • (innerSL ℝ x).smulRight x))) x := by
  have hnpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq_ne : ‖x‖ ^ 2 ≠ 0 := (sq_pos_of_pos hnpos).ne'
  have hnsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    have h := (hasFDerivAt_id x).norm_sq
    refine h.congr_fderiv ?_
    ext v; simp [two_smul]
  have hinv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => (‖y‖ ^ 2)⁻¹)
      (-((‖x‖ ^ 2) ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ x)) x :=
    (hasDerivAt_inv hsq_ne).comp_hasFDerivAt x hnsq
  have hsmul := hinv.smul (hasFDerivAt_id x)
  refine hsmul.congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, id_eq, smul_eq_mul, smul_smul,
    smul_sub, sub_eq_add_neg, smul_add, smul_neg, neg_mul, neg_smul, mul_assoc]
  have hcoef : ((‖x‖ ^ 2) ^ 2)⁻¹ * (2 * @inner ℝ _ _ x v) =
      (‖x‖ ^ 2)⁻¹ * (2 / ‖x‖ ^ 2 * @inner ℝ _ _ x v) := by
    field_simp [hnpos.ne']
  rw [hcoef]

private lemma abs_det_invVec_fderiv {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    |((‖x‖ ^ 2)⁻¹ • (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
        ((2 / ‖x‖ ^ 2) • (innerSL ℝ x).smulRight x))).det| = ‖x‖ ^ (-(2 * (d : ℝ))) := by
  have hnpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
      ((2 / ‖x‖ ^ 2) • (innerSL ℝ x).smulRight x)).toLinearMap
  have hH_invol : H.comp H = LinearMap.id := by
    apply LinearMap.ext; intro v
    have hxx : @inner ℝ _ _ x x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
    simp only [H, LinearMap.comp_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_sub_right, inner_smul_right, hxx]
    have hcoef : (2 / ‖x‖ ^ 2) * (@inner ℝ _ _ x v - (2 / ‖x‖ ^ 2) * (@inner ℝ _ _ x v * ‖x‖ ^ 2)) =
        -((2 / ‖x‖ ^ 2) * @inner ℝ _ _ x v) := by
      field_simp [hnpos.ne']; ring
    rw [smul_smul, smul_smul, hcoef, neg_smul]
    abel
  have hH_sq : LinearMap.det H ^ 2 = 1 := by
    rw [sq, ← LinearMap.det_comp, hH_invol, LinearMap.det_id]
  have hH_abs : |LinearMap.det H| = 1 := by
    have : |LinearMap.det H| ^ 2 = 1 := by rw [sq_abs, hH_sq]
    nlinarith [abs_nonneg (LinearMap.det H)]
  change |LinearMap.det ((‖x‖ ^ 2)⁻¹ • H)| = ‖x‖ ^ (-(2 * (d : ℝ)))
  rw [LinearMap.det_smul, abs_mul, hH_abs, mul_one]
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  rw [hfr, abs_of_pos (pow_pos (inv_pos.mpr (sq_pos_of_pos hnpos)) d)]
  rw [inv_pow, Real.rpow_neg hnpos.le, ← pow_mul, ← Real.rpow_natCast]
  push_cast; rfl

private lemma completedGraphFn_swap01 {d m : ℕ} (hd : 3 ≤ d)
    {w : (Fin 4 ⊕ Fin m) → (Fin 4 ⊕ Fin m) → ℝ} (hw : IsCompletedWeighted d m w)
    {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    completedGraphFn d m w z =
      completedGraphFn d m (permWeight (Equiv.swap 0 1) w) (mobiusPhi (Equiv.swap 0 1) z) := by
  rw [mobiusPhi_swap01]
  unfold completedGraphFn
  have hvec1z : vecEmb d (1 - z) = vecE1 d - vecEmb d z := by
    ext i; simp only [vecEmb, vecE1, PiLp.sub_apply, WithLp.ofLp_toLp]
    split_ifs with h0 h1 <;> simp_all
  have hnorm1 : ‖vecEmb d (1 - z)‖ = ‖vecEmb d z - vecE1 d‖ := by
    rw [hvec1z, norm_sub_rev]
  have hnorm2 : ‖vecEmb d (1 - z) - vecE1 d‖ = ‖vecEmb d z‖ := by
    rw [hvec1z, show vecE1 d - vecEmb d z - vecE1 d = -vecEmb d z by abel, norm_neg]
  have hw02 : permWeight (Equiv.swap 0 1) w (Sum.inl 0) (Sum.inl 2) = w (Sum.inl 1) (Sum.inl 2) := by
    have h0 : (Equiv.swap (0 : Fin 4) 1).symm 0 = 1 := by decide
    have h2 : (Equiv.swap (0 : Fin 4) 1).symm 2 = 2 := by decide
    change w (Sum.inl ((Equiv.swap (0 : Fin 4) 1).symm 0)) (Sum.inl ((Equiv.swap (0 : Fin 4) 1).symm 2)) = _
    rw [h0, h2]
  have hw12 : permWeight (Equiv.swap 0 1) w (Sum.inl 1) (Sum.inl 2) = w (Sum.inl 0) (Sum.inl 2) := by
    have h1 : (Equiv.swap (0 : Fin 4) 1).symm 1 = 0 := by decide
    have h2 : (Equiv.swap (0 : Fin 4) 1).symm 2 = 2 := by decide
    change w (Sum.inl ((Equiv.swap (0 : Fin 4) 1).symm 1)) (Sum.inl ((Equiv.swap (0 : Fin 4) 1).symm 2)) = _
    rw [h1, h2]
  have hint : ∫ x : Fin m → EuclideanSpace ℝ (Fin d), completedIntIntegrand d m w z x =
      ∫ y : Fin m → EuclideanSpace ℝ (Fin d),
        completedIntIntegrand d m (permWeight (Equiv.swap 0 1) w) (1 - z) y := by
    have hcov := integral_pi_change_of_vars (E := EuclideanSpace ℝ (Fin d)) (F := ℝ) (m := m)
      (s₀ := Set.univ) MeasurableSet.univ (by simp)
      (f := fun x : EuclideanSpace ℝ (Fin d) => vecE1 d - x)
      (f' := fun _ => -(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))))
      (fun x _ => by
        simpa [Pi.sub_def] using (hasFDerivAt_const (vecE1 d) x).sub (hasFDerivAt_id x))
      (fun x₁ _ x₂ _ h => by simpa using h)
      (by ext y; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]; exact ⟨vecE1 d - y, by abel⟩)
      (completedIntIntegrand d m (permWeight (Equiv.swap 0 1) w) (1 - z))
    rw [hcov]
    symm
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hdet : ∀ _i : Fin m, |(-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))).det| = 1 := by
      intro _
      have hneg : (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))).toLinearMap =
          (-1 : ℝ) • LinearMap.id := by
        apply LinearMap.ext; intro v
        change -v = (-1 : ℝ) • v
        rw [neg_one_smul]
      change |LinearMap.det (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))).toLinearMap| = 1
      rw [hneg, LinearMap.det_smul, LinearMap.det_id, mul_one, abs_pow, abs_neg, abs_one, one_pow]
    dsimp only
    rw [Finset.prod_eq_one (fun i _ => hdet i), one_smul]
    unfold completedIntIntegrand
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      have hn0 : ‖vecE1 d - x i‖ = ‖x i - vecE1 d‖ := norm_sub_rev _ _
      have hn1 : ‖vecE1 d - x i - vecE1 d‖ = ‖x i‖ := by
        rw [show vecE1 d - x i - vecE1 d = -x i by abel, norm_neg]
      have hn2 : ‖vecE1 d - x i - vecEmb d (1 - z)‖ = ‖x i - vecEmb d z‖ := by
        rw [hvec1z, show vecE1 d - x i - (vecE1 d - vecEmb d z) = -(x i - vecEmb d z) by abel,
          norm_neg]
      have hs0 : (Equiv.swap (0 : Fin 4) 1).symm 0 = 1 := by decide
      have hs1 : (Equiv.swap (0 : Fin 4) 1).symm 1 = 0 := by decide
      have hs2 : (Equiv.swap (0 : Fin 4) 1).symm 2 = 2 := by decide
      have hpi0 : permWeight (Equiv.swap 0 1) w (Sum.inr i) (Sum.inl 0) = w (Sum.inr i) (Sum.inl 1) := by
        change w (Sum.inr i) (Sum.inl ((Equiv.swap (0 : Fin 4) 1).symm 0)) = _; rw [hs0]
      have hpi1 : permWeight (Equiv.swap 0 1) w (Sum.inr i) (Sum.inl 1) = w (Sum.inr i) (Sum.inl 0) := by
        change w (Sum.inr i) (Sum.inl ((Equiv.swap (0 : Fin 4) 1).symm 1)) = _; rw [hs1]
      have hpi2 : permWeight (Equiv.swap 0 1) w (Sum.inr i) (Sum.inl 2) = w (Sum.inr i) (Sum.inl 2) := by
        change w (Sum.inr i) (Sum.inl ((Equiv.swap (0 : Fin 4) 1).symm 2)) = _; rw [hs2]
      rw [hn0, hn1, hn2, hpi0, hpi1, hpi2]; ring
    · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      split_ifs
      · have hij : permWeight (Equiv.swap 0 1) w (Sum.inr i) (Sum.inr j) = w (Sum.inr i) (Sum.inr j) := by
          simp [permWeight, permExt]
        have hsub : ‖vecE1 d - x i - (vecE1 d - x j)‖ = ‖x i - x j‖ := by
          rw [show vecE1 d - x i - (vecE1 d - x j) = -(x i - x j) by abel, norm_neg]
        rw [hij, hsub]
      · rfl
  rw [hw02, hw12, hnorm1, hnorm2, hint]; ring

private lemma sum_finite_weights {d m : ℕ} (hd : 3 ≤ d)
    {w : (Fin 4 ⊕ Fin m) → (Fin 4 ⊕ Fin m) → ℝ} (hw : IsCompletedWeighted d m w) :
    ((d : ℝ) - 2) *
      ((∑ i : Fin m, (w (Sum.inr i) (Sum.inl 0) + w (Sum.inr i) (Sum.inl 1) + w (Sum.inr i) (Sum.inl 2))) +
        (∑ i : Fin m, ∑ j : Fin m, if i < j then w (Sum.inr i) (Sum.inr j) else 0) +
        w (Sum.inl 0) (Sum.inl 1) + w (Sum.inl 0) (Sum.inl 2) + w (Sum.inl 1) (Sum.inl 2)) =
    (m : ℝ) * (d : ℝ) := by
  -- Use internal valence sum + labeled valence at `3` (`inf`) and `1`
  have hd2 : (d : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hint_sum : ∑ i : Fin m, (w (Sum.inr i) (Sum.inl 0) + w (Sum.inr i) (Sum.inl 1) +
      w (Sum.inr i) (Sum.inl 2) + w (Sum.inr i) (Sum.inl 3) +
      ∑ j : Fin m, w (Sum.inr i) (Sum.inr j)) = (m : ℝ) * (2 * (d : ℝ) / ((d : ℝ) - 2)) := by
    have heach : ∀ i : Fin m, w (Sum.inr i) (Sum.inl 0) + w (Sum.inr i) (Sum.inl 1) +
        w (Sum.inr i) (Sum.inl 2) + w (Sum.inr i) (Sum.inl 3) +
        ∑ j : Fin m, w (Sum.inr i) (Sum.inr j) = 2 * (d : ℝ) / ((d : ℝ) - 2) := by
      intro i
      have h := hw.2.2.1 i
      rw [Fintype.sum_sum_type, Fin.sum_univ_four] at h
      linarith
    rw [Finset.sum_congr rfl fun i _ => heach i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hsym_int : ∑ i : Fin m, ∑ j : Fin m, w (Sum.inr i) (Sum.inr j) =
      2 * ∑ i : Fin m, ∑ j : Fin m, if i < j then w (Sum.inr i) (Sum.inr j) else 0 := by
    have hsplit : ∀ i j : Fin m, w (Sum.inr i) (Sum.inr j) =
        (if i < j then w (Sum.inr i) (Sum.inr j) else 0) +
        (if j < i then w (Sum.inr i) (Sum.inr j) else 0) := by
      intro i j
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · simp [hlt, not_lt.mpr hlt.le]
      · simp [hw.2.1]
      · simp [hgt, not_lt.mpr hgt.le]
    have hsum1 : ∑ i : Fin m, ∑ j : Fin m, w (Sum.inr i) (Sum.inr j) =
        (∑ i : Fin m, ∑ j : Fin m, if i < j then w (Sum.inr i) (Sum.inr j) else 0) +
        (∑ i : Fin m, ∑ j : Fin m, if j < i then w (Sum.inr i) (Sum.inr j) else 0) := by
      trans (∑ i : Fin m, ∑ j : Fin m,
        ((if i < j then w (Sum.inr i) (Sum.inr j) else 0) +
         (if j < i then w (Sum.inr i) (Sum.inr j) else 0)))
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
      · simp only [Finset.sum_add_distrib]
    have hswap : ∑ i : Fin m, ∑ j : Fin m, (if j < i then w (Sum.inr i) (Sum.inr j) else 0) =
        ∑ i : Fin m, ∑ j : Fin m, (if i < j then w (Sum.inr i) (Sum.inr j) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [hw.1]
    linarith
  have hval3 : w (Sum.inl 3) (Sum.inl 0) + w (Sum.inl 3) (Sum.inl 1) +
      w (Sum.inl 3) (Sum.inl 2) + ∑ i : Fin m, w (Sum.inr i) (Sum.inl 3) = 0 := by
    have h := hw.2.2.2 3
    rw [Fintype.sum_sum_type, Fin.sum_univ_four, hw.2.1] at h
    have hs : ∑ i : Fin m, w (Sum.inl 3) (Sum.inr i) = ∑ i : Fin m, w (Sum.inr i) (Sum.inl 3) :=
      Finset.sum_congr rfl fun i _ => hw.1 _ _
    linarith
  have hval0 : w (Sum.inl 0) (Sum.inl 1) + w (Sum.inl 0) (Sum.inl 2) +
      w (Sum.inl 0) (Sum.inl 3) + ∑ i : Fin m, w (Sum.inr i) (Sum.inl 0) = 0 := by
    have h := hw.2.2.2 0
    rw [Fintype.sum_sum_type, Fin.sum_univ_four, hw.2.1] at h
    have hs : ∑ i : Fin m, w (Sum.inl 0) (Sum.inr i) = ∑ i : Fin m, w (Sum.inr i) (Sum.inl 0) :=
      Finset.sum_congr rfl fun i _ => hw.1 _ _
    linarith
  have hval1 : w (Sum.inl 1) (Sum.inl 0) + w (Sum.inl 1) (Sum.inl 2) +
      w (Sum.inl 1) (Sum.inl 3) + ∑ i : Fin m, w (Sum.inr i) (Sum.inl 1) = 0 := by
    have h := hw.2.2.2 1
    rw [Fintype.sum_sum_type, Fin.sum_univ_four, hw.2.1] at h
    have hs : ∑ i : Fin m, w (Sum.inl 1) (Sum.inr i) = ∑ i : Fin m, w (Sum.inr i) (Sum.inl 1) :=
      Finset.sum_congr rfl fun i _ => hw.1 _ _
    linarith
  have hval2 : w (Sum.inl 2) (Sum.inl 0) + w (Sum.inl 2) (Sum.inl 1) +
      w (Sum.inl 2) (Sum.inl 3) + ∑ i : Fin m, w (Sum.inr i) (Sum.inl 2) = 0 := by
    have h := hw.2.2.2 2
    rw [Fintype.sum_sum_type, Fin.sum_univ_four, hw.2.1] at h
    have hs : ∑ i : Fin m, w (Sum.inl 2) (Sum.inr i) = ∑ i : Fin m, w (Sum.inr i) (Sum.inl 2) :=
      Finset.sum_congr rfl fun i _ => hw.1 _ _
    linarith
  have h01s := hw.1 (Sum.inl 1) (Sum.inl 0)
  have h02s := hw.1 (Sum.inl 2) (Sum.inl 0)
  have h12s := hw.1 (Sum.inl 2) (Sum.inl 1)
  have h03s := hw.1 (Sum.inl 3) (Sum.inl 0)
  have h13s := hw.1 (Sum.inl 3) (Sum.inl 1)
  have h23s := hw.1 (Sum.inl 3) (Sum.inl 2)
  have hint_expand :
      (∑ i : Fin m, (w (Sum.inr i) (Sum.inl 0) + w (Sum.inr i) (Sum.inl 1) + w (Sum.inr i) (Sum.inl 2))) +
      (∑ i : Fin m, w (Sum.inr i) (Sum.inl 3)) +
      (∑ i : Fin m, ∑ j : Fin m, w (Sum.inr i) (Sum.inr j)) =
      (m : ℝ) * (2 * (d : ℝ) / ((d : ℝ) - 2)) := by
    rw [← hint_sum]
    simp only [Finset.sum_add_distrib]
  have hexp_sum :
      (∑ i : Fin m, (w (Sum.inr i) (Sum.inl 0) + w (Sum.inr i) (Sum.inl 1) + w (Sum.inr i) (Sum.inl 2))) =
      (∑ i : Fin m, w (Sum.inr i) (Sum.inl 0)) + (∑ i : Fin m, w (Sum.inr i) (Sum.inl 1)) +
      (∑ i : Fin m, w (Sum.inr i) (Sum.inl 2)) := by
    simp only [Finset.sum_add_distrib]
  have htotal :
      2 * ((∑ i : Fin m, (w (Sum.inr i) (Sum.inl 0) + w (Sum.inr i) (Sum.inl 1) + w (Sum.inr i) (Sum.inl 2))) +
        (∑ i : Fin m, ∑ j : Fin m, if i < j then w (Sum.inr i) (Sum.inr j) else 0) +
        w (Sum.inl 0) (Sum.inl 1) + w (Sum.inl 0) (Sum.inl 2) + w (Sum.inl 1) (Sum.inl 2)) =
      (m : ℝ) * (2 * (d : ℝ) / ((d : ℝ) - 2)) := by
    linarith
  have hdiv : ((d : ℝ) - 2) * ((m : ℝ) * (2 * (d : ℝ) / ((d : ℝ) - 2))) = 2 * ((m : ℝ) * (d : ℝ)) := by
    field_simp [hd2]
  nlinarith

private lemma norm_vecEmb {d : ℕ} (hd : 3 ≤ d) (z : ℂ) : ‖vecEmb d z‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq, Complex.norm_def]
  congr 1
  have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by intro h; simp [Fin.ext_iff] at h
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, by omega⟩)]
  have h1m : (⟨1, by omega⟩ : Fin d) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
    Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ h1m]
  have hrest : ∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, ‖vecEmb d z i‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi1 : i.val ≠ 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
    have hi0 : i.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
    simp [vecEmb, hi0, hi1]
  rw [hrest, add_zero]
  simp [vecEmb, Complex.normSq_apply]; ring

private lemma completedGraphFn_swap12 {d m : ℕ} (hd : 3 ≤ d)
    {w : (Fin 4 ⊕ Fin m) → (Fin 4 ⊕ Fin m) → ℝ} (hw : IsCompletedWeighted d m w)
    {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    completedGraphFn d m w z =
      completedGraphFn d m (permWeight (Equiv.swap 1 2) w) (mobiusPhi (Equiv.swap 1 2) z) := by
  rw [mobiusPhi_swap12]
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hvec_z_norm : ‖vecEmb d z‖ = ‖z‖ := norm_vecEmb hd z
  have hvec_z_sub_norm : ‖vecEmb d z - vecE1 d‖ = ‖z - 1‖ := by
    have h : vecEmb d z - vecE1 d = vecEmb d (z - 1) := by
      ext i; simp only [vecEmb, vecE1, PiLp.sub_apply, WithLp.ofLp_toLp]
      split_ifs with h0 h1 <;> simp_all
    rw [h, norm_vecEmb hd (z - 1)]
  have hvec_inv_norm : ‖vecEmb d z⁻¹‖ = ‖z‖⁻¹ := by
    rw [norm_vecEmb hd z⁻¹, norm_inv]
  have hvec_inv_sub : ‖vecEmb d z⁻¹ - vecE1 d‖ = ‖z - 1‖ / ‖z‖ := by
    have h : vecEmb d z⁻¹ - vecE1 d = vecEmb d (z⁻¹ - 1) := by
      ext i; simp only [vecEmb, vecE1, PiLp.sub_apply, WithLp.ofLp_toLp]
      split_ifs with h0 h1 <;> simp_all
    rw [h, norm_vecEmb hd (z⁻¹ - 1), show z⁻¹ - 1 = -(z - 1) / z by field_simp [hz0]; ring, norm_div, norm_neg]
  let T := simZLinear d hd z
  let Tinv := simZLinear d hd z⁻¹
  have hT_inv : ∀ x, T (Tinv x) = x := by
    intro x
    have hz2 : z.re ^ 2 + z.im ^ 2 ≠ 0 := by
      have hpos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
      rw [Complex.normSq_apply] at hpos; linarith
    ext i
    dsimp only [T, Tinv]
    rw [simZLinear_apply]
    by_cases h0 : i.val = 0
    · simp only [h0, ite_true]
      rw [simZLinear_apply, simZLinear_apply]
      simp only [ite_true, ite_false, show (1 : ℕ) ≠ 0 by omega, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hi0]; field_simp [hz2]; ring
    · by_cases h1 : i.val = 1
      · simp only [h0, h1, ite_false, ite_true]
        rw [simZLinear_apply, simZLinear_apply]
        simp only [ite_true, ite_false, show (1 : ℕ) ≠ 0 by omega, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
        have hi1 : i = ⟨1, by omega⟩ := Fin.ext h1
        rw [hi1]; field_simp [hz2]; ring
      · simp only [h0, h1, ite_false]
        rw [simZLinear_apply]
        simp only [h0, h1, ite_false, norm_inv]
        field_simp [hzpos.ne']
  have hcov := integral_pi_change_of_vars (E := EuclideanSpace ℝ (Fin d)) (F := ℝ) (m := m)
    (s₀ := Set.univ) MeasurableSet.univ (by simp)
    (f := T) (f' := fun _ => T)
    (fun x _ => T.hasFDerivAt)
    (fun x₁ _ x₂ _ h => by
      have h0 : ‖T (x₁ - x₂)‖ = 0 := by rw [map_sub, h, sub_self, norm_zero]
      rw [simZLinear_norm hd z] at h0
      have : ‖x₁ - x₂‖ = 0 := (mul_eq_zero.mp h0).resolve_left hzpos.ne'
      exact sub_eq_zero.mp (norm_eq_zero.mp this))
    (by ext y; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]; exact ⟨Tinv y, hT_inv y⟩)
    (completedIntIntegrand d m w z)
  have hscale_rpow : ∀ (a : ℝ) (v : EuclideanSpace ℝ (Fin d)),
      ‖T v‖ ^ a = ‖z‖ ^ a * ‖v‖ ^ a := fun a v => by
    rw [simZLinear_norm hd z v, Real.mul_rpow hzpos.le (norm_nonneg v)]
  have hIntEq :
      ∫ y : Fin m → EuclideanSpace ℝ (Fin d), completedIntIntegrand d m w z y =
        ‖z‖ ^ ((m : ℝ) * (d : ℝ) - ((d : ℝ) - 2) *
          ((∑ i : Fin m, (w (Sum.inr i) (Sum.inl 0) + w (Sum.inr i) (Sum.inl 1) + w (Sum.inr i) (Sum.inl 2))) +
           (∑ i : Fin m, ∑ j : Fin m, if i < j then w (Sum.inr i) (Sum.inr j) else 0))) *
        ∫ x : Fin m → EuclideanSpace ℝ (Fin d),
          completedIntIntegrand d m (permWeight (Equiv.swap 1 2) w) z⁻¹ x := by
    rw [hcov, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hdet : ∏ _i : Fin m, |T.det| = ‖z‖ ^ ((m : ℝ) * (d : ℝ)) := by
      have hTdet : |T.det| = ‖z‖ ^ d := simZLinear_abs_det hd hz0
      simp only [hTdet, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← pow_mul, ← Real.rpow_natCast]; push_cast; rw [mul_comm]
    dsimp only
    rw [hdet, smul_eq_mul]
    unfold completedIntIntegrand
    have hA : ∏ i : Fin m,
          ‖T (x i)‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 0))) *
          ‖T (x i) - vecE1 d‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 1))) *
          ‖T (x i) - vecEmb d z‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 2))) =
        ‖z‖ ^ (-(((d : ℝ) - 2) * ∑ i : Fin m,
          (w (Sum.inr i) (Sum.inl 0) + w (Sum.inr i) (Sum.inl 1) + w (Sum.inr i) (Sum.inl 2)))) *
        ∏ i : Fin m,
          ‖x i‖ ^ (-(((d : ℝ) - 2) * permWeight (Equiv.swap 1 2) w (Sum.inr i) (Sum.inl 0))) *
          ‖x i - vecE1 d‖ ^ (-(((d : ℝ) - 2) * permWeight (Equiv.swap 1 2) w (Sum.inr i) (Sum.inl 1))) *
          ‖x i - vecEmb d z⁻¹‖ ^ (-(((d : ℝ) - 2) * permWeight (Equiv.swap 1 2) w (Sum.inr i) (Sum.inl 2))) := by
      have hterm : ∀ i : Fin m,
          ‖T (x i)‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 0))) *
          ‖T (x i) - vecE1 d‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 1))) *
          ‖T (x i) - vecEmb d z‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 2))) =
          ‖z‖ ^ (-(((d : ℝ) - 2) *
            (w (Sum.inr i) (Sum.inl 0) + w (Sum.inr i) (Sum.inl 1) + w (Sum.inr i) (Sum.inl 2)))) *
          (‖x i‖ ^ (-(((d : ℝ) - 2) * permWeight (Equiv.swap 1 2) w (Sum.inr i) (Sum.inl 0))) *
           ‖x i - vecE1 d‖ ^ (-(((d : ℝ) - 2) * permWeight (Equiv.swap 1 2) w (Sum.inr i) (Sum.inl 1))) *
           ‖x i - vecEmb d z⁻¹‖ ^ (-(((d : ℝ) - 2) * permWeight (Equiv.swap 1 2) w (Sum.inr i) (Sum.inl 2)))) := by
        intro i
        have h1 : T (x i) - vecE1 d = T (x i - vecEmb d z⁻¹) := by
          rw [map_sub, simZLinear_vecEmb_inv hd hz0]
        have h2 : T (x i) - vecEmb d z = T (x i - vecE1 d) := by
          rw [map_sub, simZLinear_vecE1 hd z]
        have hs0 : (Equiv.swap (1 : Fin 4) 2).symm 0 = 0 := by decide
        have hs1 : (Equiv.swap (1 : Fin 4) 2).symm 1 = 2 := by decide
        have hs2 : (Equiv.swap (1 : Fin 4) 2).symm 2 = 1 := by decide
        have hp0 : permWeight (Equiv.swap 1 2) w (Sum.inr i) (Sum.inl 0) = w (Sum.inr i) (Sum.inl 0) := by
          change w (Sum.inr i) (Sum.inl ((Equiv.swap (1 : Fin 4) 2).symm 0)) = _; rw [hs0]
        have hp1 : permWeight (Equiv.swap 1 2) w (Sum.inr i) (Sum.inl 1) = w (Sum.inr i) (Sum.inl 2) := by
          change w (Sum.inr i) (Sum.inl ((Equiv.swap (1 : Fin 4) 2).symm 1)) = _; rw [hs1]
        have hp2 : permWeight (Equiv.swap 1 2) w (Sum.inr i) (Sum.inl 2) = w (Sum.inr i) (Sum.inl 1) := by
          change w (Sum.inr i) (Sum.inl ((Equiv.swap (1 : Fin 4) 2).symm 2)) = _; rw [hs2]
        rw [h1, h2, hp0, hp1, hp2, hscale_rpow, hscale_rpow, hscale_rpow]
        have hpow : ‖z‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 0))) *
            ‖z‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 1))) *
            ‖z‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 2))) =
            ‖z‖ ^ (-(((d : ℝ) - 2) *
              (w (Sum.inr i) (Sum.inl 0) + w (Sum.inr i) (Sum.inl 1) + w (Sum.inr i) (Sum.inl 2)))) := by
          rw [← Real.rpow_add hzpos, ← Real.rpow_add hzpos]; congr 1; ring
        calc _ = (‖z‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 0))) *
                  ‖z‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 1))) *
                  ‖z‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 2)))) *
                 (‖x i‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 0))) *
                  ‖x i - vecE1 d‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 2))) *
                  ‖x i - vecEmb d z⁻¹‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 1)))) := by ring
          _ = _ := by rw [hpow]
      rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_mul_distrib,
        ← Real.rpow_sum_of_pos hzpos]
      congr 1; congr 1; rw [Finset.mul_sum, Finset.sum_neg_distrib]
    have hB : ∏ i : Fin m, ∏ j : Fin m,
          (if i < j then ‖T (x i) - T (x j)‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inr j))) else 1) =
        ‖z‖ ^ (-(((d : ℝ) - 2) * ∑ i : Fin m, ∑ j : Fin m, if i < j then w (Sum.inr i) (Sum.inr j) else 0)) *
        ∏ i : Fin m, ∏ j : Fin m,
          (if i < j then ‖x i - x j‖ ^ (-(((d : ℝ) - 2) * permWeight (Equiv.swap 1 2) w (Sum.inr i) (Sum.inr j))) else 1) := by
      have hterm : ∀ i j : Fin m,
          (if i < j then ‖T (x i) - T (x j)‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inr j))) else 1) =
          ‖z‖ ^ (-(((d : ℝ) - 2) * (if i < j then w (Sum.inr i) (Sum.inr j) else 0))) *
          (if i < j then ‖x i - x j‖ ^ (-(((d : ℝ) - 2) * permWeight (Equiv.swap 1 2) w (Sum.inr i) (Sum.inr j))) else 1) := by
        intro i j
        split_ifs
        · have hij : permWeight (Equiv.swap 1 2) w (Sum.inr i) (Sum.inr j) = w (Sum.inr i) (Sum.inr j) := by
            simp [permWeight, permExt]
          rw [hij, ← map_sub, hscale_rpow]
        · simp
      simp_rw [hterm, Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hzpos]
      congr 1; congr 1
      simp only [Finset.mul_sum, Finset.sum_neg_distrib]
    rw [hA, hB]
    have hcomb : ‖z‖ ^ ((m : ℝ) * (d : ℝ)) *
        (‖z‖ ^ (-(((d : ℝ) - 2) * ∑ i : Fin m,
          (w (Sum.inr i) (Sum.inl 0) + w (Sum.inr i) (Sum.inl 1) + w (Sum.inr i) (Sum.inl 2)))) *
         ‖z‖ ^ (-(((d : ℝ) - 2) * ∑ i : Fin m, ∑ j : Fin m, if i < j then w (Sum.inr i) (Sum.inr j) else 0))) =
        ‖z‖ ^ ((m : ℝ) * (d : ℝ) - ((d : ℝ) - 2) *
          ((∑ i : Fin m, (w (Sum.inr i) (Sum.inl 0) + w (Sum.inr i) (Sum.inl 1) + w (Sum.inr i) (Sum.inl 2))) +
           (∑ i : Fin m, ∑ j : Fin m, if i < j then w (Sum.inr i) (Sum.inr j) else 0))) := by
      rw [← Real.rpow_add hzpos, ← Real.rpow_add hzpos]; congr 1; ring
    calc _ = (‖z‖ ^ ((m : ℝ) * (d : ℝ)) *
              (‖z‖ ^ (-(((d : ℝ) - 2) * ∑ i : Fin m,
                (w (Sum.inr i) (Sum.inl 0) + w (Sum.inr i) (Sum.inl 1) + w (Sum.inr i) (Sum.inl 2)))) *
               ‖z‖ ^ (-(((d : ℝ) - 2) * ∑ i : Fin m, ∑ j : Fin m, if i < j then w (Sum.inr i) (Sum.inr j) else 0)))) *
             ((∏ i : Fin m,
                ‖x i‖ ^ (-(((d : ℝ) - 2) * permWeight (Equiv.swap 1 2) w (Sum.inr i) (Sum.inl 0))) *
                ‖x i - vecE1 d‖ ^ (-(((d : ℝ) - 2) * permWeight (Equiv.swap 1 2) w (Sum.inr i) (Sum.inl 1))) *
                ‖x i - vecEmb d z⁻¹‖ ^ (-(((d : ℝ) - 2) * permWeight (Equiv.swap 1 2) w (Sum.inr i) (Sum.inl 2)))) *
              (∏ i : Fin m, ∏ j : Fin m,
                if i < j then ‖x i - x j‖ ^ (-(((d : ℝ) - 2) * permWeight (Equiv.swap 1 2) w (Sum.inr i) (Sum.inr j))) else 1)) := by ring
      _ = _ := by rw [hcomb]
  unfold completedGraphFn
  rw [hIntEq, hvec_z_norm, hvec_z_sub_norm, hvec_inv_norm, hvec_inv_sub]
  have hw02p : permWeight (Equiv.swap 1 2) w (Sum.inl 0) (Sum.inl 2) = w (Sum.inl 0) (Sum.inl 1) := by
    have h0 : (Equiv.swap (1 : Fin 4) 2).symm 0 = 0 := by decide
    have h2 : (Equiv.swap (1 : Fin 4) 2).symm 2 = 1 := by decide
    change w (Sum.inl ((Equiv.swap (1 : Fin 4) 2).symm 0)) (Sum.inl ((Equiv.swap (1 : Fin 4) 2).symm 2)) = _
    rw [h0, h2]
  have hw12p : permWeight (Equiv.swap 1 2) w (Sum.inl 1) (Sum.inl 2) = w (Sum.inl 2) (Sum.inl 1) := by
    have h1 : (Equiv.swap (1 : Fin 4) 2).symm 1 = 2 := by decide
    have h2 : (Equiv.swap (1 : Fin 4) 2).symm 2 = 1 := by decide
    change w (Sum.inl ((Equiv.swap (1 : Fin 4) 2).symm 1)) (Sum.inl ((Equiv.swap (1 : Fin 4) 2).symm 2)) = _
    rw [h1, h2]
  rw [hw02p, hw12p, hw.1 (Sum.inl 2) (Sum.inl 1)]
  have hdiv : (‖z - 1‖ / ‖z‖) ^ (-(((d : ℝ) - 2) * w (Sum.inl 1) (Sum.inl 2))) =
      ‖z - 1‖ ^ (-(((d : ℝ) - 2) * w (Sum.inl 1) (Sum.inl 2))) *
      ‖z‖ ^ (((d : ℝ) - 2) * w (Sum.inl 1) (Sum.inl 2)) := by
    rw [Real.div_rpow (norm_nonneg _) hzpos.le, div_eq_mul_inv, ← Real.rpow_neg hzpos.le, neg_neg]
  have hinv_p : (‖z‖⁻¹) ^ (-(((d : ℝ) - 2) * w (Sum.inl 0) (Sum.inl 1))) =
      ‖z‖ ^ (((d : ℝ) - 2) * w (Sum.inl 0) (Sum.inl 1)) := by
    rw [Real.inv_rpow hzpos.le, ← Real.rpow_neg hzpos.le, neg_neg]
  rw [hdiv, hinv_p]
  have hbal := sum_finite_weights hd hw
  have hz_eq :
      ‖z‖ ^ (-(((d : ℝ) - 2) * w (Sum.inl 0) (Sum.inl 2))) *
        ‖z‖ ^ ((m : ℝ) * (d : ℝ) - ((d : ℝ) - 2) *
          ((∑ i : Fin m, (w (Sum.inr i) (Sum.inl 0) + w (Sum.inr i) (Sum.inl 1) + w (Sum.inr i) (Sum.inl 2))) +
           (∑ i : Fin m, ∑ j : Fin m, if i < j then w (Sum.inr i) (Sum.inr j) else 0))) =
      ‖z‖ ^ (((d : ℝ) - 2) * w (Sum.inl 0) (Sum.inl 1)) *
        ‖z‖ ^ (((d : ℝ) - 2) * w (Sum.inl 1) (Sum.inl 2)) := by
    rw [← Real.rpow_add hzpos, ← Real.rpow_add hzpos]
    congr 1; linarith
  calc _ = (‖z‖ ^ (-(((d : ℝ) - 2) * w (Sum.inl 0) (Sum.inl 2))) *
            ‖z‖ ^ ((m : ℝ) * (d : ℝ) - ((d : ℝ) - 2) *
              ((∑ i : Fin m, (w (Sum.inr i) (Sum.inl 0) + w (Sum.inr i) (Sum.inl 1) + w (Sum.inr i) (Sum.inl 2))) +
               (∑ i : Fin m, ∑ j : Fin m, if i < j then w (Sum.inr i) (Sum.inr j) else 0)))) *
           (‖z - 1‖ ^ (-(((d : ℝ) - 2) * w (Sum.inl 1) (Sum.inl 2))) *
            (1 / Real.pi ^ ((d : ℝ) / 2)) ^ m *
            ∫ x : Fin m → EuclideanSpace ℝ (Fin d),
              completedIntIntegrand d m (permWeight (Equiv.swap 1 2) w) z⁻¹ x) := by ring
    _ = _ := by rw [hz_eq]; ring

private lemma completedGraphFn_swap03 {d m : ℕ} (hd : 3 ≤ d)
    {w : (Fin 4 ⊕ Fin m) → (Fin 4 ⊕ Fin m) → ℝ} (hw : IsCompletedWeighted d m w)
    {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    completedGraphFn d m w z =
      completedGraphFn d m (permWeight (Equiv.swap 0 3) w) (mobiusPhi (Equiv.swap 0 3) z) := by
  rw [mobiusPhi_swap03]
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hvec_z_norm : ‖vecEmb d z‖ = ‖z‖ := by
    rw [EuclideanSpace.norm_eq, Complex.norm_def]
    congr 1
    have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by intro h; simp [Fin.ext_iff] at h
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, by omega⟩)]
    have h1m : (⟨1, by omega⟩ : Fin d) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
      Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ h1m]
    have hrest : ∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, ‖vecEmb d z i‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi1 : i.val ≠ 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have hi0 : i.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
      simp [vecEmb, hi0, hi1]
    rw [hrest, add_zero]; simp [vecEmb, Complex.normSq_apply]; ring
  have hvec_z_ne : vecEmb d z ≠ 0 := fun h => hzpos.ne' (by rw [← hvec_z_norm, h, norm_zero])
  have he1_norm : ‖vecE1 d‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin d, ‖vecE1 d i‖ ^ 2 = 1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, by omega⟩)]
      have h0 : ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, ‖vecE1 d i‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
          simp [vecE1, this]
      rw [h0, add_zero]; simp [vecE1]
    rw [hsum, Real.sqrt_one]
  have he1_ne : vecE1 d ≠ 0 := fun h => by rw [h, norm_zero] at he1_norm; norm_num at he1_norm
  have hinv_e1 : invVec d (vecE1 d) = vecE1 d := by simp [invVec, he1_norm]
  have hinv_z : reflectCoord1 d (invVec d (vecEmb d z)) = vecEmb d z⁻¹ := by
    ext i
    rw [reflectCoord1_apply]
    simp only [invVec, PiLp.smul_apply, smul_eq_mul]
    rw [hvec_z_norm]
    simp only [vecEmb, WithLp.ofLp_toLp, Complex.inv_re, Complex.inv_im, Complex.sq_norm]
    by_cases h0 : i.val = 0
    · simp only [h0, ite_true, show (0 : ℕ) ≠ 1 by omega, ite_false]
      rw [div_eq_inv_mul]
    · by_cases h1 : i.val = 1
      · simp only [h0, h1, ite_false, ite_true, show (1 : ℕ) ≠ 0 by omega]
        rw [neg_div, div_eq_inv_mul]
      · simp [h0, h1]
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x => reflectCoord1 d (invVec d x)
  let s₀ : Set (EuclideanSpace ℝ (Fin d)) := { x | x ≠ 0 }
  have hs₀_meas : MeasurableSet s₀ := (measurableSet_singleton 0).compl
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  haveI : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨0, vecE1 d, fun h => by
      have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin d) => v ⟨0, by omega⟩) h
      simp [vecE1] at hc⟩⟩
  have hs₀_null : volume s₀ᶜ = 0 := by
    have : s₀ᶜ = ({0} : Set (EuclideanSpace ℝ (Fin d))) := by ext x; simp [s₀]
    rw [this]; exact measure_singleton 0
  have hφ_invol : ∀ x ∈ s₀, φ (φ x) = x := by
    intro x hx
    dsimp only [φ]
    have hr_smul : invVec d (reflectCoord1 d (invVec d x)) = reflectCoord1 d (invVec d (invVec d x)) := by
      have hcomm : ∀ y : EuclideanSpace ℝ (Fin d), invVec d (reflectCoord1 d y) = reflectCoord1 d (invVec d y) := by
        intro y; unfold invVec; rw [reflectCoord1_norm, map_smul]
      exact hcomm (invVec d x)
    rw [hr_smul, reflectCoord1_invol, invVec_invol hx]
  have hφ_img : φ '' s₀ = s₀ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      intro h
      dsimp only [φ] at h
      have := reflectCoord1_norm (invVec d x)
      rw [h, norm_zero, invVec_norm hx] at this
      exact (inv_pos.mpr (norm_pos_iff.mpr hx)).ne' this.symm
    · intro hy
      have hφy : φ y ∈ s₀ := by
        intro h
        dsimp only [φ] at h
        have := reflectCoord1_norm (invVec d y)
        rw [h, norm_zero, invVec_norm hy] at this
        exact (inv_pos.mpr (norm_pos_iff.mpr hy)).ne' this.symm
      exact ⟨φ y, hφy, hφ_invol y hy⟩
  have hφ_inj : Set.InjOn φ s₀ := fun x₁ hx₁ x₂ hx₂ heq => by
    have := congr_arg φ heq
    rw [hφ_invol x₁ hx₁, hφ_invol x₂ hx₂] at this
    exact this
  let φ' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun x => (reflectCoord1 d).comp
      ((‖x‖ ^ 2)⁻¹ • (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
        ((2 / ‖x‖ ^ 2) • (innerSL ℝ x).smulRight x)))
  have hφ_deriv : ∀ x ∈ s₀, HasFDerivAt φ (φ' x) x := fun x hx =>
    (reflectCoord1 d).hasFDerivAt.comp x (hasFDerivAt_invVec hx)
  have hφ_det : ∀ x ∈ s₀, |(φ' x).det| = ‖x‖ ^ (-(2 * (d : ℝ))) := by
    intro x hx
    have hmul : (φ' x).det = (reflectCoord1 d).det *
        ((‖x‖ ^ 2)⁻¹ • (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
          ((2 / ‖x‖ ^ 2) • (innerSL ℝ x).smulRight x))).det := by
      change LinearMap.det ((reflectCoord1 d).toLinearMap.comp _) = _
      rw [LinearMap.det_comp]
    rw [hmul, abs_mul, reflectCoord1_abs_det, one_mul, abs_det_invVec_fderiv hx]
  have hcov := integral_pi_change_of_vars (E := EuclideanSpace ℝ (Fin d)) (F := ℝ) (m := m)
    hs₀_meas hs₀_null hφ_deriv hφ_inj hφ_img
    (completedIntIntegrand d m (permWeight (Equiv.swap 0 3) w) z⁻¹)
  have hzero_ae : ∀ᵐ (x : Fin m → EuclideanSpace ℝ (Fin d)) ∂volume, ∀ i : Fin m, x i ≠ 0 := by
    rw [ae_all_iff]
    intro i
    rw [ae_iff]
    have hset : { x : Fin m → EuclideanSpace ℝ (Fin d) | ¬ x i ≠ 0 } =
        (fun x : Fin m → EuclideanSpace ℝ (Fin d) => x i) ⁻¹' ({0} : Set (EuclideanSpace ℝ (Fin d))) := by
      ext x; simp
    rw [hset]
    exact measure_pi_eval_preimage_eq_zero (measure_singleton 0) i
  have hint_eq :
      ∫ y : Fin m → EuclideanSpace ℝ (Fin d),
          completedIntIntegrand d m (permWeight (Equiv.swap 0 3) w) z⁻¹ y =
        ‖z‖ ^ (((d : ℝ) - 2) * ∑ i : Fin m, w (Sum.inr i) (Sum.inl 2)) *
        ∫ x : Fin m → EuclideanSpace ℝ (Fin d), completedIntIntegrand d m w z x := by
    rw [hcov, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hzero_ae] with x hx
    have hdet_prod : (∏ i : Fin m, |(φ' (x i)).det|) =
        ∏ i : Fin m, ‖x i‖ ^ (-(2 * (d : ℝ))) :=
      Finset.prod_congr rfl fun i _ => hφ_det (x i) (hx i)
    rw [hdet_prod, smul_eq_mul]
    unfold completedIntIntegrand
    have hxi_pos : ∀ i : Fin m, 0 < ‖x i‖ := fun i => norm_pos_iff.mpr (hx i)
    have hpart1 : ∏ i : Fin m,
          ‖φ (x i)‖ ^ (-(((d : ℝ) - 2) * permWeight (Equiv.swap 0 3) w (Sum.inr i) (Sum.inl 0))) *
          ‖φ (x i) - vecE1 d‖ ^ (-(((d : ℝ) - 2) * permWeight (Equiv.swap 0 3) w (Sum.inr i) (Sum.inl 1))) *
          ‖φ (x i) - vecEmb d z⁻¹‖ ^ (-(((d : ℝ) - 2) * permWeight (Equiv.swap 0 3) w (Sum.inr i) (Sum.inl 2))) =
        ‖z‖ ^ (((d : ℝ) - 2) * ∑ i : Fin m, w (Sum.inr i) (Sum.inl 2)) *
        (∏ i : Fin m, ‖x i‖ ^ (((d : ℝ) - 2) *
          (w (Sum.inr i) (Sum.inl 3) + w (Sum.inr i) (Sum.inl 1) + w (Sum.inr i) (Sum.inl 2)))) *
        (∏ i : Fin m,
          ‖x i - vecE1 d‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 1))) *
          ‖x i - vecEmb d z‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 2)))) := by
      have hterm : ∀ i : Fin m,
          ‖φ (x i)‖ ^ (-(((d : ℝ) - 2) * permWeight (Equiv.swap 0 3) w (Sum.inr i) (Sum.inl 0))) *
          ‖φ (x i) - vecE1 d‖ ^ (-(((d : ℝ) - 2) * permWeight (Equiv.swap 0 3) w (Sum.inr i) (Sum.inl 1))) *
          ‖φ (x i) - vecEmb d z⁻¹‖ ^ (-(((d : ℝ) - 2) * permWeight (Equiv.swap 0 3) w (Sum.inr i) (Sum.inl 2))) =
          (‖z‖ ^ (((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 2)) *
           ‖x i‖ ^ (((d : ℝ) - 2) *
             (w (Sum.inr i) (Sum.inl 3) + w (Sum.inr i) (Sum.inl 1) + w (Sum.inr i) (Sum.inl 2)))) *
          (‖x i - vecE1 d‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 1))) *
           ‖x i - vecEmb d z‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 2)))) := by
        intro i
        have hs0 : (Equiv.swap (0 : Fin 4) 3).symm 0 = 3 := by decide
        have hs1 : (Equiv.swap (0 : Fin 4) 3).symm 1 = 1 := by decide
        have hs2 : (Equiv.swap (0 : Fin 4) 3).symm 2 = 2 := by decide
        have hp0 : permWeight (Equiv.swap 0 3) w (Sum.inr i) (Sum.inl 0) = w (Sum.inr i) (Sum.inl 3) := by
          change w (Sum.inr i) (Sum.inl ((Equiv.swap (0 : Fin 4) 3).symm 0)) = _; rw [hs0]
        have hp1 : permWeight (Equiv.swap 0 3) w (Sum.inr i) (Sum.inl 1) = w (Sum.inr i) (Sum.inl 1) := by
          change w (Sum.inr i) (Sum.inl ((Equiv.swap (0 : Fin 4) 3).symm 1)) = _; rw [hs1]
        have hp2 : permWeight (Equiv.swap 0 3) w (Sum.inr i) (Sum.inl 2) = w (Sum.inr i) (Sum.inl 2) := by
          change w (Sum.inr i) (Sum.inl ((Equiv.swap (0 : Fin 4) 3).symm 2)) = _; rw [hs2]
        have hn0 : ‖φ (x i)‖ = ‖x i‖⁻¹ := by rw [reflectCoord1_norm, invVec_norm (hx i)]
        have hn1 : ‖φ (x i) - vecE1 d‖ = ‖x i - vecE1 d‖ / ‖x i‖ := by
          have : φ (x i) - vecE1 d = reflectCoord1 d (invVec d (x i) - invVec d (vecE1 d)) := by
            rw [map_sub, hinv_e1, reflectCoord1_vecE1]
          rw [this, reflectCoord1_norm, invVec_sub_norm (hx i) he1_ne, he1_norm, mul_one]
        have hn2 : ‖φ (x i) - vecEmb d z⁻¹‖ = ‖x i - vecEmb d z‖ / (‖x i‖ * ‖z‖) := by
          have : φ (x i) - vecEmb d z⁻¹ = reflectCoord1 d (invVec d (x i) - invVec d (vecEmb d z)) := by
            rw [map_sub, hinv_z]
          rw [this, reflectCoord1_norm, invVec_sub_norm (hx i) hvec_z_ne, hvec_z_norm]
        rw [hp0, hp1, hp2, hn0, hn1, hn2]
        rw [Real.inv_rpow (hxi_pos i).le, ← Real.rpow_neg (hxi_pos i).le, neg_neg,
          Real.div_rpow (norm_nonneg _) (hxi_pos i).le, div_eq_mul_inv,
          ← Real.rpow_neg (hxi_pos i).le, neg_neg,
          Real.div_rpow (norm_nonneg _) (mul_pos (hxi_pos i) hzpos).le, div_eq_mul_inv,
          ← Real.rpow_neg (mul_pos (hxi_pos i) hzpos).le, neg_neg,
          Real.mul_rpow (hxi_pos i).le hzpos.le]
        have hxcomb : ‖x i‖ ^ (((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 3)) *
            ‖x i‖ ^ (((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 1)) *
            ‖x i‖ ^ (((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 2)) =
            ‖x i‖ ^ (((d : ℝ) - 2) *
              (w (Sum.inr i) (Sum.inl 3) + w (Sum.inr i) (Sum.inl 1) + w (Sum.inr i) (Sum.inl 2))) := by
          rw [← Real.rpow_add (hxi_pos i), ← Real.rpow_add (hxi_pos i)]; congr 1; ring
        calc _ = (‖z‖ ^ (((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 2)) *
                  (‖x i‖ ^ (((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 3)) *
                   ‖x i‖ ^ (((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 1)) *
                   ‖x i‖ ^ (((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 2)))) *
                 (‖x i - vecE1 d‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 1))) *
                  ‖x i - vecEmb d z‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 2)))) := by ring
          _ = _ := by rw [hxcomb]
      rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_mul_distrib,
        Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hzpos]
      congr 2; congr 1; rw [Finset.mul_sum]
    have hpart2 : ∏ i : Fin m, ∏ j : Fin m,
          (if i < j then ‖φ (x i) - φ (x j)‖ ^ (-(((d : ℝ) - 2) * permWeight (Equiv.swap 0 3) w (Sum.inr i) (Sum.inr j))) else 1) =
        (∏ i : Fin m, ‖x i‖ ^ (((d : ℝ) - 2) * ∑ j : Fin m, w (Sum.inr i) (Sum.inr j))) *
        (∏ i : Fin m, ∏ j : Fin m,
          if i < j then ‖x i - x j‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inr j))) else 1) := by
      have hterm : ∀ i j : Fin m,
          (if i < j then ‖φ (x i) - φ (x j)‖ ^ (-(((d : ℝ) - 2) * permWeight (Equiv.swap 0 3) w (Sum.inr i) (Sum.inr j))) else 1) =
          (if i < j then ‖x i‖ ^ (((d : ℝ) - 2) * w (Sum.inr i) (Sum.inr j)) *
            ‖x j‖ ^ (((d : ℝ) - 2) * w (Sum.inr i) (Sum.inr j)) else 1) *
          (if i < j then ‖x i - x j‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inr j))) else 1) := by
        intro i j
        split_ifs
        · have hp : permWeight (Equiv.swap 0 3) w (Sum.inr i) (Sum.inr j) = w (Sum.inr i) (Sum.inr j) := by
            simp [permWeight, permExt]
          have hsub : ‖φ (x i) - φ (x j)‖ = ‖x i - x j‖ / (‖x i‖ * ‖x j‖) := by
            rw [← map_sub, reflectCoord1_norm, invVec_sub_norm (hx i) (hx j)]
          rw [hp, hsub, Real.div_rpow (norm_nonneg _) (mul_pos (hxi_pos i) (hxi_pos j)).le,
            div_eq_mul_inv, ← Real.rpow_neg (mul_pos (hxi_pos i) (hxi_pos j)).le, neg_neg,
            Real.mul_rpow (hxi_pos i).le (hxi_pos j).le]
          ring
        · simp
      simp_rw [hterm, Finset.prod_mul_distrib]
      congr 1
      have hsplit2 : ∏ i : Fin m, ∏ j : Fin m,
            (if i < j then ‖x i‖ ^ (((d : ℝ) - 2) * w (Sum.inr i) (Sum.inr j)) *
              ‖x j‖ ^ (((d : ℝ) - 2) * w (Sum.inr i) (Sum.inr j)) else 1) =
          (∏ i : Fin m, ∏ j : Fin m, if i < j then ‖x i‖ ^ (((d : ℝ) - 2) * w (Sum.inr i) (Sum.inr j)) else 1) *
          (∏ i : Fin m, ∏ j : Fin m, if i < j then ‖x j‖ ^ (((d : ℝ) - 2) * w (Sum.inr i) (Sum.inr j)) else 1) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => by split_ifs <;> ring
      rw [hsplit2]
      have hswap2 : ∏ i : Fin m, ∏ j : Fin m,
            (if i < j then ‖x j‖ ^ (((d : ℝ) - 2) * w (Sum.inr i) (Sum.inr j)) else 1) =
          ∏ i : Fin m, ∏ j : Fin m,
            (if j < i then ‖x i‖ ^ (((d : ℝ) - 2) * w (Sum.inr i) (Sum.inr j)) else 1) := by
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
        split_ifs <;> simp [hw.1]
      rw [hswap2, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_mul_distrib]
      have hcomb : ∀ j : Fin m,
          (if i < j then ‖x i‖ ^ (((d : ℝ) - 2) * w (Sum.inr i) (Sum.inr j)) else 1) *
          (if j < i then ‖x i‖ ^ (((d : ℝ) - 2) * w (Sum.inr i) (Sum.inr j)) else 1) =
          ‖x i‖ ^ (((d : ℝ) - 2) * w (Sum.inr i) (Sum.inr j)) := by
        intro j
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · simp [hlt, not_lt.mpr hlt.le]
        · simp [hw.2.1]
        · simp [hgt, not_lt.mpr hgt.le]
      rw [Finset.prod_congr rfl fun j _ => hcomb j, ← Real.rpow_sum_of_pos (hxi_pos i), Finset.mul_sum]
    rw [hpart1, hpart2]
    have hxi_cancel :
        (∏ i : Fin m, ‖x i‖ ^ (-(2 * (d : ℝ)))) *
        (∏ i : Fin m, ‖x i‖ ^ (((d : ℝ) - 2) *
          (w (Sum.inr i) (Sum.inl 3) + w (Sum.inr i) (Sum.inl 1) + w (Sum.inr i) (Sum.inl 2)))) *
        (∏ i : Fin m, ‖x i‖ ^ (((d : ℝ) - 2) * ∑ j : Fin m, w (Sum.inr i) (Sum.inr j))) =
        ∏ i : Fin m, ‖x i‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 0))) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Real.rpow_add (hxi_pos i), ← Real.rpow_add (hxi_pos i)]
      congr 1
      have hvi := hw.2.2.1 i
      rw [Fintype.sum_sum_type, Fin.sum_univ_four] at hvi
      have hd2 : (d : ℝ) - 2 ≠ 0 := by
        have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have hmul : ((d : ℝ) - 2) * (w (Sum.inr i) (Sum.inl 0) + w (Sum.inr i) (Sum.inl 1) +
          w (Sum.inr i) (Sum.inl 2) + w (Sum.inr i) (Sum.inl 3) +
          ∑ j : Fin m, w (Sum.inr i) (Sum.inr j)) = 2 * (d : ℝ) := by
        rw [hvi]; field_simp [hd2]
      linarith
    have hmerge : (∏ i : Fin m, ‖x i‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 0)))) *
        (∏ i : Fin m,
          ‖x i - vecE1 d‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 1))) *
          ‖x i - vecEmb d z‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 2)))) =
        ∏ i : Fin m,
          ‖x i‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 0))) *
          ‖x i - vecE1 d‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 1))) *
          ‖x i - vecEmb d z‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 2))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by ring
    calc _ = ‖z‖ ^ (((d : ℝ) - 2) * ∑ i : Fin m, w (Sum.inr i) (Sum.inl 2)) *
             (((∏ i : Fin m, ‖x i‖ ^ (-(2 * (d : ℝ)))) *
               (∏ i : Fin m, ‖x i‖ ^ (((d : ℝ) - 2) *
                 (w (Sum.inr i) (Sum.inl 3) + w (Sum.inr i) (Sum.inl 1) + w (Sum.inr i) (Sum.inl 2)))) *
               (∏ i : Fin m, ‖x i‖ ^ (((d : ℝ) - 2) * ∑ j : Fin m, w (Sum.inr i) (Sum.inr j)))) *
              (∏ i : Fin m,
                ‖x i - vecE1 d‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 1))) *
                ‖x i - vecEmb d z‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inl 2))))) *
             (∏ i : Fin m, ∏ j : Fin m,
               if i < j then ‖x i - x j‖ ^ (-(((d : ℝ) - 2) * w (Sum.inr i) (Sum.inr j))) else 1) := by ring
      _ = _ := by rw [hxi_cancel, hmerge]; ring
  unfold completedGraphFn
  rw [hint_eq]
  have hvec_z_sub_norm : ‖vecEmb d z - vecE1 d‖ = ‖z - 1‖ := by
    have h : vecEmb d z - vecE1 d = vecEmb d (z - 1) := by
      ext i; simp only [vecEmb, vecE1, PiLp.sub_apply, WithLp.ofLp_toLp]
      split_ifs with h0 h1 <;> simp_all
    rw [h, EuclideanSpace.norm_eq, Complex.norm_def]
    congr 1
    have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by intro h; simp [Fin.ext_iff] at h
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, by omega⟩)]
    have h1m : (⟨1, by omega⟩ : Fin d) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
      Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ h1m]
    have hrest : ∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, ‖vecEmb d (z - 1) i‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi1 : i.val ≠ 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have hi0 : i.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
      simp [vecEmb, hi0, hi1]
    rw [hrest, add_zero]; simp [vecEmb, Complex.normSq_apply]; ring
  have hvec_inv_norm : ‖vecEmb d z⁻¹‖ = ‖z‖⁻¹ := by
    rw [← hinv_z, reflectCoord1_norm, invVec_norm hvec_z_ne, hvec_z_norm]
  have hvec_inv_sub : ‖vecEmb d z⁻¹ - vecE1 d‖ = ‖z - 1‖ / ‖z‖ := by
    have h : vecEmb d z⁻¹ - vecE1 d = reflectCoord1 d (invVec d (vecEmb d z) - invVec d (vecE1 d)) := by
      rw [map_sub, hinv_z, hinv_e1, reflectCoord1_vecE1]
    rw [h, reflectCoord1_norm, invVec_sub_norm hvec_z_ne he1_ne, hvec_z_norm, he1_norm, mul_one,
      hvec_z_sub_norm]
  have hw02p : permWeight (Equiv.swap 0 3) w (Sum.inl 0) (Sum.inl 2) = w (Sum.inl 3) (Sum.inl 2) := by
    have h0 : (Equiv.swap (0 : Fin 4) 3).symm 0 = 3 := by decide
    have h2 : (Equiv.swap (0 : Fin 4) 3).symm 2 = 2 := by decide
    change w (Sum.inl ((Equiv.swap (0 : Fin 4) 3).symm 0)) (Sum.inl ((Equiv.swap (0 : Fin 4) 3).symm 2)) = _
    rw [h0, h2]
  have hw12p : permWeight (Equiv.swap 0 3) w (Sum.inl 1) (Sum.inl 2) = w (Sum.inl 1) (Sum.inl 2) := by
    have h1 : (Equiv.swap (0 : Fin 4) 3).symm 1 = 1 := by decide
    have h2 : (Equiv.swap (0 : Fin 4) 3).symm 2 = 2 := by decide
    change w (Sum.inl ((Equiv.swap (0 : Fin 4) 3).symm 1)) (Sum.inl ((Equiv.swap (0 : Fin 4) 3).symm 2)) = _
    rw [h1, h2]
  rw [hvec_z_norm, hvec_z_sub_norm, hvec_inv_norm, hvec_inv_sub, hw02p, hw12p]
  have hinv_z1 : (‖z‖⁻¹) ^ (-(((d : ℝ) - 2) * w (Sum.inl 3) (Sum.inl 2))) =
      ‖z‖ ^ (((d : ℝ) - 2) * w (Sum.inl 3) (Sum.inl 2)) := by
    rw [Real.inv_rpow hzpos.le, ← Real.rpow_neg hzpos.le, neg_neg]
  have hdiv_z1 : (‖z - 1‖ / ‖z‖) ^ (-(((d : ℝ) - 2) * w (Sum.inl 1) (Sum.inl 2))) =
      ‖z - 1‖ ^ (-(((d : ℝ) - 2) * w (Sum.inl 1) (Sum.inl 2))) *
      ‖z‖ ^ (((d : ℝ) - 2) * w (Sum.inl 1) (Sum.inl 2)) := by
    rw [Real.div_rpow (norm_nonneg _) hzpos.le, div_eq_mul_inv, ← Real.rpow_neg hzpos.le, neg_neg]
  rw [hinv_z1, hdiv_z1]
  have hval2 : w (Sum.inl 0) (Sum.inl 2) + w (Sum.inl 1) (Sum.inl 2) +
      w (Sum.inl 3) (Sum.inl 2) + ∑ i : Fin m, w (Sum.inr i) (Sum.inl 2) = 0 := by
    have h := hw.2.2.2 2
    rw [Fintype.sum_sum_type, Fin.sum_univ_four, hw.2.1] at h
    have hs : ∑ i : Fin m, w (Sum.inl 2) (Sum.inr i) = ∑ i : Fin m, w (Sum.inr i) (Sum.inl 2) :=
      Finset.sum_congr rfl fun i _ => hw.1 _ _
    rw [hw.1 (Sum.inl 2) (Sum.inl 0), hw.1 (Sum.inl 2) (Sum.inl 1), hw.1 (Sum.inl 2) (Sum.inl 3), hs] at h
    linarith
  have hz_cancel :
      ‖z‖ ^ (((d : ℝ) - 2) * w (Sum.inl 3) (Sum.inl 2)) *
        ‖z‖ ^ (((d : ℝ) - 2) * w (Sum.inl 1) (Sum.inl 2)) *
        ‖z‖ ^ (((d : ℝ) - 2) * ∑ i : Fin m, w (Sum.inr i) (Sum.inl 2)) =
      ‖z‖ ^ (-(((d : ℝ) - 2) * w (Sum.inl 0) (Sum.inl 2))) := by
    rw [← Real.rpow_add hzpos, ← Real.rpow_add hzpos]
    congr 1; linear_combination ((d : ℝ) - 2) * hval2
  calc _ = ‖z‖ ^ (-(((d : ℝ) - 2) * w (Sum.inl 0) (Sum.inl 2))) *
           (‖z - 1‖ ^ (-(((d : ℝ) - 2) * w (Sum.inl 1) (Sum.inl 2))) *
            (1 / Real.pi ^ ((d : ℝ) / 2)) ^ m *
            ∫ x : Fin m → EuclideanSpace ℝ (Fin d), completedIntIntegrand d m w z x) := by ring
    _ = _ := by rw [← hz_cancel]; ring

theorem prove_claim_12 : claim_12 := by
  intro d m hd w hw σ z hz0 hz1
  revert w hw z hz0 hz1
  refine perm_fin4_induction (fun σ =>
      ∀ (w : (Fin 4 ⊕ Fin m) → (Fin 4 ⊕ Fin m) → ℝ), IsCompletedWeighted d m w →
      ∀ (z : ℂ), z ≠ 0 → z ≠ 1 →
        completedGraphFn d m w z = completedGraphFn d m (permWeight σ w) (mobiusPhi σ z))
    ?_ ?_ ?_ ?_ σ
  · intro w _ z _ _
    rw [permWeight_one, mobiusPhi_one]
  · intro ρ ih w hw z hz0 hz1
    have hρz := mobiusPhi_ne_zero_one ρ hz0 hz1
    rw [ih w hw z hz0 hz1, permWeight_mul, mobiusPhi_gen_mul _ (Or.inl rfl) ρ hz0 hz1]
    exact completedGraphFn_swap01 hd (permWeight_isCompleted hw ρ) hρz.1 hρz.2
  · intro ρ ih w hw z hz0 hz1
    have hρz := mobiusPhi_ne_zero_one ρ hz0 hz1
    rw [ih w hw z hz0 hz1, permWeight_mul, mobiusPhi_gen_mul _ (Or.inr (Or.inl rfl)) ρ hz0 hz1]
    exact completedGraphFn_swap03 hd (permWeight_isCompleted hw ρ) hρz.1 hρz.2
  · intro ρ ih w hw z hz0 hz1
    have hρz := mobiusPhi_ne_zero_one ρ hz0 hz1
    rw [ih w hw z hz0 hz1, permWeight_mul, mobiusPhi_gen_mul _ (Or.inr (Or.inr rfl)) ρ hz0 hz1]
    exact completedGraphFn_swap12 hd (permWeight_isCompleted hw ρ) hρz.1 hρz.2



/-- Wirtinger derivative `d_z F(z) = (1/2) (d_x F - i d_y F) for `F : ℂ → ℂ`. -/
noncomputable def wirtingerDz (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (deriv (fun t : ℝ => F (z + (t : ℂ))) 0 -
    Complex.I * deriv (fun t : ℝ => F (z + (t : ℂ) * Complex.I)) 0)

/-- Wirtinger derivative `d_{z_bar} F(z) = (1/2) (d_x F + i d_y F) for `F : ℂ → ℂ`. -/
noncomputable def wirtingerDzBar (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (deriv (fun t : ℝ => F (z + (t : ℂ))) 0 +
    Complex.I * deriv (fun t : ℝ => F (z + (t : ℂ) * Complex.I)) 0)

/-- Edge endpoint map for `G_1` obtained from `G` by appending an edge to `vz` creating a new vertex `none`. -/
def appendEdgeEp {V : Type*} {m : ℕ} (vz : V) (ep : Fin m → V × V) :
    Fin (m + 1) → Option V × Option V :=
  Fin.snoc (fun e => (some (ep e).1, some (ep e).2)) (some vz, none)

/-- Proposition 3.22: Appending an edge to `z` satisfies the differential equation (3.29) in dimension `d >= 3`. -/
def claim_13 : Prop :=
  ∀ (d : ℕ), 3 ≤ d →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (v0 v1 vz : V),
    v0 ≠ v1 → v0 ≠ vz → v1 ≠ vz →
  ∀ (m : ℕ) (ep : Fin m → V × V), (∀ e, (ep e).1 ≠ (ep e).2) →
    (∀ z : ℂ, z ≠ 0 → z ≠ 1 → Integrable (uncompIntegrand d m v0 v1 vz ep z)) →
    (∀ z : ℂ, z ≠ 0 → z ≠ 1 →
      Integrable (uncompIntegrand d (m + 1) (some v0) (some v1) none (appendEdgeEp vz ep) z)) →
    ∀ z : ℂ, z.im ≠ 0 →
      let lam : ℝ := ((d : ℝ) - 2) / 2
      let fG : ℂ → ℂ := fun w => (uncompGraphFn d m v0 v1 vz ep w : ℂ)
      let fG1 : ℂ → ℂ := fun w =>
        (uncompGraphFn d (m + 1) (some v0) (some v1) none (appendEdgeEp vz ep) w : ℂ)
      (1 / (z - star z) ^ (lam : ℂ)) *
        wirtingerDz (wirtingerDzBar (fun w => (w - star w) ^ (lam : ℂ) * fG1 w)) z +
        ((lam : ℂ) * ((lam : ℂ) - 1) / (z - star z) ^ 2) * fG1 z =
        -(1 / (Real.Gamma lam : ℂ)) * fG z

/-- Word encoding the planar dual of the `n`-loop zig-zag graph `Z_n` (`n >= 3`, Eq. 1.5-1.6). -/
def zzWord (n : ℕ) : List (Fin 3) :=
  [2] ++ (List.range (n - 3)).map (fun k => if k % 2 = 0 then (0 : Fin 3) else 1) ++ [2]

/-- Corollary 4.8: The zig-zag conjecture (Eq. 1.3) holds for all `3 <= n <= 13` loops. -/
def claim_14 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 13 →
    (seqPeriod (zzWord n) : ℂ) =
      ((4 : ℝ) * ((Nat.factorial (2 * n - 2) : ℝ) /
        ((Nat.factorial n : ℝ) * (Nat.factorial (n - 1) : ℝ))) *
        (1 - (1 - (-1 : ℝ) ^ n) / (2 : ℝ) ^ (2 * n - 3)) : ℂ) *
      riemannZeta ((2 * n - 3 : ℕ) : ℂ)

/-- Lemma 5.3 (as printed): One-internal-vertex 2D graphical function expressed via straight ray/segment integrals. -/
def claim_15 : Prop :=
  ∀ (m n : ℕ), 2 ≤ n → 3 ≤ m + n →
  ∀ (a : Fin m → ℂ) (b : Fin n → ℂ),
    Function.Injective a → Function.Injective b →
    (∀ i, a i ≠ 0) → (∀ j, b j ≠ 0) →
    (∀ i j, (a i).re * (b j).im ≠ (a i).im * (b j).re) →
    (1 / (Real.pi : ℂ)) *
      ∫ x : ℂ, (∏ i : Fin m, (x - a i))⁻¹ * (∏ j : Fin n, (star x - star (b j)))⁻¹ =
    (∑ i : Fin m,
      (∏ k ∈ Finset.univ.erase i, (a i - a k)⁻¹) *
        ∫ t in Set.Ici (1 : ℝ),
          star (a i) * (∏ j : Fin n, (star ((t : ℂ) * star (a i)) - star (b j)))⁻¹) -
    (∑ j : Fin n,
      (∏ k ∈ Finset.univ.erase j, (star (b j) - star (b k))⁻¹) *
        ∫ t in (0 : ℝ)..1,
          b j * (∏ i : Fin m, ((t : ℂ) * b j - a i))⁻¹)

/-- Labeled vertex position in 2D (`0, 1, z, inf` plus `m` internal vertices). -/
noncomputable def pos2d (z : ℂ) {m : ℕ} (x : Fin m → ℂ) : Fin 4 ⊕ Fin m → ℂ
  | Sum.inl 0 => 0
  | Sum.inl 1 => 1
  | Sum.inl 2 => z
  | Sum.inl 3 => 0
  | Sum.inr i => x i

/-- Single directed 2D propagator (holomorphic if `isHol = true`, antiholomorphic if `false`, Fig. 16 & Fig. 18). -/
noncomputable def prop2d {m : ℕ} (z : ℂ) (x : Fin m → ℂ) (u v : Fin 4 ⊕ Fin m) (isHol : Bool) : ℂ :=
  if u = Sum.inl 3 then 1
  else if v = Sum.inl 3 then -1
  else if isHol then (pos2d z x u - pos2d z x v)⁻¹
  else (star (pos2d z x u) - star (pos2d z x v))⁻¹

/-- A 2D completed weighted graph on `Fin 4 ⊕ Fin m` (Definition 5.6). -/
def IsCompleted2d {m E : ℕ} (src dst : Fin E → Fin 4 ⊕ Fin m)
    (isHol : Fin E → Bool) (wt : Fin E → ℤ) : Prop :=
  (∀ e : Fin E, src e ≠ dst e) ∧
  (∀ i : Fin m,
    (∑ e : Fin E, if isHol e = true ∧ (src e = Sum.inr i ∨ dst e = Sum.inr i) then wt e else 0) = 2 ∧
    (∑ e : Fin E, if isHol e = false ∧ (src e = Sum.inr i ∨ dst e = Sum.inr i) then wt e else 0) = 2) ∧
  (∀ a : Fin 4,
    (∑ e : Fin E, if isHol e = true ∧ (src e = Sum.inl a ∨ dst e = Sum.inl a) then wt e else 0) = 0 ∧
    (∑ e : Fin E, if isHol e = false ∧ (src e = Sum.inl a ∨ dst e = Sum.inl a) then wt e else 0) = 0)

/-- Relabeling labeled vertices forward by `σ ∈ S_4`. -/
def permExtFwd {m : ℕ} (σ : Equiv.Perm (Fin 4)) : (Fin 4 ⊕ Fin m) → (Fin 4 ⊕ Fin m)
  | Sum.inl a => Sum.inl (σ a)
  | Sum.inr i => Sum.inr i

/-- 2D completed graphical function `f_Gamma^{(0)}(z) (Definition 5.6, Eq. 5.9). -/
noncomputable def completedGraphFn2d {m E : ℕ} (src dst : Fin E → Fin 4 ⊕ Fin m)
    (isHol : Fin E → Bool) (wt : Fin E → ℤ) (z : ℂ) : ℂ :=
  (1 / (Real.pi : ℂ)) ^ m *
    ∫ x : Fin m → ℂ, ∏ e : Fin E, (prop2d z x (src e) (dst e) (isHol e)) ^ (wt e)

/-- Theorem 5.7: Invariance of 2D completed graphical functions under `S_4` permutations and Mobius maps. -/
def claim_16 : Prop :=
  ∀ (m E : ℕ) (src dst : Fin E → Fin 4 ⊕ Fin m) (isHol : Fin E → Bool) (wt : Fin E → ℤ),
    IsCompleted2d src dst isHol wt →
    ∀ (σ : Equiv.Perm (Fin 4)) (z : ℂ), z ≠ 0 → z ≠ 1 →
      completedGraphFn2d src dst isHol wt z =
        completedGraphFn2d (fun e => permExtFwd σ (src e)) (fun e => permExtFwd σ (dst e))
          isHol wt (mobiusPhi σ z)

/-- Example 5.4 (first identity): explicit formula for the one-internal-vertex 2D graphical function `f_{G_1}`. -/
def claim_17 : Prop :=
  ∀ b₁ b₂ b₃ : ℂ, b₁ ≠ b₂ → b₂ ≠ b₃ → b₃ ≠ b₁ →
    (1 / (Real.pi : ℂ)) *
      ∫ x : ℂ, ((star x - star b₁) * (star x - star b₂) * (star x - star b₃))⁻¹ =
    (b₁ * (star b₂ - star b₃) + b₂ * (star b₃ - star b₁) + b₃ * (star b₁ - star b₂)) /
      ((star b₁ - star b₂) * (star b₂ - star b₃) * (star b₃ - star b₁))

/-- Example 5.4 (second identity): explicit formula for the one-internal-vertex 2D graphical function `f_{G_2}`. -/
def claim_18 : Prop :=
  ∀ a₁ b₁ b₂ : ℂ, b₁ ≠ b₂ → a₁ ≠ b₁ → a₁ ≠ b₂ →
    (1 / (Real.pi : ℂ)) *
      ∫ x : ℂ, ((x - a₁) * (star x - star b₁) * (star x - star b₂))⁻¹ =
    (2 / (star b₂ - star b₁)) * (Real.log (‖a₁ - b₁‖ / ‖a₁ - b₂‖) : ℂ)

/-! ### Proofs of claim_17 and claim_18 (Example 5.4) and refutation of claim_15 (Lemma 5.3) -/

private lemma integrableOn_inv_norm_cube_compl {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x : ℂ => (‖x‖ ^ 3)⁻¹) (Metric.ball (0 : ℂ) R)ᶜ := by
  have hmeas : AEStronglyMeasurable (fun x : ℂ => (‖x‖ ^ 3)⁻¹)
      (volume.restrict (Metric.ball (0 : ℂ) R)ᶜ) := by
    fun_prop
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral, ← lintegral_indicator measurableSet_ball.compl]
  rw [← Complex.lintegral_comp_polarCoord_symm]
  have hle : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • (Metric.ball (0 : ℂ) R)ᶜ.indicator (fun y => ‖(‖y‖ ^ 3)⁻¹‖ₑ)
        (Complex.polarCoord.symm p) ≤
      (Set.Ici R ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
        (fun q => ENNReal.ofReal (q.1 ^ 2)⁻¹) p := by
    intro p hp
    rcases p with ⟨r, θ⟩
    have hr : 0 < r := hp.1
    have hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi := hp.2
    by_cases hrR : R ≤ r
    · have hmem : Complex.polarCoord.symm (r, θ) ∈ (Metric.ball (0 : ℂ) R)ᶜ := by
        simp [Metric.mem_ball, Complex.norm_polarCoord_symm, abs_of_pos hr, hrR]
      have hmem2 : (r, θ) ∈ Set.Ici R ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hrR, hθ⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem2, smul_eq_mul,
        ← ofReal_norm_eq_enorm, Real.norm_of_nonneg (by positivity),
        Complex.norm_polarCoord_symm, abs_of_pos hr, ← ENNReal.ofReal_mul hr.le]
      have heq : r * (r ^ 3)⁻¹ = (r ^ 2)⁻¹ := by field_simp [hr.ne']
      rw [heq]
    · have hnmem : Complex.polarCoord.symm (r, θ) ∉ (Metric.ball (0 : ℂ) R)ᶜ := by
        simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_not,
          Complex.norm_polarCoord_symm, abs_of_pos hr]
        linarith
      rw [Set.indicator_of_notMem hnmem, smul_zero]
      exact zero_le'
  have hmeas_rhs : Measurable (fun q : ℝ × ℝ =>
      (Set.Ici R ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
        (fun p => ENNReal.ofReal (p.1 ^ 2)⁻¹) q) :=
    (ENNReal.measurable_ofReal.comp ((measurable_fst.pow_const 2).inv)).indicator
      (measurableSet_Ici.prod measurableSet_Ioo)
  have hint_r : IntegrableOn (fun r : ℝ => (r ^ 2)⁻¹) (Set.Ici R) := by
    have h1 : IntegrableOn (fun r : ℝ => r ^ (-2 : ℝ)) (Set.Ioi R) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hR
    have h2 : IntegrableOn (fun r : ℝ => r ^ (-2 : ℝ)) (Set.Ici R) :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr h1
    refine h2.congr_fun (fun r hr => ?_) measurableSet_Ici
    have hrpos : 0 < r := lt_of_lt_of_le hR hr
    dsimp only
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hrpos.le, Real.rpow_natCast]
  calc ∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 • (Metric.ball (0 : ℂ) R)ᶜ.indicator (fun y => ‖(‖y‖ ^ 3)⁻¹‖ₑ)
            (Complex.polarCoord.symm p)
      ≤ ∫⁻ p in polarCoord.target,
          (Set.Ici R ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
            (fun q => ENNReal.ofReal (q.1 ^ 2)⁻¹) p :=
        setLIntegral_mono_ae hmeas_rhs.aemeasurable (ae_of_all _ hle)
    _ ≤ ∫⁻ p : ℝ × ℝ,
          (Set.Ici R ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
            (fun q => ENNReal.ofReal (q.1 ^ 2)⁻¹) p :=
        setLIntegral_le_lintegral _ _
    _ = (∫⁻ r in Set.Ici R, ENNReal.ofReal (r ^ 2)⁻¹) *
          (∫⁻ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ≥0∞)) := by
        rw [Measure.volume_eq_prod, lintegral_prod _ hmeas_rhs.aemeasurable]
        have hinner : ∀ r : ℝ,
            ∫⁻ θ : ℝ, (Set.Ici R ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
              (fun q => ENNReal.ofReal (q.1 ^ 2)⁻¹) (r, θ) =
            (Set.Ici R).indicator (fun r => ENNReal.ofReal (r ^ 2)⁻¹) r *
              volume (Set.Ioo (-Real.pi) Real.pi) := by
          intro r
          by_cases hr : r ∈ Set.Ici R
          · have hfn : (fun θ : ℝ => (Set.Ici R ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
                (fun q => ENNReal.ofReal (q.1 ^ 2)⁻¹) (r, θ)) =
                (Set.Ioo (-Real.pi) Real.pi).indicator (fun _ => ENNReal.ofReal (r ^ 2)⁻¹) := by
              funext θ; by_cases hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi <;> simp [hr, hθ]
            rw [hfn, lintegral_indicator measurableSet_Ioo, setLIntegral_const,
              Set.indicator_of_mem hr]
          · have hfn : (fun θ : ℝ => (Set.Ici R ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
                (fun q => ENNReal.ofReal (q.1 ^ 2)⁻¹) (r, θ)) = fun _ => 0 := by
              funext θ; simp [hr]
            rw [hfn, lintegral_zero, Set.indicator_of_notMem hr, zero_mul]
        simp_rw [hinner]
        have hmeas_ind : Measurable (fun r : ℝ => (Set.Ici R).indicator (fun r => ENNReal.ofReal (r ^ 2)⁻¹) r) :=
          (ENNReal.measurable_ofReal.comp ((measurable_id.pow_const 2).inv)).indicator measurableSet_Ici
        rw [lintegral_mul_const _ hmeas_ind, lintegral_indicator measurableSet_Ici, setLIntegral_one]
    _ < ⊤ := by
        refine ENNReal.mul_lt_top ?_ ?_
        · have hfin := hint_r.2
          rw [HasFiniteIntegral] at hfin
          refine lt_of_le_of_lt (le_of_eq ?_) hfin
          refine lintegral_congr fun r => ?_
          rw [← ofReal_norm_eq_enorm, Real.norm_of_nonneg (by positivity)]
        · rw [setLIntegral_one, Real.volume_Ioo]
          exact ENNReal.ofReal_lt_top

private lemma tendsto_integral_ball_of_integrable {f : ℂ → ℂ} (hf : Integrable f) :
    Tendsto (fun R : ℝ => ∫ x in Metric.ball (0 : ℂ) R, f x) Filter.atTop (nhds (∫ x : ℂ, f x)) := by
  have h1 : ∀ R : ℝ, ∫ x in Metric.ball (0 : ℂ) R, f x =
      ∫ x : ℂ, (Metric.ball (0 : ℂ) R).indicator f x := fun R =>
    (integral_indicator measurableSet_ball).symm
  simp_rw [h1]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖) ?_ ?_ hf.norm ?_
  · exact Filter.Eventually.of_forall fun R =>
      hf.aestronglyMeasurable.indicator measurableSet_ball
  · exact Filter.Eventually.of_forall fun R => Filter.Eventually.of_forall fun x => by
      by_cases hx : x ∈ Metric.ball (0 : ℂ) R <;> simp [hx]
  · refine Filter.Eventually.of_forall fun x => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop ‖x‖] with R hR
    have hx : x ∈ Metric.ball (0 : ℂ) R := by simp [Metric.mem_ball, hR]
    simp [hx]

private lemma integrable_of_ball_and_cube_tail {f : ℂ → ℂ} {R C : ℝ} (hR : 0 < R)
    (hmeas : AEStronglyMeasurable f volume)
    (hball : IntegrableOn f (Metric.ball (0 : ℂ) R))
    (htail : ∀ x : ℂ, R ≤ ‖x‖ → ‖f x‖ ≤ C * (‖x‖ ^ 3)⁻¹) :
    Integrable f := by
  have hcompl : IntegrableOn f (Metric.ball (0 : ℂ) R)ᶜ := by
    refine ((integrableOn_inv_norm_cube_compl hR).const_mul C).mono'
      hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
    exact htail x hx
  have hunion : IntegrableOn f (Metric.ball (0 : ℂ) R ∪ (Metric.ball (0 : ℂ) R)ᶜ) :=
    hball.union hcompl
  simpa [Set.union_compl_self, integrableOn_univ] using hunion

private lemma integral_conj_ball (b : ℂ) {R : ℝ} (hR : ‖b‖ < R) :
    (1 / (Real.pi : ℂ)) * ∫ x in Metric.ball (0 : ℂ) R, (star x - star b)⁻¹ = -b := by
  have hconj : ∫ x in Metric.ball (0 : ℂ) R, (star x - star b)⁻¹ =
      star (∫ x in Metric.ball (0 : ℂ) R, (x - b)⁻¹) := by
    have hfun : (fun x : ℂ => (star x - star b)⁻¹) =
        fun x => Complex.conjCLE ((x - b)⁻¹) := by
      funext x; simp [Complex.conjCLE_apply]
    rw [hfun, Complex.conjCLE.integral_comp_comm]
    rfl
  rw [hconj]
  have h1 := part1_claim_5 b R hR
  have hstar := congr_arg star h1
  simp only [map_mul, map_div₀, map_one, Complex.star_def, Complex.conj_ofReal,
    star_neg, star_star] at hstar
  simpa [one_div] using hstar

private lemma integrableOn_conj_inv_sub_ball (b : ℂ) (R : ℝ) :
    IntegrableOn (fun x : ℂ => (star x - star b)⁻¹) (Metric.ball (0 : ℂ) R) := by
  have h := (integrableOn_inv_sub_ball b R)
  have hfun : (fun x : ℂ => (star x - star b)⁻¹) = fun x => Complex.conjCLE.toContinuousLinearMap ((x - b)⁻¹) := by
    funext x; simp [Complex.conjCLE_apply]
  rw [hfun]
  exact Complex.conjCLE.toContinuousLinearMap.integrable_comp h

theorem prove_claim_17 : claim_17 := by
  intro b₁ b₂ b₃ h12 h23 h31
  have hs12 : star b₁ - star b₂ ≠ 0 := sub_ne_zero.mpr (fun h => h12 (star_injective h))
  have hs23 : star b₂ - star b₃ ≠ 0 := sub_ne_zero.mpr (fun h => h23 (star_injective h))
  have hs31 : star b₃ - star b₁ ≠ 0 := sub_ne_zero.mpr (fun h => h31 (star_injective h))
  have hs13 : star b₁ - star b₃ ≠ 0 := sub_ne_zero.mpr (fun h => h31.symm (star_injective h))
  have hs21 : star b₂ - star b₁ ≠ 0 := sub_ne_zero.mpr (fun h => h12.symm (star_injective h))
  have hs32 : star b₃ - star b₂ ≠ 0 := sub_ne_zero.mpr (fun h => h23.symm (star_injective h))
  let c₁ : ℂ := ((star b₁ - star b₂) * (star b₁ - star b₃))⁻¹
  let c₂ : ℂ := ((star b₂ - star b₁) * (star b₂ - star b₃))⁻¹
  let c₃ : ℂ := ((star b₃ - star b₁) * (star b₃ - star b₂))⁻¹
  let f : ℂ → ℂ := fun x => ((star x - star b₁) * (star x - star b₂) * (star x - star b₃))⁻¹
  let g : ℂ → ℂ := fun x =>
    c₁ * (star x - star b₁)⁻¹ + c₂ * (star x - star b₂)⁻¹ + c₃ * (star x - star b₃)⁻¹
  have hae : f =ᵐ[volume] g := by
    have hnull : volume ({b₁, b₂, b₃} : Set ℂ) = 0 := Set.Finite.measure_zero (Set.toFinite _) volume
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    have hx1 : star x - star b₁ ≠ 0 := sub_ne_zero.mpr (fun h => hx.1 (star_injective h))
    have hx2 : star x - star b₂ ≠ 0 := sub_ne_zero.mpr (fun h => hx.2.1 (star_injective h))
    have hx3 : star x - star b₃ ≠ 0 := sub_ne_zero.mpr (fun h => hx.2.2 (star_injective h))
    dsimp only [f, g, c₁, c₂, c₃]
    have hmul1 : (star b₁ - star b₂) * (star b₁ - star b₃) ≠ 0 := mul_ne_zero hs12 hs13
    have hmul2 : (star b₂ - star b₁) * (star b₂ - star b₃) ≠ 0 := mul_ne_zero hs21 hs23
    have hmul3 : (star b₃ - star b₁) * (star b₃ - star b₂) ≠ 0 := mul_ne_zero hs31 hs32
    field_simp [hmul1, hmul2, hmul3, hx1, hx2, hx3]
    ring
  have hg_ball : ∀ R : ℝ, IntegrableOn g (Metric.ball (0 : ℂ) R) := fun R =>
    (((integrableOn_conj_inv_sub_ball b₁ R).const_mul c₁).add
      ((integrableOn_conj_inv_sub_ball b₂ R).const_mul c₂)).add
      ((integrableOn_conj_inv_sub_ball b₃ R).const_mul c₃)
  let R₀ : ℝ := 2 * (‖b₁‖ + ‖b₂‖ + ‖b₃‖ + 1)
  have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity
  have hf_int : Integrable f := by
    refine integrable_of_ball_and_cube_tail (R := R₀) (C := 8) hR₀ ?_ ?_ ?_
    · have hmeas_g : AEStronglyMeasurable g volume := by dsimp [g]; fun_prop
      exact hmeas_g.congr hae.symm
    · exact (hg_ball R₀).congr (ae_restrict_of_ae hae.symm)
    · intro x hx
      have hge : ∀ b ∈ ({b₁, b₂, b₃} : Finset ℂ), ‖x‖ / 2 ≤ ‖star x - star b‖ := by
        intro b hb
        have hb_le : ‖b‖ ≤ ‖x‖ / 2 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with h | h | h
          · rw [h]; linarith [norm_nonneg b₁, norm_nonneg b₂, norm_nonneg b₃]
          · rw [h]; linarith [norm_nonneg b₁, norm_nonneg b₂, norm_nonneg b₃]
          · rw [h]; linarith [norm_nonneg b₁, norm_nonneg b₂, norm_nonneg b₃]
        have hst : ‖star x - star b‖ = ‖x - b‖ := by
          rw [← star_sub, norm_star]
        rw [hst]
        have htr := norm_sub_norm_le x b
        linarith
      have h1 := hge b₁ (by simp)
      have h2 := hge b₂ (by simp)
      have h3 := hge b₃ (by simp)
      have hxpos : 0 < ‖x‖ := lt_of_lt_of_le hR₀ hx
      have hprod_le : (‖x‖ / 2) ^ 3 ≤ ‖star x - star b₁‖ * ‖star x - star b₂‖ * ‖star x - star b₃‖ := by
        have h12' : (‖x‖ / 2) * (‖x‖ / 2) ≤ ‖star x - star b₁‖ * ‖star x - star b₂‖ :=
          mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
        calc (‖x‖ / 2) ^ 3 = ((‖x‖ / 2) * (‖x‖ / 2)) * (‖x‖ / 2) := by ring
          _ ≤ (‖star x - star b₁‖ * ‖star x - star b₂‖) * ‖star x - star b₃‖ :=
            mul_le_mul h12' h3 (by positivity) (by positivity)
      dsimp [f]
      rw [norm_inv, norm_mul, norm_mul]
      calc (‖star x - star b₁‖ * ‖star x - star b₂‖ * ‖star x - star b₃‖)⁻¹
          ≤ ((‖x‖ / 2) ^ 3)⁻¹ := inv_anti₀ (by positivity) hprod_le
        _ = 8 * (‖x‖ ^ 3)⁻¹ := by field_simp [hxpos.ne']; ring
  let RHS : ℂ :=
    (b₁ * (star b₂ - star b₃) + b₂ * (star b₃ - star b₁) + b₃ * (star b₁ - star b₂)) /
      ((star b₁ - star b₂) * (star b₂ - star b₃) * (star b₃ - star b₁))
  have hval : ∀ R : ℝ, max (max ‖b₁‖ ‖b₂‖) ‖b₃‖ < R →
      (1 / (Real.pi : ℂ)) * ∫ x in Metric.ball (0 : ℂ) R, f x = RHS := by
    intro R hR
    have hR1 : ‖b₁‖ < R := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hR
    have hR2 : ‖b₂‖ < R := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hR
    have hR3 : ‖b₃‖ < R := lt_of_le_of_lt (le_max_right _ _) hR
    have h1 := (integrableOn_conj_inv_sub_ball b₁ R).const_mul c₁
    have h2 := (integrableOn_conj_inv_sub_ball b₂ R).const_mul c₂
    have h3 := (integrableOn_conj_inv_sub_ball b₃ R).const_mul c₃
    rw [setIntegral_congr_ae measurableSet_ball (hae.mono fun x hx _ => hx)]
    change (1 / (Real.pi : ℂ)) * ∫ x in Metric.ball (0 : ℂ) R,
        ((c₁ * (star x - star b₁)⁻¹ + c₂ * (star x - star b₂)⁻¹) + c₃ * (star x - star b₃)⁻¹) = RHS
    have hadd12 : IntegrableOn (fun x : ℂ => c₁ * (star x - star b₁)⁻¹ + c₂ * (star x - star b₂)⁻¹)
        (Metric.ball (0 : ℂ) R) := h1.add h2
    rw [integral_add hadd12 h3, integral_add h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul]
    calc (1 / (Real.pi : ℂ)) *
          (c₁ * (∫ x in Metric.ball (0 : ℂ) R, (star x - star b₁)⁻¹) +
           c₂ * (∫ x in Metric.ball (0 : ℂ) R, (star x - star b₂)⁻¹) +
           c₃ * (∫ x in Metric.ball (0 : ℂ) R, (star x - star b₃)⁻¹))
        = c₁ * ((1 / (Real.pi : ℂ)) * (∫ x in Metric.ball (0 : ℂ) R, (star x - star b₁)⁻¹)) +
          c₂ * ((1 / (Real.pi : ℂ)) * (∫ x in Metric.ball (0 : ℂ) R, (star x - star b₂)⁻¹)) +
          c₃ * ((1 / (Real.pi : ℂ)) * (∫ x in Metric.ball (0 : ℂ) R, (star x - star b₃)⁻¹)) := by ring
      _ = c₁ * (-b₁) + c₂ * (-b₂) + c₃ * (-b₃) := by
          rw [integral_conj_ball b₁ hR1, integral_conj_ball b₂ hR2, integral_conj_ball b₃ hR3]
      _ = RHS := by
          dsimp only [c₁, c₂, c₃, RHS]
          have hmul1 : (star b₁ - star b₂) * (star b₁ - star b₃) ≠ 0 := mul_ne_zero hs12 hs13
          have hmul2 : (star b₂ - star b₁) * (star b₂ - star b₃) ≠ 0 := mul_ne_zero hs21 hs23
          have hmul3 : (star b₃ - star b₁) * (star b₃ - star b₂) ≠ 0 := mul_ne_zero hs31 hs32
          have hden : (star b₁ - star b₂) * (star b₂ - star b₃) * (star b₃ - star b₁) ≠ 0 :=
            mul_ne_zero (mul_ne_zero hs12 hs23) hs31
          rw [eq_div_iff hden]
          field_simp [hs12, hs23, hs31, hmul1, hmul2, hmul3]
          ring
  have ht1 : Tendsto (fun R : ℝ => (1 / (Real.pi : ℂ)) * ∫ x in Metric.ball (0 : ℂ) R, f x)
      Filter.atTop (nhds ((1 / (Real.pi : ℂ)) * ∫ x : ℂ, f x)) :=
    (tendsto_integral_ball_of_integrable hf_int).const_mul _
  have ht2 : Tendsto (fun R : ℝ => (1 / (Real.pi : ℂ)) * ∫ x in Metric.ball (0 : ℂ) R, f x)
      Filter.atTop (nhds RHS) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (max (max ‖b₁‖ ‖b₂‖) ‖b₃‖)] with R hR
    exact (hval R hR).symm
  exact tendsto_nhds_unique ht1 ht2

theorem prove_claim_18 : claim_18 := by
  intro a₁ b₁ b₂ h12 ha1 ha2
  have hs21 : star b₂ - star b₁ ≠ 0 := sub_ne_zero.mpr (fun h => h12.symm (star_injective h))
  let c : ℂ := (star b₂ - star b₁)⁻¹
  let f : ℂ → ℂ := fun x => ((x - a₁) * (star x - star b₁) * (star x - star b₂))⁻¹
  let g : ℂ → ℂ := fun x =>
    c * ((x - a₁) * (star x - star b₂))⁻¹ - c * ((x - a₁) * (star x - star b₁))⁻¹
  have hae : f =ᵐ[volume] g := by
    have hnull : volume ({a₁, b₁, b₂} : Set ℂ) = 0 := Set.Finite.measure_zero (Set.toFinite _) volume
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    have hxa : x - a₁ ≠ 0 := sub_ne_zero.mpr hx.1
    have hx1 : star x - star b₁ ≠ 0 := sub_ne_zero.mpr (fun h => hx.2.1 (star_injective h))
    have hx2 : star x - star b₂ ≠ 0 := sub_ne_zero.mpr (fun h => hx.2.2 (star_injective h))
    dsimp only [f, g, c]
    have hm1 : (x - a₁) * (star x - star b₁) ≠ 0 := mul_ne_zero hxa hx1
    have hm2 : (x - a₁) * (star x - star b₂) ≠ 0 := mul_ne_zero hxa hx2
    field_simp [hs21, hxa, hx1, hx2, hm1, hm2]
    ring
  have hg_ball : ∀ R : ℝ, IntegrableOn g (Metric.ball (0 : ℂ) R) := fun R =>
    ((integrableOn_inv_prod_ball ha2 R).const_mul c).sub
      ((integrableOn_inv_prod_ball ha1 R).const_mul c)
  let R₀ : ℝ := 2 * (‖a₁‖ + ‖b₁‖ + ‖b₂‖ + 1)
  have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity
  have hf_int : Integrable f := by
    refine integrable_of_ball_and_cube_tail (R := R₀) (C := 8) hR₀ ?_ ?_ ?_
    · have hmeas_f : AEStronglyMeasurable f volume := by dsimp [f]; fun_prop
      exact hmeas_f
    · exact (hg_ball R₀).congr (ae_restrict_of_ae hae.symm)
    · intro x hx
      have hxpos : 0 < ‖x‖ := lt_of_lt_of_le hR₀ hx
      have hxa : ‖x‖ / 2 ≤ ‖x - a₁‖ := by
        have := norm_sub_norm_le x a₁
        linarith [norm_nonneg a₁, norm_nonneg b₁, norm_nonneg b₂]
      have hx1 : ‖x‖ / 2 ≤ ‖star x - star b₁‖ := by
        rw [← star_sub, norm_star]
        have := norm_sub_norm_le x b₁
        linarith [norm_nonneg a₁, norm_nonneg b₁, norm_nonneg b₂]
      have hx2 : ‖x‖ / 2 ≤ ‖star x - star b₂‖ := by
        rw [← star_sub, norm_star]
        have := norm_sub_norm_le x b₂
        linarith [norm_nonneg a₁, norm_nonneg b₁, norm_nonneg b₂]
      have hprod_le : (‖x‖ / 2) ^ 3 ≤ ‖x - a₁‖ * ‖star x - star b₁‖ * ‖star x - star b₂‖ := by
        have h12' : (‖x‖ / 2) * (‖x‖ / 2) ≤ ‖x - a₁‖ * ‖star x - star b₁‖ :=
          mul_le_mul hxa hx1 (by positivity) (norm_nonneg _)
        calc (‖x‖ / 2) ^ 3 = ((‖x‖ / 2) * (‖x‖ / 2)) * (‖x‖ / 2) := by ring
          _ ≤ (‖x - a₁‖ * ‖star x - star b₁‖) * ‖star x - star b₂‖ :=
            mul_le_mul h12' hx2 (by positivity) (by positivity)
      dsimp [f]
      rw [norm_inv, norm_mul, norm_mul]
      calc (‖x - a₁‖ * ‖star x - star b₁‖ * ‖star x - star b₂‖)⁻¹
          ≤ ((‖x‖ / 2) ^ 3)⁻¹ := inv_anti₀ (by positivity) hprod_le
        _ = 8 * (‖x‖ ^ 3)⁻¹ := by field_simp [hxpos.ne']; ring
  let RHS : ℂ := (2 / (star b₂ - star b₁)) * (Real.log (‖a₁ - b₁‖ / ‖a₁ - b₂‖) : ℂ)
  have ht1 : Tendsto (fun R : ℝ => (1 / (Real.pi : ℂ)) * ∫ x in Metric.ball (0 : ℂ) R, f x)
      Filter.atTop (nhds ((1 / (Real.pi : ℂ)) * ∫ x : ℂ, f x)) :=
    (tendsto_integral_ball_of_integrable hf_int).const_mul _
  have hlog_eq : ∀ R : ℝ, 0 < R →
      (Real.log (R ^ 2 / ‖a₁ - b₂‖ ^ 2) : ℂ) - (Real.log (R ^ 2 / ‖a₁ - b₁‖ ^ 2) : ℂ) =
        ((2 * Real.log (‖a₁ - b₁‖ / ‖a₁ - b₂‖)) : ℂ) := by
    intro R hR
    have hn1 : 0 < ‖a₁ - b₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ha1)
    have hn2 : 0 < ‖a₁ - b₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ha2)
    have hreal : Real.log (R ^ 2 / ‖a₁ - b₂‖ ^ 2) - Real.log (R ^ 2 / ‖a₁ - b₁‖ ^ 2) =
        2 * Real.log (‖a₁ - b₁‖ / ‖a₁ - b₂‖) := by
      rw [Real.log_div (sq_pos_of_pos hR).ne' (sq_pos_of_pos hn2).ne',
        Real.log_div (sq_pos_of_pos hR).ne' (sq_pos_of_pos hn1).ne',
        Real.log_div hn1.ne' hn2.ne']
      simp only [Real.log_pow]
      push_cast; ring
    have hcast := congr_arg (fun r : ℝ => (r : ℂ)) hreal
    simpa only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat] using hcast
  have htlog : ∀ b : ℂ, Tendsto (fun R : ℝ => Complex.log (1 - a₁ * star b / (R : ℂ) ^ 2))
      Filter.atTop (nhds 0) := by
    intro b
    have hinv : Tendsto (fun R : ℝ => (R ^ 2 : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    have hsub : Tendsto (fun R : ℝ => 1 - a₁ * star b * (((R ^ 2 : ℝ)⁻¹ : ℝ) : ℂ))
        Filter.atTop (nhds (1 - a₁ * star b * 0)) :=
      tendsto_const_nhds.sub ((Complex.continuous_ofReal.continuousAt.tendsto.comp hinv).const_mul _)
    have harg : Tendsto (fun R : ℝ => 1 - a₁ * star b / (R : ℂ) ^ 2) Filter.atTop (nhds 1) := by
      simpa [div_eq_mul_inv] using hsub
    have hcont : ContinuousAt Complex.log (1 : ℂ) :=
      (Complex.hasDerivAt_log (Or.inl (by norm_num))).continuousAt
    have hcomp : Tendsto (fun R : ℝ => Complex.log (1 - a₁ * star b / (R : ℂ) ^ 2))
        Filter.atTop (nhds (Complex.log 1)) := hcont.tendsto.comp harg
    simpa [Complex.log_one] using hcomp
  have ht2 : Tendsto (fun R : ℝ => (1 / (Real.pi : ℂ)) * ∫ x in Metric.ball (0 : ℂ) R, f x)
      Filter.atTop (nhds RHS) := by
    have hlim : Tendsto (fun R : ℝ =>
        RHS + c * (Complex.log (1 - a₁ * star b₂ / (R : ℂ) ^ 2) -
          Complex.log (1 - a₁ * star b₁ / (R : ℂ) ^ 2)))
        Filter.atTop (nhds RHS) := by
      have hdiff : Tendsto (fun R : ℝ =>
          c * (Complex.log (1 - a₁ * star b₂ / (R : ℂ) ^ 2) -
            Complex.log (1 - a₁ * star b₁ / (R : ℂ) ^ 2))) Filter.atTop (nhds 0) := by
        simpa using ((htlog b₂).sub (htlog b₁)).const_mul c
      simpa using tendsto_const_nhds.add hdiff
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (max (max ‖a₁‖ ‖b₁‖) (max ‖b₂‖ 0))] with R hR
    have hRa2 : max ‖a₁‖ ‖b₂‖ < R :=
      lt_of_le_of_lt (max_le (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))) hR
    have hRa1 : max ‖a₁‖ ‖b₁‖ < R := lt_of_le_of_lt (le_max_left _ _) hR
    have hRpos : 0 < R :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hR
    rw [setIntegral_congr_ae measurableSet_ball (hae.mono fun x hx _ => hx)]
    have hi2 := (integrableOn_inv_prod_ball ha2 R).const_mul c
    have hi1 := (integrableOn_inv_prod_ball ha1 R).const_mul c
    change _ = (1 / (Real.pi : ℂ)) * ∫ x in Metric.ball (0 : ℂ) R,
        (c * ((x - a₁) * (star x - star b₂))⁻¹ - c * ((x - a₁) * (star x - star b₁))⁻¹)
    rw [integral_sub hi2 hi1, integral_const_mul, integral_const_mul]
    have hmul : (1 / (Real.pi : ℂ)) *
        (c * (∫ x in Metric.ball (0 : ℂ) R, ((x - a₁) * (star x - star b₂))⁻¹) -
         c * (∫ x in Metric.ball (0 : ℂ) R, ((x - a₁) * (star x - star b₁))⁻¹)) =
        c * ((1 / (Real.pi : ℂ)) * (∫ x in Metric.ball (0 : ℂ) R, 1 / ((x - a₁) * (star x - star b₂))) -
             (1 / (Real.pi : ℂ)) * (∫ x in Metric.ball (0 : ℂ) R, 1 / ((x - a₁) * (star x - star b₁)))) := by
      have h1 : (∫ x in Metric.ball (0 : ℂ) R, ((x - a₁) * (star x - star b₂))⁻¹) =
          ∫ x in Metric.ball (0 : ℂ) R, 1 / ((x - a₁) * (star x - star b₂)) :=
        setIntegral_congr_fun measurableSet_ball fun x _ => (one_div _).symm
      have h2 : (∫ x in Metric.ball (0 : ℂ) R, ((x - a₁) * (star x - star b₁))⁻¹) =
          ∫ x in Metric.ball (0 : ℂ) R, 1 / ((x - a₁) * (star x - star b₁)) :=
        setIntegral_congr_fun measurableSet_ball fun x _ => (one_div _).symm
      rw [h1, h2]; ring
    rw [hmul]
    have hp2 := part2_exact_formula ha2 hRa2
    have hp1 := part2_exact_formula ha1 hRa1
    have hd1 : (1 / (Real.pi : ℂ)) * ∫ x in Metric.ball (0 : ℂ) R, 1 / ((x - a₁) * (star x - star b₂)) =
        (Real.log (R ^ 2 / ‖a₁ - b₂‖ ^ 2) : ℂ) + Complex.log (1 - a₁ * star b₂ / (R : ℂ) ^ 2) := by
      linear_combination hp2
    have hd2 : (1 / (Real.pi : ℂ)) * ∫ x in Metric.ball (0 : ℂ) R, 1 / ((x - a₁) * (star x - star b₁)) =
        (Real.log (R ^ 2 / ‖a₁ - b₁‖ ^ 2) : ℂ) + Complex.log (1 - a₁ * star b₁ / (R : ℂ) ^ 2) := by
      linear_combination hp1
    rw [hd1, hd2]
    have hl := hlog_eq R hRpos
    have hRHS : c * ((2 * Real.log (‖a₁ - b₁‖ / ‖a₁ - b₂‖)) : ℂ) = RHS := by
      dsimp [c, RHS]; push_cast; ring
    linear_combination -hRHS - c * hl
  exact tendsto_nhds_unique ht1 ht2

theorem refute_claim_15 : ¬ claim_15 := by
  intro hmain
  let a : Fin 1 → ℂ := fun _ => Complex.I
  let b : Fin 2 → ℂ := ![1, 2]
  have ha_inj : Function.Injective a := fun i j _ => Subsingleton.elim i j
  have hb_inj : Function.Injective b := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [b] at h ⊢
  have ha_ne : ∀ i, a i ≠ 0 := fun _ => Complex.I_ne_zero
  have hb_ne : ∀ j, b j ≠ 0 := by intro j; fin_cases j <;> simp [b]
  have hnoncol : ∀ i j, (a i).re * (b j).im ≠ (a i).im * (b j).re := by
    intro i j; fin_cases i; fin_cases j <;> simp [a, b]
  have heq := hmain 1 2 (by omega) (by omega) a b ha_inj hb_inj ha_ne hb_ne hnoncol
  have hlhs_eq :
      (1 / (Real.pi : ℂ)) *
        ∫ x : ℂ, (∏ i : Fin 1, (x - a i))⁻¹ * (∏ j : Fin 2, (star x - star (b j)))⁻¹ =
      (2 / (star (2 : ℂ) - star (1 : ℂ))) * (Real.log (‖Complex.I - 1‖ / ‖Complex.I - 2‖) : ℂ) := by
    have hfun : (fun x : ℂ => (∏ i : Fin 1, (x - a i))⁻¹ * (∏ j : Fin 2, (star x - star (b j)))⁻¹) =
        fun x => ((x - Complex.I) * (star x - star (1 : ℂ)) * (star x - star (2 : ℂ)))⁻¹ := by
      funext x
      simp only [Fin.prod_univ_one, Fin.prod_univ_two, a, b, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_inv]
      ring
    rw [hfun]
    exact prove_claim_18 Complex.I 1 2 (by norm_num)
      (by intro h; have := congr_arg Complex.im h; simp at this)
      (by intro h; have := congr_arg Complex.im h; simp at this)
  have hnorm1 : ‖Complex.I - (1 : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]; norm_num
  have hnorm2 : ‖Complex.I - (2 : ℂ)‖ = Real.sqrt 5 := by
    rw [Complex.norm_def, Complex.normSq_apply]; norm_num
  have hlhs_re :
      ((1 / (Real.pi : ℂ)) *
        ∫ x : ℂ, (∏ i : Fin 1, (x - a i))⁻¹ * (∏ j : Fin 2, (star x - star (b j)))⁻¹).re =
      Real.log (2 / 5) := by
    rw [hlhs_eq, hnorm1, hnorm2]
    have hst : star (2 : ℂ) - star (1 : ℂ) = 1 := by simp; norm_num
    rw [hst]
    simp only [div_one, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [Real.log_div (Real.sqrt_pos.mpr (by norm_num)).ne' (Real.sqrt_pos.mpr (by norm_num)).ne',
      Real.log_sqrt (by norm_num), Real.log_sqrt (by norm_num),
      Real.log_div (by norm_num) (by norm_num)]
    ring
  have hre_term1 :
      (∫ t in Set.Ici (1 : ℝ),
        star Complex.I * (∏ j : Fin 2, (star ((t : ℂ) * star Complex.I) - star (b j)))⁻¹).re =
      (1 / 2 : ℝ) * Real.log (5 / 2) := by
    have hfun : ∀ t : ℝ,
        (star Complex.I * (∏ j : Fin 2, (star ((t : ℂ) * star Complex.I) - star (b j)))⁻¹).re =
        t / (t ^ 2 + 1) - t / (t ^ 2 + 4) := by
      intro t
      have ht1 : (t ^ 2 + 1 : ℝ) ≠ 0 := by positivity
      have ht4 : (t ^ 2 + 4 : ℝ) ≠ 0 := by positivity
      simp only [Fin.prod_univ_two, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        star_mul, star_star, Complex.star_def, Complex.conj_I, Complex.conj_ofReal, map_neg,
        neg_neg, map_one, map_ofNat]
      have hden1 : (Complex.I * (t : ℂ) - 1) ≠ 0 := by
        intro h; have := congr_arg Complex.re h; simp at this
      have hden2 : (Complex.I * (t : ℂ) - 2) ≠ 0 := by
        intro h; have := congr_arg Complex.re h; simp at this
      have hpf : -Complex.I * ((Complex.I * (t : ℂ) - 1) * (Complex.I * (t : ℂ) - 2))⁻¹ =
          ((-(t : ℂ) + 2 * Complex.I) / ((t ^ 2 + 4 : ℝ) : ℂ)) -
          ((-(t : ℂ) + Complex.I) / ((t ^ 2 + 1 : ℝ) : ℂ)) := by
        have ht1c : ((t ^ 2 + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ht1
        have ht4c : ((t ^ 2 + 4 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ht4
        have hdm : (Complex.I * (t : ℂ) - 1) * (Complex.I * (t : ℂ) - 2) ≠ 0 := mul_ne_zero hden1 hden2
        rw [← div_eq_mul_inv, div_sub_div _ _ ht4c ht1c, div_eq_div_iff hdm (mul_ne_zero ht4c ht1c)]
        apply Complex.ext <;> simp [sq] <;> ring
      rw [hpf]
      simp only [Complex.sub_re, Complex.div_ofReal_re, Complex.add_re, Complex.neg_re,
        Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re,
        Complex.I_im, mul_zero, sub_zero, add_zero]
      ring
    have hint_c : IntegrableOn (fun t : ℝ =>
        star Complex.I * (∏ j : Fin 2, (star ((t : ℂ) * star Complex.I) - star (b j)))⁻¹)
        (Set.Ici (1 : ℝ)) := by
      have hdom : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Ici (1 : ℝ)) := by
        have h1 : IntegrableOn (fun r : ℝ => r ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) :=
          integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
        exact ((integrableOn_Ici_iff_integrableOn_Ioi).mpr h1).congr_fun (fun r hr => by
          dsimp only
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg (by linarith [Set.mem_Ici.mp hr] : (0 : ℝ) ≤ r), Real.rpow_natCast])
          measurableSet_Ici
      refine hdom.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      have ht1 : (1 : ℝ) ≤ t := ht
      simp only [Fin.prod_univ_two, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        map_mul, star_star, Complex.star_def, Complex.conj_I, Complex.conj_ofReal, map_one,
        map_ofNat, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_inv]
      have hn1 : t ≤ ‖(t : ℂ) * Complex.I - 1‖ := by
        rw [Complex.norm_def, Complex.normSq_apply]
        have : t ^ 2 ≤ ((t : ℂ) * Complex.I - 1).re * ((t : ℂ) * Complex.I - 1).re +
            ((t : ℂ) * Complex.I - 1).im * ((t : ℂ) * Complex.I - 1).im := by
          simp; nlinarith
        exact le_trans (by rw [Real.sqrt_sq (by linarith)]) (Real.sqrt_le_sqrt this)
      have hn2 : t ≤ ‖(t : ℂ) * Complex.I - 2‖ := by
        rw [Complex.norm_def, Complex.normSq_apply]
        have : t ^ 2 ≤ ((t : ℂ) * Complex.I - 2).re * ((t : ℂ) * Complex.I - 2).re +
            ((t : ℂ) * Complex.I - 2).im * ((t : ℂ) * Complex.I - 2).im := by
          simp; nlinarith
        exact le_trans (by rw [Real.sqrt_sq (by linarith)]) (Real.sqrt_le_sqrt this)
      have hprod : t ^ 2 ≤ ‖(t : ℂ) * Complex.I - 1‖ * ‖(t : ℂ) * Complex.I - 2‖ := by
        calc t ^ 2 = t * t := sq t
          _ ≤ ‖(t : ℂ) * Complex.I - 1‖ * ‖(t : ℂ) * Complex.I - 2‖ :=
            mul_le_mul hn1 hn2 (by linarith) (norm_nonneg _)
      exact inv_anti₀ (by positivity) hprod
    have hre_comm : (∫ t in Set.Ici (1 : ℝ),
        star Complex.I * (∏ j : Fin 2, (star ((t : ℂ) * star Complex.I) - star (b j)))⁻¹).re =
        ∫ t in Set.Ici (1 : ℝ),
          (star Complex.I * (∏ j : Fin 2, (star ((t : ℂ) * star Complex.I) - star (b j)))⁻¹).re :=
      (Complex.reCLM.integral_comp_comm hint_c).symm
    rw [hre_comm]
    simp_rw [hfun]
    let F : ℝ → ℝ := fun t => (1 / 2 : ℝ) * Real.log ((t ^ 2 + 1) / (t ^ 2 + 4))
    have hF_deriv : ∀ t ∈ Set.Ici (1 : ℝ), HasDerivAt F (t / (t ^ 2 + 1) - t / (t ^ 2 + 4)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => s ^ 2 + 1) (2 * t) t := by
        simpa using ((hasDerivAt_pow 2 t).add_const (1 : ℝ))
      have h4 : HasDerivAt (fun s : ℝ => s ^ 2 + 4) (2 * t) t := by
        simpa using ((hasDerivAt_pow 2 t).add_const (4 : ℝ))
      have hl1 : HasDerivAt (fun s : ℝ => Real.log (s ^ 2 + 1)) (2 * t / (t ^ 2 + 1)) t :=
        h1.log (by positivity)
      have hl4 : HasDerivAt (fun s : ℝ => Real.log (s ^ 2 + 4)) (2 * t / (t ^ 2 + 4)) t :=
        h4.log (by positivity)
      have hsub := (hl1.sub hl4).const_mul (1 / 2 : ℝ)
      have hFeq : F = fun s => (1 / 2 : ℝ) * (Real.log (s ^ 2 + 1) - Real.log (s ^ 2 + 4)) := by
        funext s; dsimp [F]; rw [Real.log_div (by positivity) (by positivity)]
      rw [hFeq]
      convert hsub using 1
      ring
    have hF_tend : Tendsto F Filter.atTop (nhds 0) := by
      have hrat : Tendsto (fun t : ℝ => (1 + (t ^ 2)⁻¹) / (1 + 4 * (t ^ 2)⁻¹))
          Filter.atTop (nhds ((1 + 0) / (1 + 4 * 0))) := by
        have hinv : Tendsto (fun t : ℝ => (t ^ 2)⁻¹) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
        exact (tendsto_const_nhds.add hinv).div
          (tendsto_const_nhds.add (hinv.const_mul 4)) (by norm_num)
      have hrat1 : Tendsto (fun t : ℝ => (t ^ 2 + 1) / (t ^ 2 + 4)) Filter.atTop (nhds 1) := by
        have hrat' : Tendsto (fun t : ℝ => (1 + (t ^ 2)⁻¹) / (1 + 4 * (t ^ 2)⁻¹)) Filter.atTop (nhds 1) := by
          simpa using hrat
        refine hrat'.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
        field_simp [ht.ne']
      have hl := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hrat1
      simpa [F, Real.log_one] using hl.const_mul (1 / 2 : ℝ)
    have hint_r : IntegrableOn (fun t : ℝ => t / (t ^ 2 + 1) - t / (t ^ 2 + 4)) (Set.Ici 1) := by
      have h : IntegrableOn (fun t : ℝ =>
          (star Complex.I * (∏ j : Fin 2, (star ((t : ℂ) * star Complex.I) - star (b j)))⁻¹).re) (Set.Ici 1) :=
        Complex.reCLM.integrable_comp hint_c
      exact h.congr_fun (fun t _ => hfun t) measurableSet_Ici
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv
      (hint_r.mono_set Set.Ioi_subset_Ici_self) hF_tend
    rw [integral_Ici_eq_integral_Ioi, hftc]
    dsimp [F]
    rw [zero_sub, ← mul_neg, ← Real.log_inv]
    norm_num
  have hre_seg : ∀ r : ℝ, 0 < r →
      (∫ t in (0 : ℝ)..1, (r : ℂ) * ((t : ℂ) * (r : ℂ) - Complex.I)⁻¹).re =
      (1 / 2 : ℝ) * Real.log (r ^ 2 + 1) := by
    intro r hr
    have hcont : Continuous (fun t : ℝ => (r : ℂ) * ((t : ℂ) * (r : ℂ) - Complex.I)⁻¹) := by
      refine continuous_const.mul (Continuous.inv₀ (by fun_prop) fun t => ?_)
      intro h; have := congr_arg Complex.im h; simp at this
    have hint_s : IntervalIntegrable (fun t : ℝ => (r : ℂ) * ((t : ℂ) * (r : ℂ) - Complex.I)⁻¹) volume 0 1 :=
      hcont.intervalIntegrable 0 1
    have hre_comm : (∫ t in (0 : ℝ)..1, (r : ℂ) * ((t : ℂ) * (r : ℂ) - Complex.I)⁻¹).re =
        ∫ t in (0 : ℝ)..1, ((r : ℂ) * ((t : ℂ) * (r : ℂ) - Complex.I)⁻¹).re :=
      (Complex.reCLM.intervalIntegral_comp_comm hint_s).symm
    rw [hre_comm]
    have hfun : ∀ t : ℝ, ((r : ℂ) * ((t : ℂ) * (r : ℂ) - Complex.I)⁻¹).re =
        r ^ 2 * t / (r ^ 2 * t ^ 2 + 1) := by
      intro t
      have hden : (t : ℂ) * (r : ℂ) - Complex.I ≠ 0 := by
        intro h; have := congr_arg Complex.im h; simp at this
      have hreal_ne : ((r ^ 2 * t ^ 2 + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : r ^ 2 * t ^ 2 + 1 ≠ 0)
      have hrew : (r : ℂ) * ((t : ℂ) * (r : ℂ) - Complex.I)⁻¹ =
          ((r : ℂ) * ((t : ℂ) * (r : ℂ) + Complex.I)) / ((r ^ 2 * t ^ 2 + 1 : ℝ) : ℂ) := by
        rw [← div_eq_mul_inv, div_eq_div_iff hden hreal_ne]
        apply Complex.ext <;> simp [sq] <;> ring
      rw [hrew]
      simp only [Complex.div_ofReal_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero]
      ring
    simp_rw [hfun]
    let G : ℝ → ℝ := fun t => (1 / 2 : ℝ) * Real.log (r ^ 2 * t ^ 2 + 1)
    have hG_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (r ^ 2 * t / (r ^ 2 * t ^ 2 + 1)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => r ^ 2 * s ^ 2 + 1) (r ^ 2 * (2 * t)) t := by
        simpa using (((hasDerivAt_pow 2 t).const_mul (r ^ 2)).add_const (1 : ℝ))
      have hpos_d : r ^ 2 * t ^ 2 + 1 ≠ 0 := ne_of_gt (by positivity)
      have hl := (h1.log hpos_d).const_mul (1 / 2 : ℝ)
      convert hl using 1
      ring
    have hint_r : IntervalIntegrable (fun t : ℝ => r ^ 2 * t / (r ^ 2 * t ^ 2 + 1)) volume 0 1 := by
      have hcont_r : Continuous (fun t : ℝ => r ^ 2 * t / (r ^ 2 * t ^ 2 + 1)) :=
        Continuous.div (continuous_const.mul continuous_id)
          ((continuous_const.mul (continuous_pow 2)).add continuous_const)
          (fun t => ne_of_gt (by positivity : (0 : ℝ) < r ^ 2 * t ^ 2 + 1))
      exact hcont_r.intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hint_r]
    dsimp [G]
    simp [Real.log_one]
  have hrhs_re :
      ((∑ i : Fin 1,
        (∏ k ∈ Finset.univ.erase i, (a i - a k)⁻¹) *
          ∫ t in Set.Ici (1 : ℝ),
            star (a i) * (∏ j : Fin 2, (star ((t : ℂ) * star (a i)) - star (b j)))⁻¹) -
      (∑ j : Fin 2,
        (∏ k ∈ Finset.univ.erase j, (star (b j) - star (b k))⁻¹) *
          ∫ t in (0 : ℝ)..1,
            b j * (∏ i : Fin 1, ((t : ℂ) * b j - a i))⁻¹)).re = 0 := by
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, Fin.prod_univ_one, a, b,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have he0 : Finset.univ.erase (0 : Fin 1) = ∅ := by decide
    have he20 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have he21 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    rw [he0, he20, he21]
    simp only [Finset.prod_empty, one_mul, Finset.prod_singleton,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h12i : (star (1 : ℂ) - star (2 : ℂ))⁻¹ = -1 := by simp; norm_num
    have h21i : (star (2 : ℂ) - star (1 : ℂ))⁻¹ = 1 := by simp; norm_num
    rw [h12i, h21i]
    simp only [neg_mul, one_mul, Complex.sub_re, Complex.add_re, Complex.neg_re]
    have hseg1 : (∫ t in (0 : ℝ)..1, ((t : ℂ) * 1 - Complex.I)⁻¹).re =
        (1 / 2 : ℝ) * Real.log 2 := by
      have h := hre_seg 1 zero_lt_one
      simp only [Complex.ofReal_one, one_mul, mul_one] at h
      simpa only [mul_one, one_pow, show (1 : ℝ) + 1 = 2 by norm_num] using h
    have hseg2 : (∫ t in (0 : ℝ)..1, (2 : ℂ) * ((t : ℂ) * 2 - Complex.I)⁻¹).re =
        (1 / 2 : ℝ) * Real.log 5 := by
      have h := hre_seg 2 (by norm_num)
      simp only [Complex.ofReal_ofNat] at h
      simpa only [show (2 : ℝ) ^ 2 + 1 = 5 by norm_num] using h
    rw [hre_term1, hseg1, hseg2]
    rw [Real.log_div (by norm_num) (by norm_num)]
    ring
  have hre_eq := congr_arg Complex.re heq
  rw [hlhs_re, hrhs_re] at hre_eq
  have hlt : Real.log (2 / 5) < 0 := Real.log_neg (by norm_num) (by norm_num)
  linarith

/-! ### Proof of claim_16 (Theorem 5.7) -/

private lemma permExtFwd_mul {m : ℕ} (τ σ : Equiv.Perm (Fin 4)) (u : Fin 4 ⊕ Fin m) :
    permExtFwd (τ * σ) u = permExtFwd τ (permExtFwd σ u) := by
  cases u <;> simp [permExtFwd, Equiv.Perm.mul_apply]

private lemma permExtFwd_one {m : ℕ} (u : Fin 4 ⊕ Fin m) :
    permExtFwd 1 u = u := by
  cases u <;> simp [permExtFwd]

private lemma permExtFwd_injective {m : ℕ} (σ : Equiv.Perm (Fin 4)) :
    Function.Injective (permExtFwd (m := m) σ) := by
  intro u v h
  cases u <;> cases v <;> simp [permExtFwd] at h
  · exact congr_arg Sum.inl h
  · exact congr_arg Sum.inr h

private lemma isCompleted2d_perm {m E : ℕ} {src dst : Fin E → Fin 4 ⊕ Fin m}
    {isHol : Fin E → Bool} {wt : Fin E → ℤ}
    (hc : IsCompleted2d src dst isHol wt) (σ : Equiv.Perm (Fin 4)) :
    IsCompleted2d (fun e => permExtFwd σ (src e)) (fun e => permExtFwd σ (dst e)) isHol wt := by
  refine ⟨fun e => (permExtFwd_injective σ).ne (hc.1 e), fun i => ?_, fun a => ?_⟩
  · have heq : ∀ e : Fin E,
        (permExtFwd σ (src e) = Sum.inr i ∨ permExtFwd σ (dst e) = Sum.inr i) ↔
        (src e = Sum.inr i ∨ dst e = Sum.inr i) := by
      intro e
      constructor
      · rintro (h | h)
        · left; exact permExtFwd_injective σ (by simpa [permExtFwd] using h)
        · right; exact permExtFwd_injective σ (by simpa [permExtFwd] using h)
      · rintro (h | h)
        · left; simp [h, permExtFwd]
        · right; simp [h, permExtFwd]
    simpa [heq] using hc.2.1 i
  · have heq : ∀ e : Fin E,
        (permExtFwd σ (src e) = Sum.inl a ∨ permExtFwd σ (dst e) = Sum.inl a) ↔
        (src e = Sum.inl (σ.symm a) ∨ dst e = Sum.inl (σ.symm a)) := by
      intro e
      constructor
      · rintro (h | h)
        · left; exact permExtFwd_injective σ (by simpa [permExtFwd] using h)
        · right; exact permExtFwd_injective σ (by simpa [permExtFwd] using h)
      · rintro (h | h)
        · left; simp [h, permExtFwd]
        · right; simp [h, permExtFwd]
    simpa [heq] using hc.2.2 (σ.symm a)

private lemma completed2d_sum_wt_hol {m E : ℕ} {src dst : Fin E → Fin 4 ⊕ Fin m}
    {isHol : Fin E → Bool} {wt : Fin E → ℤ}
    (hc : IsCompleted2d src dst isHol wt) (b : Bool) :
    (∑ e : Fin E, if isHol e = b then wt e else 0) = (m : ℤ) := by
  have hdouble :
      ∑ v : Fin 4 ⊕ Fin m,
        (∑ e : Fin E, if isHol e = b ∧ (src e = v ∨ dst e = v) then wt e else 0) =
      2 * ∑ e : Fin E, if isHol e = b then wt e else 0 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hb : isHol e = b
    · have hne : src e ≠ dst e := hc.1 e
      have hsum : ∑ v : Fin 4 ⊕ Fin m, (if src e = v ∨ dst e = v then wt e else 0) = 2 * wt e := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (src e))]
        have hdm : dst e ∈ Finset.univ.erase (src e) :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hdm]
        have hzero : ∑ v ∈ (Finset.univ.erase (src e)).erase (dst e),
            (if src e = v ∨ dst e = v then wt e else 0) = 0 := by
          refine Finset.sum_eq_zero fun v hv => ?_
          have h1 : v ≠ dst e := (Finset.mem_erase.mp hv).1
          have h2 : v ≠ src e := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
          simp [h1.symm, h2.symm]
        rw [hzero, add_zero]
        simp; ring
      simpa [hb] using hsum
    · simp [hb]
  have hval :
      ∑ v : Fin 4 ⊕ Fin m,
        (∑ e : Fin E, if isHol e = b ∧ (src e = v ∨ dst e = v) then wt e else 0) =
      2 * (m : ℤ) := by
    rw [Fintype.sum_sum_type]
    have hleft : ∑ a : Fin 4,
        (∑ e : Fin E, if isHol e = b ∧ (src e = Sum.inl a ∨ dst e = Sum.inl a) then wt e else 0) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      cases b
      · exact (hc.2.2 a).2
      · exact (hc.2.2 a).1
    have hright : ∑ i : Fin m,
        (∑ e : Fin E, if isHol e = b ∧ (src e = Sum.inr i ∨ dst e = Sum.inr i) then wt e else 0) =
        2 * (m : ℤ) := by
      have : ∀ i : Fin m,
          (∑ e : Fin E, if isHol e = b ∧ (src e = Sum.inr i ∨ dst e = Sum.inr i) then wt e else 0) = 2 := by
        intro i; cases b
        · exact (hc.2.1 i).2
        · exact (hc.2.1 i).1
      simp_rw [this]
      simp [mul_comm]
    rw [hleft, zero_add, hright]
  omega

private lemma completed2d_sum_wt_all {m E : ℕ} {src dst : Fin E → Fin 4 ⊕ Fin m}
    {isHol : Fin E → Bool} {wt : Fin E → ℤ}
    (hc : IsCompleted2d src dst isHol wt) :
    (∑ e : Fin E, wt e) = 2 * (m : ℤ) := by
  have hsplit : ∑ e : Fin E, wt e =
      (∑ e : Fin E, if isHol e = true then wt e else 0) +
      (∑ e : Fin E, if isHol e = false then wt e else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    cases isHol e <;> simp
  rw [hsplit, completed2d_sum_wt_hol hc true, completed2d_sum_wt_hol hc false]
  ring

private lemma completed2d_sum_wt_inf {m E : ℕ} {src dst : Fin E → Fin 4 ⊕ Fin m}
    {isHol : Fin E → Bool} {wt : Fin E → ℤ}
    (hc : IsCompleted2d src dst isHol wt) :
    (∑ e : Fin E, if src e = Sum.inl 3 ∨ dst e = Sum.inl 3 then wt e else 0) = 0 := by
  have hsplit :
      (∑ e : Fin E, if src e = Sum.inl 3 ∨ dst e = Sum.inl 3 then wt e else 0) =
      (∑ e : Fin E, if isHol e = true ∧ (src e = Sum.inl 3 ∨ dst e = Sum.inl 3) then wt e else 0) +
      (∑ e : Fin E, if isHol e = false ∧ (src e = Sum.inl 3 ∨ dst e = Sum.inl 3) then wt e else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    cases isHol e <;> simp
  rw [hsplit, (hc.2.2 3).1, (hc.2.2 3).2, add_zero]

private lemma prod_zpow_eq_zpow_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) {c : ℂ} (hc : c ≠ 0)
    (f : ι → ℤ) : ∏ i ∈ s, c ^ (f i) = c ^ (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hc]

private lemma prod_neg_one_zpow_even {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ)
    (heven : Even (∑ i ∈ s, f i)) :
    ∏ i ∈ s, (-1 : ℂ) ^ (f i) = 1 := by
  rw [prod_zpow_eq_zpow_sum s (by norm_num : (-1 : ℂ) ≠ 0) f]
  rcases heven with ⟨k, hk⟩
  rw [hk, ← two_mul, zpow_mul]
  norm_num

private lemma mul_left_clm_abs_det (c : ℂ) :
    |(ContinuousLinearMap.mulLeftRight ℝ ℂ c 1).det| = ‖c‖ ^ 2 := by
  have hre : (ContinuousLinearMap.mulLeftRight ℝ ℂ c 1).toLinearMap =
      LinearMap.mul ℝ ℂ c := by
    apply LinearMap.ext; intro x; simp
  change |LinearMap.det (ContinuousLinearMap.mulLeftRight ℝ ℂ c 1).toLinearMap| = ‖c‖ ^ 2
  rw [hre]
  have hdet : LinearMap.det (LinearMap.mul ℝ ℂ c) = Complex.normSq c := by
    simpa [Algebra.norm_apply] using Algebra.norm_complex_apply c
  rw [hdet, abs_of_nonneg (Complex.normSq_nonneg c), Complex.normSq_eq_norm_sq]

private lemma complex_inv_abs_det {x : ℂ} (hx : x ≠ 0) :
    |((ContinuousLinearMap.mulLeftRight ℝ ℂ (-(x ^ 2)⁻¹) 1) : ℂ →L[ℝ] ℂ).det| =
      ‖x‖ ^ (-4 : ℤ) := by
  rw [mul_left_clm_abs_det, norm_neg, norm_inv, norm_pow, inv_pow, ← pow_mul, zpow_neg]
  norm_num

private lemma completedGraphFn2d_swap01 {m E : ℕ} {src dst : Fin E → Fin 4 ⊕ Fin m}
    {isHol : Fin E → Bool} {wt : Fin E → ℤ}
    (hc : IsCompleted2d src dst isHol wt) {z : ℂ} :
    completedGraphFn2d src dst isHol wt z =
      completedGraphFn2d
        (fun e => permExtFwd (Equiv.swap 0 1) (src e))
        (fun e => permExtFwd (Equiv.swap 0 1) (dst e))
        isHol wt (1 - z) := by
  unfold completedGraphFn2d
  congr 1
  let f : ℂ → ℂ := fun x => 1 - x
  let f' : ℂ → ℂ →L[ℝ] ℂ := fun _ => -ContinuousLinearMap.id ℝ ℂ
  have hf' : ∀ x ∈ (Set.univ : Set ℂ), HasFDerivAt f (f' x) x := fun x _ => by
    have h1 : HasFDerivAt (fun _ : ℂ => (1 : ℂ)) (0 : ℂ →L[ℝ] ℂ) x := hasFDerivAt_const 1 x
    have hsub := h1.sub (hasFDerivAt_id (𝕜 := ℝ) x)
    simpa [f, f', Pi.sub_def] using hsub
  have hcov := integral_pi_change_of_vars (m := m) (s₀ := Set.univ) MeasurableSet.univ
    (by simp) hf' (fun x _ y _ h => by dsimp [f] at h; linear_combination -h)
    (by ext y; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]; exact ⟨1 - y, by dsimp [f]; ring⟩)
    (fun y : Fin m → ℂ => ∏ e : Fin E,
      (prop2d (1 - z) y (permExtFwd (Equiv.swap 0 1) (src e))
        (permExtFwd (Equiv.swap 0 1) (dst e)) (isHol e)) ^ (wt e))
  rw [hcov]
  have hdet : ∀ x : ℂ, |(f' x).det| = 1 := fun x => by
    have hlin : (f' x).toLinearMap = LinearMap.mulLeft ℝ (-1 : ℂ) := by
      ext v; simp [f']
    have h2 : (f' x) = ContinuousLinearMap.mulLeftRight ℝ ℂ (-1 : ℂ) 1 := by
      ext v; simp [f']
    rw [h2, mul_left_clm_abs_det]; norm_num
  symm
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp_rw [hdet, Finset.prod_const_one, one_smul]
  have hedge : ∀ e : Fin E,
      prop2d (1 - z) (fun i => 1 - x i)
        (permExtFwd (Equiv.swap 0 1) (src e))
        (permExtFwd (Equiv.swap 0 1) (dst e)) (isHol e) =
      (if src e = Sum.inl 3 ∨ dst e = Sum.inl 3 then (1 : ℂ) else -1) *
        prop2d z x (src e) (dst e) (isHol e) := by
    intro e
    have hpos : ∀ u : Fin 4 ⊕ Fin m, u ≠ Sum.inl 3 →
        pos2d (1 - z) (fun i => 1 - x i) (permExtFwd (Equiv.swap 0 1) u) =
        1 - pos2d z x u := by
      have hs0 : Equiv.swap (0 : Fin 4) 1 0 = 1 := by decide
      have hs1 : Equiv.swap (0 : Fin 4) 1 1 = 0 := by decide
      have hs2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
      intro u hu
      cases u with
      | inl a =>
        fin_cases a
        · simp [permExtFwd, hs0, pos2d]
        · simp [permExtFwd, hs1, pos2d]
        · simp [permExtFwd, hs2, pos2d]
        · exact absurd rfl hu
      | inr i => simp [permExtFwd, pos2d]
    have h3 : ∀ u : Fin 4 ⊕ Fin m, permExtFwd (Equiv.swap 0 1) u = Sum.inl 3 ↔ u = Sum.inl 3 := by
      have hs0 : Equiv.swap (0 : Fin 4) 1 0 = 1 := by decide
      have hs1 : Equiv.swap (0 : Fin 4) 1 1 = 0 := by decide
      have hs2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
      have hs3 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
      intro u; cases u with
      | inl a => fin_cases a <;> simp [permExtFwd, hs0, hs1, hs2, hs3]
      | inr i => simp [permExtFwd]
    unfold prop2d
    by_cases hu3 : src e = Sum.inl 3
    · have hu3' : permExtFwd (Equiv.swap 0 1) (src e) = Sum.inl 3 := (h3 _).mpr hu3
      rw [hu3', hu3]; simp
    · by_cases hv3 : dst e = Sum.inl 3
      · have hu3' : permExtFwd (Equiv.swap 0 1) (src e) ≠ Sum.inl 3 := fun h => hu3 ((h3 _).mp h)
        have hv3' : permExtFwd (Equiv.swap 0 1) (dst e) = Sum.inl 3 := (h3 _).mpr hv3
        rw [hv3', hv3]; simp [hu3, hu3']
      · have hu3' : permExtFwd (Equiv.swap 0 1) (src e) ≠ Sum.inl 3 := fun h => hu3 ((h3 _).mp h)
        have hv3' : permExtFwd (Equiv.swap 0 1) (dst e) ≠ Sum.inl 3 := fun h => hv3 ((h3 _).mp h)
        simp only [hu3, hv3, hu3', hv3', or_self, ite_false]
        rw [hpos (src e) hu3, hpos (dst e) hv3]
        cases isHol e
        · simp only [Bool.false_eq_true, ite_false, star_sub, star_one]
          have : (1 - star (pos2d z x (src e))) - (1 - star (pos2d z x (dst e))) =
              -(star (pos2d z x (src e)) - star (pos2d z x (dst e))) := by ring
          rw [this, inv_neg]; ring
        · simp only [ite_true]
          have : (1 - pos2d z x (src e)) - (1 - pos2d z x (dst e)) =
              -(pos2d z x (src e) - pos2d z x (dst e)) := by ring
          rw [this, inv_neg]; ring
  have hprod_edge :
      ∏ e : Fin E,
        prop2d (1 - z) (fun i => 1 - x i)
          (permExtFwd (Equiv.swap 0 1) (src e))
          (permExtFwd (Equiv.swap 0 1) (dst e)) (isHol e) ^ wt e =
      (∏ e : Fin E, (if src e = Sum.inl 3 ∨ dst e = Sum.inl 3 then (1 : ℂ) else -1) ^ wt e) *
      (∏ e : Fin E, prop2d z x (src e) (dst e) (isHol e) ^ wt e) := by
    refine (Finset.prod_congr rfl fun e _ => by rw [hedge e, mul_zpow]).trans ?_
    exact Finset.prod_mul_distrib
  rw [hprod_edge]
  have hsign : ∏ e : Fin E, (if src e = Sum.inl 3 ∨ dst e = Sum.inl 3 then (1 : ℂ) else -1) ^ (wt e) = 1 := by
    have hrew : ∀ e : Fin E,
        (if src e = Sum.inl 3 ∨ dst e = Sum.inl 3 then (1 : ℂ) else -1) ^ (wt e) =
        (-1 : ℂ) ^ (if src e = Sum.inl 3 ∨ dst e = Sum.inl 3 then (0 : ℤ) else wt e) := by
      intro e; split_ifs <;> simp
    refine (Finset.prod_congr rfl fun e _ => hrew e).trans ?_
    refine prod_neg_one_zpow_even Finset.univ _ ?_
    have hsum : (∑ e : Fin E, if src e = Sum.inl 3 ∨ dst e = Sum.inl 3 then (0 : ℤ) else wt e) =
        (∑ e : Fin E, wt e) - (∑ e : Fin E, if src e = Sum.inl 3 ∨ dst e = Sum.inl 3 then wt e else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
    rw [hsum, completed2d_sum_wt_all hc, completed2d_sum_wt_inf hc, sub_zero]
    exact ⟨(m : ℤ), by ring⟩
  rw [hsign, one_mul]

private lemma completedGraphFn2d_swap12 {m E : ℕ} {src dst : Fin E → Fin 4 ⊕ Fin m}
    {isHol : Fin E → Bool} {wt : Fin E → ℤ}
    (hc : IsCompleted2d src dst isHol wt) {z : ℂ} (hz0 : z ≠ 0) :
    completedGraphFn2d src dst isHol wt z =
      completedGraphFn2d
        (fun e => permExtFwd (Equiv.swap 1 2) (src e))
        (fun e => permExtFwd (Equiv.swap 1 2) (dst e))
        isHol wt z⁻¹ := by
  unfold completedGraphFn2d
  congr 1
  let f : ℂ → ℂ := fun x => z⁻¹ * x
  let f' : ℂ → ℂ →L[ℝ] ℂ := fun _ => ContinuousLinearMap.mulLeftRight ℝ ℂ z⁻¹ 1
  have hf' : ∀ x ∈ (Set.univ : Set ℂ), HasFDerivAt f (f' x) x := fun x _ => by
    have h : f = fun y => f' x y := by funext y; simp [f, f']
    rw [h]; exact (f' x).hasFDerivAt
  have hcov := integral_pi_change_of_vars (m := m) (s₀ := Set.univ) MeasurableSet.univ
    (by simp) hf'
    (fun x _ y _ h => by dsimp [f] at h; exact mul_left_cancel₀ (inv_ne_zero hz0) h)
    (by ext y; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
        exact ⟨z * y, by dsimp [f]; rw [← mul_assoc, inv_mul_cancel₀ hz0, one_mul]⟩)
    (fun y : Fin m → ℂ => ∏ e : Fin E,
      (prop2d z⁻¹ y (permExtFwd (Equiv.swap 1 2) (src e))
        (permExtFwd (Equiv.swap 1 2) (dst e)) (isHol e)) ^ (wt e))
  rw [hcov]
  have hdet : ∀ x : ℂ, |(f' x).det| = ‖z‖⁻¹ ^ 2 := fun x => by
    dsimp [f']; rw [mul_left_clm_abs_det, norm_inv]
  symm
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp_rw [hdet, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hedge : ∀ e : Fin E,
      prop2d z⁻¹ (fun i => z⁻¹ * x i)
        (permExtFwd (Equiv.swap 1 2) (src e))
        (permExtFwd (Equiv.swap 1 2) (dst e)) (isHol e) =
      (if src e = Sum.inl 3 ∨ dst e = Sum.inl 3 then (1 : ℂ)
       else if isHol e then z else star z) *
        prop2d z x (src e) (dst e) (isHol e) := by
    intro e
    have hpos : ∀ u : Fin 4 ⊕ Fin m, u ≠ Sum.inl 3 →
        pos2d z⁻¹ (fun i => z⁻¹ * x i) (permExtFwd (Equiv.swap 1 2) u) =
        z⁻¹ * pos2d z x u := by
      have hs0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
      have hs1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
      have hs2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
      intro u hu
      cases u with
      | inl a =>
        fin_cases a
        · simp [permExtFwd, hs0, pos2d]
        · simp [permExtFwd, hs1, pos2d]
        · simp [permExtFwd, hs2, pos2d, inv_mul_cancel₀ hz0]
        · exact absurd rfl hu
      | inr i => simp [permExtFwd, pos2d]
    have h3 : ∀ u : Fin 4 ⊕ Fin m, permExtFwd (Equiv.swap 1 2) u = Sum.inl 3 ↔ u = Sum.inl 3 := by
      have hs0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
      have hs1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
      have hs2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
      have hs3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
      intro u; cases u with
      | inl a => fin_cases a <;> simp [permExtFwd, hs0, hs1, hs2, hs3]
      | inr i => simp [permExtFwd]
    unfold prop2d
    by_cases hu3 : src e = Sum.inl 3
    · have hu3' : permExtFwd (Equiv.swap 1 2) (src e) = Sum.inl 3 := (h3 _).mpr hu3
      rw [hu3', hu3]; simp
    · by_cases hv3 : dst e = Sum.inl 3
      · have hu3' : permExtFwd (Equiv.swap 1 2) (src e) ≠ Sum.inl 3 := fun h => hu3 ((h3 _).mp h)
        have hv3' : permExtFwd (Equiv.swap 1 2) (dst e) = Sum.inl 3 := (h3 _).mpr hv3
        rw [hv3', hv3]; simp [hu3, hu3']
      · have hu3' : permExtFwd (Equiv.swap 1 2) (src e) ≠ Sum.inl 3 := fun h => hu3 ((h3 _).mp h)
        have hv3' : permExtFwd (Equiv.swap 1 2) (dst e) ≠ Sum.inl 3 := fun h => hv3 ((h3 _).mp h)
        simp only [hu3, hv3, hu3', hv3', or_self, ite_false]
        rw [hpos (src e) hu3, hpos (dst e) hv3]
        cases isHol e
        · simp only [Bool.false_eq_true, ite_false, star_mul, star_inv₀, mul_comm (star (pos2d z x _))]
          rw [← mul_sub, mul_inv, inv_inv]
        · simp only [ite_true]
          rw [← mul_sub, mul_inv, inv_inv]
  have hprod_edge :
      ∏ e : Fin E,
        prop2d z⁻¹ (fun i => z⁻¹ * x i)
          (permExtFwd (Equiv.swap 1 2) (src e))
          (permExtFwd (Equiv.swap 1 2) (dst e)) (isHol e) ^ wt e =
      (∏ e : Fin E,
        (if src e = Sum.inl 3 ∨ dst e = Sum.inl 3 then (1 : ℂ)
         else if isHol e then z else star z) ^ wt e) *
      (∏ e : Fin E, prop2d z x (src e) (dst e) (isHol e) ^ wt e) := by
    refine (Finset.prod_congr rfl fun e _ => by rw [hedge e, mul_zpow]).trans ?_
    exact Finset.prod_mul_distrib
  rw [hprod_edge]
  have hfac : ∏ e : Fin E,
      (if src e = Sum.inl 3 ∨ dst e = Sum.inl 3 then (1 : ℂ)
       else if isHol e then z else star z) ^ (wt e) =
      z ^ (m : ℤ) * (star z) ^ (m : ℤ) := by
    have hsplit : ∀ e : Fin E,
        (if src e = Sum.inl 3 ∨ dst e = Sum.inl 3 then (1 : ℂ)
         else if isHol e then z else star z) ^ (wt e) =
        z ^ (if isHol e = true ∧ ¬(src e = Sum.inl 3 ∨ dst e = Sum.inl 3) then wt e else 0) *
        (star z) ^ (if isHol e = false ∧ ¬(src e = Sum.inl 3 ∨ dst e = Sum.inl 3) then wt e else 0) := by
      intro e
      by_cases h3 : src e = Sum.inl 3 ∨ dst e = Sum.inl 3
      · simp [h3]
      · cases isHol e <;> simp [h3]
    refine (Finset.prod_congr rfl fun e _ => hsplit e).trans ?_
    rw [Finset.prod_mul_distrib]
    rw [prod_zpow_eq_zpow_sum Finset.univ hz0, prod_zpow_eq_zpow_sum Finset.univ (star_ne_zero.mpr hz0)]
    have hsum_b : ∀ b : Bool,
        (∑ e : Fin E, if isHol e = b ∧ ¬(src e = Sum.inl 3 ∨ dst e = Sum.inl 3) then wt e else 0) =
        (m : ℤ) := by
      intro b
      have h1 : (∑ e : Fin E, if isHol e = b ∧ ¬(src e = Sum.inl 3 ∨ dst e = Sum.inl 3) then wt e else 0) =
          (∑ e : Fin E, if isHol e = b then wt e else 0) -
          (∑ e : Fin E, if isHol e = b ∧ (src e = Sum.inl 3 ∨ dst e = Sum.inl 3) then wt e else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => by
          by_cases h1 : isHol e = b <;> by_cases h2 : src e = Sum.inl 3 ∨ dst e = Sum.inl 3 <;> simp [h1, h2]
      rw [h1, completed2d_sum_wt_hol hc b]
      cases b
      · rw [(hc.2.2 3).2, sub_zero]
      · rw [(hc.2.2 3).1, sub_zero]
    rw [hsum_b true, hsum_b false]
  rw [hfac, Complex.real_smul]
  have hcancel : (((‖z‖⁻¹ ^ 2) ^ m : ℝ) : ℂ) * (z ^ (m : ℤ) * (star z) ^ (m : ℤ)) = 1 := by
    have hzz : (z * star z) = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hz1 : (((‖z‖⁻¹ ^ 2) ^ m : ℝ) : ℂ) = (((‖z‖ ^ 2 : ℝ) : ℂ)⁻¹) ^ m := by
      push_cast; rw [inv_pow]
    rw [hz1, ← hzz, zpow_natCast, zpow_natCast, ← mul_pow, ← mul_pow, inv_mul_cancel₀ (mul_ne_zero hz0 (star_ne_zero.mpr hz0)), one_pow]
  calc (((‖z‖⁻¹ ^ 2) ^ m : ℝ) : ℂ) *
        (z ^ (m : ℤ) * (star z) ^ (m : ℤ) * ∏ e : Fin E, prop2d z x (src e) (dst e) (isHol e) ^ wt e)
      = ((((‖z‖⁻¹ ^ 2) ^ m : ℝ) : ℂ) * (z ^ (m : ℤ) * (star z) ^ (m : ℤ))) *
        ∏ e : Fin E, prop2d z x (src e) (dst e) (isHol e) ^ wt e := by ring
    _ = ∏ e : Fin E, prop2d z x (src e) (dst e) (isHol e) ^ wt e := by rw [hcancel, one_mul]

private lemma completedGraphFn2d_swap03 {m E : ℕ} {src dst : Fin E → Fin 4 ⊕ Fin m}
    {isHol : Fin E → Bool} {wt : Fin E → ℤ}
    (hc : IsCompleted2d src dst isHol wt) {z : ℂ} (hz0 : z ≠ 0) :
    completedGraphFn2d src dst isHol wt z =
      completedGraphFn2d
        (fun e => permExtFwd (Equiv.swap 0 3) (src e))
        (fun e => permExtFwd (Equiv.swap 0 3) (dst e))
        isHol wt z⁻¹ := by
  unfold completedGraphFn2d
  congr 1
  let s₀ : Set ℂ := { x : ℂ | x ≠ 0 }
  have hs₀_meas : MeasurableSet s₀ := (measurableSet_singleton (0 : ℂ)).compl
  have hs₀_null : volume s₀ᶜ = 0 := by
    have : s₀ᶜ = {0} := by ext x; simp [s₀]
    rw [this]; exact measure_singleton 0
  let f : ℂ → ℂ := fun x => x⁻¹
  let f' : ℂ → ℂ →L[ℝ] ℂ := fun x => ContinuousLinearMap.mulLeftRight ℝ ℂ (-(x ^ 2)⁻¹) 1
  have hf' : ∀ x ∈ s₀, HasFDerivAt f (f' x) x := by
    intro x hx
    have hd : HasDerivAt (fun y : ℂ => y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx
    have hfd := hd.hasFDerivAt.restrictScalars ℝ
    convert hfd using 1
    ext v; simp [f', mul_comm]
  have hcov := integral_pi_change_of_vars (m := m) hs₀_meas hs₀_null hf'
    (fun x _ y _ h => inv_injective h)
    (by ext y; simp only [Set.mem_image, s₀, Set.mem_setOf_eq]
        exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ inv_ne_zero hx, fun hy => ⟨y⁻¹, inv_ne_zero hy, inv_inv y⟩⟩)
    (fun y : Fin m → ℂ => ∏ e : Fin E,
      (prop2d z⁻¹ y (permExtFwd (Equiv.swap 0 3) (src e))
        (permExtFwd (Equiv.swap 0 3) (dst e)) (isHol e)) ^ (wt e))
  rw [hcov]
  let s : Set (Fin m → ℂ) := { x | ∀ i : Fin m, x i ≠ 0 }
  have hs_null : volume sᶜ = 0 := by
    have hsub : sᶜ ⊆ ⋃ i : Fin m, (fun x : Fin m → ℂ => x i) ⁻¹' {(0 : ℂ)} := by
      intro x hx
      simp only [s, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_not] at hx
      rcases hx with ⟨i, hi⟩
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    exact measure_mono_null hsub (measure_iUnion_null fun i =>
      measure_pi_eval_preimage_eq_zero (measure_singleton (0 : ℂ)) i)
  symm
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr hs_null] with x hx
  have hxne : ∀ i : Fin m, x i ≠ 0 := by simpa [s] using hx
  let c : Fin 4 ⊕ Fin m → ℂ := fun u =>
    match u with
    | Sum.inl 0 => 1
    | Sum.inl 1 => 1
    | Sum.inl 2 => z
    | Sum.inl 3 => 1
    | Sum.inr i => x i
  have hc_ne : ∀ u : Fin 4 ⊕ Fin m, c u ≠ 0 := by
    intro u; cases u with
    | inl a => fin_cases a <;> simp [c, hz0]
    | inr i => exact hxne i
  have hprop_hol : ∀ u v : Fin 4 ⊕ Fin m, u ≠ v →
      prop2d z⁻¹ (fun i => (x i)⁻¹) (permExtFwd (Equiv.swap 0 3) u) (permExtFwd (Equiv.swap 0 3) v) true =
      ((-1 : ℂ) * c u * c v) * prop2d z x u v true := by
    have hs0 : Equiv.swap (0 : Fin 4) 3 0 = 3 := by decide
    have hs1 : Equiv.swap (0 : Fin 4) 3 1 = 1 := by decide
    have hs2 : Equiv.swap (0 : Fin 4) 3 2 = 2 := by decide
    have hs3 : Equiv.swap (0 : Fin 4) 3 3 = 0 := by decide
    have h03ne : (Sum.inl 0 : Fin 4 ⊕ Fin m) ≠ Sum.inl 3 := by simp
    intro u v huv
    have hpos_ne : ∀ w : Fin 4 ⊕ Fin m, w ≠ Sum.inl 0 → w ≠ Sum.inl 3 →
        pos2d z x w = c w ∧ pos2d z⁻¹ (fun i => (x i)⁻¹) (permExtFwd (Equiv.swap 0 3) w) = (c w)⁻¹ := by
      intro w hw0 hw3
      cases w with
      | inl a =>
        fin_cases a
        · exact absurd rfl hw0
        · simp [c, pos2d, permExtFwd, hs1]
        · simp [c, pos2d, permExtFwd, hs2]
        · exact absurd rfl hw3
      | inr i => simp [c, pos2d, permExtFwd]
    have hsw : ∀ w : Fin 4 ⊕ Fin m, w ≠ Sum.inl 0 → w ≠ Sum.inl 3 →
        permExtFwd (Equiv.swap 0 3) w ≠ Sum.inl 3 := by
      intro w hw0 hw3
      cases w with
      | inl a => fin_cases a <;> simp_all [permExtFwd, hs0, hs1, hs2, hs3]
      | inr i => simp [permExtFwd]
    have hc0 : c (Sum.inl 0) = 1 := rfl
    have hc3 : c (Sum.inl 3) = 1 := rfl
    by_cases hu0 : u = Sum.inl 0
    · subst hu0
      by_cases hv3 : v = Sum.inl 3
      · subst hv3; simp [prop2d, permExtFwd, hs0, hs3, hc0, hc3]
      · have hv0 : v ≠ Sum.inl 0 := huv.symm
        obtain ⟨hpv, _⟩ := hpos_ne v hv0 hv3
        have hcv := hc_ne v
        have hsw0 : permExtFwd (Equiv.swap 0 3) (Sum.inl 0 : Fin 4 ⊕ Fin m) = Sum.inl 3 := by
          simp [permExtFwd, hs0]
        unfold prop2d
        rw [hsw0]
        simp only [ite_true, h03ne, hv3, ite_false, hc0]
        rw [hpv]
        simp only [pos2d, zero_sub, inv_neg]
        field_simp [hcv]
    · by_cases hu3 : u = Sum.inl 3
      · subst hu3
        by_cases hv0 : v = Sum.inl 0
        · subst hv0; simp [prop2d, permExtFwd, hs0, hs3, hc0, hc3]
        · have hv3 : v ≠ Sum.inl 3 := huv.symm
          obtain ⟨_, hpv'⟩ := hpos_ne v hv0 hv3
          have hcv := hc_ne v
          have hswv := hsw v hv0 hv3
          have hsw3 : permExtFwd (Equiv.swap 0 3) (Sum.inl 3 : Fin 4 ⊕ Fin m) = Sum.inl 0 := by
            simp [permExtFwd, hs3]
          unfold prop2d
          rw [hsw3]
          simp only [ite_true, h03ne, hswv, ite_false, hc3]
          rw [hpv']
          simp only [pos2d, zero_sub, inv_neg, inv_inv]
          ring
      · by_cases hv0 : v = Sum.inl 0
        · subst hv0
          obtain ⟨hpu, _⟩ := hpos_ne u hu0 hu3
          have hcu := hc_ne u
          have hswu := hsw u hu0 hu3
          have hsw0 : permExtFwd (Equiv.swap 0 3) (Sum.inl 0 : Fin 4 ⊕ Fin m) = Sum.inl 3 := by
            simp [permExtFwd, hs0]
          unfold prop2d
          rw [hsw0]
          simp only [ite_true, hswu, hu3, h03ne, ite_false, hc0]
          rw [hpu]
          simp only [pos2d, sub_zero]
          field_simp [hcu]
        · by_cases hv3 : v = Sum.inl 3
          · subst hv3
            obtain ⟨_, hpu'⟩ := hpos_ne u hu0 hu3
            have hcu := hc_ne u
            have hswu := hsw u hu0 hu3
            have hsw3 : permExtFwd (Equiv.swap 0 3) (Sum.inl 3 : Fin 4 ⊕ Fin m) = Sum.inl 0 := by
              simp [permExtFwd, hs3]
            unfold prop2d
            rw [hsw3]
            simp only [ite_true, hswu, hu3, h03ne, ite_false, hc3]
            rw [hpu']
            simp only [pos2d, sub_zero, inv_inv]
            ring
          · obtain ⟨hpu, hpu'⟩ := hpos_ne u hu0 hu3
            obtain ⟨hpv, hpv'⟩ := hpos_ne v hv0 hv3
            have hcu := hc_ne u
            have hcv := hc_ne v
            have hswu := hsw u hu0 hu3
            have hswv := hsw v hv0 hv3
            simp only [prop2d, hswu, hswv, hu3, hv3, ite_false, ite_true, hpu, hpu', hpv, hpv']
            by_cases hceq : c u = c v
            · simp [hceq]
            · have hsub : c u - c v ≠ 0 := sub_ne_zero.mpr hceq
              have hisub : (c u)⁻¹ - (c v)⁻¹ ≠ 0 := by
                intro h; apply hceq; exact inv_injective (sub_eq_zero.mp h)
              field_simp [hcu, hcv, hsub, hisub]; ring
  have hprop_anti : ∀ u v : Fin 4 ⊕ Fin m, u ≠ v →
      prop2d z⁻¹ (fun i => (x i)⁻¹) (permExtFwd (Equiv.swap 0 3) u) (permExtFwd (Equiv.swap 0 3) v) false =
      ((-1 : ℂ) * star (c u) * star (c v)) * prop2d z x u v false := by
    intro u v huv
    have hconj_prop : ∀ (w : ℂ) (y : Fin m → ℂ) (a b : Fin 4 ⊕ Fin m),
        prop2d w y a b false = star (prop2d w y a b true) := by
      intro w y a b
      unfold prop2d
      by_cases ha : a = Sum.inl 3
      · simp [ha]
      · by_cases hb : b = Sum.inl 3
        · simp [ha, hb]
        · simp [ha, hb, star_sub, star_inv₀]
    rw [hconj_prop, hconj_prop, hprop_hol u v huv]
    simp [star_mul, mul_comm, mul_assoc]
  have hedge : ∀ e : Fin E,
      (prop2d z⁻¹ (fun i => (x i)⁻¹) (permExtFwd (Equiv.swap 0 3) (src e))
        (permExtFwd (Equiv.swap 0 3) (dst e)) (isHol e)) ^ (wt e) =
      (-1 : ℂ) ^ (wt e) *
      ((if isHol e then c (src e) else star (c (src e))) ^ (wt e) *
       (if isHol e then c (dst e) else star (c (dst e))) ^ (wt e)) *
      (prop2d z x (src e) (dst e) (isHol e)) ^ (wt e) := by
    intro e
    cases hb : isHol e
    · rw [hprop_anti (src e) (dst e) (hc.1 e)]
      simp only [Bool.false_eq_true, ite_false, mul_zpow]
      ring
    · rw [hprop_hol (src e) (dst e) (hc.1 e)]
      simp only [ite_true, mul_zpow]
      ring
  refine Eq.trans ?_ (by rfl)
  have hprod_edge :
      ∏ e : Fin E,
        prop2d z⁻¹ (fun i => (x i)⁻¹) (permExtFwd (Equiv.swap 0 3) (src e))
          (permExtFwd (Equiv.swap 0 3) (dst e)) (isHol e) ^ wt e =
      (∏ e : Fin E, (-1 : ℂ) ^ wt e) *
      ((∏ e : Fin E, (if isHol e then c (src e) else star (c (src e))) ^ wt e) *
       (∏ e : Fin E, (if isHol e then c (dst e) else star (c (dst e))) ^ wt e)) *
      (∏ e : Fin E, prop2d z x (src e) (dst e) (isHol e) ^ wt e) := by
    refine (Finset.prod_congr rfl fun e _ => hedge e).trans ?_
    simp only [Finset.prod_mul_distrib]
  rw [hprod_edge]
  have hsign : ∏ e : Fin E, (-1 : ℂ) ^ (wt e) = 1 :=
    prod_neg_one_zpow_even Finset.univ wt (by rw [completed2d_sum_wt_all hc]; exact ⟨(m : ℤ), by ring⟩)
  have hcv_prod :
      (∏ e : Fin E, (if isHol e then c (src e) else star (c (src e))) ^ (wt e)) *
      (∏ e : Fin E, (if isHol e then c (dst e) else star (c (dst e))) ^ (wt e)) =
      (∏ i : Fin m, (x i) ^ (2 : ℤ)) * (∏ i : Fin m, (star (x i)) ^ (2 : ℤ)) := by
    have hsplit : ∀ b : Bool, ∀ fn : Fin 4 ⊕ Fin m → ℂ, (∀ v, fn v ≠ 0) →
        (∏ e : Fin E, if isHol e = b then fn (src e) ^ (wt e) * fn (dst e) ^ (wt e) else 1) =
        ∏ i : Fin m, fn (Sum.inr i) ^ (2 : ℤ) := by
      intro b fn hfn
      have h1 : ∀ e : Fin E,
          (if isHol e = b then fn (src e) ^ (wt e) * fn (dst e) ^ (wt e) else 1) =
          ∏ v : Fin 4 ⊕ Fin m, fn v ^ (if isHol e = b ∧ (src e = v ∨ dst e = v) then wt e else 0) := by
        intro e
        by_cases hb : isHol e = b
        · have hne : src e ≠ dst e := hc.1 e
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (src e))]
          have hdm : dst e ∈ Finset.univ.erase (src e) :=
            Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
          rw [← Finset.mul_prod_erase _ _ hdm]
          have hone : ∏ v ∈ (Finset.univ.erase (src e)).erase (dst e),
              fn v ^ (if isHol e = b ∧ (src e = v ∨ dst e = v) then wt e else 0) = 1 := by
            refine Finset.prod_eq_one fun v hv => ?_
            have h1 : v ≠ dst e := (Finset.mem_erase.mp hv).1
            have h2 : v ≠ src e := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
            simp [h1.symm, h2.symm]
          rw [hone, mul_one]; simp [hb]
        · simp [hb]
      simp_rw [h1]
      rw [Finset.prod_comm]
      have h2 : ∀ v : Fin 4 ⊕ Fin m,
          (∏ e : Fin E, fn v ^ (if isHol e = b ∧ (src e = v ∨ dst e = v) then wt e else 0)) =
          fn v ^ (∑ e : Fin E, if isHol e = b ∧ (src e = v ∨ dst e = v) then wt e else 0) := fun v =>
        prod_zpow_eq_zpow_sum Finset.univ (hfn v) _
      simp_rw [h2]
      rw [Fintype.prod_sum_type]
      have hleft : ∏ a : Fin 4, fn (Sum.inl a) ^
          (∑ e : Fin E, if isHol e = b ∧ (src e = Sum.inl a ∨ dst e = Sum.inl a) then wt e else 0) = 1 := by
        refine Finset.prod_eq_one fun a _ => ?_
        cases b
        · rw [(hc.2.2 a).2, zpow_zero]
        · rw [(hc.2.2 a).1, zpow_zero]
      rw [hleft, one_mul]
      refine Finset.prod_congr rfl fun i _ => ?_
      cases b
      · rw [(hc.2.1 i).2]
      · rw [(hc.2.1 i).1]
    have hcomb :
        (∏ e : Fin E, (if isHol e then c (src e) else star (c (src e))) ^ (wt e)) *
        (∏ e : Fin E, (if isHol e then c (dst e) else star (c (dst e))) ^ (wt e)) =
        (∏ e : Fin E, if isHol e = true then c (src e) ^ (wt e) * c (dst e) ^ (wt e) else 1) *
        (∏ e : Fin E, if isHol e = false then star (c (src e)) ^ (wt e) * star (c (dst e)) ^ (wt e) else 1) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ => ?_
      cases isHol e <;> simp
    rw [hcomb, hsplit true c hc_ne, hsplit false (fun v => star (c v)) (fun v => star_ne_zero.mpr (hc_ne v))]
  have hdet_prod : ((∏ i : Fin m, |(f' (x i)).det| : ℝ) : ℂ) *
      ((∏ i : Fin m, (x i) ^ (2 : ℤ)) * (∏ i : Fin m, (star (x i)) ^ (2 : ℤ))) = 1 := by
    have h1 : ∀ i : Fin m, |(f' (x i)).det| = ‖x i‖ ^ (-4 : ℤ) := fun i =>
      complex_inv_abs_det (hxne i)
    simp_rw [h1]
    push_cast
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    have hxi := hxne i
    have hnorm : ((‖x i‖ : ℂ) ^ (-4 : ℤ)) = ((x i * star (x i)) ^ 2)⁻¹ := by
      have hxx : x i * star (x i) = ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hxx, zpow_neg]
      change ((‖x i‖ : ℂ) ^ (4 : ℕ))⁻¹ = ((((‖x i‖ ^ 2 : ℝ) : ℂ)) ^ 2)⁻¹
      push_cast; ring_nf
    rw [hnorm, zpow_ofNat, zpow_ofNat]
    field_simp [hxi, star_ne_zero.mpr hxi]
  rw [hsign, one_mul, hcv_prod, Complex.real_smul]
  calc ((∏ i : Fin m, |(f' (x i)).det| : ℝ) : ℂ) *
        ((∏ i : Fin m, x i ^ (2 : ℤ)) * (∏ i : Fin m, star (x i) ^ (2 : ℤ)) *
          ∏ e : Fin E, prop2d z x (src e) (dst e) (isHol e) ^ wt e)
      = (((∏ i : Fin m, |(f' (x i)).det| : ℝ) : ℂ) *
          ((∏ i : Fin m, x i ^ (2 : ℤ)) * (∏ i : Fin m, star (x i) ^ (2 : ℤ)))) *
        ∏ e : Fin E, prop2d z x (src e) (dst e) (isHol e) ^ wt e := by ring
    _ = ∏ e : Fin E, prop2d z x (src e) (dst e) (isHol e) ^ wt e := by rw [hdet_prod, one_mul]

theorem prove_claim_16 : claim_16 := by
  intro m E src dst isHol wt hc σ z hz0 hz1
  revert src dst hc z hz0 hz1
  refine perm_fin4_induction (fun σ =>
      ∀ (src dst : Fin E → Fin 4 ⊕ Fin m), IsCompleted2d src dst isHol wt →
      ∀ (z : ℂ), z ≠ 0 → z ≠ 1 →
        completedGraphFn2d src dst isHol wt z =
          completedGraphFn2d (fun e => permExtFwd σ (src e)) (fun e => permExtFwd σ (dst e))
            isHol wt (mobiusPhi σ z))
    ?_ ?_ ?_ ?_ σ
  · intro src dst _ z _ _
    simp [permExtFwd_one, mobiusPhi_one]
  · intro ρ ih src dst hc z hz0 hz1
    have hρz := mobiusPhi_ne_zero_one ρ hz0 hz1
    rw [ih src dst hc z hz0 hz1, mobiusPhi_gen_mul _ (Or.inl rfl) ρ hz0 hz1, mobiusPhi_swap01]
    simp_rw [permExtFwd_mul]
    exact completedGraphFn2d_swap01 (isCompleted2d_perm hc ρ)
  · intro ρ ih src dst hc z hz0 hz1
    have hρz := mobiusPhi_ne_zero_one ρ hz0 hz1
    rw [ih src dst hc z hz0 hz1, mobiusPhi_gen_mul _ (Or.inr (Or.inl rfl)) ρ hz0 hz1, mobiusPhi_swap03]
    simp_rw [permExtFwd_mul]
    exact completedGraphFn2d_swap03 (isCompleted2d_perm hc ρ) hρz.1
  · intro ρ ih src dst hc z hz0 hz1
    have hρz := mobiusPhi_ne_zero_one ρ hz0 hz1
    rw [ih src dst hc z hz0 hz1, mobiusPhi_gen_mul _ (Or.inr (Or.inr rfl)) ρ hz0 hz1, mobiusPhi_swap12]
    simp_rw [permExtFwd_mul]
    exact completedGraphFn2d_swap12 (isCompleted2d_perm hc ρ) hρz.1

end Audit.A3410

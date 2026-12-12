import Mathlib

set_option autoImplicit false

namespace Audit.A2598

open scoped BigOperators


abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def dset (P : Finset Plane) : Finset ℝ :=
  P.offDiag.image (fun pq => dist pq.1 pq.2)

noncomputable def fibers (P : Finset Plane) (r : ℝ) : Finset (Plane × Plane) :=
  P.offDiag.filter (fun pq => dist pq.1 pq.2 = r)

noncomputable def qset (P : Finset Plane) : Finset ((Plane × Plane) × (Plane × Plane)) :=
  ((P.product P).product (P.product P)).filter
    (fun q => dist q.1.1 q.1.2 = dist q.2.1 q.2.2 ∧ dist q.1.1 q.1.2 ≠ 0)

lemma qset_eq (P : Finset Plane) :
    qset P = (P.offDiag.product P.offDiag).filter
      (fun q => dist q.1.1 q.1.2 = dist q.2.1 q.2.2) := by
  ext q
  simp only [qset, Finset.mem_filter]
  aesop

lemma sum_fibers (P : Finset Plane) :
    ∑ r ∈ dset P, (fibers P r).card = P.offDiag.card := by
  symm
  exact Finset.card_eq_sum_card_fiberwise (s := P.offDiag) (t := dset P)
    (f := fun pq => dist pq.1 pq.2) (by
      intro pq hpq
      simp only [Finset.mem_coe, dset, Finset.mem_image]
      exact ⟨pq, hpq, rfl⟩)

lemma fiber_qset (P : Finset Plane) (r : ℝ) :
    (qset P).filter (fun q => dist q.1.1 q.1.2 = r) =
      (fibers P r).product (fibers P r) := by
  rw [qset_eq]
  ext q
  simp only [Finset.mem_filter, Finset.mem_product, fibers]
  aesop

lemma qset_card (P : Finset Plane) :
    (qset P).card = ∑ r ∈ dset P, (fibers P r).card * (fibers P r).card := by
  calc
    (qset P).card = ∑ r ∈ dset P, ((qset P).filter (fun q => dist q.1.1 q.1.2 = r)).card := by
      exact Finset.card_eq_sum_card_fiberwise (s := qset P) (t := dset P)
        (f := fun q => dist q.1.1 q.1.2) (by
          intro q hq
          simp only [Finset.mem_coe, dset, Finset.mem_image]
          refine ⟨q.1, ?_, rfl⟩
          rw [qset_eq] at hq
          exact (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1)
    _ = ∑ r ∈ dset P, (fibers P r).card * (fibers P r).card := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [fiber_qset]
      exact Finset.card_product _ _

lemma sum_fibers_real (P : Finset Plane) :
    ∑ r ∈ dset P, ((fibers P r).card : ℝ) = (P.card : ℝ)^2 - (P.card : ℝ) := by
  have h := sum_fibers P
  have hcast : ((∑ r ∈ dset P, (fibers P r).card : ℕ) : ℝ) =
      (P.card : ℝ)^2 - (P.card : ℝ) := by
    rw [h, Finset.offDiag_card]
    rw [Nat.cast_sub (by nlinarith [Nat.zero_le P.card] : P.card ≤ P.card * P.card)]
    push_cast
    ring
  simpa [Nat.cast_sum] using hcast

lemma qset_card_real (P : Finset Plane) :
    ((qset P).card : ℝ) = ∑ r ∈ dset P, ((fibers P r).card : ℝ)^2 := by
  have h := qset_card P
  have hcast : ((qset P).card : ℝ) =
      ((∑ r ∈ dset P, (fibers P r).card * (fibers P r).card : ℕ) : ℝ) := by
    exact congrArg (fun n : ℕ => (n : ℝ)) h
  rw [hcast]
  simp only [Nat.cast_sum, Nat.cast_mul]
  apply Finset.sum_congr rfl
  intro r hr
  ring

lemma offdiag_final (P : Finset Plane) :
    ((P.card : ℝ)^2 - (P.card : ℝ)) ^ 2 ≤
      ((dset P).card : ℝ) * ((qset P).card : ℝ) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (dset P)
    (fun r => ((fibers P r).card : ℝ)) (fun _ => (1 : ℝ))
  have hleft : ∑ r ∈ dset P, ((fibers P r).card : ℝ) * 1 =
      (P.card : ℝ)^2 - (P.card : ℝ) := by
    simpa using sum_fibers_real P
  have hright1 : ∑ r ∈ dset P, ((fibers P r).card : ℝ) ^ 2 = ((qset P).card : ℝ) := by
    exact (qset_card_real P).symm
  have hright2 : ∑ r ∈ dset P, (1 : ℝ) ^ 2 = ((dset P).card : ℝ) := by
    simp
  rw [hleft, hright1, hright2] at hcs
  simpa [mul_comm] using hcs

def claim_1 : Prop :=
  ∀ P : Finset Plane,
    ((dset P).card : ℝ) ≥
      (((P.card : ℝ)^4 - 2 * (P.card : ℝ)^3) / ((qset P).card : ℝ))

theorem prove_claim_1 : claim_1 := by
  intro P
  have hN : (0 : ℝ) ≤ (P.card : ℝ) := by positivity
  rw [ge_iff_le]
  by_cases hQ : ((qset P).card : ℝ) = 0
  · rw [hQ]
    simp
  · have hQpos : 0 < ((qset P).card : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm hQ)
    rw [div_le_iff₀ hQpos]
    have hmain := offdiag_final P
    have hbound : (P.card : ℝ)^4 - 2 * (P.card : ℝ)^3 ≤
        ((P.card : ℝ)^2 - (P.card : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg (P.card : ℝ)]
    nlinarith



abbrev Mot := { f : ℂ → ℂ // ∃ (a b : ℂ), ‖a‖ = 1 ∧ ∀ z, f z = a * z + b }

def claim_2 : Prop :=
  ∀ (P : Finset ℂ) (p1 p2 p3 p4 : ℂ),
    p1 ∈ P → p2 ∈ P → p3 ∈ P → p4 ∈ P →
    ‖p2 - p1‖ = ‖p4 - p3‖ → p1 ≠ p2 →
    ∃! g : Mot, g.1 p1 = p3 ∧ g.1 p2 = p4

theorem prove_claim_2 : claim_2 := by
  intro P p1 p2 p3 p4 hP1 hP2 hP3 hP4 h hp
  let a : ℂ := (p4 - p3) / (p2 - p1)
  let b : ℂ := p3 - a * p1
  have hp2 : p2 - p1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  have hp43 : p4 - p3 ≠ 0 := by
    intro hh
    have : ‖p4 - p3‖ = 0 := by rw [hh, norm_zero]
    have : ‖p2 - p1‖ = 0 := by rw [h, this]
    exact hp2 (norm_eq_zero.mp this)
  have ha : ‖a‖ = 1 := by
    dsimp [a]
    rw [norm_div, h]
    exact div_self (norm_ne_zero_iff.mpr hp43)
  let g : Mot := ⟨fun z : ℂ => a * z + b, ⟨a, b, ha, by intro z; rfl⟩⟩
  refine ⟨g, ?_, ?_⟩
  · constructor
    · dsimp [g, b]
      ring
    · dsimp [g, b, a]
      field_simp [hp2]
      ring
  · intro g' hg'
    apply Subtype.ext
    funext z
    rcases g'.2 with ⟨a', b', ha', hf'⟩
    dsimp [g]
    rw [hf' z]
    have ha'eq : a' = a := by
      have heq : a' * (p2 - p1) = p4 - p3 := by
        have e1 := hg'.1
        have e2 := hg'.2
        rw [hf' p1] at e1
        rw [hf' p2] at e2
        rw [← e2, ← e1]
        ring
      dsimp [a]
      rw [eq_div_iff hp2]
      exact heq
    rw [ha'eq]
    have hb'eq : b' = b := by
      have e1 := hg'.1
      rw [hf' p1] at e1
      rw [ha'eq] at e1
      dsimp [b]
      rw [← e1]
      ring
    rw [hb'eq]

def claim_3 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ P : Finset Plane, 2 ≤ P.card →
    ((dset P).card : ℝ) > C * (P.card : ℝ) / Real.log (P.card : ℝ)

end Audit.A2598

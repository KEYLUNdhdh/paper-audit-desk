import Mathlib
import Audit.A3538
import Audit.A3538s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3538s6

theorem solution : Audit.A3538.claim_6 ↔ Audit.A3538s6.claim_1 := by
  have hfold_sum : ∀ (xs : List ℝ) (a : ℝ), xs.foldl (fun s x => s + x) a = a + xs.sum := by
    intro xs a
    induction xs generalizing a with
    | nil => simp
    | cons y ys ih =>
      calc ((y :: ys).foldl (fun s x => s + x) a) = ys.foldl (fun s x => s + x) (a + y) := rfl
        _ = (a + y) + ys.sum := ih (a + y)
        _ = a + (y :: ys).sum := by simp only [List.sum_cons]; ring
  have hfold_prod : ∀ (xs : List ℝ) (a : ℝ), xs.foldl (fun p x => p * x) a = a * xs.prod := by
    intro xs a
    induction xs generalizing a with
    | nil => simp
    | cons y ys ih =>
      calc ((y :: ys).foldl (fun p x => p * x) a) = ys.foldl (fun p x => p * x) (a * y) := rfl
        _ = (a * y) * ys.prod := ih (a * y)
        _ = a * (y :: ys).prod := by simp only [List.prod_cons]; ring
  have hkey : ∀ xs : List ℝ, (∀ x ∈ xs, 2 ≤ x) → xs.sum ≤ xs.prod ∧ 1 ≤ xs.prod ∧ (xs ≠ [] → 2 ≤ xs.prod) := by
    intro xs
    induction xs with
    | nil =>
      intro _
      simp only [List.sum_nil, List.prod_nil]
      refine ⟨by norm_num, le_refl 1, ?_⟩
      intro h
      exact (h rfl).elim
    | cons a ys ih =>
      intro h
      have ha : 2 ≤ a := h a (by simp)
      have hys : ∀ x ∈ ys, 2 ≤ x := fun x hx => h x (List.mem_cons_of_mem a hx)
      obtain ⟨hS, hP1, hP2⟩ := ih hys
      have hprod2 : 2 ≤ a * ys.prod := by
        have hmul := mul_le_mul ha hP1 (by norm_num) (by linarith)
        simpa using hmul
      simp only [List.sum_cons, List.prod_cons]
      by_cases hy : ys = []
      · subst hy
        simp only [List.sum_nil, List.prod_nil, mul_one, add_zero]
        refine ⟨le_refl a, by linarith, ?_⟩
        intro _
        simpa using ha
      · have hP2' : 2 ≤ ys.prod := hP2 hy
        have hge1 : (1 : ℝ) ≤ (a - 1) * (ys.prod - 1) := by
          have hmul := mul_le_mul (show (1 : ℝ) ≤ a - 1 by linarith) (show (1 : ℝ) ≤ ys.prod - 1 by linarith) (by norm_num) (by linarith)
          simpa using hmul
        refine ⟨by nlinarith [hS, hge1], by linarith, ?_⟩
        intro _
        exact hprod2
  constructor
  · intro _
    unfold Audit.A3538s6.claim_1
    intro xs _ hge
    rw [hfold_sum xs 0, hfold_prod xs 1]
    simpa using (hkey xs hge).1
  · intro _
    unfold Audit.A3538.claim_6
    intro ι s x h
    classical
    have key : ∀ (t : Finset ι) (y : ι → ℝ), (∀ i ∈ t, 2 ≤ y i) → (∑ i ∈ t, y i) ≤ ∏ i ∈ t, y i ∧ 1 ≤ ∏ i ∈ t, y i ∧ (t ≠ ∅ → 2 ≤ ∏ i ∈ t, y i) := by
      intro t
      refine Finset.induction_on t ?_ ?_
      · intro y hy
        simp only [Finset.sum_empty, Finset.prod_empty]
        refine ⟨by norm_num, le_refl 1, ?_⟩
        intro hh
        exact (hh rfl).elim
      · intro a t ha ih y hy
        have ha2 : 2 ≤ y a := hy a (Finset.mem_insert_self a t)
        have hs : ∀ i ∈ t, 2 ≤ y i := fun i hi => hy i (Finset.mem_insert_of_mem hi)
        obtain ⟨hS, hP1, hP2⟩ := ih y hs
        have hprod2 : 2 ≤ y a * ∏ i ∈ t, y i := by
          have hmul := mul_le_mul ha2 hP1 (by norm_num) (by linarith)
          simpa using hmul
        rw [Finset.sum_insert ha, Finset.prod_insert ha]
        by_cases hse : t = ∅
        · subst hse
          simp only [Finset.sum_empty, Finset.prod_empty, mul_one, add_zero]
          refine ⟨le_refl (y a), by linarith, ?_⟩
          intro _
          simpa using ha2
        · have hP2' : 2 ≤ ∏ i ∈ t, y i := hP2 hse
          have hge1 : (1 : ℝ) ≤ (y a - 1) * ((∏ i ∈ t, y i) - 1) := by
            have hmul := mul_le_mul (show (1 : ℝ) ≤ y a - 1 by linarith) (show (1 : ℝ) ≤ (∏ i ∈ t, y i) - 1 by linarith) (by norm_num) (by linarith)
            simpa using hmul
          refine ⟨by nlinarith [hS, hge1], by linarith, ?_⟩
          intro _
          exact hprod2
    exact (key s x h).1

end Sub.S3538s6

import Mathlib
import Audit.A2450
import Audit.A2450s6

set_option autoImplicit false

namespace Sub.S2450s6

theorem solution : Audit.A2450.claim_6 ↔ Audit.A2450s6.claim_1 := by
  have hlist : ∀ xs : List ℝ, (∀ x ∈ xs, 2 ≤ x) →
      xs.sum ≤ xs.prod ∧ (xs ≠ [] → 2 ≤ xs.prod) := by
    intro xs
    induction xs with
    | nil =>
        intro _
        exact ⟨by simp, by simp⟩
    | cons a xs ih =>
        intro h
        have ha2 : 2 ≤ a := h a (by simp)
        have hxs : ∀ x ∈ xs, 2 ≤ x :=
          fun x hx => h x (by simp [hx])
        obtain ⟨hsum, hprod⟩ := ih hxs
        simp only [List.sum_cons, List.prod_cons]
        constructor
        · by_cases hxempty : xs = []
          · subst hxempty
            simp [ha2]
          · have hp2 : 2 ≤ xs.prod := hprod hxempty
            have hnn : (0 : ℝ) ≤ (a - 1) * (xs.prod - 2) :=
              mul_nonneg (by linarith) (by linarith)
            nlinarith
        · intro _
          by_cases hxempty : xs = []
          · subst hxempty
            simpa using ha2
          · have hp2 : 2 ≤ xs.prod := hprod hxempty
            have hnn : (0 : ℝ) ≤ (a - 1) * xs.prod :=
              mul_nonneg (by linarith) (by linarith)
            nlinarith
  have hfoldsum : ∀ (xs : List ℝ) (init : ℝ),
      xs.foldl (fun s x => s + x) init = init + xs.sum := by
    intro xs
    induction xs with
    | nil =>
        intro init
        simp
    | cons a xs ih =>
        intro init
        simp only [List.foldl_cons, List.sum_cons]
        rw [ih]
        ring
  have hfoldprod : ∀ (xs : List ℝ) (init : ℝ),
      xs.foldl (fun p x => p * x) init = init * xs.prod := by
    intro xs
    induction xs with
    | nil =>
        intro init
        simp
    | cons a xs ih =>
        intro init
        simp only [List.foldl_cons, List.prod_cons]
        rw [ih]
        ring
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · intro xs _ hx
    rw [hfoldsum xs 0, hfoldprod xs 1]
    simpa using (hlist xs hx).1
  · intro ι s x hx
    classical
    have key : ∀ t : Finset ι, (∀ i ∈ t, 2 ≤ x i) →
        (∑ i ∈ t, x i) ≤ ∏ i ∈ t, x i ∧ (t.Nonempty → 2 ≤ ∏ i ∈ t, x i) := by
      intro t
      induction t using Finset.induction with
      | empty =>
          intro _
          exact ⟨by simp, by simp⟩
      | insert a s ha ih =>
          intro hx
          have ha2 : 2 ≤ x a := hx a (Finset.mem_insert_self a s)
          have hxs : ∀ i ∈ s, 2 ≤ x i :=
            fun i hi => hx i (Finset.mem_insert_of_mem hi)
          obtain ⟨hsum, hprod⟩ := ih hxs
          rw [Finset.sum_insert ha, Finset.prod_insert ha]
          constructor
          · by_cases hsempty : s = ∅
            · subst hsempty
              simp [ha2]
            · have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hsempty
              have hp2 : 2 ≤ ∏ i ∈ s, x i := hprod hne
              have hnn : (0 : ℝ) ≤ (x a - 1) * ((∏ i ∈ s, x i) - 2) :=
                mul_nonneg (by linarith) (by linarith)
              nlinarith
          · intro _
            by_cases hsempty : s = ∅
            · subst hsempty
              simpa using ha2
            · have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hsempty
              have hp2 : 2 ≤ ∏ i ∈ s, x i := hprod hne
              have hnn : (0 : ℝ) ≤ (x a - 1) * (∏ i ∈ s, x i) :=
                mul_nonneg (by linarith) (by linarith)
              nlinarith
    exact (key s hx).1

end Sub.S2450s6

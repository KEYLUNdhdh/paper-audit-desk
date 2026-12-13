import Mathlib
import Audit.A3064
import Audit.A3064s15

set_option autoImplicit false

namespace Sub.S3064s15

theorem solution : Audit.A3064.claim_15 ↔ Audit.A3064s15.claim_1 := by
  have h15 : ¬ Audit.A3064.claim_15 := by
    intro hclaim
    let A : ℕ → ℕ → ℂ := fun n k => if (n, k) = (0, 1) then 1 else 0
    have hA : ∀ n k, A n k = if (n, k) = (0, 1) then (1 : ℂ) else 0 := fun n k => rfl
    have hsum : Summable (Function.uncurry A) := by
      have hh : HasSum (fun p : ℕ × ℕ => if p = (0, 1) then (1 : ℂ) else 0) 1 :=
        hasSum_ite_eq (0, 1) 1
      have heq : Function.uncurry A =
          fun p : ℕ × ℕ => if p = (0, 1) then (1 : ℂ) else 0 := by
        funext p
        obtain ⟨n, k⟩ := p
        rfl
      rw [heq]
      exact hh.summable
    have heq := hclaim A hsum
    have hL : (∑' n : ℕ, ∑' k : ℕ, A n k) = 1 := by
      have hinner : ∀ n, (∑' k, A n k) = if n = 0 then (1 : ℂ) else 0 := by
        intro n
        by_cases hn : n = 0
        · subst hn
          simp [hA]
        · simp [hA, hn]
      simp [hinner]
    have hR : (∑' n : ℕ, ∑ k ∈ Finset.range (n / 2 + 1), A n (n - 2 * k)) = 0 := by
      have hzero : ∀ n, (∑ k ∈ Finset.range (n / 2 + 1), A n (n - 2 * k)) = 0 := by
        intro n
        apply Finset.sum_eq_zero
        intro k _
        rw [hA]
        apply if_neg
        intro hpair
        have h1 := congrArg Prod.fst hpair
        have h2 := congrArg Prod.snd hpair
        simp at h1 h2
        subst h1
        simp at h2
      simp [hzero]
    rw [hL, hR] at heq
    exact one_ne_zero heq
  have h1n : ¬ Audit.A3064s15.claim_1 := by
    intro hclaim
    let A : ℕ → ℕ → ℝ := fun n k => if k = 0 then 1 else 0
    have hA : ∀ n k, A n k = if k = 0 then (1 : ℝ) else 0 := fun n k => rfl
    have hhas : ∀ n, HasSum (fun k => A n k) 1 := by
      intro n
      have hh : HasSum (fun k : ℕ => if k = 0 then (1 : ℝ) else 0) 1 :=
        hasSum_ite_eq 0 1
      simpa [hA] using hh
    have h : ∀ n, ∃ s : ℝ, HasSum (fun k => A n k) s := fun n => ⟨1, hhas n⟩
    obtain ⟨L, R, hL, hR, heqLR⟩ := hclaim A h
    have hinner : ∀ n, Audit.A3064s15.innerSum A h n = 1 := by
      intro n
      unfold Audit.A3064s15.innerSum
      have spec := Classical.choose_spec (h n)
      exact spec.unique (hhas n)
    have hconst : HasSum (fun n : ℕ => (1 : ℝ)) L := by
      have he : (fun n => Audit.A3064s15.innerSum A h n) = fun n : ℕ => (1 : ℝ) :=
        funext hinner
      rw [he] at hL
      exact hL
    have ht0 := hconst.summable.tendsto_cofinite_zero
    have ht1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ)) Filter.cofinite (nhds 1) :=
      tendsto_const_nhds
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique ht1 ht0
    exact one_ne_zero h10
  exact ⟨fun hh => (h15 hh).elim, fun hh => (h1n hh).elim⟩

end Sub.S3064s15

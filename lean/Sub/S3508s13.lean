import Mathlib
import Audit.A3508
import Audit.A3508s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3508s13

theorem solution : Audit.A3508.claim_13 ↔ Audit.A3508s13.claim_1 := by
  have hperm : ∀ n : ℕ, Audit.A3508.permSet n (ZMod 2) = Audit.A3508s13.permSet n := by
    intro n
    ext M
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨σ, fun i j => rfl⟩
    · rintro ⟨σ, hσ⟩
      exact ⟨σ, Matrix.ext fun i j => (hσ i j).symm⟩
  have hgen : ∀ (n : ℕ) (u : Fin n → ZMod 2),
      (Submonoid.closure (Audit.A3508.permSet n (ZMod 2) ∪
        {Audit.A3508.transvectionPrintedMat u}) :
        Set (Matrix (Fin n) (Fin n) (ZMod 2))) = Audit.A3508s13.generatedSet n u := by
    intro n u
    have ht : Audit.A3508.transvectionPrintedMat u = Audit.A3508s13.transvection n u := rfl
    rw [hperm n, ht]
    ext M
    constructor
    · intro hM
      induction hM using Submonoid.closure_induction with
      | mem x hx =>
        refine ⟨[x], ?_, by simp⟩
        intro y hy
        simp only [List.mem_singleton] at hy
        subst hy
        exact hx
      | one =>
        exact ⟨[], by simp, by simp⟩
      | mul x y hx hy ihx ihy =>
        obtain ⟨lx, hlx, rfl⟩ := ihx
        obtain ⟨ly, hly, rfl⟩ := ihy
        refine ⟨lx ++ ly, ?_, ?_⟩
        · rw [List.forall_mem_append]
          exact ⟨hlx, hly⟩
        · rw [List.prod_append]
    · rintro ⟨l, hl, rfl⟩
      have hl' : ∀ x ∈ l, x ∈ Submonoid.closure
          (Audit.A3508s13.permSet n ∪ {Audit.A3508s13.transvection n u}) :=
        fun x hx => Submonoid.subset_closure (hl x hx)
      exact Submonoid.list_prod_mem _ hl'
  constructor
  · intro h n hn u hu
    have h1 := h n u hn hu
    rw [hgen n u] at h1
    exact h1
  · intro h n u hn hu
    have h1 := h n hn u hu
    rw [hgen n u]
    exact h1

end Sub.S3508s13

import Mathlib
import Audit.A3422
import Audit.A3422s21

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3422s21

theorem solution : Audit.A3422.claim_21 ↔ Audit.A3422s21.claim_1 := by
  have h21 : Audit.A3422.claim_21 := by
    refine ⟨?_, ?_⟩
    · intro L Δ _
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro k hk i arity rel rows hrows
        simpa using hrows i
      · intro k hk m hm f gs hf hgs arity rel rows hrows
        exact hf rel (fun i j => gs i (fun i' => rows i' j)) (fun i => hgs i rel rows hrows)
      · intro k hk g hg arity rel rows hrows
        classical
        obtain ⟨h, hh, hagree⟩ := hg (Finset.univ.image (fun j i => rows i j))
        have heq : (fun j => g (fun i => rows i j)) = (fun j => h (fun i => rows i j)) :=
          funext fun j => (hagree _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)).symm
        rw [heq]
        exact hh rel rows hrows
    · intro D F r Rset hF k hk g hg
      have hC : Audit.A3422.IsClosedClone (fun k hk => {f | Audit.A3422.Preserves f Rset}) := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro k hk i rows hrows
          simpa using hrows i
        · intro k hk m hm f gs hf hgs rows hrows
          exact hf (fun i j => gs i (fun i' => rows i' j)) (fun i => hgs i rows hrows)
        · intro k hk g hg rows hrows
          classical
          obtain ⟨h, hh, hagree⟩ := hg (Finset.univ.image (fun j i => rows i j))
          have heq : (fun j => g (fun i => rows i j)) = (fun j => h (fun i => rows i j)) :=
            funext fun j => (hagree _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)).symm
          rw [heq]
          exact hh rows hrows
      have hsub : Audit.A3422.OpSubset F (fun k hk => {f | Audit.A3422.Preserves f Rset}) := by
        intro k hk f hf
        exact hF k hk f hf
      exact hg _ hC hsub
  have h1 : Audit.A3422s21.claim_1 := by
    intro D ΔR R F hF
    have hclosed : ∀ E : ∀ k : Nat, Set (Fin k → D), Audit.A3422s21.isClosedClone (Audit.A3422s21.polClone E) := by
      intro E
      refine ⟨?_, ?_, ?_⟩
      · intro n i k rows hrows
        simpa using hrows i
      · intro m n f hf g hg k rows hrows
        exact hf k (fun i j => g i (fun i' => rows i' j)) (fun i => hg i k rows hrows)
      · intro n g hg k rows hrows
        obtain ⟨h, hh, hagree⟩ := hg (Set.range (fun j i => rows i j)) (Set.finite_range _)
        have heq : (fun j => g (fun i => rows i j)) = (fun j => h (fun i => rows i j)) :=
          funext fun j => (hagree _ ⟨j, rfl⟩).symm
        rw [heq]
        exact hh k rows hrows
    have hcΔ := hclosed ΔR
    refine ⟨hcΔ.1, hcΔ.2.1, hcΔ, ?_⟩
    intro n f hf k
    have hsub : ∀ t : Nat, F t ⊆ Audit.A3422s21.polClone R t := by
      intro t x hx k
      exact hF t x hx k
    exact hf _ hsub (hclosed R) k
  exact ⟨fun _ => h1, fun _ => h21⟩

end Sub.S3422s21

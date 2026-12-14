import Mathlib
import Audit.A3422
import Audit.A3422s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3422s15

theorem solution : Audit.A3422.claim_15 ↔ Audit.A3422s15.claim_1 := by
  classical
  constructor
  · intro _ D Rel
    refine ⟨?_, ?_, ?_⟩
    · intro f hf g hg n a ha
      exact hf n (g ∘ a) (hg n a ha)
    · intro n a ha
      exact ha
    · intro f hf n a ha
      obtain ⟨g, hg, hga⟩ := hf (Finset.univ.image a)
      have h_eq : g ∘ a = f ∘ a := by
        ext i
        exact hga (a i) (Finset.mem_image_of_mem a (Finset.mem_univ i))
      rw [← h_eq]
      exact hg n a ha
  · intro _ L Δ _
    refine ⟨?_, ?_, ?_⟩
    · intro r R t ht
      exact ht
    · intro f hf g hg r R t ht
      exact hf R (fun i => g (t i)) (hg R t ht)
    · intro g hg r R t ht
      obtain ⟨h, hh, hht⟩ := hg (Finset.univ.image t)
      have h_eq : (fun i => h (t i)) = (fun i => g (t i)) := by
        ext i
        exact hht (t i) (Finset.mem_image_of_mem t (Finset.mem_univ i))
      rw [← h_eq]
      exact hh R t ht

end Sub.S3422s15

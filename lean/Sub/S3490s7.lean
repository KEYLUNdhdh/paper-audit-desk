import Mathlib
import Audit.A3490
import Audit.A3490s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3490s7

lemma additiveEnergy_eq_quadCount {N : ℕ} (m : ℕ) (Δ : Finset (Fin N → ZMod 3)) :
    Audit.A3490.additiveEnergy m Δ = Audit.A3490s7.quadCount Δ m := by
  unfold Audit.A3490.additiveEnergy Audit.A3490s7.quadCount
  refine Finset.card_bij (fun tup _ => (fun i => (tup.1 i).1, fun i => (tup.2 i).1)) ?_ ?_ ?_
  · intro tup htup
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htup ⊢
    exact ⟨fun i => (tup.1 i).2, fun i => (tup.2 i).2, htup⟩
  · intro tup₁ _ tup₂ _ h
    exact Prod.ext
      (funext fun i => Subtype.ext (congr_fun (congr_arg Prod.fst h) i))
      (funext fun i => Subtype.ext (congr_fun (congr_arg Prod.snd h) i))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨(fun i => ⟨p.1 i, hp.1 i⟩, fun i => ⟨p.2 i, hp.2.1 i⟩), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hp.2.2

theorem solution : Audit.A3490.claim_7 ↔ Audit.A3490s7.claim_1 := by
  constructor
  · intro h N D m hm
    obtain ⟨h1, h2⟩ := h N D m
    simp only [additiveEnergy_eq_quadCount] at h1 h2
    exact ⟨h1 hm, h2⟩
  · intro h N Δ m
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · have h1 := (h N Δ m hm).1
      simpa only [additiveEnergy_eq_quadCount] using h1
    · have h2 := (h N Δ m (by omega)).2 hm
      simpa only [additiveEnergy_eq_quadCount] using h2

end Sub.S3490s7

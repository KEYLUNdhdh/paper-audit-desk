import Mathlib
import Audit.A2660
import Audit.A2660s1

set_option autoImplicit false

namespace Sub.S2660s1

theorem solution : Audit.A2660.claim_1 ↔ Audit.A2660s1.claim_1 := by
  have hmin : ∀ (n d : ℕ) (H : Finset (Finset (Fin n))),
      Audit.A2660.minDeg d H = Audit.A2660s1.deltaD d H := by
    intro n d H
    unfold Audit.A2660.minDeg Audit.A2660s1.deltaD
    congr 1
    ext t
    constructor
    · rintro ⟨S, hS, ht⟩
      exact ⟨S, (Finset.mem_powersetCard.mp hS).2, ht.symm⟩
    · rintro ⟨S, hcard, ht⟩
      exact ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hcard⟩, ht.symm⟩
  have hnu : ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
      Audit.A2660.nuStar H = Audit.A2660s1.nuStar H := by
    intro n H
    unfold Audit.A2660.nuStar Audit.A2660s1.nuStar
    congr 1
    ext t
    constructor
    · rintro ⟨w, hw, ht⟩
      exact ⟨w, hw.1, hw.2, ht.symm⟩
    · rintro ⟨w, hw1, hw2, ht⟩
      exact ⟨w, ⟨hw1, hw2⟩, ht.symm⟩
  have hf : ∀ (k n d : ℕ) (s : ℝ),
      Audit.A2660.f_d k n d s = Audit.A2660s1.fparam d k n s := by
    intro k n d s
    unfold Audit.A2660.f_d Audit.A2660s1.fparam
    congr 1
    ext m
    constructor
    · intro hm H hH hmle
      have hmleA : m ≤ Audit.A2660.minDeg d H := by
        rw [hmin n d H]
        exact hmle
      have hres := hm H hH hmleA
      rw [hnu n H] at hres
      exact hres
    · intro hm H hH hmle
      have hmleB : m ≤ Audit.A2660s1.deltaD d H := by
        rw [← hmin n d H]
        exact hmle
      have hres := hm H hH hmleB
      rw [← hnu n H] at hres
      exact hres
  unfold Audit.A2660.claim_1 Audit.A2660s1.claim_1
  constructor
  · intro h k d n hk hd1 hdk hkn
    have hres := h k d n hk hd1 hdk hkn
    rw [hf k n d ((n : ℝ) / (k : ℝ)),
      hf (k - d) (n - d) 0 ((n : ℝ) / (k : ℝ))] at hres
    exact hres
  · intro h k d n hk hd1 hdk hkn
    have hres := h k d n hk hd1 hdk hkn
    rw [← hf k n d ((n : ℝ) / (k : ℝ)),
      ← hf (k - d) (n - d) 0 ((n : ℝ) / (k : ℝ))] at hres
    exact hres

end Sub.S2660s1

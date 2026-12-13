import Mathlib
import Audit.A2889
import Audit.A2889s17

set_option autoImplicit false

namespace Sub.S2889s17

theorem solution : Audit.A2889.claim_17 ↔ Audit.A2889s17.claim_1 := by
  have hPP : ∀ q : ℕ, IsPrimePow q ↔ Audit.A2889s17.IsPrimePowNat q := by
    intro q
    rw [isPrimePow_nat_iff]
    constructor
    · rintro ⟨p, e, hp, he, h⟩
      exact ⟨p, e, hp, he, h.symm⟩
    · rintro ⟨p, e, hp, he, h⟩
      exact ⟨p, e, hp, he, h.symm⟩
  have hGRS : ∀ {F : Type} [Field F] {n : ℕ} (γ w : Fin n → F) (k : ℕ),
      Audit.A2889s17.GRS γ w k = Audit.A2889.grs k γ w := by
    intro F _ n γ w k
    unfold Audit.A2889s17.GRS Audit.A2889.grs Audit.A2889.vand
    rfl
  have hlin : ∀ {F : Type} [Field F] {n : ℕ} (q : ℕ) (u x : Fin n → F),
      Audit.A2889s17.hermLin q u x = ∑ i, (u i) ^ q * x i := by
    intro F _ n q u x
    simp [Audit.A2889s17.hermLin]
  have hHerm : ∀ {F : Type} [Field F] {n : ℕ} (q : ℕ) (C : Submodule F (Fin n → F)),
      Audit.A2889s17.hermOrth q C = Audit.A2889.dual q C := by
    intro F _ n q C
    ext x
    have hxmem : x ∈ Audit.A2889s17.hermOrth q C ↔
        ∀ u ∈ C, ∑ i, (u i) ^ q * x i = 0 := by
      simp [Audit.A2889s17.hermOrth, hlin]
    have hymem : x ∈ Audit.A2889.dual q C ↔
        ∀ u ∈ C, ∑ i, x i * (u i) ^ q = 0 := Iff.rfl
    rw [hxmem, hymem]
    constructor
    · intro h u hu
      rw [← h u hu]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · intro h u hu
      rw [← h u hu]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hHull : ∀ {F : Type} [Field F] {n : ℕ} (q : ℕ) (γ w : Fin n → F) (k : ℕ),
      Audit.A2889s17.hullDimGRS q γ w k = Audit.A2889.hdim q (Audit.A2889.grs k γ w) := by
    intro F _ n q γ w k
    unfold Audit.A2889s17.hullDimGRS Audit.A2889.hdim
    rw [hGRS, hHerm]
  have hSeqEq : ∀ {F : Type} [Field F] {n : ℕ} (q : ℕ) (γ w : Fin n → F) (k : ℕ),
      Audit.A2889.hSeq q γ w k = (Audit.A2889s17.hullDimGRS q γ w k : ℤ) := by
    intro F _ n q γ w k
    unfold Audit.A2889.hSeq
    rw [hHull]
  constructor
  · intro hA q r n hq2 hqPP hr1 hr2 hcop hn K hKf hKt hcard
    have hPPq : IsPrimePow q := (hPP q).mpr hqPP
    have halph : Audit.A2889.alphabet K (q ^ 2) := ⟨hPPq.pow (by decide), hcard⟩
    obtain ⟨γ, w, hnodes, hsteps⟩ := hA q n r K hPPq hq2 halph ⟨hr1, hr2, hn⟩ hcop
    obtain ⟨h0, hall⟩ := hsteps
    refine ⟨γ, w, hnodes.1, hnodes.2, ?_, ?_⟩
    · rw [hSeqEq] at h0
      exact_mod_cast h0
    · intro k hk1 hkn
      obtain ⟨i, hi0, hi1, hi2, hA1, hB1, hC1⟩ := hall k hk1 hkn
      refine ⟨i, hi0, hi1, hi2, ?_, ?_, ?_⟩
      · intro hk
        have h := hA1 hk
        rw [hSeqEq, hSeqEq] at h
        exact h
      · rintro ⟨h1, h2⟩
        have h := hB1 h1 h2
        rw [hSeqEq, hSeqEq] at h
        exact h
      · rintro ⟨h1, h2⟩
        have h := hC1 h1 h2
        rw [hSeqEq, hSeqEq] at h
        exact h
  · intro hB q n r F hFf hFt hqPP hq2 halph hlen hcop
    obtain ⟨γ, w, hγ, hw, h0, hall⟩ :=
      hB q r n hq2 ((hPP q).mp hqPP) hlen.1 hlen.2.1 hcop hlen.2.2 F halph.2
    refine ⟨γ, w, ⟨hγ, hw⟩, ?_, ?_⟩
    · rw [hSeqEq]
      exact_mod_cast h0
    · intro k hk1 hkn
      obtain ⟨i, hi0, hi1, hi2, hA1, hB1, hC1⟩ := hall k hk1 hkn
      refine ⟨i, hi0, hi1, hi2, ?_, ?_, ?_⟩
      · intro hk
        rw [hSeqEq, hSeqEq]
        exact hA1 hk
      · intro h1 h2
        rw [hSeqEq, hSeqEq]
        exact hB1 ⟨h1, h2⟩
      · intro h1 h2
        rw [hSeqEq, hSeqEq]
        exact hC1 ⟨h1, h2⟩

end Sub.S2889s17

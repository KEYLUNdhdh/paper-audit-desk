import Mathlib
import Audit.A2573
import Audit.A2573s9

set_option autoImplicit false

namespace Sub.S2573s9

theorem solution : Audit.A2573.claim_9 ↔ Audit.A2573s9.claim_1 := by
  have hpair : ∀ p q r : Bool, Audit.A2573.pairCl p q r ↔ ((p || q || r) = true ∧ ((!p) || (!q) || (!r)) = true) := by
    intro p q r
    cases p <;> cases q <;> cases r <;> simp [Audit.A2573.pairCl]
  have hswap : ∀ p q r : Bool, Audit.A2573.pairCl p q r ↔ Audit.A2573.pairCl (!p) (!q) (!r) := by
    intro p q r
    cases p <;> cases q <;> cases r <;> simp [Audit.A2573.pairCl]
  have hFn : ∀ (n : ℕ) (f : ℕ → Bool), Audit.A2573.Fn n f ↔ Audit.A2573s9.SatisfiesFn n f := by
    intro n f
    constructor
    · intro h a b c habs hpy
      obtain ⟨ha1, ha2, hb1, hb2, hc1, hc2⟩ := habs
      have hpy2 : a ^ 2 + b ^ 2 = c ^ 2 := hpy
      have htrip : Audit.A2573.Trip n a b c := ⟨⟨by omega, by omega, by omega, hpy2⟩, ha2, hb2, hc2⟩
      exact (hpair (f a) (f b) (f c)).mp (h a b c htrip)
    · intro h a b c htrip
      obtain ⟨⟨ha, hb, hc, hpy⟩, ha2, hb2, hc2⟩ := htrip
      have hpy2 : Audit.A2573s9.PythagTriple a b c := hpy
      exact (hpair (f a) (f b) (f c)).mpr (h a b c ⟨by omega, ha2, by omega, hb2, by omega, hc2⟩ hpy2)
  have hflipFn : ∀ (n : ℕ) (f : ℕ → Bool), Audit.A2573.Fn n f ↔ Audit.A2573.Fn n (fun i => !(f i)) := by
    intro n f
    constructor
    · intro h a b c htrip
      exact (hswap (f a) (f b) (f c)).mp (h a b c htrip)
    · intro h a b c htrip
      exact (hswap (f a) (f b) (f c)).mpr (h a b c htrip)
  constructor
  · intro h9 n i hi1 hi2
    have hflip : ∀ x : ℕ → Bool, Audit.A2573s9.SatisfiesFn n x ↔ Audit.A2573s9.SatisfiesFn n (Audit.A2573s9.Flipped x) := by
      intro x
      rw [← hFn n x, ← hFn n (Audit.A2573s9.Flipped x)]
      exact hflipFn n x
    have hpos : ∀ x : ℕ → Bool, x i = true ↔ i ∈ Audit.A2573s9.PositivePart n x := by
      intro x
      unfold Audit.A2573s9.PositivePart
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun h => ⟨⟨hi1, hi2⟩, h⟩, fun h => h.2⟩
    refine ⟨hflip, hpos, ?_⟩
    intro x hx
    by_cases hxi : x i = true
    · exact ⟨x, hx, hxi, (hpos x).mp hxi, Or.inl rfl⟩
    · have hxFalse : x i = false := by
        cases h : x i
        · rfl
        · exact absurd h hxi
      have hflipx : Audit.A2573s9.SatisfiesFn n (Audit.A2573s9.Flipped x) := (hflip x).mp hx
      have hyi : (Audit.A2573s9.Flipped x) i = true := by
        simp [Audit.A2573s9.Flipped, hxFalse]
      exact ⟨Audit.A2573s9.Flipped x, hflipx, hyi, (hpos _).mp hyi, Or.inr rfl⟩
  · intro h1 n
    refine ⟨hflipFn n, ?_⟩
    intro i hi1 hi2
    obtain ⟨_, _, hC⟩ := h1 n i hi1 hi2
    constructor
    · rintro ⟨f, hf⟩
      obtain ⟨y, hyS, hyi, _, _⟩ := hC f ((hFn n f).mp hf)
      exact ⟨y, (hFn n y).mpr hyS, hyi⟩
    · rintro ⟨f, hf, _⟩
      exact ⟨f, hf⟩

end Sub.S2573s9

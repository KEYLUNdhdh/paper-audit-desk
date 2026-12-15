import Mathlib
import Audit.A3789
import Audit.A3789s66

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3789s66

theorem solution : Audit.A3789.claim_66 ↔ Audit.A3789s66.claim_1 := by
  have not_a : ¬ Audit.A3789.claim_66 := by
    let ρ : Audit.A3789.Degrees := Finsupp.single 1 (1 : ℚ)
    have hρ : Audit.A3789.nonnegLaw ρ := by
      intro d
      by_cases h : d = 1
      · subst d
        simp [ρ]
      · simp [ρ, h]
    have no_edge : ∀ τ : Audit.A3789.Degrees,
        (Audit.A3789.nonnegLaw ρ ∧ Audit.A3789.peel ρ τ ∧
          Audit.A3789.nonnegLaw τ) → False := by
      intro τ hτ
      obtain ⟨_, hp, hn⟩ := hτ
      obtain ⟨a, b, he, hb⟩ := hp
      obtain ⟨ha, hb', _⟩ := he
      have ha' : a = 1 := by
        simpa [ρ] using ha
      have hb'' : b = 1 := by
        simpa [ρ] using hb'
      subst a
      subst b
      rcases hb with hs | hl
      · obtain ⟨_, heq⟩ := hs
        rw [heq] at hn
        have hv := hn 1
        have hneg : (0 : ℚ) ≤ -1 := by
          simpa [Audit.A3789.takeSmall, ρ] using hv
        linarith
      · obtain ⟨_, heq⟩ := hl
        rw [heq] at hn
        have hv := hn 1
        have hneg : (0 : ℚ) ≤ -1 := by
          simpa [Audit.A3789.takeLarge, ρ] using hv
        linarith
    let edge : Audit.A3789.Degrees → Audit.A3789.Degrees → Prop :=
      fun r s =>
        Audit.A3789.nonnegLaw r ∧ Audit.A3789.peel r s ∧
          Audit.A3789.nonnegLaw s
    have reach : ∀ {t : Audit.A3789.Degrees},
        Relation.ReflTransGen edge ρ t → t = ρ := by
      intro t ht
      induction ht with
      | refl => rfl
      | tail hxy hyz ih =>
          rw [ih] at hyz
          exact (no_edge _ hyz).elim
    intro hc
    obtain ⟨_, ⟨τ, hτ, hfinal⟩⟩ := hc ρ hρ
    have ht := reach hτ
    subst τ
    simp [ρ] at hfinal
  have not_b : ¬ Audit.A3789s66.claim_1 := by
    let r : ℕ → ℚ := fun j => if j = 1 then 1 else 0
    let sign : ℕ → ℚ := fun k => if k % 2 = 0 then 1 else -1
    let seq : ℕ → ℕ → ℚ := fun k j =>
      if j = 1 then sign k else 0
    have hsign (k : ℕ) : sign (k + 1) = -sign k := by
      by_cases h : k % 2 = 0
      · have h' : (k + 1) % 2 = 1 := by omega
        simp [sign, h, h']
      · have h' : (k + 1) % 2 = 0 := by omega
        simp [sign, h, h']
    have hnonzero (k : ℕ) : sign k ≠ 0 := by
      by_cases h : k % 2 = 0 <;> simp [sign, h]
    have hupd (k : ℕ) :
        seq (k + 1) = Audit.A3789s66.upd1 (seq k) 1 1 := by
      funext j
      by_cases hj : j = 1
      · subst j
        change sign (k + 1) =
          sign k - sign k * 1 - ((1 : ℚ) / (1 : ℚ)) * sign k * 1
        rw [hsign]
        ring
      · simp [seq, Audit.A3789s66.upd1, Audit.A3789s66.eSeq, hj]
    have hmin (k : ℕ) : Audit.A3789s66.IsMinIdx (seq k) 1 := by
      constructor
      · intro i hi
        have hi' : i = 1 := by
          by_contra hne
          simp [seq, hne] at hi
        subst i
        norm_num
      · right
        refine ⟨1, ?_, ?_⟩
        · norm_num
        · have hs : sign k ≠ 0 := hnonzero k
          simp [seq, hs]
    have hmax (k : ℕ) : Audit.A3789s66.IsMaxIdx (seq k) 1 := by
      constructor
      · intro i hi
        have hi' : i = 1 := by
          by_contra hne
          simp [seq, hne] at hi
        subst i
        norm_num
      · right
        refine ⟨1, ?_, ?_⟩
        · norm_num
        · have hs : sign k ≠ 0 := hnonzero k
          simp [seq, hs]
    have hstep (k : ℕ) : Audit.A3789s66.Step (seq k) (seq (k + 1)) := by
      refine ⟨1, 1, hmin k, hmax k, ?_⟩
      left
      constructor
      · simp [seq]
      · exact hupd k
    intro hc
    have hnonneg : ∀ i : ℕ, 0 ≤ r i := by
      intro i
      by_cases hi : i = 1
      · subst i
        simp [r]
      · simp [r, hi]
    have hfinite : ∃ N : ℕ, ∀ i : ℕ, N ≤ i → r i = 0 := by
      refine ⟨2, ?_⟩
      intro i hi
      have hi' : i ≠ 1 := by omega
      simp [r, hi']
    obtain ⟨_, _, hno⟩ := hc 1 r (by norm_num) hnonneg hfinite
    apply hno
    refine ⟨seq, ?_, ?_⟩
    · funext j
      simp [seq, r, sign]
    · intro k
      exact hstep k
  constructor
  · intro h
    exact (not_a h).elim
  · intro h
    exact (not_b h).elim

end Sub.S3789s66

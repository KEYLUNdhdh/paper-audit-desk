import Mathlib
import Audit.A2924
import Audit.A2924s14

set_option autoImplicit false

namespace Sub.S2924s14

def auxC14 : Fin 4 → Fin 4 → ℕ :=
  fun u v => Nat.min u.val v.val * 4 + Nat.max u.val v.val

theorem solution : Audit.A2924.claim_14 ↔ Audit.A2924s14.claim_1 := by
  have hleft : ¬ Audit.A2924.claim_14 := Audit.A2924.refute_claim_14
  have hright : ¬ Audit.A2924s14.claim_1 := by
    intro h
    have hsym : ∀ u v : Fin 4, u ≠ v → auxC14 u v = auxC14 v u := by
      intro u v _
      simp [auxC14, Nat.min_comm, Nat.max_comm]
    have hcount : ∀ col : ℕ,
        ((Finset.univ.filter
          (fun p : {p : Fin 4 × Fin 4 // p.1 < p.2} => auxC14 p.1.1 p.1.2 = col)).card : ℝ)
          ≤ (4 : ℝ) / 2 - 1 := by
      intro col
      have hcard : (Finset.univ.filter
          (fun p : {p : Fin 4 × Fin 4 // p.1 < p.2} => auxC14 p.1.1 p.1.2 = col)).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro p hp q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
        have hplt : p.val.1.val < p.val.2.val := p.property
        have hqlt : q.val.1.val < q.val.2.val := q.property
        have hpmin : Nat.min p.val.1.val p.val.2.val = p.val.1.val :=
          Nat.min_eq_left (le_of_lt hplt)
        have hpmax : Nat.max p.val.1.val p.val.2.val = p.val.2.val :=
          Nat.max_eq_right (le_of_lt hplt)
        have hqmin : Nat.min q.val.1.val q.val.2.val = q.val.1.val :=
          Nat.min_eq_left (le_of_lt hqlt)
        have hqmax : Nat.max q.val.1.val q.val.2.val = q.val.2.val :=
          Nat.max_eq_right (le_of_lt hqlt)
        have heq : auxC14 p.val.1 p.val.2 = auxC14 q.val.1 q.val.2 := hp.trans hq.symm
        simp only [auxC14, hpmin, hpmax, hqmin, hqmax] at heq
        have hb1 : p.val.2.val < 4 := p.val.2.isLt
        have hb2 : q.val.2.val < 4 := q.val.2.isLt
        have e1 : p.val.1.val = q.val.1.val := by omega
        have e2 : p.val.2.val = q.val.2.val := by omega
        apply Subtype.ext
        apply Prod.ext
        · exact Fin.ext e1
        · exact Fin.ext e2
      have h1 : ((Finset.univ.filter
          (fun p : {p : Fin 4 × Fin 4 // p.1 < p.2} => auxC14 p.1.1 p.1.2 = col)).card : ℝ) ≤ 1 := by
        exact_mod_cast hcard
      norm_num at h1 ⊢
      exact h1
    obtain ⟨path, col, hlength, hnodup, hmono⟩ := h 4 auxC14 hsym hcount
    rcases path with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
    · simp at hlength
    · simp at hlength
    · simp at hlength
    · simp at hlength
    · rcases rest with _ | ⟨e, rest2⟩
      · simp only [Audit.A2924s14.MonoCol] at hmono
        obtain ⟨hm1, hm2, _⟩ := hmono
        have hab : a ≠ b := by
          intro he
          subst he
          simp at hnodup
        have hac : a ≠ c := by
          intro he
          subst he
          simp at hnodup
        have hbc : b ≠ c := by
          intro he
          subst he
          simp at hnodup
        have heq : auxC14 a b = auxC14 b c := hm1.trans hm2.symm
        have hkey : ∀ x y z : Fin 4, x ≠ y → x ≠ z → y ≠ z →
            auxC14 x y ≠ auxC14 y z := by decide
        exact hkey a b c hab hac hbc heq
      · simp at hlength
  constructor
  · intro hcase
    exact (hleft hcase).elim
  · intro hcase
    exact (hright hcase).elim

end Sub.S2924s14

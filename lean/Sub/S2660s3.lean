import Mathlib
import Audit.A2660
import Audit.A2660s3

set_option autoImplicit false

namespace Sub.S2660s3

theorem solution : Audit.A2660.claim_3 ↔ Audit.A2660s3.claim_1 := by
  have hQ : ∀ (l : ℕ) (μ : ℕ → ℝ) (x : ℝ), (∀ i, 1 ≤ i → i ≤ l → μ i = x) →
      ∀ t : Fin l, Audit.A2660s3.Qdef l μ t.val = Audit.A2660.Q_val l (fun _ => x) t := by
    intro l μ x hμ t
    have ht : t.val < l := t.2
    have hsumNat : ∑ j ∈ Finset.Icc 1 t.val, μ j = (t.val : ℝ) * x := by
      calc ∑ j ∈ Finset.Icc 1 t.val, μ j = ∑ _j ∈ Finset.Icc 1 t.val, x :=
            Finset.sum_congr rfl (fun j hj => hμ j (Finset.mem_Icc.mp hj).1
              (le_trans (Finset.mem_Icc.mp hj).2 ht.le))
        _ = (t.val : ℝ) * x := by simp [Nat.card_Icc]
    have hprodNat_card : (Finset.Icc (t.val + 1) l).card = l - t.val := by
      rw [Nat.card_Icc]
      omega
    have hlt_card : (Finset.univ.filter (fun j : Fin l => j.val < t.val)).card = t.val := by
      have hbij : Finset.univ.filter (fun j : Fin l => j.val < t.val) =
          (Finset.range t.val).attach.map ⟨fun a => ⟨a.1, lt_trans (Finset.mem_range.mp a.2) t.2⟩,
            fun a b h => Subtype.ext (by simpa using congrArg Fin.val h)⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Function.Embedding.coeFn_mk]
        constructor
        · intro hj
          exact ⟨⟨j.val, Finset.mem_range.mpr hj⟩, by ext; rfl⟩
        · rintro ⟨⟨a, ha⟩, rfl⟩
          exact Finset.mem_range.mp ha
      rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
    have hge_card : (Finset.univ.filter (fun i : Fin l => t.val ≤ i.val)).card = l - t.val := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin l))) (p := fun i : Fin l => t.val ≤ i.val)
      have hneg : Finset.univ.filter (fun i : Fin l => ¬ t.val ≤ i.val) =
          Finset.univ.filter (fun j : Fin l => j.val < t.val) := by
        ext j
        simp [not_le]
      rw [hneg, Finset.card_univ, Fintype.card_fin] at hpart
      omega
    have hsumFin : ∑ j ∈ Finset.univ.filter (fun j : Fin l => j.val < t.val), x =
        (t.val : ℝ) * x := by
      rw [Finset.sum_const, hlt_card, nsmul_eq_mul]
    have hQdef : Audit.A2660s3.Qdef l μ t.val =
        (1 - x / (1 - (t.val : ℝ) * x)) ^ (l - t.val) := by
      unfold Audit.A2660s3.Qdef
      calc ∏ i ∈ Finset.Icc (t.val + 1) l,
            (1 - μ i / (1 - ∑ j ∈ Finset.Icc 1 t.val, μ j))
          = ∏ _i ∈ Finset.Icc (t.val + 1) l, (1 - x / (1 - (t.val : ℝ) * x)) :=
            Finset.prod_congr rfl (fun i hi => by
              rw [hsumNat, hμ i (le_trans (show 1 ≤ t.val + 1 by omega)
                (Finset.mem_Icc.mp hi).1) (Finset.mem_Icc.mp hi).2])
        _ = (1 - x / (1 - (t.val : ℝ) * x)) ^ (l - t.val) := by
            rw [Finset.prod_const, hprodNat_card]
    have hQval : Audit.A2660.Q_val l (fun _ => x) t =
        (1 - x / (1 - (t.val : ℝ) * x)) ^ (l - t.val) := by
      unfold Audit.A2660.Q_val
      calc ∏ i ∈ Finset.univ.filter (fun i : Fin l => t.val ≤ i.val),
            (1 - x / (1 - ∑ j ∈ Finset.univ.filter (fun j : Fin l => j.val < t.val), x))
          = ∏ _i ∈ Finset.univ.filter (fun i : Fin l => t.val ≤ i.val),
              (1 - x / (1 - (t.val : ℝ) * x)) :=
            Finset.prod_congr rfl (fun i _ => by rw [hsumFin])
        _ = (1 - x / (1 - (t.val : ℝ) * x)) ^ (l - t.val) := by
            rw [Finset.prod_const, hge_card]
    rw [hQdef, hQval]
  have hminprop : ∀ (l : ℕ) (μ : ℕ → ℝ), 1 ≤ l →
      (∀ t ∈ Finset.Icc 0 (l - 1), Audit.A2660s3.qmin l μ ≤ Audit.A2660s3.Qdef l μ t) ∧
      (∀ a : ℝ, (∀ t ∈ Finset.Icc 0 (l - 1), a ≤ Audit.A2660s3.Qdef l μ t) →
        a ≤ Audit.A2660s3.qmin l μ) := by
    intro l μ hl
    have hne : (Finset.Icc 0 (l - 1)).Nonempty :=
      ⟨0, Finset.mem_Icc.mpr ⟨le_refl 0, Nat.zero_le _⟩⟩
    constructor
    · intro t ht
      unfold Audit.A2660s3.qmin
      rw [dif_pos hne]
      apply Finset.min'_le
      exact Finset.mem_image.mpr ⟨t, ht, rfl⟩
    · intro a ha
      unfold Audit.A2660s3.qmin
      rw [dif_pos hne]
      apply Finset.le_min'
      intro y hy
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
      exact ha t ht
  constructor
  · intro h3 l μ x hl hx0 hxle _hμ0 _hmono _hsumlt hμconst
    obtain ⟨hminA, hvalA⟩ := h3 l hl x hx0 hxle
    have hQ0 : Audit.A2660s3.Qdef l μ 0 =
        Audit.A2660.Q_val l (fun _ => x) ⟨0, by omega⟩ :=
      hQ l μ x hμconst ⟨0, by omega⟩
    have hQdef0 : Audit.A2660s3.Qdef l μ 0 = (1 - x) ^ l := by
      rw [hQ0]
      exact hvalA
    refine ⟨?_, hQdef0⟩
    apply le_antisymm
    · exact (hminprop l μ (by omega)).1 0
        (Finset.mem_Icc.mpr ⟨le_refl 0, Nat.zero_le _⟩)
    · apply (hminprop l μ (by omega)).2
      intro t ht
      have htlt : t < l := by
        have hle := (Finset.mem_Icc.mp ht).2
        omega
      have hqt : Audit.A2660s3.Qdef l μ t =
          Audit.A2660.Q_val l (fun _ => x) ⟨t, htlt⟩ :=
        hQ l μ x hμconst ⟨t, htlt⟩
      have hle : Audit.A2660.Q_val l (fun _ => x) ⟨0, by omega⟩ ≤
          Audit.A2660.Q_val l (fun _ => x) ⟨t, htlt⟩ := by
        rw [← hminA]
        exact Finset.inf'_le _ (Finset.mem_univ _)
      rw [hQ0, hqt]
      exact hle
  · intro h1 l hl x hx0 hxle
    have hμ0 : (0 : ℝ) ≤ (fun _ : ℕ => x) 1 := hx0.le
    have hmono : ∀ i, 1 ≤ i → i < l → (fun _ : ℕ => x) i ≤ (fun _ : ℕ => x) (i + 1) :=
      fun i _ _ => le_rfl
    have hconst : ∀ i, 1 ≤ i → i ≤ l → (fun _ : ℕ => x) i = x := fun i _ _ => rfl
    have hsumlt : (∑ i ∈ Finset.Icc 1 l, (fun _ : ℕ => x) i) < 1 := by
      have hsum_eq : (∑ i ∈ Finset.Icc 1 l, (fun _ : ℕ => x) i) = (l : ℝ) * x := by
        simp [Nat.card_Icc]
      have hxmul : x * ((l : ℝ) + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp hxle
      rw [hsum_eq]
      nlinarith [hx0, hxmul]
    obtain ⟨hqmin, hqval⟩ := h1 l (fun _ : ℕ => x) x hl hx0 hxle hμ0 hmono hsumlt hconst
    have hQ0 : Audit.A2660s3.Qdef l (fun _ : ℕ => x) 0 =
        Audit.A2660.Q_val l (fun _ => x) ⟨0, by omega⟩ :=
      hQ l (fun _ : ℕ => x) x hconst ⟨0, by omega⟩
    have hval : Audit.A2660.Q_val l (fun _ => x) ⟨0, by omega⟩ = (1 - x) ^ l := by
      rw [← hQ0]
      exact hqval
    refine ⟨?_, hval⟩
    apply le_antisymm
    · exact Finset.inf'_le _ (Finset.mem_univ _)
    · apply Finset.le_inf'
      intro t _
      have hqt : Audit.A2660s3.Qdef l (fun _ : ℕ => x) t.val =
          Audit.A2660.Q_val l (fun _ => x) t :=
        hQ l (fun _ : ℕ => x) x hconst t
      have htmem : t.val ∈ Finset.Icc 0 (l - 1) :=
        Finset.mem_Icc.mpr ⟨Nat.zero_le _, by have ht2 := t.2; omega⟩
      have hle := (hminprop l (fun _ : ℕ => x) (by omega)).1 t.val htmem
      rw [hqmin] at hle
      rw [← hQ0, ← hqt]
      exact hle

end Sub.S2660s3

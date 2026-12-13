import Mathlib
import Audit.A2924
import Audit.A2924s16

set_option autoImplicit false

namespace Sub.S2924s16

theorem solution : Audit.A2924.claim_16 ↔ Audit.A2924s16.claim_1 := by
  classical
  constructor
  · intro h L R C _ _ _ _ _ _ E col hcol
    have hL : ∀ x : L, Nat.card {y // (x, y) ∈ E} = Audit.A2924s16.leftDegree E x := by
      intro x
      unfold Audit.A2924s16.leftDegree
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have himg : (Finset.univ.filter (fun y => (x, y) ∈ E)).image (fun y => (x, y)) =
          E.filter (fun e => e.1 = x) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨y, hy, hx, hy2⟩
          subst hx
          subst hy2
          exact ⟨hy, rfl⟩
        · rintro ⟨hy, rfl⟩
          exact ⟨b, hy, rfl, rfl⟩
      rw [← himg, Finset.card_image_of_injective]
      intro y1 y2 hyy
      simpa using congrArg Prod.snd hyy
    have hR : ∀ y : R, Nat.card {x // (x, y) ∈ E} = Audit.A2924s16.rightDegree E y := by
      intro y
      unfold Audit.A2924s16.rightDegree
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have himg : (Finset.univ.filter (fun x => (x, y) ∈ E)).image (fun x => (x, y)) =
          E.filter (fun e => e.2 = y) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨x, hx, hx2, hy2⟩
          subst hx2
          subst hy2
          exact ⟨hx, rfl⟩
        · rintro ⟨hy, rfl⟩
          exact ⟨a, hy, rfl, rfl⟩
      rw [← himg, Finset.card_image_of_injective]
      intro x1 x2 hxx
      simpa using congrArg Prod.fst hxx
    have hC : ∀ a : C, Nat.card {e : L × R // (e.1, e.2) ∈ E ∧ col e = a} =
        (E.filter (fun e => col e = a)).card := by
      intro a
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext e
      simp
    have hdegL : ∀ x : L, Nat.card {y // (fun x y => (x, y) ∈ E) x y} ≤
        Audit.A2924s16.maxDegree E := by
      intro x
      rw [hL x]
      unfold Audit.A2924s16.maxDegree
      exact le_trans (Finset.le_sup (Finset.mem_univ x)) le_sup_left
    have hdegR : ∀ y : R, Nat.card {x // (fun x y => (x, y) ∈ E) x y} ≤
        Audit.A2924s16.maxDegree E := by
      intro y
      rw [hR y]
      unfold Audit.A2924s16.maxDegree
      exact le_trans (Finset.le_sup (Finset.mem_univ y)) le_sup_right
    have hcol' : ∀ a : C, Audit.A2924s16.maxDegree E + 1 <
        Nat.card {e : L × R // (fun x y => (x, y) ∈ E) e.1 e.2 ∧ col e = a} := by
      intro a
      rw [hC a]
      exact hcol a
    obtain ⟨m, hm1, hm2, hm3⟩ := h L R C (fun x y => (x, y) ∈ E) col
      (Audit.A2924s16.maxDegree E) hdegL hdegR hcol'
    have hsub : Finset.univ.image m ⊆ E := by
      intro e he
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at he
      obtain ⟨a, hea⟩ := he
      subst hea
      have hg := (hm3 a).1
      simpa using hg
    have hmatch : ∀ e1 ∈ Finset.univ.image m, ∀ e2 ∈ Finset.univ.image m, e1 ≠ e2 →
        e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 := by
      intro e1 he1 e2 he2 hne
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at he1 he2
      obtain ⟨a, rfl⟩ := he1
      obtain ⟨b, rfl⟩ := he2
      have hab : a ≠ b := fun hab => hne (by rw [hab])
      constructor
      · intro hfst
        exact hab (hm1 hfst)
      · intro hsnd
        exact hab (hm2 hsnd)
    have hcolinj : ∀ e1 ∈ Finset.univ.image m, ∀ e2 ∈ Finset.univ.image m,
        col e1 = col e2 → e1 = e2 := by
      intro e1 he1 e2 he2 hcol12
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at he1 he2
      obtain ⟨a, rfl⟩ := he1
      obtain ⟨b, rfl⟩ := he2
      have hca := (hm3 a).2
      have hcb := (hm3 b).2
      rw [hca, hcb] at hcol12
      subst hcol12
      rfl
    have hcover : ∀ c : C, ∃ e ∈ Finset.univ.image m, col e = c := by
      intro c
      exact ⟨m c, Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩, (hm3 c).2⟩
    exact ⟨Finset.univ.image m, hsub, hmatch, hcolinj, hcover⟩
  · intro h L R C _ _ _ G col d hLdeg hRdeg hcol
    letI : Fintype L := Fintype.ofFinite L
    letI : Fintype R := Fintype.ofFinite R
    letI : Fintype C := Fintype.ofFinite C
    set E : Finset (L × R) := Finset.univ.filter (fun e => G e.1 e.2) with hEdef
    have hL : ∀ x : L, Nat.card {y // G x y} = Audit.A2924s16.leftDegree E x := by
      intro x
      unfold Audit.A2924s16.leftDegree
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have himg : (Finset.univ.filter (fun y => G x y)).image (fun y => (x, y)) =
          E.filter (fun e => e.1 = x) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Prod.mk.injEq, hEdef]
        constructor
        · rintro ⟨y, hy, hx, hy2⟩
          subst hx
          subst hy2
          exact ⟨hy, rfl⟩
        · rintro ⟨hy, rfl⟩
          exact ⟨b, hy, rfl, rfl⟩
      rw [← himg, Finset.card_image_of_injective]
      intro y1 y2 hyy
      simpa using congrArg Prod.snd hyy
    have hR : ∀ y : R, Nat.card {x // G x y} = Audit.A2924s16.rightDegree E y := by
      intro y
      unfold Audit.A2924s16.rightDegree
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have himg : (Finset.univ.filter (fun x => G x y)).image (fun x => (x, y)) =
          E.filter (fun e => e.2 = y) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Prod.mk.injEq, hEdef]
        constructor
        · rintro ⟨x, hx, hx2, hy2⟩
          subst hx2
          subst hy2
          exact ⟨hx, rfl⟩
        · rintro ⟨hy, rfl⟩
          exact ⟨a, hy, rfl, rfl⟩
      rw [← himg, Finset.card_image_of_injective]
      intro x1 x2 hxx
      simpa using congrArg Prod.fst hxx
    have hC : ∀ a : C, Nat.card {e : L × R // G e.1 e.2 ∧ col e = a} =
        (E.filter (fun e => col e = a)).card := by
      intro a
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext e
      simp [hEdef]
    have hmax : Audit.A2924s16.maxDegree E ≤ d := by
      unfold Audit.A2924s16.maxDegree
      apply sup_le
      · apply Finset.sup_le
        intro x _
        rw [← hL x]
        exact hLdeg x
      · apply Finset.sup_le
        intro y _
        rw [← hR y]
        exact hRdeg y
    have hcol' : ∀ a : C, Audit.A2924s16.maxDegree E + 1 <
        (E.filter (fun e => col e = a)).card := by
      intro a
      rw [← hC a]
      have h1 := hcol a
      omega
    obtain ⟨M, hME, hmatch, hcolM, hcover⟩ := h L R C E col hcol'
    have hex : ∀ a : C, ∃ e : L × R, e ∈ M ∧ col e = a := fun a => hcover a
    choose m hmM hmcol using hex
    have hmG : ∀ a : C, G (m a).1 (m a).2 := by
      intro a
      have heE := hME (hmM a)
      simp only [hEdef, Finset.mem_filter, Finset.mem_univ, true_and] at heE
      exact heE
    have hne_of : ∀ a b : C, a ≠ b → m a ≠ m b := by
      intro a b hab he
      apply hab
      have hc := congrArg col he
      rw [hmcol a, hmcol b] at hc
      exact hc
    have hinj1 : Function.Injective (fun a => (m a).1) := by
      intro a b hab
      by_contra hne
      have hne' : m a ≠ m b := hne_of a b hne
      exact ((hmatch (m a) (hmM a) (m b) (hmM b) hne').1) hab
    have hinj2 : Function.Injective (fun a => (m a).2) := by
      intro a b hab
      by_contra hne
      have hne' : m a ≠ m b := hne_of a b hne
      exact ((hmatch (m a) (hmM a) (m b) (hmM b) hne').2) hab
    have hfinal : ∀ a : C, G (m a).1 (m a).2 ∧ col (m a) = a :=
      fun a => ⟨hmG a, hmcol a⟩
    exact ⟨m, hinj1, hinj2, hfinal⟩

end Sub.S2924s16

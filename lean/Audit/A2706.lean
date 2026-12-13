import Mathlib

set_option autoImplicit false

namespace Audit.A2706

noncomputable def isPrimElem {p n : ℕ} [Fact p.Prime] (α : GaloisField p n) : Prop :=
  α ≠ 0 ∧ ∀ β : GaloisField p n, β ≠ 0 → ∃ i : ℕ, i < p ^ n - 1 ∧ α ^ i = β

theorem primElem_card_pos {p n : ℕ} [Fact p.Prime] {α : GaloisField p n}
    (hα : isPrimElem α) : 0 < p ^ n - 1 := by
  obtain ⟨i, hi, -⟩ := hα.2 α hα.1
  omega

theorem primElem_ne_zero_n {p n : ℕ} [Fact p.Prime] {α : GaloisField p n}
    (hα : isPrimElem α) : n ≠ 0 := by
  have h := primElem_card_pos hα
  intro hn
  rw [hn] at h
  simp at h

theorem gf_fintype_card {p n : ℕ} [Fact p.Prime] [Fintype (GaloisField p n)] (hn : n ≠ 0) :
    Fintype.card (GaloisField p n) = p ^ n := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card p n hn

theorem primElem_pow_eq_one {p n : ℕ} [Fact p.Prime] {α : GaloisField p n}
    (hα : isPrimElem α) : α ^ (p ^ n - 1) = 1 := by
  letI := Fintype.ofFinite (GaloisField p n)
  have hn : n ≠ 0 := primElem_ne_zero_n hα
  have h := FiniteField.pow_card_sub_one_eq_one α hα.1
  rwa [gf_fintype_card hn] at h

theorem pow_mod_of_pow_eq_one {E : Type*} [Monoid E] {α : E} {m : ℕ}
    (hα : α ^ m = 1) (a : ℕ) : α ^ (a % m) = α ^ a := by
  conv_rhs => rw [← Nat.div_add_mod a m]
  rw [pow_add, pow_mul, hα, one_pow, one_mul]

theorem primElem_orderOf {p n : ℕ} [Fact p.Prime] {α : GaloisField p n}
    (hα : isPrimElem α) : orderOf (Units.mk0 α hα.1) = p ^ n - 1 := by
  letI := Fintype.ofFinite (GaloisField p n)
  classical
  set u : (GaloisField p n)ˣ := Units.mk0 α hα.1 with hu
  have htop : Subgroup.zpowers u = ⊤ := by
    ext v
    simp only [Subgroup.mem_zpowers_iff, Subgroup.mem_top, iff_true]
    have hv : (v : GaloisField p n) ≠ 0 := Units.ne_zero v
    obtain ⟨i, -, hi⟩ := hα.2 (v : GaloisField p n) hv
    refine ⟨(i : ℤ), ?_⟩
    rw [zpow_natCast]
    apply Units.ext
    simp only [hu, Units.val_pow_eq_pow_val, Units.mk0_val]
    exact hi
  have hcard : Nat.card (Subgroup.zpowers u) = orderOf u := Nat.card_zpowers u
  rw [htop] at hcard
  have htop_card : Nat.card (⊤ : Subgroup (GaloisField p n)ˣ) = Nat.card (GaloisField p n)ˣ := by
    simp
  rw [htop_card] at hcard
  have h1 : Nat.card (GaloisField p n)ˣ = Fintype.card (GaloisField p n) - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  rw [h1, gf_fintype_card (primElem_ne_zero_n hα)] at hcard
  exact hcard.symm

noncomputable def elogZ {p n : ℕ} [Fact p.Prime] (α : GaloisField p n) (x : GaloisField p n) :
    ZMod (p ^ n - 1) :=
  Function.invFun (fun i : ZMod (p ^ n - 1) => α ^ i.val) x

theorem expZ_injective {p n : ℕ} [Fact p.Prime] {α : GaloisField p n}
    (hα : isPrimElem α) : Function.Injective (fun i : ZMod (p ^ n - 1) => α ^ i.val) := by
  intro a b hab
  have hm : 0 < p ^ n - 1 := primElem_card_pos hα
  haveI : NeZero (p ^ n - 1) := ⟨by omega⟩
  have h2 : (Units.mk0 α hα.1) ^ a.val = (Units.mk0 α hα.1) ^ b.val := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.mk0_val]
    exact hab
  have h3 := (pow_eq_pow_iff_modEq).mp h2
  rw [primElem_orderOf hα] at h3
  have h4 : a.val % (p ^ n - 1) = b.val % (p ^ n - 1) := h3
  rw [Nat.mod_eq_of_lt (ZMod.val_lt a), Nat.mod_eq_of_lt (ZMod.val_lt b)] at h4
  exact ZMod.val_injective _ h4

theorem expZ_surjective_ne_zero {p n : ℕ} [Fact p.Prime] {α : GaloisField p n}
    (hα : isPrimElem α) (x : GaloisField p n) (hx : x ≠ 0) :
    ∃ i : ZMod (p ^ n - 1), α ^ i.val = x := by
  have hm : 0 < p ^ n - 1 := primElem_card_pos hα
  haveI : NeZero (p ^ n - 1) := ⟨by omega⟩
  obtain ⟨j, hj, hjx⟩ := hα.2 x hx
  refine ⟨(j : ZMod (p ^ n - 1)), ?_⟩
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hj]
  exact hjx

theorem elogZ_expZ {p n : ℕ} [Fact p.Prime] {α : GaloisField p n}
    (hα : isPrimElem α) (i : ZMod (p ^ n - 1)) : elogZ α (α ^ i.val) = i :=
  Function.leftInverse_invFun (expZ_injective hα) i

theorem expZ_elogZ {p n : ℕ} [Fact p.Prime] {α : GaloisField p n}
    (hα : isPrimElem α) (x : GaloisField p n) (hx : x ≠ 0) :
    α ^ (elogZ α x).val = x := by
  obtain ⟨i, hi⟩ := expZ_surjective_ne_zero hα x hx
  have h2 : elogZ α x = i := by
    rw [← hi]
    exact elogZ_expZ hα i
  rw [h2]
  exact hi

theorem elogZ_mul {p n : ℕ} [Fact p.Prime] {α : GaloisField p n}
    (hα : isPrimElem α) {β x : GaloisField p n} (hβ : β ≠ 0) (hx : x ≠ 0) :
    elogZ α (β * x) = elogZ α β + elogZ α x := by
  have hm : 0 < p ^ n - 1 := primElem_card_pos hα
  haveI : NeZero (p ^ n - 1) := ⟨by omega⟩
  have hαm : α ^ (p ^ n - 1) = 1 := primElem_pow_eq_one hα
  have e1 : α ^ (elogZ α β).val = β := expZ_elogZ hα β hβ
  have e2 : α ^ (elogZ α x).val = x := expZ_elogZ hα x hx
  have h2 : α ^ (elogZ α β + elogZ α x).val = β * x := by
    rw [ZMod.val_add, pow_mod_of_pow_eq_one hαm, pow_add, e1, e2]
  rw [← h2]
  exact elogZ_expZ hα _

theorem elogZ_pow_prime {p n : ℕ} [Fact p.Prime] {α : GaloisField p n}
    (hα : isPrimElem α) {x : GaloisField p n} (hx : x ≠ 0) :
    elogZ α (x ^ p) = (p : ZMod (p ^ n - 1)) * elogZ α x := by
  have hm : 0 < p ^ n - 1 := primElem_card_pos hα
  haveI : NeZero (p ^ n - 1) := ⟨by omega⟩
  have hαm : α ^ (p ^ n - 1) = 1 := primElem_pow_eq_one hα
  have e1 : α ^ (elogZ α x).val = x := expZ_elogZ hα x hx
  have hv : (elogZ α x).val < p ^ n - 1 := ZMod.val_lt _
  have hmod : (p % (p ^ n - 1) * (elogZ α x).val) % (p ^ n - 1) =
      (p * (elogZ α x).val) % (p ^ n - 1) := by
    conv_rhs => rw [Nat.mul_mod, Nat.mod_eq_of_lt hv]
  have h2 : α ^ ((p : ZMod (p ^ n - 1)) * elogZ α x).val = x ^ p := by
    rw [ZMod.val_mul, ZMod.val_natCast, hmod, pow_mod_of_pow_eq_one hαm,
      Nat.mul_comm p (elogZ α x).val, pow_mul, e1]
  rw [← h2]
  exact elogZ_expZ hα _

theorem elogZ_pow_prime_pow {p n : ℕ} [Fact p.Prime] {α : GaloisField p n}
    (hα : isPrimElem α) (i : ℕ) {x : GaloisField p n} (hx : x ≠ 0) :
    elogZ α (x ^ (p ^ i)) = (p : ZMod (p ^ n - 1)) ^ i * elogZ α x := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    have hxi : x ^ (p ^ i) ≠ 0 := pow_ne_zero _ hx
    have step : x ^ (p ^ (i + 1)) = (x ^ (p ^ i)) ^ p := by
      rw [pow_succ, pow_mul]
    rw [step, elogZ_pow_prime hα hxi, ih hx, pow_succ]
    ring

noncomputable def rhoC (p n : ℕ) (x : ZMod (p ^ n - 1)) : ℕ :=
  if h : 0 < n then
    ((Finset.range n).image (fun i => (x.val * p ^ i) % (p ^ n - 1))).min'
      ((Finset.nonempty_range_iff.mpr (by omega)).image _)
  else 0

theorem rhoC_mul_prime {p n : ℕ} (hp : 1 < p) (hn : 0 < n) (x : ZMod (p ^ n - 1)) :
    rhoC p n ((p : ZMod (p ^ n - 1)) * x) = rhoC p n x := by
  have hpow : 2 ≤ p ^ n := by
    calc 2 ≤ p ^ 1 := by rw [pow_one]; exact hp
    _ ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn
  have hm : 0 < p ^ n - 1 := by omega
  haveI : NeZero (p ^ n - 1) := ⟨by omega⟩
  have hpn : p ^ n = (p ^ n - 1) + 1 := by omega
  have hf_n : (x.val * p ^ n) % (p ^ n - 1) = (x.val * p ^ 0) % (p ^ n - 1) := by
    have hpmod : p ^ n % (p ^ n - 1) = 1 % (p ^ n - 1) :=
      ((Nat.modEq_iff_dvd' (Nat.one_le_pow n p (by omega))).mpr dvd_rfl).symm
    have h1 : (x.val * p ^ n) % (p ^ n - 1) = (x.val * (p ^ n % (p ^ n - 1))) % (p ^ n - 1) := by
      rw [Nat.mul_mod, Nat.mod_eq_of_lt (ZMod.val_lt x)]
    rw [h1, hpmod]
    by_cases hm1 : p ^ n - 1 = 1
    · have hv : x.val < 1 := by
        have := ZMod.val_lt x
        omega
      have hx0 : x.val = 0 := by omega
      simp [hm1, hx0]
    · have h2 : 1 % (p ^ n - 1) = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h2]
      simp [Nat.mod_eq_of_lt (ZMod.val_lt x)]
  have hmod2 : ∀ a b : ℕ, (a % (p ^ n - 1) * b) % (p ^ n - 1) = (a * b) % (p ^ n - 1) := by
    intro a b
    conv_rhs => rw [Nat.mul_mod]
    rw [Nat.mul_mod, Nat.mod_mod]
  have hterm : ∀ i : ℕ, (((p : ZMod (p ^ n - 1)) * x).val * p ^ i) % (p ^ n - 1) =
      (x.val * p ^ (i + 1)) % (p ^ n - 1) := by
    intro i
    rw [ZMod.val_mul, ZMod.val_natCast, hmod2 p x.val, hmod2 (p * x.val) (p ^ i)]
    have e : p * x.val * p ^ i = x.val * p ^ (i + 1) := by
      rw [pow_succ]
      ring
    rw [e]
  have hS : (Finset.range n).image (fun i => (((p : ZMod (p ^ n - 1)) * x).val * p ^ i) % (p ^ n - 1)) =
      (Finset.range n).image (fun i => (x.val * p ^ i) % (p ^ n - 1)) := by
    have hS1 : (Finset.range n).image (fun i => (((p : ZMod (p ^ n - 1)) * x).val * p ^ i) % (p ^ n - 1)) =
        (Finset.range n).image (fun i => (x.val * p ^ (i + 1)) % (p ^ n - 1)) := by
      congr 1
      funext i
      exact hterm i
    rw [hS1]
    ext y
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases hj : i + 1 < n
      · exact ⟨i + 1, hj, rfl⟩
      · have hin : i + 1 = n := by omega
        exact ⟨0, hn, by rw [hin]; exact hf_n.symm⟩
    · rintro ⟨j, hj, rfl⟩
      by_cases hj0 : j = 0
      · subst hj0
        refine ⟨n - 1, by omega, ?_⟩
        have : n - 1 + 1 = n := by omega
        rw [this]
        exact hf_n
      · have hj1 : 1 ≤ j := by omega
        exact ⟨j - 1, by omega, by rw [Nat.sub_add_cancel hj1]⟩
  unfold rhoC
  rw [dif_pos hn, dif_pos hn]
  apply le_antisymm
  · apply Finset.le_min'
    intro b hb
    rw [← hS] at hb
    exact Finset.min'_le _ _ hb
  · apply Finset.le_min'
    intro b hb
    rw [hS] at hb
    exact Finset.min'_le _ _ hb

theorem rhoC_pow_mul_prime {p n : ℕ} (hp : 1 < p) (hn : 0 < n) (i : ℕ) (x : ZMod (p ^ n - 1)) :
    rhoC p n (((p : ZMod (p ^ n - 1)) ^ i) * x) = rhoC p n x := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    have step : ((p : ZMod (p ^ n - 1)) ^ (i + 1)) * x =
        (p : ZMod (p ^ n - 1)) * (((p : ZMod (p ^ n - 1)) ^ i) * x) := by
      rw [pow_succ']; ring
    rw [step, rhoC_mul_prime hp hn, ih]

theorem zmod_pow_eq_self {p : ℕ} [Fact p.Prime] (i : ℕ) (c : ZMod p) : c ^ (p ^ i) = c := by
  have hp : p.Prime := Fact.out
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, ih]
    haveI : NeZero p := ⟨by have := hp.pos; omega⟩
    have hcard : Fintype.card (ZMod p) = p := ZMod.card p
    have h := FiniteField.pow_card c
    rwa [hcard] at h

theorem gf_pow_card {p n : ℕ} [Fact p.Prime] (x : GaloisField p n) : x ^ (p ^ n) = x := by
  cases n with
  | zero => simp
  | succ n =>
    letI := Fintype.ofFinite (GaloisField p (n + 1))
    have h := FiniteField.pow_card x
    rwa [gf_fintype_card (by omega)] at h

noncomputable def mulLE {p n : ℕ} [Fact p.Prime] (β : GaloisField p n) (hβ : β ≠ 0) :
    GaloisField p n ≃ₗ[ZMod p] GaloisField p n :=
  LinearEquiv.ofLinearMap (Algebra.lmul (ZMod p) _ β) (Algebra.lmul (ZMod p) _ β⁻¹)
    (by
      ext x
      show β * (β⁻¹ * x) = x
      rw [← mul_assoc, mul_inv_cancel₀ hβ, one_mul])
    (by
      ext x
      show β⁻¹ * (β * x) = x
      rw [← mul_assoc, inv_mul_cancel₀ hβ, one_mul])

theorem mulLE_apply {p n : ℕ} [Fact p.Prime] (β : GaloisField p n) (hβ : β ≠ 0)
    (x : GaloisField p n) : mulLE β hβ x = β * x := rfl

noncomputable def frobLin {p n : ℕ} [Fact p.Prime] (i : ℕ) :
    GaloisField p n →ₗ[ZMod p] GaloisField p n where
  toFun x := x ^ (p ^ i)
  map_add' x y := add_pow_char_pow x y p i
  map_smul' c x := by
    have h1 : (algebraMap (ZMod p) (GaloisField p n) c) ^ (p ^ i) =
        algebraMap (ZMod p) (GaloisField p n) c := by
      rw [← map_pow, zmod_pow_eq_self]
    show (c • x) ^ (p ^ i) = c • (x ^ (p ^ i))
    rw [Algebra.smul_def, Algebra.smul_def, mul_pow, h1]

theorem frobLin_apply {p n : ℕ} [Fact p.Prime] (i : ℕ) (x : GaloisField p n) :
    frobLin (p := p) (n := n) i x = x ^ (p ^ i) := rfl

noncomputable def frobLE {p n : ℕ} [Fact p.Prime] (i : ℕ) (hi : i ≤ n) :
    GaloisField p n ≃ₗ[ZMod p] GaloisField p n :=
  LinearEquiv.ofLinearMap (frobLin i) (frobLin (n - i))
    (by
      ext x
      show (x ^ (p ^ (n - i))) ^ (p ^ i) = x
      rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hi]
      exact gf_pow_card x)
    (by
      ext x
      show (x ^ (p ^ i)) ^ (p ^ (n - i)) = x
      rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hi]
      exact gf_pow_card x)

theorem frobLE_apply {p n : ℕ} [Fact p.Prime] (i : ℕ) (hi : i ≤ n) (x : GaloisField p n) :
    frobLE i hi x = x ^ (p ^ i) := rfl

noncomputable def invF {p n : ℕ} [Fact p.Prime] [Fintype (GaloisField p n)]
    (α : GaloisField p n) (X : Submodule (ZMod p) (GaloisField p n)) : Finset ℕ := by
  classical
  exact (Finset.univ.filter (fun x => x ∈ X ∧ x ≠ 0)).image (fun x => rhoC p n (elogZ α x))

noncomputable def invS {p n : ℕ} [Fact p.Prime] [Fintype (GaloisField p n)]
    (α : GaloisField p n) (X : Submodule (ZMod p) (GaloisField p n)) : Finset (ZMod (p ^ n - 1)) := by
  classical
  exact (Finset.univ.filter (fun q : GaloisField p n × GaloisField p n =>
    q.1 ∈ X ∧ q.2 ∈ X ∧ q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ q.1 ≠ q.2)).image
    (fun q => elogZ α q.1 - elogZ α q.2)

noncomputable def invN {p n : ℕ} [Fact p.Prime] [Fintype (GaloisField p n)]
    (α : GaloisField p n) (X : Submodule (ZMod p) (GaloisField p n)) : Finset ℕ := by
  classical
  exact (Finset.univ.filter (fun q : GaloisField p n × GaloisField p n =>
    q.1 ∈ X ∧ q.2 ∈ X ∧ q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ q.1 ≠ q.2)).image
    (fun q => rhoC p n (elogZ α q.1 - elogZ α q.2))

theorem mem_invF {p n : ℕ} [Fact p.Prime] [Fintype (GaloisField p n)]
    (α : GaloisField p n) (X : Submodule (ZMod p) (GaloisField p n)) (y : ℕ) :
    y ∈ invF α X ↔ ∃ x : GaloisField p n, x ∈ X ∧ x ≠ 0 ∧ rhoC p n (elogZ α x) = y := by
  classical
  simp only [invF, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    exact ⟨x, hx1, hx2, rfl⟩
  · rintro ⟨x, hx1, hx2, rfl⟩
    exact ⟨x, ⟨hx1, hx2⟩, rfl⟩

theorem mem_invS {p n : ℕ} [Fact p.Prime] [Fintype (GaloisField p n)]
    (α : GaloisField p n) (X : Submodule (ZMod p) (GaloisField p n)) (y : ZMod (p ^ n - 1)) :
    y ∈ invS α X ↔ ∃ x z : GaloisField p n, x ∈ X ∧ z ∈ X ∧ x ≠ 0 ∧ z ≠ 0 ∧ x ≠ z ∧
      elogZ α x - elogZ α z = y := by
  classical
  simp only [invS, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨x, z⟩, ⟨hx, hz, hx0, hz0, hne⟩, rfl⟩
    exact ⟨x, z, hx, hz, hx0, hz0, hne, rfl⟩
  · rintro ⟨x, z, hx, hz, hx0, hz0, hne, rfl⟩
    exact ⟨(x, z), ⟨hx, hz, hx0, hz0, hne⟩, rfl⟩

theorem mem_invN {p n : ℕ} [Fact p.Prime] [Fintype (GaloisField p n)]
    (α : GaloisField p n) (X : Submodule (ZMod p) (GaloisField p n)) (y : ℕ) :
    y ∈ invN α X ↔ ∃ x z : GaloisField p n, x ∈ X ∧ z ∈ X ∧ x ≠ 0 ∧ z ≠ 0 ∧ x ≠ z ∧
      rhoC p n (elogZ α x - elogZ α z) = y := by
  classical
  simp only [invN, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨x, z⟩, ⟨hx, hz, hx0, hz0, hne⟩, rfl⟩
    exact ⟨x, z, hx, hz, hx0, hz0, hne, rfl⟩
  · rintro ⟨x, z, hx, hz, hx0, hz0, hne, rfl⟩
    exact ⟨(x, z), ⟨hx, hz, hx0, hz0, hne⟩, rfl⟩

noncomputable def imageSub {p n : ℕ} [Fact p.Prime]
    (g : GaloisField p n ≃ₗ[ZMod p] GaloisField p n)
    (S : Set (Submodule (ZMod p) (GaloisField p n))) :
    Set (Submodule (ZMod p) (GaloisField p n)) :=
  (fun X => X.map g.toLinearMap) '' S

theorem imageSub_refl {p n : ℕ} [Fact p.Prime]
    (S : Set (Submodule (ZMod p) (GaloisField p n))) :
    imageSub (LinearEquiv.refl (ZMod p) (GaloisField p n)) S = S := by
  ext Y
  simp only [imageSub, Set.mem_image]
  constructor
  · rintro ⟨X, hX, rfl⟩
    simpa using hX
  · intro hY
    exact ⟨Y, hY, by simp⟩

theorem imageSub_trans {p n : ℕ} [Fact p.Prime]
    (e1 e2 : GaloisField p n ≃ₗ[ZMod p] GaloisField p n)
    (S : Set (Submodule (ZMod p) (GaloisField p n))) :
    imageSub (e1.trans e2) S = imageSub e2 (imageSub e1 S) := by
  ext Y
  simp only [imageSub, Set.mem_image]
  constructor
  · rintro ⟨X, hX, rfl⟩
    refine ⟨X.map e1.toLinearMap, ⟨X, hX, rfl⟩, ?_⟩
    rw [← Submodule.map_comp]
    rfl
  · rintro ⟨Z, ⟨X, hX, rfl⟩, rfl⟩
    refine ⟨X, hX, ?_⟩
    rw [← Submodule.map_comp]
    rfl

def isQSteiner {p n : ℕ} [Fact p.Prime]
    (S : Set (Submodule (ZMod p) (GaloisField p n))) (t k : ℕ) : Prop :=
  (∀ X ∈ S, Module.finrank (ZMod p) X = k) ∧
    ∀ T : Submodule (ZMod p) (GaloisField p n), Module.finrank (ZMod p) T = t →
      ∃! X, X ∈ S ∧ T ≤ X

def gaussBinom (q n k : ℕ) : ℕ :=
  (∏ i ∈ Finset.range k, (q ^ (n - i) - 1)) / (∏ i ∈ Finset.range k, (q ^ (k - i) - 1))

noncomputable def mulUnitsHom {p n : ℕ} [Fact p.Prime] :
    (GaloisField p n)ˣ →* (GaloisField p n ≃ₗ[ZMod p] GaloisField p n) where
  toFun u := mulLE (u : GaloisField p n) u.ne_zero
  map_one' := by
    ext x
    simp [mulLE_apply]
  map_mul' u v := by
    ext x
    simp [mulLE_apply, mul_assoc]

theorem mulUnitsHom_injective {p n : ℕ} [Fact p.Prime] :
    Function.Injective (mulUnitsHom (p := p) (n := n)) := by
  intro u v h
  apply Units.ext
  have h1 := congrArg (fun e : GaloisField p n ≃ₗ[ZMod p] GaloisField p n => e (1 : GaloisField p n)) h
  simpa [mulUnitsHom, mulLE_apply] using h1

noncomputable def claim_1 : Prop :=
  ∃ (F E : Type) (iF : Field F) (iE : Field E) (iA : Algebra F E),
    letI := iF
    letI := iE
    letI := iA
    ∃ (t k n : ℕ) (S : Set (Submodule F E)),
      Finite F ∧ Finite E ∧ FiniteDimensional F E ∧ Module.finrank F E = n ∧
      2 ≤ t ∧ t < k ∧ k < n ∧
      (∀ X ∈ S, Module.finrank F X = k) ∧
      ∀ T : Submodule F E, Module.finrank F T = t → ∃! X, X ∈ S ∧ T ≤ X

noncomputable def claim_2 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (α : GaloisField p n) (hα : isPrimElem α),
    let Aα := Subgroup.normalizer
      ((Subgroup.zpowers (mulLE α hα.1) :
        Subgroup (GaloisField p n ≃ₗ[ZMod p] GaloisField p n)) :
        Set (GaloisField p n ≃ₗ[ZMod p] GaloisField p n))
    Nat.card Aα = n * (p ^ n - 1) ∧
    Aα = Subgroup.closure {mulLE α hα.1,
      frobLE 1 (by have h1 := primElem_ne_zero_n hα; omega)} ∧
    Disjoint (Subgroup.zpowers (mulLE α hα.1))
      (Subgroup.zpowers (frobLE 1 (by have h1 := primElem_ne_zero_n hα; omega)))

noncomputable def claim_3 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (hn : Nat.Prime n) (hodd : Odd n)
    (α : GaloisField p n) (hα : isPrimElem α),
    let Aα := Subgroup.normalizer
      ((Subgroup.zpowers (mulLE α hα.1) :
        Subgroup (GaloisField p n ≃ₗ[ZMod p] GaloisField p n)) :
        Set (GaloisField p n ≃ₗ[ZMod p] GaloisField p n))
    Aα < ⊤ ∧ ∀ K : Subgroup (GaloisField p n ≃ₗ[ZMod p] GaloisField p n),
      Aα ≤ K → K = Aα ∨ K = ⊤

noncomputable def claim_4 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (α : GaloisField p n) (hα : isPrimElem α),
    let Aα := Subgroup.normalizer
      ((Subgroup.zpowers (mulLE α hα.1) :
        Subgroup (GaloisField p n ≃ₗ[ZMod p] GaloisField p n)) :
        Set (GaloisField p n ≃ₗ[ZMod p] GaloisField p n))
    Subgroup.normalizer ((Aα : Subgroup (GaloisField p n ≃ₗ[ZMod p] GaloisField p n)) :
      Set (GaloisField p n ≃ₗ[ZMod p] GaloisField p n)) = Aα

noncomputable def claim_5 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], Nat.Prime n → 3 ≤ n →
  ∀ (α : GaloisField p n) (hα : isPrimElem α) (t k : ℕ)
    (S1 S2 : Set (Submodule (ZMod p) (GaloisField p n))),
    let Aα := Subgroup.normalizer
      ((Subgroup.zpowers (mulLE α hα.1) :
        Subgroup (GaloisField p n ≃ₗ[ZMod p] GaloisField p n)) :
        Set (GaloisField p n ≃ₗ[ZMod p] GaloisField p n))
    S1 ≠ S2 → isQSteiner S1 t k → isQSteiner S2 t k → t < k → k < n →
    (∀ g ∈ Aα, imageSub g S1 = S1) → (∀ g ∈ Aα, imageSub g S2 = S2) →
    ∀ g : GaloisField p n ≃ₗ[ZMod p] GaloisField p n, imageSub g S1 ≠ S2

noncomputable def claim_6 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] [Fintype (GaloisField p n)] (α : GaloisField p n)
    (hα : isPrimElem α) (k : ℕ) (X Y : Submodule (ZMod p) (GaloisField p n)),
    Module.finrank (ZMod p) X = k → Module.finrank (ZMod p) Y = k →
    (∃ (i : ℕ) (hi : i < n), Y = X.map (frobLE i (Nat.le_of_lt hi)).toLinearMap) →
    invF α X = invF α Y

noncomputable def claim_7 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] [Fintype (GaloisField p n)] (α : GaloisField p n)
    (hα : isPrimElem α) (k : ℕ) (X Y : Submodule (ZMod p) (GaloisField p n)),
    Module.finrank (ZMod p) X = k → Module.finrank (ZMod p) Y = k →
    (∃ i : ℕ, Y = X.map (mulLE (α ^ i) (pow_ne_zero i hα.1)).toLinearMap) →
    invS α X = invS α Y

noncomputable def claim_8 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] [Fintype (GaloisField p n)] (α : GaloisField p n)
    (hα : isPrimElem α) (k : ℕ) (X Y : Submodule (ZMod p) (GaloisField p n)),
    Module.finrank (ZMod p) X = k → Module.finrank (ZMod p) Y = k →
    (∃ (β : GaloisField p n) (hβ : β ≠ 0) (i : ℕ) (hi : i < n),
      Y = X.map ((mulLE β hβ).trans (frobLE i (Nat.le_of_lt hi))).toLinearMap) →
    invN α X = invN α Y

noncomputable def claim_9 : Prop :=
  ∀ (k n : ℕ) [NeZero (2 ^ n - 1)], Nat.Coprime k n → 0 < n →
  ∀ (α : GaloisField 2 n) (hα : isPrimElem α)
    (S : Set (Submodule (ZMod 2) (GaloisField 2 n))),
    isQSteiner S 2 k →
    (∀ i : ℕ, imageSub (mulLE (α ^ i) (pow_ne_zero i hα.1)) S = S) →
    ∃ (s : ℕ) (B : Fin s → Finset (ZMod (2 ^ n - 1))),
      (∀ j : Fin s, (B j).card = 2 ^ k - 1) ∧
      ∀ a : ZMod (2 ^ n - 1), a ≠ 0 →
        (Finset.univ.filter (fun q : Fin s × ZMod (2 ^ n - 1) × ZMod (2 ^ n - 1) =>
          q.2.1 ∈ B q.1 ∧ q.2.2 ∈ B q.1 ∧ q.2.1 ≠ q.2.2 ∧ q.2.1 - q.2.2 = a)).card = 1

noncomputable def claim_10 : Prop :=
  ∀ n : ℕ, Nat.Prime n → 13 ≤ n → n % 6 = 1 →
    ∃ S : Set (Submodule (ZMod 2) (GaloisField 2 n)), isQSteiner S 2 3

theorem pow_prime_pow_injective {p n : ℕ} [Fact p.Prime] {i : ℕ} (hi : i ≤ n) :
    Function.Injective (fun z : GaloisField p n => z ^ (p ^ i)) := by
  intro a b hab
  have h2 := congrArg (fun z : GaloisField p n => z ^ (p ^ (n - i))) hab
  simp only [← pow_mul, ← pow_add, Nat.add_sub_cancel' hi, gf_pow_card] at h2
  exact h2

theorem prove_claim_6 : claim_6 := by
  intro p n _ _ α hα k X Y _ _ hXY
  obtain ⟨i, hi, rfl⟩ := hXY
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hn : 0 < n := Nat.pos_of_ne_zero (primElem_ne_zero_n hα)
  ext y
  simp only [mem_invF]
  constructor
  · rintro ⟨x, hx, hxne, hrho⟩
    refine ⟨x ^ (p ^ i), ?_, pow_ne_zero _ hxne, ?_⟩
    · exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩
    · rw [elogZ_pow_prime_pow hα i hxne, rhoC_pow_mul_prime hp hn]
      exact hrho
  · rintro ⟨y0, hy0, hy0ne, hrho⟩
    obtain ⟨x, hx, hfx⟩ := Submodule.mem_map.mp hy0
    have hfx : x ^ (p ^ i) = y0 := hfx
    have hxne : x ≠ 0 := by
      rintro rfl
      have hpi : 0 < p ^ i := pow_pos (Fact.out : p.Prime).pos i
      rw [zero_pow hpi.ne'] at hfx
      exact hy0ne hfx.symm
    refine ⟨x, hx, hxne, ?_⟩
    rw [← hrho, ← hfx, elogZ_pow_prime_pow hα i hxne, rhoC_pow_mul_prime hp hn]

theorem prove_claim_7 : claim_7 := by
  intro p n _ _ α hα k X Y _ _ hXY
  obtain ⟨i, rfl⟩ := hXY
  have hβ : α ^ i ≠ 0 := pow_ne_zero i hα.1
  ext y
  simp only [mem_invS]
  constructor
  · rintro ⟨x1, x2, hx1, hx2, hx1ne, hx2ne, hne, hdiff⟩
    refine ⟨α ^ i * x1, α ^ i * x2, ?_, ?_, mul_ne_zero hβ hx1ne, mul_ne_zero hβ hx2ne, ?_, ?_⟩
    · exact Submodule.mem_map.mpr ⟨x1, hx1, rfl⟩
    · exact Submodule.mem_map.mpr ⟨x2, hx2, rfl⟩
    · intro h
      exact hne (mul_left_cancel₀ hβ h)
    · rw [elogZ_mul hα hβ hx1ne, elogZ_mul hα hβ hx2ne]
      linear_combination hdiff
  · rintro ⟨y1, y2, hy1, hy2, hn1, hn2, hne, hdiff⟩
    obtain ⟨x1, hx1, hfx1⟩ := Submodule.mem_map.mp hy1
    obtain ⟨x2, hx2, hfx2⟩ := Submodule.mem_map.mp hy2
    have hfx1 : α ^ i * x1 = y1 := hfx1
    have hfx2 : α ^ i * x2 = y2 := hfx2
    have hx1ne : x1 ≠ 0 := by
      rintro rfl
      simp at hfx1
      exact hn1 hfx1.symm
    have hx2ne : x2 ≠ 0 := by
      rintro rfl
      simp at hfx2
      exact hn2 hfx2.symm
    have hne' : x1 ≠ x2 := by
      intro h
      apply hne
      rw [← hfx1, ← hfx2, h]
    refine ⟨x1, x2, hx1, hx2, hx1ne, hx2ne, hne', ?_⟩
    have e1 : elogZ α y1 = elogZ α (α ^ i) + elogZ α x1 := by
      rw [← hfx1]
      exact elogZ_mul hα hβ hx1ne
    have e2 : elogZ α y2 = elogZ α (α ^ i) + elogZ α x2 := by
      rw [← hfx2]
      exact elogZ_mul hα hβ hx2ne
    rw [e1, e2] at hdiff
    linear_combination hdiff

theorem prove_claim_8 : claim_8 := by
  intro p n _ _ α hα k X Y _ _ hXY
  obtain ⟨β, hβ, i, hi, rfl⟩ := hXY
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hn : 0 < n := Nat.pos_of_ne_zero (primElem_ne_zero_n hα)
  ext y
  simp only [mem_invN]
  constructor
  · rintro ⟨x1, x2, hx1, hx2, hx1ne, hx2ne, hne, hdiff⟩
    refine ⟨(β * x1) ^ (p ^ i), (β * x2) ^ (p ^ i), ?_, ?_,
      pow_ne_zero _ (mul_ne_zero hβ hx1ne), pow_ne_zero _ (mul_ne_zero hβ hx2ne), ?_, ?_⟩
    · exact Submodule.mem_map.mpr ⟨x1, hx1, rfl⟩
    · exact Submodule.mem_map.mpr ⟨x2, hx2, rfl⟩
    · intro h
      apply hne
      exact mul_left_cancel₀ hβ (pow_prime_pow_injective (Nat.le_of_lt hi) h)
    · rw [elogZ_pow_prime_pow hα i (mul_ne_zero hβ hx1ne),
        elogZ_pow_prime_pow hα i (mul_ne_zero hβ hx2ne),
        elogZ_mul hα hβ hx1ne, elogZ_mul hα hβ hx2ne]
      have hdiff2 : (p : ZMod (p ^ n - 1)) ^ i * (elogZ α β + elogZ α x1) -
          (p : ZMod (p ^ n - 1)) ^ i * (elogZ α β + elogZ α x2) =
          (p : ZMod (p ^ n - 1)) ^ i * (elogZ α x1 - elogZ α x2) := by ring
      rw [hdiff2, rhoC_pow_mul_prime hp hn]
      exact hdiff
  · rintro ⟨y1, y2, hy1, hy2, hn1, hn2, hne, hdiff⟩
    obtain ⟨x1, hx1, hfx1⟩ := Submodule.mem_map.mp hy1
    obtain ⟨x2, hx2, hfx2⟩ := Submodule.mem_map.mp hy2
    have hfx1 : (β * x1) ^ (p ^ i) = y1 := hfx1
    have hfx2 : (β * x2) ^ (p ^ i) = y2 := hfx2
    have hx1ne : x1 ≠ 0 := by
      rintro rfl
      simp only [mul_zero] at hfx1
      rw [zero_pow (pow_pos (Fact.out : p.Prime).pos i).ne'] at hfx1
      exact hn1 hfx1.symm
    have hx2ne : x2 ≠ 0 := by
      rintro rfl
      simp only [mul_zero] at hfx2
      rw [zero_pow (pow_pos (Fact.out : p.Prime).pos i).ne'] at hfx2
      exact hn2 hfx2.symm
    have hne' : x1 ≠ x2 := by
      intro h
      apply hne
      rw [← hfx1, ← hfx2, h]
    refine ⟨x1, x2, hx1, hx2, hx1ne, hx2ne, hne', ?_⟩
    have e1 : elogZ α y1 = (p : ZMod (p ^ n - 1)) ^ i * (elogZ α β + elogZ α x1) := by
      rw [← hfx1, elogZ_pow_prime_pow hα i (mul_ne_zero hβ hx1ne), elogZ_mul hα hβ hx1ne]
    have e2 : elogZ α y2 = (p : ZMod (p ^ n - 1)) ^ i * (elogZ α β + elogZ α x2) := by
      rw [← hfx2, elogZ_pow_prime_pow hα i (mul_ne_zero hβ hx2ne), elogZ_mul hα hβ hx2ne]
    rw [e1, e2] at hdiff
    have hdiff2 : (p : ZMod (p ^ n - 1)) ^ i * (elogZ α β + elogZ α x1) -
        (p : ZMod (p ^ n - 1)) ^ i * (elogZ α β + elogZ α x2) =
        (p : ZMod (p ^ n - 1)) ^ i * (elogZ α x1 - elogZ α x2) := by ring
    rw [hdiff2, rhoC_pow_mul_prime hp hn] at hdiff
    exact hdiff

noncomputable def claim_11 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (α : GaloisField p n) (hα : isPrimElem α),
    Nat.card (Subgroup.zpowers (mulLE α hα.1)) = p ^ n - 1

theorem prove_claim_11 : claim_11 := by
  intro p n _ α hα
  have e : mulLE α hα.1 = mulUnitsHom (Units.mk0 α hα.1) := by
    ext x
    simp [mulUnitsHom, mulLE_apply]
  rw [Nat.card_zpowers, e, orderOf_injective mulUnitsHom mulUnitsHom_injective
    (Units.mk0 α hα.1), primElem_orderOf hα]

noncomputable def claim_12 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (x : GaloisField p n), x ^ (p ^ n) = x

theorem prove_claim_12 : claim_12 := by
  intro p n _ x
  exact gf_pow_card x

noncomputable def claim_13 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (α : GaloisField p n) (hα : isPrimElem α)
    (x : GaloisField p n), x ≠ 0 → elogZ α (α * x) = elogZ α x + 1

theorem prove_claim_13 : claim_13 := by
  intro p n _ α hα x hx
  have hα1 : elogZ α α = 1 := by
    have e : α ^ (1 : ZMod (p ^ n - 1)).val = α := by
      by_cases hm1 : p ^ n - 1 = 1
      · obtain ⟨i, hi, hiα⟩ := hα.2 α hα.1
        have hi0 : i = 0 := by omega
        subst hi0
        simp only [pow_zero] at hiα
        have hv : (1 : ZMod (p ^ n - 1)).val = 0 := by rw [hm1]; decide
        rw [hv, pow_zero]
        exact hiα
      · have hm : 0 < p ^ n - 1 := primElem_card_pos hα
        haveI : Fact (1 < p ^ n - 1) := ⟨by omega⟩
        rw [ZMod.val_one, pow_one]
    have h2 := elogZ_expZ hα (1 : ZMod (p ^ n - 1))
    rwa [e] at h2
  rw [elogZ_mul hα hα.1 hx, hα1, add_comm]

noncomputable def claim_14 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (α : GaloisField p n) (hα : isPrimElem α)
    (x : GaloisField p n), x ≠ 0 →
    elogZ α (x ^ p) = (p : ZMod (p ^ n - 1)) * elogZ α x

theorem prove_claim_14 : claim_14 := by
  intro p n _ α hα x hx
  exact elogZ_pow_prime hα hx

noncomputable def claim_15 : Prop :=
  ∀ (p n : ℕ), 1 < p → 0 < n → ∀ x : ZMod (p ^ n - 1),
    rhoC p n ((p : ZMod (p ^ n - 1)) * x) = rhoC p n x

theorem prove_claim_15 : claim_15 := by
  intro p n hp hn x
  exact rhoC_mul_prime hp hn x

noncomputable def claim_16 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime]
    (S1 S2 : Set (Submodule (ZMod p) (GaloisField p n)))
    (g a : GaloisField p n ≃ₗ[ZMod p] GaloisField p n),
    imageSub g S1 = S2 → imageSub a S1 = S1 →
    imageSub ((g.symm.trans a).trans g) S2 = S2

theorem prove_claim_16 : claim_16 := by
  intro p n _ S1 S2 g a hg ha
  have hback : imageSub g.symm S2 = S1 := by
    rw [← hg, ← imageSub_trans,
      show g.trans g.symm = LinearEquiv.refl (ZMod p) (GaloisField p n) by ext x; simp,
      imageSub_refl]
  rw [imageSub_trans, imageSub_trans, hback, ha, hg]

noncomputable def claim_17 : Prop :=
  ∀ (n : ℕ) [NeZero (2 ^ n - 1)], 0 < n → ∀ a : ZMod (2 ^ n - 1),
    (Finset.univ.filter (fun q : ZMod (2 ^ n - 1) × ZMod (2 ^ n - 1) =>
      q.1 - q.2 = a)).card = 2 ^ n - 1

theorem prove_claim_17 : claim_17 := by
  intro n _ hn a
  have h2n : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  haveI : NeZero (2 ^ n - 1) := ⟨by omega⟩
  calc (Finset.univ.filter (fun q : ZMod (2 ^ n - 1) × ZMod (2 ^ n - 1) =>
        q.1 - q.2 = a)).card
      = Finset.univ.card := by
        apply Finset.card_bij (fun q _ => q.2)
        · intro q _
          exact Finset.mem_univ q.2
        · intro q1 hq1 q2 hq2 h
          obtain ⟨a1, b1⟩ := q1
          obtain ⟨a2, b2⟩ := q2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
          have hb : b1 = b2 := h
          exact Prod.ext (by linear_combination hq1 - hq2 + hb) hb
        · intro z _
          exact ⟨(a + z, z), by simp, rfl⟩
    _ = 2 ^ n - 1 := by rw [Finset.card_univ, ZMod.card]

noncomputable def claim_18 : Prop :=
  ∀ (k n : ℕ), 2 ≤ k → 0 < n →
    (((2 : ℚ) ^ (n - 1) - 1) / ((2 : ℚ) ^ k - 1) / (((2 : ℚ) ^ (k - 1) - 1)) *
      (((2 : ℚ) ^ k - 1) * ((2 : ℚ) ^ k - 2))) = (2 : ℚ) ^ n - 2

theorem prove_claim_18 : claim_18 := by
  intro k n hk hn
  have hkn1 : (2 : ℚ) ^ k ≥ 4 := by
    have h1 : (2 : ℚ) ^ 2 ≤ (2 : ℚ) ^ k :=
      pow_le_pow_right₀ (by norm_num) hk
    norm_num at h1 ⊢
    exact h1
  have hkn2 : (2 : ℚ) ^ (k - 1) ≥ 2 := by
    have h1 : (2 : ℚ) ^ 1 ≤ (2 : ℚ) ^ (k - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    simpa using h1
  have hk1 : ((2 : ℚ) ^ k - 1) ≠ 0 := by linarith
  have hk2 : ((2 : ℚ) ^ (k - 1) - 1) ≠ 0 := by linarith
  have keyk : (2 : ℚ) ^ k - 2 = 2 * ((2 : ℚ) ^ (k - 1) - 1) := by
    have e : (2 : ℚ) ^ k = 2 * (2 : ℚ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [pow_succ]
      ring
    rw [e]
    ring
  have keyn : (2 : ℚ) ^ n = 2 * (2 : ℚ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [pow_succ]
    ring
  rw [keyk, keyn]
  field_simp

noncomputable def claim_19 : Prop :=
  gaussBinom 2 13 2 = 11180715 ∧ gaussBinom 2 13 3 = 3269560515 ∧
  gaussBinom 2 13 2 / gaussBinom 2 3 2 = 1597245

theorem prove_claim_19 : claim_19 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [gaussBinom, Finset.prod_range_succ]

noncomputable def claim_20 : Prop :=
  gaussBinom 2 13 2 / 106483 = 105 ∧ gaussBinom 2 13 3 / 106483 = 30705 ∧
  (gaussBinom 2 13 2 / gaussBinom 2 3 2) / 106483 = 15

theorem prove_claim_20 : claim_20 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [gaussBinom, Finset.prod_range_succ]

noncomputable def claim_21 : Prop :=
  ∀ (n : ℕ) (α : GaloisField 2 n) (hα : isPrimElem α) (i a : ZMod (2 ^ n - 1)), a ≠ 0 →
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {α ^ i.val, α ^ (i + a).val}) = 2

theorem prove_claim_21 : claim_21 := by
  intro n α hα i a ha
  set x : GaloisField 2 n := α ^ i.val with hxdef
  set y : GaloisField 2 n := α ^ (i + a).val with hydef
  have hx0 : x ≠ 0 := pow_ne_zero _ hα.1
  have hy0 : y ≠ 0 := pow_ne_zero _ hα.1
  have hxy : x ≠ y := by
    intro h
    have e1 : elogZ α x = i := elogZ_expZ hα i
    have e2 : elogZ α y = i + a := elogZ_expZ hα (i + a)
    have h3 : i = i + a := by
      calc i = elogZ α x := e1.symm
      _ = elogZ α y := congrArg (elogZ α) h
      _ = i + a := e2
    have h4 : a = 0 := by linear_combination -h3
    exact ha h4
  have hli : LinearIndependent (ZMod 2) ![x, y] := by
    rw [LinearIndependent.pair_iff]
    intro c d hcd
    have hall : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hall c with rfl | rfl <;> rcases hall d with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · simp at hcd
      exact absurd hcd hy0
    · simp at hcd
      exact absurd hcd hx0
    · exfalso
      apply hxy
      simp only [one_smul] at hcd
      have h2 : x = -y := eq_neg_of_add_eq_zero_left hcd
      rw [h2, CharTwo.neg_eq]
  have hrange : Set.range ![x, y] = {x, y} := by
    ext z
    simp [Matrix.range_cons]
    tauto
  rw [← hrange]
  rw [finrank_span_eq_card hli]
  simp

noncomputable def claim_22 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] [Fintype (GaloisField p n)] (α : GaloisField p n)
    (hα : isPrimElem α) (X : Submodule (ZMod p) (GaloisField p n)),
    invN α (X.map (mulLE α hα.1).toLinearMap) = invN α X

theorem prove_claim_22 : claim_22 := by
  intro p n _ _ α hα X
  ext y
  simp only [mem_invN]
  constructor
  · rintro ⟨y1, y2, hy1, hy2, hn1, hn2, hne, hdiff⟩
    obtain ⟨x1, hx1, hfx1⟩ := Submodule.mem_map.mp hy1
    obtain ⟨x2, hx2, hfx2⟩ := Submodule.mem_map.mp hy2
    have hfx1 : α * x1 = y1 := hfx1
    have hfx2 : α * x2 = y2 := hfx2
    have hx1ne : x1 ≠ 0 := by
      rintro rfl
      simp at hfx1
      exact hn1 hfx1.symm
    have hx2ne : x2 ≠ 0 := by
      rintro rfl
      simp at hfx2
      exact hn2 hfx2.symm
    have hne' : x1 ≠ x2 := by
      intro h
      apply hne
      rw [← hfx1, ← hfx2, h]
    refine ⟨x1, x2, hx1, hx2, hx1ne, hx2ne, hne', ?_⟩
    have e : elogZ α y1 - elogZ α y2 = elogZ α x1 - elogZ α x2 := by
      rw [← hfx1, ← hfx2, elogZ_mul hα hα.1 hx1ne, elogZ_mul hα hα.1 hx2ne]
      abel
    rw [e] at hdiff
    exact hdiff
  · rintro ⟨x1, x2, hx1, hx2, hx1ne, hx2ne, hne, hdiff⟩
    refine ⟨α * x1, α * x2, ?_, ?_, mul_ne_zero hα.1 hx1ne, mul_ne_zero hα.1 hx2ne, ?_, ?_⟩
    · exact Submodule.mem_map.mpr ⟨x1, hx1, rfl⟩
    · exact Submodule.mem_map.mpr ⟨x2, hx2, rfl⟩
    · intro h
      exact hne (mul_left_cancel₀ hα.1 h)
    · have e : elogZ α (α * x1) - elogZ α (α * x2) = elogZ α x1 - elogZ α x2 := by
        rw [elogZ_mul hα hα.1 hx1ne, elogZ_mul hα hα.1 hx2ne]
        abel
      rw [e]
      exact hdiff

noncomputable def claim_23 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] [Fintype (GaloisField p n)] (α : GaloisField p n)
    (hα : isPrimElem α) (i : ℕ) (hi : i ≤ n) (X : Submodule (ZMod p) (GaloisField p n)),
    invN α (X.map (frobLE i hi).toLinearMap) = invN α X

theorem prove_claim_23 : claim_23 := by
  intro p n _ _ α hα i hi X
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hn : 0 < n := Nat.pos_of_ne_zero (primElem_ne_zero_n hα)
  ext y
  simp only [mem_invN]
  constructor
  · rintro ⟨y1, y2, hy1, hy2, hn1, hn2, hne, hdiff⟩
    obtain ⟨x1, hx1, hfx1⟩ := Submodule.mem_map.mp hy1
    obtain ⟨x2, hx2, hfx2⟩ := Submodule.mem_map.mp hy2
    have hfx1 : x1 ^ (p ^ i) = y1 := hfx1
    have hfx2 : x2 ^ (p ^ i) = y2 := hfx2
    have hx1ne : x1 ≠ 0 := by
      rintro rfl
      have hpi : 0 < p ^ i := pow_pos (Fact.out : p.Prime).pos i
      rw [zero_pow hpi.ne'] at hfx1
      exact hn1 hfx1.symm
    have hx2ne : x2 ≠ 0 := by
      rintro rfl
      have hpi : 0 < p ^ i := pow_pos (Fact.out : p.Prime).pos i
      rw [zero_pow hpi.ne'] at hfx2
      exact hn2 hfx2.symm
    have hne' : x1 ≠ x2 := by
      intro h
      apply hne
      rw [← hfx1, ← hfx2, h]
    refine ⟨x1, x2, hx1, hx2, hx1ne, hx2ne, hne', ?_⟩
    have e1 : elogZ α y1 = (p : ZMod (p ^ n - 1)) ^ i * elogZ α x1 := by
      rw [← hfx1]
      exact elogZ_pow_prime_pow hα i hx1ne
    have e2 : elogZ α y2 = (p : ZMod (p ^ n - 1)) ^ i * elogZ α x2 := by
      rw [← hfx2]
      exact elogZ_pow_prime_pow hα i hx2ne
    rw [e1, e2] at hdiff
    have e : (p : ZMod (p ^ n - 1)) ^ i * elogZ α x1 -
        (p : ZMod (p ^ n - 1)) ^ i * elogZ α x2 =
        (p : ZMod (p ^ n - 1)) ^ i * (elogZ α x1 - elogZ α x2) := by ring
    rw [e, rhoC_pow_mul_prime hp hn] at hdiff
    exact hdiff
  · rintro ⟨x1, x2, hx1, hx2, hx1ne, hx2ne, hne, hdiff⟩
    refine ⟨x1 ^ (p ^ i), x2 ^ (p ^ i), ?_, ?_, pow_ne_zero _ hx1ne, pow_ne_zero _ hx2ne, ?_, ?_⟩
    · exact Submodule.mem_map.mpr ⟨x1, hx1, rfl⟩
    · exact Submodule.mem_map.mpr ⟨x2, hx2, rfl⟩
    · intro h
      exact hne (pow_prime_pow_injective hi h)
    · rw [elogZ_pow_prime_pow hα i hx1ne, elogZ_pow_prime_pow hα i hx2ne]
      have e : (p : ZMod (p ^ n - 1)) ^ i * elogZ α x1 -
          (p : ZMod (p ^ n - 1)) ^ i * elogZ α x2 =
          (p : ZMod (p ^ n - 1)) ^ i * (elogZ α x1 - elogZ α x2) := by ring
      rw [e, rhoC_pow_mul_prime hp hn]
      exact hdiff

-- MARKER8

end Audit.A2706

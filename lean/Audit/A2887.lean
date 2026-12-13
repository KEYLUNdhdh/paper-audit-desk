import Mathlib

set_option autoImplicit false

namespace Audit.A2887

structure YoungDiag (d n : ℕ) where
  rows : Fin d → ℕ
  antitone : Antitone rows
  sum_eq : ∑ i : Fin d, rows i = n

def rowOffset {d n : ℕ} (lam : YoungDiag d n) (i : Fin d) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin d => j < i), lam.rows j

theorem rowOffset_add_lt {d n : ℕ} (lam : YoungDiag d n) (i : Fin d) (c : Fin (lam.rows i)) :
    rowOffset lam i + c.val < n := by
  have hsub : Finset.univ.filter (fun j : Fin d => j < i) ⊆ Finset.univ.erase i := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_erase.mpr ⟨ne_of_lt hj, Finset.mem_univ j⟩
  have h1 : rowOffset lam i ≤ ∑ j ∈ Finset.univ.erase i, lam.rows j :=
    Finset.sum_le_sum_of_subset_of_nonneg (f := lam.rows) hsub (fun _ _ _ => Nat.zero_le _)
  have h2 : ∑ j ∈ Finset.univ.erase i, lam.rows j + lam.rows i = ∑ j : Fin d, lam.rows j :=
    Finset.sum_erase_add Finset.univ lam.rows (Finset.mem_univ i)
  have hsum : rowOffset lam i + lam.rows i ≤ n := by
    have h3 : rowOffset lam i + lam.rows i ≤ ∑ j : Fin d, lam.rows j := by omega
    rw [lam.sum_eq] at h3
    exact h3
  omega

theorem rowOffset_add_le_rowOffset {d n : ℕ} (lam : YoungDiag d n) {i₁ i₂ : Fin d} (h : i₁ < i₂) :
    rowOffset lam i₁ + lam.rows i₁ ≤ rowOffset lam i₂ := by
  have hsub : insert i₁ (Finset.univ.filter (fun j : Fin d => j < i₁)) ⊆
      Finset.univ.filter (fun j : Fin d => j < i₂) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hj with rfl | hj
    · exact h
    · exact lt_trans hj h
  have hnotmem : i₁ ∉ Finset.univ.filter (fun j : Fin d => j < i₁) := by
    simp
  have hsum : ∑ j ∈ insert i₁ (Finset.univ.filter (fun j : Fin d => j < i₁)), lam.rows j ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin d => j < i₂), lam.rows j :=
    Finset.sum_le_sum_of_subset_of_nonneg (f := lam.rows) hsub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert hnotmem] at hsum
  unfold rowOffset
  omega

def boxToFin {d n : ℕ} (lam : YoungDiag d n) (b : Σ i : Fin d, Fin (lam.rows i)) : Fin n :=
  ⟨rowOffset lam b.1 + b.2.val, rowOffset_add_lt lam b.1 b.2⟩

theorem boxToFin_injective {d n : ℕ} (lam : YoungDiag d n) :
    Function.Injective (boxToFin lam) := by
  intro b₁ b₂ h
  have hval : rowOffset lam b₁.1 + b₁.2.val = rowOffset lam b₂.1 + b₂.2.val :=
    congrArg Fin.val h
  rcases lt_trichotomy b₁.1 b₂.1 with hlt | heq | hgt
  · have hle := rowOffset_add_le_rowOffset lam hlt
    have hc := b₁.2.isLt
    omega
  · rcases b₁ with ⟨i₁, c₁⟩
    rcases b₂ with ⟨i₂, c₂⟩
    dsimp only at heq hval
    subst heq
    have hc : c₁.val = c₂.val := by omega
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hc))
  · have hle := rowOffset_add_le_rowOffset lam hgt
    have hc := b₂.2.isLt
    omega

noncomputable def boxEquiv {d n : ℕ} (lam : YoungDiag d n) :
    (Σ i : Fin d, Fin (lam.rows i)) ≃ Fin n :=
  Equiv.ofBijective (boxToFin lam)
    ((Fintype.bijective_iff_injective_and_card (boxToFin lam)).mpr
      ⟨boxToFin_injective lam, by
        simp [Fintype.card_sigma, lam.sum_eq]⟩)

noncomputable def boxRow {d n : ℕ} (lam : YoungDiag d n) (k : Fin n) : Fin d :=
  ((boxEquiv lam).symm k).1

noncomputable def boxCol {d n : ℕ} (lam : YoungDiag d n) (k : Fin n) : ℕ :=
  ((boxEquiv lam).symm k).2.val

def colCount {d n : ℕ} (lam : YoungDiag d n) (hd : 0 < d) : ℕ :=
  lam.rows ⟨0, hd⟩

def colLen {d n : ℕ} (lam : YoungDiag d n) (c : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin d => c < lam.rows i)).card

theorem colLen_le_d {d n : ℕ} (lam : YoungDiag d n) (c : ℕ) : colLen lam c ≤ d := by
  unfold colLen
  calc (Finset.univ.filter (fun i : Fin d => c < lam.rows i)).card
      ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_filter_le _ _
    _ = d := Fintype.card_fin d

theorem colLen_spec {d n : ℕ} (lam : YoungDiag d n) (c : ℕ) (i : Fin d) :
    i.val < colLen lam c ↔ c < lam.rows i := by
  have hset : Finset.univ.filter (fun j : Fin d => c < lam.rows j) =
      Finset.univ.filter (fun j : Fin d => j.val < colLen lam c) := by
    have hdown : ∀ j₁ j₂ : Fin d, j₁ ≤ j₂ → c < lam.rows j₂ → c < lam.rows j₁ :=
      fun j₁ j₂ hle hlt => lt_of_lt_of_le hlt (lam.antitone hle)
    by_contra hne
    have hcard_eq : (Finset.univ.filter (fun j : Fin d => c < lam.rows j)).card =
        (Finset.univ.filter (fun j : Fin d => j.val < colLen lam c)).card := by
      have hcard_lt : (Finset.univ.filter (fun j : Fin d => j.val < colLen lam c)).card =
          colLen lam c := by
        have hle := colLen_le_d lam c
        have hbij : (Finset.univ.filter (fun j : Fin d => j.val < colLen lam c)).card =
            (Finset.range (colLen lam c)).card := by
          apply Finset.card_bij (fun j _ => j.val)
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
            exact hj
          · intro j₁ _ j₂ _ h
            exact Fin.ext h
          · intro m hm
            rw [Finset.mem_range] at hm
            refine ⟨⟨m, lt_of_lt_of_le hm hle⟩, ?_, rfl⟩
            simp [hm]
        rw [hbij, Finset.card_range]
      rw [hcard_lt]
      rfl
    have hnot_sub : ¬ Finset.univ.filter (fun j : Fin d => c < lam.rows j) ⊆
        Finset.univ.filter (fun j : Fin d => j.val < colLen lam c) := by
      intro hsub
      exact hne (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm))
    rw [Finset.not_subset] at hnot_sub
    rcases hnot_sub with ⟨j₀, hj₀_in, hj₀_out⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj₀_in hj₀_out
    have hsub2 : Finset.univ.filter (fun j : Fin d => j.val ≤ j₀.val) ⊆
        Finset.univ.filter (fun j : Fin d => c < lam.rows j) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hdown j j₀ hj hj₀_in
    have hcard2 := Finset.card_le_card hsub2
    have hcard_le : (Finset.univ.filter (fun j : Fin d => j.val ≤ j₀.val)).card = j₀.val + 1 := by
      have hbij : (Finset.univ.filter (fun j : Fin d => j.val ≤ j₀.val)).card =
          (Finset.range (j₀.val + 1)).card := by
        apply Finset.card_bij (fun j _ => j.val)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
          omega
        · intro j₁ _ j₂ _ h
          exact Fin.ext h
        · intro m hm
          rw [Finset.mem_range] at hm
          refine ⟨⟨m, lt_of_le_of_lt (Nat.le_of_lt_succ hm) j₀.isLt⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
      rw [hbij, Finset.card_range]
    rw [hcard_le] at hcard2
    unfold colLen at hj₀_out
    omega
  have hmem : i ∈ Finset.univ.filter (fun j : Fin d => c < lam.rows j) ↔
      i ∈ Finset.univ.filter (fun j : Fin d => j.val < colLen lam c) := by
    rw [hset]
  simpa using hmem.symm

def colBoxToBox {d n : ℕ} (lam : YoungDiag d n) (hd : 0 < d)
    (x : Σ c : Fin (colCount lam hd), Fin (colLen lam c.val)) :
    Σ i : Fin d, Fin (lam.rows i) :=
  let i : Fin d := ⟨x.2.val, lt_of_lt_of_le x.2.isLt (colLen_le_d lam x.1.val)⟩
  ⟨i, ⟨x.1.val, (colLen_spec lam x.1.val i).mp x.2.isLt⟩⟩

def boxToColBox {d n : ℕ} (lam : YoungDiag d n) (hd : 0 < d)
    (b : Σ i : Fin d, Fin (lam.rows i)) :
    Σ c : Fin (colCount lam hd), Fin (colLen lam c.val) :=
  let h0le : (⟨0, hd⟩ : Fin d) ≤ b.1 := Nat.zero_le b.1.val
  let c : Fin (colCount lam hd) :=
    ⟨b.2.val, lt_of_lt_of_le b.2.isLt (lam.antitone h0le)⟩
  ⟨c, ⟨b.1.val, (colLen_spec lam b.2.val b.1).mpr b.2.isLt⟩⟩

noncomputable def colBoxEquiv {d n : ℕ} (lam : YoungDiag d n) (hd : 0 < d) :
    (Σ c : Fin (colCount lam hd), Fin (colLen lam c.val)) ≃ Fin n :=
  { toFun := fun x => boxEquiv lam (colBoxToBox lam hd x)
    invFun := fun k => boxToColBox lam hd ((boxEquiv lam).symm k)
    left_inv := by
      intro ⟨⟨c, hc⟩, ⟨r, hr⟩⟩
      simp only [Equiv.symm_apply_apply]
      rfl
    right_inv := by
      intro k
      dsimp only
      have h : colBoxToBox lam hd (boxToColBox lam hd ((boxEquiv lam).symm k)) =
          (boxEquiv lam).symm k := by
        cases h0 : (boxEquiv lam).symm k with
        | mk i c =>
          cases i
          cases c
          rfl
      rw [h, Equiv.apply_symm_apply] }

noncomputable def colEntry {d n : ℕ} (lam : YoungDiag d n) (hd : 0 < d)
    (a : Fin n → Fin d) (c : Fin (colCount lam hd)) (r : Fin (colLen lam c.val)) : Fin d :=
  a (colBoxEquiv lam hd ⟨c, r⟩)

abbrev TensorSpace (d n : ℕ) := EuclideanSpace ℂ (Fin n → Fin d)

noncomputable def basisVec {d n : ℕ} (a : Fin n → Fin d) : TensorSpace d n :=
  EuclideanSpace.single a (1 : ℂ)

noncomputable def tildePi {d n : ℕ} (τ : Equiv.Perm (Fin n)) :
    TensorSpace d n →ₗ[ℂ] TensorSpace d n :=
  { toFun := fun v => WithLp.toLp 2 (fun a => v.ofLp (a ∘ τ))
    map_add' := fun v w => by ext a; rfl
    map_smul' := fun c v => by ext a; rfl }

def rowSubgroup {d n : ℕ} (lam : YoungDiag d n) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | ∀ k : Fin n, boxRow lam (σ k) = boxRow lam k}
  mul_mem' := fun {σ τ} hσ hτ k => by
    change boxRow lam (σ (τ k)) = boxRow lam k
    rw [hσ (τ k), hτ k]
  one_mem' := fun k => rfl
  inv_mem' := fun {σ} hσ k => by
    have h := hσ (σ⁻¹ k)
    simpa using h.symm

def colSubgroup {d n : ℕ} (lam : YoungDiag d n) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {τ | ∀ k : Fin n, boxCol lam (τ k) = boxCol lam k}
  mul_mem' := fun {σ τ} hσ hτ k => by
    change boxCol lam (σ (τ k)) = boxCol lam k
    rw [hσ (τ k), hτ k]
  one_mem' := fun k => rfl
  inv_mem' := fun {σ} hσ k => by
    have h := hσ (σ⁻¹ k)
    simpa using h.symm

noncomputable instance instDecidableMemRowSubgroup {d n : ℕ} (lam : YoungDiag d n) :
    DecidablePred (· ∈ rowSubgroup lam) :=
  fun σ => Fintype.decidableForallFintype (p := fun k : Fin n => boxRow lam (σ k) = boxRow lam k)

noncomputable instance instDecidableMemColSubgroup {d n : ℕ} (lam : YoungDiag d n) :
    DecidablePred (· ∈ colSubgroup lam) :=
  fun τ => Fintype.decidableForallFintype (p := fun k : Fin n => boxCol lam (τ k) = boxCol lam k)

noncomputable def pOp {d n : ℕ} (lam : YoungDiag d n) :
    TensorSpace d n →ₗ[ℂ] TensorSpace d n :=
  ∑ σ : rowSubgroup lam, tildePi σ.val

noncomputable def qOp {d n : ℕ} (lam : YoungDiag d n) :
    TensorSpace d n →ₗ[ℂ] TensorSpace d n :=
  ∑ τ : colSubgroup lam, ((Equiv.Perm.sign τ.val : ℤ) : ℂ) • tildePi τ.val

noncomputable def youngSymm {d n : ℕ} (lam : YoungDiag d n) :
    TensorSpace d n →ₗ[ℂ] TensorSpace d n :=
  (qOp lam).comp (pOp lam)

noncomputable def irrepSpace {d n : ℕ} (lam : YoungDiag d n) : Submodule ℂ (TensorSpace d n) :=
  LinearMap.range (youngSymm lam)

noncomputable def tensorPowOp {d n : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) :
    TensorSpace d n →ₗ[ℂ] TensorSpace d n :=
  { toFun := fun v => WithLp.toLp 2 (fun a => ∑ b : Fin n → Fin d, (∏ k : Fin n, U (a k) (b k)) * v.ofLp b)
    map_add' := fun v w => by
      ext a
      simp [mul_add, Finset.sum_add_distrib]
    map_smul' := fun c v => by
      ext a
      change ∑ b : Fin n → Fin d, (∏ k : Fin n, U (a k) (b k)) * (c * v.ofLp b) =
        c * ∑ b : Fin n → Fin d, (∏ k : Fin n, U (a k) (b k)) * v.ofLp b
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => by ring) }

abbrev UpperIdx (d : ℕ) := {p : Fin d × Fin d // p.1 < p.2}

def isSemistandard {d n : ℕ} (lam : YoungDiag d n) (a : Fin n → Fin d) : Prop :=
  (∀ k₁ k₂ : Fin n, boxRow lam k₁ = boxRow lam k₂ → boxCol lam k₁ ≤ boxCol lam k₂ → a k₁ ≤ a k₂) ∧
  (∀ k₁ k₂ : Fin n, boxCol lam k₁ = boxCol lam k₂ → boxRow lam k₁ < boxRow lam k₂ → a k₁ < a k₂)

noncomputable def mOfTableau {d n : ℕ} (lam : YoungDiag d n) (a : Fin n → Fin d) :
    UpperIdx d → ℕ :=
  fun p => (Finset.univ.filter (fun k : Fin n => boxRow lam k = p.val.1 ∧ a k = p.val.2)).card

def mNorm {d : ℕ} (m : UpperIdx d → ℕ) : ℕ :=
  ∑ p : UpperIdx d, m p

noncomputable def ketTableau {d n : ℕ} (lam : YoungDiag d n) (a : Fin n → Fin d) :
    irrepSpace lam :=
  (((‖youngSymm lam (basisVec a)‖ : ℝ)⁻¹ : ℝ) : ℂ) •
    ⟨youngSymm lam (basisVec a), ⟨basisVec a, rfl⟩⟩

noncomputable def ketZero {d n : ℕ} (lam : YoungDiag d n) : irrepSpace lam :=
  ketTableau lam (boxRow lam)

noncomputable abbrev FockSpace (d : ℕ) := lp (fun _ : UpperIdx d → ℕ => ℂ) 2

noncomputable def fockBasis {d : ℕ} (m : UpperIdx d → ℕ) : FockSpace d :=
  lp.single 2 m (1 : ℂ)

def claim_1 : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    ∃ C : ℝ, 0 < C ∧
      ∀ (η : ℝ), η < 2 / 9 →
        ∃ Ctilde : ℝ, 0 < Ctilde ∧
          ∀ (δ : ℝ), 0 < δ →
            ∀ (n : ℕ), (C / δ ^ 2) ^ ((1 : ℝ) / (1 - 3 * η)) < (n : ℝ) →
              ∀ (lam : YoungDiag d n),
                (∀ i : Fin d,
                  δ * (n : ℝ) ≤ (lam.rows i : ℝ) -
                    (if h : i.val + 1 < d then (lam.rows ⟨i.val + 1, h⟩ : ℝ) else 0)) →
                ∃ V : irrepSpace lam →ₗᵢ[ℂ] FockSpace d,
                  V (ketZero lam) = fockBasis 0 ∧
                  ∀ (a : Fin n → Fin d),
                    isSemistandard lam a →
                    (mNorm (mOfTableau lam a) : ℝ) ≤ (n : ℝ) ^ η →
                    ∀ v : irrepSpace lam,
                      inner ℂ (fockBasis (mOfTableau lam a)) (V v) =
                        ((1 / Real.sqrt (1 + (Ctilde * (n : ℝ)) ^ ((9 * η - 2) / 12) /
                          δ ^ ((1 : ℝ) / 3)) : ℝ) : ℂ) *
                          inner ℂ (ketTableau lam a) v

def claim_2 : Prop :=
  ∀ (d n : ℕ) (hd : 0 < d) (lam : YoungDiag d n)
    (U : Matrix (Fin d) (Fin d) ℂ),
    U ∈ Matrix.unitaryGroup (Fin d) ℂ →
    ∀ (a b : Fin n → Fin d),
      inner ℂ (basisVec a) (qOp lam (tensorPowOp U (basisVec b))) =
        ∏ c : Fin (colCount lam hd),
          Matrix.det (Matrix.of (fun i j : Fin (colLen lam c.val) =>
            U (colEntry lam hd a c i) (colEntry lam hd b c j)))

def claim_3 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ x : ℕ → ℂ,
      Asymptotics.IsBigO Filter.atTop x (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2 - ε)) →
      ∃ r : ℕ → ℂ,
        (∀ n : ℕ, (1 + x n / (n : ℂ)) ^ n = Complex.exp (x n) * (1 + r n)) ∧
        Asymptotics.IsBigO Filter.atTop r (fun n : ℕ => (n : ℝ) ^ (-ε))

def claim_4 : Prop :=
  ∀ (d n : ℕ), 1 ≤ d →
    ∀ (lam : YoungDiag d n) (a b : Fin n → Fin d),
      isSemistandard lam a →
      isSemistandard lam b →
      (∃ i : Fin d,
        (∑ p ∈ Finset.univ.filter (fun p : UpperIdx d => p.val.1 = i), (mOfTableau lam a p : ℤ)) -
        (∑ p ∈ Finset.univ.filter (fun p : UpperIdx d => p.val.2 = i), (mOfTableau lam a p : ℤ)) ≠
        (∑ p ∈ Finset.univ.filter (fun p : UpperIdx d => p.val.1 = i), (mOfTableau lam b p : ℤ)) -
        (∑ p ∈ Finset.univ.filter (fun p : UpperIdx d => p.val.2 = i), (mOfTableau lam b p : ℤ))) →
      inner ℂ (ketTableau lam a) (ketTableau lam b) = 0

def claim_5 : Prop :=
  ∀ (H K : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K],
    ¬ FiniteDimensional ℂ K →
    ∀ A : H →L[ℂ] K,
      (∀ x : H, ‖A x‖ ≤ ‖x‖) →
      (∃ R : H →L[ℂ] K,
        Isometry (A + R) ∧
        (∀ x y : H, inner ℂ (A x) (R y) = 0)) ∧
      (∀ R : H →L[ℂ] K,
        Isometry (A + R) →
        (∀ x y : H, inner ℂ (A x) (R y) = 0) →
        ∀ φ : H, ‖φ‖ = 1 → ‖R φ‖ ^ 2 = 1 - ‖A φ‖ ^ 2)

def claim_6 : Prop :=
  ∀ (d n : ℕ), 1 ≤ d →
    ∀ (lam : YoungDiag d n) (a b : Fin n → Fin d),
      inner ℂ (youngSymm lam (basisVec a)) (youngSymm lam (basisVec b)) =
        ((∏ i : Fin d, (i.val + 1) ^ (lam.rows i -
          if h : i.val + 1 < d then lam.rows ⟨i.val + 1, h⟩ else 0) : ℕ) : ℂ) *
          inner ℂ (pOp lam (basisVec a)) (youngSymm lam (basisVec b))

def claim_7 : Prop :=
  ∀ (d n : ℕ), 1 ≤ d →
    ∀ (lam : YoungDiag d n),
      pOp lam (basisVec (boxRow lam)) =
        ((∏ i : Fin d, (lam.rows i).factorial : ℕ) : ℂ) • basisVec (boxRow lam)

def claim_8 : Prop :=
  ∀ (d n : ℕ), 1 ≤ d →
    ∀ (lam : YoungDiag d n),
      (ketZero lam : TensorSpace d n) =
        ((1 / (∏ i : Fin d, ((lam.rows i).factorial : ℝ) *
          Real.sqrt (((i.val + 1) ^ (lam.rows i -
            if h : i.val + 1 < d then lam.rows ⟨i.val + 1, h⟩ else 0) : ℕ) : ℝ)) : ℝ) : ℂ) •
          youngSymm lam (basisVec (boxRow lam))

def claim_9 : Prop :=
  ∀ (d n : ℕ), 1 ≤ d →
    ∀ (lam : YoungDiag d n),
      let f : {a : Fin n → Fin d // isSemistandard lam a} → irrepSpace lam :=
        fun a => ⟨youngSymm lam (basisVec a.val), ⟨basisVec a.val, rfl⟩⟩
      LinearIndependent ℂ f ∧ Submodule.span ℂ (Set.range f) = ⊤

def mDist {d : ℕ} (m l : UpperIdx d → ℕ) : ℕ :=
  ∑ p : UpperIdx d, Int.natAbs ((l p : ℤ) - (m p : ℤ))

def claim_10 : Prop :=
  ∀ (d : ℕ), 1 ≤ d →
    ∃ C K : ℝ, 0 < C ∧ 0 ≤ K ∧
      ∀ (η : ℝ), η < 1 / 3 →
        ∃ C' : ℝ, 0 < C' ∧
          ∀ (δ : ℝ), 0 < δ →
            ∀ (n : ℕ), C * (n : ℝ) ^ (3 * η - 1) / δ ^ 2 < 1 →
              ∀ (lam : YoungDiag d n),
                (∀ i : Fin d,
                  δ * (n : ℝ) < (lam.rows i : ℝ) -
                    (if h : i.val + 1 < d then (lam.rows ⟨i.val + 1, h⟩ : ℝ) else 0)) →
                ∀ (a b : Fin n → Fin d),
                  isSemistandard lam a →
                  isSemistandard lam b →
                  mNorm (mOfTableau lam b) ≤ mNorm (mOfTableau lam a) →
                  (mNorm (mOfTableau lam a) : ℝ) ≤ (n : ℝ) ^ η →
                  ‖inner ℂ (ketTableau lam a) (ketTableau lam b)‖ ≤
                    (C' * (n : ℝ)) ^ (-η * (((mNorm (mOfTableau lam a) : ℝ) - (mNorm (mOfTableau lam b) : ℝ)) / 4)) *
                    (C' * (n : ℝ)) ^ ((9 * η - 2) * (mDist (mOfTableau lam a) (mOfTableau lam b) : ℝ) / 12) *
                    δ ^ (((mNorm (mOfTableau lam a) : ℝ) - (mNorm (mOfTableau lam b) : ℝ)) / 2 -
                      (mDist (mOfTableau lam a) (mOfTableau lam b) : ℝ) / 3) *
                    (1 + K * (n : ℝ) ^ (-1 + 3 * η) / δ)

noncomputable def claim_11 : Prop :=
  ∀ (d : ℕ), 1 ≤ d →
    ∃ C : ℝ, 0 < C ∧
      ∀ (η : ℝ), η < 2 / 9 →
        ∃ C'' : ℝ, 0 < C'' ∧
          ∀ (δ : ℝ), 0 < δ →
            ∀ (n : ℕ), C * (n : ℝ) ^ (3 * η - 1) / δ ^ 2 < 1 →
              ∀ (lam : YoungDiag d n),
                (∀ i : Fin d,
                  δ * (n : ℝ) < (lam.rows i : ℝ) -
                    (if h : i.val + 1 < d then (lam.rows ⟨i.val + 1, h⟩ : ℝ) else 0)) →
                ∀ (a : Fin n → Fin d),
                  isSemistandard lam a →
                  (mNorm (mOfTableau lam a) : ℝ) ≤ (n : ℝ) ^ η →
                  (∑ b ∈ @Finset.filter (Fin n → Fin d) (fun b : Fin n → Fin d =>
                      isSemistandard lam b ∧
                      (mNorm (mOfTableau lam b) : ℝ) ≤ (n : ℝ) ^ η ∧
                      mOfTableau lam b ≠ mOfTableau lam a) (Classical.decPred _) Finset.univ,
                    ‖inner ℂ (ketTableau lam a) (ketTableau lam b)‖) ≤
                    (C'' * (n : ℝ)) ^ ((9 * η - 2) / 12) * δ ^ (-(1 : ℝ) / 3)

theorem inner_basisVec {d n : ℕ} (a : Fin n → Fin d) (v : TensorSpace d n) :
    inner ℂ (basisVec a) v = v.ofLp a := by
  unfold basisVec
  rw [EuclideanSpace.inner_single_left]
  simp

theorem basisVec_apply {d n : ℕ} (a b : Fin n → Fin d) :
    (basisVec a).ofLp b = if b = a then (1 : ℂ) else 0 := by
  unfold basisVec
  exact PiLp.single_apply 2 ℂ a (1 : ℂ) b

theorem inner_basisVec_tensorPowOp {d n : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (a b : Fin n → Fin d) :
    inner ℂ (basisVec a) (tensorPowOp U (basisVec b)) = ∏ k : Fin n, U (a k) (b k) := by
  rw [inner_basisVec]
  change ∑ x : Fin n → Fin d, (∏ k : Fin n, U (a k) (x k)) * (basisVec b).ofLp x = _
  simp [basisVec_apply]

theorem inner_basisVec_tildePi_tensorPowOp {d n : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (τ : Equiv.Perm (Fin n)) (a b : Fin n → Fin d) :
    inner ℂ (basisVec a) (tildePi τ (tensorPowOp U (basisVec b))) =
      ∏ k : Fin n, U (a k) (b (τ⁻¹ k)) := by
  rw [inner_basisVec]
  change (tensorPowOp U (basisVec b)).ofLp (a ∘ τ) = _
  have h1 : (tensorPowOp U (basisVec b)).ofLp (a ∘ τ) =
      inner ℂ (basisVec (a ∘ τ)) (tensorPowOp U (basisVec b)) :=
    (inner_basisVec (a ∘ τ) _).symm
  rw [h1, inner_basisVec_tensorPowOp]
  refine Fintype.prod_equiv τ (fun k => U (a (τ k)) (b k)) (fun k => U (a k) (b (τ⁻¹ k))) ?_
  intro k
  simp

theorem boxCol_colBoxEquiv {d n : ℕ} (lam : YoungDiag d n) (hd : 0 < d)
    (x : Σ c : Fin (colCount lam hd), Fin (colLen lam c.val)) :
    boxCol lam (colBoxEquiv lam hd x) = x.1.val := by
  rcases x with ⟨c, r⟩
  dsimp only [boxCol, colBoxEquiv]
  change ((boxEquiv lam).symm (boxEquiv lam (colBoxToBox lam hd ⟨c, r⟩))).2.val = c.val
  rw [Equiv.symm_apply_apply]
  rfl

noncomputable def colPermToSubgroup {d n : ℕ} (lam : YoungDiag d n) (hd : 0 < d)
    (s : ∀ c : Fin (colCount lam hd), Equiv.Perm (Fin (colLen lam c.val))) :
    colSubgroup lam :=
  let e := colBoxEquiv lam hd
  let σ : Equiv.Perm (Fin n) :=
    e.symm.trans ((Equiv.sigmaCongrRight s).trans e)
  ⟨σ, by
    intro k
    change boxCol lam (e (Equiv.sigmaCongrRight s (e.symm k))) = boxCol lam k
    rw [boxCol_colBoxEquiv]
    have hk : boxCol lam (e (e.symm k)) = (e.symm k).1.val := boxCol_colBoxEquiv lam hd (e.symm k)
    rw [Equiv.apply_symm_apply] at hk
    rw [hk]
    rfl⟩

theorem colPermToSubgroup_bijective {d n : ℕ} (lam : YoungDiag d n) (hd : 0 < d) :
    Function.Bijective (colPermToSubgroup lam hd) := by
  let e := colBoxEquiv lam hd
  constructor
  · intro s₁ s₂ h
    funext c
    apply Equiv.ext
    intro r
    have hval := congrArg (fun g : colSubgroup lam => e.symm (g.val (e ⟨c, r⟩))) h
    have hval' : (⟨c, s₁ c r⟩ : Σ c' : Fin (colCount lam hd), Fin (colLen lam c'.val)) = ⟨c, s₂ c r⟩ := by
      simpa [colPermToSubgroup, e] using hval
    exact eq_of_heq (Sigma.mk.inj hval').2
  · intro ⟨τ, hτ⟩
    have hpres : ∀ c : Fin (colCount lam hd), ∀ r : Fin (colLen lam c.val),
        (e.symm (τ (e ⟨c, r⟩))).1 = c := by
      intro c r
      ext
      have h1 := boxCol_colBoxEquiv lam hd (e.symm (τ (e ⟨c, r⟩)))
      simp only [e, Equiv.apply_symm_apply] at h1
      rw [← h1, hτ (e ⟨c, r⟩), boxCol_colBoxEquiv]
    let f : ∀ c : Fin (colCount lam hd), Fin (colLen lam c.val) → Fin (colLen lam c.val) :=
      fun c r => cast (by rw [hpres c r]) (e.symm (τ (e ⟨c, r⟩))).2
    have hcast : ∀ (c : Fin (colCount lam hd))
        (x : Σ c' : Fin (colCount lam hd), Fin (colLen lam c'.val))
        (hc : x.1 = c), HEq (cast (by rw [hc]) x.2) x.2 := by
      intro c ⟨c', r'⟩ hc
      dsimp only at hc
      subst hc
      exact HEq.rfl
    have hf_inj : ∀ c, Function.Injective (f c) := by
      intro c r₁ r₂ h
      have h1 : (e.symm (τ (e ⟨c, r₁⟩))) = (e.symm (τ (e ⟨c, r₂⟩))) := by
        refine Sigma.ext ((hpres c r₁).trans (hpres c r₂).symm) ?_
        have hheq₁ := hcast c (e.symm (τ (e ⟨c, r₁⟩))) (hpres c r₁)
        have hheq₂ := hcast c (e.symm (τ (e ⟨c, r₂⟩))) (hpres c r₂)
        exact hheq₁.symm.trans ((heq_of_eq h).trans hheq₂)
      have h2 := e.injective (τ.injective (e.symm.injective h1))
      exact eq_of_heq (Sigma.mk.inj h2).2
    let s : ∀ c : Fin (colCount lam hd), Equiv.Perm (Fin (colLen lam c.val)) :=
      fun c => Equiv.ofBijective (f c) (Finite.injective_iff_bijective.mp (hf_inj c))
    refine ⟨s, Subtype.ext (Equiv.ext (fun k => ?_))⟩
    have hEq : Equiv.sigmaCongrRight s (e.symm k) = e.symm (τ k) := by
      cases hk : e.symm k with
      | mk c r =>
        have hk' : k = e ⟨c, r⟩ := by rw [← hk]; simp
        subst hk'
        refine Sigma.ext (hpres c r).symm ?_
        have h2 : (Equiv.sigmaCongrRight s ⟨c, r⟩).2 = f c r := rfl
        rw [h2]
        exact hcast c (e.symm (τ (e ⟨c, r⟩))) (hpres c r)
    change e (Equiv.sigmaCongrRight s (e.symm k)) = τ k
    rw [hEq, Equiv.apply_symm_apply]

theorem sign_sigmaCongrRight_single {ι : Type*} [DecidableEq ι] [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (c₀ : ι) (p : Equiv.Perm (α c₀)) :
    Equiv.Perm.sign (Equiv.sigmaCongrRight (fun c => if h : c = c₀ then h ▸ p else 1)) =
      Equiv.Perm.sign p := by
  let e₀ : α c₀ ≃ {x : Σ c : ι, α c // x.1 = c₀} :=
    { toFun := fun r => ⟨⟨c₀, r⟩, rfl⟩
      invFun := fun x => x.2 ▸ x.1.2
      left_inv := fun r => rfl
      right_inv := fun ⟨⟨c, r⟩, hc⟩ => by subst hc; rfl }
  have hEq : Equiv.sigmaCongrRight (fun c => if h : c = c₀ then h ▸ p else 1) =
      Equiv.Perm.extendDomain p e₀ := by
    apply Equiv.ext
    intro ⟨c, r⟩
    by_cases hc : c = c₀
    · subst hc
      rw [Equiv.sigmaCongrRight_apply, dif_pos rfl]
      change (⟨c, p r⟩ : Σ i, α i) = Equiv.Perm.extendDomain p e₀ (e₀ r).val
      rw [Equiv.Perm.extendDomain_apply_image]
      rfl
    · have hnot : ¬ ((⟨c, r⟩ : Σ i, α i).1 = c₀) := hc
      rw [Equiv.sigmaCongrRight_apply, dite_eq_right_iff.mpr (fun h => (hc h).elim),
        Equiv.Perm.extendDomain_apply_not_subtype p e₀ hnot]
      rfl
  rw [hEq, Equiv.Perm.sign_extendDomain]

theorem sign_sigmaCongrRight {ι : Type*} [DecidableEq ι] [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (s : ∀ c : ι, Equiv.Perm (α c)) :
    Equiv.Perm.sign (Equiv.sigmaCongrRight s) = ∏ c : ι, Equiv.Perm.sign (s c) := by
  have hgen : ∀ S : Finset ι,
      Equiv.Perm.sign (Equiv.sigmaCongrRight (fun c => if c ∈ S then s c else 1)) =
        ∏ c ∈ S, Equiv.Perm.sign (s c) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h1 : Equiv.sigmaCongrRight (fun c : ι => (1 : Equiv.Perm (α c))) = 1 := by
        apply Equiv.ext
        intro ⟨c, r⟩
        rfl
      simpa using congrArg Equiv.Perm.sign h1
    | @insert c₀ T hc₀ ih =>
      have hmul :
          Equiv.sigmaCongrRight (fun c => if c ∈ insert c₀ T then s c else 1) =
          Equiv.sigmaCongrRight (fun c => if h : c = c₀ then h ▸ s c₀ else 1) *
          Equiv.sigmaCongrRight (fun c => if c ∈ T then s c else 1) := by
        apply Equiv.ext
        intro ⟨c, r⟩
        by_cases hc : c = c₀
        · subst hc
          simp only [Equiv.sigmaCongrRight_apply, Equiv.Perm.coe_mul, Function.comp_apply,
            Finset.mem_insert, true_or, ↓reduceIte, hc₀, Equiv.Perm.coe_one, id_eq, ↓reduceDIte]
        · simp only [Equiv.sigmaCongrRight_apply, Equiv.Perm.coe_mul, Function.comp_apply,
            Finset.mem_insert, hc, false_or, ↓reduceDIte, Equiv.Perm.coe_one, id_eq]
      rw [hmul, map_mul, sign_sigmaCongrRight_single, ih, Finset.prod_insert hc₀]
  simpa using hgen Finset.univ

theorem sign_colPermToSubgroup {d n : ℕ} (lam : YoungDiag d n) (hd : 0 < d)
    (s : ∀ c : Fin (colCount lam hd), Equiv.Perm (Fin (colLen lam c.val))) :
    Equiv.Perm.sign (colPermToSubgroup lam hd s).val =
      ∏ c : Fin (colCount lam hd), Equiv.Perm.sign (s c) := by
  let e := colBoxEquiv lam hd
  have hconj : (colPermToSubgroup lam hd s).val = e.permCongr (Equiv.sigmaCongrRight s) := by
    apply Equiv.ext
    intro k
    rfl
  rw [hconj, Equiv.Perm.sign_permCongr, sign_sigmaCongrRight]

theorem inner_basisVec_qOp_tensorPowOp {d n : ℕ} (hd : 0 < d) (lam : YoungDiag d n)
    (U : Matrix (Fin d) (Fin d) ℂ) (a b : Fin n → Fin d) :
    inner ℂ (basisVec a) (qOp lam (tensorPowOp U (basisVec b))) =
      ∏ c : Fin (colCount lam hd),
        Matrix.det (Matrix.of (fun i j : Fin (colLen lam c.val) =>
          U (colEntry lam hd a c i) (colEntry lam hd b c j))) := by
  unfold qOp
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right]
  have hinv : ∑ τ : colSubgroup lam,
      ((Equiv.Perm.sign τ.val : ℤ) : ℂ) *
        inner ℂ (basisVec a) (tildePi τ.val (tensorPowOp U (basisVec b))) =
      ∑ τ : colSubgroup lam,
      ((Equiv.Perm.sign τ.val : ℤ) : ℂ) * ∏ k : Fin n, U (a k) (b (τ.val k)) := by
    refine Fintype.sum_equiv (Equiv.inv (colSubgroup lam)) _ _ ?_
    intro τ
    rw [inner_basisVec_tildePi_tensorPowOp]
    simp [Equiv.Perm.sign_inv]
  rw [hinv]
  let eqv := Equiv.ofBijective (colPermToSubgroup lam hd) (colPermToSubgroup_bijective lam hd)
  rw [← Fintype.sum_equiv eqv
    (fun s => ((Equiv.Perm.sign (colPermToSubgroup lam hd s).val : ℤ) : ℂ) *
      ∏ k : Fin n, U (a k) (b ((colPermToSubgroup lam hd s).val k)))
    (fun τ => ((Equiv.Perm.sign τ.val : ℤ) : ℂ) * ∏ k : Fin n, U (a k) (b (τ.val k)))
    (fun _ => rfl)]
  have hterm : ∀ s : ∀ c : Fin (colCount lam hd), Equiv.Perm (Fin (colLen lam c.val)),
      ((Equiv.Perm.sign (colPermToSubgroup lam hd s).val : ℤ) : ℂ) *
        (∏ k : Fin n, U (a k) (b ((colPermToSubgroup lam hd s).val k))) =
      ∏ c : Fin (colCount lam hd),
        (((Equiv.Perm.sign (s c) : ℤ) : ℂ) *
          ∏ i : Fin (colLen lam c.val),
            U (colEntry lam hd a c i) (colEntry lam hd b c (s c i))) := by
    intro s
    rw [sign_colPermToSubgroup]
    have hsign : ((∏ c : Fin (colCount lam hd), Equiv.Perm.sign (s c) : ℤˣ) : ℂ) =
        ∏ c : Fin (colCount lam hd), ((Equiv.Perm.sign (s c) : ℤ) : ℂ) := by
      have h1 : ((∏ c : Fin (colCount lam hd), Equiv.Perm.sign (s c) : ℤˣ) : ℤ) =
          ∏ c : Fin (colCount lam hd), (Equiv.Perm.sign (s c) : ℤ) :=
        map_prod (Units.coeHom ℤ) (fun c => Equiv.Perm.sign (s c)) Finset.univ
      rw [h1]
      push_cast
      rfl
    rw [hsign]
    let e := colBoxEquiv lam hd
    have hprod : ∏ k : Fin n, U (a k) (b ((colPermToSubgroup lam hd s).val k)) =
        ∏ c : Fin (colCount lam hd), ∏ i : Fin (colLen lam c.val),
          U (colEntry lam hd a c i) (colEntry lam hd b c (s c i)) := by
      rw [← Fintype.prod_equiv e
        (fun x => U (a (e x)) (b ((colPermToSubgroup lam hd s).val (e x))))
        (fun k => U (a k) (b ((colPermToSubgroup lam hd s).val k)))
        (fun _ => rfl)]
      rw [Fintype.prod_sigma]
      refine Finset.prod_congr rfl (fun c _ => Finset.prod_congr rfl (fun i _ => ?_))
      simp [colEntry, colPermToSubgroup, e]
    rw [hprod, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  have hps := Fintype.prod_sum (fun (c : Fin (colCount lam hd))
      (s : Equiv.Perm (Fin (colLen lam c.val))) =>
      ((Equiv.Perm.sign s : ℤ) : ℂ) *
        ∏ i : Fin (colLen lam c.val), U (colEntry lam hd a c i) (colEntry lam hd b c (s i)))
  rw [← hps]
  refine Finset.prod_congr rfl (fun c _ => ?_)
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  simp [Units.smul_def, zsmul_eq_mul]

theorem prove_claim_2 : claim_2 := by
  intro d n hd lam U _ a b
  exact inner_basisVec_qOp_tensorPowOp hd lam U a b

theorem tensorPowOp_one {d n : ℕ} (v : TensorSpace d n) :
    tensorPowOp (1 : Matrix (Fin d) (Fin d) ℂ) v = v := by
  ext a
  change ∑ b : Fin n → Fin d, (∏ k : Fin n, (1 : Matrix (Fin d) (Fin d) ℂ) (a k) (b k)) * v.ofLp b =
    v.ofLp a
  have h : ∀ b : Fin n → Fin d,
      (∏ k : Fin n, (1 : Matrix (Fin d) (Fin d) ℂ) (a k) (b k)) = if b = a then (1 : ℂ) else 0 := by
    intro b
    by_cases hba : b = a
    · subst hba
      simp [Matrix.one_apply]
    · rw [if_neg hba]
      have hne : ∃ k : Fin n, a k ≠ b k := by
        by_contra hall
        push_neg at hall
        exact hba (funext (fun k => (hall k).symm))
      rcases hne with ⟨k, hk⟩
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [Matrix.one_apply, hk])
  simp [h]

theorem tildePi_basisVec {d n : ℕ} (τ : Equiv.Perm (Fin n)) (a : Fin n → Fin d) :
    tildePi τ (basisVec a) = basisVec (a ∘ ⇑(τ⁻¹)) := by
  ext b
  change (basisVec a).ofLp (b ∘ τ) = (basisVec (a ∘ ⇑(τ⁻¹))).ofLp b
  rw [basisVec_apply, basisVec_apply]
  have h : b ∘ τ = a ↔ b = a ∘ ⇑(τ⁻¹) := by
    constructor
    · intro h1; funext k; have := congrFun h1 (τ⁻¹ k); simpa using this
    · intro h1; funext k; have := congrFun h1 (τ k); simpa using this
  simp [h]

theorem pOp_basisVec_boxRow {d n : ℕ} (lam : YoungDiag d n) :
    pOp lam (basisVec (boxRow lam)) =
      ((Fintype.card (rowSubgroup lam) : ℕ) : ℂ) • basisVec (boxRow lam) := by
  unfold pOp
  simp only [LinearMap.sum_apply]
  have h1 : ∀ σ : rowSubgroup lam, tildePi σ.val (basisVec (boxRow lam)) = basisVec (boxRow lam) := by
    intro σ
    rw [tildePi_basisVec]
    congr 1
    funext k
    exact (rowSubgroup lam).inv_mem σ.property k
  simp only [h1, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]

theorem youngSymm_boxRow_ne_zero {d n : ℕ} (hd : 0 < d) (lam : YoungDiag d n) :
    youngSymm lam (basisVec (boxRow lam)) ≠ 0 := by
  intro hzero
  have hinner : inner ℂ (basisVec (boxRow lam)) (youngSymm lam (basisVec (boxRow lam))) = 0 := by
    rw [hzero, inner_zero_right]
  have hcalc : inner ℂ (basisVec (boxRow lam)) (youngSymm lam (basisVec (boxRow lam))) =
      ((Fintype.card (rowSubgroup lam) : ℕ) : ℂ) := by
    change inner ℂ (basisVec (boxRow lam)) (qOp lam (pOp lam (basisVec (boxRow lam)))) = _
    rw [pOp_basisVec_boxRow, map_smul, inner_smul_right]
    have h1 : inner ℂ (basisVec (boxRow lam)) (qOp lam (basisVec (boxRow lam))) = 1 := by
      have harg : qOp lam (basisVec (boxRow lam)) =
          qOp lam (tensorPowOp (1 : Matrix (Fin d) (Fin d) ℂ) (basisVec (boxRow lam))) := by
        rw [tensorPowOp_one]
      rw [harg, inner_basisVec_qOp_tensorPowOp hd lam]
      refine Finset.prod_eq_one (fun c _ => ?_)
      have hM : Matrix.of (fun i j : Fin (colLen lam c.val) =>
          (1 : Matrix (Fin d) (Fin d) ℂ)
            (colEntry lam hd (boxRow lam) c i)
            (colEntry lam hd (boxRow lam) c j)) = 1 := by
        ext i j
        have hentry : ∀ r : Fin (colLen lam c.val),
            (colEntry lam hd (boxRow lam) c r).val = r.val := by
          intro r
          simp [colEntry, boxRow, colBoxEquiv, colBoxToBox]
        simp only [Matrix.of_apply, Matrix.one_apply]
        have hiff : colEntry lam hd (boxRow lam) c i = colEntry lam hd (boxRow lam) c j ↔ i = j := by
          constructor
          · intro h
            exact Fin.ext (by rw [← hentry i, ← hentry j, h])
          · intro h
            rw [h]
        simp [hiff]
      rw [hM, Matrix.det_one]
    rw [h1, mul_one]
  rw [hcalc] at hinner
  have hpos : 0 < Fintype.card (rowSubgroup lam) := Fintype.card_pos_iff.mpr ⟨1⟩
  have hne : ((Fintype.card (rowSubgroup lam) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hpos)
  exact hne hinner

theorem isSemistandard_boxRow {d n : ℕ} (lam : YoungDiag d n) :
    isSemistandard lam (boxRow lam) := by
  constructor
  · intro k₁ k₂ hrow _
    exact le_of_eq hrow
  · intro k₁ k₂ _ hlt
    exact hlt

theorem mOfTableau_boxRow {d n : ℕ} (lam : YoungDiag d n) :
    mOfTableau lam (boxRow lam) = 0 := by
  funext p
  unfold mOfTableau
  have hempty : Finset.univ.filter (fun k : Fin n => boxRow lam k = p.val.1 ∧ boxRow lam k = p.val.2) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro k _ h
    exact ne_of_lt p.property (h.1.symm.trans h.2)
  rw [hempty]
  rfl

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  rcases h 2 (by norm_num) with ⟨C, hC, h1⟩
  rcases h1 ((1 : ℝ) / 9) (by norm_num) with ⟨Ctilde, hCtilde, h2⟩
  let δ : ℝ := 1 / 4
  have hδ : 0 < δ := by norm_num [δ]
  let B : ℝ := (C / δ ^ 2) ^ ((1 : ℝ) / (1 - 3 * ((1 : ℝ) / 9)))
  let k : ℕ := Nat.floor (max B 0) + 1
  let n : ℕ := 4 * k
  have hk_pos : 0 < k := Nat.succ_pos _
  have hB_lt_n : B < (n : ℝ) := by
    have h1' : B ≤ max B 0 := le_max_left B 0
    have h2' : max B 0 < (k : ℝ) := by
      dsimp only [k]
      push_cast
      exact Nat.lt_floor_add_one (max B 0)
    have h3 : (k : ℝ) ≤ (n : ℝ) := by
      dsimp only [n]
      push_cast
      linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
    linarith
  let lam : YoungDiag 2 n :=
    { rows := fun i => if i.val = 0 then 3 * k else k
      antitone := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all <;> omega
      sum_eq := by
        rw [Fin.sum_univ_two]
        dsimp only [n]
        simp
        omega }
  have hgap : ∀ i : Fin 2,
      δ * (n : ℝ) ≤ (lam.rows i : ℝ) -
        (if h : i.val + 1 < 2 then (lam.rows ⟨i.val + 1, h⟩ : ℝ) else 0) := by
    intro i
    fin_cases i
    · dsimp only [lam, δ, n]
      simp
      push_cast
      linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
    · dsimp only [lam, δ, n]
      simp
  rcases h2 δ hδ n hB_lt_n lam hgap with ⟨V, hV0, hVm⟩
  have hnorm0 : (mNorm (mOfTableau lam (boxRow lam)) : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 9) := by
    rw [mOfTableau_boxRow]
    have hm0 : mNorm (0 : UpperIdx 2 → ℕ) = 0 := by
      unfold mNorm
      simp
    rw [hm0]
    exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  have heq := hVm (boxRow lam) (isSemistandard_boxRow lam) hnorm0 (ketZero lam)
  rw [mOfTableau_boxRow] at heq
  change inner ℂ (fockBasis 0) (V (ketZero lam)) =
    ((1 / Real.sqrt (1 + (Ctilde * (n : ℝ)) ^ ((9 * ((1 : ℝ) / 9) - 2) / 12) /
      δ ^ ((1 : ℝ) / 3)) : ℝ) : ℂ) * inner ℂ (ketZero lam) (ketZero lam) at heq
  rw [hV0] at heq
  have hfock : inner ℂ (fockBasis (0 : UpperIdx 2 → ℕ)) (fockBasis 0) = 1 := by
    unfold fockBasis
    rw [lp.inner_single_left]
    simp [lp.single_apply]
  have hket_ne : youngSymm lam (basisVec (boxRow lam)) ≠ 0 :=
    youngSymm_boxRow_ne_zero (by norm_num) lam
  have hket_norm : ‖(ketZero lam : TensorSpace 2 n)‖ = 1 := by
    change ‖(((‖youngSymm lam (basisVec (boxRow lam))‖ : ℝ)⁻¹ : ℝ) : ℂ) •
      youngSymm lam (basisVec (boxRow lam))‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hket_ne)
  have hket : inner ℂ (ketZero lam) (ketZero lam) = 1 := by
    rw [Submodule.coe_inner, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hket_norm]
    simp
  rw [hfock, hket, mul_one] at heq
  let pos_term : ℝ := (Ctilde * (n : ℝ)) ^ ((9 * ((1 : ℝ) / 9) - 2) / 12) / δ ^ ((1 : ℝ) / 3)
  have hreal : (1 : ℝ) = 1 / Real.sqrt (1 + pos_term) := by
    have hre := congrArg Complex.re heq
    simpa only [Complex.one_re, Complex.ofReal_re] using hre
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact Nat.cast_pos.mpr (Nat.mul_pos (by norm_num) hk_pos)
  have hpos_term : 0 < pos_term :=
    div_pos (Real.rpow_pos_of_pos (mul_pos hCtilde hn_pos) _) (Real.rpow_pos_of_pos hδ _)
  have hsqrt_gt : 1 < Real.sqrt (1 + pos_term) := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (lt_add_of_pos_right 1 hpos_term)
  have hdiv_lt : 1 / Real.sqrt (1 + pos_term) < 1 := by
    rw [div_lt_one (lt_trans zero_lt_one hsqrt_gt)]
    exact hsqrt_gt
  linarith

theorem norm_complex_log_one_add_sub_self_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2 := by
  have hball : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(t : ℂ) * z‖ ≤ 1 / 2 := by
    intro t ht
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    nlinarith [ht.2, norm_nonneg z]
  have hslit : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 + (t : ℂ) * z ∈ Complex.slitPlane := by
    intro t ht
    rw [Complex.mem_slitPlane_iff]
    left
    have h1 : ‖(t : ℂ) * z‖ ≤ 1 / 2 := hball t ht
    have h2 : -‖(t : ℂ) * z‖ ≤ ((t : ℂ) * z).re := neg_le_of_abs_le (Complex.abs_re_le_norm _)
    simp only [Complex.add_re, Complex.one_re]
    linarith
  let g : ℝ → ℂ := fun t => Complex.log (1 + (t : ℂ) * z) - (t : ℂ) * z
  let g' : ℝ → ℂ := fun t => (-(t : ℂ) * z ^ 2) / (1 + (t : ℂ) * z)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    have hlin : HasDerivAt (fun s : ℝ => 1 + (s : ℂ) * z) z t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa using (h1.mul_const z).const_add (1 : ℂ)
    have hlog : HasDerivAt (fun s : ℝ => Complex.log (1 + (s : ℂ) * z))
        (z * (1 + (t : ℂ) * z)⁻¹) t := by
      simpa [div_eq_mul_inv] using hlin.clog_real (hslit t ht)
    have hsub : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa using h1.mul_const z
    have hdiff : HasDerivAt g (z * (1 + (t : ℂ) * z)⁻¹ - z) t := hlog.sub hsub
    have hne : 1 + (t : ℂ) * z ≠ 0 := Complex.slitPlane_ne_zero (hslit t ht)
    have heq_d : z * (1 + (t : ℂ) * z)⁻¹ - z = g' t := by
      dsimp only [g']
      rw [eq_div_iff hne, sub_mul, inv_mul_cancel_right₀ hne]
      ring
    rwa [heq_d] at hdiff
  have hcont : ContinuousOn g' (Set.Icc 0 1) := by
    have hc1 : Continuous (fun t : ℝ => (-(t : ℂ)) * z ^ 2) :=
      Complex.continuous_ofReal.neg.mul continuous_const
    have hc2 : Continuous (fun t : ℝ => (1 : ℂ) + (t : ℂ) * z) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact hc1.continuousOn.div hc2.continuousOn (fun t ht => Complex.slitPlane_ne_zero (hslit t ht))
  have hint : IntervalIntegrable g' MeasureTheory.volume 0 1 :=
    hcont.intervalIntegrable_of_Icc (by norm_num)
  have hftc : ∫ t in (0 : ℝ)..1, g' t = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hderiv t (by simpa [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using ht)) hint
  have hg10 : g 1 - g 0 = Complex.log (1 + z) - z := by
    simp [g]
  rw [← hg10, ← hftc]
  calc ‖∫ t in (0 : ℝ)..1, g' t‖
      ≤ ∫ t in (0 : ℝ)..1, ‖g' t‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ ∫ t in (0 : ℝ)..1, (2 * t * ‖z‖ ^ 2) := by
        refine intervalIntegral.integral_mono_on (by norm_num) hint.norm
          (((continuous_const.mul continuous_id).mul continuous_const).intervalIntegrable 0 1) ?_
        intro t ht
        dsimp only [g']
        rw [norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.1, norm_pow]
        have hden : (1 : ℝ) / 2 ≤ ‖1 + (t : ℂ) * z‖ := by
          have h1 := norm_sub_norm_le (1 : ℂ) (-((t : ℂ) * z))
          rw [sub_neg_eq_add, norm_one, norm_neg] at h1
          linarith [hball t ht]
        have hdiv : t * ‖z‖ ^ 2 / ‖1 + (t : ℂ) * z‖ ≤ t * ‖z‖ ^ 2 / (1 / 2) :=
          div_le_div_of_nonneg_left (mul_nonneg ht.1 (sq_nonneg _)) (by norm_num) hden
        linarith
    _ = ‖z‖ ^ 2 := by
        have h1 : (fun t : ℝ => 2 * t * ‖z‖ ^ 2) = (fun t : ℝ => (2 * ‖z‖ ^ 2) * t) := by
          ext t; ring
        rw [h1, intervalIntegral.integral_const_mul, integral_id]
        ring

theorem norm_complex_exp_sub_one_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.exp w - 1‖ ≤ Real.exp 1 * ‖w‖ := by
  let g : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * w)
  let g' : ℝ → ℂ := fun t => w * Complex.exp ((t : ℂ) * w)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * w) w t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
    have h2 := h1.cexp
    simpa [g, g', mul_comm] using h2
  have hint : IntervalIntegrable g' MeasureTheory.volume 0 1 :=
    (continuous_const.mul (Complex.continuous_ofReal.mul continuous_const).cexp).intervalIntegrable 0 1
  have hftc : ∫ t in (0 : ℝ)..1, g' t = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hderiv t (by simpa [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using ht)) hint
  have hg10 : g 1 - g 0 = Complex.exp w - 1 := by simp [g]
  rw [← hg10, ← hftc]
  calc ‖∫ t in (0 : ℝ)..1, g' t‖
      ≤ ∫ t in (0 : ℝ)..1, ‖g' t‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ ∫ _t in (0 : ℝ)..1, (Real.exp 1 * ‖w‖) := by
        refine intervalIntegral.integral_mono_on (by norm_num) hint.norm
          intervalIntegrable_const ?_
        intro t ht
        dsimp only [g']
        rw [norm_mul, Complex.norm_exp]
        have hre : ((t : ℂ) * w).re ≤ 1 := by
          have h1 : ((t : ℂ) * w).re ≤ ‖(t : ℂ) * w‖ := Complex.re_le_norm _
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1] at h1
          nlinarith [ht.2, norm_nonneg w]
        have hexp : Real.exp ((t : ℂ) * w).re ≤ Real.exp 1 := Real.exp_le_exp.mpr hre
        nlinarith [norm_nonneg w]
    _ = Real.exp 1 * ‖w‖ := by simp

theorem prove_claim_3 : claim_3 := by
  intro ε hε x hx
  refine ⟨fun n => (1 + x n / (n : ℂ)) ^ n / Complex.exp (x n) - 1, ?_, ?_⟩
  · intro n
    have hexp : Complex.exp (x n) ≠ 0 := Complex.exp_ne_zero (x n)
    field_simp [hexp]
    ring
  · rw [Asymptotics.isBigO_iff] at hx ⊢
    rcases hx with ⟨C, hC⟩
    let C0 : ℝ := max C 0
    have hC0_nn : 0 ≤ C0 := le_max_right C 0
    have htend1 : Filter.Tendsto (fun n : ℕ => C0 * (n : ℝ) ^ (-(1 : ℝ) / 2 - ε))
        Filter.atTop (nhds 0) := by
      have ht := (tendsto_rpow_neg_atTop (show 0 < (1 : ℝ) / 2 + ε by linarith)).comp
        tendsto_natCast_atTop_atTop
      have hfun : (fun n : ℕ => C0 * (n : ℝ) ^ (-(1 : ℝ) / 2 - ε)) =
          (fun n : ℕ => C0 * (n : ℝ) ^ (-((1 : ℝ) / 2 + ε))) := by
        ext n; congr 2; ring
      rw [hfun]
      simpa using ht.const_mul C0
    have htend2 : Filter.Tendsto (fun n : ℕ => C0 ^ 2 * (n : ℝ) ^ (-(2 * ε)))
        Filter.atTop (nhds 0) := by
      have ht := (tendsto_rpow_neg_atTop (show 0 < 2 * ε by linarith)).comp
        tendsto_natCast_atTop_atTop
      simpa using ht.const_mul (C0 ^ 2)
    have hev1 : ∀ᶠ n : ℕ in Filter.atTop, C0 * (n : ℝ) ^ (-(1 : ℝ) / 2 - ε) ≤ 1 / 2 :=
      htend1.eventually (Iic_mem_nhds (by norm_num))
    have hev2 : ∀ᶠ n : ℕ in Filter.atTop, C0 ^ 2 * (n : ℝ) ^ (-(2 * ε)) ≤ 1 :=
      htend2.eventually (Iic_mem_nhds (by norm_num))
    have hev3 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
    refine ⟨Real.exp 1 * C0 ^ 2, ?_⟩
    filter_upwards [hC, hev1, hev2, hev3] with n hn hsmall1 hsmall2 hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn1)
    have hxn : ‖x n‖ ≤ C0 * (n : ℝ) ^ ((1 : ℝ) / 2 - ε) := by
      have hpos_pow : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 2 - ε) := Real.rpow_nonneg (le_of_lt hn_pos) _
      have hnorm_pow : ‖(n : ℝ) ^ ((1 : ℝ) / 2 - ε)‖ = (n : ℝ) ^ ((1 : ℝ) / 2 - ε) :=
        Real.norm_of_nonneg hpos_pow
      rw [hnorm_pow] at hn
      exact le_trans hn (mul_le_mul_of_nonneg_right (le_max_left C 0) hpos_pow)
    let z : ℂ := x n / (n : ℂ)
    have hz_norm : ‖z‖ ≤ C0 * (n : ℝ) ^ (-(1 : ℝ) / 2 - ε) := by
      dsimp only [z]
      rw [norm_div, Complex.norm_natCast]
      calc ‖x n‖ / (n : ℝ)
          ≤ C0 * (n : ℝ) ^ ((1 : ℝ) / 2 - ε) / (n : ℝ) :=
            div_le_div_of_nonneg_right hxn (le_of_lt hn_pos)
        _ = C0 * ((n : ℝ) ^ ((1 : ℝ) / 2 - ε) * (n : ℝ) ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one, mul_div_assoc, div_eq_mul_inv]
        _ = C0 * (n : ℝ) ^ (-(1 : ℝ) / 2 - ε) := by
            rw [← Real.rpow_add hn_pos]
            congr 2
            ring
    have hz_half : ‖z‖ ≤ 1 / 2 := le_trans hz_norm hsmall1
    have h1z_ne : 1 + z ≠ 0 := by
      intro h0
      have h1 : ‖z‖ = 1 := by
        have : z = -1 := eq_neg_of_add_eq_zero_right h0
        rw [this, norm_neg, norm_one]
      linarith
    have hpow : (1 + z) ^ n = Complex.exp ((n : ℂ) * Complex.log (1 + z)) := by
      rw [Complex.exp_nat_mul, Complex.exp_log h1z_ne]
    let w : ℂ := (n : ℂ) * Complex.log (1 + z) - x n
    have hratio : (1 + z) ^ n / Complex.exp (x n) - 1 = Complex.exp w - 1 := by
      rw [hpow, ← Complex.exp_sub]
    have hw_norm : ‖w‖ ≤ C0 ^ 2 * (n : ℝ) ^ (-(2 * ε)) := by
      have hw_eq : w = (n : ℂ) * (Complex.log (1 + z) - z) := by
        dsimp only [w, z]
        have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hn1))
        field_simp [hn_ne]
      rw [hw_eq, norm_mul, Complex.norm_natCast]
      have hlog := norm_complex_log_one_add_sub_self_le hz_half
      calc (n : ℝ) * ‖Complex.log (1 + z) - z‖
          ≤ (n : ℝ) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left hlog (le_of_lt hn_pos)
        _ ≤ (n : ℝ) * (C0 * (n : ℝ) ^ (-(1 : ℝ) / 2 - ε)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz_norm 2) (le_of_lt hn_pos)
        _ = C0 ^ 2 * ((n : ℝ) ^ (1 : ℝ) * ((n : ℝ) ^ (-(1 : ℝ) / 2 - ε)) ^ (2 : ℕ)) := by
            rw [Real.rpow_one]; ring
        _ = C0 ^ 2 * (n : ℝ) ^ (-(2 * ε)) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 : ℝ) / 2 - ε)) 2, ← Real.rpow_mul (le_of_lt hn_pos),
              ← Real.rpow_add hn_pos]
            congr 2
            push_cast
            ring
    have hw_le1 : ‖w‖ ≤ 1 := le_trans hw_norm hsmall2
    have hr_bound : ‖(1 + x n / (n : ℂ)) ^ n / Complex.exp (x n) - 1‖ ≤ Real.exp 1 * ‖w‖ := by
      change ‖(1 + z) ^ n / Complex.exp (x n) - 1‖ ≤ Real.exp 1 * ‖w‖
      rw [hratio]
      exact norm_complex_exp_sub_one_le hw_le1
    have hpow_le : (n : ℝ) ^ (-(2 * ε)) ≤ (n : ℝ) ^ (-ε) := by
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
    have hnorm_rhs : ‖(n : ℝ) ^ (-ε)‖ = (n : ℝ) ^ (-ε) :=
      Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hn_pos) _)
    rw [hnorm_rhs]
    calc ‖(1 + x n / (n : ℂ)) ^ n / Complex.exp (x n) - 1‖
        ≤ Real.exp 1 * ‖w‖ := hr_bound
      _ ≤ Real.exp 1 * (C0 ^ 2 * (n : ℝ) ^ (-(2 * ε))) :=
          mul_le_mul_of_nonneg_left hw_norm (le_of_lt (Real.exp_pos 1))
      _ ≤ Real.exp 1 * (C0 ^ 2 * (n : ℝ) ^ (-ε)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (sq_nonneg C0))
            (le_of_lt (Real.exp_pos 1))
      _ = Real.exp 1 * C0 ^ 2 * (n : ℝ) ^ (-ε) := by ring

theorem boxRow_le_of_isSemistandard {d n : ℕ} {lam : YoungDiag d n} {a : Fin n → Fin d}
    (ha : isSemistandard lam a) : ∀ k : Fin n, boxRow lam k ≤ a k := by
  have hind : ∀ r : ℕ, ∀ k : Fin n, (boxRow lam k).val = r → r ≤ (a k).val := by
    intro r
    induction r with
    | zero =>
      intro k _
      exact Nat.zero_le _
    | succ r ih =>
      intro k hr
      have hklt : (boxRow lam k).val < d := (boxRow lam k).isLt
      have hr_lt : r < d := by omega
      let i_prev : Fin d := ⟨r, hr_lt⟩
      have hle_row : i_prev ≤ boxRow lam k := by
        show r ≤ (boxRow lam k).val
        omega
      have hc_lt : boxCol lam k < lam.rows i_prev := by
        have h1 : boxCol lam k < lam.rows (boxRow lam k) := ((boxEquiv lam).symm k).2.isLt
        exact lt_of_lt_of_le h1 (lam.antitone hle_row)
      let k' : Fin n := boxEquiv lam ⟨i_prev, ⟨boxCol lam k, hc_lt⟩⟩
      have hk'_row : boxRow lam k' = i_prev := by
        dsimp only [k', boxRow]
        rw [Equiv.symm_apply_apply]
      have hk'_col : boxCol lam k' = boxCol lam k := by
        dsimp only [k', boxCol]
        rw [Equiv.symm_apply_apply]
      have hrow_lt : boxRow lam k' < boxRow lam k := by
        rw [hk'_row]
        show r < (boxRow lam k).val
        omega
      have ha_lt : a k' < a k := ha.2 k' k hk'_col hrow_lt
      have hih : r ≤ (a k').val := ih k' (by rw [hk'_row])
      have hval_lt : (a k').val < (a k).val := ha_lt
      omega
  intro k
  exact hind (boxRow lam k).val k rfl

theorem count_eq_row_sub_m {d n : ℕ} (lam : YoungDiag d n) (a : Fin n → Fin d)
    (ha : isSemistandard lam a) (i : Fin d) :
    ((Finset.univ.filter (fun k : Fin n => a k = i)).card : ℤ) =
      (lam.rows i : ℤ) -
      (∑ p ∈ Finset.univ.filter (fun p : UpperIdx d => p.val.1 = i), (mOfTableau lam a p : ℤ)) +
      (∑ p ∈ Finset.univ.filter (fun p : UpperIdx d => p.val.2 = i), (mOfTableau lam a p : ℤ)) := by
  have hrow_card : (Finset.univ.filter (fun k : Fin n => boxRow lam k = i)).card = lam.rows i := by
    have hbij : (Finset.univ.filter (fun k : Fin n => boxRow lam k = i)).card =
        (Finset.univ : Finset (Fin (lam.rows i))).card := by
      apply Finset.card_bij (fun k hk =>
        ⟨boxCol lam k, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          have h1 : boxCol lam k < lam.rows (boxRow lam k) := ((boxEquiv lam).symm k).2.isLt
          rwa [hk] at h1⟩)
      · intro k _; exact Finset.mem_univ _
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        have hc : boxCol lam k₁ = boxCol lam k₂ := congrArg Fin.val heq
        apply (boxEquiv lam).symm.injective
        cases h1 : (boxEquiv lam).symm k₁ with
        | mk r₁ c₁ =>
          cases h2 : (boxEquiv lam).symm k₂ with
          | mk r₂ c₂ =>
            have hr₁ : r₁ = i := by
              unfold boxRow at hk₁
              rw [h1] at hk₁
              exact hk₁
            have hr₂ : r₂ = i := by
              unfold boxRow at hk₂
              rw [h2] at hk₂
              exact hk₂
            have hc' : c₁.val = c₂.val := by
              unfold boxCol at hc
              rw [h1, h2] at hc
              exact hc
            subst hr₁; subst hr₂
            exact Sigma.ext rfl (heq_of_eq (Fin.ext hc'))
      · intro c _
        refine ⟨boxEquiv lam ⟨i, c⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp only [boxRow]
          rw [Equiv.symm_apply_apply]
        · apply Fin.ext
          dsimp only [boxCol]
          rw [Equiv.symm_apply_apply]
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hsplit_a : (Finset.univ.filter (fun k : Fin n => a k = i)).card =
      (Finset.univ.filter (fun k : Fin n => boxRow lam k = i ∧ a k = i)).card +
      (Finset.univ.filter (fun k : Fin n => boxRow lam k < i ∧ a k = i)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hki
        have hle := boxRow_le_of_isSemistandard ha k
        rw [hki] at hle
        rcases eq_or_lt_of_le hle with h | h
        · exact Or.inl ⟨h, hki⟩
        · exact Or.inr ⟨h, hki⟩
      · rintro (⟨_, hki⟩ | ⟨_, hki⟩) <;> exact hki
    · rw [Finset.disjoint_left]
      intro k hk₁ hk₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      exact ne_of_lt hk₂.1 hk₁.1
  have hsplit_row : (Finset.univ.filter (fun k : Fin n => boxRow lam k = i)).card =
      (Finset.univ.filter (fun k : Fin n => boxRow lam k = i ∧ a k = i)).card +
      (Finset.univ.filter (fun k : Fin n => boxRow lam k = i ∧ i < a k)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hkr
        have hle := boxRow_le_of_isSemistandard ha k
        rw [hkr] at hle
        rcases eq_or_lt_of_le hle with h | h
        · exact Or.inl ⟨hkr, h.symm⟩
        · exact Or.inr ⟨hkr, h⟩
      · rintro (⟨hkr, _⟩ | ⟨hkr, _⟩) <;> exact hkr
    · rw [Finset.disjoint_left]
      intro k hk₁ hk₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      exact ne_of_lt hk₂.2 hk₁.2.symm
  have hsum_out : (Finset.univ.filter (fun k : Fin n => boxRow lam k = i ∧ i < a k)).card =
      ∑ p ∈ Finset.univ.filter (fun p : UpperIdx d => p.val.1 = i), mOfTableau lam a p := by
    unfold mOfTableau
    rw [← Finset.card_biUnion]
    · congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨⟨(i, a k), h2⟩, rfl, h1, rfl⟩
      · rintro ⟨p, hp, h1, h2⟩
        refine ⟨by rw [h1, hp], ?_⟩
        rw [← hp, h2]
        exact p.property
    · intro p₁ _ p₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro k hk₁ hk₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      apply hne
      exact Subtype.ext (Prod.ext (hk₁.1.symm.trans hk₂.1) (hk₁.2.symm.trans hk₂.2))
  have hsum_in : (Finset.univ.filter (fun k : Fin n => boxRow lam k < i ∧ a k = i)).card =
      ∑ p ∈ Finset.univ.filter (fun p : UpperIdx d => p.val.2 = i), mOfTableau lam a p := by
    unfold mOfTableau
    rw [← Finset.card_biUnion]
    · congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨⟨(boxRow lam k, i), h1⟩, rfl, rfl, h2⟩
      · rintro ⟨p, hp, h1, h2⟩
        refine ⟨?_, by rw [h2, hp]⟩
        rw [← hp, h1]
        exact p.property
    · intro p₁ _ p₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro k hk₁ hk₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      apply hne
      exact Subtype.ext (Prod.ext (hk₁.1.symm.trans hk₂.1) (hk₁.2.symm.trans hk₂.2))
  have hnat1 : (Finset.univ.filter (fun k : Fin n => a k = i)).card +
      (∑ p ∈ Finset.univ.filter (fun p : UpperIdx d => p.val.1 = i), mOfTableau lam a p) =
      lam.rows i +
      (∑ p ∈ Finset.univ.filter (fun p : UpperIdx d => p.val.2 = i), mOfTableau lam a p) := by
    omega
  have hint1 : ((Finset.univ.filter (fun k : Fin n => a k = i)).card : ℤ) +
      (∑ p ∈ Finset.univ.filter (fun p : UpperIdx d => p.val.1 = i), (mOfTableau lam a p : ℤ)) =
      (lam.rows i : ℤ) +
      (∑ p ∈ Finset.univ.filter (fun p : UpperIdx d => p.val.2 = i), (mOfTableau lam a p : ℤ)) := by
    exact_mod_cast hnat1
  linarith

theorem youngSymm_support_count {d n : ℕ} (lam : YoungDiag d n) (a x : Fin n → Fin d)
    (i : Fin d)
    (hsupp : (youngSymm lam (basisVec a)).ofLp x ≠ 0) :
    (Finset.univ.filter (fun k : Fin n => x k = i)).card =
      (Finset.univ.filter (fun k : Fin n => a k = i)).card := by
  by_contra hne
  apply hsupp
  unfold youngSymm qOp pOp
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum]
  have hterm : ∀ τ : colSubgroup lam, ∀ σ : rowSubgroup lam,
      (tildePi τ.val (tildePi σ.val (basisVec a))).ofLp x = 0 := by
    intro τ σ
    rw [tildePi_basisVec, tildePi_basisVec, basisVec_apply]
    rw [if_neg]
    intro heq
    apply hne
    rw [heq]
    apply Finset.card_bij (fun k _ => σ.val⁻¹ (τ.val⁻¹ k))
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hk ⊢
      exact hk
    · intro k₁ _ k₂ _ h
      exact τ.val⁻¹.injective (σ.val⁻¹.injective h)
    · intro k hk
      refine ⟨τ.val (σ.val k), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hk ⊢
      simpa using hk
  rw [← inner_basisVec x]
  simp only [inner_sum, inner_smul_right]
  refine Finset.sum_eq_zero (fun σ _ => ?_)
  refine Finset.sum_eq_zero (fun τ _ => ?_)
  rw [inner_basisVec, hterm τ σ, mul_zero]

theorem prove_claim_4 : claim_4 := by
  intro d n _ lam a b ha hb ⟨i, hi⟩
  have hcount_ne : (Finset.univ.filter (fun k : Fin n => a k = i)).card ≠
      (Finset.univ.filter (fun k : Fin n => b k = i)).card := by
    intro heq
    have ha' := count_eq_row_sub_m lam a ha i
    have hb' := count_eq_row_sub_m lam b hb i
    have heqZ : ((Finset.univ.filter (fun k : Fin n => a k = i)).card : ℤ) =
        ((Finset.univ.filter (fun k : Fin n => b k = i)).card : ℤ) := by
      exact_mod_cast heq
    omega
  have hinner0 : inner ℂ (youngSymm lam (basisVec a)) (youngSymm lam (basisVec b)) = 0 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero (fun x _ => ?_)
    by_cases hax : (youngSymm lam (basisVec a)).ofLp x = 0
    · simp [hax]
    · have hbx : (youngSymm lam (basisVec b)).ofLp x = 0 := by
        by_contra hbx_ne
        have h1 := youngSymm_support_count lam a x i hax
        have h2 := youngSymm_support_count lam b x i hbx_ne
        exact hcount_ne (h1.symm.trans h2)
      simp [hbx]
  rw [Submodule.coe_inner]
  unfold ketTableau
  rw [Submodule.coe_smul, Submodule.coe_smul, inner_smul_left, inner_smul_right]
  change _ * (_ * inner ℂ (youngSymm lam (basisVec a)) (youngSymm lam (basisVec b))) = 0
  rw [hinner0, mul_zero, mul_zero]

theorem prove_claim_5 : claim_5 := by
  intro H K _ _ _ _ _ _ hKinf A hA
  constructor
  · let S : Submodule ℂ K := LinearMap.range A.toLinearMap
    have hSfin : FiniteDimensional ℂ S := LinearMap.finiteDimensional_range A.toLinearMap
    have hScomp : CompleteSpace S := FiniteDimensional.complete ℂ S
    have hSperp_inf : ¬ FiniteDimensional ℂ Sᗮ := by
      intro hfin
      have hsup : S ⊔ Sᗮ = ⊤ := (Submodule.isCompl_orthogonal (K := S)).sup_eq_top
      have htop : FiniteDimensional ℂ (⊤ : Submodule ℂ K) := by
        rw [← hsup]
        exact Submodule.finiteDimensional_sup S Sᗮ
      exact hKinf (Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := K)))
    let m : ℕ := Module.finrank ℂ H
    let bperp := Module.Basis.ofVectorSpace ℂ Sᗮ
    have hι_inf : Infinite (Module.Basis.ofVectorSpaceIndex ℂ Sᗮ) := by
      by_contra hfin
      rw [not_infinite_iff_finite] at hfin
      exact hSperp_inf (Module.Finite.of_basis bperp)
    let emb : Fin m ↪ Module.Basis.ofVectorSpaceIndex ℂ Sᗮ :=
      (Fin.valEmbedding (n := m)).trans (Infinite.natEmbedding _)
    let rawVecs : Fin m → Sᗮ := fun i => bperp (emb i)
    have hlin : LinearIndependent ℂ rawVecs :=
      bperp.linearIndependent.comp emb emb.injective
    let W : Submodule ℂ Sᗮ := Submodule.span ℂ (Set.range rawVecs)
    have hWfin : FiniteDimensional ℂ W :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range rawVecs)
    have hWrank : Module.finrank ℂ W = m := by
      rw [finrank_span_eq_card hlin, Fintype.card_fin]
    let bW : OrthonormalBasis (Fin m) ℂ W :=
      (stdOrthonormalBasis ℂ W).reindex (finCongr hWrank)
    let ortho : Fin m → Sᗮ := fun i => (bW i : Sᗮ)
    have horthoK : Orthonormal ℂ (fun i : Fin m => (ortho i : K)) := by
      constructor
      · intro i
        exact bW.orthonormal.1 i
      · intro i j hij
        exact bW.orthonormal.2 hij
    let Tlin : H →ₗ[ℂ] H := LinearMap.id - (A.adjoint.comp A).toLinearMap
    have hTsym : Tlin.IsSymmetric := by
      intro x y
      dsimp only [Tlin]
      simp only [LinearMap.sub_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.comp_apply, inner_sub_left, inner_sub_right]
      congr 1
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    let e : OrthonormalBasis (Fin m) ℂ H := hTsym.eigenvectorBasis rfl
    let ev : Fin m → ℝ := hTsym.eigenvalues rfl
    have hev_nonneg : ∀ i : Fin m, 0 ≤ ev i := by
      intro i
      have heig : Tlin (e i) = (ev i : ℂ) • e i := hTsym.apply_eigenvectorBasis rfl i
      have hn : inner ℂ (e i) (e i) = 1 := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), e.orthonormal.1 i]; simp
      have h1 : inner ℂ (e i) (Tlin (e i)) = (ev i : ℂ) := by
        rw [heig, inner_smul_right, hn, mul_one]
      have h2 : inner ℂ (e i) (Tlin (e i)) = (((‖e i‖ ^ 2 - ‖A (e i)‖ ^ 2 : ℝ) : ℂ)) := by
        dsimp only [Tlin]
        rw [LinearMap.sub_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe,
          ContinuousLinearMap.comp_apply, inner_sub_right,
          ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
          inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
        push_cast
        rfl
      have hre : ev i = ‖e i‖ ^ 2 - ‖A (e i)‖ ^ 2 := by
        have h := congrArg Complex.re (h1.symm.trans h2)
        simpa only [Complex.ofReal_re] using h
      rw [hre]
      have hle := hA (e i)
      nlinarith [norm_nonneg (A (e i)), norm_nonneg (e i)]
    let Rlin : H →ₗ[ℂ] K :=
      { toFun := fun x => ∑ i : Fin m, (((Real.sqrt (ev i) : ℝ) : ℂ) * e.repr x i) • (ortho i : K)
        map_add' := fun x y => by
          simp [map_add, mul_add, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c x => by
          simp [map_smul, Finset.smul_sum, smul_smul, mul_left_comm] }
    let R : H →L[ℂ] K := Rlin.toContinuousLinearMap
    have hRmem : ∀ y : H, R y ∈ Sᗮ := by
      intro y
      change ∑ i : Fin m, (((Real.sqrt (ev i) : ℝ) : ℂ) * e.repr y i) • (ortho i : K) ∈ Sᗮ
      exact Submodule.sum_mem Sᗮ (fun i _ => Submodule.smul_mem Sᗮ _ (ortho i).property)
    have horthAR : ∀ x y : H, inner ℂ (A x) (R y) = 0 := by
      intro x y
      have hAx : A x ∈ S := ⟨x, rfl⟩
      have hRy : R y ∈ Sᗮ := hRmem y
      exact (Submodule.mem_orthogonal S (R y)).mp hRy (A x) hAx
    have hnormR : ∀ x : H, ‖R x‖ ^ 2 = ‖x‖ ^ 2 - ‖A x‖ ^ 2 := by
      intro x
      have h1 : ‖R x‖ ^ 2 = ∑ i : Fin m, ‖((Real.sqrt (ev i) : ℝ) : ℂ) * e.repr x i‖ ^ 2 := by
        change ‖∑ i : Fin m, (((Real.sqrt (ev i) : ℝ) : ℂ) * e.repr x i) • (ortho i : K)‖ ^ 2 = _
        have hsq : (‖∑ i : Fin m, (((Real.sqrt (ev i) : ℝ) : ℂ) * e.repr x i) • (ortho i : K)‖ ^ 2 : ℝ) =
            (inner ℂ (∑ i : Fin m, (((Real.sqrt (ev i) : ℝ) : ℂ) * e.repr x i) • (ortho i : K))
              (∑ i : Fin m, (((Real.sqrt (ev i) : ℝ) : ℂ) * e.repr x i) • (ortho i : K))).re := by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
          norm_cast
        rw [hsq, sum_inner]
        simp_rw [inner_sum, inner_smul_left, inner_smul_right]
        have hdelta : ∀ i j : Fin m, inner ℂ (ortho i : K) (ortho j : K) = if i = j then (1 : ℂ) else 0 := by
          intro i j
          by_cases hij : i = j
          · subst hij
            rw [if_pos rfl, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), horthoK.1 i]; simp
          · rw [if_neg hij, horthoK.2 hij]
        simp_rw [hdelta]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          Complex.re_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [RCLike.conj_mul]
        norm_cast
      have h2 : ∑ i : Fin m, ‖((Real.sqrt (ev i) : ℝ) : ℂ) * e.repr x i‖ ^ 2 =
          ∑ i : Fin m, ev i * ‖e.repr x i‖ ^ 2 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (hev_nonneg i)]
      have h3 : ∑ i : Fin m, ev i * ‖e.repr x i‖ ^ 2 = (inner ℂ x (Tlin x)).re := by
        have hx_exp : x = ∑ i : Fin m, (e.repr x).ofLp i • e i := (e.sum_repr x).symm
        have hTx : Tlin x = ∑ i : Fin m, ((ev i : ℂ) * (e.repr x).ofLp i) • e i := by
          conv_lhs => rw [hx_exp]
          rw [map_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [map_smul, hTsym.apply_eigenvectorBasis rfl i, smul_smul, mul_comm]
          rfl
        have hinner_eq : inner ℂ x (Tlin x) =
            inner ℂ (∑ i : Fin m, (e.repr x).ofLp i • e i)
              (∑ i : Fin m, ((ev i : ℂ) * (e.repr x).ofLp i) • e i) :=
          congrArg₂ (inner ℂ) hx_exp hTx
        rw [hinner_eq, sum_inner]
        simp_rw [inner_sum, inner_smul_left, inner_smul_right]
        have hdelta : ∀ i j : Fin m, inner ℂ (e i) (e j) = if i = j then (1 : ℂ) else 0 := by
          intro i j
          by_cases hij : i = j
          · subst hij
            rw [if_pos rfl, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), e.orthonormal.1 i]; simp
          · rw [if_neg hij, e.orthonormal.2 hij]
        simp_rw [hdelta]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          Complex.re_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hmul : starRingEnd ℂ ((e.repr x).ofLp i) * ((ev i : ℂ) * (e.repr x).ofLp i) =
            (ev i : ℂ) * (starRingEnd ℂ ((e.repr x).ofLp i) * (e.repr x).ofLp i) := by ring
        rw [hmul, RCLike.conj_mul]
        change ev i * ‖(e.repr x).ofLp i‖ ^ 2 =
          ((ev i : ℂ) * (((‖(e.repr x).ofLp i‖ : ℝ) : ℂ) ^ 2)).re
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      have h4 : (inner ℂ x (Tlin x)).re = ‖x‖ ^ 2 - ‖A x‖ ^ 2 := by
        dsimp only [Tlin]
        rw [LinearMap.sub_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe,
          ContinuousLinearMap.comp_apply, inner_sub_right,
          ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
          inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
        norm_cast
      rw [h1, h2, h3, h4]
    have hnormAR : ∀ x : H, ‖(A + R) x‖ = ‖x‖ := by
      intro x
      have hsq : ‖(A + R) x‖ ^ 2 = ‖x‖ ^ 2 := by
        have hadd : (A + R) x = A x + R x := rfl
        rw [hadd]
        have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (A x) (R x) (horthAR x x)
        simp only [sq] at hnormR ⊢
        linarith [hnormR x]
      nlinarith [norm_nonneg ((A + R) x), norm_nonneg x]
    refine ⟨R, AddMonoidHomClass.isometry_of_norm (A + R) hnormAR, horthAR⟩
  · intro R hIso horth φ hφ
    have hnorm : ‖(A + R) φ‖ = ‖φ‖ := by
      have := hIso.dist_eq φ 0
      simpa using this
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (A φ) (R φ) (horth φ φ)
    have hadd : (A + R) φ = A φ + R φ := rfl
    rw [hadd] at hnorm
    simp only [sq]
    nlinarith [hnorm, hφ]

noncomputable def rowPermToSubgroup {d n : ℕ} (lam : YoungDiag d n)
    (s : ∀ i : Fin d, Equiv.Perm (Fin (lam.rows i))) : rowSubgroup lam :=
  let e := boxEquiv lam
  let σ : Equiv.Perm (Fin n) := e.symm.trans ((Equiv.sigmaCongrRight s).trans e)
  ⟨σ, by
    intro k
    change (e.symm (e (Equiv.sigmaCongrRight s (e.symm k)))).1 = (e.symm k).1
    rw [Equiv.symm_apply_apply]
    rfl⟩

theorem rowPermToSubgroup_bijective {d n : ℕ} (lam : YoungDiag d n) :
    Function.Bijective (rowPermToSubgroup lam) := by
  let e := boxEquiv lam
  constructor
  · intro s₁ s₂ h
    have hval : (rowPermToSubgroup lam s₁).val = (rowPermToSubgroup lam s₂).val :=
      congrArg Subtype.val h
    funext i
    ext c
    have hk := Equiv.congr_fun hval (e ⟨i, c⟩)
    change e (Equiv.sigmaCongrRight s₁ (e.symm (e ⟨i, c⟩))) =
      e (Equiv.sigmaCongrRight s₂ (e.symm (e ⟨i, c⟩))) at hk
    rw [Equiv.symm_apply_apply] at hk
    have hsig : Equiv.sigmaCongrRight s₁ ⟨i, c⟩ = Equiv.sigmaCongrRight s₂ ⟨i, c⟩ :=
      e.injective hk
    have h2 := congrArg (fun x : Σ j : Fin d, Fin (lam.rows j) => x.2.val) hsig
    exact h2
  · intro ⟨σ, hσ⟩
    have hpres : ∀ (i : Fin d) (c : Fin (lam.rows i)),
        (e.symm (σ (e ⟨i, c⟩))).1 = i := by
      intro i c
      have h1 := hσ (e ⟨i, c⟩)
      change (e.symm (σ (e ⟨i, c⟩))).1 = (e.symm (e ⟨i, c⟩)).1 at h1
      rw [Equiv.symm_apply_apply] at h1
      exact h1
    let f : ∀ i : Fin d, Fin (lam.rows i) → Fin (lam.rows i) :=
      fun i c => cast (by rw [hpres i c]) (e.symm (σ (e ⟨i, c⟩))).2
    have hcast : ∀ (i : Fin d)
        (x : Σ j : Fin d, Fin (lam.rows j))
        (hi : x.1 = i), HEq (cast (by rw [hi]) x.2) x.2 := by
      intro i ⟨j, r⟩ hi
      dsimp only at hi
      subst hi
      exact HEq.rfl
    have hf_inj : ∀ i, Function.Injective (f i) := by
      intro i c₁ c₂ h
      have h1 : e.symm (σ (e ⟨i, c₁⟩)) = e.symm (σ (e ⟨i, c₂⟩)) := by
        refine Sigma.ext ((hpres i c₁).trans (hpres i c₂).symm) ?_
        have hheq₁ := hcast i (e.symm (σ (e ⟨i, c₁⟩))) (hpres i c₁)
        have hheq₂ := hcast i (e.symm (σ (e ⟨i, c₂⟩))) (hpres i c₂)
        exact hheq₁.symm.trans ((heq_of_eq h).trans hheq₂)
      have h2 := e.injective (σ.injective (e.symm.injective h1))
      exact eq_of_heq (Sigma.mk.inj h2).2
    let s : ∀ i : Fin d, Equiv.Perm (Fin (lam.rows i)) :=
      fun i => Equiv.ofBijective (f i) (Finite.injective_iff_bijective.mp (hf_inj i))
    refine ⟨s, Subtype.ext (Equiv.ext (fun k => ?_))⟩
    have hEq : Equiv.sigmaCongrRight s (e.symm k) = e.symm (σ k) := by
      cases hk : e.symm k with
      | mk i c =>
        have hk' : k = e ⟨i, c⟩ := by rw [← hk]; simp
        subst hk'
        refine Sigma.ext (hpres i c).symm ?_
        have h2 : (Equiv.sigmaCongrRight s ⟨i, c⟩).2 = f i c := rfl
        rw [h2]
        exact hcast i (e.symm (σ (e ⟨i, c⟩))) (hpres i c)
    change e (Equiv.sigmaCongrRight s (e.symm k)) = σ k
    rw [hEq, Equiv.apply_symm_apply]

theorem card_rowSubgroup {d n : ℕ} (lam : YoungDiag d n) :
    Fintype.card (rowSubgroup lam) = ∏ i : Fin d, (lam.rows i).factorial := by
  rw [← Fintype.card_of_bijective (rowPermToSubgroup_bijective lam)]
  rw [Fintype.card_pi]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Fintype.card_perm, Fintype.card_fin]

theorem prove_claim_7 : claim_7 := by
  intro d n _ lam
  rw [pOp_basisVec_boxRow, card_rowSubgroup]

private def lam111 : YoungDiag 3 3 where
  rows := fun _ => 1
  antitone := fun _ _ _ => le_refl 1
  sum_eq := by decide

private theorem boxRow_lam111_injective : Function.Injective (boxRow lam111) := by
  intro k₁ k₂ h
  apply (boxEquiv lam111).symm.injective
  cases h1 : (boxEquiv lam111).symm k₁ with
  | mk i₁ c₁ =>
    cases h2 : (boxEquiv lam111).symm k₂ with
    | mk i₂ c₂ =>
      have hi : i₁ = i₂ := by
        change ((boxEquiv lam111).symm k₁).1 = ((boxEquiv lam111).symm k₂).1 at h
        rw [h1, h2] at h
        exact h
      subst hi
      have hc : c₁ = c₂ := Fin.ext (by
        have hlt1 := c₁.isLt
        have hlt2 := c₂.isLt
        change c₁.val < 1 at hlt1
        change c₂.val < 1 at hlt2
        omega)
      subst hc
      rfl

private theorem pOp_lam111_boxRow :
    pOp lam111 (basisVec (boxRow lam111)) = basisVec (boxRow lam111) := by
  rw [prove_claim_7 3 3 (by norm_num) lam111]
  have hprod : (∏ i : Fin 3, (lam111.rows i).factorial) = 1 := by decide
  rw [hprod]
  simp

private theorem mem_colSubgroup_lam111 (τ : Equiv.Perm (Fin 3)) : τ ∈ colSubgroup lam111 := by
  intro k
  have h0 : ∀ x : Fin 3, boxCol lam111 x = 0 := by
    intro x
    have hlt := ((boxEquiv lam111).symm x).2.isLt
    change ((boxEquiv lam111).symm x).2.val < 1 at hlt
    change ((boxEquiv lam111).symm x).2.val = 0
    omega
  rw [h0, h0]

private theorem card_colSubgroup_lam111 : Fintype.card (colSubgroup lam111) = 6 := by
  let e : Equiv.Perm (Fin 3) ≃ colSubgroup lam111 :=
    { toFun := fun τ => ⟨τ, mem_colSubgroup_lam111 τ⟩
      invFun := fun τ => τ.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]
  decide

private theorem inner_youngSymm_lam111_self :
    inner ℂ (youngSymm lam111 (basisVec (boxRow lam111)))
      (youngSymm lam111 (basisVec (boxRow lam111))) = 6 := by
  change inner ℂ (qOp lam111 (pOp lam111 (basisVec (boxRow lam111))))
      (qOp lam111 (pOp lam111 (basisVec (boxRow lam111)))) = 6
  rw [pOp_lam111_boxRow]
  unfold qOp
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, tildePi_basisVec]
  rw [sum_inner]
  have hterm : ∀ τ₁ : colSubgroup lam111,
      inner ℂ (((Equiv.Perm.sign τ₁.val : ℤ) : ℂ) • basisVec (boxRow lam111 ∘ ⇑(τ₁.val⁻¹)))
        (∑ τ₂ : colSubgroup lam111,
          ((Equiv.Perm.sign τ₂.val : ℤ) : ℂ) • basisVec (boxRow lam111 ∘ ⇑(τ₂.val⁻¹))) = 1 := by
    intro τ₁
    rw [inner_sum]
    have hdiag : ∀ τ₂ : colSubgroup lam111,
        inner ℂ (((Equiv.Perm.sign τ₁.val : ℤ) : ℂ) • basisVec (boxRow lam111 ∘ ⇑(τ₁.val⁻¹)))
          (((Equiv.Perm.sign τ₂.val : ℤ) : ℂ) • basisVec (boxRow lam111 ∘ ⇑(τ₂.val⁻¹))) =
        if τ₂ = τ₁ then (1 : ℂ) else 0 := by
      intro τ₂
      rw [inner_smul_left, inner_smul_right, inner_basisVec, basisVec_apply]
      by_cases hτ : τ₂ = τ₁
      · subst hτ
        rw [if_pos rfl, if_pos rfl, mul_one]
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ₂.val) with h1 | h1 <;> simp [h1]
      · have hne : boxRow lam111 ∘ ⇑(τ₁.val⁻¹) ≠ boxRow lam111 ∘ ⇑(τ₂.val⁻¹) := by
          intro heq
          apply hτ
          apply Subtype.ext
          apply inv_injective
          apply Equiv.ext
          intro k
          exact boxRow_lam111_injective (congrFun heq.symm k)
        rw [if_neg hτ, if_neg hne, mul_zero, mul_zero]
    simp_rw [hdiag]
    simp
  simp_rw [hterm]
  simp [card_colSubgroup_lam111]

private theorem inner_pOp_youngSymm_lam111 :
    inner ℂ (pOp lam111 (basisVec (boxRow lam111)))
      (youngSymm lam111 (basisVec (boxRow lam111))) = 1 := by
  change inner ℂ (pOp lam111 (basisVec (boxRow lam111)))
      (qOp lam111 (pOp lam111 (basisVec (boxRow lam111)))) = 1
  rw [pOp_lam111_boxRow]
  unfold qOp
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, tildePi_basisVec, inner_sum,
    inner_smul_right, inner_basisVec, basisVec_apply]
  have hterm : ∀ τ : colSubgroup lam111,
      ((Equiv.Perm.sign τ.val : ℤ) : ℂ) *
        (if boxRow lam111 = boxRow lam111 ∘ ⇑(τ.val⁻¹) then (1 : ℂ) else 0) =
      if τ = 1 then (1 : ℂ) else 0 := by
    intro τ
    by_cases hτ : τ = 1
    · subst hτ
      have heq : boxRow lam111 = boxRow lam111 ∘ ⇑((1 : colSubgroup lam111).val⁻¹) := rfl
      rw [if_pos rfl, if_pos heq]
      simp
    · have hne : boxRow lam111 ≠ boxRow lam111 ∘ ⇑(τ.val⁻¹) := by
        intro heq
        apply hτ
        apply Subtype.ext
        apply inv_injective
        apply Equiv.ext
        intro k
        exact boxRow_lam111_injective (congrFun heq.symm k)
      rw [if_neg hτ, if_neg hne, mul_zero]
  simp_rw [hterm]
  simp

theorem refute_claim_6 : ¬ claim_6 := by
  intro h
  have hspec := h 3 3 (by norm_num) lam111 (boxRow lam111) (boxRow lam111)
  rw [inner_youngSymm_lam111_self, inner_pOp_youngSymm_lam111, mul_one] at hspec
  have hprod : (∏ i : Fin 3, (i.val + 1) ^ (lam111.rows i -
      if h : i.val + 1 < 3 then lam111.rows ⟨i.val + 1, h⟩ else 0)) = 3 := by decide
  rw [hprod] at hspec
  norm_num at hspec

theorem refute_claim_8 : ¬ claim_8 := by
  intro h
  have hspec := h 3 3 (by norm_num) lam111
  have hket_ne : youngSymm lam111 (basisVec (boxRow lam111)) ≠ 0 :=
    youngSymm_boxRow_ne_zero (by norm_num) lam111
  have hlhs : ‖(ketZero lam111 : TensorSpace 3 3)‖ = 1 := by
    change ‖(((‖youngSymm lam111 (basisVec (boxRow lam111))‖ : ℝ)⁻¹ : ℝ) : ℂ) •
      youngSymm lam111 (basisVec (boxRow lam111))‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hket_ne)
  have hnorm_sq : ‖youngSymm lam111 (basisVec (boxRow lam111))‖ ^ 2 = 6 := by
    have hinner := inner_youngSymm_lam111_self
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hinner
    have hre := congrArg Complex.re hinner
    simpa [← Complex.ofReal_pow] using hre
  have hprod : (∏ i : Fin 3, ((lam111.rows i).factorial : ℝ) *
      Real.sqrt (((i.val + 1) ^ (lam111.rows i -
        if h : i.val + 1 < 3 then lam111.rows ⟨i.val + 1, h⟩ else 0) : ℕ) : ℝ)) =
      Real.sqrt 3 := by
    rw [Fin.prod_univ_three]
    simp [lam111]
  rw [hprod] at hspec
  have hnorm_eq := congrArg (fun v : TensorSpace 3 3 => ‖v‖ ^ 2) hspec
  rw [hlhs, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg 3)),
    mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hnorm_sq] at hnorm_eq
  norm_num at hnorm_eq

end Audit.A2887

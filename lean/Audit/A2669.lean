import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Field.GeomSum

set_option autoImplicit false

namespace Audit.A2669

open scoped BigOperators Matrix ComplexOrder

/-- Index reversal along the third mode: 0 maps to 0, and k > 0 maps to p - k. -/
def revIdx {p : ℕ} (k : Fin p) : Fin p :=
  if hk : k.val = 0 then k
  else ⟨p - k.val, Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt) (Nat.pos_of_ne_zero hk)⟩

/-- Cyclic index difference (t - s) mod p in Fin p. -/
def subIdx {p : ℕ} (t s : Fin p) : Fin p :=
  ⟨(t.val + p - s.val) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt)⟩

/-- Circular convolution of two real tubes of length p. -/
def circConv {p : ℕ} (a b : Fin p → ℝ) : Fin p → ℝ :=
  fun t => ∑ s : Fin p, a s * b (subIdx t s)

/-- Tensor-tensor product (t-prod) of two third-order real tensors (Definition 2.4). -/
def tProd {m k n p : ℕ} (A : Fin m → Fin k → Fin p → ℝ) (B : Fin k → Fin n → Fin p → ℝ) :
    Fin m → Fin n → Fin p → ℝ :=
  fun i j t => ∑ r : Fin k, circConv (A i r) (B r j) t

/-- Tensor conjugate transpose for a real third-order tensor (Definition 2.3). -/
def tConjTranspose {m n p : ℕ} (A : Fin m → Fin n → Fin p → ℝ) :
    Fin n → Fin m → Fin p → ℝ :=
  fun i j t => A j i (revIdx t)

/-- Identity third-order tensor (Definition 2.5). -/
def tIdentity (n p : ℕ) : Fin n → Fin n → Fin p → ℝ :=
  fun i j t => if i = j ∧ t.val = 0 then 1 else 0

/-- Orthogonal third-order tensor (Definition 2.6). -/
def IsOrthogonalTensor {n p : ℕ} (Q : Fin n → Fin n → Fin p → ℝ) : Prop :=
  tProd (tConjTranspose Q) Q = tIdentity n p ∧ tProd Q (tConjTranspose Q) = tIdentity n p

/-- f-diagonal third-order tensor (Definition 2.7). -/
def IsFDiagonal {m n p : ℕ} (S : Fin m → Fin n → Fin p → ℝ) : Prop :=
  ∀ (i : Fin m) (j : Fin n) (t : Fin p), i.val ≠ j.val → S i j t = 0

/-- Theorem 2.1 (t-SVD): Every real third-order tensor admits a t-SVD A = U * S * V^H
with orthogonal real tensors U, V and f-diagonal real tensor S. -/
def claim_1 : Prop :=
  ∀ (n1 n2 n3 : ℕ), 0 < n1 → 0 < n2 → 0 < n3 →
    ∀ (A : Fin n1 → Fin n2 → Fin n3 → ℝ),
      ∃ (U : Fin n1 → Fin n1 → Fin n3 → ℝ)
        (S : Fin n1 → Fin n2 → Fin n3 → ℝ)
        (V : Fin n2 → Fin n2 → Fin n3 → ℝ),
        IsOrthogonalTensor U ∧
        IsOrthogonalTensor V ∧
        IsFDiagonal S ∧
        A = tProd (tProd U S) (tConjTranspose V)

/-! Helper lemmas for Matrix SVD over RCLike fields (ℝ and ℂ). -/

private theorem exists_matrix_svd_of_le {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ} (hnm : n ≤ m)
    (M : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ (U : Matrix (Fin m) (Fin m) 𝕜) (S : Matrix (Fin m) (Fin n) 𝕜)
      (V : Matrix (Fin n) (Fin n) 𝕜),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      (∀ i j, i.val ≠ j.val → S i j = 0) ∧
      M = U * S * Vᴴ := by
  have hP : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  have hH : (Mᴴ * M).IsHermitian := hP.isHermitian
  let V : Matrix (Fin n) (Fin n) 𝕜 := hH.eigenvectorUnitary
  have hV_star_mul : Vᴴ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hV_mul_star : V * Vᴴ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hdiag : Vᴴ * (Mᴴ * M) * V = Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    simpa [V, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
      using hH.conjStarAlgAut_star_eigenvectorUnitary
  have hMV_gram : (M * V)ᴴ * (M * V) = Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ M V, ← Matrix.mul_assoc,
      hdiag]
  let σ : Fin n → ℝ := fun j => Real.sqrt (hH.eigenvalues j)
  have hσ_sq : ∀ j : Fin n, (σ j) ^ 2 = hH.eigenvalues j := fun j =>
    Real.sq_sqrt (hP.eigenvalues_nonneg j)
  let s : Set (Fin m) := {i | ∃ (h : i.val < n), σ ⟨i.val, h⟩ ≠ 0}
  let v : Fin m → EuclideanSpace 𝕜 (Fin m) := fun i =>
    if h : i.val < n then
      (RCLike.ofReal (σ ⟨i.val, h⟩)⁻¹ : 𝕜) • WithLp.toLp 2 (fun r => (M * V) r ⟨i.val, h⟩)
    else 0
  have hv : Orthonormal 𝕜 (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩
    have ⟨h₁, hσ₁⟩ := hi₁
    have ⟨h₂, hσ₂⟩ := hi₂
    simp only [Set.domRestrict_apply, v, dif_pos h₁, dif_pos h₂]
    rw [inner_smul_left, inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
    have hdot : dotProduct (fun r => (M * V) r ⟨i₂.val, h₂⟩)
        (star (fun r => (M * V) r ⟨i₁.val, h₁⟩)) =
        ((M * V)ᴴ * (M * V)) ⟨i₁.val, h₁⟩ ⟨i₂.val, h₂⟩ := by
      simp [dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
    rw [hdot, hMV_gram, Matrix.diagonal_apply]
    simp only [Function.comp_apply, RCLike.conj_ofReal]
    by_cases hij : i₁ = i₂
    · subst hij
      simp only [ite_true]
      have hsq' : (RCLike.ofReal (hH.eigenvalues ⟨i₁.val, h₁⟩) : 𝕜) =
          RCLike.ofReal (σ ⟨i₁.val, h₁⟩) * RCLike.ofReal (σ ⟨i₁.val, h₁⟩) := by
        rw [← hσ_sq ⟨i₁.val, h₁⟩, sq, RCLike.ofReal_mul]
      rw [hsq']
      have hσ₁' : (RCLike.ofReal (σ ⟨i₁.val, h₁⟩) : 𝕜) ≠ 0 := by
        simpa [RCLike.ofReal_eq_zero] using hσ₁
      rw [RCLike.ofReal_inv]
      field_simp [hσ₁']
    · have hsub : (⟨i₁, hi₁⟩ : s) ≠ ⟨i₂, hi₂⟩ := fun h => hij (congrArg Subtype.val h)
      have hfin : (⟨i₁.val, h₁⟩ : Fin n) ≠ ⟨i₂.val, h₂⟩ := fun h =>
        hij (Fin.ext (Fin.mk.inj h))
      simp [hsub, hfin]
  have hcard : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin m)) = Fintype.card (Fin m) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
  let Uu : Matrix.unitaryGroup (Fin m) 𝕜 :=
    ⟨(EuclideanSpace.basisFun (Fin m) 𝕜).toBasis.toMatrix b.toBasis,
      (EuclideanSpace.basisFun (Fin m) 𝕜).toMatrix_orthonormalBasis_mem_unitary b⟩
  let U : Matrix (Fin m) (Fin m) 𝕜 := Uu
  have hU_apply : ∀ r c : Fin m, U r c = (b c) r := fun r c => by
    simp [U, Uu, Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_repr]
  have hU_star_mul : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self Uu
  have hU_mul_star : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self Uu
  let S : Matrix (Fin m) (Fin n) 𝕜 := Matrix.of (fun r c =>
    if r.val = c.val then RCLike.ofReal (σ c) else 0)
  have hS_diag : ∀ i j, i.val ≠ j.val → S i j = 0 := fun i j hij => by
    simp [S, hij]
  have hMV_eq_US : M * V = U * S := by
    ext r j
    conv_rhs => rw [Matrix.mul_apply]
    let jm : Fin m := ⟨j.val, lt_of_lt_of_le j.isLt hnm⟩
    have hsum : ∑ c : Fin m, U r c * S c j = U r jm * RCLike.ofReal (σ j) := by
      rw [Finset.sum_eq_single jm]
      · simp [S, jm]
      · intro c _ hne
        have : c.val ≠ j.val := fun h => hne (Fin.ext h)
        simp [S, this]
      · intro h; exact absurd (Finset.mem_univ jm) h
    rw [hsum, hU_apply]
    by_cases hσj : σ j = 0
    · rw [hσj, RCLike.ofReal_zero, mul_zero]
      have hcol_norm : ∑ i : Fin m, ‖(M * V) i j‖ ^ 2 = 0 := by
        have hdiag_jj : ((M * V)ᴴ * (M * V)) j j = 0 := by
          rw [hMV_gram, Matrix.diagonal_apply_eq]
          simp [← hσ_sq j, hσj]
        have hre : RCLike.re (((M * V)ᴴ * (M * V)) j j) = 0 := by
          rw [hdiag_jj, map_zero]
        rw [Matrix.mul_apply, map_sum] at hre
        have hterm : ∀ i : Fin m,
            RCLike.re ((M * V)ᴴ j i * (M * V) i j) = ‖(M * V) i j‖ ^ 2 := fun i => by
          rw [Matrix.conjTranspose_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
            RCLike.ofReal_re]
        simpa only [hterm] using hre
      have hr0 : ‖(M * V) r j‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hcol_norm r (Finset.mem_univ r)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hr0)
    · have hjm_mem : jm ∈ s := ⟨j.isLt, hσj⟩
      rw [hb jm hjm_mem]
      have hjmlt : jm.val < n := j.isLt
      simp only [v, dif_pos hjmlt, PiLp.smul_apply, smul_eq_mul, PiLp.toLp_apply]
      have hjm_eq : (⟨jm.val, hjmlt⟩ : Fin n) = j := Fin.ext rfl
      rw [hjm_eq]
      have hσj' : (RCLike.ofReal (σ j) : 𝕜) ≠ 0 := by
        simpa [RCLike.ofReal_eq_zero] using hσj
      rw [RCLike.ofReal_inv]
      have : (RCLike.ofReal (σ j) : 𝕜)⁻¹ * (M * V) r j * RCLike.ofReal (σ j) = (M * V) r j := by
        field_simp [hσj']
      exact this.symm
  refine ⟨U, S, V, hU_star_mul, hU_mul_star, hV_star_mul, hV_mul_star, hS_diag, ?_⟩
  calc
    M = M * 1 := (Matrix.mul_one M).symm
    _ = M * (V * Vᴴ) := by rw [hV_mul_star]
    _ = (M * V) * Vᴴ := by rw [Matrix.mul_assoc]
    _ = U * S * Vᴴ := by rw [hMV_eq_US]

private theorem exists_matrix_svd {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ (U : Matrix (Fin m) (Fin m) 𝕜) (S : Matrix (Fin m) (Fin n) 𝕜)
      (V : Matrix (Fin n) (Fin n) 𝕜),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      (∀ i j, i.val ≠ j.val → S i j = 0) ∧
      M = U * S * Vᴴ := by
  by_cases hnm : n ≤ m
  · exact exists_matrix_svd_of_le hnm M
  · have hmn : m ≤ n := Nat.le_of_not_ge hnm
    obtain ⟨V, S', U, hV1, hV2, hU1, hU2, hS'diag, hMH⟩ := exists_matrix_svd_of_le hmn Mᴴ
    refine ⟨U, S'ᴴ, V, hU1, hU2, hV1, hV2, ?_, ?_⟩
    · intro i j hij
      rw [Matrix.conjTranspose_apply, hS'diag j i hij.symm, star_zero]
    · calc
        M = (Mᴴ)ᴴ := (Matrix.conjTranspose_conjTranspose M).symm
        _ = (V * S' * Uᴴ)ᴴ := by rw [hMH]
        _ = U * S'ᴴ * Vᴴ := by
          simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-! Helper lemmas for discrete Fourier transform on Fin p (p > 0). -/

private theorem revIdx_invol {p : ℕ} (k : Fin p) : revIdx (revIdx k) = k := by
  by_cases hk : k.val = 0
  · simp [revIdx, hk]
  · have hlt : k.val < p := k.isLt
    have hpos : p - k.val ≠ 0 := by omega
    apply Fin.ext
    simp [revIdx, hk, hpos]
    omega

private theorem revIdx_val_add_mod {p : ℕ} (k : Fin p) :
    (k.val + (revIdx k).val) % p = 0 := by
  unfold revIdx
  split_ifs with h1
  · simp [h1]
  · have hp : k.val < p := k.isLt
    have hsum : k.val + (p - k.val) = p := by omega
    rw [hsum, Nat.mod_self]

private theorem subIdx_add_mod {p : ℕ} (t s : Fin p) :
    (s.val + (subIdx t s).val) % p = t.val := by
  unfold subIdx
  have hs : s.val < p := s.isLt
  have ht : t.val < p := t.isLt
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hsum : s.val + (t.val + p - s.val) = t.val + p := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt ht]

private theorem subIdx_eq_zero_iff {p : ℕ} (t s : Fin p) :
    (subIdx t s).val = 0 ↔ s = t := by
  constructor
  · intro h
    have h1 := subIdx_add_mod t s
    rw [h, add_zero, Nat.mod_eq_of_lt s.isLt] at h1
    exact Fin.ext h1
  · rintro rfl
    unfold subIdx
    have hs : s.val < p := s.isLt
    have : s.val + p - s.val = p := by omega
    simp [this]

private def addIdx {p : ℕ} (s u : Fin p) : Fin p :=
  ⟨(s.val + u.val) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt)⟩

private theorem addIdx_subIdx {p : ℕ} (t s : Fin p) : addIdx s (subIdx t s) = t :=
  Fin.ext (subIdx_add_mod t s)

private theorem subIdx_addIdx {p : ℕ} (s u : Fin p) : subIdx (addIdx s u) s = u := by
  apply Fin.ext
  simp only [subIdx, addIdx]
  have hs : s.val < p := s.isLt
  have hu : u.val < p := u.isLt
  by_cases hsu : s.val + u.val < p
  · rw [Nat.mod_eq_of_lt hsu]
    have : s.val + u.val + p - s.val = u.val + p := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
  · have hmod : (s.val + u.val) % p = s.val + u.val - p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have : s.val + u.val - p + p - s.val = u.val := by omega
    rw [this, Nat.mod_eq_of_lt hu]

private noncomputable def omega (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))

private theorem omega_pow_p {p : ℕ} (hp : 0 < p) : omega p ^ p = 1 := by
  unfold omega
  rw [← Complex.exp_nat_mul]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  have harg : (p : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hpC]
  rw [harg, Complex.exp_two_pi_mul_I]

private theorem omega_star {p : ℕ} : star (omega p) = (omega p)⁻¹ := by
  unfold omega
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

private theorem omega_ne_zero {p : ℕ} : omega p ≠ 0 := Complex.exp_ne_zero _

private theorem omega_pow_mod {p : ℕ} (hp : 0 < p) (a : ℕ) :
    omega p ^ (a % p) = omega p ^ a := by
  conv_rhs => rw [← Nat.div_add_mod a p]
  rw [pow_add, pow_mul, omega_pow_p hp, one_pow, one_mul]

private theorem omega_pow_eq_one_iff {p : ℕ} (hp : 0 < p) (a : ℕ) :
    omega p ^ a = 1 ↔ p ∣ a := by
  constructor
  · intro h
    rw [← omega_pow_mod hp a] at h
    unfold omega at h
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h
    rcases h with ⟨k, hk⟩
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
    have hfrac : ((a % p : ℕ) : ℂ) = (k : ℂ) * (p : ℂ) := by
      have h1 : (((a % p : ℕ) : ℂ) / (p : ℂ)) * (2 * Real.pi * Complex.I) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        calc
          (((a % p : ℕ) : ℂ) / (p : ℂ)) * (2 * Real.pi * Complex.I)
              = ((a % p : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) := by ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      have h2 := mul_right_cancel₀ h2piI h1
      exact (div_eq_iff hpC).mp h2
    have hre : ((a % p : ℕ) : ℝ) = (k : ℝ) * (p : ℝ) := by
      have := congrArg Complex.re hfrac
      simpa using this
    have hk_int : ((a % p : ℕ) : ℤ) = k * (p : ℤ) := by
      apply Int.cast_injective (α := ℝ)
      simp only [Int.cast_mul, Int.cast_natCast]
      exact hre
    have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
    have hltZ : ((a % p : ℕ) : ℤ) < (p : ℤ) := by exact_mod_cast (Nat.mod_lt a hp)
    have hnnZ : (0 : ℤ) ≤ ((a % p : ℕ) : ℤ) := Nat.cast_nonneg _
    have hk0 : k = 0 := by nlinarith
    have hzero : a % p = 0 := by
      rw [hk0, zero_mul] at hk_int
      exact_mod_cast hk_int
    exact Nat.dvd_of_mod_eq_zero hzero
  · rintro ⟨c, rfl⟩
    rw [pow_mul, omega_pow_p hp, one_pow]

private theorem sum_omega_pow {p : ℕ} (hp : 0 < p) (d : ℕ) :
    ∑ k : Fin p, omega p ^ (k.val * d) = if p ∣ d then (p : ℂ) else 0 := by
  have hsum : ∑ k : Fin p, omega p ^ (k.val * d) =
      ∑ k ∈ Finset.range p, (omega p ^ d) ^ k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => (omega p ^ d) ^ k) p]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← pow_mul, mul_comm]
  rw [hsum]
  by_cases hd : p ∣ d
  · rw [if_pos hd]
    have h1 : omega p ^ d = 1 := (omega_pow_eq_one_iff hp d).mpr hd
    simp [h1]
  · rw [if_neg hd]
    have hne : omega p ^ d ≠ 1 := mt (omega_pow_eq_one_iff hp d).mp hd
    rw [geom_sum_eq hne]
    rw [← pow_mul, mul_comm d p, pow_mul, omega_pow_p hp, one_pow, sub_self, zero_div]

private theorem omega_pow_mul_star {p : ℕ} (hp : 0 < p) (c : ℕ) (t s : Fin p) :
    omega p ^ (c * t.val) * star (omega p) ^ (c * s.val) =
      omega p ^ (c * (subIdx t s).val) := by
  have hne : omega p ^ (c * s.val) ≠ 0 := pow_ne_zero _ omega_ne_zero
  apply mul_right_cancel₀ hne
  rw [mul_assoc, omega_star, inv_pow, inv_mul_cancel₀ hne, mul_one]
  rw [← pow_add, ← mul_add, ← omega_pow_mod hp (c * t.val),
    ← omega_pow_mod hp (c * ((subIdx t s).val + s.val))]
  congr 1
  rw [Nat.mul_mod c t.val p, Nat.mul_mod c ((subIdx t s).val + s.val) p,
    add_comm (subIdx t s).val s.val, subIdx_add_mod t s, Nat.mod_eq_of_lt t.isLt]

private theorem star_omega_pow_left {p : ℕ} (hp : 0 < p) (k : Fin p) (c : ℕ) :
    star (omega p) ^ (k.val * c) = omega p ^ ((revIdx k).val * c) := by
  rw [omega_star, inv_pow]
  have hmul : omega p ^ (k.val * c) * omega p ^ ((revIdx k).val * c) = 1 := by
    rw [← pow_add, ← add_mul, omega_pow_eq_one_iff hp]
    exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero (revIdx_val_add_mod k)) c
  exact inv_eq_of_mul_eq_one_right hmul

private theorem star_omega_pow_right {p : ℕ} (hp : 0 < p) (c : ℕ) (t : Fin p) :
    star (omega p) ^ (c * t.val) = omega p ^ (c * (revIdx t).val) := by
  rw [mul_comm c t.val, mul_comm c (revIdx t).val]
  exact star_omega_pow_left hp t c

private noncomputable def dft {p : ℕ} (x : Fin p → ℂ) (k : Fin p) : ℂ :=
  ∑ t : Fin p, x t * omega p ^ (k.val * t.val)

private noncomputable def idft {p : ℕ} (y : Fin p → ℂ) (t : Fin p) : ℂ :=
  (p : ℂ)⁻¹ * ∑ k : Fin p, y k * star (omega p) ^ (k.val * t.val)

private theorem idft_dft {p : ℕ} (hp : 0 < p) (x : Fin p → ℂ) : idft (dft x) = x := by
  funext s
  unfold idft dft
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ t : Fin p,
      ∑ k : Fin p, x t * omega p ^ (k.val * t.val) * star (omega p) ^ (k.val * s.val) =
      if s = t then x t * (p : ℂ) else 0 := fun t => by
    have h1 : ∀ k : Fin p,
        x t * omega p ^ (k.val * t.val) * star (omega p) ^ (k.val * s.val) =
        x t * omega p ^ (k.val * (subIdx t s).val) := fun k => by
      rw [mul_assoc, omega_pow_mul_star hp k.val t s]
    simp_rw [h1, ← Finset.mul_sum, sum_omega_pow hp (subIdx t s).val]
    have hdvd : p ∣ (subIdx t s).val ↔ s = t := by
      rw [← subIdx_eq_zero_iff t s]
      exact ⟨fun h => Nat.eq_zero_of_dvd_of_lt h (subIdx t s).isLt, fun h => by rw [h]; exact dvd_zero p⟩
    by_cases hst : s = t
    · rw [if_pos (hdvd.mpr hst), if_pos hst]
    · rw [if_neg (mt hdvd.mp hst), if_neg hst, mul_zero]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq Finset.univ s (fun t => x t * (p : ℂ))]
  simp only [Finset.mem_univ, ite_true]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  field_simp [hpC]

private theorem dft_idft {p : ℕ} (hp : 0 < p) (y : Fin p → ℂ) : dft (idft y) = y := by
  funext j
  unfold dft idft
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ k : Fin p,
      ∑ t : Fin p, y k * star (omega p) ^ (k.val * t.val) * omega p ^ (j.val * t.val) =
      if k = j then y k * (p : ℂ) else 0 := fun k => by
    have h1 : ∀ t : Fin p,
        y k * star (omega p) ^ (k.val * t.val) * omega p ^ (j.val * t.val) =
        y k * omega p ^ (t.val * (subIdx j k).val) := fun t => by
      rw [mul_assoc, mul_comm (star (omega p) ^ (k.val * t.val)), mul_comm j.val t.val,
        mul_comm k.val t.val, omega_pow_mul_star hp t.val j k]
    simp_rw [h1, ← Finset.mul_sum, sum_omega_pow hp (subIdx j k).val]
    have hdvd : p ∣ (subIdx j k).val ↔ k = j := by
      rw [← subIdx_eq_zero_iff j k]
      exact ⟨fun h => Nat.eq_zero_of_dvd_of_lt h (subIdx j k).isLt, fun h => by rw [h]; exact dvd_zero p⟩
    by_cases hkj : k = j
    · rw [if_pos (hdvd.mpr hkj), if_pos hkj]
    · rw [if_neg (mt hdvd.mp hkj), if_neg hkj, mul_zero]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq' Finset.univ j (fun k => y k * (p : ℂ))]
  simp only [Finset.mem_univ, ite_true]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  field_simp [hpC]

private theorem dft_circConv_ofReal {p : ℕ} (hp : 0 < p) (a b : Fin p → ℝ) (k : Fin p) :
    dft (fun t => (circConv a b t : ℂ)) k =
      dft (fun t => (a t : ℂ)) k * dft (fun t => (b t : ℂ)) k := by
  unfold dft circConv
  dsimp only
  have hlhs : ∑ t : Fin p, (↑(∑ s : Fin p, a s * b (subIdx t s)) : ℂ) * omega p ^ (k.val * t.val) =
      ∑ s : Fin p, ∑ t : Fin p, (a s : ℂ) * (b (subIdx t s) : ℂ) * omega p ^ (k.val * t.val) := by
    simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hlhs, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  let e : Fin p ≃ Fin p :=
    { toFun := fun t => subIdx t s
      invFun := fun u => addIdx s u
      left_inv := fun t => addIdx_subIdx t s
      right_inv := fun u => subIdx_addIdx s u }
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun u _ => ?_
  have he : subIdx (addIdx s u) s = u := subIdx_addIdx s u
  simp only [e, Equiv.coe_fn_symm_mk, he]
  have hpow : omega p ^ (k.val * (addIdx s u).val) =
      omega p ^ (k.val * s.val) * omega p ^ (k.val * u.val) := by
    rw [← pow_add, ← mul_add, ← omega_pow_mod hp (k.val * (addIdx s u).val),
      ← omega_pow_mod hp (k.val * (s.val + u.val))]
    congr 1
    simp only [addIdx]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [hpow]
  ring

private theorem dft_rev_ofReal {p : ℕ} (hp : 0 < p) (a : Fin p → ℝ) (k : Fin p) :
    dft (fun t => (a (revIdx t) : ℂ)) k = star (dft (fun t => (a t : ℂ)) k) := by
  unfold dft
  rw [Complex.star_def, map_sum]
  let e : Fin p ≃ Fin p :=
    { toFun := revIdx
      invFun := revIdx
      left_inv := revIdx_invol
      right_inv := revIdx_invol }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [e, Equiv.coe_fn_mk, revIdx_invol, map_mul, map_pow, Complex.conj_ofReal]
  rw [← Complex.star_def, star_omega_pow_right hp k.val t]

private theorem dft_ofReal_revIdx {p : ℕ} (hp : 0 < p) (a : Fin p → ℝ) (k : Fin p) :
    dft (fun t => (a t : ℂ)) (revIdx k) = star (dft (fun t => (a t : ℂ)) k) := by
  unfold dft
  rw [Complex.star_def, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_mul, map_pow, Complex.conj_ofReal, ← Complex.star_def,
    star_omega_pow_left hp k t.val]

private theorem idft_im_eq_zero {p : ℕ} (hp : 0 < p) (y : Fin p → ℂ)
    (hsym : ∀ k : Fin p, y (revIdx k) = star (y k)) (t : Fin p) :
    (idft y t).im = 0 := by
  have hstar : star (idft y t) = idft y t := by
    unfold idft
    rw [Complex.star_def, map_mul, map_inv₀, Complex.conj_natCast, map_sum]
    congr 1
    let e : Fin p ≃ Fin p :=
      { toFun := revIdx
        invFun := revIdx
        left_inv := revIdx_invol
        right_inv := revIdx_invol }
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [e, Equiv.coe_fn_mk, map_mul, map_pow]
    rw [← Complex.star_def, star_star, hsym k, star_star]
    congr 1
    exact (star_omega_pow_left hp k t.val).symm
  exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hstar)

private theorem dft_real_eq_of_eq {m n p : ℕ} (hp : 0 < p)
    (X Y : Fin m → Fin n → Fin p → ℝ)
    (h : ∀ (k : Fin p) (i : Fin m) (j : Fin n),
      dft (fun t => (X i j t : ℂ)) k = dft (fun t => (Y i j t : ℂ)) k) :
    X = Y := by
  funext i j t
  have hfun : dft (fun s => (X i j s : ℂ)) = dft (fun s => (Y i j s : ℂ)) :=
    funext fun k => h k i j
  have hid := congrFun (congrArg idft hfun) t
  rw [idft_dft hp, idft_dft hp] at hid
  exact Complex.ofReal_injective hid

private theorem dft_tProd {m k n p : ℕ} (hp : 0 < p)
    (A : Fin m → Fin k → Fin p → ℝ) (B : Fin k → Fin n → Fin p → ℝ)
    (q : Fin p) (i : Fin m) (j : Fin n) :
    dft (fun t => (tProd A B i j t : ℂ)) q =
      ∑ r : Fin k, dft (fun t => (A i r t : ℂ)) q * dft (fun t => (B r j t : ℂ)) q := by
  unfold tProd dft
  dsimp only
  have hlhs : ∑ t : Fin p, (↑(∑ r : Fin k, circConv (A i r) (B r j) t) : ℂ) * omega p ^ (q.val * t.val) =
      ∑ r : Fin k, ∑ t : Fin p, (circConv (A i r) (B r j) t : ℂ) * omega p ^ (q.val * t.val) := by
    simp_rw [Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hlhs]
  refine Finset.sum_congr rfl fun r _ => ?_
  simpa [dft] using dft_circConv_ofReal hp (A i r) (B r j) q

private theorem dft_tConjTranspose {m n p : ℕ} (hp : 0 < p)
    (A : Fin m → Fin n → Fin p → ℝ) (q : Fin p) (i : Fin n) (j : Fin m) :
    dft (fun t => (tConjTranspose A i j t : ℂ)) q =
      star (dft (fun t => (A j i t : ℂ)) q) := by
  unfold tConjTranspose
  exact dft_rev_ofReal hp (A j i) q

private theorem dft_tIdentity {n p : ℕ} (hp : 0 < p) (q : Fin p) (i j : Fin n) :
    dft (fun t => (tIdentity n p i j t : ℂ)) q = if i = j then 1 else 0 := by
  unfold dft tIdentity
  let z : Fin p := ⟨0, hp⟩
  rw [Finset.sum_eq_single z]
  · by_cases hij : i = j
    · simp [z, hij]
    · simp [z, hij]
  · intro t _ ht
    have htz : t.val ≠ 0 := fun h => ht (Fin.ext h)
    simp [htz]
  · intro h; exact absurd (Finset.mem_univ z) h

private theorem matrix_map_star_mul {a b c : ℕ}
    (M : Matrix (Fin a) (Fin b) ℂ) (N : Matrix (Fin b) (Fin c) ℂ) :
    (M * N).map star = M.map star * N.map star := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

private theorem matrix_map_star_conjTranspose {a b : ℕ}
    (M : Matrix (Fin a) (Fin b) ℂ) :
    (M.map star)ᴴ = (Mᴴ).map star := by
  ext i j
  simp [Matrix.conjTranspose_apply]

private theorem matrix_map_star_one {a : ℕ} :
    ((1 : Matrix (Fin a) (Fin a) ℂ)).map star = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private theorem matrix_map_ofReal_mul {a b c : ℕ}
    (M : Matrix (Fin a) (Fin b) ℝ) (N : Matrix (Fin b) (Fin c) ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

private theorem matrix_map_ofReal_conjTranspose {a b : ℕ}
    (M : Matrix (Fin a) (Fin b) ℝ) :
    (M.map Complex.ofReal)ᴴ = (Mᴴ).map Complex.ofReal := by
  ext i j
  simp [Matrix.conjTranspose_apply]

private theorem matrix_map_ofReal_one {a : ℕ} :
    ((1 : Matrix (Fin a) (Fin a) ℝ)).map Complex.ofReal = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem prove_claim_1 : claim_1 := by
  intro n1 n2 n3 _ _ hn3 A
  let Ahat : Fin n3 → Matrix (Fin n1) (Fin n2) ℂ :=
    fun k => Matrix.of (fun i j => dft (fun t => (A i j t : ℂ)) k)
  have hAhat_sym : ∀ k : Fin n3, Ahat (revIdx k) = (Ahat k).map star := fun k => by
    ext i j
    exact dft_ofReal_revIdx hn3 (A i j) k
  -- Real SVD for self-conjugate frequency slices (k = revIdx k)
  let AhatRe : Fin n3 → Matrix (Fin n1) (Fin n2) ℝ :=
    fun k => Matrix.of (fun i j => (Ahat k i j).re)
  have hAhatRe_eq : ∀ k : Fin n3, k = revIdx k → (AhatRe k).map Complex.ofReal = Ahat k := by
    intro k hk
    ext i j
    have hconj : star (Ahat k i j) = Ahat k i j := by
      have := congrFun (congrFun (hAhat_sym k) i) j
      rw [← hk] at this
      exact this.symm
    have him : (Ahat k i j).im = 0 :=
      Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hconj)
    apply Complex.ext
    · simp [AhatRe]
    · simp [AhatRe, him]
  let svdR := fun k => exists_matrix_svd (AhatRe k)
  let Ur : Fin n3 → Matrix (Fin n1) (Fin n1) ℝ := fun k => Classical.choose (svdR k)
  let Sr : Fin n3 → Matrix (Fin n1) (Fin n2) ℝ := fun k => Classical.choose (Classical.choose_spec (svdR k))
  let Vr : Fin n3 → Matrix (Fin n2) (Fin n2) ℝ := fun k => Classical.choose (Classical.choose_spec (Classical.choose_spec (svdR k)))
  have hsvdR : ∀ k : Fin n3,
      (Ur k)ᴴ * Ur k = 1 ∧ Ur k * (Ur k)ᴴ = 1 ∧
      (Vr k)ᴴ * Vr k = 1 ∧ Vr k * (Vr k)ᴴ = 1 ∧
      (∀ i j, i.val ≠ j.val → Sr k i j = 0) ∧
      AhatRe k = Ur k * Sr k * (Vr k)ᴴ := fun k =>
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (svdR k)))
  -- Complex SVD for general frequency slices
  let svdC := fun k => exists_matrix_svd (Ahat k)
  let Uc : Fin n3 → Matrix (Fin n1) (Fin n1) ℂ := fun k => Classical.choose (svdC k)
  let Sc : Fin n3 → Matrix (Fin n1) (Fin n2) ℂ := fun k => Classical.choose (Classical.choose_spec (svdC k))
  let Vc : Fin n3 → Matrix (Fin n2) (Fin n2) ℂ := fun k => Classical.choose (Classical.choose_spec (Classical.choose_spec (svdC k)))
  have hsvdC : ∀ k : Fin n3,
      (Uc k)ᴴ * Uc k = 1 ∧ Uc k * (Uc k)ᴴ = 1 ∧
      (Vc k)ᴴ * Vc k = 1 ∧ Vc k * (Vc k)ᴴ = 1 ∧
      (∀ i j, i.val ≠ j.val → Sc k i j = 0) ∧
      Ahat k = Uc k * Sc k * (Vc k)ᴴ := fun k =>
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (svdC k)))
  -- Conjugate-symmetric Fourier slices Uf, Sf, Vf
  let Uf : Fin n3 → Matrix (Fin n1) (Fin n1) ℂ := fun k =>
    if k = revIdx k then (Ur k).map Complex.ofReal
    else if k.val < (revIdx k).val then Uc k
    else (Uc (revIdx k)).map star
  let Sf : Fin n3 → Matrix (Fin n1) (Fin n2) ℂ := fun k =>
    if k = revIdx k then (Sr k).map Complex.ofReal
    else if k.val < (revIdx k).val then Sc k
    else (Sc (revIdx k)).map star
  let Vf : Fin n3 → Matrix (Fin n2) (Fin n2) ℂ := fun k =>
    if k = revIdx k then (Vr k).map Complex.ofReal
    else if k.val < (revIdx k).val then Vc k
    else (Vc (revIdx k)).map star
  have hUf_sym : ∀ k : Fin n3, Uf (revIdx k) = (Uf k).map star := fun k => by
    dsimp only [Uf]
    by_cases h1 : k = revIdx k
    · have h2 : revIdx k = revIdx (revIdx k) := by rw [revIdx_invol, ← h1]
      rw [if_pos h2, if_pos h1, ← h1]
      ext i j; simp
    · have h2 : revIdx k ≠ revIdx (revIdx k) := by rw [revIdx_invol]; exact Ne.symm h1
      rw [if_neg h2, if_neg h1]
      by_cases hlt : k.val < (revIdx k).val
      · have hnot : ¬ (revIdx k).val < (revIdx (revIdx k)).val := by rw [revIdx_invol]; omega
        rw [if_neg hnot, if_pos hlt, revIdx_invol]
      · have hlt' : (revIdx k).val < (revIdx (revIdx k)).val := by
          rw [revIdx_invol]
          have hne : k.val ≠ (revIdx k).val := fun h => h1 (Fin.ext h)
          omega
        rw [if_pos hlt', if_neg hlt]
        ext i j; simp
  have hSf_sym : ∀ k : Fin n3, Sf (revIdx k) = (Sf k).map star := fun k => by
    dsimp only [Sf]
    by_cases h1 : k = revIdx k
    · have h2 : revIdx k = revIdx (revIdx k) := by rw [revIdx_invol, ← h1]
      rw [if_pos h2, if_pos h1, ← h1]
      ext i j; simp
    · have h2 : revIdx k ≠ revIdx (revIdx k) := by rw [revIdx_invol]; exact Ne.symm h1
      rw [if_neg h2, if_neg h1]
      by_cases hlt : k.val < (revIdx k).val
      · have hnot : ¬ (revIdx k).val < (revIdx (revIdx k)).val := by rw [revIdx_invol]; omega
        rw [if_neg hnot, if_pos hlt, revIdx_invol]
      · have hlt' : (revIdx k).val < (revIdx (revIdx k)).val := by
          rw [revIdx_invol]
          have hne : k.val ≠ (revIdx k).val := fun h => h1 (Fin.ext h)
          omega
        rw [if_pos hlt', if_neg hlt]
        ext i j; simp
  have hVf_sym : ∀ k : Fin n3, Vf (revIdx k) = (Vf k).map star := fun k => by
    dsimp only [Vf]
    by_cases h1 : k = revIdx k
    · have h2 : revIdx k = revIdx (revIdx k) := by rw [revIdx_invol, ← h1]
      rw [if_pos h2, if_pos h1, ← h1]
      ext i j; simp
    · have h2 : revIdx k ≠ revIdx (revIdx k) := by rw [revIdx_invol]; exact Ne.symm h1
      rw [if_neg h2, if_neg h1]
      by_cases hlt : k.val < (revIdx k).val
      · have hnot : ¬ (revIdx k).val < (revIdx (revIdx k)).val := by rw [revIdx_invol]; omega
        rw [if_neg hnot, if_pos hlt, revIdx_invol]
      · have hlt' : (revIdx k).val < (revIdx (revIdx k)).val := by
          rw [revIdx_invol]
          have hne : k.val ≠ (revIdx k).val := fun h => h1 (Fin.ext h)
          omega
        rw [if_pos hlt', if_neg hlt]
        ext i j; simp
  have hUf_unit : ∀ k : Fin n3, (Uf k)ᴴ * Uf k = 1 ∧ Uf k * (Uf k)ᴴ = 1 := fun k => by
    dsimp only [Uf]
    split_ifs
    · rcases hsvdR k with ⟨h1, h2, _⟩
      exact ⟨by rw [matrix_map_ofReal_conjTranspose, ← matrix_map_ofReal_mul, h1, matrix_map_ofReal_one],
             by rw [matrix_map_ofReal_conjTranspose, ← matrix_map_ofReal_mul, h2, matrix_map_ofReal_one]⟩
    · rcases hsvdC k with ⟨h1, h2, _⟩
      exact ⟨h1, h2⟩
    · rcases hsvdC (revIdx k) with ⟨h1, h2, _⟩
      exact ⟨by rw [matrix_map_star_conjTranspose, ← matrix_map_star_mul, h1, matrix_map_star_one],
             by rw [matrix_map_star_conjTranspose, ← matrix_map_star_mul, h2, matrix_map_star_one]⟩
  have hVf_unit : ∀ k : Fin n3, (Vf k)ᴴ * Vf k = 1 ∧ Vf k * (Vf k)ᴴ = 1 := fun k => by
    dsimp only [Vf]
    split_ifs
    · rcases hsvdR k with ⟨_, _, h1, h2, _⟩
      exact ⟨by rw [matrix_map_ofReal_conjTranspose, ← matrix_map_ofReal_mul, h1, matrix_map_ofReal_one],
             by rw [matrix_map_ofReal_conjTranspose, ← matrix_map_ofReal_mul, h2, matrix_map_ofReal_one]⟩
    · rcases hsvdC k with ⟨_, _, h1, h2, _⟩
      exact ⟨h1, h2⟩
    · rcases hsvdC (revIdx k) with ⟨_, _, h1, h2, _⟩
      exact ⟨by rw [matrix_map_star_conjTranspose, ← matrix_map_star_mul, h1, matrix_map_star_one],
             by rw [matrix_map_star_conjTranspose, ← matrix_map_star_mul, h2, matrix_map_star_one]⟩
  have hSf_diag : ∀ k : Fin n3, ∀ (i : Fin n1) (j : Fin n2), i.val ≠ j.val → Sf k i j = 0 := by
    intro k i j hij
    dsimp only [Sf]
    split_ifs
    · rcases hsvdR k with ⟨_, _, _, _, hd, _⟩
      simp [hd i j hij]
    · rcases hsvdC k with ⟨_, _, _, _, hd, _⟩
      exact hd i j hij
    · rcases hsvdC (revIdx k) with ⟨_, _, _, _, hd, _⟩
      simp [hd i j hij]
  have hAhat_svd : ∀ k : Fin n3, Ahat k = Uf k * Sf k * (Vf k)ᴴ := fun k => by
    dsimp only [Uf, Sf, Vf]
    split_ifs with h1 _
    · rcases hsvdR k with ⟨_, _, _, _, _, heq⟩
      rw [← hAhatRe_eq k h1, heq, matrix_map_ofReal_mul, matrix_map_ofReal_mul,
        matrix_map_ofReal_conjTranspose]
    · rcases hsvdC k with ⟨_, _, _, _, _, heq⟩
      exact heq
    · rcases hsvdC (revIdx k) with ⟨_, _, _, _, _, heq⟩
      have hsym : Ahat k = (Ahat (revIdx k)).map star := by
        simpa [revIdx_invol] using hAhat_sym (revIdx k)
      rw [hsym, heq, matrix_map_star_mul, matrix_map_star_mul, matrix_map_star_conjTranspose]
  -- Inverse DFT to construct real tensors U, S, V
  let U : Fin n1 → Fin n1 → Fin n3 → ℝ := fun i j t => (idft (fun k => Uf k i j) t).re
  let S : Fin n1 → Fin n2 → Fin n3 → ℝ := fun i j t => (idft (fun k => Sf k i j) t).re
  let V : Fin n2 → Fin n2 → Fin n3 → ℝ := fun i j t => (idft (fun k => Vf k i j) t).re
  have hU_dft : ∀ (k : Fin n3) (i j : Fin n1), dft (fun t => (U i j t : ℂ)) k = Uf k i j := by
    intro k i j
    have hfun : (fun t => (U i j t : ℂ)) = idft (fun q => Uf q i j) := by
      funext t
      have him := idft_im_eq_zero hn3 (fun q => Uf q i j)
        (fun q => congrFun (congrFun (hUf_sym q) i) j) t
      apply Complex.ext <;> simp [U, him]
    rw [hfun, dft_idft hn3]
  have hS_dft : ∀ (k : Fin n3) (i : Fin n1) (j : Fin n2), dft (fun t => (S i j t : ℂ)) k = Sf k i j := by
    intro k i j
    have hfun : (fun t => (S i j t : ℂ)) = idft (fun q => Sf q i j) := by
      funext t
      have him := idft_im_eq_zero hn3 (fun q => Sf q i j)
        (fun q => congrFun (congrFun (hSf_sym q) i) j) t
      apply Complex.ext <;> simp [S, him]
    rw [hfun, dft_idft hn3]
  have hV_dft : ∀ (k : Fin n3) (i j : Fin n2), dft (fun t => (V i j t : ℂ)) k = Vf k i j := by
    intro k i j
    have hfun : (fun t => (V i j t : ℂ)) = idft (fun q => Vf q i j) := by
      funext t
      have him := idft_im_eq_zero hn3 (fun q => Vf q i j)
        (fun q => congrFun (congrFun (hVf_sym q) i) j) t
      apply Complex.ext <;> simp [V, him]
    rw [hfun, dft_idft hn3]
  refine ⟨U, S, V, ?_, ?_, ?_, ?_⟩
  · -- IsOrthogonalTensor U
    constructor
    · apply dft_real_eq_of_eq hn3
      intro k i j
      rw [dft_tProd hn3, dft_tIdentity hn3]
      have hmul : ∑ r : Fin n1, dft (fun t => (tConjTranspose U i r t : ℂ)) k *
          dft (fun t => (U r j t : ℂ)) k = ((Uf k)ᴴ * Uf k) i j := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [dft_tConjTranspose hn3, hU_dft, hU_dft, Matrix.conjTranspose_apply]
      rw [hmul, (hUf_unit k).1, Matrix.one_apply]
    · apply dft_real_eq_of_eq hn3
      intro k i j
      rw [dft_tProd hn3, dft_tIdentity hn3]
      have hmul : ∑ r : Fin n1, dft (fun t => (U i r t : ℂ)) k *
          dft (fun t => (tConjTranspose U r j t : ℂ)) k = (Uf k * (Uf k)ᴴ) i j := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [dft_tConjTranspose hn3, hU_dft, hU_dft, Matrix.conjTranspose_apply]
      rw [hmul, (hUf_unit k).2, Matrix.one_apply]
  · -- IsOrthogonalTensor V
    constructor
    · apply dft_real_eq_of_eq hn3
      intro k i j
      rw [dft_tProd hn3, dft_tIdentity hn3]
      have hmul : ∑ r : Fin n2, dft (fun t => (tConjTranspose V i r t : ℂ)) k *
          dft (fun t => (V r j t : ℂ)) k = ((Vf k)ᴴ * Vf k) i j := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [dft_tConjTranspose hn3, hV_dft, hV_dft, Matrix.conjTranspose_apply]
      rw [hmul, (hVf_unit k).1, Matrix.one_apply]
    · apply dft_real_eq_of_eq hn3
      intro k i j
      rw [dft_tProd hn3, dft_tIdentity hn3]
      have hmul : ∑ r : Fin n2, dft (fun t => (V i r t : ℂ)) k *
          dft (fun t => (tConjTranspose V r j t : ℂ)) k = (Vf k * (Vf k)ᴴ) i j := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [dft_tConjTranspose hn3, hV_dft, hV_dft, Matrix.conjTranspose_apply]
      rw [hmul, (hVf_unit k).2, Matrix.one_apply]
  · -- IsFDiagonal S
    intro i j t hij
    dsimp only [S, idft]
    have hzero : ∀ k : Fin n3, Sf k i j = 0 := fun k => hSf_diag k i j hij
    simp [hzero]
  · -- A = (U * S) * V^H
    apply dft_real_eq_of_eq hn3
    intro k i j
    rw [dft_tProd hn3]
    have hUS : ∀ r : Fin n2, dft (fun t => (tProd U S i r t : ℂ)) k = (Uf k * Sf k) i r := fun r => by
      rw [dft_tProd hn3, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hU_dft, hS_dft]
    have hrhs : ∑ r : Fin n2, dft (fun t => (tProd U S i r t : ℂ)) k *
        dft (fun t => (tConjTranspose V r j t : ℂ)) k = (Uf k * Sf k * (Vf k)ᴴ) i j := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hUS r, dft_tConjTranspose hn3, hV_dft, Matrix.conjTranspose_apply]
    rw [hrhs, ← hAhat_svd k]
    rfl

end Audit.A2669

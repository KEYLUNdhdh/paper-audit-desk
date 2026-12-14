import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3497

/-- Norm product for the D matrix. -/
def dNorm {K : Type} [CommRing K] (σ : K → K) (η : K) (s : ℕ) : K :=
  ∏ u ∈ Finset.range s, σ^[u] η

/-- The D matrix. -/
def dMat {K : Type} [CommRing K] (k ℓ : ℕ) (σ : K → K) (η : K) (β : Fin ℓ → K) :
    Matrix (Fin k) (Fin ℓ) K :=
  Matrix.of fun s j => σ^[(s.val)] (β j) * dNorm σ η s.val

/-- Frobenius power map. -/
def frobPow {K : Type} [CommRing K] (q : ℕ) (x : K) : K := x ^ q

/-- Proposition 1: column linearity of the D matrix. -/
def claim_1 : Prop :=
  ∀ (p e t i k ℓ ℓ1 : ℕ) [Fact p.Prime], 0 < e → 0 < t →
    ∀ (η : GaloisField p (e * t)) (β : Fin ℓ → GaloisField p (e * t))
      (A : Matrix (Fin ℓ) (Fin ℓ1) (GaloisField p (e * t))),
      (∀ a b, (A a b) ^ (p ^ e) = A a b) →
      dMat k ℓ (frobPow (p ^ e)) (η ^ i) β * A =
        dMat k ℓ1 (frobPow (p ^ e)) (η ^ i) (Matrix.vecMul β A)

theorem prove_claim_1 : claim_1 := by
  intro p e t i k ℓ ℓ1 _inst _he _ht η β A hA
  have hσadd : ∀ (s : ℕ) (x y : GaloisField p (e * t)),
      (frobPow (p ^ e))^[s] (x + y) = (frobPow (p ^ e))^[s] x + (frobPow (p ^ e))^[s] y := by
    intro s
    induction s with
    | zero => intro x y; simp
    | succ s ih =>
      intro x y
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      simp only [frobPow]
      exact add_pow_char_pow _ _ p e
  have hσmul : ∀ (s : ℕ) (x y : GaloisField p (e * t)),
      (frobPow (p ^ e))^[s] (x * y) = (frobPow (p ^ e))^[s] x * (frobPow (p ^ e))^[s] y := by
    intro s
    induction s with
    | zero => intro x y; simp
    | succ s ih =>
      intro x y
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      simp only [frobPow]
      rw [mul_pow]
  have hσzero : ∀ s : ℕ, (frobPow (p ^ e))^[s] (0 : GaloisField p (e * t)) = 0 := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Function.iterate_succ_apply', ih]
      have hp0 : p ≠ 0 := _inst.out.pos.ne'
      show (0 : GaloisField p (e * t)) ^ (p ^ e) = 0
      exact zero_pow (pow_ne_zero e hp0)
  have hσsum : ∀ (s : ℕ) {ι : Type} [DecidableEq ι] (γ : Finset ι) (f : ι → GaloisField p (e * t)),
      (frobPow (p ^ e))^[s] (∑ u ∈ γ, f u) = ∑ u ∈ γ, (frobPow (p ^ e))^[s] (f u) := by
    intro s ι _dec γ f
    induction γ using Finset.induction with
    | empty => simp [hσzero]
    | insert a γ ha ih =>
      rw [Finset.sum_insert ha, hσadd, ih, Finset.sum_insert ha]
  have hσfixed : ∀ (s : ℕ) (a : Fin ℓ) (b : Fin ℓ1),
      (frobPow (p ^ e))^[s] (A a b) = A a b := by
    intro s
    induction s with
    | zero => intro a b; simp
    | succ s ih =>
      intro a b
      rw [Function.iterate_succ_apply', ih]
      exact hA a b
  ext row col
  simp only [dMat, Matrix.mul_apply, Matrix.of_apply, Matrix.vecMul, dotProduct]
  have hsum : (frobPow (p ^ e))^[row.val] (∑ j : Fin ℓ, β j * A j col) =
      ∑ j : Fin ℓ, (frobPow (p ^ e))^[row.val] (β j) * A j col := by
    rw [hσsum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hσmul, hσfixed]
  rw [hsum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The beta vector in the construction. -/
def constrBeta {F K : Type} [Field F] [Field K] (ι : F →+* K) (hh a δ : ℕ)
    (Γ : Fin hh → K) (αs : Fin a → F) : Fin a → K :=
  fun j => ∑ u : Fin hh, Γ u * (ι (αs j)) ^ (δ - 1 + u.val)

/-- The parity check matrix in the construction, entrywise. -/
noncomputable def constrMat {F K : Type} [Field F] [Finite F] [Field K] (ι : F →+* K)
    (hh δ m a : ℕ) (Γ : Fin hh → K) (αs : Fin a → F) (γ : K) :
    Matrix ((Fin m × Fin (δ - 1)) ⊕ Fin hh) (Fin m × Fin a) K :=
  Matrix.of fun row col =>
    match row with
    | Sum.inl bs => if col.1 = bs.1 then (ι (αs col.2)) ^ (bs.2.val) else 0
    | Sum.inr s => (frobPow (Nat.card F))^[s.val] (constrBeta ι hh a δ Γ αs col.2) *
        dNorm (frobPow (Nat.card F)) (γ ^ (col.1.val)) s.val

/-- Minimum Hamming distance of a submodule code, with value zero for the zero code. -/
noncomputable def codeMinDist {K ι : Type} [Field K] [Fintype ι] [Finite K]
    (C : Submodule K (ι → K)) : ℕ := by
  classical
  haveI : Fintype (ι → K) := Fintype.ofFinite _
  exact ((Finset.univ.filter fun v : ι → K => v ∈ C ∧ v ≠ 0).image
    fun v => (Finset.univ.filter fun i : ι => v i ≠ 0).card).min.getD 0

/-- Theorem 2 distance assertion for the construction code. -/
def claim_2 : Prop :=
  ∀ (F K : Type) [Field F] [Finite F] [Field K] [Finite K] (ι : F →+* K)
    (hh r δ m : ℕ), 0 < hh → 0 < r → 0 < δ → 0 < m →
    Nat.card K = (Nat.card F) ^ hh →
    max (r + δ) (m + 1) ≤ Nat.card F →
    ∀ αs : Fin (r + δ - 1) → F, Function.Injective αs → (∀ j, αs j ≠ 0) →
    ∀ Γ : Fin hh → K,
      (∀ c : Fin hh → F, (∑ u, ι (c u) * Γ u) = 0 → ∀ u, c u = 0) →
      (∀ x : K, ∃ c : Fin hh → F, x = ∑ u, ι (c u) * Γ u) →
    ∀ γ : K, IsPrimitiveRoot γ (Nat.card K - 1) →
      codeMinDist ((constrMat ι hh δ m (r + δ - 1) Γ αs γ).mulVecLin.ker) =
        (hh / r + 1) * (δ - 1) + hh + 1

theorem refute_claim_2 : ¬ claim_2 := by
  intro hclaim
  have hαinj : Function.Injective (![1, 2] : Fin 2 → ZMod 3) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
    all_goals revert hab; decide
  have hαne : ∀ j : Fin 2, (![1, 2] : Fin 2 → ZMod 3) j ≠ 0 := by
    intro j
    fin_cases j <;> decide
  have hdist := hclaim (ZMod 3) (ZMod 3) (RingHom.id (ZMod 3)) 1 1 2 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp) (by rw [Nat.card_zmod]; norm_num)
    ![1, 2] hαinj hαne (fun _ => 1)
    (by
      intro c hc u
      have hu : u = 0 := Fin.eq_zero u
      subst hu
      simpa using hc)
    (by
      intro x
      refine ⟨fun _ => x, ?_⟩
      simp)
    (-1)
    (by
      rw [Nat.card_zmod]
      exact IsPrimitiveRoot.neg_one 3 (by norm_num))
  have hker : (constrMat (RingHom.id (ZMod 3)) 1 2 1 (1 + 2 - 1)
      (fun _ => (1 : ZMod 3)) ![1, 2] (-1)).mulVecLin.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hv0 : Matrix.mulVec (constrMat (RingHom.id (ZMod 3)) 1 2 1 (1 + 2 - 1)
        (fun _ => (1 : ZMod 3)) ![1, 2] (-1)) v = 0 := by
      simpa [Matrix.mulVecLin_apply] using hv
    have e1 : v (0, 0) + v (0, 1) = 0 := by
      have hh1 := congrFun hv0 (Sum.inl (0, 0))
      simp only [constrMat, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hh1
      rw [Fintype.sum_prod_type] at hh1
      simpa [Fin.sum_univ_two] using hh1
    have e2 : v (0, 0) + 2 * v (0, 1) = 0 := by
      have hh2 := congrFun hv0 (Sum.inr 0)
      simp only [constrMat, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hh2
      rw [Fintype.sum_prod_type] at hh2
      simpa [Fin.sum_univ_two, constrBeta, dNorm, frobPow] using hh2
    have hv01 : v (0, 1) = 0 := by linear_combination e2 - e1
    have hv00 : v (0, 0) = 0 := by linear_combination e1 - hv01
    ext col
    obtain ⟨c1, c2⟩ := col
    have hc1 : c1 = 0 := Fin.eq_zero c1
    subst hc1
    fin_cases c2
    · simpa using hv00
    · simpa using hv01
  have hd0 : codeMinDist ((constrMat (RingHom.id (ZMod 3)) 1 2 1 (1 + 2 - 1)
      (fun _ => (1 : ZMod 3)) ![1, 2] (-1)).mulVecLin.ker) = 0 := by
    rw [hker]
    simp [codeMinDist]
    decide
  rw [hd0] at hdist
  norm_num at hdist

/-- Vandermonde columns proof step. -/
def claim_3 : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (t s : ℕ), s ≤ t →
    ∀ α : Fin s → K, Function.Injective α → (∀ j, α j ≠ 0) →
    LinearIndependent K (fun j : Fin s => fun i : Fin t => (α j) ^ (i.val))

theorem prove_claim_3 : claim_3 := by
  intro K _ _ t s hst α hα _hne
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hzero : ∀ i : Fin s, (∑ jj : Fin s, g jj * (α jj) ^ (i.val)) = 0 := by
    intro i
    have hi := congrFun hg ⟨i.val, lt_of_lt_of_le i.isLt hst⟩
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
  have hz := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hα hzero
  have hj := congrFun hz j
  simpa using hj

/-- Existence of A proof step. -/
def claim_4 : Prop :=
  ∀ (K : Type) [Field K] (s u t : ℕ)
    (P1s : Matrix (Fin s) (Fin s) K) (P1b : Matrix (Fin s) (Fin t) K)
    (P2s : Matrix (Fin u) (Fin s) K) (P2b : Matrix (Fin u) (Fin t) K),
    P1s.det ≠ 0 →
    ∃ A : Matrix (Fin s) (Fin t) K, P1b = P1s * A ∧
      ∃ W : Matrix (Fin u) (Fin t) K, W = P2b - P2s * A

theorem prove_claim_4 : claim_4 := by
  intro K _ s u t P1s P1b P2s P2b hdet
  refine ⟨P1s⁻¹ * P1b, ?_, P2b - P2s * (P1s⁻¹ * P1b), rfl⟩
  have hu : IsUnit P1s.det := isUnit_iff_ne_zero.mpr hdet
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]

/-- Beta star formula proof step. -/
def claim_5 : Prop :=
  ∀ (K : Type) [CommRing K] (u s t : ℕ) (Γ : Fin u → K)
    (P2s : Matrix (Fin u) (Fin s) K) (P2b : Matrix (Fin u) (Fin t) K)
    (A : Matrix (Fin s) (Fin t) K),
    ∀ τ : Fin t, Matrix.vecMul Γ (P2b - P2s * A) τ =
      Matrix.vecMul Γ P2b τ - ∑ a : Fin s, A a τ * Matrix.vecMul Γ P2s a

theorem prove_claim_5 : claim_5 := by
  intro K _ u s t Γ P2s P2b A τ
  simp only [Matrix.vecMul, dotProduct, Matrix.sub_apply, Matrix.mul_apply]
  simp_rw [mul_sub, Finset.mul_sum]
  rw [Finset.sum_sub_distrib]
  refine congrArg (fun X => (∑ uu : Fin u, Γ uu * P2b uu τ) - X) ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro uu _
  ring

/-- Minimal erasure arithmetic proof step. -/
def claim_6 : Prop :=
  ∀ a h r d : ℕ, 0 < r → a * d + h + 1 ≤ a * (r + d) → h / r + 1 ≤ a

theorem prove_claim_6 : claim_6 := by
  intro a h r d hr hyp
  have h1 : h + 1 ≤ a * r := by
    have hexp : a * (r + d) = a * d + a * r := by ring
    omega
  by_contra hc
  have hle : a ≤ h / r := by omega
  have h2 : a * r ≤ (h / r) * r := Nat.mul_le_mul_right r hle
  have h3 : (h / r) * r ≤ h := Nat.div_mul_le_self h r
  omega

/-- Ceiling arithmetic proof step. -/
def claim_7 : Prop :=
  ∀ m r h k : ℕ, 0 < r → m * r ≤ k + h → m ≤ (k + r - 1) / r + h / r

theorem prove_claim_7 : claim_7 := by
  intro m r h k hr hyp
  by_contra hc
  have hc : (k + r - 1) / r + h / r < m := by omega
  have hge : (((k + r - 1) / r + h / r) + 1) * r ≤ m * r :=
    Nat.mul_le_mul_right r hc
  have hceil : k ≤ ((k + r - 1) / r) * r := by
    by_cases hk0 : k = 0
    · simp [hk0]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hlt : k - 1 < (((k - 1) / r) + 1) * r := by
        have hdm : (k - 1) = r * ((k - 1) / r) + (k - 1) % r :=
          (Nat.div_add_mod (k - 1) r).symm
        have hmod : (k - 1) % r < r := Nat.mod_lt _ hr
        have hexp : (((k - 1) / r) + 1) * r = r * ((k - 1) / r) + r := by ring
        omega
      have heq : (k + r - 1) / r = (k - 1) / r + 1 := by
        have hkk : k + r - 1 = (k - 1) + r * 1 := by omega
        rw [hkk]
        exact Nat.add_mul_div_left (k - 1) 1 hr
      rw [heq]
      omega
  have hlth : h < (h / r + 1) * r := by
    have hdm : h = r * (h / r) + h % r := (Nat.div_add_mod h r).symm
    have hmod : h % r < r := Nat.mod_lt _ hr
    have hexp : (h / r + 1) * r = r * (h / r) + r := by ring
    omega
  have hexp1 : (((k + r - 1) / r + h / r) + 1) * r =
      ((k + r - 1) / r) * r + (h / r) * r + r := by ring
  have hexp2 : (h / r + 1) * r = (h / r) * r + r := by ring
  omega

end Audit.A3497

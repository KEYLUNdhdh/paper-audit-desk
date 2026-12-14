import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562

open scoped Pointwise

/-! ### Common definitions for math/0501313v2 -/

def bernoulliMat (n : ℕ) (M : Matrix (Fin n) (Fin n) Bool) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if M i j then 1 else -1

noncomputable def singularityProb (n : ℕ) : ℝ :=
  ((Finset.univ.filter (fun M : Matrix (Fin n) (Fin n) Bool =>
    (bernoulliMat n M).det = 0)).card : ℝ) / (2 : ℝ) ^ (n * n)

def signVec {n p : ℕ} (b : Fin n → Bool) : Fin n → ZMod p :=
  fun i => if b i then 1 else -1

def pmCube (n p : ℕ) [NeZero p] : Finset (Fin n → ZMod p) :=
  Finset.univ.filter (fun x => ∀ i : Fin n, x i = 1 ∨ x i = -1)

def isNonTrivialHyperplane (n p : ℕ) [Fact p.Prime]
    (V : Submodule (ZMod p) (Fin n → ZMod p)) : Prop :=
  Module.finrank (ZMod p) V = n - 1 ∧
  Submodule.span (ZMod p) ({x : Fin n → ZMod p | x ∈ V ∧ x ∈ pmCube n p}) = V

open Classical in
noncomputable def combGrassmannian (n p k : ℕ) [Fact p.Prime] :
    Finset (Submodule (ZMod p) (Fin n → ZMod p)) :=
  letI : Finite (Submodule (ZMod p) (Fin n → ZMod p)) :=
    Finite.of_injective
      (SetLike.coe : Submodule (ZMod p) (Fin n → ZMod p) → Set (Fin n → ZMod p))
      SetLike.coe_injective
  (Set.toFinite {V : Submodule (ZMod p) (Fin n → ZMod p) |
    isNonTrivialHyperplane n p V ∧
    (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - 1 / (n : ℝ)) <
      (((pmCube n p).filter (· ∈ V)).card : ℝ) ∧
    (((pmCube n p).filter (· ∈ V)).card : ℝ) ≤
      (2 : ℝ) ^ ((k : ℝ) / (n : ℝ))}).toFinset

open Classical in
private lemma mem_combGrassmannian {n p k : ℕ} [Fact p.Prime]
    {V : Submodule (ZMod p) (Fin n → ZMod p)} :
    V ∈ combGrassmannian n p k ↔
      isNonTrivialHyperplane n p V ∧
      (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - 1 / (n : ℝ)) <
        (((pmCube n p).filter (· ∈ V)).card : ℝ) ∧
      (((pmCube n p).filter (· ∈ V)).card : ℝ) ≤
        (2 : ℝ) ^ ((k : ℝ) / (n : ℝ)) := by
  simp [combGrassmannian]

open Classical in
noncomputable def probXIn (n p : ℕ) (V : Submodule (ZMod p) (Fin n → ZMod p)) : ℝ :=
  ((Finset.univ.filter (fun b : Fin n → Bool => signVec b ∈ V)).card : ℝ) / (2 : ℝ) ^ n

open Classical in
noncomputable def probAV (n p : ℕ) [Fact p.Prime]
    (V : Submodule (ZMod p) (Fin n → ZMod p)) : ℝ :=
  ((Finset.univ.filter (fun X : Fin n → Fin n → Bool =>
    Submodule.span (ZMod p) (Set.range (fun i => (signVec (X i) : Fin n → ZMod p))) = V)).card : ℝ) /
    (2 : ℝ) ^ (n * n)

noncomputable def tritWeight (μ : ℝ) (t : Fin 3) : ℝ :=
  match t with
  | 0 => 1 - μ
  | 1 => μ / 2
  | 2 => μ / 2

def tritVal (p : ℕ) (t : Fin 3) : ZMod p :=
  match t with
  | 0 => 0
  | 1 => 1
  | 2 => -1

def tritVec {n p : ℕ} (y : Fin n → Fin 3) : Fin n → ZMod p :=
  fun i => tritVal p (y i)

noncomputable def tritVecWeight {n : ℕ} (μ : ℝ) (y : Fin n → Fin 3) : ℝ :=
  ∏ i : Fin n, tritWeight μ (y i)

open Classical in
noncomputable def probYIn (n p : ℕ) (μ : ℝ)
    (W : Submodule (ZMod p) (Fin n → ZMod p)) : ℝ :=
  ∑ y : Fin n → Fin 3, if tritVec y ∈ W then tritVecWeight μ y else 0

open Classical in
noncomputable def probBVm (n p : ℕ) [Fact p.Prime] (μ : ℝ) (m : ℕ)
    (V : Submodule (ZMod p) (Fin n → ZMod p)) : ℝ :=
  ∑ Y : Fin m → Fin n → Fin 3,
    if LinearIndependent (ZMod p) (fun j : Fin m => (tritVec (Y j) : Fin n → ZMod p)) ∧
       ∀ j : Fin m, tritVec (Y j) ∈ V
    then ∏ j : Fin m, tritVecWeight μ (Y j)
    else 0

def isUnexceptional (n p : ℕ) (μ ε₁ : ℝ)
    (V : Submodule (ZMod p) (Fin n → ZMod p)) : Prop :=
  probXIn n p V < ε₁ * probYIn n p μ V

def isExceptional (n p : ℕ) (μ ε₁ : ℝ)
    (V : Submodule (ZMod p) (Fin n → ZMod p)) : Prop :=
  ε₁ * probYIn n p μ V ≤ probXIn n p V

def iterSum {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) : ℕ → Finset G
  | 0 => {0}
  | k + 1 => iterSum A k + A

noncomputable def realChoose (x : ℝ) (m : ℕ) : ℝ :=
  (∏ i ∈ Finset.range m, (x - (i : ℝ))) / (Nat.factorial m : ℝ)

noncomputable def specF {n p : ℕ} (a : Fin n → ZMod p) (ξ : ZMod p) : ℝ :=
  ∏ j : Fin n, Real.sqrt (1 / 2 + 1 / 2 * Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)))

noncomputable def specG {n p : ℕ} (a : Fin n → ZMod p) (μ : ℝ) (ξ : ZMod p) : ℝ :=
  ∏ j : Fin n, ((1 - μ) + μ * Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)))

open Classical in
noncomputable def spectrum {n p : ℕ} [NeZero p] (a : Fin n → ZMod p) (ε₂ : ℝ) : Finset (ZMod p) :=
  Finset.univ.filter (fun ξ => ε₂ ≤ specF a ξ)

noncomputable def distInt (x : ℝ) : ℝ :=
  |x - (round x : ℝ)|

/-! ### Formalized Claims -/

/-- Theorem 1.2: Singularity probability of random Bernoulli matrices is at most (3/4 + o(1))^n. -/
def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → singularityProb n ≤ (3 / 4 + ε) ^ n

open Classical in
/-- Lemma 2.3 (Small combinatorial dimension estimate). -/
def claim_2 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (p : ℕ) [Fact p.Prime], (n : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ) →
  ∀ (α : ℝ), 0 < α → α < 1 →
    ∑ k ∈ (Finset.Icc n (n * n)).filter (fun (k : ℕ) => (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) ≤ α ^ n),
      ∑ V ∈ combGrassmannian n p k, probAV n p V ≤ (n : ℝ) * α ^ n

open Classical in
/-- Lemma 4.1 (Unexceptional space estimate). -/
def claim_3 : Prop :=
  ∀ (ε₀ : ℝ), 0 < ε₀ → ε₀ < 25 →
  ∀ (ε₁ : ℝ), 0 < ε₁ →
  ∀ (δ : ℝ), 0 < δ →
  ∃ (N : ℕ), ∀ (n : ℕ), N ≤ n →
  ∀ (p : ℕ) [Fact p.Prime], (n : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ) →
  ∀ (k : ℕ), n ≤ k → k ≤ n * n →
    (3 / 4 + 2 * ε₀) ^ n < (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) →
    (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) < 100 / Real.sqrt (n : ℝ) →
    ∑ V ∈ (combGrassmannian n p k).filter (isUnexceptional n p (1 / 4 - ε₀ / 100) ε₁),
      probAV n p V ≤ (2 : ℝ) ^ (δ * (n : ℝ)) * (2 : ℝ) ^ n * ε₁ ^ (ε₀ * (n : ℝ) / 100)

/-- Lemma 4.3 (Weighted Odlyzko lemma). -/
def claim_4 : Prop :=
  ∀ (n d : ℕ), d ≤ n →
  ∀ (p : ℕ) [Fact p.Prime], (n : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ) →
  ∀ (μ : ℝ), 0 < μ → μ < 1 / 4 →
  ∀ (W : Submodule (ZMod p) (Fin n → ZMod p)),
    Module.finrank (ZMod p) W = d →
    probYIn n p μ W ≤ (1 - μ) ^ (n - d)

/-- Lemma 4.4 (Lower bound on P(B_{V,m}) for unexceptional V). -/
def claim_5 : Prop :=
  ∀ (ε₀ : ℝ), 0 < ε₀ → ε₀ < 25 →
  ∀ (ε₁ : ℝ), 0 < ε₁ →
  ∀ (δ : ℝ), 0 < δ →
  ∃ (N : ℕ), ∀ (n : ℕ), N ≤ n →
  ∀ (p : ℕ) [Fact p.Prime], (n : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ) →
  ∀ (k : ℕ), n ≤ k → k ≤ n * n →
    (3 / 4 + 2 * ε₀) ^ n < (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) →
    (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) < 100 / Real.sqrt (n : ℝ) →
  ∀ (V : Submodule (ZMod p) (Fin n → ZMod p)),
    V ∈ combGrassmannian n p k →
    isUnexceptional n p (1 / 4 - ε₀ / 100) ε₁ V →
    probBVm n p (1 / 4 - ε₀ / 100) (Nat.floor (ε₀ * (n : ℝ) / 100 + 1 / 2)) V ≥
      (2 : ℝ) ^ (-(δ * (n : ℝ))) *
        ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁) ^
          (Nat.floor (ε₀ * (n : ℝ) / 100 + 1 / 2))

/-- Lemma 6.4 (Ruzsa sum set estimates). -/
def claim_6 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G) (C : ℝ),
    1 ≤ C → -A = A → ((iterSum A 4).card : ℝ) ≤ C * (A.card : ℝ) →
    ∀ (k : ℕ), 4 ≤ k →
      ((iterSum A k).card : ℝ) ≤ realChoose (C + (k : ℝ) - 3) (k - 2) * C * (A.card : ℝ)

/-- Lemma 7.1 (Comparison between f and g). -/
def claim_7 : Prop :=
  ∀ (n p : ℕ) [Fact p.Prime], (n : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ) →
  ∀ (a : Fin n → ZMod p) (μ : ℝ),
    0 < μ → μ < 1 / 4 →
    ∀ (ξ : ZMod p), specF a ξ ≤ (specG a μ ξ) ^ (1 / (4 * μ))

/-- Lemma 7.2 (Spectrum cardinality and iterated sumset bounds). -/
def claim_8 : Prop :=
  ∀ (ε₀ : ℝ), 0 < ε₀ → ε₀ < 25 →
  ∀ (ε₁ : ℝ), 0 < ε₁ →
  ∃ (ε₂_max : ℝ), 0 < ε₂_max ∧
  ∀ (ε₂ : ℝ), 0 < ε₂ → ε₂ < ε₂_max →
  ∃ (C : ℕ), 1 ≤ C ∧
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (p : ℕ) [Fact p.Prime], (n : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ) →
  ∀ (dnum : ℕ), n ≤ dnum → dnum ≤ n * n →
  ∀ (V : Submodule (ZMod p) (Fin n → ZMod p)) (a : Fin n → ZMod p),
    V ∈ combGrassmannian n p dnum →
    isExceptional n p (1 / 4 - ε₀ / 100) ε₁ V →
    (∀ x : Fin n → ZMod p, x ∈ V ↔ ∑ j : Fin n, x j * a j = 0) →
    ((C : ℝ)⁻¹ * (2 : ℝ) ^ (-((n : ℝ) - (dnum : ℝ) / (n : ℝ))) * (p : ℝ) ≤
        ((spectrum a ε₂).card : ℝ) ∧
     ((spectrum a ε₂).card : ℝ) ≤
        (C : ℝ) * (2 : ℝ) ^ (-((n : ℝ) - (dnum : ℝ) / (n : ℝ))) * (p : ℝ) ∧
     ∀ (k : ℕ), 4 ≤ k →
       ((iterSum (spectrum a ε₂) k).card : ℝ) ≤
         (Nat.choose (C + k - 3) (k - 2) : ℝ) * (C : ℝ) *
           (2 : ℝ) ^ (-((n : ℝ) - (dnum : ℝ) / (n : ℝ))) * (p : ℝ))

/-! ### Part 2: Proof of claim_7 (Lemma 7.1) -/

private lemma factor_f_le_g_rpow (θ μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1 / 4) :
    Real.sqrt (1 / 2 + 1 / 2 * Real.cos θ) ≤ ((1 - μ) + μ * Real.cos θ) ^ (1 / (4 * μ)) := by
  set x : ℝ := (1 - Real.cos θ) / 2
  have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hcos_ge : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hx0 : 0 ≤ x := by simp only [x]; linarith
  have hx1 : x ≤ 1 := by simp only [x]; linarith
  have h1mx : 1 / 2 + 1 / 2 * Real.cos θ = 1 - x := by simp only [x]; ring
  have h1m2 : (1 - μ) + μ * Real.cos θ = 1 - 2 * μ * x := by simp only [x]; ring
  rw [h1mx, h1m2]
  have h1mx_nn : 0 ≤ 1 - x := by linarith
  have hbernoulli : (1 - x) ^ (2 * μ) ≤ 1 - 2 * μ * x := by
    have hw := Real.geom_mean_le_arith_mean2_weighted
      (show 0 ≤ 2 * μ by linarith) (show 0 ≤ 1 - 2 * μ by linarith)
      h1mx_nn (show (0 : ℝ) ≤ 1 by norm_num) (by ring)
    simp only [Real.one_rpow, mul_one] at hw
    linarith
  have hpow : ((1 - x) ^ (2 * μ)) ^ (1 / (4 * μ)) ≤ (1 - 2 * μ * x) ^ (1 / (4 * μ)) :=
    Real.rpow_le_rpow (Real.rpow_nonneg h1mx_nn _) hbernoulli (by positivity)
  rw [← Real.rpow_mul h1mx_nn] at hpow
  have hexp : 2 * μ * (1 / (4 * μ)) = 1 / 2 := by
    field_simp
    ring
  rw [hexp, ← Real.sqrt_eq_rpow] at hpow
  exact hpow

private lemma prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem prove_claim_7 : claim_7 := by
  intro n p _ _ a μ hμ0 hμ1 ξ
  unfold specF specG
  have hg_nn : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ (1 - μ) + μ * Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)) := by
    intro j _
    have := Real.neg_one_le_cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ))
    nlinarith
  rw [prod_rpow_nonneg _ _ _ hg_nn]
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro j _
    exact Real.sqrt_nonneg _
  · intro j _
    exact factor_f_le_g_rpow _ μ hμ0 hμ1

/-! ### Part 3: Proof of claim_6 (Lemma 6.4 - Ruzsa sum set estimates) -/

private lemma iterSum_empty {G : Type*} [AddCommGroup G] [DecidableEq G] (k : ℕ) (hk : 1 ≤ k) :
    iterSum (∅ : Finset G) k = ∅ := by
  cases k with
  | zero => omega
  | succ k' => simp [iterSum]

private lemma iterSum_one {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    iterSum A 1 = A := by
  ext x
  simp [iterSum, Finset.mem_add]

private lemma iterSum_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (k l : ℕ) : iterSum A (k + l) = iterSum A k + iterSum A l := by
  induction l with
  | zero =>
    ext x
    simp [iterSum, Finset.mem_add]
  | succ l ih =>
    rw [← Nat.add_assoc, iterSum, ih, iterSum, add_assoc]

private lemma card_iterSum_le_choose {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X : Finset G) (l : ℕ) (hl : 1 ≤ l) :
    (iterSum X l).card ≤ Nat.choose (X.card + l - 1) l := by
  by_cases hX : X = ∅
  · subst hX
    rw [iterSum_empty l hl]
    simp
  · let f : Sym X l → G := fun s => (s.1.map Subtype.val).sum
    have hsub : iterSum X l ⊆ (Finset.univ : Finset (Sym X l)).image f := by
      clear hX
      induction l with
      | zero => omega
      | succ l ih =>
        intro z hz
        cases l with
        | zero =>
          rw [iterSum_one] at hz
          rw [Finset.mem_image]
          refine ⟨Sym.cons ⟨z, hz⟩ Sym.nil, Finset.mem_univ _, ?_⟩
          change ((⟨z, hz⟩ ::ₘ (0 : Multiset X)).map Subtype.val).sum = z
          simp
        | succ l' =>
          rw [iterSum] at hz
          rcases Finset.mem_add.mp hz with ⟨u, hu, v, hv, rfl⟩
          have hu' := ih (by omega) hu
          rw [Finset.mem_image] at hu'
          rcases hu' with ⟨s, _, rfl⟩
          rw [Finset.mem_image]
          refine ⟨Sym.cons ⟨v, hv⟩ s, Finset.mem_univ _, ?_⟩
          change ((⟨v, hv⟩ ::ₘ s.1).map Subtype.val).sum = (s.1.map Subtype.val).sum + v
          simp [add_comm]
    calc
      (iterSum X l).card ≤ ((Finset.univ : Finset (Sym X l)).image f).card :=
        Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Sym X l)).card := Finset.card_image_le
      _ = Fintype.card (Sym X l) := Finset.card_univ
      _ = Nat.multichoose (Fintype.card X) l := by rw [Sym.card_sym_eq_multichoose]
      _ = Nat.choose (X.card + l - 1) l := by
        rw [Fintype.card_coe, Nat.multichoose_eq]

private lemma realChoose_nat_eq (n m : ℕ) :
    realChoose (n : ℝ) m = (Nat.choose n m : ℝ) := by
  unfold realChoose
  have hdesc : ∏ i ∈ Finset.range m, ((n : ℝ) - (i : ℝ)) = (Nat.descFactorial n m : ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
      by_cases h : m ≤ n
      · push_cast [Nat.cast_sub h]
        ring
      · push Not at h
        have h0 : Nat.descFactorial n m = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr h
        rw [h0]
        simp
  rw [hdesc, Nat.choose_eq_descFactorial_div_factorial]
  have hdvd : Nat.factorial m ∣ Nat.descFactorial n m := Nat.factorial_dvd_descFactorial n m
  rw [Nat.cast_div hdvd (by positivity)]

private lemma realChoose_mono {x y : ℝ} {m : ℕ} (hxy : x ≤ y)
    (hx : (m : ℝ) - 1 ≤ x) : realChoose x m ≤ realChoose y m := by
  unfold realChoose
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro i hi
    have hi' : (i : ℝ) ≤ (m : ℝ) - 1 := by
      have : i + 1 ≤ m := Finset.mem_range.mp hi
      have : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast this
      linarith
    linarith
  · intro i _
    linarith

theorem prove_claim_6 : claim_6 := by
  classical
  intro G _ _ A C hC hsym h4A k hk
  by_cases hA : A = ∅
  · subst hA
    rw [iterSum_empty k (by omega)]
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
    exact le_refl 0
  · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
    have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
    let validSets : Finset (Finset G) :=
      (iterSum A 3).powerset.filter (fun X =>
        (X : Set G).PairwiseDisjoint (fun x => x +ᵥ A))
    have hne_valid : validSets.Nonempty := by
      refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, ?_⟩⟩
      simp
    rcases Finset.exists_max_image validSets Finset.card hne_valid with ⟨X, hXmem, hXmax⟩
    have hXsub : X ⊆ iterSum A 3 := Finset.mem_powerset.mp (Finset.mem_filter.mp hXmem).1
    have hXdisj : (X : Set G).PairwiseDisjoint (fun x => x +ᵥ A) :=
      (Finset.mem_filter.mp hXmem).2
    have hbiU_sub : X.biUnion (fun x => x +ᵥ A) ⊆ iterSum A 4 := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨x, hx, hzx⟩
      rcases Finset.mem_vadd_finset.mp hzx with ⟨a, ha, rfl⟩
      have hx3 : x ∈ iterSum A 3 := hXsub hx
      rw [iterSum]
      exact Finset.mem_add.mpr ⟨x, hx3, a, ha, rfl⟩
    have hXcard_mul : (X.card : ℝ) * (A.card : ℝ) ≤ C * (A.card : ℝ) := by
      have h1 : X.card * A.card = (X.biUnion (fun x => x +ᵥ A)).card := by
        rw [Finset.card_biUnion hXdisj]
        simp [Finset.card_vadd_finset]
      have h2 : (X.biUnion (fun x => x +ᵥ A)).card ≤ (iterSum A 4).card :=
        Finset.card_le_card hbiU_sub
      have h12 : (X.card : ℝ) * (A.card : ℝ) ≤ ((iterSum A 4).card : ℝ) := by
        exact_mod_cast (h1.trans_le h2)
      exact h12.trans h4A
    have hXleC : (X.card : ℝ) ≤ C := le_of_mul_le_mul_right hXcard_mul hApos
    have hcover : iterSum A 3 ⊆ iterSum A 2 + X := by
      intro ξ hξ
      have hex : ∃ η ∈ X, ¬ Disjoint (η +ᵥ A) (ξ +ᵥ A) := by
        by_contra hnone
        push Not at hnone
        by_cases hξX : ξ ∈ X
        · have hdisj_self := hnone ξ hξX
          rcases hAne with ⟨a0, ha0⟩
          have hmem : ξ +ᵥ a0 ∈ ξ +ᵥ A := Finset.vadd_mem_vadd_finset ha0
          exact Finset.disjoint_left.mp hdisj_self hmem hmem
        · have hX'mem : insert ξ X ∈ validSets := by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hξ hXsub), ?_⟩
            rw [Finset.coe_insert]
            refine hXdisj.insert fun η hη _ => ?_
            exact (hnone η hη).symm
          have hle := hXmax (insert ξ X) hX'mem
          rw [Finset.card_insert_of_notMem hξX] at hle
          omega
      rcases hex with ⟨η, hη, hndisj⟩
      rcases Finset.not_disjoint_iff.mp hndisj with ⟨z, hz1, hz2⟩
      rcases Finset.mem_vadd_finset.mp hz1 with ⟨a1, ha1, rfl⟩
      rcases Finset.mem_vadd_finset.mp hz2 with ⟨a2, ha2, heq⟩
      have hneg_a2 : -a2 ∈ A := by
        rw [← hsym]
        exact Finset.mem_neg.mpr ⟨a2, ha2, rfl⟩
      have h2A : a1 + (-a2) ∈ iterSum A 2 := by
        rw [iterSum, iterSum_one]
        exact Finset.mem_add.mpr ⟨a1, ha1, -a2, hneg_a2, rfl⟩
      refine Finset.mem_add.mpr ⟨a1 + (-a2), h2A, η, hη, ?_⟩
      change (a1 + -a2) + η = ξ
      have heq' : ξ + a2 = η + a1 := by simpa [vadd_eq_add, add_comm] using heq
      have hsub := congrArg (fun t => t - a2) heq'
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hsub.symm
    have hiter : ∀ m : ℕ, 2 ≤ m → iterSum A m ⊆ iterSum A 2 + iterSum X (m - 2) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm2 : m = 1
        · subst hm2
          intro z hz
          exact Finset.mem_add.mpr ⟨z, hz, 0, by simp [iterSum], add_zero z⟩
        · have hmge2 : 2 ≤ m := by omega
          have hsub1 := ih hmge2
          have hstep1 : iterSum A (m + 1) ⊆ (iterSum A 2 + iterSum X (m - 2)) + A := by
            rw [iterSum]
            exact Finset.add_subset_add_right hsub1
          have hstep2 : (iterSum A 2 + iterSum X (m - 2)) + A = iterSum A 3 + iterSum X (m - 2) := by
            change (iterSum A 2 + iterSum X (m - 2)) + A = (iterSum A 2 + A) + iterSum X (m - 2)
            rw [add_right_comm]
          have hstep3 : iterSum A 3 + iterSum X (m - 2) ⊆ (iterSum A 2 + X) + iterSum X (m - 2) :=
            Finset.add_subset_add_right hcover
          have hstep4 : (iterSum A 2 + X) + iterSum X (m - 2) =
              iterSum A 2 + iterSum X (m + 1 - 2) := by
            have hidx : m + 1 - 2 = (m - 2) + 1 := by omega
            rw [hidx, show iterSum X ((m - 2) + 1) = iterSum X (m - 2) + X from rfl,
              add_assoc, add_comm X (iterSum X (m - 2))]
          exact hstep1.trans (hstep2.le.trans (hstep3.trans hstep4.le))
    have hksub := hiter k (by omega)
    have h2Ale4A : (iterSum A 2).card ≤ (iterSum A 4).card := by
      rcases hAne with ⟨a0, ha0⟩
      have hsub24 : (a0 + a0) +ᵥ iterSum A 2 ⊆ iterSum A 4 := by
        intro z hz
        rcases Finset.mem_vadd_finset.mp hz with ⟨u, hu, rfl⟩
        have h2a0 : a0 + a0 ∈ iterSum A 2 := by
          rw [iterSum, iterSum_one]
          exact Finset.mem_add.mpr ⟨a0, ha0, a0, ha0, rfl⟩
        have h4 : iterSum A 4 = iterSum A 2 + iterSum A 2 := iterSum_add A 2 2
        rw [h4]
        exact Finset.mem_add.mpr ⟨a0 + a0, h2a0, u, hu, rfl⟩
      calc
        (iterSum A 2).card = ((a0 + a0) +ᵥ iterSum A 2).card := (Finset.card_vadd_finset _ _).symm
        _ ≤ (iterSum A 4).card := Finset.card_le_card hsub24
    have h2AleCA : ((iterSum A 2).card : ℝ) ≤ C * (A.card : ℝ) :=
      (Nat.cast_le.mpr h2Ale4A).trans h4A
    have hcard_k : ((iterSum A k).card : ℝ) ≤
        ((iterSum A 2).card : ℝ) * ((iterSum X (k - 2)).card : ℝ) := by
      have hle1 : (iterSum A k).card ≤ (iterSum A 2 + iterSum X (k - 2)).card :=
        Finset.card_le_card hksub
      have hle2 : (iterSum A 2 + iterSum X (k - 2)).card ≤
          (iterSum A 2).card * (iterSum X (k - 2)).card := Finset.card_add_le
      exact_mod_cast hle1.trans hle2
    have hXchoose : ((iterSum X (k - 2)).card : ℝ) ≤ realChoose (C + (k : ℝ) - 3) (k - 2) := by
      have hc1 : (iterSum X (k - 2)).card ≤ Nat.choose (X.card + (k - 2) - 1) (k - 2) :=
        card_iterSum_le_choose X (k - 2) (by omega)
      have hc1r : ((iterSum X (k - 2)).card : ℝ) ≤
          realChoose ((X.card + (k - 2) - 1 : ℕ) : ℝ) (k - 2) := by
        rw [realChoose_nat_eq]
        exact_mod_cast hc1
      refine hc1r.trans (realChoose_mono ?_ ?_)
      · have hcast : ((X.card + (k - 2) - 1 : ℕ) : ℝ) = (X.card : ℝ) + (k : ℝ) - 3 := by
          have hk2 : 2 ≤ k := by omega
          have hge1 : 1 ≤ X.card + (k - 2) := by omega
          rw [Nat.cast_sub hge1, Nat.cast_add, Nat.cast_sub hk2]
          push_cast
          ring
        rw [hcast]
        linarith
      · have hcast : ((X.card + (k - 2) - 1 : ℕ) : ℝ) = (X.card : ℝ) + ((k - 2 : ℕ) : ℝ) - 1 := by
          have hge1 : 1 ≤ X.card + (k - 2) := by omega
          rw [Nat.cast_sub hge1, Nat.cast_add]
          push_cast
          ring
        rw [hcast]
        have : (0 : ℝ) ≤ (X.card : ℝ) := Nat.cast_nonneg _
        linarith
    calc
      ((iterSum A k).card : ℝ) ≤ ((iterSum A 2).card : ℝ) * ((iterSum X (k - 2)).card : ℝ) :=
        hcard_k
      _ ≤ (C * (A.card : ℝ)) * realChoose (C + (k : ℝ) - 3) (k - 2) :=
        mul_le_mul h2AleCA hXchoose (Nat.cast_nonneg _) (by positivity)
      _ = realChoose (C + (k : ℝ) - 3) (k - 2) * C * (A.card : ℝ) := by ring

/-! ### Part 4: Proof of claim_4 (Lemma 4.3 - Weighted Odlyzko lemma) -/

private lemma tritWeight_nonneg {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 4) (t : Fin 3) :
    0 ≤ tritWeight μ t := by
  fin_cases t <;> simp only [tritWeight] <;> linarith

private lemma tritVecWeight_nonneg {n : ℕ} {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 4)
    (y : Fin n → Fin 3) : 0 ≤ tritVecWeight μ y :=
  Finset.prod_nonneg fun i _ => tritWeight_nonneg hμ0 hμ1 (y i)

private lemma sum_tritWeight (μ : ℝ) : ∑ t : Fin 3, tritWeight μ t = 1 := by
  rw [Fin.sum_univ_three]
  simp only [tritWeight]
  ring

private lemma sum_tritVecWeight (n : ℕ) (μ : ℝ) : ∑ y : Fin n → Fin 3, tritVecWeight μ y = 1 := by
  unfold tritVecWeight
  rw [← Fintype.prod_sum]
  simp [sum_tritWeight]

private lemma sum_tritWeight_eq_val_le_prime {p : ℕ} [Fact p.Prime] {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1 / 4) (c : ZMod p) :
    (∑ t : Fin 3, if tritVal p t = c then tritWeight μ t else 0) ≤ 1 - μ := by
  rw [Fin.sum_univ_three]
  change (if (0 : ZMod p) = c then 1 - μ else 0) +
    (if (1 : ZMod p) = c then μ / 2 else 0) +
    (if (-1 : ZMod p) = c then μ / 2 else 0) ≤ 1 - μ
  have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hm10 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  by_cases h0 : (0 : ZMod p) = c
  · subst h0
    simp [h10, hm10]
  · rw [if_neg h0, zero_add]
    have hA : (if (1 : ZMod p) = c then μ / 2 else 0) ≤ μ / 2 := by split_ifs <;> linarith
    have hB : (if (-1 : ZMod p) = c then μ / 2 else 0) ≤ μ / 2 := by split_ifs <;> linarith
    linarith

private lemma exists_coord_basis {n p d : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p))
    (hd : Module.finrank (ZMod p) W = d) :
    ∃ S : Finset (Fin n), S.card = d ∧
      ∀ w₁ ∈ W, ∀ w₂ ∈ W, (∀ i ∈ S, w₁ i = w₂ i) → w₁ = w₂ := by
  classical
  let φ : Fin n → Module.Dual (ZMod p) W := fun i => (LinearMap.proj i).comp W.subtype
  have hspan_top : Submodule.span (ZMod p) (Set.range φ) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    obtain ⟨g, hg⟩ := W.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr W.injective_subtype)
    let F : Module.Dual (ZMod p) (Fin n → ZMod p) := f.comp g
    have hF : f = ∑ i : Fin n, F (Pi.single i 1) • φ i := by
      ext ⟨w, hw⟩
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, φ,
        LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.proj_apply, F]
      have hwg : g w = ⟨w, hw⟩ := by
        have := congrArg (fun T => T ⟨w, hw⟩) hg
        simpa using this
      calc
        f ⟨w, hw⟩ = f (g w) := by rw [hwg]
        _ = f (g (∑ i : Fin n, w i • Pi.single i (1 : ZMod p))) := by
          congr 2; ext j; simp [Finset.sum_apply, Pi.single_apply]
        _ = ∑ i : Fin n, w i * f (g (Pi.single i 1)) := by
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, map_smul, smul_eq_mul]
        _ = ∑ i : Fin n, f (g (Pi.single i 1)) * w i := by
          refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hF]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨I, hIsub, hIspan, hIli⟩ := exists_linearIndependent (ZMod p) (Set.range φ)
  have hIspan_top : Submodule.span (ZMod p) I = ⊤ := by
    rw [hIspan, hspan_top]
  let b : Module.Basis I (ZMod p) (Module.Dual (ZMod p) W) :=
    Module.Basis.mk hIli (by rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hIspan_top])
  haveI : Finite (Module.Dual (ZMod p) W) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  haveI : Fintype I := Fintype.ofFinite I
  have hIcard : Fintype.card I = d := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Subspace.dual_finrank_eq, hd] at h1
    exact h1.symm
  choose idx hidx using fun x : I => hIsub x.2
  have hidx_inj : Function.Injective idx := by
    intro x y hxy
    apply Subtype.ext
    rw [← hidx x, ← hidx y, hxy]
  let S : Finset (Fin n) := Finset.univ.image idx
  have hScard : S.card = d := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, hIcard]
  refine ⟨S, hScard, fun w₁ hw₁ w₂ hw₂ heq => ?_⟩
  have hI_sub_phiS : I ⊆ φ '' (S : Set (Fin n)) := by
    intro f hf
    refine ⟨idx ⟨f, hf⟩, ?_, hidx ⟨f, hf⟩⟩
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem idx (Finset.mem_univ _))
  have hspan_phiS : Submodule.span (ZMod p) (φ '' (S : Set (Fin n))) = ⊤ := by
    rw [eq_top_iff, ← hIspan_top]
    exact Submodule.span_mono hI_sub_phiS
  let v : W := ⟨w₁ - w₂, W.sub_mem hw₁ hw₂⟩
  have hkill : ∀ f ∈ Submodule.span (ZMod p) (φ '' (S : Set (Fin n))), f v = 0 := by
    intro f hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨i, hi, rfl⟩
      simp only [φ, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.proj_apply, v,
        Pi.sub_apply]
      exact sub_eq_zero.mpr (heq i (Finset.mem_coe.mp hi))
    · simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro c x _ hx; simp [hx]
  ext j
  have hmem : φ j ∈ Submodule.span (ZMod p) (φ '' (S : Set (Fin n))) := by
    rw [hspan_phiS]; trivial
  have hvj := hkill (φ j) hmem
  simp only [φ, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.proj_apply, v,
    Pi.sub_apply] at hvj
  exact sub_eq_zero.mp hvj

theorem prove_claim_4 : claim_4 := by
  intro n d hdn p _ _ μ hμ0 hμ1 W hd
  classical
  obtain ⟨S, hScard, hSuniq⟩ := exists_coord_basis W hd
  let e := Equiv.piEquivPiSubtypeProd (fun i : Fin n => i ∈ S) (fun _ => Fin 3)
  have hprob_eq : probYIn n p μ W =
      ∑ y₁ : {i : Fin n // i ∈ S} → Fin 3,
        (∏ i : {i : Fin n // i ∈ S}, tritWeight μ (y₁ i)) *
        ∑ y₂ : {i : Fin n // i ∉ S} → Fin 3,
          if tritVec (e.symm (y₁, y₂)) ∈ W
          then ∏ j : {i : Fin n // i ∉ S}, tritWeight μ (y₂ j)
          else 0 := by
    unfold probYIn
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    have hprod : tritVecWeight μ (e.symm (y₁, y₂)) =
        (∏ i : {i : Fin n // i ∈ S}, tritWeight μ (y₁ i)) *
        (∏ j : {i : Fin n // i ∉ S}, tritWeight μ (y₂ j)) := by
      unfold tritVecWeight
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin n => i ∈ S)]
      congr 1
      · convert Fintype.prod_congr
            (fun i : {i : Fin n // i ∈ S} => tritWeight μ (e.symm (y₁, y₂) i.1))
            (fun i : {i : Fin n // i ∈ S} => tritWeight μ (y₁ i)) fun i => by
          simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, i.2]
      · convert Fintype.prod_congr
            (fun j : {i : Fin n // i ∉ S} => tritWeight μ (e.symm (y₁, y₂) j.1))
            (fun j : {i : Fin n // i ∉ S} => tritWeight μ (y₂ j)) fun j => by
          simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, j.2]
    split_ifs <;> simp [hprod]
  rw [hprob_eq]
  have hcard_compl : Fintype.card {i : Fin n // i ∉ S} = n - d := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hScard]
  have hinner : ∀ y₁ : {i : Fin n // i ∈ S} → Fin 3,
      (∑ y₂ : {i : Fin n // i ∉ S} → Fin 3,
        if tritVec (e.symm (y₁, y₂)) ∈ W
        then ∏ j : {i : Fin n // i ∉ S}, tritWeight μ (y₂ j)
        else 0) ≤ (1 - μ) ^ (n - d) := by
    intro y₁
    by_cases hex : ∃ w ∈ W, ∀ i : {i : Fin n // i ∈ S}, w i.1 = tritVal p (y₁ i)
    · rcases hex with ⟨w, hw, hwS⟩
      have hiff : ∀ y₂ : {i : Fin n // i ∉ S} → Fin 3,
          tritVec (e.symm (y₁, y₂)) ∈ W ↔
          ∀ j : {i : Fin n // i ∉ S}, tritVal p (y₂ j) = w j.1 := by
        intro y₂
        constructor
        · intro hmem j
          have heqS : ∀ i ∈ S, tritVec (e.symm (y₁, y₂)) i = w i := by
            intro i hi
            have hi' : e.symm (y₁, y₂) i = y₁ ⟨i, hi⟩ := by
              simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, hi]
            simp only [tritVec, hi', hwS ⟨i, hi⟩]
          have hvec := hSuniq _ hmem _ hw heqS
          have hj' : e.symm (y₁, y₂) j.1 = y₂ j := by
            simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, j.2]
          have := congrFun hvec j.1
          simpa [tritVec, hj'] using this
        · intro hmatch
          have hvec : tritVec (e.symm (y₁, y₂)) = w := by
            ext k
            by_cases hk : k ∈ S
            · have hk' : e.symm (y₁, y₂) k = y₁ ⟨k, hk⟩ := by
                simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, hk]
              simp only [tritVec, hk', hwS ⟨k, hk⟩]
            · have hk' : e.symm (y₁, y₂) k = y₂ ⟨k, hk⟩ := by
                simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, hk]
              simp only [tritVec, hk', hmatch ⟨k, hk⟩]
          rw [hvec]
          exact hw
      have hrew : (∑ y₂ : {i : Fin n // i ∉ S} → Fin 3,
          if tritVec (e.symm (y₁, y₂)) ∈ W
          then ∏ j : {i : Fin n // i ∉ S}, tritWeight μ (y₂ j)
          else 0) =
          ∏ j : {i : Fin n // i ∉ S},
            ∑ t : Fin 3, if tritVal p t = w j.1 then tritWeight μ t else 0 := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun y₂ _ => ?_
        by_cases hall : ∀ j : {i : Fin n // i ∉ S}, tritVal p (y₂ j) = w j.1
        · rw [if_pos ((hiff y₂).mpr hall)]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [if_pos (hall j)]
        · rw [if_neg (fun h => hall ((hiff y₂).mp h))]
          push Not at hall
          rcases hall with ⟨j₀, hj₀⟩
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ j₀) (if_neg hj₀)
      rw [hrew]
      calc
        (∏ j : {i : Fin n // i ∉ S},
            ∑ t : Fin 3, if tritVal p t = w j.1 then tritWeight μ t else 0)
          ≤ ∏ _j : {i : Fin n // i ∉ S}, (1 - μ) := by
          refine Finset.prod_le_prod₀ ?_ ?_
          · intro j _
            exact Finset.sum_nonneg fun t _ => by
              split_ifs
              · exact tritWeight_nonneg hμ0 hμ1 t
              · exact le_refl 0
          · intro j _
            exact sum_tritWeight_eq_val_le_prime hμ0 hμ1 (w j.1)
        _ = (1 - μ) ^ (n - d) := by
          rw [Finset.prod_const, Finset.card_univ, hcard_compl]
    · have hzero : ∀ y₂ : {i : Fin n // i ∉ S} → Fin 3, tritVec (e.symm (y₁, y₂)) ∉ W := by
        intro y₂ hmem
        apply hex
        refine ⟨tritVec (e.symm (y₁, y₂)), hmem, fun i => ?_⟩
        have hi' : e.symm (y₁, y₂) i.1 = y₁ i := by
          simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, i.2]
        simp [tritVec, hi']
      have hsum0 : (∑ y₂ : {i : Fin n // i ∉ S} → Fin 3,
          if tritVec (e.symm (y₁, y₂)) ∈ W
          then ∏ j : {i : Fin n // i ∉ S}, tritWeight μ (y₂ j)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun y₂ _ => ?_
        simp [hzero y₂]
      rw [hsum0]
      exact pow_nonneg (by linarith) _
  calc
    (∑ y₁ : {i : Fin n // i ∈ S} → Fin 3,
      (∏ i : {i : Fin n // i ∈ S}, tritWeight μ (y₁ i)) *
      ∑ y₂ : {i : Fin n // i ∉ S} → Fin 3,
        if tritVec (e.symm (y₁, y₂)) ∈ W
        then ∏ j : {i : Fin n // i ∉ S}, tritWeight μ (y₂ j)
        else 0)
      ≤ ∑ y₁ : {i : Fin n // i ∈ S} → Fin 3,
        (∏ i : {i : Fin n // i ∈ S}, tritWeight μ (y₁ i)) * (1 - μ) ^ (n - d) := by
      refine Finset.sum_le_sum fun y₁ _ => ?_
      exact mul_le_mul_of_nonneg_left (hinner y₁)
        (Finset.prod_nonneg fun i _ => tritWeight_nonneg hμ0 hμ1 (y₁ i))
    _ = (∑ y₁ : {i : Fin n // i ∈ S} → Fin 3,
        ∏ i : {i : Fin n // i ∈ S}, tritWeight μ (y₁ i)) * (1 - μ) ^ (n - d) := by
      rw [← Finset.sum_mul]
    _ = (1 - μ) ^ (n - d) := by
      rw [← Fintype.prod_sum]
      simp [sum_tritWeight]

/-! ### Part 5: Proof of claim_2 (Lemma 2.3 - Small combinatorial dimension estimate) -/

private lemma two_lt_p_of_combGrassmannian {n p k : ℕ} [Fact p.Prime]
    (hn : 1 ≤ n) (hp : (n : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ))
    {V : Submodule (ZMod p) (Fin n → ZMod p)} (hV : V ∈ combGrassmannian n p k) :
    2 ≤ n ∧ 2 < p := by
  classical
  have hV' := mem_combGrassmannian.mp hV
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    have hfr : Module.finrank (ZMod p) V = 0 := by simpa using hV'.1.1
    have hVbot : V = ⊥ := Submodule.finrank_eq_zero.mp hfr
    have hfilt : (pmCube 1 p).filter (· ∈ V) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx hmem
      rw [hVbot, Submodule.mem_bot] at hmem
      have hx0 : x 0 = 0 := congrFun hmem 0
      have hcube : x 0 = 1 ∨ x 0 = -1 := (Finset.mem_filter.mp hx).2 0
      rcases hcube with h1 | h1
      · exact one_ne_zero (h1.symm.trans hx0)
      · exact (neg_ne_zero.mpr one_ne_zero) (h1.symm.trans hx0)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((k : ℝ) / (1 : ℝ) - 1 / (1 : ℝ)) := by positivity
    have hlt0 := hV'.2.1
    rw [hfilt, Finset.card_empty, Nat.cast_zero] at hlt0
    linarith
  have hp2 : 2 < p := by
    have hge2 : (2 : ℝ) ≤ (n : ℝ) ^ ((n : ℝ) / 2) := by
      have h1 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have h2 : (1 : ℝ) ≤ (n : ℝ) / 2 := by linarith
      calc
        (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (n : ℝ) ^ (1 : ℝ) := by simpa using h1
        _ ≤ (n : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) h2
    have hltp : (2 : ℝ) < (p : ℝ) := lt_of_le_of_lt hge2 hp
    exact_mod_cast hltp
  exact ⟨hn2, hp2⟩

private lemma one_ne_neg_one_zmod {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    (1 : ZMod p) ≠ -1 := by
  intro h
  have h2 : (2 : ZMod p) = 0 := by
    have := congrArg (· + (1 : ZMod p)) h
    simpa [one_add_one_eq_two] using this
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma signVec_injective {n p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    Function.Injective (signVec (n := n) (p := p)) := by
  intro b₁ b₂ h
  ext i
  have hi := congrFun h i
  simp only [signVec] at hi
  have hne := one_ne_neg_one_zmod hp2
  cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp [hb1, hb2] at hi ⊢
  · exact absurd hi.symm hne
  · exact absurd hi hne

open Classical in
private lemma probXIn_eq_card_cube_div {n p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (V : Submodule (ZMod p) (Fin n → ZMod p)) :
    probXIn n p V = (((pmCube n p).filter (· ∈ V)).card : ℝ) / (2 : ℝ) ^ n := by
  unfold probXIn
  congr 1
  congr 1
  symm
  have himg : ((Finset.univ : Finset (Fin n → Bool)).filter (fun b => signVec b ∈ V)).image
      (signVec (n := n) (p := p)) = (pmCube n p).filter (· ∈ V) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, pmCube]
    constructor
    · rintro ⟨b, hbV, rfl⟩
      exact ⟨fun i => by cases h : b i <;> simp [signVec, h], hbV⟩
    · rintro ⟨hcube, hxV⟩
      have hseq : signVec (p := p) (fun i => decide (x i = 1)) = x := by
        ext i
        rcases hcube i with h1 | h1
        · simp [signVec, h1]
        · simp [signVec, h1, (one_ne_neg_one_zmod hp2).symm]
      refine ⟨fun i => decide (x i = 1), ?_, hseq⟩
      rwa [hseq]
  rw [← himg, Finset.card_image_of_injective _ (signVec_injective hp2)]

private lemma exists_omit_span {n p : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    (V : Submodule (ZMod p) (Fin n → ZMod p)) (hdim : Module.finrank (ZMod p) V = n - 1)
    (X : Fin n → Fin n → ZMod p) (hspan : Submodule.span (ZMod p) (Set.range X) = V) :
    ∃ i : Fin n, Submodule.span (ZMod p) (Set.range (fun j : {j : Fin n // j ≠ i} => X j.1)) = V := by
  classical
  have hmem : ∀ j : Fin n, X j ∈ V := fun j => by
    rw [← hspan]
    exact Submodule.subset_span ⟨j, rfl⟩
  let Xv : Fin n → V := fun j => ⟨X j, hmem j⟩
  have hspanV : Submodule.span (ZMod p) (Set.range Xv) = ⊤ := by
    apply Submodule.map_injective_of_injective V.injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    convert hspan using 2
    ext x
    simp [Xv]
  obtain ⟨I, hIsub, hIspan, hIli⟩ := exists_linearIndependent (ZMod p) (Set.range Xv)
  have hIspan_top : Submodule.span (ZMod p) I = ⊤ := by rw [hIspan, hspanV]
  let b : Module.Basis I (ZMod p) V :=
    Module.Basis.mk hIli (by rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hIspan_top])
  have hIcard : Fintype.card I = n - 1 := by
    have h1 := Module.finrank_eq_card_basis b
    rw [hdim] at h1
    exact h1.symm
  choose idx hidx using fun x : I => hIsub x.2
  have hidx_inj : Function.Injective idx := by
    intro x y hxy
    apply Subtype.ext
    rw [← hidx x, ← hidx y, hxy]
  let S : Finset (Fin n) := Finset.univ.image idx
  have hScard : S.card = n - 1 := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, hIcard]
  have hSlt : S.card < (Finset.univ : Finset (Fin n)).card := by
    rw [hScard, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨i, _, hiS⟩ := Finset.exists_mem_notMem_of_card_lt_card hSlt
  refine ⟨i, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hmem j.1
  · intro x hx
    have hx' : (⟨x, hx⟩ : V) ∈ Submodule.span (ZMod p) I := by rw [hIspan_top]; trivial
    have hmap : x ∈ Submodule.map V.subtype (Submodule.span (ZMod p) I) := ⟨⟨x, hx⟩, hx', rfl⟩
    rw [Submodule.map_span] at hmap
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨u, huI, rfl⟩
    have hidx_mem : idx ⟨u, huI⟩ ∈ S := Finset.mem_image_of_mem idx (Finset.mem_univ _)
    have hne : idx ⟨u, huI⟩ ≠ i := fun heq => hiS (heq ▸ hidx_mem)
    refine ⟨⟨idx ⟨u, huI⟩, hne⟩, ?_⟩
    have := congrArg Subtype.val (hidx ⟨u, huI⟩)
    simpa [Xv] using this

open Classical in
private noncomputable def probOmitSpan (n p : ℕ) [Fact p.Prime] (i : Fin n)
    (V : Submodule (ZMod p) (Fin n → ZMod p)) : ℝ :=
  ((Finset.univ.filter (fun X' : {j : Fin n // j ≠ i} → Fin n → Bool =>
    Submodule.span (ZMod p) (Set.range (fun j => (signVec (X' j) : Fin n → ZMod p))) = V)).card : ℝ) /
    (2 : ℝ) ^ (n * (n - 1))

private lemma probAV_le_sum_omit {n p : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    (V : Submodule (ZMod p) (Fin n → ZMod p)) (hdim : Module.finrank (ZMod p) V = n - 1) :
    probAV n p V ≤ (∑ i : Fin n, probOmitSpan n p i V) * probXIn n p V := by
  classical
  unfold probAV probOmitSpan probXIn
  rw [Finset.sum_mul]
  have hpow : (2 : ℝ) ^ (n * n) = (2 : ℝ) ^ (n * (n - 1)) * (2 : ℝ) ^ n := by
    rw [← pow_add]
    congr 1
    have : n * (n - 1) + n = n * ((n - 1) + 1) := by ring
    rw [this, Nat.sub_add_cancel hn]
  have hsub : Finset.univ.filter (fun X : Fin n → Fin n → Bool =>
      Submodule.span (ZMod p) (Set.range (fun j => (signVec (X j) : Fin n → ZMod p))) = V) ⊆
      Finset.univ.biUnion (fun i : Fin n => Finset.univ.filter (fun X : Fin n → Fin n → Bool =>
        Submodule.span (ZMod p) (Set.range (fun j : {j : Fin n // j ≠ i} =>
          (signVec (X j.1) : Fin n → ZMod p))) = V ∧ signVec (X i) ∈ V)) := by
    intro X hX
    have hsp : Submodule.span (ZMod p) (Set.range (fun j => (signVec (X j) : Fin n → ZMod p))) = V :=
      (Finset.mem_filter.mp hX).2
    obtain ⟨i, hi⟩ := exists_omit_span hn V hdim (fun j => signVec (X j)) hsp
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ X, hi, ?_⟩⟩
    rw [← hsp]
    exact Submodule.subset_span ⟨i, rfl⟩
  have hcard_i : ∀ i : Fin n,
      (Finset.univ.filter (fun X : Fin n → Fin n → Bool =>
        Submodule.span (ZMod p) (Set.range (fun j : {j : Fin n // j ≠ i} =>
          (signVec (X j.1) : Fin n → ZMod p))) = V ∧ signVec (X i) ∈ V)).card =
      (Finset.univ.filter (fun X' : {j : Fin n // j ≠ i} → Fin n → Bool =>
        Submodule.span (ZMod p) (Set.range (fun j => (signVec (X' j) : Fin n → ZMod p))) = V)).card *
      (Finset.univ.filter (fun b : Fin n → Bool => signVec b ∈ V)).card := by
    intro i
    let e := Equiv.piEquivPiSubtypeProd (fun j : Fin n => j ≠ i) (fun _ => Fin n → Bool)
    let e2 : ({j : Fin n // ¬ j ≠ i} → Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun f => f ⟨i, not_not.mpr rfl⟩
        invFun := fun b _ => b
        left_inv := fun f => by ext ⟨j, hj⟩ k; have : j = i := not_not.mp hj; subst this; rfl
        right_inv := fun b => rfl }
    let E := e.trans (Equiv.prodCongr (Equiv.refl _) e2)
    rw [← Finset.card_product]
    refine Finset.card_bij (fun X _ => E X) ?_ ?_ ?_
    · intro X hX
      rcases (Finset.mem_filter.mp hX).2 with ⟨h1, h2⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
    · intro X₁ _ X₂ _ hEq
      exact E.injective hEq
    · rintro ⟨X', b⟩ hmem
      rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
      refine ⟨E.symm (X', b), ?_, E.apply_symm_apply _⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · have hpart : (fun j : {j : Fin n // j ≠ i} => (signVec (E.symm (X', b) j.1) : Fin n → ZMod p)) =
            (fun j => (signVec (X' j) : Fin n → ZMod p)) := by
          ext j k
          simp [E, e, signVec, Equiv.piEquivPiSubtypeProd_symm_apply, j.2]
        rw [hpart]
        exact (Finset.mem_filter.mp h1).2
      · have hpart : E.symm (X', b) i = b := by
          ext k
          simp [E, e, e2, Equiv.piEquivPiSubtypeProd_symm_apply]
        simpa [hpart] using (Finset.mem_filter.mp h2).2
  have hle_card : ((Finset.univ.filter (fun X : Fin n → Fin n → Bool =>
      Submodule.span (ZMod p) (Set.range (fun j => (signVec (X j) : Fin n → ZMod p))) = V)).card : ℝ) ≤
      ∑ i : Fin n,
        ((Finset.univ.filter (fun X' : {j : Fin n // j ≠ i} → Fin n → Bool =>
          Submodule.span (ZMod p) (Set.range (fun j => (signVec (X' j) : Fin n → ZMod p))) = V)).card : ℝ) *
        ((Finset.univ.filter (fun b : Fin n → Bool => signVec b ∈ V)).card : ℝ) := by
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h1r : ((Finset.univ.filter (fun X : Fin n → Fin n → Bool =>
        Submodule.span (ZMod p) (Set.range (fun j => (signVec (X j) : Fin n → ZMod p))) = V)).card : ℝ) ≤
        ∑ i : Fin n, ((Finset.univ.filter (fun X : Fin n → Fin n → Bool =>
          Submodule.span (ZMod p) (Set.range (fun j : {j : Fin n // j ≠ i} =>
            (signVec (X j.1) : Fin n → ZMod p))) = V ∧ signVec (X i) ∈ V)).card : ℝ) := by
      exact_mod_cast h1
    refine h1r.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    exact_mod_cast hcard_i i
  rw [hpow]
  calc
    ((Finset.univ.filter (fun X : Fin n → Fin n → Bool =>
      Submodule.span (ZMod p) (Set.range (fun j => (signVec (X j) : Fin n → ZMod p))) = V)).card : ℝ) /
      ((2 : ℝ) ^ (n * (n - 1)) * (2 : ℝ) ^ n)
      ≤ (∑ i : Fin n,
          ((Finset.univ.filter (fun X' : {j : Fin n // j ≠ i} → Fin n → Bool =>
            Submodule.span (ZMod p) (Set.range (fun j => (signVec (X' j) : Fin n → ZMod p))) = V)).card : ℝ) *
          ((Finset.univ.filter (fun b : Fin n → Bool => signVec b ∈ V)).card : ℝ)) /
        ((2 : ℝ) ^ (n * (n - 1)) * (2 : ℝ) ^ n) :=
      div_le_div_of_nonneg_right hle_card (by positivity)
    _ = ∑ i : Fin n,
          ((Finset.univ.filter (fun X' : {j : Fin n // j ≠ i} → Fin n → Bool =>
            Submodule.span (ZMod p) (Set.range (fun j => (signVec (X' j) : Fin n → ZMod p))) = V)).card : ℝ) /
          (2 : ℝ) ^ (n * (n - 1)) *
          (((Finset.univ.filter (fun b : Fin n → Bool => signVec b ∈ V)).card : ℝ) / (2 : ℝ) ^ n) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by ring

private lemma sum_probOmitSpan_le_one {n p : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (i : Fin n)
    (𝒮 : Finset (Submodule (ZMod p) (Fin n → ZMod p))) :
    ∑ V ∈ 𝒮, probOmitSpan n p i V ≤ 1 := by
  classical
  unfold probOmitSpan
  rw [← Finset.sum_div, div_le_one (by positivity)]
  have hdisj : (𝒮 : Set (Submodule (ZMod p) (Fin n → ZMod p))).PairwiseDisjoint
      (fun V => Finset.univ.filter (fun X' : {j : Fin n // j ≠ i} → Fin n → Bool =>
        Submodule.span (ZMod p) (Set.range (fun j => (signVec (X' j) : Fin n → ZMod p))) = V)) := by
    intro V₁ _ V₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro X' h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hcard : (∑ V ∈ 𝒮, (Finset.univ.filter (fun X' : {j : Fin n // j ≠ i} → Fin n → Bool =>
      Submodule.span (ZMod p) (Set.range (fun j => (signVec (X' j) : Fin n → ZMod p))) = V)).card) ≤
      Fintype.card ({j : Fin n // j ≠ i} → Fin n → Bool) := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_univ _
  have hfcard : Fintype.card ({j : Fin n // j ≠ i} → Fin n → Bool) = 2 ^ (n * (n - 1)) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hsub : Fintype.card {j : Fin n // j ≠ i} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      simp
    rw [hsub, ← pow_mul]
  rw [hfcard] at hcard
  exact_mod_cast hcard

private lemma combGrassmannian_disjoint {n p k₁ k₂ : ℕ} [Fact p.Prime]
    (hn : 1 ≤ n) (hne : k₁ ≠ k₂) :
    Disjoint (combGrassmannian n p k₁) (combGrassmannian n p k₂) := by
  rw [Finset.disjoint_left]
  intro V h1 h2
  have h1' := (mem_combGrassmannian.mp h1).2
  have h2' := (mem_combGrassmannian.mp h2).2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (k₁ : ℝ) ≤ (k₂ : ℝ) - 1 := by
      have : k₁ + 1 ≤ k₂ := hlt
      have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast this
      linarith
    have hexp : (k₁ : ℝ) / (n : ℝ) ≤ (k₂ : ℝ) / (n : ℝ) - 1 / (n : ℝ) := by
      rw [← sub_div]
      exact div_le_div_of_nonneg_right hle hn_pos.le
    have hpow : (2 : ℝ) ^ ((k₁ : ℝ) / (n : ℝ)) ≤ (2 : ℝ) ^ ((k₂ : ℝ) / (n : ℝ) - 1 / (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    linarith
  · have hle : (k₂ : ℝ) ≤ (k₁ : ℝ) - 1 := by
      have : k₂ + 1 ≤ k₁ := hgt
      have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast this
      linarith
    have hexp : (k₂ : ℝ) / (n : ℝ) ≤ (k₁ : ℝ) / (n : ℝ) - 1 / (n : ℝ) := by
      rw [← sub_div]
      exact div_le_div_of_nonneg_right hle hn_pos.le
    have hpow : (2 : ℝ) ^ ((k₂ : ℝ) / (n : ℝ)) ≤ (2 : ℝ) ^ ((k₁ : ℝ) / (n : ℝ) - 1 / (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    linarith

theorem prove_claim_2 : claim_2 := by
  classical
  intro n hn p _ hp α hα0 hα1
  set K := (Finset.Icc n (n * n)).filter (fun (k : ℕ) => (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) ≤ α ^ n)
  have hstep : ∀ k ∈ K, ∀ V ∈ combGrassmannian n p k,
      probAV n p V ≤ (∑ i : Fin n, probOmitSpan n p i V) * α ^ n := by
    intro k hk V hV
    have h2 := two_lt_p_of_combGrassmannian hn hp hV
    have hV' := mem_combGrassmannian.mp hV
    have hprobX : probXIn n p V ≤ α ^ n := by
      rw [probXIn_eq_card_cube_div h2.2]
      have hdiv : (((pmCube n p).filter (· ∈ V)).card : ℝ) / (2 : ℝ) ^ n ≤
          (2 : ℝ) ^ ((k : ℝ) / (n : ℝ)) / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_right hV'.2.2 (by positivity)
      have hrpow : (2 : ℝ) ^ ((k : ℝ) / (n : ℝ)) / (2 : ℝ) ^ n =
          (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      rw [hrpow] at hdiv
      exact hdiv.trans (Finset.mem_filter.mp hk).2
    have hsum_nn : 0 ≤ ∑ i : Fin n, probOmitSpan n p i V :=
      Finset.sum_nonneg fun i _ => by unfold probOmitSpan; positivity
    exact (probAV_le_sum_omit hn V hV'.1.1).trans (mul_le_mul_of_nonneg_left hprobX hsum_nn)
  have hdisj : (K : Set ℕ).PairwiseDisjoint (fun k => combGrassmannian n p k) :=
    fun k₁ _ k₂ _ hne => combGrassmannian_disjoint hn hne
  calc
    ∑ k ∈ K, ∑ V ∈ combGrassmannian n p k, probAV n p V
      ≤ ∑ k ∈ K, ∑ V ∈ combGrassmannian n p k, (∑ i : Fin n, probOmitSpan n p i V) * α ^ n :=
        Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun V hV => hstep k hk V hV
    _ = (∑ V ∈ K.biUnion (fun k => combGrassmannian n p k), ∑ i : Fin n, probOmitSpan n p i V) * α ^ n := by
        rw [Finset.sum_biUnion hdisj, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
    _ = (∑ i : Fin n, ∑ V ∈ K.biUnion (fun k => combGrassmannian n p k), probOmitSpan n p i V) * α ^ n := by
        rw [Finset.sum_comm]
    _ ≤ (∑ _i : Fin n, (1 : ℝ)) * α ^ n := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hα0.le n)
        exact Finset.sum_le_sum fun i _ => sum_probOmitSpan_le_one hn i _
    _ = (n : ℝ) * α ^ n := by simp

/-! ### Part 6: Proof of claim_5 (Lemma 4.4) and claim_3 (Lemma 4.1) -/

private lemma linearIndependent_snoc_iff {K : Type*} [Field K] {E : Type*} [AddCommGroup E]
    [Module K E] {i : ℕ} (v : Fin i → E) (x : E) (hv : LinearIndependent K v) :
    LinearIndependent K (Fin.snoc v x) ↔ x ∉ Submodule.span K (Set.range v) := by
  constructor
  · intro hli hx
    rw [Fintype.linearIndependent_iff] at hli
    have hx' : x ∈ Submodule.span K (Set.range v) := hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hx'
    rcases hx' with ⟨c, hc⟩
    let g : Fin (i + 1) → K := Fin.snoc c (-1)
    have hsum : ∑ j : Fin (i + 1), g j • (Fin.snoc (α := fun _ => E) v x j) = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [g, Fin.snoc_castSucc, Fin.snoc_last, neg_one_smul]
      rw [hc]
      abel
    have hlast := hli g hsum (Fin.last i)
    simp only [g, Fin.snoc_last] at hlast
    exact neg_ne_zero.mpr one_ne_zero hlast
  · intro hnot
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    rw [Fin.sum_univ_castSucc] at hg
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
    have hglast : g (Fin.last i) = 0 := by
      by_contra hne
      have hx : x = ∑ k : Fin i, (-(g (Fin.last i))⁻¹ * g k.castSucc) • v k := by
        have h1 : g (Fin.last i) • x = -(∑ k : Fin i, g k.castSucc • v k) :=
          eq_neg_of_add_eq_zero_right hg
        have h2 := congrArg ((g (Fin.last i))⁻¹ • ·) h1
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_neg, Finset.smul_sum] at h2
        rw [h2, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_smul, neg_mul, neg_smul]
      apply hnot
      rw [hx]
      exact Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    rw [hglast, zero_smul, add_zero] at hg
    rw [Fintype.linearIndependent_iff] at hv
    refine Fin.lastCases hglast (fun k => hv (fun r => g r.castSucc) hg k) j

private lemma probBVm_ge_pow {n p m : ℕ} [Fact p.Prime] (hmn : m ≤ n)
    (hp : (n : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ))
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 4)
    (V : Submodule (ZMod p) (Fin n → ZMod p))
    (hpos : 0 ≤ probYIn n p μ V - (1 - μ) ^ (n - m)) :
    (probYIn n p μ V - (1 - μ) ^ (n - m)) ^ m ≤ probBVm n p μ m V := by
  classical
  have haux : ∀ i : ℕ, i ≤ m →
      (probYIn n p μ V - (1 - μ) ^ (n - m)) ^ i ≤ probBVm n p μ i V := by
    intro i him
    induction i with
    | zero =>
      simp only [pow_zero, probBVm]
      have huniq : ∀ Y : Fin 0 → Fin n → Fin 3,
          LinearIndependent (ZMod p) (fun j : Fin 0 => (tritVec (Y j) : Fin n → ZMod p)) ∧
          ∀ j : Fin 0, tritVec (Y j) ∈ V := by
        intro Y
        exact ⟨linearIndependent_empty_type, fun j => Fin.elim0 j⟩
      simp [huniq]
    | succ i ih =>
      have him' : i ≤ m := by omega
      have hstep : (probYIn n p μ V - (1 - μ) ^ (n - m)) * probBVm n p μ i V ≤
          probBVm n p μ (i + 1) V := by
        let e : ((Fin i → Fin n → Fin 3) × (Fin n → Fin 3)) ≃ (Fin (i + 1) → Fin n → Fin 3) :=
          { toFun := fun p => Fin.snoc p.1 p.2
            invFun := fun Y => (fun j => Y j.castSucc, Y (Fin.last i))
            left_inv := fun ⟨Y, y⟩ => by ext j k <;> simp
            right_inv := fun Y => by
              ext j k
              refine Fin.lastCases ?_ ?_ j <;> simp }
        unfold probBVm
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun Y _ => ?_
        by_cases hY : LinearIndependent (ZMod p) (fun j : Fin i => (tritVec (Y j) : Fin n → ZMod p)) ∧
            ∀ j : Fin i, tritVec (Y j) ∈ V
        · rw [if_pos hY]
          have hinner_eq : ∀ y : Fin n → Fin 3,
              (if LinearIndependent (ZMod p) (fun j : Fin (i + 1) => (tritVec (e (Y, y) j) : Fin n → ZMod p)) ∧
                  ∀ j : Fin (i + 1), tritVec (e (Y, y) j) ∈ V
               then ∏ j : Fin (i + 1), tritVecWeight μ (e (Y, y) j)
               else 0) =
              (∏ j : Fin i, tritVecWeight μ (Y j)) *
              (if tritVec y ∈ V ∧ tritVec y ∉ Submodule.span (ZMod p) (Set.range (fun j : Fin i => (tritVec (Y j) : Fin n → ZMod p)))
               then tritVecWeight μ y else 0) := by
            intro y
            have hsnoc : (fun j : Fin (i + 1) => (tritVec (e (Y, y) j) : Fin n → ZMod p)) =
                Fin.snoc (fun j : Fin i => (tritVec (Y j) : Fin n → ZMod p)) (tritVec y) := by
              ext j k
              refine Fin.lastCases ?_ ?_ j <;> simp [e, tritVec]
            have hiff : (LinearIndependent (ZMod p) (fun j : Fin (i + 1) => (tritVec (e (Y, y) j) : Fin n → ZMod p)) ∧
                ∀ j : Fin (i + 1), tritVec (e (Y, y) j) ∈ V) ↔
                (tritVec y ∈ V ∧ tritVec y ∉ Submodule.span (ZMod p) (Set.range (fun j : Fin i => (tritVec (Y j) : Fin n → ZMod p)))) := by
              rw [hsnoc, linearIndependent_snoc_iff _ _ hY.1]
              constructor
              · rintro ⟨hnot, hall⟩
                exact ⟨by simpa [e] using hall (Fin.last i), hnot⟩
              · rintro ⟨hyV, hnot⟩
                refine ⟨hnot, fun j => Fin.lastCases ?_ ?_ j⟩
                · simpa [e] using hyV
                · intro k; simpa [e] using hY.2 k
            have hprod : ∏ j : Fin (i + 1), tritVecWeight μ (e (Y, y) j) =
                (∏ j : Fin i, tritVecWeight μ (Y j)) * tritVecWeight μ y := by
              rw [Fin.prod_univ_castSucc]
              simp [e]
            by_cases hc : tritVec y ∈ V ∧ tritVec y ∉ Submodule.span (ZMod p) (Set.range (fun j : Fin i => (tritVec (Y j) : Fin n → ZMod p)))
            · rw [if_pos (hiff.mpr hc), if_pos hc, hprod]
            · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc, mul_zero]
          simp_rw [hinner_eq, ← Finset.mul_sum]
          rw [mul_comm (probYIn n p μ V - (1 - μ) ^ (n - m))]
          refine mul_le_mul_of_nonneg_left ?_
            (Finset.prod_nonneg fun j _ => tritVecWeight_nonneg hμ0 hμ1 (Y j))
          set W : Submodule (ZMod p) (Fin n → ZMod p) :=
            Submodule.span (ZMod p) (Set.range (fun j : Fin i => (tritVec (Y j) : Fin n → ZMod p)))
          have hWleV : W ≤ V := by
            rw [Submodule.span_le]
            rintro _ ⟨j, rfl⟩
            exact hY.2 j
          have hdiff : (∑ y : Fin n → Fin 3, if tritVec y ∈ V ∧ tritVec y ∉ W then tritVecWeight μ y else 0) =
              probYIn n p μ V - probYIn n p μ W := by
            unfold probYIn
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hyW : tritVec y ∈ W
            · have hyV : tritVec y ∈ V := hWleV hyW
              simp [hyW, hyV]
            · by_cases hyV : tritVec y ∈ V <;> simp [hyW, hyV]
          rw [hdiff]
          have hWdim : Module.finrank (ZMod p) W = i := by
            have := finrank_span_eq_card hY.1
            simpa [W] using this
          have hWle : probYIn n p μ W ≤ (1 - μ) ^ (n - i) :=
            prove_claim_4 n i (by omega) p hp μ hμ0 hμ1 W hWdim
          have hpowle : (1 - μ) ^ (n - i) ≤ (1 - μ) ^ (n - m) :=
            pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
          linarith
        · simp only [hY, ↓reduceIte, mul_zero]
          refine Finset.sum_nonneg fun y _ => ?_
          split_ifs
          · exact Finset.prod_nonneg fun j _ => tritVecWeight_nonneg hμ0 hμ1 _
          · exact le_refl 0
      calc
        (probYIn n p μ V - (1 - μ) ^ (n - m)) ^ (i + 1)
          = (probYIn n p μ V - (1 - μ) ^ (n - m)) * (probYIn n p μ V - (1 - μ) ^ (n - m)) ^ i := by
            rw [pow_succ']
        _ ≤ (probYIn n p μ V - (1 - μ) ^ (n - m)) * probBVm n p μ i V :=
            mul_le_mul_of_nonneg_left (ih him') hpos
        _ ≤ probBVm n p μ (i + 1) V := hstep
  exact haux m (le_refl m)

private lemma base_ratio_lt_one {ε₀ : ℝ} (hε₀0 : 0 < ε₀) (hε₀8 : ε₀ < 1 / 8) :
    (3 / 4 + ε₀ / 100) ^ (1 - ε₀ / 100) < 3 / 4 + 2 * ε₀ := by
  set a : ℝ := 3 / 4 + ε₀ / 100
  set t : ℝ := ε₀ / 100
  have ha0 : 0 < a := by simp only [a]; linarith
  have ha1 : a < 1 := by simp only [a]; linarith
  have ht0 : 0 < t := by simp only [t]; linarith
  have ht1 : t < 1 / 800 := by simp only [t]; linarith
  have hlog : -1 < Real.log a := by
    have h34 : (3 / 4 : ℝ) < a := by simp only [a]; linarith
    have he : Real.exp (-1) < 3 / 4 := by
      have h1 : (2 : ℝ) < Real.exp 1 := by
        have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
        linarith
      have h2 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
      rw [h2]
      have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
      rw [inv_lt_comm₀ hexp_pos (by norm_num)]
      linarith
    have hlt : Real.exp (-1) < a := he.trans h34
    exact (Real.lt_log_iff_exp_lt ha0).mpr hlt
  have hpow_gt : 1 - t < a ^ t := by
    rw [Real.rpow_def_of_pos ha0]
    have hlin : 1 - t < 1 + Real.log a * t := by nlinarith
    exact hlin.trans_le (by linarith [Real.add_one_le_exp (Real.log a * t)])
  have hmul : a < (3 / 4 + 2 * ε₀) * a ^ t := by
    have h1 : a < (3 / 4 + 2 * ε₀) * (1 - t) := by
      simp only [a, t]
      nlinarith
    have h2 : (3 / 4 + 2 * ε₀) * (1 - t) < (3 / 4 + 2 * ε₀) * a ^ t :=
      mul_lt_mul_of_pos_left hpow_gt (by linarith)
    exact h1.trans h2
  have hsplit : a = a ^ (1 - t) * a ^ t := by
    rw [← Real.rpow_add ha0]
    ring_nf
    exact (Real.rpow_one a).symm
  have hmul' : a ^ (1 - t) * a ^ t < (3 / 4 + 2 * ε₀) * a ^ t := hsplit ▸ hmul
  exact lt_of_mul_lt_mul_right hmul' (Real.rpow_pos_of_pos ha0 t).le

theorem prove_claim_5 : claim_5 := by
  classical
  intro ε₀ hε₀0 hε₀25 ε₁ hε₁0 δ hδ0
  by_cases hε₀8 : ε₀ < 1 / 8
  · set μ : ℝ := 1 / 4 - ε₀ / 100
    have hμ0 : 0 < μ := by simp only [μ]; linarith
    have hμ1 : μ < 1 / 4 := by simp only [μ]; linarith
    have h1mμ : 1 - μ = 3 / 4 + ε₀ / 100 := by simp only [μ]; ring
    set r : ℝ := (3 / 4 + ε₀ / 100) ^ (1 - ε₀ / 100) / (3 / 4 + 2 * ε₀)
    have hr0 : 0 < r := by
      simp only [r]
      exact div_pos (Real.rpow_pos_of_pos (by linarith) _) (by linarith)
    have hr1 : r < 1 := by
      simp only [r]
      rw [div_lt_one (by linarith)]
      exact base_ratio_lt_one hε₀0 hε₀8
    set c_gap : ℝ := 1 - (2 : ℝ) ^ (-(δ / 2))
    have hc_gap : 0 < c_gap := by
      simp only [c_gap]
      have : (2 : ℝ) ^ (-(δ / 2)) < (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      simpa using this
    set Kconst : ℝ := 2 * ε₁ * (3 / 4 + ε₀ / 100)⁻¹
    have hKpos : 0 < Kconst := by simp only [Kconst]; positivity
    have htend : Filter.Tendsto (fun n : ℕ => Kconst * r ^ n) Filter.atTop (nhds 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul Kconst
      simpa using this
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N₁, hN₁⟩ := htend c_gap hc_gap
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / δ)
    refine ⟨max (max N₁ N₂) 2, fun n hn p _ hp k hkn hkn2 hlow hhigh V hV hunex => ?_⟩
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hn1 : 1 ≤ n := by omega
    have h2 := two_lt_p_of_combGrassmannian hn1 hp hV
    have hV' := mem_combGrassmannian.mp hV
    set m : ℕ := Nat.floor (ε₀ * (n : ℝ) / 100 + 1 / 2)
    have hm_le_r : (m : ℝ) ≤ ε₀ * (n : ℝ) / 100 + 1 / 2 :=
      Nat.floor_le (by positivity)
    have hmn : m ≤ n := by
      have : (m : ℝ) < (n : ℝ) := by
        have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        nlinarith
      exact_mod_cast this.le
    have hprobX_lb : (2 : ℝ) ^ (-(1 / (n : ℝ))) * (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) <
        probXIn n p V := by
      rw [probXIn_eq_card_cube_div h2.2]
      have hdiv : (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - 1 / (n : ℝ)) / (2 : ℝ) ^ n <
          (((pmCube n p).filter (· ∈ V)).card : ℝ) / (2 : ℝ) ^ n :=
        div_lt_div_of_pos_right hV'.2.1 (by positivity)
      have heq : (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - 1 / (n : ℝ)) / (2 : ℝ) ^ n =
          (2 : ℝ) ^ (-(1 / (n : ℝ))) * (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      rwa [heq] at hdiv
    have hprobY_lb : (2 : ℝ) ^ (-(1 / (n : ℝ))) * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁) <
        probYIn n p μ V := by
      have hun : probXIn n p V < ε₁ * probYIn n p μ V := hunex
      have hlt := hprobX_lb.trans hun
      have hrew : (2 : ℝ) ^ (-(1 / (n : ℝ))) * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁) =
          ((2 : ℝ) ^ (-(1 / (n : ℝ))) * (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ))) / ε₁ := by ring
      rw [hrew]
      exact (div_lt_iff₀' hε₁0).mpr hlt
    have h2inv : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / (n : ℝ))) := by
      have h1 : (-1 : ℝ) ≤ -(1 / (n : ℝ)) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        have : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ this (by linarith)
        linarith
      calc
        (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (-(1 / (n : ℝ))) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    have h1mμ_le : (1 - μ) ^ (n - m) ≤ Kconst * r ^ n *
        ((2 : ℝ) ^ (-(1 / (n : ℝ))) * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁)) := by
      have ha_pos : 0 < 3 / 4 + ε₀ / 100 := by linarith
      have ha_le1 : 3 / 4 + ε₀ / 100 ≤ 1 := by linarith
      have hexp_ge : (1 - ε₀ / 100) * (n : ℝ) - 1 ≤ ((n - m : ℕ) : ℝ) := by
        rw [Nat.cast_sub hmn]
        linarith
      have hpow1 : (1 - μ) ^ (n - m) ≤ (3 / 4 + ε₀ / 100) ^ ((1 - ε₀ / 100) * (n : ℝ) - 1) := by
        rw [h1mμ, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge ha_pos ha_le1 hexp_ge
      have hpow2 : (3 / 4 + ε₀ / 100) ^ ((1 - ε₀ / 100) * (n : ℝ) - 1) =
          (3 / 4 + ε₀ / 100)⁻¹ * ((3 / 4 + ε₀ / 100) ^ (1 - ε₀ / 100)) ^ n := by
        rw [Real.rpow_sub ha_pos, Real.rpow_one, Real.rpow_mul ha_pos.le, Real.rpow_natCast]
        ring
      have hrn : ((3 / 4 + ε₀ / 100) ^ (1 - ε₀ / 100)) ^ n = r ^ n * (3 / 4 + 2 * ε₀) ^ n := by
        simp only [r]
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n (by linarith))]
      have hlow_le : (3 / 4 + 2 * ε₀) ^ n ≤ (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) := hlow.le
      calc
        (1 - μ) ^ (n - m) ≤ (3 / 4 + ε₀ / 100)⁻¹ * (r ^ n * (3 / 4 + 2 * ε₀) ^ n) := by
          rw [← hrn, ← hpow2]; exact hpow1
        _ ≤ (3 / 4 + ε₀ / 100)⁻¹ * (r ^ n * (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlow_le (pow_nonneg hr0.le n))
            (inv_nonneg.mpr ha_pos.le)
        _ = Kconst * r ^ n * ((1 / 2 : ℝ) * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁)) := by
          simp only [Kconst]
          field_simp
        _ ≤ Kconst * r ^ n *
            ((2 : ℝ) ^ (-(1 / (n : ℝ))) * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h2inv (by positivity))
            (mul_nonneg hKpos.le (pow_nonneg hr0.le n))
    have hKrn_lt : Kconst * r ^ n < c_gap := by
      have hnN1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
      have hdist := hN₁ n hnN1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hKpos.le (pow_nonneg hr0.le n))] at hdist
      exact hdist
    have h2n_ge : (2 : ℝ) ^ (-(δ / 2)) ≤ (2 : ℝ) ^ (-(1 / (n : ℝ))) := by
      have hnN2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
      have hn_gt : 2 / δ < (n : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast hnN2)
      have h1 : 1 / (n : ℝ) ≤ δ / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have := (div_lt_iff₀ hδ0).mp hn_gt
        linarith
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hbase_lb : (2 : ℝ) ^ (-δ) * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁) ≤
        probYIn n p μ V - (1 - μ) ^ (n - m) := by
      have hfac_pos : 0 < (2 : ℝ) ^ (-(1 / (n : ℝ))) * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁) := by
        positivity
      have h1 : (1 - Kconst * r ^ n) *
          ((2 : ℝ) ^ (-(1 / (n : ℝ))) * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁)) ≤
          probYIn n p μ V - (1 - μ) ^ (n - m) := by linarith
      have h2' : (2 : ℝ) ^ (-(δ / 2)) ≤ 1 - Kconst * r ^ n := by
        simp only [c_gap] at hKrn_lt; linarith
      have h3 : (2 : ℝ) ^ (-δ) = (2 : ℝ) ^ (-(δ / 2)) * (2 : ℝ) ^ (-(δ / 2)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      calc
        (2 : ℝ) ^ (-δ) * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁)
          = (2 : ℝ) ^ (-(δ / 2)) * ((2 : ℝ) ^ (-(δ / 2)) * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁)) := by
            rw [h3, mul_assoc]
        _ ≤ (2 : ℝ) ^ (-(δ / 2)) * ((2 : ℝ) ^ (-(1 / (n : ℝ))) * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2n_ge (by positivity)) (by positivity)
        _ ≤ (1 - Kconst * r ^ n) * ((2 : ℝ) ^ (-(1 / (n : ℝ))) * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁)) :=
            mul_le_mul_of_nonneg_right h2' hfac_pos.le
        _ ≤ probYIn n p μ V - (1 - μ) ^ (n - m) := h1
    have hdiff_nn : 0 ≤ probYIn n p μ V - (1 - μ) ^ (n - m) :=
      le_trans (by positivity) hbase_lb
    have hpow_ge : ((2 : ℝ) ^ (-δ) * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁)) ^ m ≤
        probBVm n p μ m V :=
      (pow_le_pow_left₀ (by positivity) hbase_lb m).trans (probBVm_ge_pow hmn hp hμ0 hμ1 V hdiff_nn)
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hpow_ge
    have hexp_mn : -(δ * (n : ℝ)) ≤ -δ * (m : ℝ) := by
      have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      nlinarith
    have h2_mn : (2 : ℝ) ^ (-(δ * (n : ℝ))) ≤ (2 : ℝ) ^ (-δ * (m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_mn
    exact (mul_le_mul_of_nonneg_right h2_mn (by positivity)).trans hpow_ge
  · push Not at hε₀8
    refine ⟨1, fun n hn p _ _ k _ hkn2 hlow _ _ _ _ => ?_⟩
    exfalso
    have hge1 : (1 : ℝ) ≤ (3 / 4 + 2 * ε₀) ^ n := one_le_pow₀ (by linarith)
    have hle1 : (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) ≤ 1 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hkn2r : (k : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast hkn2
      have hdiv : (k : ℝ) / (n : ℝ) ≤ (n : ℝ) := (div_le_iff₀ hn_pos).mpr hkn2r
      calc
        (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) ≤ (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 := Real.rpow_zero 2
    linarith

private lemma exists_mixed_span {n p m : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (hm : m ≤ n - 1)
    (V : Submodule (ZMod p) (Fin n → ZMod p)) (hdim : Module.finrank (ZMod p) V = n - 1)
    (X : Fin n → Fin n → ZMod p) (hXspan : Submodule.span (ZMod p) (Set.range X) = V)
    (Y : Fin m → Fin n → ZMod p) (hYli : LinearIndependent (ZMod p) Y)
    (hYmem : ∀ j : Fin m, Y j ∈ V) :
    ∃ S : Finset (Fin n), S.card = n - m ∧
      Submodule.span (ZMod p) (Set.range Y ∪ X '' (S : Set (Fin n))) = V := by
  classical
  have hXmem : ∀ j : Fin n, X j ∈ V := fun j => by
    rw [← hXspan]; exact Submodule.subset_span ⟨j, rfl⟩
  let Xv : Fin n → V := fun j => ⟨X j, hXmem j⟩
  let Yv : Fin m → V := fun j => ⟨Y j, hYmem j⟩
  have hYvli : LinearIndependent (ZMod p) Yv :=
    LinearIndependent.of_comp V.subtype hYli
  have hYv_inj : Function.Injective Yv := hYvli.injective
  have hspan_top : Submodule.span (ZMod p) (Set.range Yv ∪ Set.range Xv) = ⊤ := by
    apply Submodule.map_injective_of_injective V.injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    have hle : V ≤ Submodule.span (ZMod p) (V.subtype '' (Set.range Yv ∪ Set.range Xv)) := by
      intro x hx
      rw [← hXspan] at hx
      refine Submodule.span_mono ?_ hx
      rintro _ ⟨j, rfl⟩
      exact ⟨Xv j, Or.inr ⟨j, rfl⟩, rfl⟩
    refine le_antisymm ?_ hle
    rw [Submodule.span_le]
    rintro _ ⟨v, _, rfl⟩
    exact v.2
  have hli_set : LinearIndepOn (ZMod p) id (Set.range Yv) := hYvli.linearIndepOn_id
  let I : Set V := hli_set.extend (Set.subset_union_left : Set.range Yv ⊆ Set.range Yv ∪ Set.range Xv)
  have hYv_sub_I : Set.range Yv ⊆ I := hli_set.subset_extend _
  have hI_sub : I ⊆ Set.range Yv ∪ Set.range Xv := hli_set.extend_subset _
  have hIspan : Submodule.span (ZMod p) I = Submodule.span (ZMod p) (Set.range Yv ∪ Set.range Xv) :=
    hli_set.span_extend_eq_span _
  have hIli : LinearIndependent (ZMod p) ((↑) : I → V) := hli_set.linearIndepOn_extend _
  have hIspan_top : Submodule.span (ZMod p) I = ⊤ := by rw [hIspan, hspan_top]
  let b : Module.Basis I (ZMod p) V :=
    Module.Basis.mk hIli (by rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hIspan_top])
  have hIcard : Fintype.card I = n - 1 := by
    have h1 := Module.finrank_eq_card_basis b
    rw [hdim] at h1
    exact h1.symm
  let Ifin : Finset V := I.toFinset
  let Yfin : Finset V := Finset.univ.image Yv
  have hIfin_card : Ifin.card = n - 1 := by
    rw [Set.toFinset_card, hIcard]
  have hYfin_card : Yfin.card = m := by
    rw [Finset.card_image_of_injective _ hYv_inj, Finset.card_univ, Fintype.card_fin]
  have hYsubI : Yfin ⊆ Ifin := by
    intro v hv
    rw [Set.mem_toFinset]
    rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
    exact hYv_sub_I ⟨j, rfl⟩
  let J : Finset V := Ifin \ Yfin
  have hJcard : J.card = n - 1 - m := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hYsubI, hIfin_card, hYfin_card]
  have hJsubX : ∀ u : J, ∃ j : Fin n, Xv j = u.1 := by
    intro u
    have huI : u.1 ∈ I := Set.mem_toFinset.mp (Finset.mem_sdiff.mp u.2).1
    have huNotY : u.1 ∉ Set.range Yv := by
      rintro ⟨k, hk⟩
      exact (Finset.mem_sdiff.mp u.2).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
    rcases hI_sub huI with hY' | hX'
    · exact absurd hY' huNotY
    · exact hX'
  choose idx hidx using hJsubX
  let S₀ : Finset (Fin n) := Finset.univ.image idx
  have hS₀card : S₀.card ≤ n - m := by
    calc
      S₀.card ≤ (Finset.univ : Finset J).card := Finset.card_image_le
      _ = J.card := by simp
      _ = n - 1 - m := hJcard
      _ ≤ n - m := by omega
  have hnm_le : n - m ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; omega
  obtain ⟨S, hS₀S, hScard⟩ := Finset.exists_superset_card_eq hS₀card hnm_le
  refine ⟨S, hScard, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro x (⟨j, rfl⟩ | ⟨j, _, rfl⟩)
    · exact hYmem j
    · exact hXmem j
  · intro x hx
    have hx' : (⟨x, hx⟩ : V) ∈ Submodule.span (ZMod p) I := by rw [hIspan_top]; trivial
    have hmap : x ∈ Submodule.map V.subtype (Submodule.span (ZMod p) I) := ⟨⟨x, hx⟩, hx', rfl⟩
    rw [Submodule.map_span] at hmap
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨u, huI, rfl⟩
    by_cases huY : u ∈ Yfin
    · rcases Finset.mem_image.mp huY with ⟨j, _, rfl⟩
      exact Or.inl ⟨j, rfl⟩
    · have huJ : u ∈ J := Finset.mem_sdiff.mpr ⟨Set.mem_toFinset.mpr huI, huY⟩
      refine Or.inr ⟨idx ⟨u, huJ⟩, ?_, ?_⟩
      · exact Finset.mem_coe.mpr (hS₀S (Finset.mem_image_of_mem idx (Finset.mem_univ _)))
      · have := congrArg Subtype.val (hidx ⟨u, huJ⟩)
        simpa [Xv] using this

open Classical in
private noncomputable def probMixedSpan (n p m : ℕ) [Fact p.Prime] (μ : ℝ)
    (S : Finset (Fin n)) (V : Submodule (ZMod p) (Fin n → ZMod p)) : ℝ :=
  ∑ Y : Fin m → Fin n → Fin 3,
    (∏ j : Fin m, tritVecWeight μ (Y j)) *
    (((Finset.univ.filter (fun X' : {j : Fin n // j ∈ S} → Fin n → Bool =>
      Submodule.span (ZMod p)
        (Set.range (fun j : Fin m => (tritVec (Y j) : Fin n → ZMod p)) ∪
         Set.range (fun j : {j : Fin n // j ∈ S} => (signVec (X' j) : Fin n → ZMod p))) = V)).card : ℝ) /
      (2 : ℝ) ^ (n * S.card))

private lemma sum_probMixedSpan_le_one {n p m : ℕ} [Fact p.Prime] {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1 / 4) (S : Finset (Fin n))
    (𝒮 : Finset (Submodule (ZMod p) (Fin n → ZMod p))) :
    ∑ V ∈ 𝒮, probMixedSpan n p m μ S V ≤ 1 := by
  classical
  unfold probMixedSpan
  rw [Finset.sum_comm]
  have hY : ∀ Y : Fin m → Fin n → Fin 3,
      (∑ V ∈ 𝒮, (∏ j : Fin m, tritVecWeight μ (Y j)) *
        (((Finset.univ.filter (fun X' : {j : Fin n // j ∈ S} → Fin n → Bool =>
          Submodule.span (ZMod p)
            (Set.range (fun j : Fin m => (tritVec (Y j) : Fin n → ZMod p)) ∪
             Set.range (fun j : {j : Fin n // j ∈ S} => (signVec (X' j) : Fin n → ZMod p))) = V)).card : ℝ) /
          (2 : ℝ) ^ (n * S.card))) ≤ ∏ j : Fin m, tritVecWeight μ (Y j) := by
    intro Y
    rw [← Finset.mul_sum, ← Finset.sum_div]
    refine mul_le_of_le_one_right (Finset.prod_nonneg fun j _ => tritVecWeight_nonneg hμ0 hμ1 (Y j)) ?_
    rw [div_le_one (by positivity)]
    have hdisj : (𝒮 : Set (Submodule (ZMod p) (Fin n → ZMod p))).PairwiseDisjoint
        (fun V => Finset.univ.filter (fun X' : {j : Fin n // j ∈ S} → Fin n → Bool =>
          Submodule.span (ZMod p)
            (Set.range (fun j : Fin m => (tritVec (Y j) : Fin n → ZMod p)) ∪
             Set.range (fun j : {j : Fin n // j ∈ S} => (signVec (X' j) : Fin n → ZMod p))) = V)) := by
      intro V₁ _ V₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro X' h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hcard : (∑ V ∈ 𝒮, (Finset.univ.filter (fun X' : {j : Fin n // j ∈ S} → Fin n → Bool =>
        Submodule.span (ZMod p)
          (Set.range (fun j : Fin m => (tritVec (Y j) : Fin n → ZMod p)) ∪
           Set.range (fun j : {j : Fin n // j ∈ S} => (signVec (X' j) : Fin n → ZMod p))) = V)).card) ≤
        Fintype.card ({j : Fin n // j ∈ S} → Fin n → Bool) := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_univ _
    have hfcard : Fintype.card ({j : Fin n // j ∈ S} → Fin n → Bool) = 2 ^ (n * S.card) := by
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe,
        ← pow_mul]
    rw [hfcard] at hcard
    exact_mod_cast hcard
  calc
    ∑ Y : Fin m → Fin n → Fin 3, ∑ V ∈ 𝒮, _
      ≤ ∑ Y : Fin m → Fin n → Fin 3, ∏ j : Fin m, tritVecWeight μ (Y j) :=
        Finset.sum_le_sum fun Y _ => hY Y
    _ = 1 := by
        rw [← Fintype.prod_sum]
        simp [sum_tritVecWeight]

private lemma probAV_mul_probBVm_le {n p m : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (hm : m ≤ n - 1)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 4)
    (V : Submodule (ZMod p) (Fin n → ZMod p)) (hdim : Module.finrank (ZMod p) V = n - 1) :
    probAV n p V * probBVm n p μ m V ≤
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m), probMixedSpan n p m μ S V) *
        (probXIn n p V) ^ m := by
  classical
  unfold probAV probBVm probMixedSpan probXIn
  rw [mul_comm, Finset.sum_mul, Finset.sum_comm (s := (Finset.univ : Finset (Fin n)).powersetCard (n - m)),
    Finset.sum_mul]
  refine Finset.sum_le_sum fun Y _ => ?_
  by_cases hY : LinearIndependent (ZMod p) (fun j : Fin m => (tritVec (Y j) : Fin n → ZMod p)) ∧
      ∀ j : Fin m, tritVec (Y j) ∈ V
  · rw [if_pos hY]
    have hrew : (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m),
        (∏ j : Fin m, tritVecWeight μ (Y j)) *
        (((Finset.univ.filter (fun X' : {j : Fin n // j ∈ S} → Fin n → Bool =>
          Submodule.span (ZMod p)
            (Set.range (fun j : Fin m => (tritVec (Y j) : Fin n → ZMod p)) ∪
             Set.range (fun j : {j : Fin n // j ∈ S} => (signVec (X' j) : Fin n → ZMod p))) = V)).card : ℝ) /
          (2 : ℝ) ^ (n * S.card))) *
        (((Finset.univ.filter (fun b : Fin n → Bool => signVec b ∈ V)).card : ℝ) / (2 : ℝ) ^ n) ^ m =
        (∏ j : Fin m, tritVecWeight μ (Y j)) *
        (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m),
          (((Finset.univ.filter (fun X' : {j : Fin n // j ∈ S} → Fin n → Bool =>
            Submodule.span (ZMod p)
              (Set.range (fun j : Fin m => (tritVec (Y j) : Fin n → ZMod p)) ∪
               Set.range (fun j : {j : Fin n // j ∈ S} => (signVec (X' j) : Fin n → ZMod p))) = V)).card : ℝ) /
            (2 : ℝ) ^ (n * S.card)) *
          (((Finset.univ.filter (fun b : Fin n → Bool => signVec b ∈ V)).card : ℝ) / (2 : ℝ) ^ n) ^ m) := by
      rw [← Finset.mul_sum, mul_assoc, Finset.sum_mul]
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_
      (Finset.prod_nonneg fun j _ => tritVecWeight_nonneg hμ0 hμ1 (Y j))
    have hsub : Finset.univ.filter (fun X : Fin n → Fin n → Bool =>
        Submodule.span (ZMod p) (Set.range (fun i => (signVec (X i) : Fin n → ZMod p))) = V) ⊆
        ((Finset.univ : Finset (Fin n)).powersetCard (n - m)).biUnion (fun S =>
          Finset.univ.filter (fun X : Fin n → Fin n → Bool =>
            Submodule.span (ZMod p)
              (Set.range (fun j : Fin m => (tritVec (Y j) : Fin n → ZMod p)) ∪
               (fun i => (signVec (X i) : Fin n → ZMod p)) '' (S : Set (Fin n))) = V ∧
            ∀ j ∉ S, signVec (X j) ∈ V)) := by
      intro X hX
      have hXsp : Submodule.span (ZMod p) (Set.range (fun i => (signVec (X i) : Fin n → ZMod p))) = V :=
        (Finset.mem_filter.mp hX).2
      obtain ⟨S, hScard, hSsp⟩ :=
        exists_mixed_span hn hm V hdim (fun i => signVec (X i)) hXsp
          (fun j => tritVec (Y j)) hY.1 hY.2
      refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ X, hSsp, fun j _ => ?_⟩⟩
      rw [← hXsp]
      exact Submodule.subset_span ⟨j, rfl⟩
    have hcard_S : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m),
        (Finset.univ.filter (fun X : Fin n → Fin n → Bool =>
          Submodule.span (ZMod p)
            (Set.range (fun j : Fin m => (tritVec (Y j) : Fin n → ZMod p)) ∪
             (fun i => (signVec (X i) : Fin n → ZMod p)) '' (S : Set (Fin n))) = V ∧
          ∀ j ∉ S, signVec (X j) ∈ V)).card =
        (Finset.univ.filter (fun X' : {j : Fin n // j ∈ S} → Fin n → Bool =>
          Submodule.span (ZMod p)
            (Set.range (fun j : Fin m => (tritVec (Y j) : Fin n → ZMod p)) ∪
             Set.range (fun j : {j : Fin n // j ∈ S} => (signVec (X' j) : Fin n → ZMod p))) = V)).card *
        (Finset.univ.filter (fun b : Fin n → Bool => signVec b ∈ V)).card ^ m := by
      intro S hS
      have hScard : S.card = n - m := (Finset.mem_powersetCard.mp hS).2
      have hcompl_card : Fintype.card {j : Fin n // j ∉ S} = m := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hScard]
        omega
      let e := Equiv.piEquivPiSubtypeProd (fun j : Fin n => j ∈ S) (fun _ => Fin n → Bool)
      let Bfin : Finset (Fin n → Bool) := Finset.univ.filter (fun b => signVec b ∈ V)
      have hpi_card : (Fintype.piFinset (fun _ : {j : Fin n // j ∉ S} => Bfin)).card = Bfin.card ^ m := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hcompl_card]
      rw [← hpi_card, ← Finset.card_product]
      refine Finset.card_bij (fun X _ => e X) ?_ ?_ ?_
      · intro X hX
        rcases (Finset.mem_filter.mp hX).2 with ⟨h1, h2⟩
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Fintype.mem_piFinset.mpr fun j => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2 j.1 j.2⟩⟩
        convert h1 using 2
        ext v
        simp [e]
      · intro X₁ _ X₂ _ hEq
        exact e.injective hEq
      · rintro ⟨X₁, X₂⟩ hmem
        rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
        refine ⟨e.symm (X₁, X₂), ?_, e.apply_symm_apply _⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · have himg : (fun i => (signVec (e.symm (X₁, X₂) i) : Fin n → ZMod p)) '' (S : Set (Fin n)) =
              Set.range (fun j : {j : Fin n // j ∈ S} => (signVec (X₁ j) : Fin n → ZMod p)) := by
            ext v
            simp only [Set.mem_image, Finset.mem_coe, Set.mem_range, Subtype.exists]
            constructor
            · rintro ⟨i, hi, rfl⟩
              refine ⟨i, hi, ?_⟩
              simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, hi]
            · rintro ⟨i, hi, rfl⟩
              refine ⟨i, hi, ?_⟩
              simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, hi]
          rw [himg]
          exact (Finset.mem_filter.mp h1).2
        · intro j hj
          have hmem2 := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp h2 ⟨j, hj⟩)).2
          simpa [e, Equiv.piEquivPiSubtypeProd_symm_apply, hj] using hmem2
    have hcard_le : ((Finset.univ.filter (fun X : Fin n → Fin n → Bool =>
        Submodule.span (ZMod p) (Set.range (fun i => (signVec (X i) : Fin n → ZMod p))) = V)).card : ℝ) ≤
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m),
          ((Finset.univ.filter (fun X' : {j : Fin n // j ∈ S} → Fin n → Bool =>
            Submodule.span (ZMod p)
              (Set.range (fun j : Fin m => (tritVec (Y j) : Fin n → ZMod p)) ∪
               Set.range (fun j : {j : Fin n // j ∈ S} => (signVec (X' j) : Fin n → ZMod p))) = V)).card : ℝ) *
          ((Finset.univ.filter (fun b : Fin n → Bool => signVec b ∈ V)).card : ℝ) ^ m := by
      have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have h1r : ((Finset.univ.filter (fun X : Fin n → Fin n → Bool =>
          Submodule.span (ZMod p) (Set.range (fun i => (signVec (X i) : Fin n → ZMod p))) = V)).card : ℝ) ≤
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m),
            ((Finset.univ.filter (fun X : Fin n → Fin n → Bool =>
              Submodule.span (ZMod p)
                (Set.range (fun j : Fin m => (tritVec (Y j) : Fin n → ZMod p)) ∪
                 (fun i => (signVec (X i) : Fin n → ZMod p)) '' (S : Set (Fin n))) = V ∧
              ∀ j ∉ S, signVec (X j) ∈ V)).card : ℝ) := by
        exact_mod_cast h1
      refine h1r.trans_eq (Finset.sum_congr rfl fun S hS => ?_)
      exact_mod_cast hcard_S S hS
    calc
      ((Finset.univ.filter (fun X : Fin n → Fin n → Bool =>
          Submodule.span (ZMod p) (Set.range (fun i => (signVec (X i) : Fin n → ZMod p))) = V)).card : ℝ) /
        (2 : ℝ) ^ (n * n)
        ≤ (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m),
            ((Finset.univ.filter (fun X' : {j : Fin n // j ∈ S} → Fin n → Bool =>
              Submodule.span (ZMod p)
                (Set.range (fun j : Fin m => (tritVec (Y j) : Fin n → ZMod p)) ∪
                 Set.range (fun j : {j : Fin n // j ∈ S} => (signVec (X' j) : Fin n → ZMod p))) = V)).card : ℝ) *
            ((Finset.univ.filter (fun b : Fin n → Bool => signVec b ∈ V)).card : ℝ) ^ m) /
          (2 : ℝ) ^ (n * n) :=
          div_le_div_of_nonneg_right hcard_le (by positivity)
      _ = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m),
            (((Finset.univ.filter (fun X' : {j : Fin n // j ∈ S} → Fin n → Bool =>
              Submodule.span (ZMod p)
                (Set.range (fun j : Fin m => (tritVec (Y j) : Fin n → ZMod p)) ∪
                 Set.range (fun j : {j : Fin n // j ∈ S} => (signVec (X' j) : Fin n → ZMod p))) = V)).card : ℝ) /
              (2 : ℝ) ^ (n * S.card)) *
            (((Finset.univ.filter (fun b : Fin n → Bool => signVec b ∈ V)).card : ℝ) / (2 : ℝ) ^ n) ^ m := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun S hS => ?_
          have hScard : S.card = n - m := (Finset.mem_powersetCard.mp hS).2
          have hpow : (2 : ℝ) ^ (n * n) = (2 : ℝ) ^ (n * S.card) * ((2 : ℝ) ^ n) ^ m := by
            rw [hScard, ← pow_mul, ← pow_add]
            congr 1
            have : n * (n - m) + n * m = n * ((n - m) + m) := by ring
            rw [this, Nat.sub_add_cancel (by omega)]
          rw [hpow, div_pow]
          ring
  · simp only [hY, ↓reduceIte, zero_mul]
    refine mul_nonneg ?_ (pow_nonneg (by positivity) m)
    refine Finset.sum_nonneg fun S _ => ?_
    exact mul_nonneg (Finset.prod_nonneg fun j _ => tritVecWeight_nonneg hμ0 hμ1 (Y j)) (by positivity)

theorem prove_claim_3 : claim_3 := by
  classical
  intro ε₀ hε₀0 hε₀25 ε₁ hε₁0 δ hδ0
  by_cases hε₀8 : ε₀ < 1 / 8
  · obtain ⟨N₁, hN₁⟩ := prove_claim_5 ε₀ hε₀0 hε₀25 ε₁ hε₁0 (δ / 2) (by linarith)
    set Mconst : ℝ := max ε₁ ε₁⁻¹
    have hMpos : 0 < Mconst := lt_of_lt_of_le hε₁0 (le_max_left _ _)
    have hMge1 : 1 ≤ Mconst := by
      by_cases h1 : 1 ≤ ε₁
      · exact h1.trans (le_max_left _ _)
      · push Not at h1
        have : 1 ≤ ε₁⁻¹ := (one_le_inv₀ hε₁0).mpr h1.le
        exact this.trans (le_max_right _ _)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (Real.log Mconst / ((δ / 2) * Real.log 2))
    refine ⟨max (max N₁ N₂) 3, fun n hn p _ hp k hkn hkn2 hlow hhigh => ?_⟩
    set μ : ℝ := 1 / 4 - ε₀ / 100
    have hμ0 : 0 < μ := by simp only [μ]; linarith
    have hμ1 : μ < 1 / 4 := by simp only [μ]; linarith
    have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
    have hn1 : 1 ≤ n := by omega
    set m : ℕ := Nat.floor (ε₀ * (n : ℝ) / 100 + 1 / 2)
    have hm_le_r : (m : ℝ) ≤ ε₀ * (n : ℝ) / 100 + 1 / 2 := Nat.floor_le (by positivity)
    have hm_gt_r : ε₀ * (n : ℝ) / 100 - 1 / 2 < (m : ℝ) := by
      have := Nat.lt_floor_add_one (ε₀ * (n : ℝ) / 100 + 1 / 2)
      linarith
    have hm_le_nm1 : m ≤ n - 1 := by
      have : (m : ℝ) < (n : ℝ) - 1 := by
        have hn3r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        nlinarith
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub hn1
      rw [← hcast] at this
      exact_mod_cast this.le
    set U := (combGrassmannian n p k).filter (isUnexceptional n p μ ε₁)
    have hV_step : ∀ V ∈ U,
        probAV n p V ≤ (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) * ε₁ ^ m *
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m), probMixedSpan n p m μ S V := by
      intro V hVU
      have hV : V ∈ combGrassmannian n p k := (Finset.mem_filter.mp hVU).1
      have hunex : isUnexceptional n p μ ε₁ V := (Finset.mem_filter.mp hVU).2
      have h2 := two_lt_p_of_combGrassmannian hn1 hp hV
      have hV' := mem_combGrassmannian.mp hV
      have hBV_lb : (2 : ℝ) ^ (-((δ / 2) * (n : ℝ))) *
          ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁) ^ m ≤ probBVm n p μ m V :=
        hN₁ n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn) p hp k hkn hkn2 hlow hhigh V hV hunex
      have hprobX_ub : probXIn n p V ≤ (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) := by
        rw [probXIn_eq_card_cube_div h2.2]
        have hdiv : (((pmCube n p).filter (· ∈ V)).card : ℝ) / (2 : ℝ) ^ n ≤
            (2 : ℝ) ^ ((k : ℝ) / (n : ℝ)) / (2 : ℝ) ^ n :=
          div_le_div_of_nonneg_right hV'.2.2 (by positivity)
        have hrpow : (2 : ℝ) ^ ((k : ℝ) / (n : ℝ)) / (2 : ℝ) ^ n =
            (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) := by
          rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        rwa [hrpow] at hdiv
      have hprobX_nn : 0 ≤ probXIn n p V := by unfold probXIn; positivity
      have hprobAV_nn : 0 ≤ probAV n p V := by unfold probAV; positivity
      have hmixed_nn : 0 ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m),
          probMixedSpan n p m μ S V :=
        Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun Y _ =>
          mul_nonneg (Finset.prod_nonneg fun j _ => tritVecWeight_nonneg hμ0 hμ1 (Y j)) (by positivity)
      have hprod_le : probAV n p V *
          ((2 : ℝ) ^ (-((δ / 2) * (n : ℝ))) * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁) ^ m) ≤
          (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m), probMixedSpan n p m μ S V) *
          ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ))) ^ m := by
        calc
          probAV n p V *
              ((2 : ℝ) ^ (-((δ / 2) * (n : ℝ))) * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁) ^ m)
            ≤ probAV n p V * probBVm n p μ m V := mul_le_mul_of_nonneg_left hBV_lb hprobAV_nn
          _ ≤ (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m), probMixedSpan n p m μ S V) *
              (probXIn n p V) ^ m := probAV_mul_probBVm_le hn1 hm_le_nm1 hμ0 hμ1 V hV'.1.1
          _ ≤ (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m), probMixedSpan n p m μ S V) *
              ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ))) ^ m :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hprobX_nn hprobX_ub m) hmixed_nn
      have hden_pos : 0 < (2 : ℝ) ^ (-((δ / 2) * (n : ℝ))) *
          ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁) ^ m := by positivity
      have hdiv := (le_div_iff₀ hden_pos).mpr hprod_le
      refine hdiv.trans_eq ?_
      rw [div_pow, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      have h2ne : (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) ≠ 0 := by positivity
      have hdne : ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ))) ^ m ≠ 0 := by positivity
      have hene : ε₁ ^ m ≠ 0 := by positivity
      field_simp
    have hsum_U : ∑ V ∈ U, probAV n p V ≤ (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) * ε₁ ^ m * (2 : ℝ) ^ n := by
      calc
        ∑ V ∈ U, probAV n p V
          ≤ ∑ V ∈ U, (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) * ε₁ ^ m *
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m), probMixedSpan n p m μ S V :=
            Finset.sum_le_sum hV_step
        _ = (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) * ε₁ ^ m *
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m), ∑ V ∈ U, probMixedSpan n p m μ S V := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) * ε₁ ^ m *
              ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m), (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum fun S _ => sum_probMixedSpan_le_one hμ0 hμ1 S U
        _ ≤ (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) * ε₁ ^ m * (2 : ℝ) ^ n := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard,
              Finset.card_univ, Fintype.card_fin]
            exact_mod_cast Nat.choose_le_two_pow n (n - m)
    have hε₁_pow : ε₁ ^ m ≤ Mconst * ε₁ ^ (ε₀ * (n : ℝ) / 100) := by
      have h1 : ε₁ ^ m = ε₁ ^ ((m : ℝ) - ε₀ * (n : ℝ) / 100) * ε₁ ^ (ε₀ * (n : ℝ) / 100) := by
        rw [← Real.rpow_add hε₁0, ← Real.rpow_natCast]
        congr 1; ring
      rw [h1]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hε₁0 _).le
      have hdiff_le : (m : ℝ) - ε₀ * (n : ℝ) / 100 ≤ 1 := by linarith
      have hdiff_ge : -1 ≤ (m : ℝ) - ε₀ * (n : ℝ) / 100 := by linarith
      by_cases hε1 : 1 ≤ ε₁
      · calc
          ε₁ ^ ((m : ℝ) - ε₀ * (n : ℝ) / 100) ≤ ε₁ ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hε1 hdiff_le
          _ = ε₁ := Real.rpow_one ε₁
          _ ≤ Mconst := le_max_left _ _
      · push Not at hε1
        calc
          ε₁ ^ ((m : ℝ) - ε₀ * (n : ℝ) / 100) ≤ ε₁ ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hε₁0 hε1.le hdiff_ge
          _ = ε₁⁻¹ := Real.rpow_neg_one ε₁
          _ ≤ Mconst := le_max_right _ _
    have hM_le : Mconst ≤ (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) := by
      have hnN2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hgt : Real.log Mconst / ((δ / 2) * Real.log 2) < (n : ℝ) :=
        lt_of_lt_of_le hN₂ (by exact_mod_cast hnN2)
      have hlog_le : Real.log Mconst ≤ ((δ / 2) * (n : ℝ)) * Real.log 2 := by
        have := (div_lt_iff₀ (by positivity)).mp hgt
        linarith
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc
        Mconst = Real.exp (Real.log Mconst) := (Real.exp_log hMpos).symm
        _ ≤ Real.exp (Real.log 2 * ((δ / 2) * (n : ℝ))) :=
          Real.exp_le_exp.mpr (by linarith)
    calc
      ∑ V ∈ U, probAV n p V
        ≤ (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) * ε₁ ^ m * (2 : ℝ) ^ n := hsum_U
      _ ≤ (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) * (Mconst * ε₁ ^ (ε₀ * (n : ℝ) / 100)) * (2 : ℝ) ^ n := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε₁_pow (by positivity))
            (by positivity)
      _ ≤ (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) * ((2 : ℝ) ^ ((δ / 2) * (n : ℝ)) * ε₁ ^ (ε₀ * (n : ℝ) / 100)) *
            (2 : ℝ) ^ n := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hM_le (Real.rpow_pos_of_pos hε₁0 _).le)
              (by positivity))
            (by positivity)
      _ = (2 : ℝ) ^ (δ * (n : ℝ)) * (2 : ℝ) ^ n * ε₁ ^ (ε₀ * (n : ℝ) / 100) := by
          have h2add : (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) * (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) =
              (2 : ℝ) ^ (δ * (n : ℝ)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
          calc
            (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) *
                ((2 : ℝ) ^ ((δ / 2) * (n : ℝ)) * ε₁ ^ (ε₀ * (n : ℝ) / 100)) * (2 : ℝ) ^ n
              = ((2 : ℝ) ^ ((δ / 2) * (n : ℝ)) * (2 : ℝ) ^ ((δ / 2) * (n : ℝ))) *
                (2 : ℝ) ^ n * ε₁ ^ (ε₀ * (n : ℝ) / 100) := by ring
            _ = (2 : ℝ) ^ (δ * (n : ℝ)) * (2 : ℝ) ^ n * ε₁ ^ (ε₀ * (n : ℝ) / 100) := by rw [h2add]
  · push Not at hε₀8
    refine ⟨1, fun n hn p _ _ k _ hkn2 hlow _ => ?_⟩
    exfalso
    have hge1 : (1 : ℝ) ≤ (3 / 4 + 2 * ε₀) ^ n := one_le_pow₀ (by linarith)
    have hle1 : (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) ≤ 1 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hkn2r : (k : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast hkn2
      have hdiv : (k : ℝ) / (n : ℝ) ≤ (n : ℝ) := (div_le_iff₀ hn_pos).mpr hkn2r
      calc
        (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) ≤ (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 := Real.rpow_zero 2
    linarith

/-! ### Part 7: Proof of claim_8 (Lemma 7.2) and claim_9 (Lemma 7.4) -/

private noncomputable def ep (p : ℕ) (x : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℂ) / (p : ℂ)))

private lemma ep_int_eq {p : ℕ} [Fact p.Prime] (m : ℤ) :
    ep p (m : ZMod p) = Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) / (p : ℂ))) := by
  unfold ep
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hdvd : (p : ℤ) ∣ (((m : ZMod p).val : ℤ) - m) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp [ZMod.natCast_zmod_val]
  rcases hdvd with ⟨q, hq⟩
  have hdiff : ((((m : ZMod p).val : ℂ) / (p : ℂ)) - ((m : ℂ) / (p : ℂ))) = (q : ℂ) := by
    rw [← sub_div]
    have hqc : (((m : ZMod p).val : ℂ) - (m : ℂ)) = (p : ℂ) * (q : ℂ) := by exact_mod_cast hq
    rw [hqc, mul_div_cancel_left₀ _ hp0]
  have harg : 2 * Real.pi * Complex.I * (((m : ZMod p).val : ℂ) / (p : ℂ)) =
      2 * Real.pi * Complex.I * ((m : ℂ) / (p : ℂ)) + (q : ℂ) * (2 * Real.pi * Complex.I) := by
    calc
      2 * Real.pi * Complex.I * (((m : ZMod p).val : ℂ) / (p : ℂ))
        = 2 * Real.pi * Complex.I * ((m : ℂ) / (p : ℂ) + (q : ℂ)) := by rw [← hdiff]; ring
      _ = 2 * Real.pi * Complex.I * ((m : ℂ) / (p : ℂ)) + (q : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma ep_zero {p : ℕ} [Fact p.Prime] : ep p 0 = 1 := by
  unfold ep
  simp

private lemma ep_add {p : ℕ} [Fact p.Prime] (x y : ZMod p) :
    ep p (x + y) = ep p x * ep p y := by
  have hxy : x + y = (((x.val : ℤ) + (y.val : ℤ) : ℤ) : ZMod p) := by
    rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hxy, ep_int_eq]
  unfold ep
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma ep_sum {ι : Type*} {p : ℕ} [Fact p.Prime] (s : Finset ι) (f : ι → ZMod p) :
    ep p (∑ i ∈ s, f i) = ∏ i ∈ s, ep p (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [ep_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ep_add, ih]

private lemma ep_neg {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    ep p (-x) = (ep p x)⁻¹ := by
  have h := ep_add x (-x)
  rw [add_neg_cancel, ep_zero] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private lemma star_ep {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    starRingEnd ℂ (ep p x) = ep p (-x) := by
  have hx : -x = Int.cast (R := ZMod p) (-(x.val : ℤ)) := by
    rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hx, ep_int_eq]
  unfold ep
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_div₀, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I,
    Int.cast_neg, Int.cast_natCast]
  ring

private lemma norm_ep {p : ℕ} [Fact p.Prime] (x : ZMod p) : ‖ep p x‖ = 1 := by
  unfold ep
  have h : 2 * Real.pi * Complex.I * ((x.val : ℂ) / (p : ℂ)) =
      ((2 * Real.pi * (x.val : ℝ) / (p : ℝ)) : ℝ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma ep_re {p : ℕ} (x : ZMod p) :
    (ep p x).re = Real.cos (2 * Real.pi * (x.val : ℝ) / (p : ℝ)) := by
  unfold ep
  have h : 2 * Real.pi * Complex.I * ((x.val : ℂ) / (p : ℂ)) =
      ((2 * Real.pi * (x.val : ℝ) / (p : ℝ)) : ℝ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_re]

private lemma ep_add_neg {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    ep p x + ep p (-x) = ((2 * Real.cos (2 * Real.pi * (x.val : ℝ) / (p : ℝ)) : ℝ) : ℂ) := by
  rw [← star_ep, Complex.add_conj, ep_re]

private lemma ep_one_ne_one {p : ℕ} [Fact p.Prime] : ep p 1 ≠ 1 := by
  intro h
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h1val : (1 : ZMod p).val = 1 := ZMod.val_one p
  have hre : (ep p 1).re = 1 := by rw [h]; simp
  rw [ep_re, h1val, Nat.cast_one, mul_one] at hre
  have hlt1 : Real.cos (2 * Real.pi / (p : ℝ)) < 1 := by
    have h0 : 0 < 2 * Real.pi / (p : ℝ) := by positivity
    have h2pi : 2 * Real.pi / (p : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ (by positivity)]
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge2
      nlinarith [Real.pi_pos]
    have hlt : Real.cos (2 * Real.pi / (p : ℝ)) < Real.cos 0 :=
      Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_refl 0, Real.pi_pos.le⟩)
        (Set.mem_Icc.mpr ⟨h0.le, h2pi⟩) h0
    simpa using hlt
  linarith

private lemma sum_ep_mul {p : ℕ} [Fact p.Prime] (z : ZMod p) :
    ∑ ξ : ZMod p, ep p (z * ξ) = if z = 0 then (p : ℂ) else 0 := by
  by_cases hz : z = 0
  · subst hz
    simp [ep_zero]
  · simp only [hz, ↓reduceIte]
    have hshift : ∑ ξ : ZMod p, ep p (z * ξ) = ep p 1 * ∑ ξ : ZMod p, ep p (z * ξ) := by
      rw [Finset.mul_sum]
      let e : ZMod p ≃ ZMod p := Equiv.addRight z⁻¹
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      simp only [e, Equiv.coe_addRight, mul_add, mul_inv_cancel₀ hz, ep_add, mul_comm]
    have hsub : (ep p 1 - 1) * ∑ ξ : ZMod p, ep p (z * ξ) = 0 := by
      rw [sub_mul, one_mul, ← hshift, sub_self]
    rcases mul_eq_zero.mp hsub with h1 | h2
    · exact absurd (sub_eq_zero.mp h1) ep_one_ne_one
    · exact h2

private lemma probXIn_le_avg_specF {n p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (V : Submodule (ZMod p) (Fin n → ZMod p)) (a : Fin n → ZMod p)
    (hV : ∀ x : Fin n → ZMod p, x ∈ V ↔ ∑ j : Fin n, x j * a j = 0) :
    probXIn n p V ≤ (1 / (p : ℝ)) * ∑ ξ : ZMod p, specF a ξ := by
  classical
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hind : ∀ b : Fin n → Bool,
      ((if signVec (p := p) b ∈ V then (1 : ℂ) else 0)) =
        (p : ℂ)⁻¹ * ∑ ξ : ZMod p, ∏ j : Fin n, ep p (signVec b j * a j * ξ) := by
    intro b
    have hprod : ∀ ξ : ZMod p, ∏ j : Fin n, ep p (signVec b j * a j * ξ) =
        ep p ((∑ j : Fin n, signVec b j * a j) * ξ) := by
      intro ξ
      rw [Finset.sum_mul]
      induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
      | empty => simp [ep_zero]
      | cons j s hj ih =>
        rw [Finset.prod_cons, Finset.sum_cons, ep_add, ih]
    simp_rw [hprod, sum_ep_mul, hV]
    split_ifs <;> simp [inv_mul_cancel₀ hp0]
  have hsum_c : (((Finset.univ.filter (fun b : Fin n → Bool => signVec b ∈ V)).card : ℝ) : ℂ) =
      (p : ℂ)⁻¹ * ∑ ξ : ZMod p,
        ∏ j : Fin n, ((2 * Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)) : ℝ) : ℂ) := by
    have h1 : (((Finset.univ.filter (fun b : Fin n → Bool => signVec b ∈ V)).card : ℝ) : ℂ) =
        ∑ b : Fin n → Bool, if signVec (p := p) b ∈ V then (1 : ℂ) else 0 := by
      simp [Finset.sum_boole]
    rw [h1]
    simp_rw [hind]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun ξ _ => ?_
    have hps := (Fintype.prod_sum (fun (j : Fin n) (b : Bool) =>
      ep p ((if b then (1 : ZMod p) else -1) * a j * ξ))).symm
    change (∑ x : Fin n → Bool, ∏ j : Fin n,
      ep p ((if x j then (1 : ZMod p) else -1) * a j * ξ)) = _
    rw [hps]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul, neg_mul]
    exact ep_add_neg (a j * ξ)
  have hprob_eq : probXIn n p V =
      (1 / (p : ℝ)) * ∑ ξ : ZMod p,
        ∏ j : Fin n, Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)) := by
    have hre := congrArg Complex.re hsum_c
    simp only [Complex.ofReal_re] at hre
    have hre_rhs : ((p : ℂ)⁻¹ * ∑ ξ : ZMod p,
        ∏ j : Fin n, ((2 * Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)) : ℝ) : ℂ)).re =
        (p : ℝ)⁻¹ * ∑ ξ : ZMod p,
          (2 : ℝ) ^ n * ∏ j : Fin n, Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)) := by
      have hcast : ∀ ξ : ZMod p,
          (∏ j : Fin n, ((2 * Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)) : ℝ) : ℂ)) =
          (((2 : ℝ) ^ n * ∏ j : Fin n, Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)) : ℝ) : ℂ) := by
        intro ξ
        rw [← Complex.ofReal_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      simp_rw [hcast, ← Complex.ofReal_sum]
      have hpinv : (p : ℂ)⁻¹ = (((p : ℝ)⁻¹ : ℝ) : ℂ) := by simp
      rw [hpinv, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre_rhs] at hre
    unfold probXIn
    rw [hre, ← Finset.mul_sum]
    have h2pos : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
  rw [hprob_eq]
  have habs : (1 / (p : ℝ)) * ∑ ξ : ZMod p,
      ∏ j : Fin n, Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)) ≤
      (1 / (p : ℝ)) * ∑ ξ : ZMod p,
        ∏ j : Fin n, |Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ))| := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => ?_) (by positivity)
    calc
      ∏ j : Fin n, Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ))
        ≤ |∏ j : Fin n, Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ))| := le_abs_self _
      _ = ∏ j : Fin n, |Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ))| := Finset.abs_prod _ _
  refine habs.trans_eq ?_
  congr 1
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  let e2 : ZMod p ≃ ZMod p := Equiv.mulLeft₀ (2 : ZMod p)⁻¹ (inv_ne_zero h2ne0)
  rw [← Equiv.sum_comp e2]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  unfold specF
  refine Finset.prod_congr rfl fun j _ => ?_
  set u : ZMod p := a j * e2 ξ
  have h2u : 2 * u = a j * ξ := by
    simp only [u, e2, Equiv.mulLeft₀_apply]
    have : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne0
    linear_combination (a j * ξ) * this
  have hdvd : (p : ℤ) ∣ ((2 * (u.val : ℤ)) - ((a j * ξ).val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp [ZMod.natCast_zmod_val, h2u]
  rcases hdvd with ⟨q, hq⟩
  have hang : 2 * Real.pi * (u.val : ℝ) / (p : ℝ) =
      (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)) / 2 + (q : ℝ) * Real.pi := by
    have hqr : 2 * (u.val : ℝ) - ((a j * ξ).val : ℝ) = (p : ℝ) * (q : ℝ) := by exact_mod_cast hq
    have hpne : (p : ℝ) ≠ 0 := hp_pos.ne'
    field_simp
    nlinarith
  have hcos_abs : |Real.cos (2 * Real.pi * (u.val : ℝ) / (p : ℝ))| =
      |Real.cos ((2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)) / 2)| := by
    rw [hang, Real.cos_add_int_mul_pi]
    simp [abs_mul, abs_neg_one_pow]
  rw [hcos_abs, ← Real.sqrt_sq_eq_abs, Real.cos_sq]
  congr 1
  have h2x : 2 * ((2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)) / 2) =
      2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ) := by ring
  rw [h2x]
  ring

private lemma probYIn_eq_avg_specG {n p : ℕ} [Fact p.Prime] (μ : ℝ)
    (V : Submodule (ZMod p) (Fin n → ZMod p)) (a : Fin n → ZMod p)
    (hV : ∀ x : Fin n → ZMod p, x ∈ V ↔ ∑ j : Fin n, x j * a j = 0) :
    probYIn n p μ V = (1 / (p : ℝ)) * ∑ ξ : ZMod p, specG a μ ξ := by
  classical
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hind : ∀ y : Fin n → Fin 3,
      (if tritVec (p := p) y ∈ V then (tritVecWeight μ y : ℂ) else 0) =
        (p : ℂ)⁻¹ * ∑ ξ : ZMod p,
          ∏ j : Fin n, ((tritWeight μ (y j) : ℂ) * ep p (tritVal p (y j) * a j * ξ)) := by
    intro y
    have hprod : ∀ ξ : ZMod p,
        ∏ j : Fin n, ((tritWeight μ (y j) : ℂ) * ep p (tritVal p (y j) * a j * ξ)) =
        (tritVecWeight μ y : ℂ) * ep p ((∑ j : Fin n, tritVec y j * a j) * ξ) := by
      intro ξ
      rw [Finset.prod_mul_distrib]
      congr 1
      · unfold tritVecWeight
        exact (Complex.ofReal_prod _ _).symm
      · rw [Finset.sum_mul]
        induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
        | empty => simp [ep_zero]
        | cons j s hj ih =>
          rw [Finset.prod_cons, Finset.sum_cons, ep_add, ih]
          rfl
    simp_rw [hprod, ← Finset.mul_sum, sum_ep_mul, hV]
    split_ifs with h
    · rw [← mul_assoc, mul_comm (p : ℂ)⁻¹, mul_assoc, inv_mul_cancel₀ hp0, mul_one]
    · simp
  have hsum_c : (probYIn n p μ V : ℂ) =
      (p : ℂ)⁻¹ * ∑ ξ : ZMod p, (specG a μ ξ : ℂ) := by
    have h1 : (probYIn n p μ V : ℂ) =
        ∑ y : Fin n → Fin 3, if tritVec (p := p) y ∈ V then (tritVecWeight μ y : ℂ) else 0 := by
      unfold probYIn
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
    rw [h1]
    simp_rw [hind]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun ξ _ => ?_
    have hps := (Fintype.prod_sum (fun (j : Fin n) (t : Fin 3) =>
      (tritWeight μ t : ℂ) * ep p (tritVal p t * a j * ξ))).symm
    rw [hps]
    unfold specG
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_three]
    simp only [tritWeight, tritVal, zero_mul, ep_zero, mul_one, one_mul, neg_mul]
    have hsum2 : ((μ / 2 : ℝ) : ℂ) * ep p (a j * ξ) + ((μ / 2 : ℝ) : ℂ) * ep p (-(a j * ξ)) =
        ((μ / 2 : ℝ) : ℂ) * (ep p (a j * ξ) + ep p (-(a j * ξ))) := by ring
    rw [add_assoc, hsum2, ep_add_neg]
    push_cast
    ring
  have hre := congrArg Complex.re hsum_c
  simp only [Complex.ofReal_re] at hre
  rw [hre]
  have hpinv : (p : ℂ)⁻¹ = (((p : ℝ)⁻¹ : ℝ) : ℂ) := by simp
  rw [← Complex.ofReal_sum, hpinv, ← Complex.ofReal_mul, Complex.ofReal_re, one_div]

private lemma distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

private lemma distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := abs_sub_round x

private lemma distInt_le_abs_sub_int (x : ℝ) (m : ℤ) : distInt x ≤ |x - (m : ℝ)| := by
  unfold distInt
  have h1 := abs_sub_round x
  by_cases h : round x = m
  · rw [h]
  · have hge1 : (1 : ℝ) ≤ |(round x : ℝ) - (m : ℝ)| := by
      have hne : round x - m ≠ 0 := sub_ne_zero.mpr h
      have h1z : 1 ≤ |round x - m| := Int.one_le_abs hne
      exact_mod_cast h1z
    have htri : |(round x : ℝ) - (m : ℝ)| ≤ |x - (round x : ℝ)| + |x - (m : ℝ)| := by
      have : (round x : ℝ) - (m : ℝ) = -(x - (round x : ℝ)) + (x - (m : ℝ)) := by ring
      rw [this]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    linarith

private lemma distInt_add_int (x : ℝ) (m : ℤ) : distInt (x + (m : ℝ)) = distInt x := by
  apply le_antisymm
  · have h := distInt_le_abs_sub_int (x + (m : ℝ)) (round x + m)
    push_cast at h
    have heq : x + (m : ℝ) - ((round x : ℝ) + (m : ℝ)) = x - (round x : ℝ) := by ring
    rw [heq] at h
    exact h
  · have h := distInt_le_abs_sub_int x (round (x + (m : ℝ)) - m)
    push_cast at h
    have heq : x - ((round (x + (m : ℝ)) : ℝ) - (m : ℝ)) =
        (x + (m : ℝ)) - (round (x + (m : ℝ)) : ℝ) := by ring
    rw [heq] at h
    exact h

private lemma distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  apply le_antisymm
  · have h := distInt_le_abs_sub_int (-x) (-round x)
    push_cast at h
    have heq : -x - -((round x : ℝ)) = -(x - (round x : ℝ)) := by ring
    rw [heq, abs_neg] at h
    exact h
  · have h := distInt_le_abs_sub_int x (-round (-x))
    push_cast at h
    have heq : x - -((round (-x) : ℝ)) = -((-x) - (round (-x) : ℝ)) := by ring
    rw [heq, abs_neg] at h
    exact h

private lemma distInt_add_le (x y : ℝ) : distInt (x + y) ≤ distInt x + distInt y := by
  have h := distInt_le_abs_sub_int (x + y) (round x + round y)
  push_cast at h
  have hsplit : x + y - ((round x : ℝ) + (round y : ℝ)) = (x - (round x : ℝ)) + (y - (round y : ℝ)) := by
    ring
  rw [hsplit] at h
  exact h.trans (abs_add_le _ _)

private lemma distInt_zmod_add_le {p : ℕ} [Fact p.Prime] (u v : ZMod p) :
    distInt (((u + v).val : ℝ) / (p : ℝ)) ≤
      distInt ((u.val : ℝ) / (p : ℝ)) + distInt ((v.val : ℝ) / (p : ℝ)) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hdvd : (p : ℤ) ∣ (((u + v).val : ℤ) - ((u.val : ℤ) + (v.val : ℤ))) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp
  rcases hdvd with ⟨q, hq⟩
  have heq : ((u + v).val : ℝ) / (p : ℝ) =
      ((u.val : ℝ) / (p : ℝ) + (v.val : ℝ) / (p : ℝ)) + (q : ℝ) := by
    have hqr : ((u + v).val : ℝ) - ((u.val : ℝ) + (v.val : ℝ)) = (p : ℝ) * (q : ℝ) := by
      exact_mod_cast hq
    field_simp
    linarith
  rw [heq, distInt_add_int]
  exact distInt_add_le _ _

private lemma cos_two_pi_eq_sub_two_sin_sq (x : ℝ) :
    Real.cos (2 * Real.pi * x) = 1 - 2 * (Real.sin (Real.pi * distInt x)) ^ 2 := by
  have hshift : 2 * Real.pi * x = 2 * Real.pi * (x - (round x : ℝ)) + (round x : ℝ) * (2 * Real.pi) := by
    ring
  rw [hshift, Real.cos_add_int_mul_two_pi]
  have h1 : 2 * Real.pi * (x - (round x : ℝ)) = 2 * (Real.pi * (x - (round x : ℝ))) := by ring
  rw [h1, Real.cos_two_mul']
  have hsq : (Real.sin (Real.pi * (x - (round x : ℝ)))) ^ 2 =
      (Real.sin (Real.pi * distInt x)) ^ 2 := by
    unfold distInt
    rcases le_or_gt 0 (x - (round x : ℝ)) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, mul_neg, Real.sin_neg, neg_sq]
  rw [hsq]
  have hcs := Real.sin_sq_add_cos_sq (Real.pi * (x - (round x : ℝ)))
  rw [hsq] at hcs
  linarith

private lemma cos_le_one_sub_eight_sq (x : ℝ) :
    Real.cos (2 * Real.pi * x) ≤ 1 - 8 * (distInt x) ^ 2 := by
  rw [cos_two_pi_eq_sub_two_sin_sq]
  have ht0 : 0 ≤ distInt x := distInt_nonneg x
  have ht1 : distInt x ≤ 1 / 2 := distInt_le_half x
  have hsin : 2 * distInt x ≤ Real.sin (Real.pi * distInt x) := by
    have h := Real.mul_le_sin (show 0 ≤ Real.pi * distInt x by positivity)
      (show Real.pi * distInt x ≤ Real.pi / 2 by nlinarith [Real.pi_pos])
    have hmul : (2 / Real.pi) * (Real.pi * distInt x) = 2 * distInt x := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp
    linarith
  have hsq : (2 * distInt x) ^ 2 ≤ (Real.sin (Real.pi * distInt x)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hsin 2
  nlinarith

private lemma one_sub_100_sq_le_cos (x : ℝ) :
    1 - 100 * (distInt x) ^ 2 ≤ Real.cos (2 * Real.pi * x) := by
  rw [cos_two_pi_eq_sub_two_sin_sq]
  have hsin : |Real.sin (Real.pi * distInt x)| ≤ |Real.pi * distInt x| :=
    Real.abs_sin_le_abs
  have hsq : (Real.sin (Real.pi * distInt x)) ^ 2 ≤ (Real.pi * distInt x) ^ 2 := by
    rw [← sq_abs (Real.sin _), ← sq_abs (Real.pi * distInt x)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi_sq : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos]
  nlinarith [sq_nonneg (distInt x)]

private lemma specF_le_exp_neg_two_sum {n p : ℕ} (a : Fin n → ZMod p) (ξ : ZMod p) :
    specF a ξ ≤ Real.exp (-2 * ∑ j : Fin n, (distInt (((a j * ξ).val : ℝ) / (p : ℝ))) ^ 2) := by
  unfold specF
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun j _ => Real.sqrt_nonneg _) fun j _ => ?_
  set t : ℝ := distInt (((a j * ξ).val : ℝ) / (p : ℝ))
  have hcos : Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)) ≤ 1 - 8 * t ^ 2 := by
    have harg : 2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ) =
        2 * Real.pi * (((a j * ξ).val : ℝ) / (p : ℝ)) := by ring
    rw [harg]
    exact cos_le_one_sub_eight_sq _
  have h1 : 1 / 2 + 1 / 2 * Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)) ≤
      Real.exp (-4 * t ^ 2) := by
    have hlin : 1 / 2 + 1 / 2 * Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)) ≤
        1 - 4 * t ^ 2 := by linarith
    exact hlin.trans (by linarith [Real.add_one_le_exp (-4 * t ^ 2)])
  calc
    Real.sqrt (1 / 2 + 1 / 2 * Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)))
      ≤ Real.sqrt (Real.exp (-4 * t ^ 2)) := Real.sqrt_le_sqrt h1
    _ = Real.exp (-2 * t ^ 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
        congr 1; ring

private lemma exp_neg_16_sum_le_specG {n p : ℕ} (a : Fin n → ZMod p)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 4) (ξ : ZMod p) :
    Real.exp (-16 * ∑ j : Fin n, (distInt (((a j * ξ).val : ℝ) / (p : ℝ))) ^ 2) ≤
      specG a μ ξ := by
  unfold specG
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) fun j _ => ?_
  set t : ℝ := distInt (((a j * ξ).val : ℝ) / (p : ℝ))
  have harg : 2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ) =
      2 * Real.pi * (((a j * ξ).val : ℝ) / (p : ℝ)) := by ring
  rw [harg, cos_two_pi_eq_sub_two_sin_sq]
  set u : ℝ := 2 * μ * (Real.sin (Real.pi * t)) ^ 2
  have hrew : (1 - μ) + μ * (1 - 2 * (Real.sin (Real.pi * t)) ^ 2) = 1 - u := by
    simp only [u]; ring
  rw [hrew]
  have hu0 : 0 ≤ u := by simp only [u]; positivity
  have hu_half : u ≤ 1 / 2 := by
    have hsin1 : (Real.sin (Real.pi * t)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    simp only [u]; nlinarith
  have hu_le : u ≤ 8 * t ^ 2 := by
    have hsin : |Real.sin (Real.pi * t)| ≤ |Real.pi * t| := Real.abs_sin_le_abs
    have hsq : (Real.sin (Real.pi * t)) ^ 2 ≤ (Real.pi * t) ^ 2 := by
      rw [← sq_abs (Real.sin _), ← sq_abs (Real.pi * t)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    have hpi_sq : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
    simp only [u]
    nlinarith [sq_nonneg t]
  have h1mu_pos : 0 < 1 - u := by linarith
  have hexp_u : Real.exp (-2 * u) ≤ 1 - u := by
    have hratio : u / (1 - u) ≤ 2 * u := by
      rw [div_le_iff₀ h1mu_pos]
      nlinarith
    have h1 : (1 - u)⁻¹ ≤ Real.exp (2 * u) := by
      have hinv : (1 - u)⁻¹ = 1 + u / (1 - u) := by field_simp; ring
      rw [hinv]
      have hle1 : 1 + u / (1 - u) ≤ Real.exp (u / (1 - u)) := by
        linarith [Real.add_one_le_exp (u / (1 - u))]
      exact hle1.trans (Real.exp_le_exp.mpr hratio)
    have h2 := inv_anti₀ (inv_pos.mpr h1mu_pos) h1
    rw [inv_inv, ← Real.exp_neg] at h2
    simpa [neg_mul] using h2
  exact (Real.exp_le_exp.mpr (by linarith)).trans hexp_u

private lemma specF_neg {n p : ℕ} [Fact p.Prime] (a : Fin n → ZMod p) (ξ : ZMod p) :
    specF a (-ξ) = specF a ξ := by
  unfold specF
  refine Finset.prod_congr rfl fun j _ => ?_
  have harg1 : 2 * Real.pi * ((a j * -ξ).val : ℝ) / (p : ℝ) =
      2 * Real.pi * (((a j * -ξ).val : ℝ) / (p : ℝ)) := by ring
  have harg2 : 2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ) =
      2 * Real.pi * (((a j * ξ).val : ℝ) / (p : ℝ)) := by ring
  rw [harg1, harg2, cos_two_pi_eq_sub_two_sin_sq, cos_two_pi_eq_sub_two_sin_sq]
  have hdist : distInt (((a j * -ξ).val : ℝ) / (p : ℝ)) =
      distInt (((a j * ξ).val : ℝ) / (p : ℝ)) := by
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hdvd : (p : ℤ) ∣ (((a j * -ξ).val : ℤ) + ((a j * ξ).val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp [mul_neg]
    rcases hdvd with ⟨q, hq⟩
    have heq : ((a j * -ξ).val : ℝ) / (p : ℝ) = -(((a j * ξ).val : ℝ) / (p : ℝ)) + (q : ℝ) := by
      have hqr : ((a j * -ξ).val : ℝ) + ((a j * ξ).val : ℝ) = (p : ℝ) * (q : ℝ) := by
        exact_mod_cast hq
      have heq1 : ((a j * -ξ).val : ℝ) = -((a j * ξ).val : ℝ) + (p : ℝ) * (q : ℝ) := by linarith
      rw [heq1, add_div, mul_div_cancel_left₀ _ hp0, neg_div]
    rw [heq, distInt_add_int, distInt_neg]
  rw [hdist]

private lemma spectrum_symm {n p : ℕ} [Fact p.Prime] (a : Fin n → ZMod p) (ε₂ : ℝ) :
    -(spectrum a ε₂) = spectrum a ε₂ := by
  ext ξ
  simp only [Finset.mem_neg, spectrum, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [specF_neg]
  · intro h
    exact ⟨-ξ, by rwa [specF_neg], neg_neg ξ⟩

private lemma specF_nonneg {n p : ℕ} (a : Fin n → ZMod p) (ξ : ZMod p) : 0 ≤ specF a ξ :=
  Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _

private lemma specF_le_one {n p : ℕ} (a : Fin n → ZMod p) (ξ : ZMod p) : specF a ξ ≤ 1 := by
  unfold specF
  refine Finset.prod_le_one₀ (fun j _ => Real.sqrt_nonneg _) fun j _ => ?_
  have hcos := Real.cos_le_one (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ))
  calc
    Real.sqrt (1 / 2 + 1 / 2 * Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)))
      ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
    _ = 1 := Real.sqrt_one

private lemma specG_nonneg {n p : ℕ} (a : Fin n → ZMod p) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 4)
    (ξ : ZMod p) : 0 ≤ specG a μ ξ :=
  Finset.prod_nonneg fun j _ => by
    have := Real.neg_one_le_cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ))
    nlinarith

private lemma specG_le_one {n p : ℕ} (a : Fin n → ZMod p) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 4)
    (ξ : ZMod p) : specG a μ ξ ≤ 1 :=
  Finset.prod_le_one₀ (fun j _ => by
    have := Real.neg_one_le_cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ))
    nlinarith) fun j _ => by
    have := Real.cos_le_one (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ))
    nlinarith

theorem prove_claim_8 : claim_8 := by
  classical
  intro ε₀ hε₀0 hε₀25 ε₁ hε₁0
  set μ : ℝ := 1 / 4 - ε₀ / 100
  have hμ0 : 0 < μ := by simp only [μ]; linarith
  have hμ1 : μ < 1 / 4 := by simp only [μ]; linarith
  have h1m4μ : 1 - 4 * μ = ε₀ / 25 := by simp only [μ]; ring
  set ε₂_max : ℝ := min (1 / 2) ((ε₁ / 2) ^ (25 / ε₀))
  have hε₂max_pos : 0 < ε₂_max := lt_min (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
  refine ⟨ε₂_max, hε₂max_pos, fun ε₂ hε₂0 hε₂lt => ?_⟩
  have hε₂_half : ε₂ < 1 / 2 := lt_of_lt_of_le hε₂lt (min_le_left _ _)
  have hε₂_lt1 : ε₂ < 1 := by linarith
  have hε₂_pow : ε₂ ^ (1 - 4 * μ) < ε₁ / 2 := by
    rw [h1m4μ]
    have hlt := lt_of_lt_of_le hε₂lt (min_le_right _ _)
    have hpow := Real.rpow_lt_rpow hε₂0.le hlt (show 0 < ε₀ / 25 by positivity)
    rw [← Real.rpow_mul (by positivity)] at hpow
    have hexp : 25 / ε₀ * (ε₀ / 25) = 1 := by field_simp
    simpa [hexp] using hpow
  set c128 : ℝ := Real.exp (-128 * Real.log (ε₂⁻¹))
  have hc128_pos : 0 < c128 := Real.exp_pos _
  set C₁ : ℝ := 4 * c128⁻¹ * ε₁⁻¹
  set C₂ : ℝ := (ε₁ * ε₂)⁻¹
  set C₀ : ℝ := max (max (max C₁ C₂) (C₁ * C₂)) 4
  set C : ℕ := Nat.ceil C₀
  have hC_ge_C₀ : C₀ ≤ (C : ℝ) := Nat.le_ceil C₀
  have hC1_le : C₁ ≤ (C : ℝ) := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hC_ge_C₀
  have hC2_le : C₂ ≤ (C : ℝ) := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hC_ge_C₀
  have hC12_le : C₁ * C₂ ≤ (C : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hC_ge_C₀
  have hC4_le : (4 : ℝ) ≤ (C : ℝ) := le_trans (le_max_right _ _) hC_ge_C₀
  have hCge1 : 1 ≤ C := by
    have : (1 : ℝ) ≤ (C : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨C, hCge1, fun n hn p _ hp dnum hd1 hd2 V a hV hexcep hVa => ?_⟩
  have h2 := two_lt_p_of_combGrassmannian hn hp hV
  have hV' := mem_combGrassmannian.mp hV
  set dpm : ℝ := (dnum : ℝ) / (n : ℝ)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hprobX_ub : probXIn n p V ≤ (2 : ℝ) ^ (-((n : ℝ) - dpm)) := by
    rw [probXIn_eq_card_cube_div h2.2]
    have hdiv : (((pmCube n p).filter (· ∈ V)).card : ℝ) / (2 : ℝ) ^ n ≤
        (2 : ℝ) ^ dpm / (2 : ℝ) ^ n :=
      div_le_div_of_nonneg_right hV'.2.2 (by positivity)
    have heq : (2 : ℝ) ^ dpm / (2 : ℝ) ^ n = (2 : ℝ) ^ (-((n : ℝ) - dpm)) := by
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    rwa [heq] at hdiv
  have hprobX_lb : (1 / 2 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) - dpm)) < probXIn n p V := by
    rw [probXIn_eq_card_cube_div h2.2]
    have hdiv : (2 : ℝ) ^ (dpm - 1 / (n : ℝ)) / (2 : ℝ) ^ n <
        (((pmCube n p).filter (· ∈ V)).card : ℝ) / (2 : ℝ) ^ n :=
      div_lt_div_of_pos_right hV'.2.1 (by positivity)
    have h2inv : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / (n : ℝ))) := by
      have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ hn1r (by linarith)
      calc
        (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (-(1 / (n : ℝ))) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have heq : (2 : ℝ) ^ (dpm - 1 / (n : ℝ)) / (2 : ℝ) ^ n =
        (2 : ℝ) ^ (-(1 / (n : ℝ))) * (2 : ℝ) ^ (-((n : ℝ) - dpm)) := by
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    rw [heq] at hdiv
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h2inv (by positivity)) hdiv
  have hprobY_ub : probYIn n p μ V ≤ ε₁⁻¹ * (2 : ℝ) ^ (-((n : ℝ) - dpm)) := by
    have hex : ε₁ * probYIn n p μ V ≤ probXIn n p V := hexcep
    have hle := hex.trans hprobX_ub
    calc
      probYIn n p μ V = ε₁⁻¹ * (ε₁ * probYIn n p μ V) := by field_simp
      _ ≤ ε₁⁻¹ * (2 : ℝ) ^ (-((n : ℝ) - dpm)) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hε₁0.le)
  have hf_le_g : ∀ ξ : ZMod p, specF a ξ ≤ specG a μ ξ := fun ξ => by
    have h1 := prove_claim_7 n p hp a μ hμ0 hμ1 ξ
    have h2' : (specG a μ ξ) ^ (1 / (4 * μ)) ≤ (specG a μ ξ) ^ (1 : ℝ) := by
      by_cases hg0 : specG a μ ξ = 0
      · rw [hg0, Real.zero_rpow (by positivity), Real.zero_rpow one_ne_zero]
      · have hg_pos : 0 < specG a μ ξ := lt_of_le_of_ne (specG_nonneg a hμ0 hμ1 ξ) (Ne.symm hg0)
        exact Real.rpow_le_rpow_of_exponent_ge hg_pos (specG_le_one a hμ0 hμ1 ξ)
          (by rw [le_div_iff₀ (by positivity)]; linarith)
    simpa using h1.trans h2'
  have hf4μ_le_g : ∀ ξ : ZMod p, (specF a ξ) ^ (4 * μ) ≤ specG a μ ξ := fun ξ => by
    have h1 := prove_claim_7 n p hp a μ hμ0 hμ1 ξ
    have hpow := Real.rpow_le_rpow (specF_nonneg a ξ) h1 (by positivity : 0 ≤ 4 * μ)
    rw [← Real.rpow_mul (specG_nonneg a hμ0 hμ1 ξ)] at hpow
    have hexp : 1 / (4 * μ) * (4 * μ) = 1 := by field_simp
    rw [hexp, Real.rpow_one] at hpow
    exact hpow
  set Λ := spectrum a ε₂
  have hsum_out : (1 / (p : ℝ)) * ∑ ξ ∈ Finset.univ.filter (fun ξ => ξ ∉ Λ), specF a ξ ≤
      ε₂ ^ (1 - 4 * μ) * probYIn n p μ V := by
    rw [probYIn_eq_avg_specG μ V a hVa]
    rw [← mul_assoc, mul_comm (ε₂ ^ (1 - 4 * μ)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    calc
      ∑ ξ ∈ Finset.univ.filter (fun ξ => ξ ∉ Λ), specF a ξ
        ≤ ∑ ξ ∈ Finset.univ.filter (fun ξ => ξ ∉ Λ), ε₂ ^ (1 - 4 * μ) * specG a μ ξ := by
          refine Finset.sum_le_sum fun ξ hξ => ?_
          have hlt : specF a ξ < ε₂ := by
            have hnot : ξ ∉ Λ := (Finset.mem_filter.mp hξ).2
            simp only [Λ, spectrum, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
            exact hnot
          have hsplit : specF a ξ = (specF a ξ) ^ (1 - 4 * μ) * (specF a ξ) ^ (4 * μ) := by
            by_cases hf0 : specF a ξ = 0
            · rw [hf0, Real.zero_rpow (by linarith), zero_mul]
            · rw [← Real.rpow_add (lt_of_le_of_ne (specF_nonneg a ξ) (Ne.symm hf0))]
              ring_nf; exact (Real.rpow_one _).symm
          rw [hsplit]
          exact mul_le_mul (Real.rpow_le_rpow (specF_nonneg a ξ) hlt.le (by linarith))
            (hf4μ_le_g ξ) (Real.rpow_nonneg (specF_nonneg a ξ) _) (by positivity)
      _ ≤ ∑ ξ : ZMod p, ε₂ ^ (1 - 4 * μ) * specG a μ ξ :=
          Finset.sum_le_univ_sum_of_nonneg fun ξ =>
            mul_nonneg (by positivity) (specG_nonneg a hμ0 hμ1 ξ)
  have hsum_split : (∑ ξ : ZMod p, specF a ξ) =
      (∑ ξ ∈ Λ, specF a ξ) + (∑ ξ ∈ Finset.univ.filter (fun ξ => ξ ∉ Λ), specF a ξ) := by
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod p))
      (fun ξ => ξ ∈ Λ) (fun ξ => specF a ξ)
    have hfilt : Finset.univ.filter (fun ξ => ξ ∈ Λ) = Λ := by ext x; simp
    rw [hfilt] at hpart
    exact hpart.symm
  have hsum_in_lb : (1 / 4 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ) ≤ ∑ ξ ∈ Λ, specF a ξ := by
    have havgF := probXIn_le_avg_specF h2.2 V a hVa
    have hout_le : (1 / (p : ℝ)) * ∑ ξ ∈ Finset.univ.filter (fun ξ => ξ ∉ Λ), specF a ξ ≤
        (1 / 2 : ℝ) * probXIn n p V := by
      have h1 : ε₂ ^ (1 - 4 * μ) * probYIn n p μ V ≤ (ε₁ / 2) * probYIn n p μ V :=
        mul_le_mul_of_nonneg_right hε₂_pow.le
          (Finset.sum_nonneg fun y _ => by split_ifs; exact tritVecWeight_nonneg hμ0 hμ1 y; exact le_refl 0)
      have h2' : (ε₁ / 2) * probYIn n p μ V ≤ (1 / 2 : ℝ) * probXIn n p V := by
        have hex : ε₁ * probYIn n p μ V ≤ probXIn n p V := hexcep
        linarith
      exact hsum_out.trans (h1.trans h2')
    have hin : (1 / 2 : ℝ) * probXIn n p V ≤ (1 / (p : ℝ)) * ∑ ξ ∈ Λ, specF a ξ := by
      rw [hsum_split, mul_add] at havgF
      linarith
    have hlb2 : (1 / 4 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) - dpm)) ≤ (1 / (p : ℝ)) * ∑ ξ ∈ Λ, specF a ξ := by
      linarith
    have hmul := mul_le_mul_of_nonneg_right hlb2 hp_pos.le
    have hsimp : (1 / (p : ℝ)) * (∑ ξ ∈ Λ, specF a ξ) * (p : ℝ) = ∑ ξ ∈ Λ, specF a ξ := by
      field_simp
    linarith
  have hΛ_lb : (1 / 4 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ) ≤ (Λ.card : ℝ) := by
    calc
      (1 / 4 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ) ≤ ∑ ξ ∈ Λ, specF a ξ := hsum_in_lb
      _ ≤ ∑ _ξ ∈ Λ, (1 : ℝ) := Finset.sum_le_sum fun ξ _ => specF_le_one a ξ
      _ = (Λ.card : ℝ) := by simp
  have hΛ_ub_C2 : (Λ.card : ℝ) ≤ C₂ * (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ) := by
    have h1 : ε₂ * (Λ.card : ℝ) ≤ ∑ ξ ∈ Λ, specF a ξ := by
      calc
        ε₂ * (Λ.card : ℝ) = ∑ _ξ ∈ Λ, ε₂ := by simp [mul_comm]
        _ ≤ ∑ ξ ∈ Λ, specF a ξ := Finset.sum_le_sum fun ξ hξ => (Finset.mem_filter.mp hξ).2
    have h2' : ∑ ξ ∈ Λ, specF a ξ ≤ ∑ ξ : ZMod p, specG a μ ξ := by
      calc
        ∑ ξ ∈ Λ, specF a ξ ≤ ∑ ξ ∈ Λ, specG a μ ξ := Finset.sum_le_sum fun ξ _ => hf_le_g ξ
        _ ≤ ∑ ξ : ZMod p, specG a μ ξ := Finset.sum_le_univ_sum_of_nonneg fun ξ => specG_nonneg a hμ0 hμ1 ξ
    have h3 : ∑ ξ : ZMod p, specG a μ ξ = (p : ℝ) * probYIn n p μ V := by
      rw [probYIn_eq_avg_specG μ V a hVa]
      field_simp
    have h4 : ε₂ * (Λ.card : ℝ) ≤ (p : ℝ) * (ε₁⁻¹ * (2 : ℝ) ^ (-((n : ℝ) - dpm))) :=
      h1.trans (h2'.trans (h3.le.trans (mul_le_mul_of_nonneg_left hprobY_ub hp_pos.le)))
    have h5 := (le_div_iff₀' hε₂0).mpr h4
    refine h5.trans_eq ?_
    simp only [C₂]
    field_simp
  have hΛ_dist : ∀ ξ ∈ Λ,
      ∑ j : Fin n, (distInt (((a j * ξ).val : ℝ) / (p : ℝ))) ^ 2 ≤ (1 / 2 : ℝ) * Real.log (ε₂⁻¹) := by
    intro ξ hξ
    have hfe : ε₂ ≤ specF a ξ := (Finset.mem_filter.mp hξ).2
    have hle := hfe.trans (specF_le_exp_neg_two_sum a ξ)
    have hlog := Real.log_le_log hε₂0 hle
    rw [Real.log_exp] at hlog
    rw [Real.log_inv]
    linarith
  have h4Λ_g : ∀ ξ ∈ iterSum Λ 4, c128 ≤ specG a μ ξ := by
    intro ξ hξ
    have h4eq : iterSum Λ 4 = ((Λ + Λ) + Λ) + Λ := by
      change ((iterSum Λ 1 + Λ) + Λ) + Λ = _
      rw [iterSum_one]
    rw [h4eq] at hξ
    rcases Finset.mem_add.mp hξ with ⟨u123, hu123, ξ₄, hξ₄, rfl⟩
    rcases Finset.mem_add.mp hu123 with ⟨u12, hu12, ξ₃, hξ₃, rfl⟩
    rcases Finset.mem_add.mp hu12 with ⟨ξ₁, hξ₁, ξ₂, hξ₂, rfl⟩
    have hsum_le : ∑ j : Fin n, (distInt (((a j * (ξ₁ + ξ₂ + ξ₃ + ξ₄)).val : ℝ) / (p : ℝ))) ^ 2 ≤
        8 * Real.log (ε₂⁻¹) := by
      have hterm : ∀ j : Fin n,
          (distInt (((a j * (ξ₁ + ξ₂ + ξ₃ + ξ₄)).val : ℝ) / (p : ℝ))) ^ 2 ≤
          4 * ((distInt (((a j * ξ₁).val : ℝ) / (p : ℝ))) ^ 2 +
               (distInt (((a j * ξ₂).val : ℝ) / (p : ℝ))) ^ 2 +
               (distInt (((a j * ξ₃).val : ℝ) / (p : ℝ))) ^ 2 +
               (distInt (((a j * ξ₄).val : ℝ) / (p : ℝ))) ^ 2) := by
        intro j
        have htri : distInt (((a j * (ξ₁ + ξ₂ + ξ₃ + ξ₄)).val : ℝ) / (p : ℝ)) ≤
            distInt (((a j * ξ₁).val : ℝ) / (p : ℝ)) +
            distInt (((a j * ξ₂).val : ℝ) / (p : ℝ)) +
            distInt (((a j * ξ₃).val : ℝ) / (p : ℝ)) +
            distInt (((a j * ξ₄).val : ℝ) / (p : ℝ)) := by
          have hmul : a j * (ξ₁ + ξ₂ + ξ₃ + ξ₄) =
              ((a j * ξ₁ + a j * ξ₂) + a j * ξ₃) + a j * ξ₄ := by ring
          rw [hmul]
          have t1 := distInt_zmod_add_le ((a j * ξ₁ + a j * ξ₂) + a j * ξ₃) (a j * ξ₄)
          have t2 := distInt_zmod_add_le (a j * ξ₁ + a j * ξ₂) (a j * ξ₃)
          have t3 := distInt_zmod_add_le (a j * ξ₁) (a j * ξ₂)
          linarith
        have hsq := pow_le_pow_left₀ (distInt_nonneg _) htri 2
        set d1 := distInt (((a j * ξ₁).val : ℝ) / (p : ℝ))
        set d2 := distInt (((a j * ξ₂).val : ℝ) / (p : ℝ))
        set d3 := distInt (((a j * ξ₃).val : ℝ) / (p : ℝ))
        set d4 := distInt (((a j * ξ₄).val : ℝ) / (p : ℝ))
        have hcs : (d1 + d2 + d3 + d4) ^ 2 ≤ 4 * (d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + d4 ^ 2) := by
          have hdiff : 4 * (d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + d4 ^ 2) - (d1 + d2 + d3 + d4) ^ 2 =
              (d1 - d2) ^ 2 + (d1 - d3) ^ 2 + (d1 - d4) ^ 2 +
              (d2 - d3) ^ 2 + (d2 - d4) ^ 2 + (d3 - d4) ^ 2 := by ring
          linarith [sq_nonneg (d1 - d2), sq_nonneg (d1 - d3), sq_nonneg (d1 - d4),
            sq_nonneg (d2 - d3), sq_nonneg (d2 - d4), sq_nonneg (d3 - d4)]
        exact hsq.trans hcs
      calc
        ∑ j : Fin n, (distInt (((a j * (ξ₁ + ξ₂ + ξ₃ + ξ₄)).val : ℝ) / (p : ℝ))) ^ 2
          ≤ ∑ j : Fin n, 4 * ((distInt (((a j * ξ₁).val : ℝ) / (p : ℝ))) ^ 2 +
               (distInt (((a j * ξ₂).val : ℝ) / (p : ℝ))) ^ 2 +
               (distInt (((a j * ξ₃).val : ℝ) / (p : ℝ))) ^ 2 +
               (distInt (((a j * ξ₄).val : ℝ) / (p : ℝ))) ^ 2) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = 4 * ((∑ j, (distInt (((a j * ξ₁).val : ℝ) / (p : ℝ))) ^ 2) +
                 (∑ j, (distInt (((a j * ξ₂).val : ℝ) / (p : ℝ))) ^ 2) +
                 (∑ j, (distInt (((a j * ξ₃).val : ℝ) / (p : ℝ))) ^ 2) +
                 (∑ j, (distInt (((a j * ξ₄).val : ℝ) / (p : ℝ))) ^ 2)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ ≤ 4 * ((1 / 2) * Real.log (ε₂⁻¹) + (1 / 2) * Real.log (ε₂⁻¹) +
                 (1 / 2) * Real.log (ε₂⁻¹) + (1 / 2) * Real.log (ε₂⁻¹)) := by
            linarith [hΛ_dist ξ₁ hξ₁, hΛ_dist ξ₂ hξ₂, hΛ_dist ξ₃ hξ₃, hΛ_dist ξ₄ hξ₄]
        _ = 8 * Real.log (ε₂⁻¹) := by ring
    exact (Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_16_sum_le_specG a hμ0 hμ1 _)
  have h4Λ_ub : ((iterSum Λ 4).card : ℝ) ≤ C₁ * (Λ.card : ℝ) := by
    have h1 : c128 * ((iterSum Λ 4).card : ℝ) ≤ ∑ ξ ∈ iterSum Λ 4, specG a μ ξ := by
      calc
        c128 * ((iterSum Λ 4).card : ℝ) = ∑ _ξ ∈ iterSum Λ 4, c128 := by simp [mul_comm]
        _ ≤ ∑ ξ ∈ iterSum Λ 4, specG a μ ξ := Finset.sum_le_sum h4Λ_g
    have h2' : ∑ ξ ∈ iterSum Λ 4, specG a μ ξ ≤ ∑ ξ : ZMod p, specG a μ ξ :=
      Finset.sum_le_univ_sum_of_nonneg fun ξ => specG_nonneg a hμ0 hμ1 ξ
    have h3 : ∑ ξ : ZMod p, specG a μ ξ = (p : ℝ) * probYIn n p μ V := by
      rw [probYIn_eq_avg_specG μ V a hVa]
      field_simp
    have h4 : ((iterSum Λ 4).card : ℝ) ≤
        c128⁻¹ * ε₁⁻¹ * (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ) := by
      have hle := h1.trans (h2'.trans (h3.le.trans (mul_le_mul_of_nonneg_left hprobY_ub hp_pos.le)))
      have hdiv := (le_div_iff₀' hc128_pos).mpr hle
      refine hdiv.trans_eq ?_
      rw [div_eq_inv_mul]
      ring
    calc
      ((iterSum Λ 4).card : ℝ) ≤ c128⁻¹ * ε₁⁻¹ * (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ) := h4
      _ = C₁ * ((1 / 4 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ)) := by simp only [C₁]; ring
      _ ≤ C₁ * (Λ.card : ℝ) := mul_le_mul_of_nonneg_left hΛ_lb (by simp only [C₁]; positivity)
  refine ⟨?_, ?_, ?_⟩
  · have hCinv : (C : ℝ)⁻¹ ≤ 1 / 4 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCinv (by positivity)) hp_pos.le).trans hΛ_lb
  · exact hΛ_ub_C2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2_le (by positivity)) hp_pos.le)
  · intro k hk
    have h4Λ_max : ((iterSum Λ 4).card : ℝ) ≤ (max C₁ 1) * (Λ.card : ℝ) :=
      h4Λ_ub.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 1) (Nat.cast_nonneg _))
    have hruzsa := prove_claim_6 (ZMod p) Λ (max C₁ 1) (le_max_right C₁ 1)
      (spectrum_symm a ε₂) h4Λ_max k hk
    have hmax_le_C : max C₁ 1 ≤ (C : ℝ) := max_le hC1_le (by linarith)
    have hchoose_le : realChoose (max C₁ 1 + (k : ℝ) - 3) (k - 2) ≤
        (Nat.choose (C + k - 3) (k - 2) : ℝ) := by
      rw [← realChoose_nat_eq]
      refine realChoose_mono ?_ ?_
      · have hcast : ((C + k - 3 : ℕ) : ℝ) = (C : ℝ) + (k : ℝ) - 3 := by
          rw [Nat.cast_sub (by omega), Nat.cast_add]; push_cast; ring
        rw [hcast]
        linarith
      · have hcast : ((k - 2 : ℕ) : ℝ) - 1 = (k : ℝ) - 3 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hcast]
        have : (1 : ℝ) ≤ max C₁ 1 := le_max_right _ _
        linarith
    have hmax_mul_C2 : max C₁ 1 * C₂ ≤ (C : ℝ) := by
      rw [max_mul_of_nonneg _ _ (by simp only [C₂]; positivity)]
      exact max_le hC12_le (by simpa using hC2_le)
    calc
      ((iterSum Λ k).card : ℝ)
        ≤ realChoose (max C₁ 1 + (k : ℝ) - 3) (k - 2) * max C₁ 1 * (Λ.card : ℝ) := hruzsa
      _ ≤ (Nat.choose (C + k - 3) (k - 2) : ℝ) * max C₁ 1 *
            (C₂ * (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hchoose_le (by positivity)) hΛ_ub_C2
            (Nat.cast_nonneg _) (by positivity)
      _ = (Nat.choose (C + k - 3) (k - 2) : ℝ) * (max C₁ 1 * C₂) *
            (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ) := by ring
      _ ≤ (Nat.choose (C + k - 3) (k - 2) : ℝ) * (C : ℝ) *
            (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmax_mul_C2 (Nat.cast_nonneg _))
              (by positivity))
            hp_pos.le

/-! ### Part 3: Formalized Claims 9..12 (Lemma 9.1, Lemma 2.4, Proposition 2.5, Lemma 4.2) -/

/-- Lemma 9.1 (Mahler lattice basis theorem). -/
def claim_9 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) (Γ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
      [DiscreteTopology Γ] [IsZLattice ℝ Γ],
      ∃ w : Fin d → EuclideanSpace ℝ (Fin d),
        (∀ i : Fin d, w i ∈ Γ) ∧
        LinearIndependent ℝ w ∧
        Submodule.span ℤ (Set.range w) = Γ ∧
        ∏ i : Fin d, ‖w i‖ ≤ (C * (d : ℝ)) ^ (C * (d : ℝ)) * ZLattice.covolume Γ

open Classical in
/-- Lemma 2.4 (Large combinatorial dimension estimate). -/
def claim_10 : Prop :=
  ∀ ε : ℝ, 0 < ε →
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ (p : ℕ) [Fact p.Prime], (n : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ) →
    ∑ k ∈ (Finset.Icc n (n * n)).filter (fun (k : ℕ) =>
      100 / Real.sqrt (n : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ))),
      ∑ V ∈ combGrassmannian n p k, probAV n p V ≤
        (1 + ε) * (n : ℝ) ^ 2 * (2 : ℝ) ^ (-(n : ℝ))

open Classical in
/-- Proposition 2.5 (Medium combinatorial dimension estimate). -/
def claim_11 : Prop :=
  ∃ ε₀_max : ℝ, 0 < ε₀_max ∧
  ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ < ε₀_max →
  ∀ δ : ℝ, 0 < δ →
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ (p : ℕ) [Fact p.Prime], (n : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ) →
  ∀ k : ℕ, n ≤ k → k ≤ n * n →
    (3 / 4 + 2 * ε₀) ^ n < (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) →
    (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) < 100 / Real.sqrt (n : ℝ) →
    ∑ V ∈ combGrassmannian n p k, probAV n p V ≤ δ ^ n

open Classical in
/-- Lemma 4.2 (Exceptional space estimate). -/
def claim_12 : Prop :=
  ∀ (ε₀ : ℝ), 0 < ε₀ → ε₀ < 25 →
  ∀ (ε₁ : ℝ), 0 < ε₁ →
  ∀ (δ : ℝ), 0 < δ →
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ (p : ℕ) [Fact p.Prime], (n : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ) →
  ∀ k : ℕ, n ≤ k → k ≤ n * n →
    (3 / 4 + 2 * ε₀) ^ n < (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) →
    (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) < 100 / Real.sqrt (n : ℝ) →
    ∑ V ∈ (combGrassmannian n p k).filter (isExceptional n p (1 / 4 - ε₀ / 100) ε₁),
      probAV n p V ≤ (n : ℝ) ^ (-(n : ℝ) / 2 + δ * (n : ℝ))

/-! ### Part 4: Proof of claim_9 (Lemma 9.1, Mahler lattice basis theorem) -/

private lemma zlattice_inter_closedBall_finite {d : ℕ}
    (Γ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Γ] (R : ℝ) :
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ∩ (Γ : Set (EuclideanSpace ℝ (Fin d)))).Finite := by
  change (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ∩
    (Γ.toAddSubgroup : Set (EuclideanSpace ℝ (Fin d)))).Finite
  haveI : DiscreteTopology Γ.toAddSubgroup := inferInstanceAs (DiscreteTopology Γ)
  exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
    Metric.isBounded_closedBall AddSubgroup.isClosed_of_discreteTopology

private lemma linearIndependent_snoc {E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} {v : Fin k → E} {x : E}
    (hv : LinearIndependent ℝ v)
    (hx : x ∉ Submodule.span ℝ (Set.range v)) :
    LinearIndependent ℝ (Fin.snoc v x) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_castSucc] at hg
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
  have hglast : g (Fin.last k) = 0 := by
    by_contra hne
    have hxeq : x = (-(g (Fin.last k))⁻¹) • ∑ i : Fin k, g i.castSucc • v i := by
      have h1 : g (Fin.last k) • x = - ∑ i : Fin k, g i.castSucc • v i := eq_neg_of_add_eq_zero_right hg
      calc x = (g (Fin.last k))⁻¹ • (g (Fin.last k) • x) := by rw [inv_smul_smul₀ hne]
        _ = (g (Fin.last k))⁻¹ • (- ∑ i : Fin k, g i.castSucc • v i) := by rw [h1]
        _ = (-(g (Fin.last k))⁻¹) • ∑ i : Fin k, g i.castSucc • v i := by rw [smul_neg, neg_smul]
    apply hx
    rw [hxeq]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => ?_)
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [hglast, zero_smul, add_zero] at hg
  have hgcast : ∀ i : Fin k, g i.castSucc = 0 := (Fintype.linearIndependent_iff.mp hv) _ hg
  intro i
  refine Fin.lastCases ?_ ?_ i
  · exact hglast
  · exact hgcast

private lemma exists_successive_minima (d : ℕ)
    (Γ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Γ] [IsZLattice ℝ Γ] :
    ∀ k : ℕ, k ≤ d →
      ∃ v : Fin k → EuclideanSpace ℝ (Fin d),
        (∀ i : Fin k, v i ∈ Γ) ∧
        LinearIndependent ℝ v ∧
        (∀ i j : Fin k, i ≤ j → ‖v i‖ ≤ ‖v j‖) ∧
        (∀ i : Fin k, ∀ x ∈ Γ,
          x ∉ Submodule.span ℝ (Set.range (fun j : Fin i.val => v ⟨j.val, lt_trans j.isLt i.isLt⟩)) →
          ‖v i‖ ≤ ‖x‖) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun i => i.elim0, linearIndependent_empty_type, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    intro hk1
    obtain ⟨v, hv_mem, hv_lin, hv_mono, hv_min⟩ := ih (Nat.le_of_succ_le hk1)
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range v)
    have hW_ne_top : W ≠ ⊤ := by
      intro htop
      have hcard : Module.finrank ℝ W = k := by
        rw [finrank_span_eq_card hv_lin, Fintype.card_fin]
      have htop_dim : Module.finrank ℝ W = d := by
        rw [htop, finrank_top, finrank_euclideanSpace_fin]
      omega
    have hex_out : ∃ x₀ : EuclideanSpace ℝ (Fin d), x₀ ∈ Γ ∧ x₀ ∉ W := by
      by_contra hall
      push_neg at hall
      apply hW_ne_top
      rw [eq_top_iff, ← IsZLattice.span_top (K := ℝ) (L := Γ), Submodule.span_le]
      intro x hx
      exact hall x hx
    obtain ⟨x₀, hx₀Γ, hx₀W⟩ := hex_out
    have hfin := zlattice_inter_closedBall_finite Γ ‖x₀‖
    let T : Finset (EuclideanSpace ℝ (Fin d)) := hfin.toFinset.filter (fun x => x ∉ W)
    have hx₀T : x₀ ∈ T := by
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨⟨by simp [Metric.mem_closedBall], hx₀Γ⟩, hx₀W⟩
    obtain ⟨v_new, hv_newT, hv_new_min⟩ := T.exists_min_image (fun x => ‖x‖) ⟨x₀, hx₀T⟩
    have hv_new_mem : v_new ∈ Γ := ((Set.Finite.mem_toFinset hfin).mp (Finset.mem_filter.mp hv_newT).1).2
    have hv_new_notW : v_new ∉ W := (Finset.mem_filter.mp hv_newT).2
    have hv_new_le_x0 : ‖v_new‖ ≤ ‖x₀‖ := hv_new_min x₀ hx₀T
    have hv_new_glob : ∀ x ∈ Γ, x ∉ W → ‖v_new‖ ≤ ‖x‖ := by
      intro x hxΓ hxW
      by_cases hle : ‖x‖ ≤ ‖x₀‖
      · apply hv_new_min x
        rw [Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨⟨by simpa [Metric.mem_closedBall] using hle, hxΓ⟩, hxW⟩
      · linarith
    refine ⟨Fin.snoc v v_new, ?_, linearIndependent_snoc hv_lin hv_new_notW, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa using hv_new_mem
      · intro j; simpa using hv_mem j
    · intro i j
      refine Fin.lastCases ?_ ?_ j
      · refine Fin.lastCases ?_ ?_ i
        · intro _; exact le_refl _
        · intro i0 _
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          apply hv_min i0 v_new hv_new_mem
          intro hmem
          apply hv_new_notW
          have hsub : Submodule.span ℝ (Set.range (fun l : Fin i0.val => v ⟨l.val, lt_trans l.isLt i0.isLt⟩)) ≤ W := by
            apply Submodule.span_mono
            rintro _ ⟨l, rfl⟩
            exact ⟨⟨l.val, lt_trans l.isLt i0.isLt⟩, rfl⟩
          exact hsub hmem
      · intro j0
        refine Fin.lastCases ?_ ?_ i
        · intro hij
          exfalso
          have h1 : k ≤ j0.val := hij
          omega
        · intro i0 hij
          simp only [Fin.snoc_castSucc]
          exact hv_mono i0 j0 (Fin.castSucc_le_castSucc_iff.mp hij)
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · intro x hxΓ hxnot
        simp only [Fin.snoc_last]
        apply hv_new_glob x hxΓ
        intro hxW
        apply hxnot
        have hsub : W ≤ Submodule.span ℝ (Set.range (fun j : Fin (Fin.last k).val =>
            (Fin.snoc v v_new : Fin (k + 1) → EuclideanSpace ℝ (Fin d)) ⟨j.val, lt_trans j.isLt (Fin.last k).isLt⟩)) := by
          apply Submodule.span_mono
          rintro _ ⟨j, rfl⟩
          refine ⟨⟨j.val, j.isLt⟩, ?_⟩
          exact Fin.snoc_castSucc (α := fun _ => EuclideanSpace ℝ (Fin d)) v_new v j
        exact hsub hxW
      · intro i0 x hxΓ hxnot
        simp only [Fin.snoc_castSucc]
        apply hv_min i0 x hxΓ
        intro hmem
        apply hxnot
        have hsub : Submodule.span ℝ (Set.range (fun j : Fin i0.val => v ⟨j.val, lt_trans j.isLt i0.isLt⟩)) ≤
            Submodule.span ℝ (Set.range (fun j : Fin i0.castSucc.val =>
              (Fin.snoc v v_new : Fin (k + 1) → EuclideanSpace ℝ (Fin d)) ⟨j.val, lt_trans j.isLt i0.castSucc.isLt⟩)) := by
          apply Submodule.span_mono
          rintro _ ⟨j, rfl⟩
          refine ⟨⟨j.val, j.isLt⟩, ?_⟩
          exact Fin.snoc_castSucc (α := fun _ => EuclideanSpace ℝ (Fin d)) v_new v ⟨j.val, lt_trans j.isLt i0.isLt⟩
        exact hsub hmem

private lemma successive_minima_prod_le {d : ℕ} (hd : 1 ≤ d)
    (Γ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (v : Fin d → EuclideanSpace ℝ (Fin d))
    (hv_lin : LinearIndependent ℝ v)
    (hv_mono : ∀ i j : Fin d, i ≤ j → ‖v i‖ ≤ ‖v j‖)
    (hv_min : ∀ i : Fin d, ∀ x ∈ Γ,
      x ∉ Submodule.span ℝ (Set.range (fun j : Fin i.val => v ⟨j.val, lt_trans j.isLt i.isLt⟩)) →
      ‖v i‖ ≤ ‖x‖) :
    ∏ i : Fin d, ‖v i‖ ≤ (Real.sqrt (d : ℝ)) ^ d * ZLattice.covolume Γ := by
  classical
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Fintype.card (Fin d) := by
    simp [finrank_euclideanSpace_fin]
  let e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    InnerProductSpace.gramSchmidtOrthonormalBasis hdim v
  have hv_pos : ∀ i : Fin d, 0 < ‖v i‖ := fun i => norm_pos_iff.mpr (hv_lin.ne_zero i)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  by_contra hgt
  push_neg at hgt
  let r : Fin d → ℝ := fun i => ‖v i‖ / Real.sqrt (d : ℝ)
  have hr_pos : ∀ i : Fin d, 0 < r i := fun i => div_pos (hv_pos i) hsqd_pos
  let phi : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (Fin d → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap.comp e.repr.toLinearMap
  let box : Set (EuclideanSpace ℝ (Fin d)) :=
    phi ⁻¹' Set.pi Set.univ (fun i => Set.Ioo (-(r i)) (r i))
  have hphi_apply : ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d), phi x i = e.repr x i := fun _ _ => rfl
  have hbox_symm : ∀ x ∈ box, -x ∈ box := by
    intro x hx i _
    have hxi := hx i (Set.mem_univ i)
    rw [map_neg, Pi.neg_apply]
    exact ⟨by linarith [hxi.2], by linarith [hxi.1]⟩
  have hbox_conv : Convex ℝ box :=
    (convex_pi fun i _ => convex_Ioo (-(r i)) (r i)).linear_preimage phi
  have hmp : MeasureTheory.MeasurePreserving phi MeasureTheory.volume MeasureTheory.volume :=
    (PiLp.volume_preserving_ofLp (Fin d)).comp e.measurePreserving_repr
  have hpi_meas : MeasurableSet (Set.pi Set.univ (fun i : Fin d => Set.Ioo (-(r i)) (r i))) :=
    MeasurableSet.univ_pi fun i => measurableSet_Ioo
  have hvol_box : MeasureTheory.volume box = ∏ i : Fin d, ENNReal.ofReal (2 * r i) := by
    rw [show box = phi ⁻¹' Set.pi Set.univ (fun i => Set.Ioo (-(r i)) (r i)) from rfl,
      hmp.measure_preimage hpi_meas.nullMeasurableSet, MeasureTheory.volume_pi_pi]
    apply Finset.prod_congr rfl
    intro i _
    rw [Real.volume_Ioo]
    congr 1; ring
  haveI : Module.Free ℤ Γ := ZLattice.module_free ℝ Γ
  let bΓ := Module.Free.chooseBasis ℤ Γ
  let F := ZSpan.fundamentalDomain (bΓ.ofZLatticeBasis ℝ)
  have hfund : MeasureTheory.IsAddFundamentalDomain Γ.toAddSubgroup F MeasureTheory.volume :=
    ZLattice.isAddFundamentalDomain bΓ MeasureTheory.volume
  have hF_fin : MeasureTheory.volume F ≠ ⊤ :=
    ne_of_lt (Bornology.IsBounded.measure_lt_top (ZSpan.fundamentalDomain_isBounded _))
  have hF_toReal : (MeasureTheory.volume F).toReal = ZLattice.covolume Γ :=
    (ZLattice.covolume_eq_measure_fundamentalDomain Γ MeasureTheory.volume hfund).symm
  have hvol_lt : MeasureTheory.volume F * 2 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) <
      MeasureTheory.volume box := by
    rw [finrank_euclideanSpace_fin, hvol_box]
    have hprod_ofReal : ∏ i : Fin d, ENNReal.ofReal (2 * r i) =
        ENNReal.ofReal (∏ i : Fin d, (2 * r i)) := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => le_of_lt (by linarith [hr_pos i]))]
    rw [hprod_ofReal]
    have hF_eq : MeasureTheory.volume F = ENNReal.ofReal (ZLattice.covolume Γ) := by
      rw [← hF_toReal, ENNReal.ofReal_toReal hF_fin]
    have h2_eq : (2 : ENNReal) ^ d = ENNReal.ofReal ((2 : ℝ) ^ d) := by
      rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    rw [hF_eq, h2_eq, ← ENNReal.ofReal_mul (le_of_lt (ZLattice.covolume_pos Γ MeasureTheory.volume))]
    have hprod_val : ∏ i : Fin d, (2 * r i) = (2 : ℝ) ^ d * ((∏ i : Fin d, ‖v i‖) / (Real.sqrt (d : ℝ)) ^ d) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      congr 1
      simp only [r, Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
    rw [hprod_val]
    have hpos_rhs : 0 < (2 : ℝ) ^ d * ((∏ i : Fin d, ‖v i‖) / (Real.sqrt (d : ℝ)) ^ d) := by
      have hprod_pos : 0 < ∏ i : Fin d, ‖v i‖ := Finset.prod_pos fun i _ => hv_pos i
      positivity
    rw [ENNReal.ofReal_lt_ofReal_iff hpos_rhs]
    have hdiv_lt : ZLattice.covolume Γ < (∏ i : Fin d, ‖v i‖) / (Real.sqrt (d : ℝ)) ^ d := by
      rw [lt_div_iff₀ (pow_pos hsqd_pos d)]
      linarith
    have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    nlinarith
  haveI : Countable Γ.toAddSubgroup := inferInstanceAs (Countable Γ)
  obtain ⟨z, hz_ne, hz_box⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      hfund hbox_symm hbox_conv hvol_lt
  set x : EuclideanSpace ℝ (Fin d) := z.1
  have hz_val_ne : x ≠ 0 := by
    intro h0; exact hz_ne (Subtype.ext h0)
  have hxΓ : x ∈ Γ := z.2
  have hS_ne : (Finset.univ.filter (fun j : Fin d => e.repr x j ≠ 0)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hz_val_ne
    rw [← e.sum_repr x]
    apply Finset.sum_eq_zero
    intro j _
    have hj0 : e.repr x j = 0 := by
      by_contra hne
      have hmem : j ∈ Finset.univ.filter (fun j : Fin d => e.repr x j ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty j hmem
    rw [hj0, zero_smul]
  set k : Fin d := (Finset.univ.filter (fun j : Fin d => e.repr x j ≠ 0)).max' hS_ne
  have hk_ne : e.repr x k ≠ 0 :=
    (Finset.mem_filter.mp (Finset.max'_mem _ hS_ne)).2
  have hgt_zero : ∀ j : Fin d, k < j → e.repr x j = 0 := by
    intro j hkj
    by_contra hne
    have hmem : j ∈ Finset.univ.filter (fun j : Fin d => e.repr x j ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
    have hle := Finset.le_max' _ j hmem
    exact not_lt_of_ge hle hkj
  have hx_not_span : x ∉ Submodule.span ℝ (Set.range (fun j : Fin k.val => v ⟨j.val, lt_trans j.isLt k.isLt⟩)) := by
    intro hmem
    have hzero : e.repr x k = 0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨j, rfl⟩
        exact InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular' hdim v
          (show (⟨j.val, lt_trans j.isLt k.isLt⟩ : Fin d) < k from j.isLt)
      · simp
      · intro a b _ _ ha hb; simp [ha, hb]
      · intro c a _ ha; simp [ha]
    exact hk_ne hzero
  have hvk_le : ‖v k‖ ≤ ‖x‖ := hv_min k x hxΓ hx_not_span
  have hnorm_sq : ‖x‖ ^ 2 = ∑ j ∈ Finset.univ.filter (fun j : Fin d => j ≤ k), (e.repr x j) ^ 2 := by
    rw [← e.sum_sq_inner_right x]
    have hrew : ∀ j : Fin d, (inner ℝ (e j) x) ^ 2 = (e.repr x j) ^ 2 := fun j => by
      rw [← e.repr_apply_apply x j]
    simp_rw [hrew]
    rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fin d => j ≤ k) Finset.univ)]
    intro j _ hjnot
    have hkj : k < j := by
      by_contra hle
      exact hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_lt.mp hle⟩)
    rw [hgt_zero j hkj, sq, mul_zero]
  have hterm_lt : ∀ j ∈ Finset.univ.filter (fun j : Fin d => j ≤ k),
      (e.repr x j) ^ 2 < ‖v k‖ ^ 2 / (d : ℝ) := by
    intro j hj
    have hjk : j ≤ k := (Finset.mem_filter.mp hj).2
    have hboxj := hz_box j (Set.mem_univ j)
    rw [hphi_apply] at hboxj
    have habs : |e.repr x j| < r j := abs_lt.mpr hboxj
    have hsq_lt : (e.repr x j) ^ 2 < (r j) ^ 2 := by
      rw [← sq_abs (e.repr x j)]
      exact sq_lt_sq' (by linarith [abs_nonneg (e.repr x j), hr_pos j]) habs
    have hr_le : r j ≤ ‖v k‖ / Real.sqrt (d : ℝ) :=
      div_le_div_of_nonneg_right (hv_mono j k hjk) hsqd_pos.le
    have hr_sq : (r j) ^ 2 ≤ ‖v k‖ ^ 2 / (d : ℝ) := by
      calc (r j) ^ 2 ≤ (‖v k‖ / Real.sqrt (d : ℝ)) ^ 2 := by
            exact sq_le_sq' (by linarith [hr_pos j, hv_pos k]) hr_le
        _ = ‖v k‖ ^ 2 / (Real.sqrt (d : ℝ)) ^ 2 := div_pow _ _ 2
        _ = ‖v k‖ ^ 2 / (d : ℝ) := by rw [Real.sq_sqrt hd_pos.le]
    linarith
  have hfilt_ne : (Finset.univ.filter (fun j : Fin d => j ≤ k)).Nonempty :=
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_refl k⟩⟩
  have hsum_lt : ‖x‖ ^ 2 < ‖v k‖ ^ 2 := by
    rw [hnorm_sq]
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin d => j ≤ k), (e.repr x j) ^ 2
        < ∑ _j ∈ Finset.univ.filter (fun j : Fin d => j ≤ k), (‖v k‖ ^ 2 / (d : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty hfilt_ne hterm_lt
      _ = ((Finset.univ.filter (fun j : Fin d => j ≤ k)).card : ℝ) * (‖v k‖ ^ 2 / (d : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) * (‖v k‖ ^ 2 / (d : ℝ)) := by
          have hcard_le : (Finset.univ.filter (fun j : Fin d => j ≤ k)).card ≤ d := by
            calc (Finset.univ.filter (fun j : Fin d => j ≤ k)).card
                ≤ Finset.univ.card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = d := Finset.card_fin d
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (by positivity)
      _ = ‖v k‖ ^ 2 := mul_div_cancel₀ _ (ne_of_gt hd_pos)
  have hsq_le : ‖v k‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    exact sq_le_sq' (by linarith [hv_pos k, norm_nonneg x]) hvk_le
  linarith

private lemma exists_mahler_prefix (d : ℕ)
    (Γ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Γ]
    (b_v : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (hb_mem : ∀ i : Fin d, b_v i ∈ Γ) :
    ∀ (k : ℕ) (hk : k ≤ d),
      ∃ w : Fin k → EuclideanSpace ℝ (Fin d),
        (∀ i : Fin k, w i ∈ Γ) ∧
        (∀ i : Fin k, ∀ j : Fin d, i.val < j.val → b_v.repr (w i) j = 0) ∧
        (∀ i : Fin k, 0 < b_v.repr (w i) ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ ∧
          b_v.repr (w i) ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ ≤ 1) ∧
        (∀ i : Fin k, ∀ j : Fin d, j.val < i.val → |b_v.repr (w i) j| ≤ 1 / 2) ∧
        (∀ x ∈ Γ, (∀ j : Fin d, k ≤ j.val → b_v.repr x j = 0) →
          x ∈ Submodule.span ℤ (Set.range w)) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    intro x _ hx0
    have hx_eq : x = 0 := by
      apply b_v.repr.injective
      ext j
      rw [map_zero, Finsupp.zero_apply]
      exact hx0 j (Nat.zero_le _)
    rw [hx_eq]
    exact Submodule.zero_mem _
  | succ k ih =>
    intro hk1
    have hk : k ≤ d := Nat.le_of_succ_le hk1
    obtain ⟨w, hw_mem, hw_upper, hw_diag, hw_lower, hw_span⟩ := ih hk
    have hreduce : ∀ m : ℕ, m ≤ k → ∀ y : EuclideanSpace ℝ (Fin d),
        y ∈ Γ → (∀ j : Fin d, k + 1 ≤ j.val → b_v.repr y j = 0) →
        ∃ u ∈ Submodule.span ℤ (Set.range w),
          (∀ j : Fin d, m ≤ j.val → b_v.repr (y - u) j = b_v.repr y j) ∧
          (∀ j : Fin d, j.val < m → |b_v.repr (y - u) j| ≤ 1 / 2) := by
      intro m
      induction m with
      | zero =>
        intro _ y _ _
        exact ⟨0, Submodule.zero_mem _, fun j _ => by simp, fun j hj => by omega⟩
      | succ m ihm =>
        intro hm1 y hyΓ hy_hi
        let im : Fin k := ⟨m, hm1⟩
        let jmd : Fin d := ⟨m, lt_of_lt_of_le hm1 hk⟩
        have htm_pos : 0 < b_v.repr (w im) jmd := (hw_diag im).1
        have htm_le : b_v.repr (w im) jmd ≤ 1 := (hw_diag im).2
        let c : ℤ := round (b_v.repr y jmd / b_v.repr (w im) jmd)
        let y₁ : EuclideanSpace ℝ (Fin d) := y - c • w im
        have hy₁Γ : y₁ ∈ Γ := Γ.sub_mem hyΓ (Γ.smul_mem c (hw_mem im))
        have hy₁_hi : ∀ j : Fin d, k + 1 ≤ j.val → b_v.repr y₁ j = 0 := by
          intro j hj
          have hjm : im.val < j.val := by dsimp only [im]; omega
          simp only [y₁, map_sub, map_zsmul, Finsupp.sub_apply, Finsupp.smul_apply, zsmul_eq_mul, hw_upper im j hjm, mul_zero, sub_zero, hy_hi j hj]
        obtain ⟨u₀, hu₀_span, hu₀_hi, hu₀_lo⟩ := ihm (Nat.le_of_succ_le hm1) y₁ hy₁Γ hy₁_hi
        refine ⟨c • w im + u₀, Submodule.add_mem _ (Submodule.smul_mem _ c (Submodule.subset_span ⟨im, rfl⟩)) hu₀_span, ?_, ?_⟩
        · intro j hj
          have hsub_eq : y - (c • w im + u₀) = y₁ - u₀ := by simp only [y₁]; abel
          rw [hsub_eq, hu₀_hi j (by omega)]
          have hjm : im.val < j.val := by dsimp only [im]; omega
          simp only [y₁, map_sub, map_zsmul, Finsupp.sub_apply, Finsupp.smul_apply, zsmul_eq_mul, hw_upper im j hjm, mul_zero, sub_zero]
        · intro j hj
          have hsub_eq : y - (c • w im + u₀) = y₁ - u₀ := by simp only [y₁]; abel
          rw [hsub_eq]
          by_cases hlt : j.val < m
          · exact hu₀_lo j hlt
          · have hjeq : j = jmd := Fin.ext (by dsimp only [jmd]; omega)
            rw [hu₀_hi j (by omega), hjeq]
            have hval : b_v.repr y₁ jmd =
                b_v.repr (w im) jmd * (b_v.repr y jmd / b_v.repr (w im) jmd - (c : ℝ)) := by
              simp only [y₁, map_sub, map_zsmul, Finsupp.sub_apply, Finsupp.smul_apply, zsmul_eq_mul]
              have hne : b_v.repr (w im) jmd ≠ 0 := ne_of_gt htm_pos
              field_simp [hne]
            rw [hval, abs_mul, abs_of_pos htm_pos]
            have hround : |b_v.repr y jmd / b_v.repr (w im) jmd - (c : ℝ)| ≤ 1 / 2 := abs_sub_round _
            nlinarith
    let jk : Fin d := ⟨k, hk1⟩
    let R : Set (EuclideanSpace ℝ (Fin d)) :=
      { x | x ∈ Γ ∧
            (∀ j : Fin d, k + 1 ≤ j.val → b_v.repr x j = 0) ∧
            0 < b_v.repr x jk ∧ b_v.repr x jk ≤ 1 ∧
            (∀ j : Fin d, j.val < k → |b_v.repr x j| ≤ 1 / 2) }
    have hR_sub : R ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (∑ j : Fin d, ‖b_v j‖) ∩
        (Γ : Set (EuclideanSpace ℝ (Fin d))) := by
      intro x hx
      refine ⟨?_, hx.1⟩
      rw [Metric.mem_closedBall, dist_zero_right, ← b_v.sum_repr x]
      calc ‖∑ j : Fin d, b_v.repr x j • b_v j‖
          ≤ ∑ j : Fin d, ‖b_v.repr x j • b_v j‖ := norm_sum_le _ _
        _ = ∑ j : Fin d, |b_v.repr x j| * ‖b_v j‖ := by
            apply Finset.sum_congr rfl; intro j _; rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ j : Fin d, 1 * ‖b_v j‖ := by
            apply Finset.sum_le_sum
            intro j _
            have hle1 : |b_v.repr x j| ≤ 1 := by
              by_cases h1 : j.val < k
              · linarith [hx.2.2.2.2 j h1]
              · by_cases h2 : j.val = k
                · have hjeq : j = jk := Fin.ext h2
                  rw [hjeq, abs_of_pos hx.2.2.1]; exact hx.2.2.2.1
                · rw [hx.2.1 j (by omega), abs_zero]; norm_num
            exact mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
        _ = ∑ j : Fin d, ‖b_v j‖ := by simp
    have hR_fin : R.Finite := (zlattice_inter_closedBall_finite Γ _).subset hR_sub
    have hbv_in_R : b_v jk ∈ R := by
      refine ⟨hb_mem jk, ?_, ?_, ?_, ?_⟩
      · intro j hj
        rw [b_v.repr_self, Finsupp.single_apply, if_neg]
        intro heq; have := congrArg Fin.val heq; dsimp only [jk] at this; omega
      · rw [b_v.repr_self, Finsupp.single_apply, if_pos rfl]; norm_num
      · rw [b_v.repr_self, Finsupp.single_apply, if_pos rfl]
      · intro j hj
        rw [b_v.repr_self, Finsupp.single_apply, if_neg]
        · rw [abs_zero]; norm_num
        · intro heq; have := congrArg Fin.val heq; dsimp only [jk] at this; omega
    obtain ⟨w_new, hw_newR_fin, hw_new_min⟩ :=
      hR_fin.toFinset.exists_min_image (fun x => b_v.repr x jk)
        ⟨b_v jk, (Set.Finite.mem_toFinset hR_fin).mpr hbv_in_R⟩
    have hw_newR : w_new ∈ R := (Set.Finite.mem_toFinset hR_fin).mp hw_newR_fin
    refine ⟨Fin.snoc w w_new, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa using hw_newR.1
      · intro i0; simpa using hw_mem i0
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · intro j hij
        simp only [Fin.snoc_last]
        exact hw_newR.2.1 j hij
      · intro i0 j hij
        simp only [Fin.snoc_castSucc]
        exact hw_upper i0 j hij
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.snoc_last]
        exact ⟨hw_newR.2.2.1, hw_newR.2.2.2.1⟩
      · intro i0
        simp only [Fin.snoc_castSucc]
        exact hw_diag i0
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · intro j hij
        simp only [Fin.snoc_last]
        exact hw_newR.2.2.2.2 j hij
      · intro i0 j hij
        simp only [Fin.snoc_castSucc]
        exact hw_lower i0 j hij
    · intro x hxΓ hx_hi
      have htk_pos : 0 < b_v.repr w_new jk := hw_newR.2.2.1
      have htk_le : b_v.repr w_new jk ≤ 1 := hw_newR.2.2.2.1
      let q : ℤ := ⌊b_v.repr x jk / b_v.repr w_new jk⌋
      let y : EuclideanSpace ℝ (Fin d) := x - q • w_new
      have hyΓ : y ∈ Γ := Γ.sub_mem hxΓ (Γ.smul_mem q hw_newR.1)
      have hy_hi : ∀ j : Fin d, k + 1 ≤ j.val → b_v.repr y j = 0 := by
        intro j hj
        simp only [y, map_sub, map_zsmul, Finsupp.sub_apply, Finsupp.smul_apply, zsmul_eq_mul, hx_hi j hj, hw_newR.2.1 j hj, mul_zero, sub_zero]
      obtain ⟨u, hu_span, hu_hi, hu_lo⟩ := hreduce k (le_refl k) y hyΓ hy_hi
      let z : EuclideanSpace ℝ (Fin d) := y - u
      have huΓ : u ∈ Γ := by
        have hle : Submodule.span ℤ (Set.range w) ≤ Γ := by
          rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hw_mem i
        exact hle hu_span
      have hzΓ : z ∈ Γ := Γ.sub_mem hyΓ huΓ
      have hz_k : b_v.repr z jk = b_v.repr y jk := hu_hi jk (le_refl k)
      have hy_k_nonneg : 0 ≤ b_v.repr y jk := by
        have hfl : (q : ℝ) ≤ b_v.repr x jk / b_v.repr w_new jk := Int.floor_le _
        have hmul := (le_div_iff₀ htk_pos).mp hfl
        simp only [y, map_sub, map_zsmul, Finsupp.sub_apply, Finsupp.smul_apply, zsmul_eq_mul]
        linarith
      have hy_k_lt : b_v.repr y jk < b_v.repr w_new jk := by
        have hfl : b_v.repr x jk / b_v.repr w_new jk < (q : ℝ) + 1 := Int.lt_floor_add_one _
        have hmul := (div_lt_iff₀ htk_pos).mp hfl
        simp only [y, map_sub, map_zsmul, Finsupp.sub_apply, Finsupp.smul_apply, zsmul_eq_mul]
        linarith
      have hz_k_zero : b_v.repr z jk = 0 := by
        by_contra hne
        have hpos : 0 < b_v.repr z jk := lt_of_le_of_ne (by linarith) (Ne.symm hne)
        have hzR : z ∈ R := by
          refine ⟨hzΓ, ?_, hpos, by linarith, hu_lo⟩
          intro j hj
          rw [hu_hi j (by omega), hy_hi j hj]
        have hmin := hw_new_min z ((Set.Finite.mem_toFinset hR_fin).mpr hzR)
        linarith
      have hz_hi_k : ∀ j : Fin d, k ≤ j.val → b_v.repr z j = 0 := by
        intro j hj
        by_cases hjeq : j.val = k
        · rw [show j = jk from Fin.ext hjeq, hz_k_zero]
        · rw [hu_hi j (by omega), hy_hi j (by omega)]
      have hz_span : z ∈ Submodule.span ℤ (Set.range w) := hw_span z hzΓ hz_hi_k
      have hspan_mono : Submodule.span ℤ (Set.range w) ≤ Submodule.span ℤ (Set.range (Fin.snoc w w_new)) := by
        apply Submodule.span_mono
        rintro _ ⟨i, rfl⟩
        exact ⟨i.castSucc, by simp⟩
      have hx_eq : x = q • w_new + (u + z) := by
        simp only [z, y]; abel
      rw [hx_eq]
      refine Submodule.add_mem _ ?_ (Submodule.add_mem _ (hspan_mono hu_span) (hspan_mono hz_span))
      exact Submodule.smul_mem _ q (Submodule.subset_span ⟨Fin.last k, by simp⟩)

theorem prove_claim_9 : claim_9 := by
  classical
  refine ⟨2, by norm_num, ?_⟩
  intro d Γ _ _
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨Fin.elim0, fun i => i.elim0, linearIndependent_empty_type, ?_, ?_⟩
    · apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact i.elim0
      · intro x _
        have hx0 : x = 0 := Subsingleton.elim x 0
        rw [hx0]; exact Submodule.zero_mem _
    · simp only [Finset.univ_eq_empty, Finset.prod_empty, Nat.cast_zero, mul_zero,
        Real.rpow_zero, one_mul]
      haveI : Module.Free ℤ Γ := ZLattice.module_free ℝ Γ
      let bΓ := Module.Free.chooseBasis ℤ Γ
      have hfund : MeasureTheory.IsAddFundamentalDomain Γ
          (ZSpan.fundamentalDomain (bΓ.ofZLatticeBasis ℝ)) MeasureTheory.volume :=
        ZLattice.isAddFundamentalDomain bΓ MeasureTheory.volume
      rw [ZLattice.covolume_eq_measure_fundamentalDomain Γ MeasureTheory.volume hfund]
      have huniv : ZSpan.fundamentalDomain (bΓ.ofZLatticeBasis ℝ) = Set.univ := by
        ext x
        simp only [ZSpan.mem_fundamentalDomain, Set.mem_univ, iff_true]
        intro i
        exact False.elim (by
          have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ Γ) = 0 := by
            rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ Γ, finrank_euclideanSpace_fin]
          exact (Fintype.card_eq_zero_iff.mp hcard).false i)
      rw [huniv]
      have hvol1 : MeasureTheory.volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
        have hmp := PiLp.volume_preserving_ofLp (Fin 0)
        have hpre : (@WithLp.ofLp 2 (Fin 0 → ℝ)) ⁻¹' Set.univ = (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) := rfl
        rw [← hpre, hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet]
        have hpi : (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ (fun _ : Fin 0 => Set.univ) := by
          ext; simp
        rw [hpi, MeasureTheory.volume_pi_pi]
        simp
      rw [MeasureTheory.measureReal_def, hvol1, ENNReal.toReal_one]
  · have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
    obtain ⟨v, hv_mem, hv_lin, hv_mono, hv_min⟩ := exists_successive_minima d Γ d (le_refl d)
    have hprod_v : ∏ i : Fin d, ‖v i‖ ≤ (Real.sqrt (d : ℝ)) ^ d * ZLattice.covolume Γ :=
      successive_minima_prod_le hd Γ v hv_lin hv_mono hv_min
    let b_v : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
      basisOfLinearIndependentOfCardEqFinrank' v hv_lin (by simp [finrank_euclideanSpace_fin])
    have hbv_apply : ∀ i : Fin d, b_v i = v i := fun i => by simp [b_v]
    obtain ⟨w, hw_mem, hw_upper, hw_diag, hw_lower, hw_span⟩ :=
      exists_mahler_prefix d Γ b_v (fun i => by rw [hbv_apply]; exact hv_mem i) d (le_refl d)
    have hw_lin : LinearIndependent ℝ w := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      by_contra hne
      push_neg at hne
      have hSne : (Finset.univ.filter (fun i : Fin d => g i ≠ 0)).Nonempty := by
        obtain ⟨i, hi⟩ := hne
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let k := (Finset.univ.filter (fun i : Fin d => g i ≠ 0)).max' hSne
      have hk_ne : g k ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hSne)).2
      have h0 : b_v.repr (∑ i : Fin d, g i • w i) k = 0 := by rw [hg, map_zero, Finsupp.zero_apply]
      have hsum_apply : ∀ (s : Finset (Fin d)) (f : Fin d → (Fin d →₀ ℝ)),
          (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
      rw [map_sum, hsum_apply] at h0
      rw [Finset.sum_eq_single k] at h0
      · rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at h0
        have hdiag_pos : 0 < b_v.repr (w k) k := (hw_diag k).1
        rcases mul_eq_zero.mp h0 with hgk | hwk
        · exact hk_ne hgk
        · linarith
      · intro i _ hik
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
        by_cases hlt : i.val < k.val
        · rw [hw_upper i k hlt, mul_zero]
        · have hgt : k < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hik)
          have hgi0 : g i = 0 := by
            by_contra hgi
            have hle := Finset.le_max' (Finset.univ.filter (fun i : Fin d => g i ≠ 0)) i
              (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgi⟩)
            exact not_lt_of_ge hle hgt
          rw [hgi0, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ k))
    have hw_gen : Submodule.span ℤ (Set.range w) = Γ := by
      apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hw_mem i
      · intro x hxΓ
        exact hw_span x hxΓ (fun j hj => False.elim (by omega))
    have hw_norm : ∀ i : Fin d, ‖w i‖ ≤ (d : ℝ) * ‖v i‖ := by
      intro i
      rw [← b_v.sum_repr (w i)]
      calc ‖∑ j : Fin d, b_v.repr (w i) j • b_v j‖
          ≤ ∑ j : Fin d, ‖b_v.repr (w i) j • b_v j‖ := norm_sum_le _ _
        _ = ∑ j : Fin d, |b_v.repr (w i) j| * ‖v j‖ := by
            apply Finset.sum_congr rfl; intro j _; rw [norm_smul, Real.norm_eq_abs, hbv_apply]
        _ ≤ ∑ _j : Fin d, ‖v i‖ := by
            apply Finset.sum_le_sum
            intro j _
            by_cases hgt : i.val < j.val
            · rw [hw_upper i j hgt, abs_zero, zero_mul]
              exact norm_nonneg _
            · have hji : j ≤ i := not_lt.mp hgt
              have hle1 : |b_v.repr (w i) j| ≤ 1 := by
                by_cases hlt : j.val < i.val
                · linarith [hw_lower i j hlt]
                · have hjeq : j = i := Fin.ext (by omega)
                  rw [hjeq, abs_of_pos (hw_diag i).1]
                  exact (hw_diag i).2
              calc |b_v.repr (w i) j| * ‖v j‖
                  ≤ 1 * ‖v j‖ := mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
                _ = ‖v j‖ := one_mul _
                _ ≤ ‖v i‖ := hv_mono j i hji
        _ = (d : ℝ) * ‖v i‖ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    refine ⟨w, hw_mem, hw_lin, hw_gen, ?_⟩
    have hprod_w : ∏ i : Fin d, ‖w i‖ ≤ (d : ℝ) ^ d * ∏ i : Fin d, ‖v i‖ := by
      have hle_prod : ∀ s : Finset (Fin d), ∏ i ∈ s, ‖w i‖ ≤ ∏ i ∈ s, ((d : ℝ) * ‖v i‖) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hw_norm a) ih (Finset.prod_nonneg fun i _ => norm_nonneg _) (by positivity)
      calc ∏ i : Fin d, ‖w i‖
          ≤ ∏ i : Fin d, ((d : ℝ) * ‖v i‖) := hle_prod Finset.univ
        _ = (d : ℝ) ^ d * ∏ i : Fin d, ‖v i‖ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    have hsqd_le : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have hpow_le : (d : ℝ) ^ d * (Real.sqrt (d : ℝ)) ^ d ≤ ((2 : ℝ) * (d : ℝ)) ^ ((2 : ℝ) * (d : ℝ)) := by
      have hcast : ((2 : ℝ) * (d : ℝ)) ^ ((2 : ℝ) * (d : ℝ)) = ((2 : ℝ) * (d : ℝ)) ^ (2 * d) := by
        rw [← Real.rpow_natCast]
        congr 1; push_cast; ring
      rw [hcast]
      calc (d : ℝ) ^ d * (Real.sqrt (d : ℝ)) ^ d
          ≤ (d : ℝ) ^ d * (d : ℝ) ^ d := by
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqd_le d) (by positivity)
        _ = (d : ℝ) ^ (2 * d) := by rw [← pow_add, two_mul]
        _ ≤ ((2 : ℝ) * (d : ℝ)) ^ (2 * d) :=
            pow_le_pow_left₀ (Nat.cast_nonneg d) (by linarith [Nat.cast_nonneg (α := ℝ) d]) (2 * d)
    calc ∏ i : Fin d, ‖w i‖
        ≤ (d : ℝ) ^ d * ∏ i : Fin d, ‖v i‖ := hprod_w
      _ ≤ (d : ℝ) ^ d * ((Real.sqrt (d : ℝ)) ^ d * ZLattice.covolume Γ) :=
          mul_le_mul_of_nonneg_left hprod_v (by positivity)
      _ = ((d : ℝ) ^ d * (Real.sqrt (d : ℝ)) ^ d) * ZLattice.covolume Γ := by ring
      _ ≤ ((2 : ℝ) * (d : ℝ)) ^ ((2 : ℝ) * (d : ℝ)) * ZLattice.covolume Γ :=
          mul_le_mul_of_nonneg_right hpow_le (le_of_lt (ZLattice.covolume_pos Γ MeasureTheory.volume))
    exact le_refl _

/-! ### Part 5: Claim 13 (Lemma 7.4, Bohr set doubling) and its proof -/

noncomputable def bohrNorm {p : ℕ} (Λ : Finset (ZMod p)) (x : ZMod p) : ℝ :=
  Real.sqrt ((1 / ((Λ.card : ℝ) ^ 2)) *
    ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, (distInt (((x * (ξ - ξ')).val : ℝ) / (p : ℝ))) ^ 2)

open Classical in
noncomputable def bohrSet {p : ℕ} [NeZero p] (Λ : Finset (ZMod p)) : Finset (ZMod p) :=
  Finset.univ.filter (fun x => bohrNorm Λ x ≤ 1 / 100)

/-- Lemma 7.4 (Bohr set cardinality and doubling bound). -/
def claim_13 : Prop :=
  ∀ (ε₀ : ℝ), 0 < ε₀ → ε₀ < 25 →
  ∀ (ε₁ : ℝ), 0 < ε₁ →
  ∃ (ε₂_max : ℝ), 0 < ε₂_max ∧
  ∀ (ε₂ : ℝ), 0 < ε₂ → ε₂ < ε₂_max →
  ∃ (C : ℝ), 0 < C ∧
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (p : ℕ) [Fact p.Prime], (n : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ) →
  ∀ (dnum : ℕ), n ≤ dnum → dnum ≤ n * n →
  ∀ (V : Submodule (ZMod p) (Fin n → ZMod p)) (a : Fin n → ZMod p),
    V ∈ combGrassmannian n p dnum →
    isExceptional n p (1 / 4 - ε₀ / 100) ε₁ V →
    (∀ x : Fin n → ZMod p, x ∈ V ↔ ∑ j : Fin n, x j * a j = 0) →
    let A := bohrSet (spectrum a ε₂)
    C⁻¹ * (2 : ℝ) ^ ((n : ℝ) - (dnum : ℝ) / (n : ℝ)) ≤ (A.card : ℝ) ∧
    (A.card : ℝ) ≤ ((iterSum A 2).card : ℝ) ∧
    ((iterSum A 2).card : ℝ) ≤ C * (2 : ℝ) ^ ((n : ℝ) - (dnum : ℝ) / (n : ℝ))

private lemma sqrt_sum_sq_add_le {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i) :
    Real.sqrt (∑ i ∈ s, (u i + v i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, (u i) ^ 2) + Real.sqrt (∑ i ∈ s, (v i) ^ 2) := by
  have hsu : 0 ≤ ∑ i ∈ s, (u i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsv : 0 ≤ ∑ i ∈ s, (v i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [Real.sqrt_le_left (by positivity)]
  have hcs : (∑ i ∈ s, u i * v i) ^ 2 ≤ (∑ i ∈ s, (u i) ^ 2) * (∑ i ∈ s, (v i) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq s u v
  have huv_nn : 0 ≤ ∑ i ∈ s, u i * v i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hu i hi) (hv i hi)
  have hcs_sqrt : ∑ i ∈ s, u i * v i ≤
      Real.sqrt (∑ i ∈ s, (u i) ^ 2) * Real.sqrt (∑ i ∈ s, (v i) ^ 2) := by
    rw [← Real.sqrt_mul hsu]
    exact Real.le_sqrt_of_sq_le hcs
  have hexp : ∑ i ∈ s, (u i + v i) ^ 2 =
      ∑ i ∈ s, (u i) ^ 2 + 2 * (∑ i ∈ s, u i * v i) + ∑ i ∈ s, (v i) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsq : (Real.sqrt (∑ i ∈ s, (u i) ^ 2) + Real.sqrt (∑ i ∈ s, (v i) ^ 2)) ^ 2 =
      ∑ i ∈ s, (u i) ^ 2 +
        2 * (Real.sqrt (∑ i ∈ s, (u i) ^ 2) * Real.sqrt (∑ i ∈ s, (v i) ^ 2)) +
        ∑ i ∈ s, (v i) ^ 2 := by
    rw [add_sq, Real.sq_sqrt hsu, Real.sq_sqrt hsv]
    ring
  linarith

private lemma bohrNorm_add_le {p : ℕ} [Fact p.Prime] (Λ : Finset (ZMod p)) (x y : ZMod p) :
    bohrNorm Λ (x + y) ≤ bohrNorm Λ x + bohrNorm Λ y := by
  by_cases hΛ : Λ.card = 0
  · simp [bohrNorm, hΛ]
  · have hΛpos : (0 : ℝ) < (Λ.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hΛ
    have hfactor : ∀ z : ZMod p, bohrNorm Λ z =
        (Λ.card : ℝ)⁻¹ * Real.sqrt (∑ q ∈ Λ ×ˢ Λ,
          (distInt (((z * (q.1 - q.2)).val : ℝ) / (p : ℝ))) ^ 2) := by
      intro z
      unfold bohrNorm
      rw [one_div, Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq hΛpos.le,
        Finset.sum_product]
    rw [hfactor (x + y), hfactor x, hfactor y, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hpt : ∑ q ∈ Λ ×ˢ Λ, (distInt ((((x + y) * (q.1 - q.2)).val : ℝ) / (p : ℝ))) ^ 2 ≤
        ∑ q ∈ Λ ×ˢ Λ,
          (distInt (((x * (q.1 - q.2)).val : ℝ) / (p : ℝ)) +
           distInt (((y * (q.1 - q.2)).val : ℝ) / (p : ℝ))) ^ 2 := by
      refine Finset.sum_le_sum fun q _ => ?_
      have htri : distInt ((((x + y) * (q.1 - q.2)).val : ℝ) / (p : ℝ)) ≤
          distInt (((x * (q.1 - q.2)).val : ℝ) / (p : ℝ)) +
          distInt (((y * (q.1 - q.2)).val : ℝ) / (p : ℝ)) := by
        rw [add_mul]
        exact distInt_zmod_add_le (x * (q.1 - q.2)) (y * (q.1 - q.2))
      exact pow_le_pow_left₀ (distInt_nonneg _) htri 2
    exact (Real.sqrt_le_sqrt hpt).trans (sqrt_sum_sq_add_le (Λ ×ˢ Λ)
      (fun q => distInt (((x * (q.1 - q.2)).val : ℝ) / (p : ℝ)))
      (fun q => distInt (((y * (q.1 - q.2)).val : ℝ) / (p : ℝ)))
      (fun _ _ => distInt_nonneg _) (fun _ _ => distInt_nonneg _))

private lemma bohrNorm_zero {p : ℕ} [Fact p.Prime] (Λ : Finset (ZMod p)) :
    bohrNorm Λ 0 = 0 := by
  have h0 : distInt (0 : ℝ) = 0 := by simp [distInt]
  simp [bohrNorm, h0]

private lemma sum_fin_mem_iterSum {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) : ∀ (k : ℕ) (t : Fin k → G), (∀ i, t i ∈ A) → (∑ i : Fin k, t i) ∈ iterSum A k
  | 0, _, _ => by simp [iterSum]
  | k + 1, t, ht => by
    rw [Fin.sum_univ_castSucc]
    exact Finset.add_mem_add
      (sum_fin_mem_iterSum A k (fun i => t i.castSucc) (fun i => ht i.castSucc))
      (ht (Fin.last k))

private lemma exists_large_k_bohr (C₀ : ℕ) (hC₀ : 1 ≤ C₀) :
    ∃ k : ℕ, 4 ≤ k ∧
      2 * (C₀ : ℝ) ^ 2 * (Nat.choose (C₀ + k - 3) (k - 2) : ℝ) *
        (1 - 1 / 10000 : ℝ) ^ (2 * k - 2) ≤ 1 := by
  set r : ℝ := (1 - 1 / 10000 : ℝ) ^ 2
  have hr0 : 0 < r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  have hlim : Filter.Tendsto (fun k : ℕ => ((k : ℝ) ^ C₀) * r ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one C₀ hr0.le hr1
  have hbound_ev : ∀ᶠ k : ℕ in Filter.atTop,
      ((k : ℝ) ^ C₀) * r ^ k ≤ r / (2 * (C₀ : ℝ) ^ 2 * (2 : ℝ) ^ C₀) := by
    have hpos : 0 < r / (2 * (C₀ : ℝ) ^ 2 * (2 : ℝ) ^ C₀) := by positivity
    exact (Filter.Tendsto.eventually hlim (gt_mem_nhds hpos)).mono fun k hk => hk.le
  rcases (hbound_ev.and (Filter.eventually_ge_atTop (max 4 C₀))).exists with ⟨k, hk_bd, hk_ge⟩
  have hk4 : 4 ≤ k := le_trans (le_max_left _ _) hk_ge
  have hkC : C₀ ≤ k := le_trans (le_max_right _ _) hk_ge
  refine ⟨k, hk4, ?_⟩
  have hchoose_symm : Nat.choose (C₀ + k - 3) (k - 2) = Nat.choose (C₀ + k - 3) (C₀ - 1) := by
    rw [← Nat.choose_symm (show k - 2 ≤ C₀ + k - 3 by omega)]
    congr 1; omega
  have hchoose_le : (Nat.choose (C₀ + k - 3) (k - 2) : ℝ) ≤ (2 * (k : ℝ)) ^ C₀ := by
    rw [hchoose_symm]
    have h1 : Nat.choose (C₀ + k - 3) (C₀ - 1) ≤ (C₀ + k - 3) ^ (C₀ - 1) :=
      Nat.choose_le_pow (C₀ + k - 3) (C₀ - 1)
    have h2 : (C₀ + k - 3) ^ (C₀ - 1) ≤ (2 * k) ^ C₀ := by
      calc (C₀ + k - 3) ^ (C₀ - 1)
          ≤ (2 * k) ^ (C₀ - 1) := Nat.pow_le_pow_left (by omega) _
        _ ≤ (2 * k) ^ C₀ := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast le_trans h1 h2
  have hpow_r : (1 - 1 / 10000 : ℝ) ^ (2 * k - 2) = r ^ k / r := by
    have h2k : 2 * k = (2 * k - 2) + 2 := by omega
    have hmul : (1 - 1 / 10000 : ℝ) ^ (2 * k - 2) * r = r ^ k := by
      dsimp only [r]
      rw [← pow_add, ← h2k, pow_mul]
    rw [eq_div_iff hr0.ne']
    exact hmul
  rw [hpow_r]
  have hden_pos : 0 < 2 * (C₀ : ℝ) ^ 2 * (2 : ℝ) ^ C₀ := by positivity
  calc 2 * (C₀ : ℝ) ^ 2 * (Nat.choose (C₀ + k - 3) (k - 2) : ℝ) * (r ^ k / r)
      ≤ 2 * (C₀ : ℝ) ^ 2 * (2 * (k : ℝ)) ^ C₀ * (r ^ k / r) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hchoose_le (by positivity))
          (by positivity)
    _ = (2 * (C₀ : ℝ) ^ 2 * (2 : ℝ) ^ C₀) * (((k : ℝ) ^ C₀) * r ^ k) / r := by
        rw [mul_pow]; ring
    _ ≤ (2 * (C₀ : ℝ) ^ 2 * (2 : ℝ) ^ C₀) * (r / (2 * (C₀ : ℝ) ^ 2 * (2 : ℝ) ^ C₀)) / r := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk_bd hden_pos.le) hr0.le
    _ = 1 := by field_simp [hr0.ne', hden_pos.ne']

private lemma bohr_fourier_mul_conj {p : ℕ} [Fact p.Prime] (Λ : Finset (ZMod p)) (x : ZMod p) :
    let h : ZMod p → ℂ := fun y => ((Λ.card : ℂ)⁻¹) * ∑ ξ ∈ Λ, ep p (y * ξ)
    h x * starRingEnd ℂ (h x) =
      (((Λ.card : ℝ) ^ 2)⁻¹ : ℝ) * ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, ep p (x * (ξ - ξ')) := by
  intro h
  dsimp only [h]
  rw [map_mul, map_inv₀, map_natCast, map_sum]
  have hcast : ((Λ.card : ℂ)⁻¹ * (Λ.card : ℂ)⁻¹) = ((((Λ.card : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
    push_cast; ring
  calc ((Λ.card : ℂ)⁻¹ * ∑ ξ ∈ Λ, ep p (x * ξ)) *
        ((Λ.card : ℂ)⁻¹ * ∑ ξ' ∈ Λ, starRingEnd ℂ (ep p (x * ξ')))
      = ((Λ.card : ℂ)⁻¹ * (Λ.card : ℂ)⁻¹) *
          ((∑ ξ ∈ Λ, ep p (x * ξ)) * (∑ ξ' ∈ Λ, starRingEnd ℂ (ep p (x * ξ')))) := by ring
    _ = ((Λ.card : ℂ)⁻¹ * (Λ.card : ℂ)⁻¹) *
          ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, ep p (x * ξ) * starRingEnd ℂ (ep p (x * ξ')) := by
        rw [Finset.sum_mul_sum]
    _ = ((((Λ.card : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, ep p (x * (ξ - ξ')) := by
        rw [hcast]
        congr 1
        refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun ξ' _ => ?_
        rw [star_ep, ← ep_add]
        congr 1; ring

private lemma bohr_fourier_sq {p : ℕ} [Fact p.Prime] (Λ : Finset (ZMod p)) (x : ZMod p) :
    let h : ZMod p → ℂ := fun y => ((Λ.card : ℂ)⁻¹) * ∑ ξ ∈ Λ, ep p (y * ξ)
    ‖h x‖ ^ 2 = ((Λ.card : ℝ) ^ 2)⁻¹ *
      ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, Real.cos (2 * Real.pi * (((x * (ξ - ξ')).val : ℝ) / (p : ℝ))) := by
  intro h
  have hnorm : (‖h x‖ ^ 2 : ℝ) = (h x * starRingEnd ℂ (h x)).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hnorm, bohr_fourier_mul_conj Λ x, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun ξ' _ => ?_
  rw [ep_re, mul_div_assoc]

private lemma bohr_parseval {p : ℕ} [Fact p.Prime] (Λ : Finset (ZMod p)) (hΛ_ne : (Λ.card : ℝ) ≠ 0) :
    let h : ZMod p → ℂ := fun y => ((Λ.card : ℂ)⁻¹) * ∑ ξ ∈ Λ, ep p (y * ξ)
    ∑ x : ZMod p, ‖h x‖ ^ 2 = (p : ℝ) / (Λ.card : ℝ) := by
  intro h
  have hsumC : ∑ x : ZMod p, (h x * starRingEnd ℂ (h x)) = (((p : ℝ) / (Λ.card : ℝ) : ℝ) : ℂ) := by
    have hterm : ∀ x : ZMod p, h x * starRingEnd ℂ (h x) =
        (((Λ.card : ℝ) ^ 2)⁻¹ : ℝ) * ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, ep p (x * (ξ - ξ')) :=
      bohr_fourier_mul_conj Λ
    simp_rw [hterm]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∑ ξ ∈ Λ, ∑ x : ZMod p, ∑ ξ' ∈ Λ, ep p (x * (ξ - ξ')) =
        (Λ.card : ℂ) * (p : ℂ) := by
      have hstep : ∀ ξ ∈ Λ, ∑ x : ZMod p, ∑ ξ' ∈ Λ, ep p (x * (ξ - ξ')) = (p : ℂ) := by
        intro ξ hξ
        rw [Finset.sum_comm]
        have h1 : ∀ ξ' ∈ Λ, ∑ x : ZMod p, ep p (x * (ξ - ξ')) = if ξ' = ξ then (p : ℂ) else 0 := by
          intro ξ' _
          have hcomm : (∑ x : ZMod p, ep p (x * (ξ - ξ'))) = ∑ x : ZMod p, ep p ((ξ - ξ') * x) :=
            Finset.sum_congr rfl fun x _ => by rw [mul_comm]
          rw [hcomm, sum_ep_mul]
          by_cases hEq : ξ' = ξ
          · subst hEq; simp
          · have hne : ξ - ξ' ≠ 0 := sub_ne_zero.mpr (Ne.symm hEq)
            simp [hEq, hne]
        rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' Λ ξ, if_pos hξ]
      rw [Finset.sum_congr rfl hstep, Finset.sum_const, nsmul_eq_mul]
    rw [hinner]
    have hΛc : (Λ.card : ℂ) ≠ 0 := by exact_mod_cast hΛ_ne
    push_cast
    field_simp [hΛc]
  have hre := congrArg Complex.re hsumC
  rw [Complex.re_sum, Complex.ofReal_re] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma bohr_card_lb {p : ℕ} [Fact p.Prime] (Λ : Finset (ZMod p)) (C₀ k : ℕ)
    (C dpm : ℝ) (n : ℕ)
    (hC0_pos : (0 : ℝ) < (C₀ : ℝ)) (hC_pos : 0 < C)
    (hk4 : 4 ≤ k)
    (hk_bd : 2 * (C₀ : ℝ) ^ 2 * (Nat.choose (C₀ + k - 3) (k - 2) : ℝ) *
      (1 - 1 / 10000 : ℝ) ^ (2 * k - 2) ≤ 1)
    (hC_ge : 2 * (Nat.choose (C₀ + k - 3) (k - 2) : ℝ) * (C₀ : ℝ) ≤ C)
    (hΛ_lo : (C₀ : ℝ)⁻¹ * (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ) ≤ (Λ.card : ℝ))
    (hkΛ_hi : ((iterSum Λ k).card : ℝ) ≤
      (Nat.choose (C₀ + k - 3) (k - 2) : ℝ) * (C₀ : ℝ) *
        (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ)) :
    C⁻¹ * (2 : ℝ) ^ ((n : ℝ) - dpm) ≤ ((bohrSet Λ).card : ℝ) := by
  set A := bohrSet Λ
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) - dpm) := Real.rpow_pos_of_pos (by norm_num) _
  have hpow_neg : (2 : ℝ) ^ (-((n : ℝ) - dpm)) = ((2 : ℝ) ^ ((n : ℝ) - dpm))⁻¹ :=
    Real.rpow_neg (by norm_num) _
  have hΛ_pos : (0 : ℝ) < (Λ.card : ℝ) := by
    have : 0 < (C₀ : ℝ)⁻¹ * (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ) := by positivity
    linarith
  have hΛ_ne : (Λ.card : ℝ) ≠ 0 := hΛ_pos.ne'
  set h : ZMod p → ℂ := fun x => ((Λ.card : ℂ)⁻¹) * ∑ ξ ∈ Λ, ep p (x * ξ)
  have hh_sq := bohr_fourier_sq Λ
  have hparseval := bohr_parseval Λ hΛ_ne
  let tuples : Finset (Fin k → ZMod p) := Fintype.piFinset (fun _ : Fin k => Λ)
  let rk : ZMod p → ℕ := fun ξ => (tuples.filter (fun t => ∑ i : Fin k, t i = ξ)).card
  have htuples_card : tuples.card = Λ.card ^ k := by
    simp [tuples, Fintype.card_piFinset]
  have hrk_sum : ∑ ξ ∈ iterSum Λ k, (rk ξ : ℝ) = (Λ.card : ℝ) ^ k := by
    have hnat : ∑ ξ ∈ iterSum Λ k, rk ξ = tuples.card := by
      symm
      exact Finset.card_eq_sum_card_fiberwise fun t ht =>
        sum_fin_mem_iterSum Λ k t (fun i => (Fintype.mem_piFinset.mp ht) i)
    rw [← Nat.cast_sum, hnat, htuples_card, Nat.cast_pow]
  have hrk_cs : ((Λ.card : ℝ) ^ k) ^ 2 ≤
      ((iterSum Λ k).card : ℝ) * ∑ ξ : ZMod p, (rk ξ : ℝ) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (iterSum Λ k) (fun _ => (1 : ℝ)) (fun ξ => (rk ξ : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hrk_sum] at h1
    have h2 : ∑ ξ ∈ iterSum Λ k, (rk ξ : ℝ) ^ 2 ≤ ∑ ξ : ZMod p, (rk ξ : ℝ) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  have hF_rk : ∀ x : ZMod p,
      ∑ ξ : ZMod p, (rk ξ : ℂ) * ep p (x * ξ) = ((Λ.card : ℂ) * h x) ^ k := by
    intro x
    have h1 : ∑ ξ : ZMod p, (rk ξ : ℂ) * ep p (x * ξ) =
        ∑ t ∈ tuples, ep p (x * ∑ i : Fin k, t i) := by
      have hstep : ∀ ξ : ZMod p, (rk ξ : ℂ) * ep p (x * ξ) =
          ∑ t ∈ tuples.filter (fun t => ∑ i : Fin k, t i = ξ), ep p (x * ∑ i : Fin k, t i) := by
        intro ξ
        have hcongr : ∑ t ∈ tuples.filter (fun t => ∑ i : Fin k, t i = ξ), ep p (x * ∑ i : Fin k, t i) =
            ∑ _t ∈ tuples.filter (fun t => ∑ i : Fin k, t i = ξ), ep p (x * ξ) :=
          Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      simp_rw [hstep]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    rw [h1]
    have h2 : ∑ t ∈ tuples, ep p (x * ∑ i : Fin k, t i) =
        ∑ t ∈ tuples, ∏ i : Fin k, ep p (x * t i) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum, ep_sum]
    rw [h2]
    have h3 : ∑ t ∈ tuples, ∏ i : Fin k, ep p (x * t i) =
        ∏ _i : Fin k, ∑ ξ ∈ Λ, ep p (x * ξ) :=
      (Finset.prod_univ_sum (fun _ : Fin k => Λ) (fun _ ξ => ep p (x * ξ))).symm
    rw [h3, Finset.prod_const, Finset.card_fin]
    dsimp only [h]
    have hΛc : (Λ.card : ℂ) ≠ 0 := by exact_mod_cast hΛ_ne
    rw [← mul_assoc, mul_inv_cancel₀ hΛc, one_mul]
  have hplanch : ∑ x : ZMod p, ‖((Λ.card : ℂ) * h x) ^ k‖ ^ 2 =
      (p : ℝ) * ∑ ξ : ZMod p, (rk ξ : ℝ) ^ 2 := by
    have hsumC : ∑ x : ZMod p,
        ((∑ ξ : ZMod p, (rk ξ : ℂ) * ep p (x * ξ)) *
          starRingEnd ℂ (∑ ξ' : ZMod p, (rk ξ' : ℂ) * ep p (x * ξ'))) =
        ((p : ℝ) * ∑ ξ : ZMod p, (rk ξ : ℝ) ^ 2 : ℝ) := by
      have hterm : ∀ x : ZMod p,
          (∑ ξ : ZMod p, (rk ξ : ℂ) * ep p (x * ξ)) *
            starRingEnd ℂ (∑ ξ' : ZMod p, (rk ξ' : ℂ) * ep p (x * ξ')) =
          ∑ ξ : ZMod p, ∑ ξ' : ZMod p,
            ((rk ξ : ℂ) * (rk ξ' : ℂ)) * ep p (x * (ξ - ξ')) := by
        intro x
        rw [map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun ξ' _ => ?_
        rw [map_mul, map_natCast, star_ep]
        calc ((rk ξ : ℂ) * ep p (x * ξ)) * ((rk ξ' : ℂ) * ep p (-(x * ξ')))
            = ((rk ξ : ℂ) * (rk ξ' : ℂ)) * (ep p (x * ξ) * ep p (-(x * ξ'))) := by ring
          _ = ((rk ξ : ℂ) * (rk ξ' : ℂ)) * ep p (x * (ξ - ξ')) := by
              rw [← ep_add]; congr 2; ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hstep : ∀ ξ : ZMod p,
          ∑ x : ZMod p, ∑ ξ' : ZMod p, ((rk ξ : ℂ) * (rk ξ' : ℂ)) * ep p (x * (ξ - ξ')) =
          (p : ℂ) * (rk ξ : ℂ) ^ 2 := by
        intro ξ
        rw [Finset.sum_comm]
        have h1 : ∀ ξ' : ZMod p,
            ∑ x : ZMod p, ((rk ξ : ℂ) * (rk ξ' : ℂ)) * ep p (x * (ξ - ξ')) =
            if ξ' = ξ then (p : ℂ) * (rk ξ : ℂ) ^ 2 else 0 := by
          intro ξ'
          rw [← Finset.mul_sum]
          have hcomm : (∑ x : ZMod p, ep p (x * (ξ - ξ'))) = ∑ x : ZMod p, ep p ((ξ - ξ') * x) :=
            Finset.sum_congr rfl fun x _ => by rw [mul_comm]
          rw [hcomm, sum_ep_mul]
          by_cases hEq : ξ' = ξ
          · subst hEq; simp [sq]; ring
          · have hne : ξ - ξ' ≠ 0 := sub_ne_zero.mpr (Ne.symm hEq)
            simp [hEq, hne]
        rw [Finset.sum_congr rfl (fun ξ' _ => h1 ξ'), Finset.sum_ite_eq' Finset.univ ξ,
          if_pos (Finset.mem_univ ξ)]
      rw [Finset.sum_congr rfl (fun ξ _ => hstep ξ), ← Finset.mul_sum]
      push_cast; rfl
    have hre := congrArg Complex.re hsumC
    rw [Complex.re_sum, Complex.ofReal_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hF_rk x, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hkΛ_pos : (0 : ℝ) < ((iterSum Λ k).card : ℝ) := by
    have h1 : (0 : ℝ) < ((Λ.card : ℝ) ^ k) ^ 2 := by positivity
    by_contra hle
    push Not at hle
    have h0 : ((iterSum Λ k).card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [h0, zero_mul] at hrk_cs
    linarith
  have h2k_lb : (p : ℝ) / ((iterSum Λ k).card : ℝ) ≤ ∑ x : ZMod p, ‖h x‖ ^ (2 * k) := by
    have hfactor : ∑ x : ZMod p, ‖((Λ.card : ℂ) * h x) ^ k‖ ^ 2 =
        ((Λ.card : ℝ) ^ k) ^ 2 * ∑ x : ZMod p, ‖h x‖ ^ (2 * k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [norm_pow, norm_mul, Complex.norm_natCast, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
        mul_comm k 2]
    rw [hfactor] at hplanch
    rw [div_le_iff₀ hkΛ_pos]
    have hmul := mul_le_mul_of_nonneg_left hrk_cs hp_pos.le
    have heq : (p : ℝ) * (((iterSum Λ k).card : ℝ) * ∑ ξ : ZMod p, (rk ξ : ℝ) ^ 2) =
        ((iterSum Λ k).card : ℝ) * ((p : ℝ) * ∑ ξ : ZMod p, (rk ξ : ℝ) ^ 2) := by ring
    rw [heq, ← hplanch] at hmul
    have hΛ2k_pos : (0 : ℝ) < ((Λ.card : ℝ) ^ k) ^ 2 := by positivity
    have hlin : ((Λ.card : ℝ) ^ k) ^ 2 * (p : ℝ) ≤
        ((Λ.card : ℝ) ^ k) ^ 2 * ((∑ x : ZMod p, ‖h x‖ ^ (2 * k)) * ((iterSum Λ k).card : ℝ)) := by
      linarith
    exact le_of_mul_le_mul_left hlin hΛ2k_pos
  set S : Finset (ZMod p) := Finset.univ.filter (fun x => (1 - 1 / 10000 : ℝ) ≤ ‖h x‖)
  have hS_sub : S ⊆ A := by
    intro x hx
    have hhx : (1 - 1 / 10000 : ℝ) ≤ ‖h x‖ := (Finset.mem_filter.mp hx).2
    have hsq_ge : (1 - 1 / 10000 : ℝ) ^ 2 ≤ ‖h x‖ ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hhx 2
    have hsq_le : ‖h x‖ ^ 2 ≤ 1 - 8 * (bohrNorm Λ x) ^ 2 := by
      rw [hh_sq x]
      have hbn_sq : (bohrNorm Λ x) ^ 2 = ((Λ.card : ℝ) ^ 2)⁻¹ *
          ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, (distInt (((x * (ξ - ξ')).val : ℝ) / (p : ℝ))) ^ 2 := by
        unfold bohrNorm
        rw [Real.sq_sqrt (by positivity), one_div]
      rw [hbn_sq]
      have hsum_ub : ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ,
          Real.cos (2 * Real.pi * (((x * (ξ - ξ')).val : ℝ) / (p : ℝ))) ≤
          ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ,
            (1 - 8 * (distInt (((x * (ξ - ξ')).val : ℝ) / (p : ℝ))) ^ 2) :=
        Finset.sum_le_sum fun ξ _ => Finset.sum_le_sum fun ξ' _ => cos_le_one_sub_eight_sq _
      have hsum_eval : ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ,
          (1 - 8 * (distInt (((x * (ξ - ξ')).val : ℝ) / (p : ℝ))) ^ 2) =
          (Λ.card : ℝ) ^ 2 - 8 * ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ,
            (distInt (((x * (ξ - ξ')).val : ℝ) / (p : ℝ))) ^ 2 := by
        simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          ← Finset.mul_sum]
        ring
      rw [hsum_eval] at hsum_ub
      have hmul := mul_le_mul_of_nonneg_left hsum_ub (show (0 : ℝ) ≤ ((Λ.card : ℝ) ^ 2)⁻¹ by positivity)
      have hsimp : ((Λ.card : ℝ) ^ 2)⁻¹ *
          ((Λ.card : ℝ) ^ 2 - 8 * ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ,
            (distInt (((x * (ξ - ξ')).val : ℝ) / (p : ℝ))) ^ 2) =
          1 - 8 * (((Λ.card : ℝ) ^ 2)⁻¹ * ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ,
            (distInt (((x * (ξ - ξ')).val : ℝ) / (p : ℝ))) ^ 2) := by
        field_simp [hΛ_ne]
      linarith
    simp only [A, bohrSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have hbn_sq_le : (bohrNorm Λ x) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
      have hnum : (1 : ℝ) - (1 - 1 / 10000 : ℝ) ^ 2 ≤ 8 * (1 / 100 : ℝ) ^ 2 := by norm_num
      linarith
    have hbn_nn : 0 ≤ bohrNorm Λ x := Real.sqrt_nonneg _
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num : (0 : ℝ) ≤ 1 / 100)
      (by linarith : (bohrNorm Λ x) ^ 2 ≤ (1 / 100 : ℝ) ^ 2)
  have hcompl_ub : ∑ x ∈ Finset.univ.filter (fun x => ¬ (1 - 1 / 10000 : ℝ) ≤ ‖h x‖),
      ‖h x‖ ^ (2 * k) ≤ (1 / 2 : ℝ) * ((p : ℝ) / ((iterSum Λ k).card : ℝ)) := by
    have hterm_le : ∀ x ∈ Finset.univ.filter (fun x => ¬ (1 - 1 / 10000 : ℝ) ≤ ‖h x‖),
        ‖h x‖ ^ (2 * k) ≤ (1 - 1 / 10000 : ℝ) ^ (2 * k - 2) * ‖h x‖ ^ 2 := by
      intro x hx
      have hlt : ‖h x‖ < 1 - 1 / 10000 := not_le.mp (Finset.mem_filter.mp hx).2
      have hpow : ‖h x‖ ^ (2 * k) = ‖h x‖ ^ (2 * k - 2) * ‖h x‖ ^ 2 := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hlt.le (2 * k - 2)) (sq_nonneg _)
    have h1 : ∑ x ∈ Finset.univ.filter (fun x => ¬ (1 - 1 / 10000 : ℝ) ≤ ‖h x‖),
        ‖h x‖ ^ (2 * k) ≤ (1 - 1 / 10000 : ℝ) ^ (2 * k - 2) * ((p : ℝ) / (Λ.card : ℝ)) := by
      calc ∑ x ∈ Finset.univ.filter (fun x => ¬ (1 - 1 / 10000 : ℝ) ≤ ‖h x‖), ‖h x‖ ^ (2 * k)
          ≤ ∑ x ∈ Finset.univ.filter (fun x => ¬ (1 - 1 / 10000 : ℝ) ≤ ‖h x‖),
              (1 - 1 / 10000 : ℝ) ^ (2 * k - 2) * ‖h x‖ ^ 2 := Finset.sum_le_sum hterm_le
        _ = (1 - 1 / 10000 : ℝ) ^ (2 * k - 2) *
              ∑ x ∈ Finset.univ.filter (fun x => ¬ (1 - 1 / 10000 : ℝ) ≤ ‖h x‖), ‖h x‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ ≤ (1 - 1 / 10000 : ℝ) ^ (2 * k - 2) * ∑ x : ZMod p, ‖h x‖ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (by positivity)
        _ = (1 - 1 / 10000 : ℝ) ^ (2 * k - 2) * ((p : ℝ) / (Λ.card : ℝ)) := by rw [hparseval]
    refine h1.trans ?_
    have hratio : ((iterSum Λ k).card : ℝ) ≤
        (Nat.choose (C₀ + k - 3) (k - 2) : ℝ) * (C₀ : ℝ) ^ 2 * (Λ.card : ℝ) := by
      have hΛ_ge : (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ) ≤ (C₀ : ℝ) * (Λ.card : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hΛ_lo hC0_pos.le
        have hsimp : (C₀ : ℝ) * ((C₀ : ℝ)⁻¹ * (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ)) =
            (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ) := by field_simp [hC0_pos.ne']
        linarith
      calc ((iterSum Λ k).card : ℝ)
          ≤ (Nat.choose (C₀ + k - 3) (k - 2) : ℝ) * (C₀ : ℝ) *
              ((2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ)) := by linarith
        _ ≤ (Nat.choose (C₀ + k - 3) (k - 2) : ℝ) * (C₀ : ℝ) * ((C₀ : ℝ) * (Λ.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hΛ_ge (by positivity)
        _ = (Nat.choose (C₀ + k - 3) (k - 2) : ℝ) * (C₀ : ℝ) ^ 2 * (Λ.card : ℝ) := by ring
    have hsmall : (1 - 1 / 10000 : ℝ) ^ (2 * k - 2) * ((iterSum Λ k).card : ℝ) ≤
        (1 / 2 : ℝ) * (Λ.card : ℝ) := by
      calc (1 - 1 / 10000 : ℝ) ^ (2 * k - 2) * ((iterSum Λ k).card : ℝ)
          ≤ (1 - 1 / 10000 : ℝ) ^ (2 * k - 2) *
              ((Nat.choose (C₀ + k - 3) (k - 2) : ℝ) * (C₀ : ℝ) ^ 2 * (Λ.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = ((1 / 2 : ℝ) * (2 * (C₀ : ℝ) ^ 2 * (Nat.choose (C₀ + k - 3) (k - 2) : ℝ) *
              (1 - 1 / 10000 : ℝ) ^ (2 * k - 2))) * (Λ.card : ℝ) := by ring
        _ ≤ ((1 / 2 : ℝ) * 1) * (Λ.card : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ hΛ_pos.le
            linarith
        _ = (1 / 2 : ℝ) * (Λ.card : ℝ) := by ring
    rw [show (1 / 2 : ℝ) * ((p : ℝ) / ((iterSum Λ k).card : ℝ)) =
          (p : ℝ) / (2 * ((iterSum Λ k).card : ℝ)) by ring,
        show (1 - 1 / 10000 : ℝ) ^ (2 * k - 2) * ((p : ℝ) / (Λ.card : ℝ)) =
          ((1 - 1 / 10000 : ℝ) ^ (2 * k - 2) * (p : ℝ)) / (Λ.card : ℝ) by ring,
        div_le_div_iff₀ hΛ_pos (by positivity)]
    have hrew : ((1 - 1 / 10000 : ℝ) ^ (2 * k - 2) * (p : ℝ)) * (2 * ((iterSum Λ k).card : ℝ)) =
        (2 * ((1 - 1 / 10000 : ℝ) ^ (2 * k - 2) * ((iterSum Λ k).card : ℝ))) * (p : ℝ) := by ring
    rw [hrew, mul_comm (p : ℝ) (Λ.card : ℝ)]
    exact mul_le_mul_of_nonneg_right (by linarith) hp_pos.le
  have hsplit : ∑ x : ZMod p, ‖h x‖ ^ (2 * k) =
      ∑ x ∈ S, ‖h x‖ ^ (2 * k) +
      ∑ x ∈ Finset.univ.filter (fun x => ¬ (1 - 1 / 10000 : ℝ) ≤ ‖h x‖), ‖h x‖ ^ (2 * k) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x => (1 - 1 / 10000 : ℝ) ≤ ‖h x‖) (fun x => ‖h x‖ ^ (2 * k))).symm
  have hS_sum_lb : (1 / 2 : ℝ) * ((p : ℝ) / ((iterSum Λ k).card : ℝ)) ≤
      ∑ x ∈ S, ‖h x‖ ^ (2 * k) := by linarith
  have hh_le_one : ∀ x : ZMod p, ‖h x‖ ≤ 1 := by
    intro x
    dsimp only [h]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have htri : ‖∑ ξ ∈ Λ, ep p (x * ξ)‖ ≤ (Λ.card : ℝ) := by
      calc ‖∑ ξ ∈ Λ, ep p (x * ξ)‖
          ≤ ∑ ξ ∈ Λ, ‖ep p (x * ξ)‖ := norm_sum_le _ _
        _ = ∑ _ξ ∈ Λ, (1 : ℝ) := Finset.sum_congr rfl fun ξ _ => norm_ep _
        _ = (Λ.card : ℝ) := by simp
    calc (Λ.card : ℝ)⁻¹ * ‖∑ ξ ∈ Λ, ep p (x * ξ)‖
        ≤ (Λ.card : ℝ)⁻¹ * (Λ.card : ℝ) := mul_le_mul_of_nonneg_left htri (by positivity)
      _ = 1 := inv_mul_cancel₀ hΛ_ne
  have hS_card_lb : (1 / 2 : ℝ) * ((p : ℝ) / ((iterSum Λ k).card : ℝ)) ≤ (S.card : ℝ) := by
    refine hS_sum_lb.trans ?_
    calc ∑ x ∈ S, ‖h x‖ ^ (2 * k)
        ≤ ∑ _x ∈ S, (1 : ℝ) := Finset.sum_le_sum fun x _ =>
            pow_le_one₀ (norm_nonneg _) (hh_le_one x)
      _ = (S.card : ℝ) := by simp
  have hA_card_ge : (S.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Finset.card_le_card hS_sub
  have h2kΛ_le : 2 * ((iterSum Λ k).card : ℝ) ≤ C * (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ) := by
    have h1 : 2 * ((iterSum Λ k).card : ℝ) ≤
        (2 * (Nat.choose (C₀ + k - 3) (k - 2) : ℝ) * (C₀ : ℝ)) *
          ((2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ)) := by linarith
    calc 2 * ((iterSum Λ k).card : ℝ)
        ≤ (2 * (Nat.choose (C₀ + k - 3) (k - 2) : ℝ) * (C₀ : ℝ)) *
            ((2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ)) := h1
      _ ≤ C * ((2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hC_ge (by positivity)
      _ = C * (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ) := by ring
  have hfinal : C⁻¹ * (2 : ℝ) ^ ((n : ℝ) - dpm) ≤ (1 / 2 : ℝ) * ((p : ℝ) / ((iterSum Λ k).card : ℝ)) := by
    rw [show (1 / 2 : ℝ) * ((p : ℝ) / ((iterSum Λ k).card : ℝ)) =
          (p : ℝ) / (2 * ((iterSum Λ k).card : ℝ)) by ring,
        le_div_iff₀ (by positivity)]
    calc C⁻¹ * (2 : ℝ) ^ ((n : ℝ) - dpm) * (2 * ((iterSum Λ k).card : ℝ))
        ≤ C⁻¹ * (2 : ℝ) ^ ((n : ℝ) - dpm) * (C * (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ)) :=
          mul_le_mul_of_nonneg_left h2kΛ_le (by positivity)
      _ = (p : ℝ) := by
          rw [hpow_neg]
          field_simp [hC_pos.ne', hpow_pos.ne']
  linarith

theorem prove_claim_13 : claim_13 := by
  intro ε₀ hε₀0 hε₀25 ε₁ hε₁
  rcases prove_claim_8 ε₀ hε₀0 hε₀25 ε₁ hε₁ with ⟨ε₂_max, hε₂_max, h8⟩
  refine ⟨ε₂_max, hε₂_max, ?_⟩
  intro ε₂ hε₂0 hε₂lt
  rcases h8 ε₂ hε₂0 hε₂lt with ⟨C₀, hC₀, h8C⟩
  rcases exists_large_k_bohr C₀ hC₀ with ⟨k, hk4, hk_bd⟩
  set C : ℝ := max (4 * (C₀ : ℝ)) (2 * (Nat.choose (C₀ + k - 3) (k - 2) : ℝ) * (C₀ : ℝ))
  have hC0_pos : (0 : ℝ) < (C₀ : ℝ) := by exact_mod_cast (show 0 < C₀ by omega)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro n hn p hp hp_gt dnum hd_lo hd_hi V a hV hVex hVdef
  rcases h8C n hn p hp_gt dnum hd_lo hd_hi V a hV hVex hVdef with ⟨hΛ_lo, _, hkΛ_hi⟩
  set Λ := spectrum a ε₂
  set A := bohrSet Λ
  set dpm : ℝ := (dnum : ℝ) / (n : ℝ)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) - dpm) := Real.rpow_pos_of_pos (by norm_num) _
  have hpow_neg : (2 : ℝ) ^ (-((n : ℝ) - dpm)) = ((2 : ℝ) ^ ((n : ℝ) - dpm))⁻¹ :=
    Real.rpow_neg (by norm_num) _
  have hΛ_pos : (0 : ℝ) < (Λ.card : ℝ) := by
    have : 0 < (C₀ : ℝ)⁻¹ * (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ) := by positivity
    linarith
  have hΛ_ne : (Λ.card : ℝ) ≠ 0 := hΛ_pos.ne'
  set h : ZMod p → ℂ := fun x => ((Λ.card : ℂ)⁻¹) * ∑ ξ ∈ Λ, ep p (x * ξ)
  have hh_sq := bohr_fourier_sq Λ
  have hparseval := bohr_parseval Λ hΛ_ne
  have hAA_ub : ((iterSum A 2).card : ℝ) ≤ C * (2 : ℝ) ^ ((n : ℝ) - dpm) := by
    have hlarge : ∀ x ∈ iterSum A 2, (1 / 4 : ℝ) ≤ ‖h x‖ ^ 2 := by
      intro x hx
      have hnorm_le : bohrNorm Λ x ≤ 1 / 50 := by
        simp only [iterSum] at hx
        rcases Finset.mem_add.mp hx with ⟨a1, ha1, b1, hb1, rfl⟩
        rcases Finset.mem_add.mp ha1 with ⟨z, hz, a2, ha2, rfl⟩
        rw [Finset.mem_singleton.mp hz, zero_add]
        have ha2' : bohrNorm Λ a2 ≤ 1 / 100 := (Finset.mem_filter.mp ha2).2
        have hb1' : bohrNorm Λ b1 ≤ 1 / 100 := (Finset.mem_filter.mp hb1).2
        linarith [bohrNorm_add_le Λ a2 b1]
      have hsq_le : (bohrNorm Λ x) ^ 2 = ((Λ.card : ℝ) ^ 2)⁻¹ *
          ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, (distInt (((x * (ξ - ξ')).val : ℝ) / (p : ℝ))) ^ 2 := by
        unfold bohrNorm
        rw [Real.sq_sqrt (by positivity), one_div]
      have hcos_lb : 1 - 100 * (bohrNorm Λ x) ^ 2 ≤ ‖h x‖ ^ 2 := by
        rw [hh_sq x, hsq_le]
        have hsum_lb : ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ,
            (1 - 100 * (distInt (((x * (ξ - ξ')).val : ℝ) / (p : ℝ))) ^ 2) ≤
            ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, Real.cos (2 * Real.pi * (((x * (ξ - ξ')).val : ℝ) / (p : ℝ))) :=
          Finset.sum_le_sum fun ξ _ => Finset.sum_le_sum fun ξ' _ => one_sub_100_sq_le_cos _
        have hsum_eval : ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ,
            (1 - 100 * (distInt (((x * (ξ - ξ')).val : ℝ) / (p : ℝ))) ^ 2) =
            (Λ.card : ℝ) ^ 2 - 100 * ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ,
              (distInt (((x * (ξ - ξ')).val : ℝ) / (p : ℝ))) ^ 2 := by
          simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
            ← Finset.mul_sum]
          ring
        rw [hsum_eval] at hsum_lb
        have hmul := mul_le_mul_of_nonneg_left hsum_lb (show (0 : ℝ) ≤ ((Λ.card : ℝ) ^ 2)⁻¹ by positivity)
        have hsimp : ((Λ.card : ℝ) ^ 2)⁻¹ *
            ((Λ.card : ℝ) ^ 2 - 100 * ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ,
              (distInt (((x * (ξ - ξ')).val : ℝ) / (p : ℝ))) ^ 2) =
            1 - 100 * (((Λ.card : ℝ) ^ 2)⁻¹ * ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ,
              (distInt (((x * (ξ - ξ')).val : ℝ) / (p : ℝ))) ^ 2) := by
          field_simp [hΛ_ne]
        linarith
      have hbn_sq : (bohrNorm Λ x) ^ 2 ≤ (1 / 50 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm_le 2
      linarith
    have hsum_AA : (1 / 4 : ℝ) * ((iterSum A 2).card : ℝ) ≤ (p : ℝ) / (Λ.card : ℝ) := by
      calc (1 / 4 : ℝ) * ((iterSum A 2).card : ℝ)
          = ∑ _x ∈ iterSum A 2, (1 / 4 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ x ∈ iterSum A 2, ‖h x‖ ^ 2 := Finset.sum_le_sum hlarge
        _ ≤ ∑ x : ZMod p, ‖h x‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
        _ = (p : ℝ) / (Λ.card : ℝ) := hparseval
    have hdiv_ub : (p : ℝ) / (Λ.card : ℝ) ≤ (C₀ : ℝ) * (2 : ℝ) ^ ((n : ℝ) - dpm) := by
      rw [div_le_iff₀ hΛ_pos]
      have h1 : (p : ℝ) ≤ (C₀ : ℝ) * (2 : ℝ) ^ ((n : ℝ) - dpm) * (Λ.card : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hΛ_lo (show (0 : ℝ) ≤ (C₀ : ℝ) * (2 : ℝ) ^ ((n : ℝ) - dpm) by positivity)
        have hsimp : (C₀ : ℝ) * (2 : ℝ) ^ ((n : ℝ) - dpm) *
            ((C₀ : ℝ)⁻¹ * (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ)) = (p : ℝ) := by
          rw [hpow_neg]
          field_simp [hC0_pos.ne', hpow_pos.ne']
        linarith
      linarith
    have hC4 : 4 * (C₀ : ℝ) ≤ C := le_max_left _ _
    have hAA4 : ((iterSum A 2).card : ℝ) ≤ 4 * (C₀ : ℝ) * (2 : ℝ) ^ ((n : ℝ) - dpm) := by linarith
    exact hAA4.trans (mul_le_mul_of_nonneg_right hC4 hpow_pos.le)
  have hA_le_AA : (A.card : ℝ) ≤ ((iterSum A 2).card : ℝ) := by
    have h0A : (0 : ZMod p) ∈ A := by
      simp only [A, bohrSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [bohrNorm_zero]
      norm_num
    have hsub : A ⊆ iterSum A 2 := by
      intro x hx
      simp only [iterSum]
      have h0x : 0 + x ∈ ({0} : Finset (ZMod p)) + A :=
        Finset.add_mem_add (Finset.mem_singleton_self 0) hx
      have hxx : (0 + x) + 0 ∈ ({0} + A) + A := Finset.add_mem_add h0x h0A
      simpa using hxx
    exact_mod_cast Finset.card_le_card hsub
  have hA_lb : C⁻¹ * (2 : ℝ) ^ ((n : ℝ) - dpm) ≤ (A.card : ℝ) :=
    bohr_card_lb Λ C₀ k C dpm n hC0_pos hC_pos hk4 hk_bd (le_max_right _ _) hΛ_lo (hkΛ_hi k hk4)
  exact ⟨hA_lb, hA_le_AA, hAA_ub⟩


/-! ### Part 6: Claim 14 (Lemma 9.2, Discrete John Theorem) and its proof -/

def openBoxImg {d : ℕ} (M : Fin d → ℝ) (w : Fin d → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  { x | ∃ n : Fin d → ℤ,
    (∀ j : Fin d, -(M j) < (n j : ℝ) ∧ (n j : ℝ) < M j) ∧
    x = ∑ j : Fin d, (n j : ℝ) • w j }

/-- Determinant of identity with column j replaced by c equals c j. -/
private lemma det_updateCol_one {d : ℕ} (j : Fin d) (c : Fin d → ℝ) :
    (Matrix.of (fun i k => if k = j then c i else if i = k then (1 : ℝ) else 0)).det = c j := by
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin d))]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq, Matrix.of_apply]
    rw [Finset.prod_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · intro σ _ hσ1
    have hex : ∃ k : Fin d, k ≠ j ∧ σ k ≠ k := by
      have hmove : ∃ a : Fin d, σ a ≠ a := by
        by_contra h
        push Not at h
        exact hσ1 (Equiv.ext h)
      rcases hmove with ⟨a, ha⟩
      by_cases haj : a = j
      · subst haj
        refine ⟨σ a, ha, ?_⟩
        intro hfix
        exact ha (σ.injective hfix)
      · exact ⟨a, haj, ha⟩
    rcases hex with ⟨k, hkj, hσk⟩
    have hprod0 : ∏ i : Fin d,
        (Matrix.of (fun i' k' => if k' = j then c i' else if i' = k' then (1 : ℝ) else 0)) (σ i) i = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      simp [hkj, hσk]
    rw [hprod0, smul_zero]
  · intro h1; exact False.elim (h1 (Finset.mem_univ _))

private lemma finset_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- Hadamard inequality: |det(v_0, ..., v_{d-1})| ≤ ∏ j, ‖v j‖. -/
private lemma abs_det_col_le_prod_norm {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d)) :
    |(Matrix.of (fun i j => v j i)).det| ≤ ∏ j : Fin d, ‖v j‖ := by
  by_cases hli : LinearIndependent ℝ v
  · have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Fintype.card (Fin d) := by simp
    let e := InnerProductSpace.gramSchmidtOrthonormalBasis hdim v
    let Q : Matrix (Fin d) (Fin d) ℝ := Matrix.of (fun i j => e j i)
    let R : Matrix (Fin d) (Fin d) ℝ := Matrix.of (fun i j => inner ℝ (e i : EuclideanSpace ℝ (Fin d)) (v j))
    have hQR : Matrix.of (fun i j => v j i) = Q * R := by
      ext i j
      simp only [Matrix.of_apply, Matrix.mul_apply, Q, R]
      have hv : v j = ∑ k : Fin d, (inner ℝ (e k : EuclideanSpace ℝ (Fin d)) (v j)) • (e k : EuclideanSpace ℝ (Fin d)) := by
        simpa [OrthonormalBasis.repr_apply_apply] using (e.sum_repr' (v j)).symm
      have hi := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x i) hv
      simpa [Finset.sum_apply, mul_comm] using hi
    have hQ_orth : Q.transpose * Q = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, Q]
      have hinner : inner ℝ (e i : EuclideanSpace ℝ (Fin d)) (e j) = ∑ k : Fin d, (e i k) * (e j k) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, mul_comm]
      rw [← hinner]
      by_cases hij : i = j
      · subst hij
        have h1 : inner ℝ (e i : EuclideanSpace ℝ (Fin d)) (e i) = 1 := by
          rw [real_inner_self_eq_norm_sq, e.orthonormal.1, one_pow]
        simp [h1]
      · simp [hij, e.orthonormal.2 hij]
    have hQ_det : |Q.det| = 1 := by
      have h1 : (Q.det) ^ 2 = 1 := by
        calc (Q.det) ^ 2 = Q.transpose.det * Q.det := by rw [Matrix.det_transpose, sq]
          _ = (Q.transpose * Q).det := (Matrix.det_mul _ _).symm
          _ = (1 : Matrix (Fin d) (Fin d) ℝ).det := by rw [hQ_orth]
          _ = 1 := Matrix.det_one
      have h2 : |Q.det| ^ 2 = 1 := by rw [sq_abs]; exact h1
      nlinarith [abs_nonneg Q.det]
    have hR_tri : R.BlockTriangular id := by
      intro i j hij
      simp only [R, Matrix.of_apply]
      have h0 : e.repr (v j) i = 0 :=
        InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular' hdim v hij
      simpa [OrthonormalBasis.repr_apply_apply] using h0
    have hR_det : R.det = ∏ j : Fin d, inner ℝ (e j : EuclideanSpace ℝ (Fin d)) (v j) := by
      rw [Matrix.det_of_isUpperTriangular hR_tri]
      rfl
    rw [hQR, Matrix.det_mul, abs_mul, hQ_det, one_mul, hR_det, Finset.abs_prod]
    apply finset_prod_le_prod
    · intro j _; exact abs_nonneg _
    · intro j _
      calc |inner ℝ (e j : EuclideanSpace ℝ (Fin d)) (v j)|
          ≤ ‖(e j : EuclideanSpace ℝ (Fin d))‖ * ‖v j‖ := abs_real_inner_le_norm _ _
        _ = 1 * ‖v j‖ := by rw [e.orthonormal.1]
        _ = ‖v j‖ := one_mul _
  · have hdet0 : (Matrix.of (fun i j => v j i)).det = 0 := by
      by_contra hne
      apply hli
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hmv : (Matrix.of (fun i j => v j i)).mulVec g = 0 := by
        ext i
        have hi := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x i) hg
        simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hi
      have hmul := congrArg (Matrix.of (fun i j => v j i))⁻¹.mulVec hmv
      simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hne)] at hmul
      exact fun j => congrFun hmul j
    rw [hdet0, abs_zero]
    exact Finset.prod_nonneg fun j _ => norm_nonneg _

/-- Auerbach lemma: any nonempty bounded open convex symmetric B ⊆ ℝ^d admits T with B(0,1) ⊆ T(B) ⊆ B̄(0,d). -/
private lemma exists_equiv_ball_subset {d : ℕ} (hd : 1 ≤ d)
    (B : Set (EuclideanSpace ℝ (Fin d)))
    (hBne : B.Nonempty) (hBbdd : Bornology.IsBounded B) (hBopen : IsOpen B)
    (hBconv : Convex ℝ B) (hBsym : ∀ x ∈ B, -x ∈ B) :
    ∃ T : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ T '' B ∧
      T '' B ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hsqd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let eb : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    EuclideanSpace.basisFun (Fin d) ℝ
  have heb_apply : ∀ (j i : Fin d), (eb j : EuclideanSpace ℝ (Fin d)) i = if i = j then 1 else 0 := by
    intro j i
    simp [eb, EuclideanSpace.basisFun_apply, Pi.single_apply]
  have heb_norm : ∀ j : Fin d, ‖(eb j : EuclideanSpace ℝ (Fin d))‖ = 1 := fun j => eb.orthonormal.1 j
  have h0B : (0 : EuclideanSpace ℝ (Fin d)) ∈ B := by
    rcases hBne with ⟨x₀, hx₀⟩
    have hneg : -x₀ ∈ B := hBsym x₀ hx₀
    have hmid := hBconv hx₀ hneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (by norm_num)
    have hzero : (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • (-x₀) = 0 := by
      rw [smul_neg, add_neg_cancel]
    rwa [hzero] at hmid
  rcases Metric.isOpen_iff.mp hBopen 0 h0B with ⟨r, hr_pos, hr_sub⟩
  let K : Set (EuclideanSpace ℝ (Fin d)) := closure B
  have hKcomp : IsCompact K := hBbdd.isCompact_closure
  have hScomp : IsCompact (Set.univ.pi (fun _ : Fin d => K)) :=
    isCompact_univ_pi fun _ => hKcomp
  have hSne : (Set.univ.pi (fun _ : Fin d => K)).Nonempty :=
    ⟨fun _ => 0, fun _ _ => subset_closure h0B⟩
  let φ : (Fin d → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun v => |(Matrix.of (fun i j => v j i)).det|
  have hφcont : Continuous φ := by
    refine continuous_abs.comp ?_
    refine Continuous.matrix_det ?_
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact (PiLp.continuous_apply 2 _ i).comp (continuous_apply j)
  rcases hScomp.exists_isMaxOn hSne hφcont.continuousOn with ⟨v, hvS, hvMax⟩
  have hvK : ∀ j : Fin d, v j ∈ K := fun j => hvS j (Set.mem_univ j)
  have hdet_pos : 0 < φ v := by
    let e0 : Fin d → EuclideanSpace ℝ (Fin d) := fun j => (r / 2) • (eb j : EuclideanSpace ℝ (Fin d))
    have he0S : e0 ∈ Set.univ.pi (fun _ : Fin d => K) := by
      intro j _
      apply subset_closure
      apply hr_sub
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
        heb_norm j, mul_one]
      linarith
    have hφe0 : φ e0 = (r / 2) ^ d := by
      have hmat : Matrix.of (fun i j => e0 j i) = Matrix.diagonal (fun _ : Fin d => r / 2) := by
        ext i j
        simp only [Matrix.of_apply, Matrix.diagonal_apply, e0, PiLp.smul_apply, smul_eq_mul, heb_apply]
        by_cases hij : i = j <;> simp [hij]
      dsimp only [φ]
      rw [hmat, Matrix.det_diagonal, Finset.prod_const, Finset.card_fin, abs_of_pos (by positivity)]
    have hle : φ e0 ≤ φ v := hvMax he0S
    rw [hφe0] at hle
    exact lt_of_lt_of_le (by positivity) hle
  set Mv : Matrix (Fin d) (Fin d) ℝ := Matrix.of (fun i j => v j i)
  have hMv_det_ne : Mv.det ≠ 0 := fun h0 => by
    have : φ v = 0 := by simp [φ, Mv, h0]
    linarith
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmv : Mv.mulVec g = 0 := by
      ext i
      have hi := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x i) hg
      simpa [Mv, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hi
    have hmul := congrArg Mv⁻¹.mulVec hmv
    simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMv_det_ne)] at hmul
    exact fun j => congrFun hmul j
  let bv : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    basisOfLinearIndependentOfCardEqFinrank hv_li (by simp)
  have hbv_apply : ∀ j : Fin d, bv j = v j := fun j =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hv_li (by simp)) j
  let L_lin : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    bv.equiv eb.toBasis (Equiv.refl (Fin d))
  let L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    L_lin.toContinuousLinearEquiv
  have hLv : ∀ j : Fin d, L (v j) = (eb j : EuclideanSpace ℝ (Fin d)) := by
    intro j
    have h1 : L (v j) = L_lin (bv j) := by rw [hbv_apply j]; rfl
    rw [h1, Module.Basis.equiv_apply]
    rfl
  have hL_coord_le : ∀ x ∈ B, ∀ j : Fin d, |(L x) j| ≤ 1 := by
    intro x hxB j
    let v' : Fin d → EuclideanSpace ℝ (Fin d) := Function.update v j x
    have hv'S : v' ∈ Set.univ.pi (fun _ : Fin d => K) := by
      intro i _
      by_cases hij : i = j
      · subst hij; simpa [v'] using subset_closure hxB
      · simp [v', hij, hvK i]
    have hphi_le : φ v' ≤ φ v := hvMax hv'S
    let ML : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.of (fun i k => if k = j then (L x) i else if i = k then 1 else 0)
    have hprod : Matrix.of (fun i k => v' k i) = Mv * ML := by
      ext i k
      simp only [Matrix.of_apply, Matrix.mul_apply, Mv, ML]
      by_cases hkj : k = j
      · subst hkj
        simp only [↓reduceIte, v', Function.update_self]
        have hx_repr : x = ∑ m : Fin d, (L x) m • v m := by
          have h1 : L x = ∑ m : Fin d, (L x) m • L (v m) := by
            ext t
            simp only [hLv, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, heb_apply]
            rw [Finset.sum_eq_single t (fun m _ hmt => by simp [Ne.symm hmt])
              (fun h => False.elim (h (Finset.mem_univ t)))]
            simp
          have h2 : L x = L (∑ m : Fin d, (L x) m • v m) := by
            rw [map_sum]; simp_rw [map_smul]; exact h1
          exact L.injective h2
        have hi := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z i) hx_repr
        simpa [Finset.sum_apply, mul_comm] using hi
      · simp only [hkj, ↓reduceIte, v', Function.update_of_ne hkj]
        rw [Finset.sum_eq_single k]
        · simp
        · intro m _ hmk; simp [hmk]
        · intro hk; exact False.elim (hk (Finset.mem_univ k))
    have hML_det : ML.det = (L x) j := det_updateCol_one j (fun i => (L x) i)
    have hdet_eq : φ v' = |(L x) j| * φ v := by
      dsimp only [φ]
      rw [hprod, Matrix.det_mul, hML_det, abs_mul, mul_comm]
    rw [hdet_eq] at hphi_le
    nlinarith
  have hLB_conv : Convex ℝ (L '' B) := hBconv.linear_image L.toLinearMap
  have hLB_sym : ∀ y ∈ L '' B, -y ∈ L '' B := by
    rintro y ⟨x, hxB, rfl⟩
    exact ⟨-x, hBsym x hxB, map_neg L x⟩
  have hLB_open : IsOpen (L '' B) := L.toHomeomorph.isOpenMap B hBopen
  have h0LB : (0 : EuclideanSpace ℝ (Fin d)) ∈ L '' B := ⟨0, h0B, map_zero L⟩
  rcases Metric.isOpen_iff.mp hLB_open 0 h0LB with ⟨ρ, hρ_pos, hρ_sub⟩
  have he_cl : ∀ j : Fin d, (eb j : EuclideanSpace ℝ (Fin d)) ∈ closure (L '' B) := by
    intro j
    rw [← hLv j]
    exact image_closure_subset_closure_image L.continuous (Set.mem_image_of_mem L (hvK j))
  have hLB_ball : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / Real.sqrt (d : ℝ)) ⊆ L '' B := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hl1_lt : ∑ j : Fin d, |y j| < 1 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d => (1 : ℝ)) (fun j => |y j|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, sq_abs] at hcs
      have hnorm_sq : ∑ j : Fin d, (y j) ^ 2 = ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Real.norm_eq_abs, sq_abs]
      rw [hnorm_sq] at hcs
      have hlt_sq : (d : ℝ) * ‖y‖ ^ 2 < 1 := by
        have h1 : ‖y‖ ^ 2 < (1 / Real.sqrt (d : ℝ)) ^ 2 :=
          pow_lt_pow_left₀ hy (norm_nonneg y) (by norm_num)
        rw [div_pow, one_pow, Real.sq_sqrt hd_pos.le] at h1
        have hmul := mul_lt_mul_of_pos_left h1 hd_pos
        rwa [mul_div_cancel₀ _ hd_pos.ne'] at hmul
      have hsum_nn : 0 ≤ ∑ j : Fin d, |y j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      nlinarith
    set s : ℝ := ∑ j : Fin d, |y j|
    have hs1 : 0 < 1 - s := by linarith
    have hex_u : ∀ j : Fin d, ∃ u ∈ L '' B,
        ‖u - (if 0 ≤ y j then (1 : ℝ) else -1) • (eb j : EuclideanSpace ℝ (Fin d))‖ <
          (1 - s) * ρ / ((d : ℝ) + 1) := by
      intro j
      set sg : ℝ := if 0 ≤ y j then 1 else -1
      have hmem_cl : sg • (eb j : EuclideanSpace ℝ (Fin d)) ∈ closure (L '' B) := by
        by_cases h0 : 0 ≤ y j
        · simp only [sg, h0, ↓reduceIte, one_smul]; exact he_cl j
        · simp only [sg, h0, ↓reduceIte, neg_smul, one_smul]
          have hneg_cl : -(eb j : EuclideanSpace ℝ (Fin d)) ∈ closure (Neg.neg '' (L '' B)) :=
            image_closure_subset_closure_image continuous_neg (Set.mem_image_of_mem _ (he_cl j))
          have hneg_eq : Neg.neg '' (L '' B) = L '' B := by
            ext z; constructor
            · rintro ⟨w, hw, rfl⟩; exact hLB_sym w hw
            · intro hz; exact ⟨-z, hLB_sym z hz, neg_neg z⟩
          rwa [hneg_eq] at hneg_cl
      rcases Metric.mem_closure_iff.mp hmem_cl ((1 - s) * ρ / ((d : ℝ) + 1)) (by positivity) with
        ⟨u, huLB, hdist⟩
      refine ⟨u, huLB, ?_⟩
      rwa [dist_comm, dist_eq_norm] at hdist
    choose u huLB hu_dist using hex_u
    set z : EuclideanSpace ℝ (Fin d) := y - ∑ j : Fin d, |y j| • u j
    have hy_decomp : y = ∑ j : Fin d, |y j| •
        ((if 0 ≤ y j then (1 : ℝ) else -1) • (eb j : EuclideanSpace ℝ (Fin d))) := by
      ext i
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, heb_apply]
      rw [Finset.sum_eq_single i (fun j _ hji => by simp [Ne.symm hji])
        (fun hi => False.elim (hi (Finset.mem_univ i)))]
      simp only [↓reduceIte, mul_one]
      by_cases h0 : 0 ≤ y i
      · simp [h0, abs_of_nonneg h0]
      · simp [h0, abs_of_neg (not_le.mp h0)]
    have hz_norm : ‖z‖ < (1 - s) * ρ := by
      have hz_eq : z = ∑ j : Fin d, |y j| •
          ((if 0 ≤ y j then (1 : ℝ) else -1) • (eb j : EuclideanSpace ℝ (Fin d)) - u j) := by
        dsimp only [z]
        calc y - ∑ j : Fin d, |y j| • u j
            = (∑ j : Fin d, |y j| • ((if 0 ≤ y j then (1 : ℝ) else -1) • (eb j : EuclideanSpace ℝ (Fin d)))) -
                ∑ j : Fin d, |y j| • u j := by rw [← hy_decomp]
          _ = ∑ j : Fin d, |y j| • ((if 0 ≤ y j then (1 : ℝ) else -1) • (eb j : EuclideanSpace ℝ (Fin d)) - u j) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => (smul_sub _ _ _).symm
      rw [hz_eq]
      calc ‖∑ j : Fin d, |y j| •
              ((if 0 ≤ y j then (1 : ℝ) else -1) • (eb j : EuclideanSpace ℝ (Fin d)) - u j)‖
          ≤ ∑ j : Fin d, ‖|y j| •
              ((if 0 ≤ y j then (1 : ℝ) else -1) • (eb j : EuclideanSpace ℝ (Fin d)) - u j)‖ :=
            norm_sum_le _ _
        _ = ∑ j : Fin d, |y j| *
              ‖u j - (if 0 ≤ y j then (1 : ℝ) else -1) • (eb j : EuclideanSpace ℝ (Fin d))‖ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_smul, Real.norm_eq_abs, abs_abs, norm_sub_rev]
        _ ≤ ∑ j : Fin d, 1 * ((1 - s) * ρ / ((d : ℝ) + 1)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hyj_le1 : |y j| ≤ 1 := by
              have hle : |y j| ≤ ∑ i : Fin d, |y i| :=
                Finset.single_le_sum (f := fun i => |y i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
              linarith
            exact mul_le_mul hyj_le1 (hu_dist j).le (norm_nonneg _) (by norm_num)
        _ = (d : ℝ) * ((1 - s) * ρ / ((d : ℝ) + 1)) := by simp
        _ < (1 - s) * ρ := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith [mul_pos hs1 hρ_pos]
    set z0 : EuclideanSpace ℝ (Fin d) := (1 - s)⁻¹ • z
    have hz0LB : z0 ∈ L '' B := by
      apply hρ_sub
      rw [Metric.mem_ball, dist_zero_right]
      dsimp only [z0]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs1), inv_mul_lt_iff₀ hs1]
      exact hz_norm
    let w_comb : Option (Fin d) → ℝ := fun o => match o with | none => 1 - s | some j => |y j|
    let pt : Option (Fin d) → EuclideanSpace ℝ (Fin d) := fun o => match o with | none => z0 | some j => u j
    have hy_comb : ∑ o : Option (Fin d), w_comb o • pt o = y := by
      rw [Fintype.sum_option]
      dsimp only [w_comb, pt, z0, z]
      rw [smul_smul, mul_inv_cancel₀ hs1.ne', one_smul, sub_add_cancel]
    rw [← hy_comb]
    refine hLB_conv.sum_mem (t := Finset.univ) (w := w_comb) (z := pt) ?_ ?_ ?_
    · intro o _
      cases o with
      | none => exact hs1.le
      | some j => exact abs_nonneg _
    · rw [Fintype.sum_option]
      dsimp only [w_comb, s]
      ring
    · intro o _
      cases o with
      | none => exact hz0LB
      | some j => exact huLB j
  let scale : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun z => Real.sqrt (d : ℝ) • z
      invFun := fun z => (Real.sqrt (d : ℝ))⁻¹ • z
      map_add' := fun x y => smul_add _ x y
      map_smul' := fun c x => smul_comm _ c x
      left_inv := fun z => by dsimp; rw [smul_smul, inv_mul_cancel₀ hsqd_pos.ne', one_smul]
      right_inv := fun z => by dsimp; rw [smul_smul, mul_inv_cancel₀ hsqd_pos.ne', one_smul]
      continuous_toFun := continuous_const_smul _
      continuous_invFun := continuous_const_smul _ }
  have hscale_apply : ∀ z : EuclideanSpace ℝ (Fin d), (L.trans scale) z = Real.sqrt (d : ℝ) • L z :=
    fun _ => rfl
  refine ⟨L.trans scale, ?_, ?_⟩
  · intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hmem : (Real.sqrt (d : ℝ))⁻¹ • y ∈ L '' B := by
      apply hLB_ball
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hsqd_pos), one_div]
      calc (Real.sqrt (d : ℝ))⁻¹ * ‖y‖ < (Real.sqrt (d : ℝ))⁻¹ * 1 :=
            mul_lt_mul_of_pos_left hy (inv_pos.mpr hsqd_pos)
        _ = (Real.sqrt (d : ℝ))⁻¹ := mul_one _
    rcases hmem with ⟨x, hxB, hxL⟩
    refine ⟨x, hxB, ?_⟩
    rw [hscale_apply, hxL, smul_smul, mul_inv_cancel₀ hsqd_pos.ne', one_smul]
  · rintro y ⟨x, hxB, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, hscale_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos hsqd_pos]
    have hLx_norm : ‖L x‖ ≤ Real.sqrt (d : ℝ) := by
      rw [EuclideanSpace.norm_eq]
      apply Real.sqrt_le_sqrt
      calc ∑ j : Fin d, ‖(L x) j‖ ^ 2
          ≤ ∑ _j : Fin d, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
            rw [Real.norm_eq_abs]
            have h1 := hL_coord_le x hxB j
            nlinarith [abs_nonneg ((L x) j)]
        _ = (d : ℝ) := by simp
    calc Real.sqrt (d : ℝ) * ‖L x‖
        ≤ Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) := mul_le_mul_of_nonneg_left hLx_norm hsqd_pos.le
      _ = (d : ℝ) := Real.mul_self_sqrt hd_pos.le

/-- Covolume of a lattice Γ in EuclideanSpace ℝ (Fin d) with ℤ-basis u equals |det(u)|. -/
private lemma covolume_eq_abs_det_col {d : ℕ} (hd : 1 ≤ d)
    (Γ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (u : Fin d → EuclideanSpace ℝ (Fin d))
    (hu_mem : ∀ j, u j ∈ Γ) (hu_li : LinearIndependent ℝ u)
    (hu_span : Submodule.span ℤ (Set.range u) = Γ) :
    ZLattice.covolume Γ MeasureTheory.volume = |(Matrix.of (fun i j => u j i)).det| := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let e := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
  have hmp : MeasureTheory.MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
    PiLp.volume_preserving_ofLp (Fin d)
  let bu : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    basisOfLinearIndependentOfCardEqFinrank hu_li (by simp)
  have hbu_apply : ∀ j, bu j = u j := fun j =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hu_li (by simp)) j
  let bu_pi : Module.Basis (Fin d) ℝ (Fin d → ℝ) := bu.map e
  have hbu_pi_apply : ∀ j, bu_pi j = fun i => u j i := fun j => by
    ext i; simp [bu_pi, hbu_apply, e]
  have hfund : MeasureTheory.IsAddFundamentalDomain Γ.toAddSubgroup (ZSpan.fundamentalDomain bu) MeasureTheory.volume := by
    have hsp : (Submodule.span ℤ (Set.range bu)).toAddSubgroup = Γ.toAddSubgroup := by
      have hrange : Set.range bu = Set.range u := by ext x; simp [hbu_apply]
      rw [hrange, hu_span]
    rw [← hsp]
    exact ZSpan.isAddFundamentalDomain bu MeasureTheory.volume
  have hvol_eq : MeasureTheory.volume (ZSpan.fundamentalDomain bu) =
      MeasureTheory.volume (ZSpan.fundamentalDomain bu_pi) := by
    have hpre : ZSpan.fundamentalDomain bu = e ⁻¹' ZSpan.fundamentalDomain bu_pi := by
      ext x
      simp only [Set.mem_preimage, ZSpan.mem_fundamentalDomain, bu_pi, Module.Basis.map_repr,
        LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rw [hpre, hmp.measure_preimage (ZSpan.fundamentalDomain_measurableSet bu_pi).nullMeasurableSet]
  rw [ZLattice.covolume_eq_measure_fundamentalDomain Γ MeasureTheory.volume hfund,
    MeasureTheory.measureReal_def, hvol_eq,
    ZSpan.volume_fundamentalDomain bu_pi, ENNReal.toReal_ofReal (abs_nonneg _)]
  have hmat : (Matrix.of (⇑bu_pi)).transpose = Matrix.of (fun i j => u j i) := by
    ext i j; simp [hbu_pi_apply]
  rw [← Matrix.det_transpose, hmat]

/-- Proof of Lemma 9.2 (Discrete John's theorem) given Lemma 9.1 (Mahler basis theorem). -/
private lemma prove_djt_from_mahler
    (hMahler : ∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ) (Γ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
        [DiscreteTopology Γ] [IsZLattice ℝ Γ],
        ∃ w : Fin d → EuclideanSpace ℝ (Fin d),
          (∀ i : Fin d, w i ∈ Γ) ∧
          LinearIndependent ℝ w ∧
          Submodule.span ℤ (Set.range w) = Γ ∧
          ∏ i : Fin d, ‖w i‖ ≤ (C * (d : ℝ)) ^ (C * (d : ℝ)) * ZLattice.covolume Γ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ), 1 ≤ d →
      ∀ (B : Set (EuclideanSpace ℝ (Fin d))),
        B.Nonempty → Bornology.IsBounded B → IsOpen B → Convex ℝ B → (∀ x ∈ B, -x ∈ B) →
      ∀ (Γ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Γ] [IsZLattice ℝ Γ],
        ∃ (w : Fin d → EuclideanSpace ℝ (Fin d)) (N : Fin d → ℕ),
          (∀ j, w j ∈ Γ) ∧
          LinearIndependent ℝ w ∧
          (∀ j, 1 ≤ N j) ∧
          openBoxImg (fun j => (N j : ℝ)) w ⊆ B ∩ (Γ : Set (EuclideanSpace ℝ (Fin d))) ∧
          B ∩ (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆
            openBoxImg (fun j => (d : ℝ) ^ (C * (d : ℝ)) * (N j : ℝ)) w := by
  rcases hMahler with ⟨C_M, hCM_pos, hM⟩
  set C : ℝ := max 10 (2 * C_M + 6 + C_M * Real.log (max 1 C_M) / Real.log 2)
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro d hd B hBne hBbdd hBopen hBconv hBsym Γ _ _
  by_cases hd1 : d = 1
  · -- Case d = 1: B is an open ball Metric.ball 0 R, exact equality holds!
    subst hd1
    have h0B : (0 : EuclideanSpace ℝ (Fin 1)) ∈ B := by
      rcases hBne with ⟨x₀, hx₀⟩
      have hmid := hBconv hx₀ (hBsym x₀ hx₀) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
      rwa [smul_neg, add_neg_cancel] at hmid
    rcases Metric.isOpen_iff.mp hBopen 0 h0B with ⟨r0, hr0_pos, hr0_sub⟩
    set R : ℝ := sSup ((fun x : EuclideanSpace ℝ (Fin 1) => ‖x‖) '' B)
    have hB_bddAbove : BddAbove ((fun x : EuclideanSpace ℝ (Fin 1) => ‖x‖) '' B) := by
      rcases Metric.isBounded_iff_subset_closedBall 0 |>.mp hBbdd with ⟨M, hMsub⟩
      refine ⟨M, ?_⟩
      rintro _ ⟨x, hxB, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using hMsub hxB
    have hR_pos : 0 < R := by
      have hmem : (r0 / 2) • EuclideanSpace.basisFun (Fin 1) ℝ 0 ∈ B := by
        apply hr0_sub
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
          (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.1 0, mul_one]
        linarith
      have hle : ‖(r0 / 2) • EuclideanSpace.basisFun (Fin 1) ℝ 0‖ ≤ R :=
        le_csSup hB_bddAbove ⟨_, hmem, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
        (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.1 0, mul_one] at hle
      linarith
    have hB_eq_ball : ∀ x : EuclideanSpace ℝ (Fin 1), x ∈ B ↔ ‖x‖ < R := by
      intro x
      constructor
      · intro hxB
        by_cases hx0 : x = 0
        · subst hx0; simpa using hR_pos
        · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          rcases Metric.isOpen_iff.mp hBopen x hxB with ⟨δ, hδ_pos, hδ_sub⟩
          set t : ℝ := 1 + δ / (2 * ‖x‖)
          have htB : t • x ∈ B := by
            apply hδ_sub
            rw [Metric.mem_ball, dist_eq_norm]
            have hsub : t • x - x = (δ / (2 * ‖x‖)) • x := by
              dsimp only [t]; rw [add_smul, one_smul, add_sub_cancel_left]
            rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
            have : δ / (2 * ‖x‖) * ‖x‖ = δ / 2 := by field_simp [hxpos.ne']
            linarith
          have hle : ‖t • x‖ ≤ R := le_csSup hB_bddAbove ⟨_, htB, rfl⟩
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at hle
          have hlt : ‖x‖ < t * ‖x‖ := by
            dsimp only [t]
            nlinarith [div_pos hδ_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hxpos)]
          linarith
      · intro hlt
        rcases exists_lt_of_lt_csSup (hBne.image _) hlt with ⟨_, ⟨y, hyB, rfl⟩, hxy⟩
        have hy_ne : y ≠ 0 := by intro h0; subst h0; simp at hxy; linarith [norm_nonneg x]
        have hy0_ne : y 0 ≠ 0 := fun h0 => hy_ne (by ext i; fin_cases i; exact h0)
        set α : ℝ := x 0 / y 0
        have hx_eq : x = α • y := by
          ext i; fin_cases i; simp [α, div_mul_cancel₀ _ hy0_ne]
        have hα_lt : |α| < 1 := by
          have hnx : ‖x‖ = |α| * ‖y‖ := by rw [hx_eq, norm_smul, Real.norm_eq_abs]
          rw [hnx] at hxy
          have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
          nlinarith
        have hcomb : ((1 + α) / 2) • y + ((1 - α) / 2) • (-y) = x := by
          rw [smul_neg, ← sub_eq_add_neg, ← sub_smul, hx_eq]
          congr 1; ring
        rw [← hcomb]
        exact hBconv hyB (hBsym y hyB) (by linarith [abs_lt.mp hα_lt])
          (by linarith [abs_lt.mp hα_lt]) (by ring)
    rcases hM 1 Γ with ⟨w, hw_mem, hw_li, hw_span, _⟩
    have hw_pos : 0 < ‖w 0‖ := norm_pos_iff.mpr (hw_li.ne_zero 0)
    set N0 : ℕ := Nat.ceil (R / ‖w 0‖)
    have hN0_ge1 : 1 ≤ N0 := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hle : R / ‖w 0‖ ≤ (N0 : ℝ) := Nat.le_ceil (R / ‖w 0‖)
      rw [h0, Nat.cast_zero] at hle
      have hpos : 0 < R / ‖w 0‖ := div_pos hR_pos hw_pos
      linarith)
    refine ⟨w, fun _ => N0, hw_mem, hw_li, fun _ => hN0_ge1, ?_, ?_⟩
    · rintro x ⟨n, hn_bd, rfl⟩
      have hsum : ∑ j : Fin 1, (n j : ℝ) • w j = (n 0 : ℝ) • w 0 := by simp
      rw [hsum]
      constructor
      · rw [hB_eq_ball, norm_smul, Real.norm_eq_abs]
        have hbd := hn_bd 0
        have hlt_int : |n 0| < (N0 : ℤ) := by
          have h1 : |(n 0 : ℝ)| < (N0 : ℝ) := abs_lt.mpr hbd
          rw [← Int.cast_abs] at h1
          exact_mod_cast h1
        have hlt_real : |(n 0 : ℝ)| < R / ‖w 0‖ := by
          by_contra hge
          push Not at hge
          have hceil : N0 ≤ (n 0).natAbs := Nat.ceil_le.mpr (by
            simpa [Int.cast_abs] using hge)
          have : (N0 : ℤ) ≤ |n 0| := by
            have := Int.ofNat_le.mpr hceil
            simpa [Int.natCast_natAbs] using this
          omega
        rwa [lt_div_iff₀ hw_pos] at hlt_real
      · rw [Int.cast_smul_eq_zsmul ℝ]; exact Submodule.smul_mem _ _ (hw_mem 0)
    · rintro x ⟨hxB, hxΓ⟩
      rw [← hw_span] at hxΓ
      rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hxΓ with ⟨c, hc⟩
      refine ⟨fun j => c j, ?_, ?_⟩
      · intro j
        fin_cases j
        have hx_eq : x = (c 0 : ℝ) • w 0 := by
          rw [← hc]
          simp [Finsupp.sum_fintype, Int.cast_smul_eq_zsmul ℝ]
        have hlt := (hB_eq_ball x).mp hxB
        rw [hx_eq, norm_smul, Real.norm_eq_abs] at hlt
        have hdiv : |(c 0 : ℝ)| < R / ‖w 0‖ := (lt_div_iff₀ hw_pos).mpr hlt
        have hle : R / ‖w 0‖ ≤ (N0 : ℝ) := Nat.le_ceil _
        simpa using abs_lt.mp (lt_of_lt_of_le hdiv hle)
      · rw [← hc]
        simp [Finsupp.sum_fintype, Int.cast_smul_eq_zsmul ℝ]
  · -- Case d ≥ 2: Auerbach + Mahler + Cramer/Hadamard
    have hd2 : 2 ≤ d := by omega
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    rcases exists_equiv_ball_subset hd B hBne hBbdd hBopen hBconv hBsym with ⟨T, hT_in, hT_out⟩
    let Γ' : Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
      Γ.map (T.toLinearMap.restrictScalars ℤ)
    haveI : DiscreteTopology Γ' := by
      let iso : Γ' → Γ := fun y =>
        ⟨T.symm y.1, by
          rcases Submodule.mem_map.mp y.2 with ⟨x, hx, hxy⟩
          have : T.symm y.1 = x := by rw [← hxy]; exact T.symm_apply_apply x
          rwa [this]⟩
      have hinj : Function.Injective iso := fun a b hab => by
        have h1 : T.symm a.1 = T.symm b.1 := congrArg Subtype.val hab
        exact Subtype.ext (T.symm.injective h1)
      have hcont : Continuous iso := Continuous.subtype_mk (T.symm.continuous.comp continuous_subtype_val) _
      exact DiscreteTopology.of_continuous_injective hcont hinj
    have hΓ'_span : Submodule.span ℝ (Γ' : Set (EuclideanSpace ℝ (Fin d))) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have hmem : T.symm y ∈ Submodule.span ℝ (Γ : Set (EuclideanSpace ℝ (Fin d))) := by
        rw [IsZLattice.span_top (K := ℝ) (L := Γ)]; trivial
      have himg : T (T.symm y) ∈ (Submodule.span ℝ (Γ : Set (EuclideanSpace ℝ (Fin d)))).map T.toLinearMap :=
        Submodule.mem_map_of_mem hmem
      rw [T.apply_symm_apply, Submodule.map_span] at himg
      have hsub : T.toLinearMap '' (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ (Γ' : Set (EuclideanSpace ℝ (Fin d))) := by
        rintro _ ⟨x, hx, rfl⟩; exact Submodule.mem_map_of_mem hx
      exact Submodule.span_mono hsub himg
    haveI : IsZLattice ℝ Γ' := ⟨hΓ'_span⟩
    rcases hM d Γ' with ⟨u, hu_mem, hu_li, hu_span, hu_prod⟩
    let w : Fin d → EuclideanSpace ℝ (Fin d) := fun j => T.symm (u j)
    have hw_mem : ∀ j, w j ∈ Γ := by
      intro j
      rcases Submodule.mem_map.mp (hu_mem j) with ⟨x, hx, hxu⟩
      have : w j = x := by dsimp only [w]; rw [← hxu]; exact T.symm_apply_apply x
      rwa [this]
    have hw_li : LinearIndependent ℝ w :=
      hu_li.map' T.symm.toLinearMap T.symm.ker
    have hu_pos : ∀ j : Fin d, 0 < ‖u j‖ := fun j => norm_pos_iff.mpr (hu_li.ne_zero j)
    let N : Fin d → ℕ := fun j => Nat.floor (1 / (2 * (d : ℝ) * ‖u j‖)) + 1
    have hN1 : ∀ j, 1 ≤ N j := fun j => by dsimp only [N]; omega
    refine ⟨w, N, hw_mem, hw_li, hN1, ?_, ?_⟩
    · -- (-N, N) · w ⊆ B ∩ Γ
      rintro x ⟨n, hn_bd, rfl⟩
      constructor
      · have hTx : T (∑ j : Fin d, (n j : ℝ) • w j) = ∑ j : Fin d, (n j : ℝ) • u j := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul]; dsimp only [w]; rw [T.apply_symm_apply]
        have hnorm_lt : ‖T (∑ j : Fin d, (n j : ℝ) • w j)‖ < 1 := by
          rw [hTx]
          calc ‖∑ j : Fin d, (n j : ℝ) • u j‖
              ≤ ∑ j : Fin d, ‖(n j : ℝ) • u j‖ := norm_sum_le _ _
            _ = ∑ j : Fin d, |(n j : ℝ)| * ‖u j‖ := by
                refine Finset.sum_congr rfl fun j _ => by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ ∑ _j : Fin d, (1 / (2 * (d : ℝ))) := by
                refine Finset.sum_le_sum fun j _ => ?_
                have hbd := abs_lt.mpr (hn_bd j)
                have hnat : (n j).natAbs < N j := by
                  have : ((n j).natAbs : ℝ) < (N j : ℝ) := by
                    simpa [Int.cast_abs] using hbd
                  exact_mod_cast this
                have hle_fl : (n j).natAbs ≤ Nat.floor (1 / (2 * (d : ℝ) * ‖u j‖)) := by
                  dsimp only [N] at hnat; omega
                have hle_r : |(n j : ℝ)| ≤ 1 / (2 * (d : ℝ) * ‖u j‖) := by
                  have h1 : ((n j).natAbs : ℝ) ≤ (Nat.floor (1 / (2 * (d : ℝ) * ‖u j‖)) : ℝ) := by
                    exact_mod_cast hle_fl
                  have h2 := h1.trans (Nat.floor_le (by positivity))
                  simpa [Int.cast_abs] using h2
                calc |(n j : ℝ)| * ‖u j‖
                    ≤ (1 / (2 * (d : ℝ) * ‖u j‖)) * ‖u j‖ :=
                      mul_le_mul_of_nonneg_right hle_r (norm_nonneg _)
                  _ = 1 / (2 * (d : ℝ)) := by field_simp [(hu_pos j).ne']
            _ = 1 / 2 := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
                field_simp [hd_pos.ne']
            _ < 1 := by norm_num
        have hmem_TB : T (∑ j : Fin d, (n j : ℝ) • w j) ∈ T '' B :=
          hT_in (by rwa [Metric.mem_ball, dist_zero_right])
        rcases hmem_TB with ⟨z, hzB, hzT⟩
        rwa [← T.injective hzT]
      · exact Submodule.sum_mem _ fun j _ => by
          rw [Int.cast_smul_eq_zsmul ℝ]; exact Submodule.smul_mem _ _ (hw_mem j)
    · -- B ∩ Γ ⊆ (-d^{Cd} N, d^{Cd} N) · w
      rintro x ⟨hxB, hxΓ⟩
      set y : EuclideanSpace ℝ (Fin d) := T x
      have hy_norm : ‖y‖ ≤ (d : ℝ) := by
        have hy_mem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (d : ℝ) :=
          hT_out ⟨x, hxB, rfl⟩
        simpa [Metric.mem_closedBall, dist_zero_right] using hy_mem
      have hyΓ' : y ∈ Γ' := Submodule.mem_map_of_mem hxΓ
      rw [← hu_span] at hyΓ'
      rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hyΓ' with ⟨c, hc⟩
      have hy_sum : y = ∑ j : Fin d, (c j : ℝ) • u j := by
        rw [← hc]
        simp [Finsupp.sum_fintype, Int.cast_smul_eq_zsmul ℝ]
      have hx_sum : x = ∑ j : Fin d, (c j : ℝ) • w j := by
        apply T.injective
        rw [map_sum]
        simp_rw [map_smul, w, T.apply_symm_apply]
        exact hy_sum
      refine ⟨fun j => c j, ?_, hx_sum⟩
      have hcov : ZLattice.covolume Γ' MeasureTheory.volume = |(Matrix.of (fun i j => u j i)).det| :=
        covolume_eq_abs_det_col hd Γ' u hu_mem hu_li hu_span
      set U : Matrix (Fin d) (Fin d) ℝ := Matrix.of (fun i j => u j i)
      have hdet_pos : 0 < |U.det| := by
        rw [← hcov]; exact ZLattice.covolume_pos Γ' MeasureTheory.volume
      intro j
      -- Cramer's rule: c j * U.det = (U with col j replaced by y).det
      let Uy : Fin d → EuclideanSpace ℝ (Fin d) := Function.update u j y
      let Mc : Matrix (Fin d) (Fin d) ℝ :=
        Matrix.of (fun i k => if k = j then (c i : ℝ) else if i = k then 1 else 0)
      have hprod_U : Matrix.of (fun i k => Uy k i) = U * Mc := by
        ext i k
        simp only [Matrix.of_apply, Matrix.mul_apply, U, Mc]
        by_cases hkj : k = j
        · subst hkj
          simp only [↓reduceIte, Uy, Function.update_self]
          have hi := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z i) hy_sum
          simpa [Finset.sum_apply, mul_comm] using hi
        · simp only [hkj, ↓reduceIte, Uy, Function.update_of_ne hkj]
          rw [Finset.sum_eq_single k]
          · simp
          · intro m _ hmk; simp [hmk]
          · intro hk; exact False.elim (hk (Finset.mem_univ k))
      have hcramer : |(c j : ℝ)| * |U.det| ≤ ‖y‖ * ∏ i ∈ Finset.univ.erase j, ‖u i‖ := by
        have hdet_eq : |(Matrix.of (fun i k => Uy k i)).det| = |(c j : ℝ)| * |U.det| := by
          rw [hprod_U, Matrix.det_mul, det_updateCol_one j (fun i => (c i : ℝ)), abs_mul, mul_comm]
        rw [← hdet_eq]
        have hhad := abs_det_col_le_prod_norm Uy
        have hprod_Uy : ∏ i : Fin d, ‖Uy i‖ = ‖y‖ * ∏ i ∈ Finset.univ.erase j, ‖u i‖ := by
          rw [← Finset.mul_prod_erase Finset.univ (fun i => ‖Uy i‖) (Finset.mem_univ j)]
          simp only [Uy, Function.update_self]
          congr 1
          refine Finset.prod_congr rfl fun i hi => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rwa [hprod_Uy] at hhad
      have hcj_le : |(c j : ℝ)| * ‖u j‖ ≤ (d : ℝ) * (C_M * (d : ℝ)) ^ (C_M * (d : ℝ)) := by
        have h1 : |(c j : ℝ)| * ‖u j‖ * |U.det| ≤ ‖y‖ * ∏ i : Fin d, ‖u i‖ := by
          have hpu : ∏ i : Fin d, ‖u i‖ = ‖u j‖ * ∏ i ∈ Finset.univ.erase j, ‖u i‖ :=
            (Finset.mul_prod_erase Finset.univ (fun i => ‖u i‖) (Finset.mem_univ j)).symm
          rw [hpu]
          have hmul := mul_le_mul_of_nonneg_right hcramer (norm_nonneg (u j))
          linarith
        have h2 : ‖y‖ * ∏ i : Fin d, ‖u i‖ ≤
            (d : ℝ) * ((C_M * (d : ℝ)) ^ (C_M * (d : ℝ)) * |U.det|) := by
          rw [← hcov]
          exact mul_le_mul hy_norm hu_prod (Finset.prod_nonneg fun _ _ => norm_nonneg _) hd_pos.le
        have h3 : |(c j : ℝ)| * ‖u j‖ * |U.det| ≤ ((d : ℝ) * (C_M * (d : ℝ)) ^ (C_M * (d : ℝ))) * |U.det| := by
          linarith
        exact le_of_mul_le_mul_right h3 hdet_pos
      have hN_gt : 1 / (2 * (d : ℝ) * ‖u j‖) < (N j : ℝ) := by
        dsimp only [N]; exact_mod_cast Nat.lt_floor_add_one (1 / (2 * (d : ℝ) * ‖u j‖))
      have hinv_u : 1 / ‖u j‖ < 2 * (d : ℝ) * (N j : ℝ) := by
        have hden_pos : 0 < 2 * (d : ℝ) * ‖u j‖ := mul_pos (mul_pos (by norm_num) hd_pos) (hu_pos j)
        rw [div_lt_iff₀ (hu_pos j)]
        rw [div_lt_iff₀ hden_pos] at hN_gt
        linarith
      have hcj_lt_N : |(c j : ℝ)| < 2 * (d : ℝ) ^ 2 * (C_M * (d : ℝ)) ^ (C_M * (d : ℝ)) * (N j : ℝ) := by
        have h1 : |(c j : ℝ)| ≤ (d : ℝ) * (C_M * (d : ℝ)) ^ (C_M * (d : ℝ)) * (1 / ‖u j‖) := by
          rw [mul_one_div, le_div_iff₀ (hu_pos j)]; exact hcj_le
        have hfac_pos : 0 < (d : ℝ) * (C_M * (d : ℝ)) ^ (C_M * (d : ℝ)) := by positivity
        have h2 := mul_lt_mul_of_pos_left hinv_u hfac_pos
        linarith
      -- Bound 2 * d^2 * (C_M * d)^(C_M * d) ≤ d^(C * d) for d ≥ 2
      have hpow_dom : 2 * (d : ℝ) ^ 2 * (C_M * (d : ℝ)) ^ (C_M * (d : ℝ)) ≤ (d : ℝ) ^ (C * (d : ℝ)) := by
        have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hlogd : Real.log 2 ≤ Real.log (d : ℝ) := Real.log_le_log (by norm_num) hd2R
        have hlogd_pos : 0 < Real.log (d : ℝ) := lt_of_lt_of_le hlog2 hlogd
        have hCM_le : C_M ≤ (d : ℝ) ^ (Real.log (max 1 C_M) / Real.log 2) := by
          have h1 : C_M ≤ max 1 C_M := le_max_right _ _
          have h2 : max 1 C_M = Real.exp (Real.log (max 1 C_M)) :=
            (Real.exp_log (lt_of_lt_of_le (by norm_num) (le_max_left _ _))).symm
          have h3 : Real.log (max 1 C_M) ≤ (Real.log (max 1 C_M) / Real.log 2) * Real.log (d : ℝ) := by
            have hnn : 0 ≤ Real.log (max 1 C_M) := Real.log_nonneg (le_max_left _ _)
            rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
            exact mul_le_mul_of_nonneg_left hlogd hnn
          rw [Real.rpow_def_of_pos hd_pos]
          calc C_M ≤ max 1 C_M := h1
            _ = Real.exp (Real.log (max 1 C_M)) := h2
            _ ≤ Real.exp (Real.log (d : ℝ) * (Real.log (max 1 C_M) / Real.log 2)) :=
                Real.exp_le_exp.mpr (by linarith)
        set α : ℝ := Real.log (max 1 C_M) / Real.log 2
        have hCMd : C_M * (d : ℝ) ≤ (d : ℝ) ^ (α + 1) := by
          rw [Real.rpow_add hd_pos, Real.rpow_one]
          exact mul_le_mul_of_nonneg_right hCM_le hd_pos.le
        have hpow1 : (C_M * (d : ℝ)) ^ (C_M * (d : ℝ)) ≤ (d : ℝ) ^ ((α + 1) * (C_M * (d : ℝ))) := by
          calc (C_M * (d : ℝ)) ^ (C_M * (d : ℝ))
              ≤ ((d : ℝ) ^ (α + 1)) ^ (C_M * (d : ℝ)) :=
                Real.rpow_le_rpow (by positivity) hCMd (by positivity)
            _ = (d : ℝ) ^ ((α + 1) * (C_M * (d : ℝ))) := (Real.rpow_mul hd_pos.le _ _).symm
        have h2d2 : 2 * (d : ℝ) ^ 2 ≤ (d : ℝ) ^ (3 : ℝ) := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          nlinarith
        have hC_ge : 2 * C_M + 6 + C_M * α ≤ C := by
          have h1 : 2 * C_M + 6 + C_M * Real.log (max 1 C_M) / Real.log 2 ≤ C := le_max_right _ _
          have h2 : C_M * α = C_M * Real.log (max 1 C_M) / Real.log 2 := by
            dsimp only [α]; rw [mul_div_assoc]
          linarith
        have hexp_le : (3 : ℝ) + (α + 1) * (C_M * (d : ℝ)) ≤ C * (d : ℝ) := by
          have h3le : (3 : ℝ) ≤ 6 * (d : ℝ) := by linarith
          nlinarith
        calc 2 * (d : ℝ) ^ 2 * (C_M * (d : ℝ)) ^ (C_M * (d : ℝ))
            ≤ (d : ℝ) ^ (3 : ℝ) * (d : ℝ) ^ ((α + 1) * (C_M * (d : ℝ))) :=
              mul_le_mul h2d2 hpow1 (by positivity) (by positivity)
          _ = (d : ℝ) ^ ((3 : ℝ) + (α + 1) * (C_M * (d : ℝ))) := (Real.rpow_add hd_pos _ _).symm
          _ ≤ (d : ℝ) ^ (C * (d : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
      have hfinal : |(c j : ℝ)| < (d : ℝ) ^ (C * (d : ℝ)) * (N j : ℝ) :=
        lt_of_lt_of_le hcj_lt_N (mul_le_mul_of_nonneg_right hpow_dom (Nat.cast_nonneg _))
      exact abs_lt.mp hfinal

/-- Lemma 9.2 (Discrete John theorem). -/
def claim_14 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ), 1 ≤ d →
    ∀ (B : Set (EuclideanSpace ℝ (Fin d))),
      B.Nonempty → Bornology.IsBounded B → IsOpen B → Convex ℝ B → (∀ x ∈ B, -x ∈ B) →
    ∀ (Γ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Γ] [IsZLattice ℝ Γ],
      ∃ (w : Fin d → EuclideanSpace ℝ (Fin d)) (N : Fin d → ℕ),
        (∀ j, w j ∈ Γ) ∧
        LinearIndependent ℝ w ∧
        (∀ j, 1 ≤ N j) ∧
        openBoxImg (fun j => (N j : ℝ)) w ⊆ B ∩ (Γ : Set (EuclideanSpace ℝ (Fin d))) ∧
        B ∩ (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆
          openBoxImg (fun j => (d : ℝ) ^ (C * (d : ℝ)) * (N j : ℝ)) w

theorem prove_claim_14 : claim_14 :=
  prove_djt_from_mahler prove_claim_9

/-! ### Part 7: Claims 15-16 (Lemma 9.3 and Lemma 6.3) and their proofs -/

def openSymCoord (M : ℤ) : Finset ℤ :=
  (Finset.Icc (-M) M).filter (fun m => -M < 2 * m ∧ 2 * m < M)

def openSymBox {r : ℕ} (M : Fin r → ℤ) : Finset (Fin r → ℤ) :=
  Fintype.piFinset (fun j => openSymCoord (M j))

def gapSet {G : Type*} [AddCommGroup G] [DecidableEq G] {r : ℕ}
    (a : G) (M : Fin r → ℤ) (v : Fin r → G) : Finset G :=
  (openSymBox M).image (fun m => a + ∑ j : Fin r, m j • v j)

def isProperGAP {G : Type*} [AddCommGroup G] {r : ℕ}
    (M : Fin r → ℤ) (v : Fin r → G) : Prop :=
  Set.InjOn (fun m : Fin r → ℤ => ∑ j : Fin r, m j • v j) (openSymBox M : Set (Fin r → ℤ))

private lemma mem_openSymCoord_iff {M m : ℤ} :
    m ∈ openSymCoord M ↔ -M < 2 * m ∧ 2 * m < M := by
  simp only [openSymCoord, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · exact And.right
  · intro h; exact ⟨⟨by omega, by omega⟩, h⟩

private lemma openSymCoord_eq_Icc {M : ℤ} (hM : 1 ≤ M) :
    openSymCoord M = Finset.Icc (-((M - 1) / 2)) ((M - 1) / 2) := by
  ext m
  rw [mem_openSymCoord_iff, Finset.mem_Icc]
  omega

private lemma openSymCoord_card {M : ℤ} (hM : 1 ≤ M) :
    (openSymCoord M).card = 2 * ((M - 1) / 2).toNat + 1 := by
  rw [openSymCoord_eq_Icc hM, Int.card_Icc]
  omega

private lemma openSymCoord_empty_of_le_zero {M : ℤ} (hM : M ≤ 0) :
    openSymCoord M = ∅ := by
  ext m
  simp only [mem_openSymCoord_iff, Finset.notMem_empty, iff_false]
  omega

private lemma gapSet_card_of_proper {G : Type*} [AddCommGroup G] [DecidableEq G] {r : ℕ}
    (a : G) (M : Fin r → ℤ) (v : Fin r → G) (h : isProperGAP M v) :
    (gapSet a M v).card = (openSymBox M).card := by
  unfold gapSet
  apply Finset.card_image_of_injOn
  intro m1 hm1 m2 hm2 heq
  exact h hm1 hm2 (add_left_cancel heq)

private def tupleGcd {d : ℕ} (m : Fin d → ℤ) : ℕ :=
  Finset.univ.fold Nat.gcd 0 (fun j => (m j).natAbs)

private lemma tupleGcd_dvd {d : ℕ} (m : Fin d → ℤ) (j : Fin d) :
    tupleGcd m ∣ (m j).natAbs := by
  unfold tupleGcd
  have hmem : j ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ j
  generalize hs : (Finset.univ : Finset (Fin d)) = s at hmem ⊢
  clear hs
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.notMem_empty _ hmem)
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hmem with rfl | hms
    · exact Nat.gcd_dvd_left _ _
    · exact dvd_trans (Nat.gcd_dvd_right _ _) (ih hms)

private lemma dvd_tupleGcd {d : ℕ} (m : Fin d → ℤ) (k : ℕ)
    (hk : ∀ j : Fin d, k ∣ (m j).natAbs) : k ∣ tupleGcd m := by
  unfold tupleGcd
  have hall : ∀ j ∈ (Finset.univ : Finset (Fin d)), k ∣ (m j).natAbs := fun j _ => hk j
  generalize hs : (Finset.univ : Finset (Fin d)) = s at hall ⊢
  clear hs
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact Nat.dvd_gcd (hall a (Finset.mem_insert_self a s))
      (ih fun j hj => hall j (Finset.mem_insert_of_mem hj))

private lemma tupleGcd_pos {d : ℕ} (m : Fin d → ℤ) (hm : ∃ j, m j ≠ 0) :
    0 < tupleGcd m := by
  rcases hm with ⟨j, hj⟩
  have hdvd := tupleGcd_dvd m j
  by_contra h0
  have hzero : tupleGcd m = 0 := by omega
  rw [hzero, zero_dvd_iff, Int.natAbs_eq_zero] at hdvd
  exact hj hdvd

private lemma tupleGcd_mul {d : ℕ} (c : ℤ) (m : Fin d → ℤ) :
    tupleGcd (fun j => c * m j) = c.natAbs * tupleGcd m := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul, Int.natAbs_zero, zero_mul]
    unfold tupleGcd
    have h0 : ∀ s : Finset (Fin d), s.fold Nat.gcd 0 (fun _ => 0) = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => rfl
      | @insert a s ha ih => rw [Finset.fold_insert ha, ih, Nat.gcd_zero_right]
    exact h0 Finset.univ
  · apply Nat.dvd_antisymm
    · have hcdvd : c.natAbs ∣ tupleGcd (fun j => c * m j) := by
        apply dvd_tupleGcd
        intro j
        rw [Int.natAbs_mul]
        exact dvd_mul_right _ _
      rcases hcdvd with ⟨k, hk⟩
      rw [hk]
      apply Nat.mul_dvd_mul_left
      apply dvd_tupleGcd
      intro j
      have h1 := tupleGcd_dvd (fun i => c * m i) j
      rw [hk, Int.natAbs_mul] at h1
      exact (Nat.mul_dvd_mul_iff_left (Int.natAbs_pos.mpr hc)).mp h1
    · apply dvd_tupleGcd
      intro j
      rw [Int.natAbs_mul]
      exact Nat.mul_dvd_mul_left c.natAbs (tupleGcd_dvd m j)

/-- Cardinality of a symmetric box image grows by at most ∏ t_j under coordinate-wise box dilation. -/
private lemma card_symBox_image_le {G : Type*} [AddCommGroup G] [DecidableEq G] {k : ℕ}
    (u : Fin k → G) (A B t : Fin k → ℕ)
    (ht : ∀ j : Fin k, 2 * A j + 1 ≤ t j * (2 * B j + 1)) :
    ((Fintype.piFinset (fun j => Finset.Icc (-(A j : ℤ)) (A j : ℤ))).image
      (fun n : Fin k → ℤ => ∑ j : Fin k, n j • u j)).card ≤
    (∏ j : Fin k, t j) *
      ((Fintype.piFinset (fun j => Finset.Icc (-(B j : ℤ)) (B j : ℤ))).image
        (fun n : Fin k → ℤ => ∑ j : Fin k, n j • u j)).card := by
  classical
  let boxA : Finset (Fin k → ℤ) := Fintype.piFinset (fun j => Finset.Icc (-(A j : ℤ)) (A j : ℤ))
  let boxB : Finset (Fin k → ℤ) := Fintype.piFinset (fun j => Finset.Icc (-(B j : ℤ)) (B j : ℤ))
  let imgB : Finset G := boxB.image (fun n : Fin k → ℤ => ∑ j : Fin k, n j • u j)
  let Q : Finset (Fin k → ℕ) := Fintype.piFinset (fun j => Finset.range (t j))
  let sh : (Fin k → ℕ) → G := fun q =>
    ∑ j : Fin k, (-(A j : ℤ) + (B j : ℤ) + (q j : ℤ) * ((2 * B j + 1 : ℕ) : ℤ)) • u j
  have hsub : boxA.image (fun n : Fin k → ℤ => ∑ j : Fin k, n j • u j) ⊆
      Q.biUnion (fun q => imgB.image (fun g => sh q + g)) := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨n, hn, rfl⟩
    have hn' := Fintype.mem_piFinset.mp hn
    let q : Fin k → ℕ := fun j => (n j + (A j : ℤ)).toNat / (2 * B j + 1)
    let y : Fin k → ℤ := fun j => (((n j + (A j : ℤ)).toNat % (2 * B j + 1) : ℕ) : ℤ) - (B j : ℤ)
    have hq_mem : q ∈ Q := by
      rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_range]
      have hnj := Finset.mem_Icc.mp (hn' j)
      have hlt : (n j + (A j : ℤ)).toNat < t j * (2 * B j + 1) := by
        have h1 : (n j + (A j : ℤ)).toNat < 2 * A j + 1 := by omega
        exact lt_of_lt_of_le h1 (ht j)
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
    have hy_mem : y ∈ boxB := by
      rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_Icc]
      have hrem : (n j + (A j : ℤ)).toNat % (2 * B j + 1) < 2 * B j + 1 :=
        Nat.mod_lt _ (by omega)
      dsimp only [y]
      omega
    have hsum_eq : sh q + ∑ j : Fin k, y j • u j = ∑ j : Fin k, n j • u j := by
      dsimp only [sh]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← add_zsmul]
      congr 1
      have hnj := Finset.mem_Icc.mp (hn' j)
      have hdm : (n j + (A j : ℤ)).toNat / (2 * B j + 1) * (2 * B j + 1) +
          (n j + (A j : ℤ)).toNat % (2 * B j + 1) = (n j + (A j : ℤ)).toNat := by
        rw [mul_comm]; exact Nat.div_add_mod _ _
      have hdmZ : (((n j + (A j : ℤ)).toNat / (2 * B j + 1) : ℕ) : ℤ) * ((2 * B j + 1 : ℕ) : ℤ) +
          (((n j + (A j : ℤ)).toNat % (2 * B j + 1) : ℕ) : ℤ) =
          (((n j + (A j : ℤ)).toNat : ℕ) : ℤ) := by exact_mod_cast hdm
      have htoNat : ((n j + (A j : ℤ)).toNat : ℤ) = n j + (A j : ℤ) := by omega
      dsimp only [q, y]
      linarith
    exact Finset.mem_biUnion.mpr ⟨q, hq_mem, Finset.mem_image.mpr
      ⟨∑ j : Fin k, y j • u j, Finset.mem_image.mpr ⟨y, hy_mem, rfl⟩, hsum_eq⟩⟩
  calc (boxA.image (fun n : Fin k → ℤ => ∑ j : Fin k, n j • u j)).card
      ≤ (Q.biUnion (fun q => imgB.image (fun g => sh q + g))).card := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ Q, (imgB.image (fun g => sh q + g)).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Q, imgB.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = Q.card * imgB.card := by simp
    _ = (∏ j : Fin k, t j) * imgB.card := by
        simp only [Q, Fintype.card_piFinset, Finset.card_range]

/-- When every non-zero element has order > |gapSet 0 M v| and v j ≠ 0, coordinate span 2*L_j+1 ≤ |gapSet 0 M v|. -/
private lemma coord_span_le_gapSet_card {G : Type*} [AddCommGroup G] [DecidableEq G] {d : ℕ}
    (M : Fin d → ℤ) (hM : ∀ j, 1 ≤ M j) (v : Fin d → G)
    (hord : ∀ g : G, g ≠ 0 → ∀ k : ℕ, 0 < k → k ≤ (gapSet 0 M v).card → k • g ≠ 0)
    (j : Fin d) (hvj : v j ≠ 0) :
    2 * ((M j - 1) / 2).toNat + 1 ≤ (gapSet 0 M v).card := by
  classical
  set L : ℕ := ((M j - 1) / 2).toNat
  have hmem_gap : ∀ t : ℤ, -(L : ℤ) ≤ t → t ≤ (L : ℤ) → t • v j ∈ gapSet 0 M v := by
    intro t ht1 ht2
    refine Finset.mem_image.mpr ⟨fun i => if i = j then t else 0, ?_, ?_⟩
    · rw [openSymBox, Fintype.mem_piFinset]
      intro i
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, openSymCoord_eq_Icc (hM i), Finset.mem_Icc]
        have hL_eq : (L : ℤ) = (M i - 1) / 2 := by have := hM i; dsimp only [L]; omega
        rw [← hL_eq]
        exact ⟨ht1, ht2⟩
      · rw [if_neg hij, mem_openSymCoord_iff]
        have := hM i; omega
    · rw [zero_add, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hinj : Set.InjOn (fun t : ℤ => t • v j) (Finset.Icc (-(L : ℤ)) (L : ℤ) : Set ℤ) := by
    intro t1 ht1 t2 ht2 heq
    by_contra hne
    have ht1' := Finset.mem_Icc.mp ht1
    have ht2' := Finset.mem_Icc.mp ht2
    set k : ℕ := (t1 - t2).natAbs
    have hk_pos : 0 < k := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
    have hk_le : k ≤ 2 * L := by dsimp only [k]; omega
    have hkv : k • v j = 0 := by
      have hsub : (t1 - t2) • v j = 0 := by rw [sub_zsmul, add_neg_eq_zero]; exact heq
      rcases Int.natAbs_eq (t1 - t2) with hpos | hneg
      · have : (k : ℤ) • v j = 0 := by rwa [← hpos]
        rwa [natCast_zsmul] at this
      · have : (-(k : ℤ)) • v j = 0 := by rwa [← hneg]
        rw [neg_zsmul, neg_eq_zero, natCast_zsmul] at this
        exact this
    have hex : ∃ m : ℕ, 0 < m ∧ m • v j = 0 := ⟨k, hk_pos, hkv⟩
    let k0 : ℕ := Nat.find hex
    have hk0_spec : 0 < k0 ∧ k0 • v j = 0 := Nat.find_spec hex
    have hk0_le_k : k0 ≤ k := Nat.find_min' hex ⟨hk_pos, hkv⟩
    have hk0_le_2L : k0 ≤ 2 * L := le_trans hk0_le_k hk_le
    have hmap : ∀ u ∈ Finset.range k0, ((u : ℤ) - (L : ℤ)) • v j ∈ gapSet 0 M v := by
      intro u hu
      rw [Finset.mem_range] at hu
      exact hmem_gap _ (by omega) (by omega)
    have hmap_inj : Set.InjOn (fun u : ℕ => ((u : ℤ) - (L : ℤ)) • v j) (Finset.range k0 : Set ℕ) := by
      intro u1 hu1 u2 hu2 huEq
      rw [Finset.mem_coe, Finset.mem_range] at hu1 hu2
      by_contra hune
      have hdiff_eq : ((u1 : ℤ) - (u2 : ℤ)) • v j = 0 := by
        have h1 : (((u1 : ℤ) - (L : ℤ)) - ((u2 : ℤ) - (L : ℤ))) • v j = 0 := by
          rw [sub_zsmul, add_neg_eq_zero]; exact huEq
        simpa [sub_sub_sub_cancel_right] using h1
      set m : ℕ := ((u1 : ℤ) - (u2 : ℤ)).natAbs
      have hm_pos : 0 < m := Int.natAbs_pos.mpr (by omega)
      have hm_lt : m < k0 := by dsimp only [m]; omega
      have hmv : m • v j = 0 := by
        rcases Int.natAbs_eq ((u1 : ℤ) - (u2 : ℤ)) with hpos | hneg
        · have : (m : ℤ) • v j = 0 := by rwa [← hpos]
          rwa [natCast_zsmul] at this
        · have : (-(m : ℤ)) • v j = 0 := by rwa [← hneg]
          rw [neg_zsmul, neg_eq_zero, natCast_zsmul] at this
          exact this
      exact Nat.find_min hex hm_lt ⟨hm_pos, hmv⟩
    have hk0_le_card : k0 ≤ (gapSet 0 M v).card := by
      have h := Finset.card_le_card_of_injOn (fun u : ℕ => ((u : ℤ) - (L : ℤ)) • v j) hmap hmap_inj
      simpa using h
    exact hord (v j) hvj k0 hk0_spec.1 hk0_le_card hk0_spec.2
  have hcard := Finset.card_le_card_of_injOn (fun t : ℤ => t • v j)
    (fun t ht => hmem_gap t (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2) hinj
  rw [Int.card_Icc] at hcard
  omega

set_option maxHeartbeats 800000 in
/-- Rank-drop step using Discrete John's theorem with actual image cardinality |gapSet 0 M v|. -/
private lemma proper_rank_drop {C_J : ℝ} (hCJ : 0 < C_J)
    (hDJT : ∀ (d : ℕ), 1 ≤ d →
      ∀ (B : Set (EuclideanSpace ℝ (Fin d))),
        B.Nonempty → Bornology.IsBounded B → IsOpen B → Convex ℝ B → (∀ x ∈ B, -x ∈ B) →
      ∀ (Γ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Γ] [IsZLattice ℝ Γ],
        ∃ (w : Fin d → EuclideanSpace ℝ (Fin d)) (N : Fin d → ℕ),
          (∀ j, w j ∈ Γ) ∧
          LinearIndependent ℝ w ∧
          (∀ j, 1 ≤ N j) ∧
          openBoxImg (fun j => (N j : ℝ)) w ⊆ B ∩ (Γ : Set (EuclideanSpace ℝ (Fin d))) ∧
          B ∩ (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆
            openBoxImg (fun j => (d : ℝ) ^ (C_J * (d : ℝ)) * (N j : ℝ)) w)
    {G : Type} [AddCommGroup G] [DecidableEq G]
    {d' : ℕ} (hd' : 1 ≤ d') (M : Fin (d' + 1) → ℤ) (hM3 : ∀ j, 3 ≤ M j)
    (v : Fin (d' + 1) → G) (hv_nz : ∀ j, v j ≠ 0) (hnot : ¬ isProperGAP M v)
    (hord : ∀ g : G, g ≠ 0 → ∀ k : ℕ, 0 < k → k ≤ (gapSet 0 M v).card → k • g ≠ 0) :
    ∃ (M₁ : Fin d' → ℤ) (w₁ : Fin d' → G),
      (∀ i, 1 ≤ M₁ i) ∧
      gapSet 0 M v ⊆ gapSet 0 M₁ w₁ ∧
      ((gapSet 0 M₁ w₁).card : ℝ) ≤
        (150 * ((d' : ℝ) ^ (C_J * (d' : ℝ)))) ^ d' * ((gapSet 0 M v).card : ℝ) := by
  classical
  have hM : ∀ j, 1 ≤ M j := fun j => by have := hM3 j; omega
  -- Extract nontrivial relation m ≠ 0 with ∑ m_j • v_j = 0
  unfold isProperGAP Set.InjOn at hnot
  push_neg at hnot
  rcases hnot with ⟨n1, hn1, n2, hn2, hsum_eq, hne⟩
  have hn1' : ∀ j, n1 j ∈ openSymCoord (M j) := Fintype.mem_piFinset.mp hn1
  have hn2' : ∀ j, n2 j ∈ openSymCoord (M j) := Fintype.mem_piFinset.mp hn2
  set L : Fin (d' + 1) → ℕ := fun j => ((M j - 1) / 2).toNat
  have hL1 : ∀ j, 1 ≤ L j := fun j => by
    have := hM3 j; dsimp only [L]; omega
  have hL_card_le : ∀ j, 2 * L j + 1 ≤ (gapSet 0 M v).card := fun j =>
    coord_span_le_gapSet_card M hM v hord j (hv_nz j)
  have hn_le : ∀ (n : Fin (d' + 1) → ℤ), (∀ j, n j ∈ openSymCoord (M j)) →
      ∀ j, (n j).natAbs ≤ L j := by
    intro n hn j
    have hmem := (openSymCoord_eq_Icc (hM j) ▸ hn j)
    rw [Finset.mem_Icc] at hmem
    have hMj := hM j
    dsimp only [L]
    omega
  set m0 : Fin (d' + 1) → ℤ := fun j => n2 j - n1 j
  have hm0_ne : ∃ j, m0 j ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hne
    ext j
    have := hall j
    dsimp only [m0] at this
    omega
  have hm0_sum : ∑ j : Fin (d' + 1), m0 j • v j = 0 := by
    simp only [m0, sub_zsmul, ← sub_eq_add_neg, Finset.sum_sub_distrib, sub_eq_zero]
    exact hsum_eq.symm
  have hm0_le : ∀ j, (m0 j).natAbs ≤ 2 * L j := by
    intro j
    have h1 := hn_le n1 hn1' j
    have h2 := hn_le n2 hn2' j
    dsimp only [m0]
    omega
  -- Reduce by gcd
  set g : ℕ := tupleGcd m0
  have hg_pos : 0 < g := tupleGcd_pos m0 hm0_ne
  set m1 : Fin (d' + 1) → ℤ := fun j => m0 j / (g : ℤ)
  have hm1_mul : ∀ j, (g : ℤ) * m1 j = m0 j := by
    intro j
    have hdvd : (g : ℤ) ∣ m0 j := Int.natCast_dvd.mpr (tupleGcd_dvd m0 j)
    exact Int.mul_ediv_cancel' hdvd
  have hm1_gcd : tupleGcd m1 = 1 := by
    have h1 := tupleGcd_mul (g : ℤ) m1
    have heq : (fun j => (g : ℤ) * m1 j) = m0 := funext hm1_mul
    rw [heq, Int.natAbs_natCast] at h1
    change g = g * tupleGcd m1 at h1
    have : g * 1 = g * tupleGcd m1 := by omega
    exact (Nat.mul_left_cancel hg_pos this).symm
  have hm1_sum : ∑ j : Fin (d' + 1), m1 j • v j = 0 := by
    have hgsum : g • (∑ j : Fin (d' + 1), m1 j • v j) = 0 := by
      rw [Finset.smul_sum]
      calc ∑ j : Fin (d' + 1), g • (m1 j • v j)
          = ∑ j : Fin (d' + 1), ((g : ℤ) * m1 j) • v j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← natCast_zsmul, mul_zsmul]
        _ = ∑ j : Fin (d' + 1), m0 j • v j := by simp_rw [hm1_mul]
        _ = 0 := hm0_sum
    by_contra hnz
    rcases hm0_ne with ⟨j0, hj0⟩
    have hg_le_abs : g ≤ (m0 j0).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hj0) (tupleGcd_dvd m0 j0)
    have hg_le_card : g ≤ (gapSet 0 M v).card := by
      have h1 : g ≤ 2 * L j0 := le_trans hg_le_abs (hm0_le j0)
      have h2 := hL_card_le j0
      omega
    exact hord _ hnz g hg_pos hg_le_card hgsum
  have hm1_le : ∀ j, (m1 j).natAbs ≤ 2 * L j := by
    intro j
    have h1 := hm0_le j
    have h2 : g * (m1 j).natAbs = (m0 j).natAbs := by
      rw [← hm1_mul j, Int.natAbs_mul, Int.natAbs_natCast]
    have h3 : (m1 j).natAbs ≤ g * (m1 j).natAbs := Nat.le_mul_of_pos_left _ hg_pos
    omega
  have hm1_ne : ∃ j, m1 j ≠ 0 := by
    rcases hm0_ne with ⟨j, hj⟩
    refine ⟨j, fun h0 => hj ?_⟩
    rw [← hm1_mul j, h0, mul_zero]
  -- Pick jmax maximizing |m1 j| / L j (with L j ≥ 1)
  have hmax_ex : ∃ jmax : Fin (d' + 1),
      ∀ j : Fin (d' + 1), ((m1 j).natAbs : ℝ) / (L j : ℝ) ≤
        ((m1 jmax).natAbs : ℝ) / (L jmax : ℝ) := by
    rcases Finset.exists_max_image Finset.univ (fun j : Fin (d' + 1) => ((m1 j).natAbs : ℝ) / (L j : ℝ))
      Finset.univ_nonempty with ⟨jmax, _, hmax⟩
    exact ⟨jmax, fun j => hmax j (Finset.mem_univ j)⟩
  rcases hmax_ex with ⟨jmax, hjmax⟩
  have hm1_jmax_ne : m1 jmax ≠ 0 := by
    rcases hm1_ne with ⟨j, hj⟩
    intro h0
    have h1 := hjmax j
    rw [h0, Int.natAbs_zero, Nat.cast_zero, zero_div] at h1
    have hpos : (0 : ℝ) < ((m1 j).natAbs : ℝ) / (L j : ℝ) := by
      have h1' : (0 : ℝ) < ((m1 j).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hj
      have h2' : (0 : ℝ) < (L j : ℝ) := by exact_mod_cast (show 0 < L j by have := hL1 j; omega)
      positivity
    linarith
  -- Permute jmax to Fin.last d' and orient so m' (Fin.last d') > 0
  let σ : Equiv.Perm (Fin (d' + 1)) := Equiv.swap jmax (Fin.last d')
  let sgn : ℤ := if 0 < m1 jmax then 1 else -1
  have hsgn_abs : sgn.natAbs = 1 := by dsimp only [sgn]; split_ifs <;> decide
  set m' : Fin (d' + 1) → ℤ := fun j => sgn * m1 (σ j)
  set v' : Fin (d' + 1) → G := fun j => v (σ j)
  set L' : Fin (d' + 1) → ℕ := fun j => L (σ j)
  have hL'1 : ∀ j, 1 ≤ L' j := fun j => hL1 (σ j)
  have hm'_last_pos : 0 < m' (Fin.last d') := by
    dsimp only [m', σ, sgn]
    rw [Equiv.swap_apply_right]
    split_ifs <;> omega
  have hm'_sum : ∑ j : Fin (d' + 1), m' j • v' j = 0 := by
    have h1 : ∑ j : Fin (d' + 1), m' j • v' j = sgn • ∑ j : Fin (d' + 1), m1 (σ j) • v (σ j) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [mul_zsmul]
    rw [h1, Equiv.sum_comp σ (fun j => m1 j • v j), hm1_sum, smul_zero]
  have hm'_gcd : tupleGcd m' = 1 := by
    have h1 : tupleGcd m' = tupleGcd (fun j => m1 (σ j)) := by
      have hm := tupleGcd_mul sgn (fun j => m1 (σ j))
      rw [hsgn_abs, one_mul] at hm
      exact hm
    rw [h1]
    apply Nat.dvd_antisymm
    · have h1' : tupleGcd (fun j => m1 (σ j)) ∣ tupleGcd m1 := by
        apply dvd_tupleGcd
        intro j
        have hdvd := tupleGcd_dvd (fun i => m1 (σ i)) (σ.symm j)
        simpa using hdvd
      rwa [hm1_gcd] at h1'
    · exact Nat.one_dvd _
  have hm'_ratio : ∀ i : Fin d',
      ((m' i.castSucc).natAbs : ℝ) / (L' i.castSucc : ℝ) ≤
        ((m' (Fin.last d')).natAbs : ℝ) / (L' (Fin.last d') : ℝ) := by
    intro i
    have h := hjmax (σ i.castSucc)
    have hlast : σ (Fin.last d') = jmax := Equiv.swap_apply_right _ _
    have habs : ∀ j, (m' j).natAbs = (m1 (σ j)).natAbs := fun j => by
      dsimp only [m']; rw [Int.natAbs_mul, hsgn_abs, one_mul]
    simpa [habs, hlast, L'] using h
  have hm'_le : ∀ j, (m' j).natAbs ≤ 2 * L' j := fun j => by
    have : (m' j).natAbs = (m1 (σ j)).natAbs := by
      dsimp only [m']; rw [Int.natAbs_mul, hsgn_abs, one_mul]
    rw [this]; exact hm1_le (σ j)
  set md : ℕ := (m' (Fin.last d')).toNat
  have hmd_pos : 1 ≤ md := by omega
  have hmd_eq : (md : ℤ) = m' (Fin.last d') := by omega
  have hmd_posR : (0 : ℝ) < (md : ℝ) := by exact_mod_cast (show 0 < md by omega)
  -- Construct lattice Γ = Z^{d'} + Z * q in EuclideanSpace ℝ (Fin d')
  let q : EuclideanSpace ℝ (Fin d') :=
    WithLp.toLp 2 (fun i => -((m' i.castSucc : ℝ) / (md : ℝ)))
  let eb : OrthonormalBasis (Fin d') ℝ (EuclideanSpace ℝ (Fin d')) :=
    EuclideanSpace.basisFun (Fin d') ℝ
  let e_std : Fin d' → EuclideanSpace ℝ (Fin d') := fun i => (eb i : EuclideanSpace ℝ (Fin d'))
  have he_apply : ∀ (i j : Fin d'), (e_std i) j = if j = i then 1 else 0 := fun i j => by
    simp [e_std, eb, EuclideanSpace.basisFun_apply, Pi.single_apply]
  have he_norm : ∀ i : Fin d', ‖e_std i‖ = 1 := fun i => eb.orthonormal.1 i
  let Γ : Submodule ℤ (EuclideanSpace ℝ (Fin d')) :=
    Submodule.span ℤ (Set.range e_std ∪ {q})
  let scaleInv : EuclideanSpace ℝ (Fin d') ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d') :=
    { toFun := fun z => (md : ℝ)⁻¹ • z
      invFun := fun z => (md : ℝ) • z
      map_add' := fun x y => smul_add _ x y
      map_smul' := fun c x => smul_comm _ c x
      left_inv := fun z => by dsimp; rw [smul_smul, mul_inv_cancel₀ hmd_posR.ne', one_smul]
      right_inv := fun z => by dsimp; rw [smul_smul, inv_mul_cancel₀ hmd_posR.ne', one_smul] }
  let b_scaled : Module.Basis (Fin d') ℝ (EuclideanSpace ℝ (Fin d')) :=
    eb.toBasis.map scaleInv
  let scaledLat : Submodule ℤ (EuclideanSpace ℝ (Fin d')) := Submodule.span ℤ (Set.range b_scaled)
  have hΓ_le_scaled : Γ ≤ scaledLat := by
    rw [Submodule.span_le]
    rintro x (⟨i, rfl⟩ | rfl)
    · have hmem : e_std i = (md : ℤ) • b_scaled i := by
        ext j
        have hb : (b_scaled i) j = (md : ℝ)⁻¹ * (e_std i) j := by
          change ((md : ℝ)⁻¹ • (eb i : EuclideanSpace ℝ (Fin d'))) j = (md : ℝ)⁻¹ * (e_std i) j
          simp [e_std]
        rw [← Int.cast_smul_eq_zsmul ℝ]
        simp only [PiLp.smul_apply, smul_eq_mul, hb, he_apply, Int.cast_natCast]
        by_cases hij : j = i
        · subst hij; simp [mul_inv_cancel₀ hmd_posR.ne']
        · simp [hij]
      rw [hmem]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · have hmem : q = ∑ i : Fin d', (-(m' i.castSucc)) • b_scaled i := by
        ext j
        have hb : ∀ i : Fin d', (b_scaled i) j = (md : ℝ)⁻¹ * (e_std i) j := fun i => by
          change ((md : ℝ)⁻¹ • (eb i : EuclideanSpace ℝ (Fin d'))) j = (md : ℝ)⁻¹ * (e_std i) j
          simp [e_std]
        simp only [WithLp.ofLp_sum, Finset.sum_apply, ← Int.cast_smul_eq_zsmul ℝ, PiLp.smul_apply, smul_eq_mul,
          hb, he_apply, q, WithLp.ofLp_toLp, Int.cast_neg]
        rw [Finset.sum_eq_single j (fun i _ hij => by simp [Ne.symm hij])
          (fun hj => False.elim (hj (Finset.mem_univ j)))]
        simp [div_eq_mul_inv]
      rw [hmem]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  haveI : DiscreteTopology scaledLat := by
    change DiscreteTopology (Submodule.span ℤ (Set.range b_scaled))
    infer_instance
  haveI : DiscreteTopology Γ := by
    let incl : Γ → scaledLat := fun x => ⟨x.1, hΓ_le_scaled x.2⟩
    have hinj : Function.Injective incl := fun x y hxy => Subtype.ext (congrArg (fun z : scaledLat => z.1) hxy)
    have hcont : Continuous incl := continuous_subtype_val.subtype_mk (fun x => hΓ_le_scaled x.2)
    exact DiscreteTopology.of_continuous_injective hcont hinj
  have hΓ_span : Submodule.span ℝ (Γ : Set (EuclideanSpace ℝ (Fin d'))) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ i : Fin d', (x i) • e_std i := by
      ext j
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, he_apply]
      rw [Finset.sum_eq_single j (fun i _ hij => by simp [Ne.symm hij])
        (fun hj => False.elim (hj (Finset.mem_univ j)))]
      simp
    rw [hx]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
  haveI : IsZLattice ℝ Γ := ⟨hΓ_span⟩
  have hΓ_repr : ∀ x ∈ Γ, ∃ (a : Fin d' → ℤ) (ad : ℤ),
      x = (∑ i : Fin d', (a i : ℝ) • e_std i) + (ad : ℝ) • q := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro y (⟨i, rfl⟩ | rfl)
      · refine ⟨fun j => if j = i then 1 else 0, 0, ?_⟩
        ext k
        simp only [WithLp.ofLp_add, WithLp.ofLp_sum, Pi.add_apply, Finset.sum_apply, PiLp.smul_apply,
          smul_eq_mul, Int.cast_zero, zero_mul, add_zero, he_apply]
        rw [Finset.sum_eq_single i (fun j _ hji => by simp [hji])
          (fun hi => False.elim (hi (Finset.mem_univ i)))]
        simp
      · refine ⟨0, 1, ?_⟩; simp
    · exact ⟨0, 0, by simp⟩
    · rintro y z _ _ ⟨ay, ady, rfl⟩ ⟨az, adz, rfl⟩
      refine ⟨ay + az, ady + adz, ?_⟩
      simp only [Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib]
      abel
    · rintro c y _ ⟨ay, ady, rfl⟩
      refine ⟨fun i => c * ay i, c * ady, ?_⟩
      simp only [← Int.cast_smul_eq_zsmul ℝ, smul_add, Finset.smul_sum, smul_smul, Int.cast_mul]
  let evalVec : (Fin d' → ℤ) → ℤ → G := fun a ad =>
    (∑ i : Fin d', a i • v' i.castSucc) + ad • v' (Fin.last d')
  have heval_wd : ∀ (a b : Fin d' → ℤ) (ad bd : ℤ),
      (∑ i : Fin d', (a i : ℝ) • e_std i) + (ad : ℝ) • q =
      (∑ i : Fin d', (b i : ℝ) • e_std i) + (bd : ℝ) • q →
      evalVec a ad = evalVec b bd := by
    intro a b ad bd heq
    set c : Fin d' → ℤ := fun i => a i - b i
    set cd : ℤ := ad - bd
    have hcoord : ∀ i : Fin d', c i * (md : ℤ) = cd * m' i.castSucc := by
      intro i
      have hi := congrArg (fun z : EuclideanSpace ℝ (Fin d') => z i) heq
      simp only [WithLp.ofLp_add, WithLp.ofLp_sum, Pi.add_apply, Finset.sum_apply, PiLp.smul_apply,
        smul_eq_mul, he_apply, q, WithLp.ofLp_toLp] at hi
      rw [Finset.sum_eq_single i (fun j _ hji => by simp [Ne.symm hji]) (fun h => False.elim (h (Finset.mem_univ i))),
          Finset.sum_eq_single i (fun j _ hji => by simp [Ne.symm hji]) (fun h => False.elim (h (Finset.mem_univ i)))] at hi
      simp only [↓reduceIte, mul_one] at hi
      have hreal : (c i : ℝ) * (md : ℝ) = (cd : ℝ) * (m' i.castSucc : ℝ) := by
        have h1 : ((a i : ℝ) - (b i : ℝ)) * (md : ℝ) = ((ad : ℝ) - (bd : ℝ)) * (m' i.castSucc : ℝ) := by
          have h2 : (a i : ℝ) - (b i : ℝ) = ((ad : ℝ) - (bd : ℝ)) * ((m' i.castSucc : ℝ) / (md : ℝ)) := by linarith
          rw [h2, mul_div_assoc', div_mul_cancel₀ _ hmd_posR.ne']
        simpa [c, cd] using h1
      exact_mod_cast hreal
    have hmd_dvd_cd : (md : ℤ) ∣ cd := by
      have hdvd_nat : md ∣ cd.natAbs := by
        have h1 : md ∣ tupleGcd (fun j => cd * m' j) := by
          apply dvd_tupleGcd
          intro j
          refine Fin.lastCases ?_ ?_ j
          · rw [← hmd_eq, Int.natAbs_mul, Int.natAbs_natCast]; exact dvd_mul_left _ _
          · intro i
            rw [← hcoord i, Int.natAbs_mul, Int.natAbs_natCast]
            exact dvd_mul_left _ _
        rw [tupleGcd_mul, hm'_gcd, mul_one] at h1
        exact h1
      exact Int.natCast_dvd.mpr hdvd_nat
    rcases hmd_dvd_cd with ⟨k, hk⟩
    have hc_eq : ∀ i : Fin d', c i = k * m' i.castSucc := by
      intro i
      have h1 := hcoord i
      rw [hk] at h1
      have h2 : c i * (md : ℤ) = (k * m' i.castSucc) * (md : ℤ) := by linarith
      exact Int.eq_of_mul_eq_mul_right (by omega) h2
    have hdiff0 : evalVec c cd = 0 := by
      dsimp only [evalVec]
      have hsum_k : (∑ i : Fin d', c i • v' i.castSucc) + cd • v' (Fin.last d') =
          k • (∑ j : Fin (d' + 1), m' j • v' j) := by
        rw [Fin.sum_univ_castSucc, smul_add, Finset.smul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => by rw [hc_eq i, mul_zsmul]
        · rw [hk, hmd_eq, mul_comm, mul_zsmul]
      rw [hsum_k, hm'_sum, smul_zero]
    have hsub : evalVec a ad - evalVec b bd = evalVec c cd := by
      dsimp only [evalVec, c, cd]
      simp only [sub_zsmul, ← sub_eq_add_neg, Finset.sum_sub_distrib]
      abel
    exact sub_eq_zero.mp (hsub.trans hdiff0)
  let f : EuclideanSpace ℝ (Fin d') → G := fun x =>
    if hx : x ∈ Γ then evalVec (Classical.choose (hΓ_repr x hx)) (Classical.choose (Classical.choose_spec (hΓ_repr x hx)))
    else 0
  have hf_eval : ∀ (a : Fin d' → ℤ) (ad : ℤ),
      f ((∑ i : Fin d', (a i : ℝ) • e_std i) + (ad : ℝ) • q) = evalVec a ad := by
    intro a ad
    have hx : (∑ i : Fin d', (a i : ℝ) • e_std i) + (ad : ℝ) • q ∈ Γ := by
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => ?_) ?_
      · rw [Int.cast_smul_eq_zsmul ℝ]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
      · rw [Int.cast_smul_eq_zsmul ℝ]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl))
    simp only [f, dif_pos hx]
    exact heval_wd _ _ _ _ (Classical.choose_spec (Classical.choose_spec (hΓ_repr _ hx))).symm
  have hf_sum : ∀ {r : ℕ} (n : Fin r → ℤ) (u : Fin r → EuclideanSpace ℝ (Fin d')),
      (∀ j, u j ∈ Γ) →
      f (∑ j : Fin r, (n j : ℝ) • u j) = ∑ j : Fin r, n j • f (u j) := by
    intro r n u hu
    have hf_add : ∀ x ∈ Γ, ∀ y ∈ Γ, f (x + y) = f x + f y := by
      intro x hx y hy
      rcases hΓ_repr x hx with ⟨ax, adx, rfl⟩
      rcases hΓ_repr y hy with ⟨ay, ady, rfl⟩
      have hxy : ((∑ i : Fin d', (ax i : ℝ) • e_std i) + (adx : ℝ) • q) +
          ((∑ i : Fin d', (ay i : ℝ) • e_std i) + (ady : ℝ) • q) =
          (∑ i : Fin d', (((fun j => ax j + ay j) i : ℤ) : ℝ) • e_std i) + ((adx + ady : ℤ) : ℝ) • q := by
        simp only [Int.cast_add, add_smul, Finset.sum_add_distrib]; abel
      calc f (((∑ i : Fin d', (ax i : ℝ) • e_std i) + (adx : ℝ) • q) +
              ((∑ i : Fin d', (ay i : ℝ) • e_std i) + (ady : ℝ) • q))
          = f ((∑ i : Fin d', (((fun j => ax j + ay j) i : ℤ) : ℝ) • e_std i) + ((adx + ady : ℤ) : ℝ) • q) :=
              congrArg f hxy
        _ = evalVec (fun j => ax j + ay j) (adx + ady) := hf_eval _ _
        _ = evalVec ax adx + evalVec ay ady := by
            dsimp only [evalVec]
            simp only [add_zsmul, Finset.sum_add_distrib]
            abel
        _ = f ((∑ i : Fin d', (ax i : ℝ) • e_std i) + (adx : ℝ) • q) +
            f ((∑ i : Fin d', (ay i : ℝ) • e_std i) + (ady : ℝ) • q) :=
            congrArg₂ (· + ·) (hf_eval ax adx).symm (hf_eval ay ady).symm
    have hf_zsmul : ∀ (c : ℤ) (x : EuclideanSpace ℝ (Fin d')), x ∈ Γ → f ((c : ℝ) • x) = c • f x := by
      intro c x hx
      rcases hΓ_repr x hx with ⟨ax, adx, rfl⟩
      have hcx : (c : ℝ) • ((∑ i : Fin d', (ax i : ℝ) • e_std i) + (adx : ℝ) • q) =
          (∑ i : Fin d', (((fun j => c * ax j) i : ℤ) : ℝ) • e_std i) + ((c * adx : ℤ) : ℝ) • q := by
        simp only [smul_add, Finset.smul_sum, smul_smul, Int.cast_mul]
      calc f ((c : ℝ) • ((∑ i : Fin d', (ax i : ℝ) • e_std i) + (adx : ℝ) • q))
          = f ((∑ i : Fin d', (((fun j => c * ax j) i : ℤ) : ℝ) • e_std i) + ((c * adx : ℤ) : ℝ) • q) :=
              congrArg f hcx
        _ = evalVec (fun j => c * ax j) (c * adx) := hf_eval _ _
        _ = c • evalVec ax adx := by
            dsimp only [evalVec]
            rw [smul_add, Finset.smul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun i _ => by rw [mul_zsmul]
            · rw [mul_zsmul]
        _ = c • f ((∑ i : Fin d', (ax i : ℝ) • e_std i) + (adx : ℝ) • q) :=
            congrArg (c • ·) (hf_eval ax adx).symm
    have h0 : f 0 = 0 := by
      have : (0 : EuclideanSpace ℝ (Fin d')) = (∑ i : Fin d', (((fun _ : Fin d' => (0 : ℤ)) i : ℤ) : ℝ) • e_std i) + ((0 : ℤ) : ℝ) • q := by simp
      rw [this, hf_eval (fun _ => 0) 0]
      simp [evalVec]
    have hgen : ∀ (s : Finset (Fin r)),
        f (∑ j ∈ s, (n j : ℝ) • u j) = ∑ j ∈ s, n j • f (u j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [h0]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have h1 : (n a : ℝ) • u a ∈ Γ := by
          rw [Int.cast_smul_eq_zsmul ℝ]; exact Submodule.smul_mem _ _ (hu a)
        have h2 : ∑ j ∈ s, (n j : ℝ) • u j ∈ Γ :=
          Submodule.sum_mem _ fun j _ => by
            rw [Int.cast_smul_eq_zsmul ℝ]; exact Submodule.smul_mem _ _ (hu j)
        exact (hf_add _ h1 _ h2).trans (congrArg₂ (· + ·) (hf_zsmul _ _ (hu a)) ih)
    exact hgen Finset.univ
  -- Open symmetric convex box B = {t | ∀ i, |t i| < 3 * L' i}
  let Rbox : Fin d' → ℝ := fun i => 3 * (L' i.castSucc : ℝ)
  have hRbox_pos : ∀ i : Fin d', 0 < Rbox i := fun i => by
    dsimp only [Rbox]
    have : (0 : ℝ) < (L' i.castSucc : ℝ) := by exact_mod_cast (show 0 < L' i.castSucc by have := hL'1 i.castSucc; omega)
    positivity
  let B : Set (EuclideanSpace ℝ (Fin d')) := { t | ∀ i : Fin d', |t i| < Rbox i }
  have hBne : B.Nonempty := ⟨0, fun i => by simp [hRbox_pos i]⟩
  have hBbdd : Bornology.IsBounded B := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨∑ i : Fin d', Rbox i, ?_⟩
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖t‖ ≤ ∑ i : Fin d', |t i| := by
      have hdecomp : t = ∑ i : Fin d', (t i) • e_std i := by
        ext j
        simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, he_apply]
        rw [Finset.sum_eq_single j (fun i _ hij => by simp [Ne.symm hij])
          (fun hj => False.elim (hj (Finset.mem_univ j)))]
        simp
      conv_lhs => rw [hdecomp]
      calc ‖∑ i : Fin d', (t i) • e_std i‖
          ≤ ∑ i : Fin d', ‖(t i) • e_std i‖ := norm_sum_le _ _
        _ = ∑ i : Fin d', |t i| := Finset.sum_congr rfl fun i _ => by
            rw [norm_smul, Real.norm_eq_abs, he_norm i, mul_one]
    exact hsq.trans (Finset.sum_le_sum fun i _ => (ht i).le)
  have hBopen : IsOpen B := by
    have hBeq : B = ⋂ i : Fin d', { t : EuclideanSpace ℝ (Fin d') | |t i| < Rbox i } := by
      ext t; simp [B]
    rw [hBeq]
    refine isOpen_iInter_of_finite fun i => ?_
    exact isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ i)) continuous_const
  have hBconv : Convex ℝ B := by
    intro x hx y hy a b ha hb hab i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc |a * x i + b * y i|
        ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * Rbox i + b * Rbox i := by
          rcases eq_or_lt_of_le ha with rfl | ha'
          · have hb1 : b = 1 := by linarith
            subst hb1; simp [hy i]
          · nlinarith [hx i, (hy i).le]
      _ = Rbox i := by rw [← add_mul, hab, one_mul]
  have hBsym : ∀ x ∈ B, -x ∈ B := by
    intro x hx i
    simpa [abs_neg] using hx i
  -- Apply Discrete John's theorem
  rcases hDJT d' hd' B hBne hBbdd hBopen hBconv hBsym Γ with ⟨w, N, hwΓ, _hw_li, hN1, hbox_in, hbox_out⟩
  set D : ℝ := (d' : ℝ) ^ (C_J * (d' : ℝ))
  have hD_ge1 : 1 ≤ D := Real.one_le_rpow (by exact_mod_cast hd') (by positivity)
  -- Normalized representation for every x ∈ Γ: remainder r ∈ [0, md)
  have hnorm_repr : ∀ x ∈ Γ, ∃ (r : Fin md) (b : Fin d' → ℤ),
      x = (∑ i : Fin d', (b i : ℝ) • e_std i) + ((r.val : ℤ) : ℝ) • q := by
    intro x hx
    rcases hΓ_repr x hx with ⟨a, ad, rfl⟩
    let qdiv : ℤ := ad / (md : ℤ)
    let rint : ℤ := ad % (md : ℤ)
    have hr0 : 0 ≤ rint := Int.emod_nonneg ad (by omega)
    have hrlt : rint < (md : ℤ) := Int.emod_lt_of_pos ad (by omega)
    have had_eq : ad = (md : ℤ) * qdiv + rint := (Int.mul_ediv_add_emod ad (md : ℤ)).symm
    refine ⟨⟨rint.toNat, by omega⟩, fun i => a i - qdiv * m' i.castSucc, ?_⟩
    ext k
    simp only [WithLp.ofLp_add, WithLp.ofLp_sum, Pi.add_apply, Finset.sum_apply, PiLp.smul_apply,
      smul_eq_mul, he_apply, q, WithLp.ofLp_toLp]
    rw [Finset.sum_eq_single k (fun j _ hjk => by simp [Ne.symm hjk]) (fun h => False.elim (h (Finset.mem_univ k))),
        Finset.sum_eq_single k (fun j _ hjk => by simp [Ne.symm hjk]) (fun h => False.elim (h (Finset.mem_univ k)))]
    simp only [↓reduceIte, mul_one]
    have hr_cast : ((rint.toNat : ℤ) : ℝ) = (rint : ℝ) := by
      have : (rint.toNat : ℤ) = rint := Int.toNat_of_nonneg hr0
      exact_mod_cast this
    have had_r : (ad : ℝ) = (md : ℝ) * (qdiv : ℝ) + (rint : ℝ) := by exact_mod_cast had_eq
    rw [hr_cast, had_r, Int.cast_sub, Int.cast_mul qdiv (m' k.castSucc)]
    have hmul_div : (md : ℝ) * ((m' k.castSucc : ℝ) / (md : ℝ)) = (m' k.castSucc : ℝ) :=
      mul_div_cancel₀ _ hmd_posR.ne'
    have hLHS : ((md : ℝ) * (qdiv : ℝ) + (rint : ℝ)) * -((m' k.castSucc : ℝ) / (md : ℝ)) =
        -(qdiv : ℝ) * (m' k.castSucc : ℝ) + (rint : ℝ) * -((m' k.castSucc : ℝ) / (md : ℝ)) := by
      calc ((md : ℝ) * (qdiv : ℝ) + (rint : ℝ)) * -((m' k.castSucc : ℝ) / (md : ℝ))
          = -(qdiv : ℝ) * ((md : ℝ) * ((m' k.castSucc : ℝ) / (md : ℝ))) +
              (rint : ℝ) * -((m' k.castSucc : ℝ) / (md : ℝ)) := by ring
        _ = -(qdiv : ℝ) * (m' k.castSucc : ℝ) +
              (rint : ℝ) * -((m' k.castSucc : ℝ) / (md : ℝ)) := by rw [hmul_div]
    linear_combination hLHS
  -- Show f(B ∩ Γ) ⊆ image of [-5L, 5L] under v
  let box5 : Finset (Fin (d' + 1) → ℤ) :=
    Fintype.piFinset (fun j => Finset.Icc (-((5 * L j : ℕ) : ℤ)) ((5 * L j : ℕ) : ℤ))
  have hf_BΓ_sub : ∀ x, x ∈ B ∩ (Γ : Set (EuclideanSpace ℝ (Fin d'))) →
      f x ∈ box5.image (fun n : Fin (d' + 1) → ℤ => ∑ j : Fin (d' + 1), n j • v j) := by
    intro x ⟨hxB, hxΓ⟩
    rcases hnorm_repr x hxΓ with ⟨r, b, hxeq⟩
    have hfx : f x = (∑ i : Fin d', b i • v' i.castSucc) + (r.val : ℤ) • v' (Fin.last d') := by
      rw [hxeq, hf_eval]
    have hb_le : ∀ i : Fin d', |b i| ≤ ((5 * L' i.castSucc : ℕ) : ℤ) := by
      intro i
      have hxi : x i = (b i : ℝ) - ((r.val : ℤ) : ℝ) * ((m' i.castSucc : ℝ) / (md : ℝ)) := by
        have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin d') => z i) hxeq
        simp only [WithLp.ofLp_add, WithLp.ofLp_sum, Pi.add_apply, Finset.sum_apply, PiLp.smul_apply,
          smul_eq_mul, he_apply, q, WithLp.ofLp_toLp] at h1
        rw [Finset.sum_eq_single i (fun j _ hji => by simp [Ne.symm hji]) (fun h => False.elim (h (Finset.mem_univ i)))] at h1
        simp only [↓reduceIte, mul_one] at h1
        linarith
      have hlt : |x i| < 3 * (L' i.castSucc : ℝ) := hxB i
      have hr_le : ((r.val : ℤ) : ℝ) ≤ (md : ℝ) := by
        have : r.val < md := r.isLt
        exact_mod_cast le_of_lt this
      have hr_nn : (0 : ℝ) ≤ ((r.val : ℤ) : ℝ) := by positivity
      have hm_le : |(m' i.castSucc : ℝ)| ≤ 2 * (L' i.castSucc : ℝ) := by
        have h1 : ((m' i.castSucc).natAbs : ℝ) ≤ 2 * (L' i.castSucc : ℝ) := by
          exact_mod_cast hm'_le i.castSucc
        simpa [Int.cast_abs] using h1
      have hterm : |((r.val : ℤ) : ℝ) * ((m' i.castSucc : ℝ) / (md : ℝ))| ≤ 2 * (L' i.castSucc : ℝ) := by
        rw [abs_mul, abs_div, abs_of_nonneg hr_nn, abs_of_pos hmd_posR]
        have hdiv_le : ((r.val : ℤ) : ℝ) / (md : ℝ) ≤ 1 := (div_le_one hmd_posR).mpr hr_le
        have hrew : ((r.val : ℤ) : ℝ) * (|(m' i.castSucc : ℝ)| / (md : ℝ)) =
            (((r.val : ℤ) : ℝ) / (md : ℝ)) * |(m' i.castSucc : ℝ)| := by ring
        rw [hrew]
        nlinarith [abs_nonneg (m' i.castSucc : ℝ)]
      have hbiR : |(b i : ℝ)| < 5 * (L' i.castSucc : ℝ) := by
        have htri : |(b i : ℝ)| ≤ |x i| + |((r.val : ℤ) : ℝ) * ((m' i.castSucc : ℝ) / (md : ℝ))| := by
          have : (b i : ℝ) = x i + ((r.val : ℤ) : ℝ) * ((m' i.castSucc : ℝ) / (md : ℝ)) := by linarith
          rw [this]; exact abs_add_le _ _
        linarith
      have hbiR' : ((|b i| : ℤ) : ℝ) < ((5 * L' i.castSucc : ℕ) : ℝ) := by
        simpa [Int.cast_abs, Nat.cast_mul] using hbiR
      have hbiZ : |b i| < ((5 * L' i.castSucc : ℕ) : ℤ) := by exact_mod_cast hbiR'
      omega
    have hr_le5 : (r.val : ℤ) ≤ ((5 * L' (Fin.last d') : ℕ) : ℤ) := by
      have h1 : r.val < md := r.isLt
      have h2 : md ≤ 2 * L' (Fin.last d') := by have := hm'_le (Fin.last d'); omega
      omega
    let c' : Fin (d' + 1) → ℤ := Fin.lastCases (r.val : ℤ) b
    let c : Fin (d' + 1) → ℤ := fun j => c' (σ.symm j)
    refine Finset.mem_image.mpr ⟨c, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_Icc]
      have hbd : |c' (σ.symm j)| ≤ ((5 * L' (σ.symm j) : ℕ) : ℤ) := by
        refine Fin.lastCases ?_ ?_ (σ.symm j)
        · simp only [c', Fin.lastCases_last, abs_of_nonneg (Int.natCast_nonneg r.val)]
          exact hr_le5
        · intro i
          simp only [c', Fin.lastCases_castSucc]
          exact hb_le i
      have hL_eq : L' (σ.symm j) = L j := by simp [L']
      rw [hL_eq] at hbd
      dsimp only [c]
      rw [abs_le] at hbd
      exact hbd
    · rw [hfx]
      have h1 : ∑ j : Fin (d' + 1), c j • v j = ∑ j : Fin (d' + 1), c' j • v' j := by
        rw [← Equiv.sum_comp σ (fun j => c j • v j)]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [c, v']
      rw [h1, Fin.sum_univ_castSucc]
      simp [c']
  -- Define M₁ and w₁ of rank d'
  let M₁ : Fin d' → ℤ := fun i => 2 * (Nat.ceil (D * (N i : ℝ)) : ℤ) + 1
  let w₁ : Fin d' → G := fun i => f (w i)
  refine ⟨M₁, w₁, fun i => by dsimp only [M₁]; omega, ?_, ?_⟩
  · -- Containment: gapSet 0 M v ⊆ gapSet 0 M₁ w₁
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨n, hnBox, rfl⟩
    rw [zero_add]
    have hn' : ∀ j, (n j).natAbs ≤ L j := hn_le n (Fintype.mem_piFinset.mp hnBox)
    set n' : Fin (d' + 1) → ℤ := fun j => n (σ j)
    have hn'_le : ∀ j, (n' j).natAbs ≤ L' j := fun j => hn' (σ j)
    set x : EuclideanSpace ℝ (Fin d') :=
      (∑ i : Fin d', (n' i.castSucc : ℝ) • e_std i) + (n' (Fin.last d') : ℝ) • q
    have hxΓ : x ∈ Γ := by
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => ?_) ?_
      · rw [Int.cast_smul_eq_zsmul ℝ]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
      · rw [Int.cast_smul_eq_zsmul ℝ]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl))
    have hxB : x ∈ B := by
      intro i
      have hxi : x i = (n' i.castSucc : ℝ) - (n' (Fin.last d') : ℝ) * ((m' i.castSucc : ℝ) / (md : ℝ)) := by
        dsimp only [x, q]
        simp only [WithLp.ofLp_add, WithLp.ofLp_sum, Pi.add_apply, Finset.sum_apply, PiLp.smul_apply,
          smul_eq_mul, he_apply, WithLp.ofLp_toLp]
        rw [Finset.sum_eq_single i (fun j _ hji => by simp [Ne.symm hji]) (fun h => False.elim (h (Finset.mem_univ i)))]
        simp; ring
      rw [hxi]
      have h1 : |(n' i.castSucc : ℝ)| ≤ (L' i.castSucc : ℝ) := by
        have hle : ((n' i.castSucc).natAbs : ℝ) ≤ (L' i.castSucc : ℝ) := by exact_mod_cast hn'_le i.castSucc
        simpa [Int.cast_abs] using hle
      have h2 : |(n' (Fin.last d') : ℝ)| ≤ (L' (Fin.last d') : ℝ) := by
        have hle : ((n' (Fin.last d')).natAbs : ℝ) ≤ (L' (Fin.last d') : ℝ) := by exact_mod_cast hn'_le (Fin.last d')
        simpa [Int.cast_abs] using hle
      have hLlast_pos : (0 : ℝ) < (L' (Fin.last d') : ℝ) := by
        exact_mod_cast (show 0 < L' (Fin.last d') by have := hL'1 (Fin.last d'); omega)
      have hLi_pos : (0 : ℝ) < (L' i.castSucc : ℝ) := by
        exact_mod_cast (show 0 < L' i.castSucc by have := hL'1 i.castSucc; omega)
      have hrat := hm'_ratio i
      have habs_m : |(m' i.castSucc : ℝ)| / (md : ℝ) ≤ (L' i.castSucc : ℝ) / (L' (Fin.last d') : ℝ) := by
        have hmd_abs : ((m' (Fin.last d')).natAbs : ℝ) = (md : ℝ) := by
          have : (m' (Fin.last d')).natAbs = md := by omega
          exact_mod_cast this
        rw [hmd_abs] at hrat
        have hm_abs : |(m' i.castSucc : ℝ)| = ((m' i.castSucc).natAbs : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
        rw [hm_abs, div_le_div_iff₀ hmd_posR hLlast_pos]
        rw [div_le_div_iff₀ hLi_pos hLlast_pos] at hrat
        linarith
      calc |(n' i.castSucc : ℝ) - (n' (Fin.last d') : ℝ) * ((m' i.castSucc : ℝ) / (md : ℝ))|
          ≤ |(n' i.castSucc : ℝ)| + |(n' (Fin.last d') : ℝ) * ((m' i.castSucc : ℝ) / (md : ℝ))| :=
            abs_sub _ _
        _ = |(n' i.castSucc : ℝ)| + |(n' (Fin.last d') : ℝ)| * (|(m' i.castSucc : ℝ)| / (md : ℝ)) := by
            rw [abs_mul, abs_div, abs_of_pos hmd_posR]
        _ ≤ (L' i.castSucc : ℝ) + (L' (Fin.last d') : ℝ) *
              ((L' i.castSucc : ℝ) / (L' (Fin.last d') : ℝ)) := by
            refine add_le_add h1 (mul_le_mul h2 habs_m (by positivity) (by positivity))
        _ = 2 * (L' i.castSucc : ℝ) := by
            rw [mul_div_cancel₀ _ hLlast_pos.ne']; ring
        _ < Rbox i := by dsimp only [Rbox]; linarith
    rcases hbox_out ⟨hxB, hxΓ⟩ with ⟨c, hc_bd, hx_eq⟩
    have hc_mem : c ∈ openSymBox M₁ := by
      rw [openSymBox, Fintype.mem_piFinset]
      intro i
      rw [mem_openSymCoord_iff]
      have hbd := hc_bd i
      have hceil : D * (N i : ℝ) ≤ (Nat.ceil (D * (N i : ℝ)) : ℝ) := Nat.le_ceil _
      have h1 : -((Nat.ceil (D * (N i : ℝ)) : ℤ) : ℝ) < (c i : ℝ) := by push_cast; linarith
      have h2 : (c i : ℝ) < ((Nat.ceil (D * (N i : ℝ)) : ℤ) : ℝ) := by push_cast; linarith
      have h1Z : -(Nat.ceil (D * (N i : ℝ)) : ℤ) < c i := by exact_mod_cast h1
      have h2Z : c i < (Nat.ceil (D * (N i : ℝ)) : ℤ) := by exact_mod_cast h2
      dsimp only [M₁]; omega
    refine Finset.mem_image.mpr ⟨c, hc_mem, ?_⟩
    rw [zero_add]
    have hfx : f x = ∑ j : Fin (d' + 1), n j • v j := by
      rw [hf_eval]
      dsimp only [evalVec, n', v']
      have hsplit : (∑ i : Fin d', n (σ i.castSucc) • v (σ i.castSucc)) +
          n (σ (Fin.last d')) • v (σ (Fin.last d')) =
          ∑ j : Fin (d' + 1), n (σ j) • v (σ j) := (Fin.sum_univ_castSucc (fun j => n (σ j) • v (σ j))).symm
      rw [hsplit, Equiv.sum_comp σ (fun j => n j • v j)]
    rw [← hfx, hx_eq, hf_sum c w hwΓ]
  · -- Image cardinality bound via translate covering
    let A1 : Fin d' → ℕ := fun i => Nat.ceil (D * (N i : ℝ))
    let B1 : Fin d' → ℕ := fun i => N i - 1
    let t1 : Fin d' → ℕ := fun _ => Nat.ceil (5 * D)
    have ht1 : ∀ i : Fin d', 2 * A1 i + 1 ≤ t1 i * (2 * B1 i + 1) := by
      intro i
      have hNi1 : 1 ≤ N i := hN1 i
      have hNiR : (1 : ℝ) ≤ (N i : ℝ) := by exact_mod_cast hNi1
      have hceil_lt : (A1 i : ℝ) < D * (N i : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hW_eq : ((2 * B1 i + 1 : ℕ) : ℝ) = 2 * (N i : ℝ) - 1 := by
        have : 2 * B1 i + 1 = 2 * N i - 1 := by dsimp only [B1]; omega
        rw [this, Nat.cast_sub (by omega), Nat.cast_mul]; push_cast; ring
      have ht1_ge : 5 * D ≤ (t1 i : ℝ) := Nat.le_ceil _
      have hR : ((2 * A1 i + 1 : ℕ) : ℝ) ≤ ((t1 i * (2 * B1 i + 1) : ℕ) : ℝ) := by
        rw [Nat.cast_mul, hW_eq]
        have h5 : ((2 * A1 i + 1 : ℕ) : ℝ) ≤ 5 * D * (2 * (N i : ℝ) - 1) := by
          push_cast; nlinarith
        nlinarith
      exact_mod_cast hR
    have hgapM1_eq : gapSet 0 M₁ w₁ =
        (Fintype.piFinset (fun i => Finset.Icc (-(A1 i : ℤ)) (A1 i : ℤ))).image
          (fun n : Fin d' → ℤ => ∑ i : Fin d', n i • w₁ i) := by
      unfold gapSet
      have hbox_eq : openSymBox M₁ = Fintype.piFinset (fun i => Finset.Icc (-(A1 i : ℤ)) (A1 i : ℤ)) := by
        unfold openSymBox
        refine congrArg Fintype.piFinset (funext fun i => ?_)
        have h1 : 1 ≤ M₁ i := by dsimp only [M₁]; omega
        rw [openSymCoord_eq_Icc h1]
        have hdiv : (M₁ i - 1) / 2 = (A1 i : ℤ) := by dsimp only [M₁, A1]; omega
        rw [hdiv]
      rw [hbox_eq]
      simp only [zero_add]
    have hstep1 : (gapSet 0 M₁ w₁).card ≤ (∏ i : Fin d', t1 i) *
        ((Fintype.piFinset (fun i => Finset.Icc (-(B1 i : ℤ)) (B1 i : ℤ))).image
          (fun n : Fin d' → ℤ => ∑ i : Fin d', n i • w₁ i)).card := by
      rw [hgapM1_eq]
      exact card_symBox_image_le w₁ A1 B1 t1 ht1
    -- Small box image under w₁ lies in f(B ∩ Γ) ⊆ box5 image under v
    have hsmall_sub :
        (Fintype.piFinset (fun i => Finset.Icc (-(B1 i : ℤ)) (B1 i : ℤ))).image
          (fun n : Fin d' → ℤ => ∑ i : Fin d', n i • w₁ i) ⊆
        box5.image (fun n : Fin (d' + 1) → ℤ => ∑ j : Fin (d' + 1), n j • v j) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨n, hn, rfl⟩
      have hmem_BΓ : (∑ i : Fin d', (n i : ℝ) • w i) ∈ B ∩ (Γ : Set (EuclideanSpace ℝ (Fin d'))) := by
        apply hbox_in
        refine ⟨n, ?_, rfl⟩
        intro i
        have hni := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hn) i)
        have hN := hN1 i
        dsimp only [B1] at hni
        constructor
        · have h1 : -((N i : ℤ)) < n i := by omega
          have h1R : ((-((N i : ℤ)) : ℤ) : ℝ) < (n i : ℝ) := by exact_mod_cast h1
          simpa using h1R
        · have h2 : n i < (N i : ℤ) := by omega
          have h2R : (n i : ℝ) < ((N i : ℤ) : ℝ) := by exact_mod_cast h2
          simpa using h2R
      have hfy : f (∑ i : Fin d', (n i : ℝ) • w i) = ∑ i : Fin d', n i • w₁ i := hf_sum n w hwΓ
      rw [← hfy]
      exact hf_BΓ_sub _ hmem_BΓ
    -- Bound box5 image by 5^(d'+1) * |gapSet 0 M v|
    have hbox5_le :
        (box5.image (fun n : Fin (d' + 1) → ℤ => ∑ j : Fin (d' + 1), n j • v j)).card ≤
        5 ^ (d' + 1) * (gapSet 0 M v).card := by
      have hgapM_eq : gapSet 0 M v =
          (Fintype.piFinset (fun j => Finset.Icc (-(L j : ℤ)) (L j : ℤ))).image
            (fun n : Fin (d' + 1) → ℤ => ∑ j : Fin (d' + 1), n j • v j) := by
        unfold gapSet
        have hbox_eq : openSymBox M = Fintype.piFinset (fun j => Finset.Icc (-(L j : ℤ)) (L j : ℤ)) := by
          unfold openSymBox
          refine congrArg Fintype.piFinset (funext fun j => ?_)
          rw [openSymCoord_eq_Icc (hM j)]
          have hdiv : ((M j - 1) / 2) = (L j : ℤ) := by have := hM j; dsimp only [L]; omega
          rw [hdiv]
        rw [hbox_eq]
        simp only [zero_add]
      rw [hgapM_eq]
      have h := card_symBox_image_le v (fun j => 5 * L j) L (fun _ => 5) (fun j => by omega)
      simpa [box5] using h
    have hnat_bound : (gapSet 0 M₁ w₁).card ≤ (Nat.ceil (5 * D)) ^ d' * (5 ^ (d' + 1) * (gapSet 0 M v).card) := by
      have h1 : (∏ i : Fin d', t1 i) = (Nat.ceil (5 * D)) ^ d' := by simp [t1]
      rw [h1] at hstep1
      exact hstep1.trans (Nat.mul_le_mul_left _ ((Finset.card_le_card hsmall_sub).trans hbox5_le))
    have hnat_R : ((gapSet 0 M₁ w₁).card : ℝ) ≤
        ((Nat.ceil (5 * D) : ℝ) ^ d') * ((5 : ℝ) ^ (d' + 1) * ((gapSet 0 M v).card : ℝ)) := by
      exact_mod_cast hnat_bound
    have hceil6 : (Nat.ceil (5 * D) : ℝ) ≤ 6 * D := by
      have hlt : (Nat.ceil (5 * D) : ℝ) < 5 * D + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have h5pow : (5 : ℝ) ^ (d' + 1) ≤ (25 : ℝ) ^ d' := by
      rw [pow_succ, show (25 : ℝ) = 5 * 5 by norm_num, mul_pow]
      have h5d : (5 : ℝ) ≤ (5 : ℝ) ^ d' := by
        simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) hd')
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 5) d']
    have hstep_r : (5 : ℝ) ^ (d' + 1) * ((gapSet 0 M v).card : ℝ) ≤
        (25 : ℝ) ^ d' * ((gapSet 0 M v).card : ℝ) :=
      mul_le_mul_of_nonneg_right h5pow (Nat.cast_nonneg _)
    have h6D_nn : (0 : ℝ) ≤ (6 * D) ^ d' := pow_nonneg (mul_nonneg (by norm_num) (by linarith)) d'
    have h5gap_nn : (0 : ℝ) ≤ (5 : ℝ) ^ (d' + 1) * ((gapSet 0 M v).card : ℝ) :=
      mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _)
    have hceil_pow : (Nat.ceil (5 * D) : ℝ) ^ d' ≤ (6 * D) ^ d' :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hceil6 d'
    calc ((gapSet 0 M₁ w₁).card : ℝ)
        ≤ (Nat.ceil (5 * D) : ℝ) ^ d' * ((5 : ℝ) ^ (d' + 1) * ((gapSet 0 M v).card : ℝ)) := hnat_R
      _ ≤ (6 * D) ^ d' * ((25 : ℝ) ^ d' * ((gapSet 0 M v).card : ℝ)) :=
          mul_le_mul hceil_pow hstep_r h5gap_nn h6D_nn
      _ = (150 * D) ^ d' * ((gapSet 0 M v).card : ℝ) := by
          rw [← mul_assoc, ← mul_pow]; congr 2; ring

/-- Symmetric proper covering with strict factor (d+1)^(C₁ d^3) > 1 (used to prove Lemma 6.3). -/
private lemma prove_sym_proper_strict
    (hDJT_ex : ∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ), 1 ≤ d →
      ∀ (B : Set (EuclideanSpace ℝ (Fin d))),
        B.Nonempty → Bornology.IsBounded B → IsOpen B → Convex ℝ B → (∀ x ∈ B, -x ∈ B) →
      ∀ (Γ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Γ] [IsZLattice ℝ Γ],
        ∃ (w : Fin d → EuclideanSpace ℝ (Fin d)) (N : Fin d → ℕ),
          (∀ j, w j ∈ Γ) ∧
          LinearIndependent ℝ w ∧
          (∀ j, 1 ≤ N j) ∧
          openBoxImg (fun j => (N j : ℝ)) w ⊆ B ∩ (Γ : Set (EuclideanSpace ℝ (Fin d))) ∧
          B ∩ (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆
            openBoxImg (fun j => (d : ℝ) ^ (C * (d : ℝ)) * (N j : ℝ)) w) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (d : ℕ), 1 ≤ d →
      ∀ (M : Fin d → ℤ) (v : Fin d → G),
        (∀ j, 1 ≤ M j) →
        (∀ g : G, g ≠ 0 → ∀ k : ℕ, 0 < k →
          (k : ℝ) < ((d + 1 : ℕ) : ℝ) ^ (C₁ * (d : ℝ) ^ 3) * ((gapSet 0 M v).card : ℝ) → k • g ≠ 0) →
        ∃ (r : ℕ) (M' : Fin r → ℤ) (w : Fin r → G),
          r ≤ d ∧
          (∀ i, 1 ≤ M' i) ∧
          isProperGAP M' w ∧
          gapSet 0 M v ⊆ gapSet 0 M' w ∧
          ((gapSet 0 M' w).card : ℝ) ≤
            ((d + 1 : ℕ) : ℝ) ^ (C₁ * (d : ℝ) ^ 3) * ((gapSet 0 M v).card : ℝ) := by
  rcases hDJT_ex with ⟨C_J, hCJ_pos, hDJT⟩
  set C₁ : ℝ := C_J + 5
  have hC1_pos : 0 < C₁ := by linarith
  refine ⟨C₁, hC1_pos, ?_⟩
  intro G _ _ d
  induction d with
  | zero => intro h; omega
  | succ d' ih =>
    intro _ M v hMpos hord
    -- Strictly > 1 factor for d = d' + 1
    have hfac_gt1 : (1 : ℝ) < ((d' + 1 + 1 : ℕ) : ℝ) ^ (C₁ * ((d' + 1 : ℕ) : ℝ) ^ 3) := by
      have hbase : (1 : ℝ) < ((d' + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < d' + 1 + 1 by omega)
      have hexp : (0 : ℝ) < C₁ * ((d' + 1 : ℕ) : ℝ) ^ 3 := by positivity
      exact Real.one_lt_rpow hbase hexp
    have hgap_pos : 1 ≤ (gapSet 0 M v).card := by
      refine Finset.card_pos.mpr ⟨0, Finset.mem_image.mpr ⟨0, ?_, by simp⟩⟩
      rw [openSymBox, Fintype.mem_piFinset]
      intro j; rw [mem_openSymCoord_iff]; have := hMpos j; simp; omega
    have hord_le : ∀ g : G, g ≠ 0 → ∀ k : ℕ, 0 < k → k ≤ (gapSet 0 M v).card → k • g ≠ 0 := by
      intro g hg k hk hkle
      have hkR : (k : ℝ) ≤ ((gapSet 0 M v).card : ℝ) := by exact_mod_cast hkle
      have hposR : (0 : ℝ) < ((gapSet 0 M v).card : ℝ) := by exact_mod_cast (show 0 < (gapSet 0 M v).card by omega)
      have hlt : (k : ℝ) < ((d' + 1 + 1 : ℕ) : ℝ) ^ (C₁ * ((d' + 1 : ℕ) : ℝ) ^ 3) * ((gapSet 0 M v).card : ℝ) := by
        nlinarith
      exact hord g hg k hk hlt
    by_cases hprop : isProperGAP M v
    · refine ⟨d' + 1, M, v, le_refl _, hMpos, hprop, Finset.Subset.refl _, ?_⟩
      nlinarith [Nat.cast_nonneg (α := ℝ) (gapSet 0 M v).card]
    · cases d' with
      | zero =>
        -- d = 1
        by_cases hv0 : v 0 = 0
        · refine ⟨1, fun _ => 1, fun _ => 0, le_refl _, fun _ => le_refl _, ?_, ?_, ?_⟩
          · intro m1 hm1 m2 hm2 _
            ext j; fin_cases j
            have h1 := mem_openSymCoord_iff.mp ((Fintype.mem_piFinset.mp hm1) 0)
            have h2 := mem_openSymCoord_iff.mp ((Fintype.mem_piFinset.mp hm2) 0)
            dsimp only at h1 h2
            change m1 0 = m2 0; omega
          · intro y hy
            rcases Finset.mem_image.mp hy with ⟨m, _, rfl⟩
            have hy0 : (0 : G) + ∑ j : Fin 1, m j • v j = 0 := by simp [hv0]
            rw [hy0]
            refine Finset.mem_image.mpr ⟨fun _ => 0, ?_, by simp⟩
            rw [openSymBox, Fintype.mem_piFinset]
            intro j; fin_cases j; rw [mem_openSymCoord_iff]; omega
          · have hcard1 : (gapSet (0 : G) (fun _ : Fin 1 => (1 : ℤ)) (fun _ => 0)).card ≤ 1 := by
              have hbox1 : (openSymBox (fun _ : Fin 1 => (1 : ℤ))).card = 1 := by
                simp [openSymBox, Fintype.card_piFinset, openSymCoord_card (by omega : (1 : ℤ) ≤ 1)]
              exact Finset.card_image_le.trans (le_of_eq hbox1)
            have hle1 : ((gapSet (0 : G) (fun _ : Fin 1 => (1 : ℤ)) (fun _ => 0)).card : ℝ) ≤
                ((gapSet 0 M v).card : ℝ) := by exact_mod_cast le_trans hcard1 hgap_pos
            nlinarith
        · -- v 0 ≠ 0 contradicts hprop via coord_span_le_gapSet_card!
          exfalso
          apply hprop
          intro m1 hm1 m2 hm2 heq
          ext j; fin_cases j
          have hspan := coord_span_le_gapSet_card M hMpos v hord_le 0 hv0
          have h1 := (openSymCoord_eq_Icc (hMpos 0) ▸ (Fintype.mem_piFinset.mp hm1) 0)
          have h2 := (openSymCoord_eq_Icc (hMpos 0) ▸ (Fintype.mem_piFinset.mp hm2) 0)
          rw [Finset.mem_Icc] at h1 h2
          have heq0 : m1 0 • v 0 = m2 0 • v 0 := by simpa [Fin.sum_univ_one] using heq
          change m1 0 = m2 0
          by_contra hne
          set k : ℕ := (m1 0 - m2 0).natAbs
          have hk_pos : 0 < k := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
          have hk_le : k ≤ (gapSet 0 M v).card := by
            have hM0 := hMpos 0
            dsimp only [k]; omega
          have hkv : k • v 0 = 0 := by
            have hsub : (m1 0 - m2 0) • v 0 = 0 := by rw [sub_zsmul, add_neg_eq_zero]; exact heq0
            rcases Int.natAbs_eq (m1 0 - m2 0) with hpos | hneg
            · have : (k : ℤ) • v 0 = 0 := by rwa [← hpos]
              rwa [natCast_zsmul] at this
            · have : (-(k : ℤ)) • v 0 = 0 := by rwa [← hneg]
              rw [neg_zsmul, neg_eq_zero, natCast_zsmul] at this
              exact this
          exact hord_le (v 0) hv0 k hk_pos hk_le hkv
      | succ d'' =>
        let d1 : ℕ := d'' + 1
        have hd1 : 1 ≤ d1 := by dsimp only [d1]; omega
        -- Check if some coordinate is degenerate (M j ≤ 2 or v j = 0)
        by_cases hdeg : ∃ j0 : Fin (d1 + 1), M j0 ≤ 2 ∨ v j0 = 0
        · rcases hdeg with ⟨j0, hj0⟩
          let M_sub : Fin d1 → ℤ := fun i => M (j0.succAbove i)
          let v_sub : Fin d1 → G := fun i => v (j0.succAbove i)
          have hMsub : ∀ i, 1 ≤ M_sub i := fun i => hMpos (j0.succAbove i)
          have hgap_eq : gapSet 0 M v = gapSet 0 M_sub v_sub := by
            ext y
            simp only [gapSet, Finset.mem_image, zero_add]
            constructor
            · rintro ⟨m, hm, rfl⟩
              have hm' := Fintype.mem_piFinset.mp hm
              refine ⟨fun i => m (j0.succAbove i), ?_, ?_⟩
              · rw [openSymBox, Fintype.mem_piFinset]
                intro i; exact hm' (j0.succAbove i)
              · have hzero : m j0 • v j0 = 0 := by
                  rcases hj0 with hMle2 | hv0
                  · have hmem := mem_openSymCoord_iff.mp (hm' j0)
                    have : m j0 = 0 := by omega
                    simp [this]
                  · simp [hv0]
                rw [Fin.sum_univ_succAbove (fun j => m j • v j) j0, hzero, zero_add]
            · rintro ⟨m', hm', rfl⟩
              have hm'' := Fintype.mem_piFinset.mp hm'
              let m : Fin (d1 + 1) → ℤ := j0.insertNth 0 m'
              refine ⟨m, ?_, ?_⟩
              · rw [openSymBox, Fintype.mem_piFinset]
                intro j
                by_cases hj : j = j0
                · subst hj
                  simp only [m, Fin.insertNth_apply_same, mem_openSymCoord_iff]
                  have := hMpos j; omega
                · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
                  simp only [m, Fin.insertNth_apply_succAbove]
                  exact hm'' i
              · rw [Fin.sum_univ_succAbove (fun j => m j • v j) j0]
                simp [m, v_sub]
          have hfac_mono : ((d1 + 1 : ℕ) : ℝ) ^ (C₁ * (d1 : ℝ) ^ 3) ≤
              ((d1 + 1 + 1 : ℕ) : ℝ) ^ (C₁ * ((d1 + 1 : ℕ) : ℝ) ^ 3) := by
            have hbase : ((d1 + 1 : ℕ) : ℝ) ≤ ((d1 + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (show d1 + 1 ≤ d1 + 2 by omega)
            have hexp : C₁ * (d1 : ℝ) ^ 3 ≤ C₁ * ((d1 + 1 : ℕ) : ℝ) ^ 3 := by
              have h1 : (d1 : ℝ) ≤ ((d1 + 1 : ℕ) : ℝ) := by exact_mod_cast (show d1 ≤ d1 + 1 by omega)
              have h3 : (d1 : ℝ) ^ 3 ≤ ((d1 + 1 : ℕ) : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
              nlinarith
            calc ((d1 + 1 : ℕ) : ℝ) ^ (C₁ * (d1 : ℝ) ^ 3)
                ≤ ((d1 + 1 + 1 : ℕ) : ℝ) ^ (C₁ * (d1 : ℝ) ^ 3) :=
                  Real.rpow_le_rpow (by positivity) hbase (by positivity)
              _ ≤ ((d1 + 1 + 1 : ℕ) : ℝ) ^ (C₁ * ((d1 + 1 : ℕ) : ℝ) ^ 3) :=
                  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ d1 + 2 by omega)) hexp
          have hord_sub : ∀ g : G, g ≠ 0 → ∀ k : ℕ, 0 < k →
              (k : ℝ) < ((d1 + 1 : ℕ) : ℝ) ^ (C₁ * (d1 : ℝ) ^ 3) * ((gapSet 0 M_sub v_sub).card : ℝ) →
              k • g ≠ 0 := by
            intro g hg k hk hklt
            rw [← hgap_eq] at hklt
            have hle := mul_le_mul_of_nonneg_right hfac_mono (Nat.cast_nonneg (α := ℝ) (gapSet 0 M v).card)
            exact hord g hg k hk (lt_of_lt_of_le hklt hle)
          rcases ih hd1 M_sub v_sub hMsub hord_sub with ⟨r, M', w', hr_le, hM'pos, hproper, hsub, hcard⟩
          refine ⟨r, M', w', le_trans hr_le (by omega), hM'pos, hproper, hgap_eq ▸ hsub, ?_⟩
          rw [← hgap_eq] at hcard
          exact hcard.trans (mul_le_mul_of_nonneg_right hfac_mono (Nat.cast_nonneg _))
        · -- Non-degenerate: ∀ j, 3 ≤ M j and v j ≠ 0
          push_neg at hdeg
          have hM3 : ∀ j, 3 ≤ M j := fun j => by have := (hdeg j).1; omega
          have hv_nz : ∀ j, v j ≠ 0 := fun j => (hdeg j).2
          rcases proper_rank_drop hCJ_pos hDJT hd1 M hM3 v hv_nz hprop hord_le with
            ⟨M₁, w₁, hM1pos, hsub1, hcard1⟩
          -- Exponential step bound: (d1+1)^(C₁ d1^3) * (150 * d1^(C_J d1))^d1 ≤ (d1+2)^(C₁ (d1+1)^3)
          have hstep_pow : ((d1 + 1 : ℕ) : ℝ) ^ (C₁ * (d1 : ℝ) ^ 3) *
              (150 * ((d1 : ℝ) ^ (C_J * (d1 : ℝ)))) ^ d1 ≤
              ((d1 + 1 + 1 : ℕ) : ℝ) ^ (C₁ * ((d1 + 1 : ℕ) : ℝ) ^ 3) := by
            set x : ℝ := ((d1 + 1 + 1 : ℕ) : ℝ)
            have hx3 : (3 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast (show 3 ≤ d1 + 1 + 1 by omega)
            have hx_pos : 0 < x := by linarith
            have hd1_pos : (0 : ℝ) < (d1 : ℝ) := by exact_mod_cast (show 0 < d1 by omega)
            have hd1_le : (d1 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast (show d1 ≤ d1 + 2 by omega)
            have hd1p1_le : ((d1 + 1 : ℕ) : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast (show d1 + 1 ≤ d1 + 2 by omega)
            have h150 : (150 : ℝ) ≤ x ^ (5 : ℝ) := by
              rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              have h35 : (3 : ℝ) ^ 5 ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) hx3 5
              norm_num at h35; linarith
            have hDle : (d1 : ℝ) ^ (C_J * (d1 : ℝ)) ≤ x ^ (C_J * x) := by
              calc (d1 : ℝ) ^ (C_J * (d1 : ℝ))
                  ≤ x ^ (C_J * (d1 : ℝ)) := Real.rpow_le_rpow hd1_pos.le hd1_le (by positivity)
                _ ≤ x ^ (C_J * x) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
            have h150D : 150 * (d1 : ℝ) ^ (C_J * (d1 : ℝ)) ≤ x ^ (C₁ * x) := by
              calc 150 * (d1 : ℝ) ^ (C_J * (d1 : ℝ))
                  ≤ x ^ (5 : ℝ) * x ^ (C_J * x) := mul_le_mul h150 hDle (by positivity) (by positivity)
                _ = x ^ (5 + C_J * x) := (Real.rpow_add hx_pos _ _).symm
                _ ≤ x ^ (C₁ * x) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp only [C₁]; nlinarith)
            have h150D_pow : (150 * (d1 : ℝ) ^ (C_J * (d1 : ℝ))) ^ d1 ≤ x ^ (C₁ * x * (d1 : ℝ)) := by
              calc (150 * (d1 : ℝ) ^ (C_J * (d1 : ℝ))) ^ d1
                  ≤ (x ^ (C₁ * x)) ^ d1 := pow_le_pow_left₀ (by positivity) h150D d1
                _ = x ^ (C₁ * x * (d1 : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
            have hih_pow : ((d1 + 1 : ℕ) : ℝ) ^ (C₁ * (d1 : ℝ) ^ 3) ≤ x ^ (C₁ * (d1 : ℝ) ^ 3) :=
              Real.rpow_le_rpow (by positivity) hd1p1_le (by positivity)
            have hexp_sum : C₁ * (d1 : ℝ) ^ 3 + C₁ * x * (d1 : ℝ) ≤ C₁ * ((d1 + 1 : ℕ) : ℝ) ^ 3 := by
              have hdx : x = (d1 : ℝ) + 2 := by dsimp only [x]; push_cast; ring
              have hdp1 : ((d1 + 1 : ℕ) : ℝ) = (d1 : ℝ) + 1 := by push_cast; ring
              rw [hdx, hdp1]
              have hd1R : (1 : ℝ) ≤ (d1 : ℝ) := by exact_mod_cast hd1
              have hpoly : (d1 : ℝ) ^ 3 + ((d1 : ℝ) + 2) * (d1 : ℝ) ≤ ((d1 : ℝ) + 1) ^ 3 := by nlinarith
              nlinarith
            calc ((d1 + 1 : ℕ) : ℝ) ^ (C₁ * (d1 : ℝ) ^ 3) * (150 * (d1 : ℝ) ^ (C_J * (d1 : ℝ))) ^ d1
                ≤ x ^ (C₁ * (d1 : ℝ) ^ 3) * x ^ (C₁ * x * (d1 : ℝ)) :=
                  mul_le_mul hih_pow h150D_pow (by positivity) (by positivity)
              _ = x ^ (C₁ * (d1 : ℝ) ^ 3 + C₁ * x * (d1 : ℝ)) := (Real.rpow_add hx_pos _ _).symm
              _ ≤ x ^ (C₁ * ((d1 + 1 : ℕ) : ℝ) ^ 3) := Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_sum
          have hord1 : ∀ g : G, g ≠ 0 → ∀ k : ℕ, 0 < k →
              (k : ℝ) < ((d1 + 1 : ℕ) : ℝ) ^ (C₁ * (d1 : ℝ) ^ 3) * ((gapSet 0 M₁ w₁).card : ℝ) →
              k • g ≠ 0 := by
            intro g hg k hk hklt
            have hle : ((d1 + 1 : ℕ) : ℝ) ^ (C₁ * (d1 : ℝ) ^ 3) * ((gapSet 0 M₁ w₁).card : ℝ) ≤
                ((d1 + 1 + 1 : ℕ) : ℝ) ^ (C₁ * ((d1 + 1 : ℕ) : ℝ) ^ 3) * ((gapSet 0 M v).card : ℝ) := by
              calc ((d1 + 1 : ℕ) : ℝ) ^ (C₁ * (d1 : ℝ) ^ 3) * ((gapSet 0 M₁ w₁).card : ℝ)
                  ≤ ((d1 + 1 : ℕ) : ℝ) ^ (C₁ * (d1 : ℝ) ^ 3) *
                      ((150 * (d1 : ℝ) ^ (C_J * (d1 : ℝ))) ^ d1 * ((gapSet 0 M v).card : ℝ)) :=
                    mul_le_mul_of_nonneg_left hcard1 (by positivity)
                _ = (((d1 + 1 : ℕ) : ℝ) ^ (C₁ * (d1 : ℝ) ^ 3) * (150 * (d1 : ℝ) ^ (C_J * (d1 : ℝ))) ^ d1) *
                      ((gapSet 0 M v).card : ℝ) := by ring
                _ ≤ ((d1 + 1 + 1 : ℕ) : ℝ) ^ (C₁ * ((d1 + 1 : ℕ) : ℝ) ^ 3) * ((gapSet 0 M v).card : ℝ) :=
                    mul_le_mul_of_nonneg_right hstep_pow (Nat.cast_nonneg _)
            exact hord g hg k hk (lt_of_lt_of_le hklt hle)
          rcases ih hd1 M₁ w₁ hM1pos hord1 with ⟨r, M', w', hr_le, hM'pos, hproper, hsub2, hcard2⟩
          refine ⟨r, M', w', le_trans hr_le (by omega), hM'pos, hproper, Finset.Subset.trans hsub1 hsub2, ?_⟩
          calc ((gapSet 0 M' w').card : ℝ)
              ≤ ((d1 + 1 : ℕ) : ℝ) ^ (C₁ * (d1 : ℝ) ^ 3) * ((gapSet 0 M₁ w₁).card : ℝ) := hcard2
            _ ≤ ((d1 + 1 : ℕ) : ℝ) ^ (C₁ * (d1 : ℝ) ^ 3) *
                  ((150 * (d1 : ℝ) ^ (C_J * (d1 : ℝ))) ^ d1 * ((gapSet 0 M v).card : ℝ)) :=
                mul_le_mul_of_nonneg_left hcard1 (by positivity)
            _ = (((d1 + 1 : ℕ) : ℝ) ^ (C₁ * (d1 : ℝ) ^ 3) * (150 * (d1 : ℝ) ^ (C_J * (d1 : ℝ))) ^ d1) *
                  ((gapSet 0 M v).card : ℝ) := by ring
            _ ≤ ((d1 + 1 + 1 : ℕ) : ℝ) ^ (C₁ * ((d1 + 1 : ℕ) : ℝ) ^ 3) * ((gapSet 0 M v).card : ℝ) :=
                mul_le_mul_of_nonneg_right hstep_pow (Nat.cast_nonneg _)

/-- Discrete box [0, N] in ℕ^r for generalized arithmetic progressions a + [0, N] · v (Sec. 9, L1581-1583). -/
def natBox {r : ℕ} (N : Fin r → ℕ) : Finset (Fin r → ℕ) :=
  Fintype.piFinset (fun j => Finset.range (N j + 1))

/-- Generalized arithmetic progression a + [0, N] · v of rank r in an abelian group G. -/
def boxGAP {G : Type*} [AddCommGroup G] [DecidableEq G] {r : ℕ}
    (a : G) (N : Fin r → ℕ) (v : Fin r → G) : Finset G :=
  (natBox N).image (fun n => a + ∑ j : Fin r, (n j : ℤ) • v j)

/-- Properness of a + [0, N] · v: n ↦ ∑ n_j • v_j is injective on [0, N]. -/
def isProperBoxGAP {G : Type*} [AddCommGroup G] {r : ℕ}
    (N : Fin r → ℕ) (v : Fin r → G) : Prop :=
  Set.InjOn (fun n : Fin r → ℕ => ∑ j : Fin r, (n j : ℤ) • v j) (natBox N : Set (Fin r → ℕ))

private lemma boxGAP_card_of_proper {G : Type*} [AddCommGroup G] [DecidableEq G] {r : ℕ}
    (a : G) (N : Fin r → ℕ) (v : Fin r → G) (h : isProperBoxGAP N v) :
    (boxGAP a N v).card = (natBox N).card := by
  unfold boxGAP
  apply Finset.card_image_of_injOn
  intro n1 hn1 n2 hn2 heq
  exact h hn1 hn2 (add_left_cancel heq)

/-- Lemma 9.3 (Symmetric progressions lie inside symmetric proper progressions, as printed). -/
def claim_15 : Prop :=
  ∃ C₀ : ℝ,
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (d : ℕ), 1 ≤ d →
    ∀ (M : Fin d → ℤ) (v : Fin d → G),
      (∀ g : G, g ≠ 0 → ∀ k : ℕ, 0 < k →
        (k : ℝ) < (d : ℝ) ^ (C₀ * (d : ℝ) ^ 3) * ((gapSet 0 M v).card : ℝ) → k • g ≠ 0) →
      ∃ (r : ℕ) (M' : Fin r → ℤ) (w : Fin r → G),
        r ≤ d ∧
        isProperGAP M' w ∧
        gapSet 0 M v ⊆ gapSet 0 M' w ∧
        ((gapSet 0 M' w).card : ℝ) ≤ (d : ℝ) ^ (C₀ * (d : ℝ) ^ 3) * ((gapSet 0 M v).card : ℝ)

theorem refute_claim_15 : ¬ claim_15 := by
  rintro ⟨C₀, hC₀⟩
  let M : Fin 1 → ℤ := fun _ => 3
  let v : Fin 1 → ZMod 2 := fun _ => 1
  have hP_eq : gapSet (0 : ZMod 2) M v = Finset.univ := by
    unfold gapSet
    ext x
    simp only [Finset.mem_univ, iff_true]
    have hx : x = 0 ∨ x = 1 := by fin_cases x <;> [left; right] <;> rfl
    rcases hx with rfl | rfl
    · refine Finset.mem_image.mpr ⟨fun _ => 0, ?_, by simp⟩
      rw [openSymBox, Fintype.mem_piFinset]
      intro j; fin_cases j; rw [mem_openSymCoord_iff]; dsimp only [M]; omega
    · refine Finset.mem_image.mpr ⟨fun _ => 1, ?_, by simp [v]⟩
      rw [openSymBox, Fintype.mem_piFinset]
      intro j; fin_cases j; rw [mem_openSymCoord_iff]; dsimp only [M]; omega
  have hP_card : (gapSet (0 : ZMod 2) M v).card = 2 := by
    rw [hP_eq, Finset.card_univ, ZMod.card]
  have hord : ∀ g : ZMod 2, g ≠ 0 → ∀ k : ℕ, 0 < k →
      (k : ℝ) < ((1 : ℕ) : ℝ) ^ (C₀ * ((1 : ℕ) : ℝ) ^ 3) * ((gapSet (0 : ZMod 2) M v).card : ℝ) →
      k • g ≠ 0 := by
    intro g hg k hk hklt
    rw [hP_card] at hklt
    simp only [Nat.cast_one, one_pow, mul_one, Real.one_rpow, one_mul, Nat.cast_ofNat] at hklt
    have hk1 : k = 1 := by
      have : k < 2 := by exact_mod_cast hklt
      omega
    subst hk1
    simpa using hg
  rcases hC₀ (ZMod 2) 1 (le_refl 1) M v hord with ⟨r, M', w, _, hprop, hsub, _⟩
  have hbox_ge2 : 2 ≤ (openSymBox M').card := by
    have hle := Finset.card_le_card hsub
    rw [hP_card, gapSet_card_of_proper (0 : ZMod 2) M' w hprop] at hle
    exact hle
  have hex_nz : ∃ m ∈ openSymBox M', m ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hsub0 : openSymBox M' ⊆ {0} := fun m hm => Finset.mem_singleton.mpr (hall m hm)
    have hle1 : (openSymBox M').card ≤ 1 := (Finset.card_le_card hsub0).trans (by simp)
    omega
  rcases hex_nz with ⟨m, hm, hm_nz⟩
  have hneg_mem : -m ∈ openSymBox M' := by
    rw [openSymBox, Fintype.mem_piFinset] at hm ⊢
    intro j
    have hj := mem_openSymCoord_iff.mp (hm j)
    rw [mem_openSymCoord_iff]
    simp only [Pi.neg_apply]
    omega
  have hneg_ne : -m ≠ m := by
    intro heq
    apply hm_nz
    ext j
    have hj := congrFun heq j
    simp only [Pi.neg_apply] at hj
    simp only [Pi.zero_apply]
    omega
  have hsum_eq : ∑ j : Fin r, (-m) j • w j = ∑ j : Fin r, m j • w j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.neg_apply, neg_zsmul]
    exact (CharTwo.neg_eq _).trans rfl
  exact hneg_ne (hprop hneg_mem hm hsum_eq)

/-- Lemma 6.3 (Progressions lie inside proper progressions, with actual progression cardinality). -/
def claim_16 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (r : ℕ), 1 ≤ r →
    ∀ (a : G) (N : Fin r → ℕ) (v : Fin r → G),
      (∀ g : G, g ≠ 0 → ∀ k : ℕ, 0 < k →
        (k : ℝ) < (r : ℝ) ^ (C * (r : ℝ) ^ 3) * ((boxGAP a N v).card : ℝ) → k • g ≠ 0) →
      ∃ (r' : ℕ) (b : G) (N' : Fin r' → ℕ) (w : Fin r' → G),
        r' ≤ r ∧
        isProperBoxGAP N' w ∧
        boxGAP a N v ⊆ boxGAP b N' w ∧
        ((boxGAP b N' w).card : ℝ) ≤ (r : ℝ) ^ (C * (r : ℝ) ^ 3) * ((boxGAP a N v).card : ℝ)

theorem prove_claim_16 : claim_16 := by
  classical
  rcases prove_sym_proper_strict prove_claim_14 with ⟨C₁, hC1_pos, hsym⟩
  set C : ℝ := 2 * C₁ + 1
  have hC_pos : 0 < C := by linarith
  refine ⟨C, hC_pos, ?_⟩
  intro G _ _ r hr a N v hord
  by_cases hr1 : r = 1
  · -- Base case r = 1: handle directly for all abelian groups G (including Z/2Z)
    subst hr1
    have h1pow : ((1 : ℕ) : ℝ) ^ (C * ((1 : ℕ) : ℝ) ^ 3) = 1 := by simp
    by_cases hv0 : v 0 = 0
    · refine ⟨1, a, fun _ => 0, fun _ => 0, le_refl 1, ?_, ?_, ?_⟩
      · intro n1 hn1 n2 hn2 _
        ext j; fin_cases j
        have h1 := Finset.mem_range.mp ((Fintype.mem_piFinset.mp hn1) 0)
        have h2 := Finset.mem_range.mp ((Fintype.mem_piFinset.mp hn2) 0)
        dsimp only at h1 h2
        change n1 0 = n2 0; omega
      · intro y hy
        rcases Finset.mem_image.mp hy with ⟨n, _, rfl⟩
        have hsum : ∑ j : Fin 1, (n j : ℤ) • v j = 0 := by simp [hv0]
        rw [hsum, add_zero]
        refine Finset.mem_image.mpr ⟨fun _ => 0, ?_, by simp⟩
        rw [natBox, Fintype.mem_piFinset]; intro j; fin_cases j; simp
      · have hcardQ : (boxGAP a (fun _ : Fin 1 => (0 : ℕ)) (fun _ => 0)).card = 1 := by
          have h1 : boxGAP a (fun _ : Fin 1 => (0 : ℕ)) (fun _ => 0) = {a} := by
            ext y
            simp only [boxGAP, Finset.mem_image, Finset.mem_singleton]
            constructor
            · rintro ⟨n, _, rfl⟩; simp
            · rintro rfl
              refine ⟨fun _ => 0, ?_, by simp⟩
              rw [natBox, Fintype.mem_piFinset]; intro j; fin_cases j; simp
          rw [h1, Finset.card_singleton]
        have hcardP : 1 ≤ (boxGAP a N v).card := by
          refine Finset.card_pos.mpr ⟨a, Finset.mem_image.mpr ⟨fun _ => 0, ?_, by simp⟩⟩
          rw [natBox, Fintype.mem_piFinset]; intro j; fin_cases j; simp
        rw [h1pow, one_mul, hcardQ]
        exact_mod_cast hcardP
    · by_cases hex : ∃ k : ℕ, 0 < k ∧ k ≤ N 0 ∧ k • v 0 = 0
      · let k0 : ℕ := Nat.find hex
        have hk0 : 0 < k0 ∧ k0 ≤ N 0 ∧ k0 • v 0 = 0 := Nat.find_spec hex
        let N' : Fin 1 → ℕ := fun _ => k0 - 1
        refine ⟨1, a, N', v, le_refl 1, ?_, ?_, ?_⟩
        · intro n1 hn1 n2 hn2 heq
          ext j; fin_cases j
          have h1 := Finset.mem_range.mp ((Fintype.mem_piFinset.mp hn1) 0)
          have h2 := Finset.mem_range.mp ((Fintype.mem_piFinset.mp hn2) 0)
          dsimp only [N'] at h1 h2
          have heq0 : (n1 0 : ℤ) • v 0 = (n2 0 : ℤ) • v 0 := by simpa [Fin.sum_univ_one] using heq
          change n1 0 = n2 0
          by_contra hne
          set m : ℕ := ((n1 0 : ℤ) - (n2 0 : ℤ)).natAbs
          have hm_pos : 0 < m := Int.natAbs_pos.mpr (by omega)
          have hm_lt : m < k0 := by dsimp only [m]; omega
          have hm_le : m ≤ N 0 := le_trans (le_of_lt hm_lt) hk0.2.1
          have hmv : m • v 0 = 0 := by
            have hsub : ((n1 0 : ℤ) - (n2 0 : ℤ)) • v 0 = 0 := by rw [sub_zsmul, add_neg_eq_zero]; exact heq0
            rcases Int.natAbs_eq ((n1 0 : ℤ) - (n2 0 : ℤ)) with hpos | hneg
            · have : (m : ℤ) • v 0 = 0 := by rwa [← hpos]
              rwa [natCast_zsmul] at this
            · have : (-(m : ℤ)) • v 0 = 0 := by rwa [← hneg]
              rw [neg_zsmul, neg_eq_zero, natCast_zsmul] at this
              exact this
          exact Nat.find_min hex hm_lt ⟨hm_pos, hm_le, hmv⟩
        · intro y hy
          rcases Finset.mem_image.mp hy with ⟨n, _, rfl⟩
          refine Finset.mem_image.mpr ⟨fun _ => n 0 % k0, ?_, ?_⟩
          · rw [natBox, Fintype.mem_piFinset]
            intro j; fin_cases j; rw [Finset.mem_range]
            have hlt : n 0 % k0 < k0 := Nat.mod_lt _ hk0.1
            dsimp only [N']; omega
          · simp only [Fin.sum_univ_one, natCast_zsmul]
            congr 1
            have hq0 : ∀ q : ℕ, (q * k0) • v 0 = 0 := by
              intro q
              induction q with
              | zero => simp
              | succ q ih => rw [Nat.succ_mul, add_nsmul, ih, zero_add, hk0.2.2]
            have hdm : n 0 = (n 0 / k0) * k0 + n 0 % k0 := by
              rw [mul_comm]; exact (Nat.div_add_mod (n 0) k0).symm
            symm
            conv_lhs => rw [hdm]
            rw [add_nsmul, hq0, zero_add]
        · have hsubQ : boxGAP a N' v ⊆ boxGAP a N v := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨n, hn, rfl⟩
            refine Finset.mem_image.mpr ⟨n, ?_, rfl⟩
            rw [natBox, Fintype.mem_piFinset] at hn ⊢
            intro j; fin_cases j
            have h1 := Finset.mem_range.mp (hn 0)
            rw [Finset.mem_range]
            have hk0_pos := hk0.1
            have hk0_le := hk0.2.1
            dsimp only [N'] at h1
            change n 0 < N 0 + 1
            omega
          rw [h1pow, one_mul]
          exact_mod_cast Finset.card_le_card hsubQ
      · -- Already proper!
        push_neg at hex
        refine ⟨1, a, N, v, le_refl 1, ?_, Finset.Subset.refl _, ?_⟩
        · intro n1 hn1 n2 hn2 heq
          ext j; fin_cases j
          have h1 := Finset.mem_range.mp ((Fintype.mem_piFinset.mp hn1) 0)
          have h2 := Finset.mem_range.mp ((Fintype.mem_piFinset.mp hn2) 0)
          have heq0 : (n1 0 : ℤ) • v 0 = (n2 0 : ℤ) • v 0 := by simpa [Fin.sum_univ_one] using heq
          change n1 0 = n2 0
          by_contra hne
          set m : ℕ := ((n1 0 : ℤ) - (n2 0 : ℤ)).natAbs
          have hm_pos : 0 < m := Int.natAbs_pos.mpr (by omega)
          have hm_le : m ≤ N 0 := by dsimp only [m]; omega
          have hmv : m • v 0 = 0 := by
            have hsub : ((n1 0 : ℤ) - (n2 0 : ℤ)) • v 0 = 0 := by rw [sub_zsmul, add_neg_eq_zero]; exact heq0
            rcases Int.natAbs_eq ((n1 0 : ℤ) - (n2 0 : ℤ)) with hpos | hneg
            · have : (m : ℤ) • v 0 = 0 := by rwa [← hpos]
              rwa [natCast_zsmul] at this
            · have : (-(m : ℤ)) • v 0 = 0 := by rwa [← hneg]
              rw [neg_zsmul, neg_eq_zero, natCast_zsmul] at this
              exact this
          exact hex m hm_pos hm_le hmv
        · rw [h1pow, one_mul]
  · -- Case r ≥ 2: reduce to symmetric progression and apply prove_sym_proper_strict
    have hr2 : 2 ≤ r := by omega
    let L : Fin r → ℕ := fun j => (N j + 1) / 2
    let M : Fin r → ℤ := fun j => 2 * (L j : ℤ) + 1
    have hMpos : ∀ j, 1 ≤ M j := fun j => by dsimp only [M]; omega
    let a' : G := a + ∑ j : Fin r, (L j : ℤ) • v j
    have hP_in_sym : ∀ y ∈ boxGAP a N v, ∃ z ∈ gapSet 0 M v, y = a' + z := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨n, hn, rfl⟩
      let m : Fin r → ℤ := fun j => (n j : ℤ) - (L j : ℤ)
      have hm_mem : m ∈ openSymBox M := by
        rw [openSymBox, Fintype.mem_piFinset]
        intro j
        rw [mem_openSymCoord_iff]
        have hnj := Finset.mem_range.mp ((Fintype.mem_piFinset.mp hn) j)
        dsimp only [m, M, L]; omega
      refine ⟨(0 : G) + ∑ j : Fin r, m j • v j, Finset.mem_image.mpr ⟨m, hm_mem, rfl⟩, ?_⟩
      rw [zero_add]
      dsimp only [a', m]
      rw [add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← add_zsmul]
      congr 1; ring
    have hsym_card : (gapSet 0 M v).card ≤ 2 ^ r * (boxGAP a N v).card := by
      let sh : (Fin r → Bool) → G := fun s =>
        (∑ j : Fin r, (if s j then (0 : ℤ) else -(L j : ℤ)) • v j) - a
      have hcov : gapSet 0 M v ⊆
          (Finset.univ : Finset (Fin r → Bool)).biUnion
            (fun s => (boxGAP a N v).image (fun g => sh s + g)) := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨m, hm, rfl⟩
        have hm' := Fintype.mem_piFinset.mp hm
        let s : Fin r → Bool := fun j => decide (0 ≤ m j)
        let n : Fin r → ℕ := fun j => if 0 ≤ m j then (m j).toNat else (m j + (L j : ℤ)).toNat
        have hn_mem : n ∈ natBox N := by
          rw [natBox, Fintype.mem_piFinset]
          intro j
          rw [Finset.mem_range]
          have hmj := mem_openSymCoord_iff.mp (hm' j)
          dsimp only [M, L, n] at hmj ⊢
          split_ifs <;> omega
        have heq : sh s + (a + ∑ j : Fin r, (n j : ℤ) • v j) = (0 : G) + ∑ j : Fin r, m j • v j := by
          dsimp only [sh]
          have hcancel : ∀ x y : G, (x - a) + (a + y) = x + y := fun x y => by abel
          rw [zero_add, hcancel, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← add_zsmul]
          congr 1
          have hmj := mem_openSymCoord_iff.mp (hm' j)
          dsimp only [s, n, M, L] at hmj ⊢
          by_cases h0 : 0 ≤ m j
          · simp [h0]
          · simp [h0]; omega
        exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s,
          Finset.mem_image.mpr ⟨a + ∑ j : Fin r, (n j : ℤ) • v j,
            Finset.mem_image.mpr ⟨n, hn_mem, rfl⟩, heq⟩⟩
      calc (gapSet 0 M v).card
          ≤ ((Finset.univ : Finset (Fin r → Bool)).biUnion
              (fun s => (boxGAP a N v).image (fun g => sh s + g))).card := Finset.card_le_card hcov
        _ ≤ ∑ s : Fin r → Bool, ((boxGAP a N v).image (fun g => sh s + g)).card := Finset.card_biUnion_le
        _ ≤ ∑ _s : Fin r → Bool, (boxGAP a N v).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = 2 ^ r * (boxGAP a N v).card := by simp
    -- Exponential comparison: (r+1)^(C₁ r^3) * 2^r ≤ r^(C r^3) for r ≥ 2
    have hpow_cmp : ((r + 1 : ℕ) : ℝ) ^ (C₁ * (r : ℝ) ^ 3) * (2 : ℝ) ^ r ≤
        (r : ℝ) ^ (C * (r : ℝ) ^ 3) := by
      have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
      have hrp1_le : ((r + 1 : ℕ) : ℝ) ≤ (r : ℝ) ^ 2 := by
        push_cast; nlinarith
      have h1 : ((r + 1 : ℕ) : ℝ) ^ (C₁ * (r : ℝ) ^ 3) ≤ (r : ℝ) ^ (2 * C₁ * (r : ℝ) ^ 3) := by
        calc ((r + 1 : ℕ) : ℝ) ^ (C₁ * (r : ℝ) ^ 3)
            ≤ ((r : ℝ) ^ 2) ^ (C₁ * (r : ℝ) ^ 3) :=
              Real.rpow_le_rpow (by positivity) hrp1_le (by positivity)
          _ = (r : ℝ) ^ (2 * C₁ * (r : ℝ) ^ 3) := by
              rw [show ((r : ℝ) ^ 2) = (r : ℝ) ^ ((2 : ℕ) : ℝ) by rw [Real.rpow_natCast],
                ← Real.rpow_mul hr_pos.le]
              congr 1; push_cast; ring
      have h2 : (2 : ℝ) ^ r ≤ (r : ℝ) ^ ((r : ℝ) ^ 3) := by
        calc (2 : ℝ) ^ r
            ≤ (r : ℝ) ^ r := pow_le_pow_left₀ (by norm_num) hr2R r
          _ = (r : ℝ) ^ (r : ℝ) := (Real.rpow_natCast (r : ℝ) r).symm
          _ ≤ (r : ℝ) ^ ((r : ℝ) ^ 3) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
      calc ((r + 1 : ℕ) : ℝ) ^ (C₁ * (r : ℝ) ^ 3) * (2 : ℝ) ^ r
          ≤ (r : ℝ) ^ (2 * C₁ * (r : ℝ) ^ 3) * (r : ℝ) ^ ((r : ℝ) ^ 3) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (r : ℝ) ^ (2 * C₁ * (r : ℝ) ^ 3 + (r : ℝ) ^ 3) := (Real.rpow_add hr_pos _ _).symm
        _ = (r : ℝ) ^ (C * (r : ℝ) ^ 3) := by congr 1; dsimp only [C]; ring
    have hsym_cardR : ((gapSet 0 M v).card : ℝ) ≤ (2 : ℝ) ^ r * ((boxGAP a N v).card : ℝ) := by
      exact_mod_cast hsym_card
    have hord_sym : ∀ g : G, g ≠ 0 → ∀ k : ℕ, 0 < k →
        (k : ℝ) < ((r + 1 : ℕ) : ℝ) ^ (C₁ * (r : ℝ) ^ 3) * ((gapSet 0 M v).card : ℝ) →
        k • g ≠ 0 := by
      intro g hg k hk hklt
      have hle : ((r + 1 : ℕ) : ℝ) ^ (C₁ * (r : ℝ) ^ 3) * ((gapSet 0 M v).card : ℝ) ≤
          (r : ℝ) ^ (C * (r : ℝ) ^ 3) * ((boxGAP a N v).card : ℝ) := by
        calc ((r + 1 : ℕ) : ℝ) ^ (C₁ * (r : ℝ) ^ 3) * ((gapSet 0 M v).card : ℝ)
            ≤ ((r + 1 : ℕ) : ℝ) ^ (C₁ * (r : ℝ) ^ 3) * ((2 : ℝ) ^ r * ((boxGAP a N v).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hsym_cardR (by positivity)
          _ = (((r + 1 : ℕ) : ℝ) ^ (C₁ * (r : ℝ) ^ 3) * (2 : ℝ) ^ r) * ((boxGAP a N v).card : ℝ) := by ring
          _ ≤ (r : ℝ) ^ (C * (r : ℝ) ^ 3) * ((boxGAP a N v).card : ℝ) :=
              mul_le_mul_of_nonneg_right hpow_cmp (Nat.cast_nonneg _)
      exact hord g hg k hk (lt_of_lt_of_le hklt hle)
    rcases hsym G r hr M v hMpos hord_sym with ⟨r', M', w, hr'_le, hM'pos, hprop, hsub, hcard⟩
    let L' : Fin r' → ℕ := fun i => ((M' i - 1) / 2).toNat
    let N' : Fin r' → ℕ := fun i => 2 * L' i
    let b : G := a' - ∑ i : Fin r', (L' i : ℤ) • w i
    have hprop_box : isProperBoxGAP N' w := by
      intro n1 hn1 n2 hn2 heq
      let m1 : Fin r' → ℤ := fun i => (n1 i : ℤ) - (L' i : ℤ)
      let m2 : Fin r' → ℤ := fun i => (n2 i : ℤ) - (L' i : ℤ)
      have hm1 : m1 ∈ openSymBox M' := by
        rw [openSymBox, Fintype.mem_piFinset]
        intro i; rw [openSymCoord_eq_Icc (hM'pos i), Finset.mem_Icc]
        have h1 := Finset.mem_range.mp ((Fintype.mem_piFinset.mp hn1) i)
        have := hM'pos i; dsimp only [m1, N', L'] at h1 ⊢; omega
      have hm2 : m2 ∈ openSymBox M' := by
        rw [openSymBox, Fintype.mem_piFinset]
        intro i; rw [openSymCoord_eq_Icc (hM'pos i), Finset.mem_Icc]
        have h2 := Finset.mem_range.mp ((Fintype.mem_piFinset.mp hn2) i)
        have := hM'pos i; dsimp only [m2, N', L'] at h2 ⊢; omega
      have hm_eq : ∑ i : Fin r', m1 i • w i = ∑ i : Fin r', m2 i • w i := by
        dsimp only [m1, m2]
        simp only [sub_zsmul, ← sub_eq_add_neg, Finset.sum_sub_distrib, heq]
      have hmeq := hprop hm1 hm2 hm_eq
      ext i
      have hi := congrFun hmeq i
      dsimp only [m1, m2] at hi
      omega
    refine ⟨r', b, N', w, hr'_le, hprop_box, ?_, ?_⟩
    · intro y hy
      rcases hP_in_sym y hy with ⟨z, hz, rfl⟩
      rcases Finset.mem_image.mp (hsub hz) with ⟨m, hm, rfl⟩
      let n : Fin r' → ℕ := fun i => (m i + (L' i : ℤ)).toNat
      have hn_mem : n ∈ natBox N' := by
        rw [natBox, Fintype.mem_piFinset]
        intro i; rw [Finset.mem_range]
        have hmi := Finset.mem_Icc.mp (openSymCoord_eq_Icc (hM'pos i) ▸ (Fintype.mem_piFinset.mp hm) i)
        have := hM'pos i; dsimp only [n, N', L'] at hmi ⊢; omega
      refine Finset.mem_image.mpr ⟨n, hn_mem, ?_⟩
      rw [zero_add]
      dsimp only [b]
      rw [sub_add_eq_add_sub, add_sub_assoc]
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sub_eq_add_neg, ← neg_zsmul, ← add_zsmul]
      congr 1
      have hmi := Finset.mem_Icc.mp (openSymCoord_eq_Icc (hM'pos i) ▸ (Fintype.mem_piFinset.mp hm) i)
      have := hM'pos i; dsimp only [n, L'] at hmi ⊢; omega
    · have hcard_eq : (boxGAP b N' w).card = (gapSet 0 M' w).card := by
        rw [boxGAP_card_of_proper b N' w hprop_box, gapSet_card_of_proper 0 M' w hprop]
        simp only [natBox, openSymBox, Fintype.card_piFinset, Finset.card_range]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [openSymCoord_card (hM'pos i)]
      rw [hcard_eq]
      calc ((gapSet 0 M' w).card : ℝ)
          ≤ ((r + 1 : ℕ) : ℝ) ^ (C₁ * (r : ℝ) ^ 3) * ((gapSet 0 M v).card : ℝ) := hcard
        _ ≤ ((r + 1 : ℕ) : ℝ) ^ (C₁ * (r : ℝ) ^ 3) * ((2 : ℝ) ^ r * ((boxGAP a N v).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hsym_cardR (by positivity)
        _ = (((r + 1 : ℕ) : ℝ) ^ (C₁ * (r : ℝ) ^ 3) * (2 : ℝ) ^ r) * ((boxGAP a N v).card : ℝ) := by ring
        _ ≤ (r : ℝ) ^ (C * (r : ℝ) ^ 3) * ((boxGAP a N v).card : ℝ) :=
            mul_le_mul_of_nonneg_right hpow_cmp (Nat.cast_nonneg _)

/-! ### Part 8: Claims 17-19 (Theorem 6.2, Theorem 5.2, Theorem 6.1) -/

/-- Theorem 6.2 (Finite-field Freiman theorem, with actual progression cardinality |P|). -/
def claim_17 : Prop :=
  ∀ C : ℝ, 0 < C →
    ∃ (r : ℕ) (δ : ℝ), 1 ≤ r ∧ 0 < δ ∧
      ∀ m : ℕ, 1 ≤ m →
        ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ ≤ p →
          ∀ A : Finset (ZMod p), A.card = m →
            ((iterSum A 2).card : ℝ) ≤ C * (A.card : ℝ) →
            ∃ (a : ZMod p) (M : Fin r → ℤ) (v : Fin r → ZMod p),
              A ⊆ gapSet a M v ∧
              δ ≤ (A.card : ℝ) / ((gapSet a M v).card : ℝ)

/-- Theorem 5.2 (Structure theorem for exceptional hyperplanes). -/
def claim_18 : Prop :=
  ∀ (ε₀ : ℝ), 0 < ε₀ → ε₀ < 25 →
  ∀ (ε₁ : ℝ), 0 < ε₁ →
  ∃ (C : ℝ), 0 < C ∧
  ∀ (δ : ℝ), 0 < δ →
  ∃ (N : ℕ), ∀ (n : ℕ), N ≤ n → 1 ≤ n →
  ∀ (p : ℕ) [Fact p.Prime], (n : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ) →
  ∀ (k : ℕ), n ≤ k → k ≤ n * n →
    (3 / 4 + 2 * ε₀) ^ n < (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) →
    (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) < 100 / Real.sqrt (n : ℝ) →
  ∀ (V : Submodule (ZMod p) (Fin n → ZMod p)) (a : Fin n → ZMod p),
    V ∈ combGrassmannian n p k →
    isExceptional n p (1 / 4 - ε₀ / 100) ε₁ V →
    (∀ x : Fin n → ZMod p, x ∈ V ↔ ∑ j : Fin n, x j * a j = 0) →
    ∃ (r : ℕ) (hr1 : 1 ≤ r) (M : Fin r → ℕ) (v : Fin r → ZMod p),
      (r : ℝ) ≤ C ∧
      (∀ i : Fin r, 1 ≤ M i) ∧
      (∏ i : Fin r, (M i : ℝ)) ≤ C * (2 : ℝ) ^ ((n : ℝ) - (k : ℝ) / (n : ℝ)) ∧
      (∀ i : Fin r, v i ≠ 0) ∧
      isProperGAP (fun i => (M i : ℤ)) v ∧
      (∃ m : Fin n → Fin r → ℤ,
        (∀ j : Fin n, m j ∈ openSymBox (fun i => (M i : ℤ)) ∧ a j = ∑ i : Fin r, (m j i) • v i) ∧
        (∑ j : Fin n, ∑ i : Fin r, ((|(m j i : ℝ)| / (M i : ℝ)) ^ 2)) ≤ C) ∧
      (∀ x : ZMod p, (∃ i : Fin r, x = v i) ∨ (∃ j : Fin n, x = a j) →
        ∃ (num den : ℤ), den ≠ 0 ∧ (den : ZMod p) ≠ 0 ∧
          |(num : ℝ)| ≤ (n : ℝ) ^ (δ * (n : ℝ)) ∧
          |(den : ℝ)| ≤ (n : ℝ) ^ (δ * (n : ℝ)) ∧
          x = ((num : ZMod p) / (den : ZMod p)) * v ⟨0, hr1⟩)

/-- Theorem 6.1 (Freiman's theorem in ℤ, with standing non-emptiness convention A.Nonempty). -/
def claim_19 : Prop :=
  ∀ C : ℝ, 0 < C →
    ∃ (r : ℕ) (δ : ℝ), 1 ≤ r ∧ 0 < δ ∧
      ∀ A : Finset ℤ, A.Nonempty →
        ((iterSum A 2).card : ℝ) ≤ C * (A.card : ℝ) →
        ∃ (a : ℤ) (N : Fin r → ℕ) (v : Fin r → ℤ),
          isProperBoxGAP N v ∧
          A ⊆ boxGAP a N v ∧
          δ ≤ (A.card : ℝ) / ((boxGAP a N v).card : ℝ)


/-! ### Part 9: Proof of claim_10 (Lemma 2.4, Large combinatorial dimension estimate) -/

private def signInt {ι : Type*} (b : ι → Bool) : ι → ℤ :=
  fun i => if b i then 1 else -1

private def signReal {ι : Type*} (b : ι → Bool) : ι → ℝ :=
  fun i => if b i then 1 else -1

private lemma signInt_cast_zmod {n p : ℕ} (b : Fin n → Bool) (j : Fin n) :
    ((signInt b j : ℤ) : ZMod p) = signVec b j := by
  cases h : b j <;> simp [signInt, signVec, h]

private lemma signInt_cast_real {ι : Type*} (b : ι → Bool) (j : ι) :
    ((signInt b j : ℤ) : ℝ) = signReal b j := by
  cases h : b j <;> simp [signInt, signReal, h]

private lemma signReal_ne_zero {ι : Type*} (b : ι → Bool) (j : ι) :
    signReal b j ≠ 0 := by
  cases h : b j <;> simp [signReal, h]

/-- Hadamard's inequality for n × n {±1}-matrices. -/
private lemma abs_det_signMat_le (n : ℕ) (B : Fin n → Fin n → Bool) :
    (|((Matrix.of fun i j => signInt (B i) j).det : ℤ)| : ℝ) ≤ (n : ℝ) ^ ((n : ℝ) / 2) := by
  by_cases hn : n = 0
  · subst hn
    simp
  · let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => signReal (B i) j
    have hcast : (((Matrix.of fun i j => signInt (B i) j).det : ℤ) : ℝ) = A.det := by
      have hm := RingHom.map_det (Int.castRingHom ℝ) (Matrix.of fun i j => signInt (B i) j)
      simpa only [RingHom.coe_coe, Int.coe_castRingHom] using hm.trans (by
        congr 1; ext i j; exact signInt_cast_real (B i) j)
    rw [hcast]
    let e₀ : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
      EuclideanSpace.basisFun (Fin n) ℝ
    let v : Fin n → EuclideanSpace ℝ (Fin n) :=
      fun i => WithLp.toLp 2 (fun j => signReal (B i) j)
    have hdet_eq : e₀.toBasis.det v = A.det := by
      rw [Module.Basis.det_apply]
      have hmat : e₀.toBasis.toMatrix v = A.transpose := by
        ext j i
        simp [e₀, v, A, Module.Basis.toMatrix_apply]
      rw [hmat, Matrix.det_transpose]
    haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) :=
      ⟨finrank_euclideanSpace_fin⟩
    let o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n) := e₀.toBasis.orientation
    have hhad : |A.det| ≤ ∏ i : Fin n, ‖v i‖ := by
      rw [← hdet_eq, ← o.volumeForm_robust' e₀ v]
      exact o.abs_volumeForm_apply_le v
    have hv_norm : ∀ i : Fin n, ‖v i‖ = Real.sqrt (n : ℝ) := by
      intro i
      rw [EuclideanSpace.norm_eq]
      congr 1
      have hsq : ∀ j : Fin n, ‖(v i) j‖ ^ 2 = (1 : ℝ) := by
        intro j
        change ‖signReal (B i) j‖ ^ 2 = 1
        cases h : B i j <;> simp [signReal, h]
      simp_rw [hsq]
      simp
    calc |A.det| ≤ ∏ i : Fin n, ‖v i‖ := hhad
      _ = ∏ _i : Fin n, Real.sqrt (n : ℝ) := Finset.prod_congr rfl (fun i _ => hv_norm i)
      _ = (Real.sqrt (n : ℝ)) ^ n := by rw [Finset.prod_const, Finset.card_fin]
      _ = (n : ℝ) ^ ((n : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
          congr 1; ring

private lemma det_updateRow_finset_sum {n : ℕ} (M₀ : Matrix (Fin n) (Fin n) ℤ)
    (r₀ : Fin n) (x : Fin n → ℤ) :
    ∀ s : Finset (Fin n),
      (M₀.updateRow r₀ (∑ j ∈ s, x j • Pi.single j (1 : ℤ))).det =
        ∑ j ∈ s, x j * (M₀.updateRow r₀ (Pi.single j (1 : ℤ))).det := by
  classical
  intro s
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have h0 := Matrix.det_updateRow_smul M₀ r₀ (0 : ℤ) (0 : Fin n → ℤ)
    simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.det_updateRow_add,
      Matrix.det_updateRow_smul, ih]

/-- Lift a non-trivial hyperplane in (ZMod p)^n (with p > n^(n/2)) to an integer normal vector
that is exact on the entire {±1}^n cube. -/
private lemma exists_int_normal_of_hyperplane {n p : ℕ} [Fact p.Prime]
    (hn : 1 ≤ n) (hp : (n : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ)) (hp2 : 2 < p)
    {V : Submodule (ZMod p) (Fin n → ZMod p)} (hV : isNonTrivialHyperplane n p V) :
    ∃ a : Fin n → ℤ, a ≠ 0 ∧
      ∀ b : Fin n → Bool, signVec (p := p) b ∈ V → ∑ j : Fin n, a j * signInt b j = 0 := by
  classical
  let Sset : Set (Fin n → ZMod p) := {x | x ∈ V ∧ x ∈ pmCube n p}
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent (ZMod p) Sset
  have hspanV : Submodule.span (ZMod p) t = V := ht_span.trans hV.2
  haveI : Fintype t := Fintype.ofFinite t
  have ht_card : Fintype.card t = n - 1 := by
    have h1 := finrank_span_eq_card ht_li
    rw [Subtype.range_coe, hspanV, hV.1] at h1
    exact h1.symm
  let et : Fin (n - 1) ≃ t := (Fintype.equivFinOfCardEq ht_card).symm
  let B₀ : Fin (n - 1) → Fin n → Bool := fun i j => decide ((et i).1 j = 1)
  have hB₀_eq : ∀ i : Fin (n - 1), signVec (p := p) (B₀ i) = (et i).1 := by
    intro i
    have hcube : (et i).1 ∈ pmCube n p := (ht_sub (et i).2).2
    have hcoord := (Finset.mem_filter.mp hcube).2
    funext j
    rcases hcoord j with h1 | h1
    · simp [B₀, signVec, h1]
    · simp [B₀, signVec, h1, (one_ne_neg_one_zmod hp2).symm]
  have hB₀_mem : ∀ i : Fin (n - 1), signVec (p := p) (B₀ i) ∈ V := by
    intro i; rw [hB₀_eq i]; exact (ht_sub (et i).2).1
  have hB₀_li : LinearIndependent (ZMod p) (fun i : Fin (n - 1) => signVec (p := p) (B₀ i)) := by
    have hcomp : (fun i : Fin (n - 1) => signVec (p := p) (B₀ i)) = (fun x : t => x.1) ∘ et := by
      funext i; exact hB₀_eq i
    rw [hcomp]
    exact ht_li.comp et et.injective
  have hB₀_span : Submodule.span (ZMod p) (Set.range (fun i : Fin (n - 1) => signVec (p := p) (B₀ i))) = V := by
    have hr : Set.range (fun i : Fin (n - 1) => signVec (p := p) (B₀ i)) = t := by
      ext x
      simp only [Set.mem_range]
      constructor
      · rintro ⟨i, rfl⟩; rw [hB₀_eq i]; exact (et i).2
      · intro hx; exact ⟨et.symm ⟨x, hx⟩, by rw [hB₀_eq, Equiv.apply_symm_apply]⟩
    rw [hr, hspanV]
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  let M₀ : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j => if h : i.val < n - 1 then signInt (B₀ ⟨i.val, h⟩) j else 0
  let a : Fin n → ℤ := fun j => (M₀.updateRow lastIdx (Pi.single j (1 : ℤ))).det
  have hdet_eq : ∀ x : Fin n → ℤ, (M₀.updateRow lastIdx x).det = ∑ j : Fin n, a j * x j := by
    intro x
    have hx_sum : x = ∑ j ∈ (Finset.univ : Finset (Fin n)), x j • Pi.single j (1 : ℤ) := by
      funext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx_sum]
    rw [det_updateRow_finset_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hrow_lt : ∀ (x : Fin n → ℤ) (i : Fin n) (h : i.val < n - 1),
      ((M₀.updateRow lastIdx x).map (Int.castRingHom (ZMod p))) i = signVec (p := p) (B₀ ⟨i.val, h⟩) := by
    intro x i h
    have hne : i ≠ lastIdx := by intro heq; have := congrArg Fin.val heq; simp [lastIdx] at this; omega
    funext j
    simp [Matrix.map_apply, Matrix.updateRow_ne hne, M₀, h, signInt_cast_zmod]
  have hrow_last : ∀ (x : Fin n → ℤ),
      ((M₀.updateRow lastIdx x).map (Int.castRingHom (ZMod p))) lastIdx = fun j => (x j : ZMod p) := by
    intro x; funext j; simp [Matrix.map_apply, Matrix.updateRow_self]
  refine ⟨a, ?_, ?_⟩
  · -- Show a ≠ 0 using some standard basis vector outside V
    have hex_j0 : ∃ j₀ : Fin n, Pi.single j₀ (1 : ZMod p) ∉ V := by
      by_contra hall
      push_neg at hall
      have htop : V = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have hx : x = ∑ j : Fin n, x j • Pi.single j (1 : ZMod p) := by
          funext k; simp [Finset.sum_apply, Pi.single_apply]
        rw [hx]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hall j)
      have hfr := hV.1
      rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hfr
      omega
    obtain ⟨j₀, hj₀⟩ := hex_j0
    intro ha0
    have ha_j0 : a j₀ = 0 := congrFun ha0 j₀
    let Mp : Matrix (Fin n) (Fin n) (ZMod p) :=
      (M₀.updateRow lastIdx (Pi.single j₀ (1 : ℤ))).map (Int.castRingHom (ZMod p))
    have hMp_det : Mp.det = 0 := by
      have hdet_eq' : Mp.det = (a j₀ : ZMod p) :=
        (RingHom.map_det (Int.castRingHom (ZMod p)) (M₀.updateRow lastIdx (Pi.single j₀ (1 : ℤ)))).symm
      rw [hdet_eq', ha_j0, Int.cast_zero]
    have hrows_li : LinearIndependent (ZMod p) (fun i : Fin n => Mp i) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hlast_eq : Mp lastIdx = Pi.single j₀ (1 : ZMod p) := by
        dsimp only [Mp]
        rw [hrow_last]
        funext k
        by_cases hk : k = j₀
        · subst hk; simp
        · simp [Pi.single_eq_of_ne hk]
      have hclast : c lastIdx = 0 := by
        by_contra hne
        have hmemV : c lastIdx • Pi.single j₀ (1 : ZMod p) ∈ V := by
          have hsum_eq : c lastIdx • Mp lastIdx =
              - ∑ i ∈ Finset.univ.erase lastIdx, c i • Mp i := by
            have h1 := Finset.add_sum_erase Finset.univ (fun i => c i • Mp i) (Finset.mem_univ lastIdx)
            rw [hc] at h1
            exact eq_neg_of_add_eq_zero_left h1
          rw [← hlast_eq, hsum_eq]
          refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi => ?_)
          have hne_i : i ≠ lastIdx := (Finset.mem_erase.mp hi).1
          have hilt : i.val < n - 1 := by
            have h1 : i.val ≠ n - 1 := fun h => hne_i (Fin.ext h)
            omega
          dsimp only [Mp]
          rw [hrow_lt _ i hilt]
          exact Submodule.smul_mem _ _ (hB₀_mem ⟨i.val, hilt⟩)
        have : Pi.single j₀ (1 : ZMod p) ∈ V := by
          have h1 := Submodule.smul_mem V (c lastIdx)⁻¹ hmemV
          rwa [inv_smul_smul₀ hne] at h1
        exact hj₀ this
      have hrest : ∑ k : Fin (n - 1), c ⟨k.val, by omega⟩ • signVec (p := p) (B₀ k) = 0 := by
        have h1 := Finset.add_sum_erase Finset.univ (fun i => c i • Mp i) (Finset.mem_univ lastIdx)
        rw [hclast, zero_smul, zero_add] at h1
        rw [← hc, ← h1]
        refine Finset.sum_nbij (fun k : Fin (n - 1) => (⟨k.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
        · intro k _
          rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_univ _⟩
          intro heq
          have := congrArg Fin.val heq
          simp [lastIdx] at this
          omega
        · intro k₁ _ k₂ _ h
          exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
        · intro i hi
          have hne_i : i ≠ lastIdx := (Finset.mem_erase.mp hi).1
          have hilt : i.val < n - 1 := by
            have h1 : i.val ≠ n - 1 := fun h => hne_i (Fin.ext h)
            omega
          exact ⟨⟨i.val, hilt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro k _
          dsimp only [Mp]
          rw [hrow_lt _ ⟨k.val, by omega⟩ k.isLt]
      have hc_lt := Fintype.linearIndependent_iff.mp hB₀_li (fun k : Fin (n - 1) => c ⟨k.val, by omega⟩) hrest
      intro i
      by_cases hi : i = lastIdx
      · rw [hi, hclast]
      · have hilt : i.val < n - 1 := by
          have h1 : i.val ≠ n - 1 := fun h => hi (Fin.ext h)
          omega
        exact hc_lt ⟨i.val, hilt⟩
    have hker : LinearMap.ker Mp.transpose.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc
      rw [LinearMap.mem_ker] at hc
      have hlin : ∑ i : Fin n, c i • Mp i = 0 := by
        funext j
        have hj := congrFun hc j
        simpa [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply,
          Finset.sum_apply, mul_comm] using hj
      funext i
      exact Fintype.linearIndependent_iff.mp hrows_li c hlin i
    have hbij : Function.Bijective Mp.transpose.mulVecLin :=
      Finite.injective_iff_bijective.mp (LinearMap.ker_eq_bot.mp hker)
    let eLin := LinearEquiv.ofBijective Mp.transpose.mulVecLin hbij
    let Nmat : Matrix (Fin n) (Fin n) (ZMod p) := LinearMap.toMatrix' eLin.symm.toLinearMap
    have hNM : Nmat * Mp.transpose = 1 := by
      ext i j
      have hmulv : (Nmat * Mp.transpose).mulVec (Pi.single j 1) = Pi.single j 1 := by
        rw [← Matrix.mulVec_mulVec]
        change (Matrix.toLin' Nmat) (eLin (Pi.single j 1)) = Pi.single j 1
        simp only [Nmat, Matrix.toLin'_toMatrix']
        exact eLin.symm_apply_apply (Pi.single j 1)
      have hij := congrFun hmulv i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm] using hij
    have hdet1 : (Nmat * Mp.transpose).det = 1 := by rw [hNM, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_transpose, hMp_det, mul_zero] at hdet1
    exact zero_ne_one hdet1
  · -- Exact orthogonality on {±1}^n ∩ V via Hadamard + p > n^(n/2)
    intro b hbV
    let M_b : Matrix (Fin n) (Fin n) ℤ := M₀.updateRow lastIdx (signInt b)
    rw [← hdet_eq (signInt b)]
    let Mp : Matrix (Fin n) (Fin n) (ZMod p) := M_b.map (Int.castRingHom (ZMod p))
    have hMp_det0 : Mp.det = 0 := by
      have hlast_mem : Mp lastIdx ∈ Submodule.span (ZMod p) (Set.range (fun i : Fin (n - 1) => signVec (p := p) (B₀ i))) := by
        dsimp only [Mp, M_b]
        rw [hB₀_span, hrow_last]
        have heq : (fun j => (signInt b j : ZMod p)) = signVec (p := p) b := by
          funext j; exact signInt_cast_zmod b j
        rwa [heq]
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hlast_mem
      obtain ⟨g, hg⟩ := hlast_mem
      have hg_sum : ∑ k : Fin (n - 1), g k • signVec (p := p) (B₀ k) = Mp lastIdx :=
        (Finsupp.sum_fintype g (fun k a => a • signVec (p := p) (B₀ k)) (fun _ => zero_smul _ _)).symm.trans hg
      let c : Fin n → ZMod p := fun i =>
        if h : i.val < n - 1 then g ⟨i.val, h⟩ else -1
      have hc_ne : c ≠ 0 := by
        intro hc0
        have h1 : c lastIdx = 0 := congrFun hc0 lastIdx
        have hnotlt : ¬ lastIdx.val < n - 1 := by simp [lastIdx]
        simp [c, hnotlt] at h1
      have hdep : Mp.transpose.mulVec c = 0 := by
        funext j
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
        have hsplit := Finset.add_sum_erase Finset.univ (fun i => Mp i j * c i) (Finset.mem_univ lastIdx)
        rw [← hsplit]
        have hnotlt : ¬ lastIdx.val < n - 1 := by simp [lastIdx]
        have hclast : c lastIdx = -1 := by simp [c, hnotlt]
        have hsum_eq : ∑ i ∈ Finset.univ.erase lastIdx, Mp i j * c i = Mp lastIdx j := by
          have hg_j := congrFun hg_sum j
          rw [← hg_j]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          symm
          refine Finset.sum_nbij (fun k : Fin (n - 1) => (⟨k.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
          · intro k _
            rw [Finset.mem_erase]
            refine ⟨?_, Finset.mem_univ _⟩
            intro heq; have := congrArg Fin.val heq; simp [lastIdx] at this; omega
          · intro k₁ _ k₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
          · intro i hi
            have hne_i : i ≠ lastIdx := (Finset.mem_erase.mp hi).1
            have hilt : i.val < n - 1 := by
              have h1 : i.val ≠ n - 1 := fun h => hne_i (Fin.ext h)
              omega
            exact ⟨⟨i.val, hilt⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro k _
            simp only [c, dif_pos k.isLt]
            dsimp only [Mp, M_b]
            rw [hrow_lt _ ⟨k.val, by omega⟩ k.isLt, mul_comm]
        rw [hclast, hsum_eq]
        ring
      by_contra hdet_ne
      have hunit : IsUnit Mp.transpose.det := by
        rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hdet_ne
      have h0 : c = 0 := by
        have := congrArg (Mp.transpose⁻¹.mulVec) hdep
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
          Matrix.mulVec_zero] at this
        exact this
      exact hc_ne h0
    have hdvd : (p : ℤ) ∣ M_b.det := by
      have hcast0 : (M_b.det : ZMod p) = 0 := by
        have h1 : (M_b.det : ZMod p) = Mp.det := RingHom.map_det (Int.castRingHom (ZMod p)) M_b
        rw [h1, hMp_det0]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd M_b.det p).mp hcast0
    let B' : Fin n → Fin n → Bool := fun i => if h : i.val < n - 1 then B₀ ⟨i.val, h⟩ else b
    have hMb_eq : M_b = Matrix.of (fun i j => signInt (B' i) j) := by
      ext i j
      by_cases hi : i.val < n - 1
      · have hne : i ≠ lastIdx := by intro heq; have := congrArg Fin.val heq; simp [lastIdx] at this; omega
        simp [M_b, Matrix.updateRow_ne hne, M₀, B', hi]
      · have heq : i = lastIdx := Fin.ext (by simp [lastIdx]; omega)
        subst heq
        simp [M_b, Matrix.updateRow_self, B', hi]
    have habs_lt_R : (|M_b.det| : ℝ) < (p : ℝ) := by
      rw [hMb_eq]
      exact lt_of_le_of_lt (abs_det_signMat_le n B') hp
    have habs_lt : |M_b.det| < (p : ℤ) := by exact_mod_cast habs_lt_R
    exact Int.eq_zero_of_abs_lt_dvd hdvd habs_lt

/-- Erdős's Littlewood-Offord inequality (via Sperner's theorem) for nowhere-zero real weights. -/
private lemma card_zero_dot_signReal_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (hu : ∀ i, u i ≠ 0) :
    (Finset.univ.filter (fun b : ι → Bool => ∑ i : ι, u i * signReal b i = 0)).card ≤
      Nat.choose (Fintype.card ι) (Fintype.card ι / 2) := by
  classical
  let Φ : (ι → Bool) → Finset ι :=
    fun b => Finset.univ.filter (fun i => if 0 < u i then b i = true else b i = false)
  have hΦ_inj : Function.Injective Φ := by
    intro b₁ b₂ hEq
    funext i
    have hiff : (i ∈ Φ b₁) ↔ (i ∈ Φ b₂) := by rw [hEq]
    simp only [Φ, Finset.mem_filter, Finset.mem_univ, true_and] at hiff
    split_ifs at hiff with hpos
    · cases h1 : b₁ i <;> cases h2 : b₂ i <;> simp [h1, h2] at hiff ⊢
    · cases h1 : b₁ i <;> cases h2 : b₂ i <;> simp [h1, h2] at hiff ⊢
  have hterm : ∀ (b : ι → Bool) (i : ι),
      u i * signReal b i = if i ∈ Φ b then |u i| else -|u i| := by
    intro b i
    by_cases hpos : 0 < u i
    · have hmem : (i ∈ Φ b) ↔ b i = true := by simp [Φ, hpos]
      rw [abs_of_pos hpos]
      cases hb : b i
      · simp [signReal, hb, hmem]
      · simp [signReal, hb, hmem]
    · have hneg : u i < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hu i)
      have hmem : (i ∈ Φ b) ↔ b i = false := by simp [Φ, hpos]
      rw [abs_of_neg hneg]
      cases hb : b i
      · simp [signReal, hb, hmem]
      · simp [signReal, hb, hmem]
  let 𝒜 : Finset (Finset ι) :=
    (Finset.univ.filter (fun b : ι → Bool => ∑ i : ι, u i * signReal b i = 0)).image Φ
  have h𝒜_anti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset ι)) := by
    rintro s₁ hs₁ s₂ hs₂ hne hsub
    rw [Finset.mem_coe, Finset.mem_image] at hs₁ hs₂
    obtain ⟨b₁, hb₁, rfl⟩ := hs₁
    obtain ⟨b₂, hb₂, rfl⟩ := hs₂
    have hsum1 : ∑ i : ι, u i * signReal b₁ i = 0 := (Finset.mem_filter.mp hb₁).2
    have hsum2 : ∑ i : ι, u i * signReal b₂ i = 0 := (Finset.mem_filter.mp hb₂).2
    have hssub : Φ b₁ ⊂ Φ b₂ := ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    obtain ⟨i₀, hi₀2, hi₀1⟩ := Finset.exists_of_ssubset hssub
    have hlt : ∑ i : ι, u i * signReal b₁ i < ∑ i : ι, u i * signReal b₂ i := by
      apply Finset.sum_lt_sum
      · intro i _
        rw [hterm b₁ i, hterm b₂ i]
        by_cases h1 : i ∈ Φ b₁
        · rw [if_pos h1, if_pos (hsub h1)]
        · rw [if_neg h1]
          split_ifs
          · linarith [abs_nonneg (u i)]
          · exact le_refl _
      · refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
        rw [hterm b₁ i₀, hterm b₂ i₀, if_neg hi₀1, if_pos hi₀2]
        have hpos0 : 0 < |u i₀| := abs_pos.mpr (hu i₀)
        linarith
    linarith
  have hsp := h𝒜_anti.sperner
  rw [Finset.card_image_of_injective _ hΦ_inj] at hsp
  exact hsp

/-- Littlewood-Offord inequality for an arbitrary real vector in terms of its support size. -/
private lemma card_zero_dot_support_le {n : ℕ} (u : Fin n → ℝ) :
    let S := Finset.univ.filter (fun j : Fin n => u j ≠ 0)
    (Finset.univ.filter (fun b : Fin n → Bool => ∑ j : Fin n, u j * signReal b j = 0)).card ≤
      Nat.choose S.card (S.card / 2) * 2 ^ (n - S.card) := by
  classical
  intro S
  let eSplit : (Fin n → Bool) ≃ ({j : Fin n // j ∈ S} → Bool) × ({j : Fin n // j ∉ S} → Bool) :=
    { toFun := fun b => (fun j => b j.1, fun j => b j.1)
      invFun := fun p j => if hj : j ∈ S then p.1 ⟨j, hj⟩ else p.2 ⟨j, hj⟩
      left_inv := fun b => by funext j; dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨p₁, p₂⟩ => by
        apply Prod.ext
        · funext j; simp [dif_pos j.2]
        · funext j; simp [dif_neg j.2] }
  let uS : {j : Fin n // j ∈ S} → ℝ := fun j => u j.1
  have huS : ∀ j : {j : Fin n // j ∈ S}, uS j ≠ 0 := fun j => (Finset.mem_filter.mp j.2).2
  have hsum_eq : ∀ b : Fin n → Bool,
      ∑ j : Fin n, u j * signReal b j = ∑ j : {j : Fin n // j ∈ S}, uS j * signReal (fun k : {j // j ∈ S} => b k.1) j := by
    intro b
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j ∈ S)]
    have hnot : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ∉ S), u j * signReal b j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hjnot : j ∉ S := (Finset.mem_filter.mp hj).2
      have huj0 : u j = 0 := by
        by_contra hne
        exact hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      rw [huj0, zero_mul]
    rw [hnot, add_zero]
    symm
    refine Finset.sum_nbij (fun j : {j : Fin n // j ∈ S} => j.1) ?_ ?_ ?_ ?_
    · intro j _; simp [j.2]
    · intro j₁ _ j₂ _ h; exact Subtype.ext h
    · intro j hj; exact ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  let A_S := Finset.univ.filter (fun b : {j : Fin n // j ∈ S} → Bool => ∑ j, uS j * signReal b j = 0)
  have hsub : (Finset.univ.filter (fun b : Fin n → Bool => ∑ j : Fin n, u j * signReal b j = 0)).image eSplit ⊆
      A_S ×ˢ (Finset.univ : Finset ({j : Fin n // j ∉ S} → Bool)) := by
    intro p hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
    rw [Finset.mem_product]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
    change ∑ j, uS j * signReal (fun k : {j // j ∈ S} => b k.1) j = 0
    rw [← hsum_eq b]
    exact (Finset.mem_filter.mp hb).2
  have hcard1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ eSplit.injective, Finset.card_product,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin] at hcard1
  have hLO := card_zero_dot_signReal_le uS huS
  rw [Fintype.card_coe] at hLO
  exact le_trans hcard1 (Nat.mul_le_mul_right _ hLO)

private lemma choose_two_mul_succ (k : ℕ) :
    Nat.choose (2 * (k + 1)) (k + 1) * (k + 1) = 2 * (2 * k + 1) * Nat.choose (2 * k) k := by
  have h1 : Nat.choose (2 * k + 2) (k + 1) * (k + 1) = (2 * k + 2) * Nat.choose (2 * k + 1) k := by
    have := Nat.add_one_mul_choose_eq (2 * k + 1) k
    linarith
  have h2 : Nat.choose (2 * k + 1) k * (k + 1) = (2 * k + 1) * Nat.choose (2 * k) k := by
    have hsym : Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 1) (k + 1) := by
      have := (Nat.choose_symm (show k ≤ 2 * k + 1 by omega)).symm
      have hsub : 2 * k + 1 - k = k + 1 := by omega
      rwa [hsub] at this
    rw [hsym]
    have := Nat.add_one_mul_choose_eq (2 * k) k
    linarith
  have h3 : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [h3]
  have hmul : (Nat.choose (2 * k + 2) (k + 1) * (k + 1)) * (k + 1) =
      (2 * (2 * k + 1) * Nat.choose (2 * k) k) * (k + 1) := by
    calc (Nat.choose (2 * k + 2) (k + 1) * (k + 1)) * (k + 1)
        = (2 * k + 2) * (Nat.choose (2 * k + 1) k * (k + 1)) := by rw [h1]; ring
      _ = (2 * k + 2) * ((2 * k + 1) * Nat.choose (2 * k) k) := by rw [h2]
      _ = (2 * (2 * k + 1) * Nat.choose (2 * k) k) * (k + 1) := by ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) hmul

private lemma choose_two_mul_eq_two_mul_odd (k : ℕ) :
    Nat.choose (2 * k + 2) (k + 1) = 2 * Nat.choose (2 * k + 1) k := by
  have h1 : Nat.choose (2 * k + 2) (k + 1) * (k + 1) = (2 * k + 2) * Nat.choose (2 * k + 1) k := by
    have := Nat.add_one_mul_choose_eq (2 * k + 1) k
    linarith
  have h2 : (2 * k + 2) * Nat.choose (2 * k + 1) k = (2 * Nat.choose (2 * k + 1) k) * (k + 1) := by ring
  rw [h2] at h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) h1

private lemma central_choose_even_sq_bound :
    ∀ k : ℕ, ((Nat.choose (2 * k) k : ℝ) / (2 : ℝ) ^ (2 * k)) ^ 2 * (2 * (k : ℝ) + 1) ≤ 1 := by
  intro k
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hrec : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) / (2 : ℝ) ^ (2 * (k + 1)) =
        ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * ((Nat.choose (2 * k) k : ℝ) / (2 : ℝ) ^ (2 * k)) := by
      have hc : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) * ((k : ℝ) + 1) =
          2 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by
        exact_mod_cast choose_two_mul_succ k
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have h2k : (2 : ℝ) ^ (2 * (k + 1)) = 4 * (2 : ℝ) ^ (2 * k) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
      rw [h2k]
      have h2k_ne : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
      have h2k2 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      linarith
    rw [hrec]
    push_cast
    have h2k1_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    have h2k2_pos : (0 : ℝ) < 2 * (k : ℝ) + 2 := by positivity
    have hstep : ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 * (2 * ((k : ℝ) + 1) + 1) ≤
        2 * (k : ℝ) + 1 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos h2k2_pos)]
      nlinarith
    have hsq_nn : 0 ≤ ((Nat.choose (2 * k) k : ℝ) / (2 : ℝ) ^ (2 * k)) ^ 2 := sq_nonneg _
    calc (((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * ((Nat.choose (2 * k) k : ℝ) / (2 : ℝ) ^ (2 * k))) ^ 2 *
          (2 * ((k : ℝ) + 1) + 1)
        = (((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 * (2 * ((k : ℝ) + 1) + 1)) *
          ((Nat.choose (2 * k) k : ℝ) / (2 : ℝ) ^ (2 * k)) ^ 2 := by ring
      _ ≤ (2 * (k : ℝ) + 1) * ((Nat.choose (2 * k) k : ℝ) / (2 : ℝ) ^ (2 * k)) ^ 2 :=
          mul_le_mul_of_nonneg_right hstep hsq_nn
      _ = ((Nat.choose (2 * k) k : ℝ) / (2 : ℝ) ^ (2 * k)) ^ 2 * (2 * (k : ℝ) + 1) := by ring
      _ ≤ 1 := ih

private lemma central_choose_div_pow_le_inv_sqrt (m : ℕ) :
    (Nat.choose m (m / 2) : ℝ) / (2 : ℝ) ^ m ≤ 1 / Real.sqrt ((m : ℝ) + 1) := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hdiv : (k + k) / 2 = k := by omega
    have h2k : k + k = 2 * k := by omega
    rw [hdiv, h2k]
    have hsq := central_choose_even_sq_bound k
    have hpos : (0 : ℝ) < Real.sqrt ((2 * k : ℕ) + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [le_div_iff₀ hpos]
    have hnn : 0 ≤ (Nat.choose (2 * k) k : ℝ) / (2 : ℝ) ^ (2 * k) * Real.sqrt ((2 * k : ℕ) + 1 : ℝ) := by
      positivity
    nlinarith [sq_nonneg ((Nat.choose (2 * k) k : ℝ) / (2 : ℝ) ^ (2 * k) * Real.sqrt ((2 * k : ℕ) + 1 : ℝ)),
      Real.sq_sqrt (show (0 : ℝ) ≤ (2 * k : ℕ) + 1 by positivity),
      show ((2 * k : ℕ) : ℝ) + 1 = 2 * (k : ℝ) + 1 by push_cast; ring]
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv]
    have heq : (Nat.choose (2 * k + 1) k : ℝ) / (2 : ℝ) ^ (2 * k + 1) =
        (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) / (2 : ℝ) ^ (2 * (k + 1)) := by
      have hc : (Nat.choose (2 * k + 2) (k + 1) : ℝ) = 2 * (Nat.choose (2 * k + 1) k : ℝ) := by
        exact_mod_cast choose_two_mul_eq_two_mul_odd k
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ, show (2 * k + 1) + 1 = 2 * k + 2 by omega, hc]
      ring
    rw [heq]
    have hsq := central_choose_even_sq_bound (k + 1)
    have hle1 : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) / (2 : ℝ) ^ (2 * (k + 1)) ≤
        1 / Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) + 1) := by
      have hpos : (0 : ℝ) < Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      rw [le_div_iff₀ hpos]
      have hnn : 0 ≤ (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) / (2 : ℝ) ^ (2 * (k + 1)) *
          Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) + 1) := by positivity
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) + 1 by positivity)]
    refine hle1.trans ?_
    apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
    apply Real.sqrt_le_sqrt
    push_cast
    linarith

private lemma central_choose_div_pow_antitone_step (m : ℕ) :
    (Nat.choose (m + 1) ((m + 1) / 2) : ℝ) / (2 : ℝ) ^ (m + 1) ≤
      (Nat.choose m (m / 2) : ℝ) / (2 : ℝ) ^ m := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by omega
    rw [h2k, show (2 * k + 1) / 2 = k by omega, show (2 * k) / 2 = k by omega]
    have hrec : (Nat.choose (2 * k + 1) k : ℝ) * ((k : ℝ) + 1) =
        (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by
      have hsym : Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 1) (k + 1) := by
        have := (Nat.choose_symm (show k ≤ 2 * k + 1 by omega)).symm
        have hsub : 2 * k + 1 - k = k + 1 := by omega
        rwa [hsub] at this
      have hnat : Nat.choose (2 * k + 1) k * (k + 1) = (2 * k + 1) * Nat.choose (2 * k) k := by
        rw [hsym]
        have := Nat.add_one_mul_choose_eq (2 * k) k
        linarith
      exact_mod_cast hnat
    rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.choose (2 * k) k),
      show (0 : ℝ) < (2 : ℝ) ^ (2 * k) by positivity]
  · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega]
    have hc : (Nat.choose (2 * k + 2) (k + 1) : ℝ) = 2 * (Nat.choose (2 * k + 1) k : ℝ) := by
      exact_mod_cast choose_two_mul_eq_two_mul_odd k
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, hc, show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ]
    apply le_of_eq
    ring

private lemma central_choose_div_pow_le_three_eighths {m : ℕ} (hm : 4 ≤ m) :
    (Nat.choose m (m / 2) : ℝ) / (2 : ℝ) ^ m ≤ 3 / 8 := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h42 : Nat.choose 4 2 = 6 := by decide
    rw [show 4 / 2 = 2 by omega, h42]
    norm_num
  | succ k hk ih =>
    exact (central_choose_div_pow_antitone_step k).trans ih

private lemma choose_le_hundred_pow_mul_101 (n k : ℕ) (hkn : k ≤ n) :
    (Nat.choose n k : ℝ) ≤ (100 : ℝ) ^ k * (101 / 100 : ℝ) ^ n := by
  have hbinom : ((101 / 100 : ℝ)) ^ n =
      ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * (1 / 100 : ℝ) ^ j := by
    have h1 : (101 / 100 : ℝ) = 1 / 100 + 1 := by norm_num
    rw [h1, add_pow]
    apply Finset.sum_congr rfl
    intro j _
    simp [mul_comm]
  have hterm : (Nat.choose n k : ℝ) * (1 / 100 : ℝ) ^ k ≤ (101 / 100 : ℝ) ^ n := by
    rw [hbinom]
    exact Finset.single_le_sum (f := fun j => (Nat.choose n j : ℝ) * (1 / 100 : ℝ) ^ j)
      (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
  have h100 : (100 : ℝ) ^ k * (1 / 100 : ℝ) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  calc (Nat.choose n k : ℝ) = (100 : ℝ) ^ k * ((Nat.choose n k : ℝ) * (1 / 100 : ℝ) ^ k) := by
        rw [← mul_assoc, mul_comm ((100 : ℝ) ^ k), mul_assoc, h100, mul_one]
    _ ≤ (100 : ℝ) ^ k * (101 / 100 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left hterm (by positivity)

private lemma hundred_le_101_pow_2500 : (100 : ℝ) ≤ (101 / 100 : ℝ) ^ 2500 := by
  have h500 : (6 : ℝ) ≤ (101 / 100 : ℝ) ^ 500 := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ (1 / 100 : ℝ) by norm_num) 500
    have h1 : (1 : ℝ) + 1 / 100 = 101 / 100 := by norm_num
    rw [h1] at hb
    norm_num at hb
    linarith
  calc (100 : ℝ) ≤ (6 : ℝ) ^ 5 := by norm_num
    _ ≤ ((101 / 100 : ℝ) ^ 500) ^ 5 := pow_le_pow_left₀ (by norm_num) h500 5
    _ = (101 / 100 : ℝ) ^ 2500 := by rw [← pow_mul]

private lemma choose_prod_three_eighths_le {n m : ℕ} (hm4 : 4 ≤ m) (hmn : 2500 * m ≤ n) :
    (Nat.choose n m : ℝ) * (Nat.choose n (m - 1) : ℝ) * (3 / 8 : ℝ) ^ (n - m + 1) ≤
      (2 / 5 : ℝ) ^ n := by
  have hpow100 : (100 : ℝ) ^ m ≤ (101 / 100 : ℝ) ^ n := by
    calc (100 : ℝ) ^ m ≤ ((101 / 100 : ℝ) ^ 2500) ^ m :=
          pow_le_pow_left₀ (by norm_num) hundred_le_101_pow_2500 m
      _ = (101 / 100 : ℝ) ^ (2500 * m) := by rw [← pow_mul]
      _ ≤ (101 / 100 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hmn
  have hch_m : (Nat.choose n m : ℝ) ≤ (101 / 100 : ℝ) ^ (2 * n) := by
    calc (Nat.choose n m : ℝ) ≤ (100 : ℝ) ^ m * (101 / 100 : ℝ) ^ n :=
          choose_le_hundred_pow_mul_101 n m (by omega)
      _ ≤ (101 / 100 : ℝ) ^ n * (101 / 100 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hpow100 (by positivity)
      _ = (101 / 100 : ℝ) ^ (2 * n) := by rw [← pow_add, two_mul]
  have hch_m1 : (Nat.choose n (m - 1) : ℝ) ≤ (101 / 100 : ℝ) ^ (2 * n) := by
    have hpow100' : (100 : ℝ) ^ (m - 1) ≤ (100 : ℝ) ^ m :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc (Nat.choose n (m - 1) : ℝ) ≤ (100 : ℝ) ^ (m - 1) * (101 / 100 : ℝ) ^ n :=
          choose_le_hundred_pow_mul_101 n (m - 1) (by omega)
      _ ≤ (101 / 100 : ℝ) ^ n * (101 / 100 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right (hpow100'.trans hpow100) (by positivity)
      _ = (101 / 100 : ℝ) ^ (2 * n) := by rw [← pow_add, two_mul]
  have h38 : (3 / 8 : ℝ) ^ (n - m + 1) ≤ (101 / 100 : ℝ) ^ n * (3 / 8 : ℝ) ^ n := by
    have hexp : n - m + 1 + (m - 1) = n := by omega
    have hpow_n : (3 / 8 : ℝ) ^ n = (3 / 8 : ℝ) ^ (n - m + 1) * (3 / 8 : ℝ) ^ (m - 1) := by
      rw [← pow_add, hexp]
    have hcancel : (8 / 3 : ℝ) ^ (m - 1) * (3 / 8 : ℝ) ^ (m - 1) = 1 := by
      rw [← mul_pow]; norm_num
    have hmul : (3 / 8 : ℝ) ^ (n - m + 1) = (8 / 3 : ℝ) ^ (m - 1) * (3 / 8 : ℝ) ^ n := by
      rw [hpow_n]
      calc (3 / 8 : ℝ) ^ (n - m + 1)
          = (3 / 8 : ℝ) ^ (n - m + 1) * ((8 / 3 : ℝ) ^ (m - 1) * (3 / 8 : ℝ) ^ (m - 1)) := by
            rw [hcancel, mul_one]
        _ = (8 / 3 : ℝ) ^ (m - 1) * ((3 / 8 : ℝ) ^ (n - m + 1) * (3 / 8 : ℝ) ^ (m - 1)) := by ring
    rw [hmul]
    have h83 : (8 / 3 : ℝ) ^ (m - 1) ≤ (101 / 100 : ℝ) ^ n := by
      calc (8 / 3 : ℝ) ^ (m - 1) ≤ (100 : ℝ) ^ (m - 1) :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) (m - 1)
        _ ≤ (100 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ (101 / 100 : ℝ) ^ n := hpow100
    exact mul_le_mul_of_nonneg_right h83 (by positivity)
  have hbase : (101 / 100 : ℝ) ^ 5 * (3 / 8 : ℝ) ≤ 2 / 5 := by norm_num
  have h5n : (101 / 100 : ℝ) ^ (2 * n) * (101 / 100 : ℝ) ^ (2 * n) * (101 / 100 : ℝ) ^ n =
      ((101 / 100 : ℝ) ^ 5) ^ n := by
    rw [← pow_add, ← pow_add, ← pow_mul, show 2 * n + 2 * n + n = 5 * n by omega]
  calc (Nat.choose n m : ℝ) * (Nat.choose n (m - 1) : ℝ) * (3 / 8 : ℝ) ^ (n - m + 1)
      ≤ ((101 / 100 : ℝ) ^ (2 * n) * (101 / 100 : ℝ) ^ (2 * n)) *
        ((101 / 100 : ℝ) ^ n * (3 / 8 : ℝ) ^ n) :=
        mul_le_mul (mul_le_mul hch_m hch_m1 (Nat.cast_nonneg _) (by positivity)) h38
          (by positivity) (by positivity)
    _ = ((101 / 100 : ℝ) ^ (2 * n) * (101 / 100 : ℝ) ^ (2 * n) * (101 / 100 : ℝ) ^ n) *
        (3 / 8 : ℝ) ^ n := by ring
    _ = ((101 / 100 : ℝ) ^ 5 * (3 / 8 : ℝ)) ^ n := by rw [h5n, ← mul_pow]
    _ ≤ (2 / 5 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hbase n

private def signMatReal {n : ℕ} (X : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => signReal (X i) j

private lemma no_min_support_three {n : ℕ} (hn : 1 ≤ n) (X : Fin n → Fin n → Bool)
    (a : Fin n → ℝ) (hker : (signMatReal X).mulVec a = 0)
    (hcard : (Finset.univ.filter (fun j : Fin n => a j ≠ 0)).card = 3) :
    ∃ a' : Fin n → ℝ, a' ≠ 0 ∧ (signMatReal X).mulVec a' = 0 ∧
      (Finset.univ.filter (fun j : Fin n => a' j ≠ 0)).card = 2 := by
  classical
  set S := Finset.univ.filter (fun j : Fin n => a j ≠ 0)
  rw [Finset.card_eq_three] at hcard
  obtain ⟨j₁, j₂, j₃, h12, h13, h23, hSeq⟩ := hcard
  have hj1S : j₁ ∈ S := by rw [hSeq]; simp
  have hj2S : j₂ ∈ S := by rw [hSeq]; simp
  have hj3S : j₃ ∈ S := by rw [hSeq]; simp
  have ha1 : a j₁ ≠ 0 := (Finset.mem_filter.mp hj1S).2
  have ha2 : a j₂ ≠ 0 := (Finset.mem_filter.mp hj2S).2
  have ha3 : a j₃ ≠ 0 := (Finset.mem_filter.mp hj3S).2
  have hrow_eq : ∀ i : Fin n,
      signReal (X i) j₁ * a j₁ + signReal (X i) j₂ * a j₂ + signReal (X i) j₃ * a j₃ = 0 := by
    intro i
    have hi := congrFun hker i
    simp only [signMatReal, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
    rw [← Finset.sum_subset (Finset.subset_univ S)] at hi
    · rw [hSeq] at hi
      simp only [Finset.sum_insert (show j₁ ∉ ({j₂, j₃} : Finset (Fin n)) by simp [h12, h13]),
        Finset.sum_insert (show j₂ ∉ ({j₃} : Finset (Fin n)) by simp [h23]),
        Finset.sum_singleton] at hi
      linarith
    · intro j _ hjS
      have haj : a j = 0 := by
        by_contra hne
        exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      rw [haj, mul_zero]
  let i₀ : Fin n := ⟨0, by omega⟩
  set c₁ : ℝ := signReal (X i₀) j₁ * a j₁
  set c₂ : ℝ := signReal (X i₀) j₂ * a j₂
  set c₃ : ℝ := signReal (X i₀) j₃ * a j₃
  have hc1 : c₁ ≠ 0 := mul_ne_zero (signReal_ne_zero (X i₀) j₁) ha1
  have hc2 : c₂ ≠ 0 := mul_ne_zero (signReal_ne_zero (X i₀) j₂) ha2
  have hc3 : c₃ ≠ 0 := mul_ne_zero (signReal_ne_zero (X i₀) j₃) ha3
  have hc_sum : c₁ + c₂ + c₃ = 0 := hrow_eq i₀
  have hrel : ∀ i : Fin n,
      signReal (X i) j₁ * signReal (X i₀) j₁ = signReal (X i) j₂ * signReal (X i₀) j₂ := by
    intro i
    have hi := hrow_eq i
    have hsq1 : signReal (X i₀) j₁ * signReal (X i₀) j₁ = 1 := by
      cases h : X i₀ j₁ <;> simp [signReal, h]
    have hsq2 : signReal (X i₀) j₂ * signReal (X i₀) j₂ = 1 := by
      cases h : X i₀ j₂ <;> simp [signReal, h]
    have hsq3 : signReal (X i₀) j₃ * signReal (X i₀) j₃ = 1 := by
      cases h : X i₀ j₃ <;> simp [signReal, h]
    set s₁ : ℝ := signReal (X i) j₁ * signReal (X i₀) j₁
    set s₂ : ℝ := signReal (X i) j₂ * signReal (X i₀) j₂
    set s₃ : ℝ := signReal (X i) j₃ * signReal (X i₀) j₃
    have hs_eq : s₁ * c₁ + s₂ * c₂ + s₃ * c₃ = 0 := by
      have h1 : s₁ * c₁ = signReal (X i) j₁ * a j₁ := by
        dsimp only [s₁, c₁]
        calc signReal (X i) j₁ * signReal (X i₀) j₁ * (signReal (X i₀) j₁ * a j₁)
            = signReal (X i) j₁ * (signReal (X i₀) j₁ * signReal (X i₀) j₁) * a j₁ := by ring
          _ = signReal (X i) j₁ * a j₁ := by rw [hsq1, mul_one]
      have h2 : s₂ * c₂ = signReal (X i) j₂ * a j₂ := by
        dsimp only [s₂, c₂]
        calc signReal (X i) j₂ * signReal (X i₀) j₂ * (signReal (X i₀) j₂ * a j₂)
            = signReal (X i) j₂ * (signReal (X i₀) j₂ * signReal (X i₀) j₂) * a j₂ := by ring
          _ = signReal (X i) j₂ * a j₂ := by rw [hsq2, mul_one]
      have h3 : s₃ * c₃ = signReal (X i) j₃ * a j₃ := by
        dsimp only [s₃, c₃]
        calc signReal (X i) j₃ * signReal (X i₀) j₃ * (signReal (X i₀) j₃ * a j₃)
            = signReal (X i) j₃ * (signReal (X i₀) j₃ * signReal (X i₀) j₃) * a j₃ := by ring
          _ = signReal (X i) j₃ * a j₃ := by rw [hsq3, mul_one]
      linarith
    have hpm : ∀ a b : Bool, (if a then (1 : ℝ) else -1) * (if b then 1 else -1) = 1 ∨
        (if a then (1 : ℝ) else -1) * (if b then 1 else -1) = -1 := by
      intro a b; cases a <;> cases b <;> norm_num
    have hs1 : s₁ = 1 ∨ s₁ = -1 := hpm (X i j₁) (X i₀ j₁)
    have hs2 : s₂ = 1 ∨ s₂ = -1 := hpm (X i j₂) (X i₀ j₂)
    have hs3 : s₃ = 1 ∨ s₃ = -1 := hpm (X i j₃) (X i₀ j₃)
    rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2 <;> rcases hs3 with h3 | h3
    · rw [h1, h2]
    · rw [h1, h2]
    · rw [h1, h2, h3] at hs_eq; exfalso; apply hc2; linarith
    · rw [h1, h2, h3] at hs_eq; exfalso; apply hc1; linarith
    · rw [h1, h2, h3] at hs_eq; exfalso; apply hc1; linarith
    · rw [h1, h2, h3] at hs_eq; exfalso; apply hc2; linarith
    · rw [h1, h2]
    · rw [h1, h2]
  let a' : Fin n → ℝ :=
    fun j => if j = j₁ then signReal (X i₀) j₁ else if j = j₂ then -(signReal (X i₀) j₂) else 0
  have ha'_supp : Finset.univ.filter (fun j : Fin n => a' j ≠ 0) = {j₁, j₂} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, a']
    by_cases h1 : j = j₁
    · subst h1; simp [signReal_ne_zero]
    · by_cases h2 : j = j₂
      · subst h2; simp [h1, signReal_ne_zero]
      · simp [h1, h2]
  refine ⟨a', ?_, ?_, ?_⟩
  · intro h0
    have := congrFun h0 j₁
    simp [a', signReal_ne_zero] at this
  · funext i
    simp only [signMatReal, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← Finset.sum_subset (Finset.subset_univ ({j₁, j₂} : Finset (Fin n)))]
    · rw [Finset.sum_pair h12]
      simp only [a', ↓reduceIte, Ne.symm h12]
      linarith [hrel i]
    · intro j _ hj
      have hne1 : j ≠ j₁ := fun h => hj (by rw [h]; simp)
      have hne2 : j ≠ j₂ := fun h => hj (by rw [h]; simp)
      simp [a', hne1, hne2]
  · rw [ha'_supp, Finset.card_pair h12]

private def hasColPair {n : ℕ} (X : Fin n → Fin n → Bool) : Prop :=
  ∃ j₁ j₂ : Fin n, j₁ < j₂ ∧ ((∀ i : Fin n, X i j₁ = X i j₂) ∨ (∀ i : Fin n, X i j₁ = !(X i j₂)))

open Classical in
private lemma card_hasColPair_le (n : ℕ) :
    ((Finset.univ.filter (hasColPair (n := n))).card : ℝ) / (2 : ℝ) ^ (n * n) ≤
      (n : ℝ) ^ 2 * (2 : ℝ) ^ (-(n : ℝ)) := by
  by_cases hn : n = 0
  · subst hn
    have hemp : Finset.univ.filter (hasColPair (n := 0)) = ∅ := by
      ext X
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨j₁, _⟩
      exact j₁.elim0
    rw [hemp]
    simp
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    let pairs : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)
    have hpairs_card : 2 * pairs.card ≤ n * n := by
      let pairs' : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)
      have hdisj : Disjoint pairs pairs' := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        have hlt1 := (Finset.mem_filter.mp h1).2
        have hlt2 := (Finset.mem_filter.mp h2).2
        exact lt_asymm hlt1 hlt2
      have hcard_eq : pairs'.card = pairs.card := by
        have himg : pairs.image Prod.swap = pairs' := by
          ext ⟨a, b⟩
          simp only [pairs, pairs', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨x, y⟩, hxy, heq⟩
            cases heq; exact hxy
          · intro hba; exact ⟨(b, a), hba, rfl⟩
        rw [← himg, Finset.card_image_of_injective _ Prod.swap_injective]
      have hunion : (pairs ∪ pairs').card ≤ (Finset.univ : Finset (Fin n × Fin n)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      rw [Finset.card_union_of_disjoint hdisj, hcard_eq, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin] at hunion
      omega
    let fiber (p : Fin n × Fin n) (flip : Bool) : Finset (Fin n → Fin n → Bool) :=
      Finset.univ.filter (fun X => ∀ i : Fin n, X i p.2 = if flip then !(X i p.1) else X i p.1)
    have hfiber_card : ∀ (p : Fin n × Fin n) (hp : p.1 < p.2) (flip : Bool),
        (fiber p flip).card ≤ 2 ^ (n * (n - 1)) := by
      intro p hp flip
      have hne : p.1 ≠ p.2 := ne_of_lt hp
      let proj : (Fin n → Fin n → Bool) → (Fin n → {j : Fin n // j ≠ p.2} → Bool) :=
        fun X i j => X i j.1
      have hinj : Set.InjOn proj (fiber p flip : Set (Fin n → Fin n → Bool)) := by
        intro X₁ hX₁ X₂ hX₂ heq
        have h1 := (Finset.mem_filter.mp hX₁).2
        have h2 := (Finset.mem_filter.mp hX₂).2
        funext i j
        by_cases hj : j = p.2
        · subst hj
          have h1eq : X₁ i p.1 = X₂ i p.1 := congrFun (congrFun heq i) ⟨p.1, hne⟩
          rw [h1 i, h2 i, h1eq]
        · exact congrFun (congrFun heq i) ⟨j, hj⟩
      have hle := Finset.card_le_card_of_injOn proj (fun _ _ => Finset.mem_univ _) hinj
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
        Fintype.card_fin, ← pow_mul] at hle
      simpa [mul_comm] using hle
    have hsub : Finset.univ.filter (hasColPair (n := n)) ⊆
        pairs.biUnion (fun p => fiber p false ∪ fiber p true) := by
      intro X hX
      obtain ⟨j₁, j₂, hlt, hcase⟩ := (Finset.mem_filter.mp hX).2
      rw [Finset.mem_biUnion]
      refine ⟨(j₁, j₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Finset.mem_union.mpr ?_⟩
      rcases hcase with hEq | hNeg
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by simp [hEq i]⟩
      · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
          have := congrArg Bool.not (hNeg i)
          simpa using this.symm⟩
    have hcard_nat : (Finset.univ.filter (hasColPair (n := n))).card ≤
        2 * pairs.card * 2 ^ (n * (n - 1)) := by
      calc (Finset.univ.filter (hasColPair (n := n))).card
          ≤ (pairs.biUnion (fun p => fiber p false ∪ fiber p true)).card := Finset.card_le_card hsub
        _ ≤ ∑ p ∈ pairs, (fiber p false ∪ fiber p true).card := Finset.card_biUnion_le
        _ ≤ ∑ p ∈ pairs, (2 * 2 ^ (n * (n - 1))) := by
            apply Finset.sum_le_sum
            intro p hp
            have hlt := (Finset.mem_filter.mp hp).2
            have hu := Finset.card_union_le (fiber p false) (fiber p true)
            have h1 := hfiber_card p hlt false
            have h2 := hfiber_card p hlt true
            omega
        _ = pairs.card * (2 * 2 ^ (n * (n - 1))) := by rw [Finset.sum_const, smul_eq_mul]
        _ = 2 * pairs.card * 2 ^ (n * (n - 1)) := by ring
    have hcard_le_n2 : (Finset.univ.filter (hasColPair (n := n))).card ≤ n * n * 2 ^ (n * (n - 1)) :=
      le_trans hcard_nat (Nat.mul_le_mul_right _ hpairs_card)
    have hcast : ((Finset.univ.filter (hasColPair (n := n))).card : ℝ) ≤
        (n : ℝ) ^ 2 * (2 : ℝ) ^ (n * (n - 1)) := by
      have : ((Finset.univ.filter (hasColPair (n := n))).card : ℝ) ≤
          ((n * n * 2 ^ (n * (n - 1)) : ℕ) : ℝ) := by exact_mod_cast hcard_le_n2
      simpa [pow_two] using this
    have hexp : n * (n - 1) + n = n * n := by
      cases n with
      | zero => omega
      | succ k => simp [Nat.mul_succ]
    have hpow_div : (2 : ℝ) ^ (n * (n - 1)) / (2 : ℝ) ^ (n * n) = (2 : ℝ) ^ (-(n : ℝ)) := by
      rw [show (2 : ℝ) ^ (n * n) = (2 : ℝ) ^ (n * (n - 1) + n) by rw [hexp], pow_add,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      have hpos1 : (2 : ℝ) ^ (n * (n - 1)) ≠ 0 := by positivity
      have hpos2 : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp
    calc ((Finset.univ.filter (hasColPair (n := n))).card : ℝ) / (2 : ℝ) ^ (n * n)
        ≤ ((n : ℝ) ^ 2 * (2 : ℝ) ^ (n * (n - 1))) / (2 : ℝ) ^ (n * n) :=
          div_le_div_of_nonneg_right hcast (by positivity)
      _ = (n : ℝ) ^ 2 * ((2 : ℝ) ^ (n * (n - 1)) / (2 : ℝ) ^ (n * n)) := by ring
      _ = (n : ℝ) ^ 2 * (2 : ℝ) ^ (-(n : ℝ)) := by rw [hpow_div]

private def subSignMat {n : ℕ} (X : Fin n → Fin n → Bool)
    (R S : Finset (Fin n)) : Matrix {i : Fin n // i ∈ R} {j : Fin n // j ∈ S} ℝ :=
  Matrix.of fun i j => signReal (X i.1) j.1

private def goodSR {n : ℕ} (S R : Finset (Fin n)) (X : Fin n → Fin n → Bool) : Prop :=
  ∃ u : {j : Fin n // j ∈ S} → ℝ,
    (∀ j, u j ≠ 0) ∧
    Module.finrank ℝ (LinearMap.ker (subSignMat X R S).mulVecLin) = 1 ∧
    (subSignMat X R S).mulVec u = 0 ∧
    ∀ i : {i : Fin n // i ∉ R}, ∑ j : {j : Fin n // j ∈ S}, u j * signReal (X i.1) j.1 = 0

private lemma exists_SR_of_min_support {n m : ℕ} (hm4 : 4 ≤ m)
    (X : Fin n → Fin n → Bool) (a : Fin n → ℝ)
    (hker : (signMatReal X).mulVec a = 0)
    (hsupp_card : (Finset.univ.filter (fun j : Fin n => a j ≠ 0)).card = m)
    (hmin : ∀ a' : Fin n → ℝ, a' ≠ 0 → (signMatReal X).mulVec a' = 0 →
      m ≤ (Finset.univ.filter (fun j : Fin n => a' j ≠ 0)).card) :
    ∃ R : Finset (Fin n), R.card = m - 1 ∧
      goodSR (Finset.univ.filter (fun j : Fin n => a j ≠ 0)) R X := by
  classical
  set S := Finset.univ.filter (fun j : Fin n => a j ≠ 0)
  let B : Matrix (Fin n) {j : Fin n // j ∈ S} ℝ :=
    Matrix.of fun i j => signReal (X i) j.1
  let u : {j : Fin n // j ∈ S} → ℝ := fun j => a j.1
  have hu_nz : ∀ j, u j ≠ 0 := fun j => (Finset.mem_filter.mp j.2).2
  have hu_ker : B.mulVec u = 0 := by
    funext i
    have hi := congrFun hker i
    simp only [signMatReal, B, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi ⊢
    rw [← Finset.sum_subset (Finset.subset_univ S)] at hi
    · rw [← hi]
      refine Finset.sum_nbij (fun j : {j : Fin n // j ∈ S} => j.1) ?_ ?_ ?_ ?_
      · intro j _; exact j.2
      · intro j₁ _ j₂ _ h; exact Subtype.ext h
      · intro j hj; exact ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    · intro j _ hjS
      have haj : a j = 0 := by
        by_contra hne
        exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      rw [haj, mul_zero]
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j₀, hj₀S⟩ := hS_ne
  -- Show ker B = span {u}, hence finrank (ker B) = 1
  have hker_span : LinearMap.ker B.mulVecLin = Submodule.span ℝ ({u} : Set ({j : Fin n // j ∈ S} → ℝ)) := by
    apply le_antisymm
    · intro v hv
      rw [Submodule.mem_span_singleton]
      let c : ℝ := v ⟨j₀, hj₀S⟩ / u ⟨j₀, hj₀S⟩
      refine ⟨c, ?_⟩
      let w : {j : Fin n // j ∈ S} → ℝ := v - c • u
      let w' : Fin n → ℝ := fun j => if hj : j ∈ S then w ⟨j, hj⟩ else 0
      have hw'_ker : (signMatReal X).mulVec w' = 0 := by
        have hw_ker : B.mulVec w = 0 := by
          have hv0 : B.mulVec v = 0 := LinearMap.mem_ker.mp hv
          change B.mulVec (v - c • u) = 0
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hv0, hu_ker, smul_zero, sub_self]
        funext i
        have hi := congrFun hw_ker i
        rw [← hi]
        simp only [signMatReal, B, Matrix.mulVec, dotProduct, Matrix.of_apply]
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · symm
          refine Finset.sum_nbij (fun j : {j : Fin n // j ∈ S} => j.1) ?_ ?_ ?_ ?_
          · intro j _; exact j.2
          · intro j₁ _ j₂ _ h; exact Subtype.ext h
          · intro j hj; exact ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩
          · intro j _; simp [w', dif_pos j.2]
        · intro j _ hjS
          simp [w', dif_neg hjS]
      have hw'_zero : w' = 0 := by
        by_contra hne
        have hle := hmin w' hne hw'_ker
        have hsub : Finset.univ.filter (fun j : Fin n => w' j ≠ 0) ⊆ S.erase j₀ := by
          intro j hj
          have hwj : w' j ≠ 0 := (Finset.mem_filter.mp hj).2
          have hjS : j ∈ S := by
            by_contra hnot; exact hwj (by simp [w', dif_neg hnot])
          refine Finset.mem_erase.mpr ⟨?_, hjS⟩
          intro hjj0
          apply hwj
          rw [hjj0]
          simp only [w', dif_pos hj₀S, w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c]
          rw [div_mul_cancel₀ _ (hu_nz ⟨j₀, hj₀S⟩), sub_self]
        have hlt : (Finset.univ.filter (fun j : Fin n => w' j ≠ 0)).card ≤ m - 1 := by
          have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hj₀S, hsupp_card] at this
          exact this
        omega
      funext j
      have hj0 : w' j.1 = 0 := congrFun hw'_zero j.1
      simp only [w', dif_pos j.2, w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj0
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      exact hu_ker
  have hu_ne0 : u ≠ 0 := fun h0 => hu_nz ⟨j₀, hj₀S⟩ (congrFun h0 ⟨j₀, hj₀S⟩)
  have hker_dim : Module.finrank ℝ (LinearMap.ker B.mulVecLin) = 1 := by
    rw [hker_span, finrank_span_singleton hu_ne0]
  have hB_rank : B.rank = m - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hsupp_card, hker_dim] at hrn
    unfold Matrix.rank
    omega
  have hBt_rank : B.transpose.rank = m - 1 := by
    rw [Matrix.rank_transpose, hB_rank]
  -- Row space of B has dimension m - 1; pick m - 1 linearly independent rows
  have hrow_span_eq : Submodule.span ℝ (Set.range (fun i : Fin n => B i)) =
      LinearMap.range B.transpose.mulVecLin := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      funext j
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply]
    · rintro _ ⟨c, rfl⟩
      have hsum : B.transpose.mulVecLin c = ∑ i : Fin n, c i • B i := by
        funext j
        simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply, Finset.sum_apply, mul_comm]
      rw [hsum]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent ℝ (Set.range (fun i : Fin n => B i))
  haveI : Finite t := Set.Finite.to_subtype ((Set.finite_range _).subset ht_sub)
  haveI : Fintype t := Fintype.ofFinite t
  have ht_card : Fintype.card t = m - 1 := by
    have h1 := finrank_span_eq_card ht_li
    rw [Subtype.range_coe, ht_span, hrow_span_eq] at h1
    exact h1.symm.trans hBt_rank
  have hpick : ∀ x : t, ∃ i : Fin n, B i = x.1 := fun x => ht_sub x.2
  choose rowIdx hrowIdx using hpick
  have hrowIdx_inj : Function.Injective rowIdx := by
    intro x₁ x₂ h
    apply Subtype.ext
    rw [← hrowIdx x₁, ← hrowIdx x₂, h]
  let R : Finset (Fin n) := Finset.univ.image rowIdx
  have hR_card : R.card = m - 1 := by
    rw [Finset.card_image_of_injective _ hrowIdx_inj, Finset.card_univ, ht_card]
  have hR_li : LinearIndependent ℝ (fun i : {i : Fin n // i ∈ R} => subSignMat X R S i) := by
    let eR : t ≃ {i : Fin n // i ∈ R} :=
      { toFun := fun x => ⟨rowIdx x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
        invFun := fun i => Classical.choose (Finset.mem_image.mp i.2)
        left_inv := fun x => hrowIdx_inj (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem _ (Finset.mem_univ x)))).2
        right_inv := fun i => Subtype.ext (Classical.choose_spec (Finset.mem_image.mp i.2)).2 }
    have hcomp : (fun i : {i : Fin n // i ∈ R} => subSignMat X R S i) ∘ eR = (fun x : t => x.1) := by
      funext x
      exact hrowIdx x
    have hcomp' : (fun i : {i : Fin n // i ∈ R} => subSignMat X R S i) = (fun x : t => x.1) ∘ eR.symm := by
      funext i
      have h1 := congrFun hcomp (eR.symm i)
      simpa using h1
    rw [hcomp']
    exact ht_li.comp eR.symm eR.symm.injective
  have hBRS_rank : (subSignMat X R S).rank = m - 1 := by
    rw [← Matrix.rank_transpose]
    have hrange_eq : LinearMap.range (subSignMat X R S).transpose.mulVecLin =
        Submodule.span ℝ (Set.range (fun i : {i : Fin n // i ∈ R} => subSignMat X R S i)) := by
      apply le_antisymm
      · rintro _ ⟨c, rfl⟩
        have hsum : (subSignMat X R S).transpose.mulVecLin c =
            ∑ i : {i : Fin n // i ∈ R}, c i • subSignMat X R S i := by
          funext j
          simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply, Finset.sum_apply, mul_comm]
        rw [hsum]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        refine ⟨Pi.single i 1, ?_⟩
        funext j
        simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply]
    unfold Matrix.rank
    rw [hrange_eq, finrank_span_eq_card hR_li, Fintype.card_coe, hR_card]
  have hBRS_ker_dim : Module.finrank ℝ (LinearMap.ker (subSignMat X R S).mulVecLin) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (subSignMat X R S).mulVecLin
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hsupp_card] at hrn
    have hr : Module.finrank ℝ (LinearMap.range (subSignMat X R S).mulVecLin) = m - 1 := hBRS_rank
    omega
  refine ⟨R, hR_card, u, hu_nz, hBRS_ker_dim, ?_, ?_⟩
  · funext i
    exact congrFun hu_ker i.1
  · intro i
    have hi := congrFun hu_ker i.1
    simpa [B, Matrix.mulVec, dotProduct, mul_comm] using hi

open Classical in
private lemma card_goodSR_le {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (S R : Finset (Fin n)) (hS : S.card = m) (hR : R.card = m - 1) :
    ((Finset.univ.filter (goodSR S R)).card : ℝ) / (2 : ℝ) ^ (n * n) ≤
      ((Nat.choose m (m / 2) : ℝ) / (2 : ℝ) ^ m) ^ (n - m + 1) := by
  let Out := Fin n → {j : Fin n // j ∉ S} → Bool
  let RS := {i : Fin n // i ∈ R} → {j : Fin n // j ∈ S} → Bool
  let Rem := {i : Fin n // i ∉ R} → {j : Fin n // j ∈ S} → Bool
  let eBlock : (Fin n → Fin n → Bool) ≃ Out × RS × Rem :=
    { toFun := fun X => (fun i j => X i j.1, fun i j => X i.1 j.1, fun i j => X i.1 j.1)
      invFun := fun ⟨out, rs, rem⟩ i j =>
        if hj : j ∈ S then
          if hi : i ∈ R then rs ⟨i, hi⟩ ⟨j, hj⟩ else rem ⟨i, hi⟩ ⟨j, hj⟩
        else out i ⟨j, hj⟩
      left_inv := fun X => by funext i j; dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨out, rs, rem⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · funext i j; simp [dif_neg j.2]
        · funext i j; simp [dif_pos j.2, dif_pos i.2]
        · funext i j; simp [dif_pos j.2, dif_neg i.2] }
  let matRS (rs : RS) : Matrix {i : Fin n // i ∈ R} {j : Fin n // j ∈ S} ℝ :=
    Matrix.of fun i j => signReal (rs i) j
  let hasCanon (rs : RS) : Prop :=
    ∃ u : {j : Fin n // j ∈ S} → ℝ,
      (∀ j, u j ≠ 0) ∧
      Module.finrank ℝ (LinearMap.ker (matRS rs).mulVecLin) = 1 ∧
      (matRS rs).mulVec u = 0
  let remFiber (rs : RS) : Finset Rem :=
    if h : hasCanon rs then
      let u₀ := Classical.choose h
      Finset.univ.filter (fun rem : Rem =>
        ∀ i : {i : Fin n // i ∉ R}, ∑ j : {j : Fin n // j ∈ S}, u₀ j * signReal (rem i) j = 0)
    else ∅
  have hrem_card : ∀ rs : RS, (remFiber rs).card ≤ (Nat.choose m (m / 2)) ^ (n - m + 1) := by
    intro rs
    dsimp only [remFiber]
    split_ifs with h
    · let u₀ := Classical.choose h
      have hu₀_nz : ∀ j, u₀ j ≠ 0 := (Classical.choose_spec h).1
      let rowSet : Finset ({j : Fin n // j ∈ S} → Bool) :=
        Finset.univ.filter (fun b => ∑ j : {j : Fin n // j ∈ S}, u₀ j * signReal b j = 0)
      have hrow_card : rowSet.card ≤ Nat.choose m (m / 2) := by
        have hlo := card_zero_dot_signReal_le u₀ hu₀_nz
        rwa [Fintype.card_coe, hS] at hlo
      have hpi : (Finset.univ.filter (fun rem : Rem =>
          ∀ i : {i : Fin n // i ∉ R}, ∑ j : {j : Fin n // j ∈ S}, u₀ j * signReal (rem i) j = 0)) =
          Fintype.piFinset (fun _ : {i : Fin n // i ∉ R} => rowSet) := by
        ext rem
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        simp only [Finset.mem_univ, true_and]
        constructor
        · intro hrem i; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrem i⟩
        · intro hrem i; exact (Finset.mem_filter.mp (hrem i)).2
      rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
        Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hR]
      have hexp : n - (m - 1) = n - m + 1 := by omega
      rw [hexp]
      exact Nat.pow_le_pow_left hrow_card _
    · simp
  let Target : Finset (Out × RS × Rem) :=
    (Finset.univ : Finset (Out × RS)).biUnion (fun p =>
      (remFiber p.2).image (fun rem => (p.1, p.2, rem)))
  have hsub : (Finset.univ.filter (goodSR S R)).image eBlock ⊆ Target := by
    intro t ht
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨u, hu_nz, hdim1, hker_u, hrem_u⟩ := (Finset.mem_filter.mp hX).2
    let rs : RS := fun i j => X i.1 j.1
    have hmat_eq : matRS rs = subSignMat X R S := rfl
    have hcan : hasCanon rs := ⟨u, hu_nz, by rwa [hmat_eq], by rwa [hmat_eq]⟩
    let u₀ := Classical.choose hcan
    have hu₀_spec := Classical.choose_spec hcan
    have hu₀_ker : u₀ ∈ LinearMap.ker (matRS rs).mulVecLin := hu₀_spec.2.2
    have hu_ker' : u ∈ LinearMap.ker (matRS rs).mulVecLin := hker_u
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j₀, hj₀S⟩ := hS_ne
    have hu_ne0 : u ≠ 0 := fun h0 => hu_nz ⟨j₀, hj₀S⟩ (congrFun h0 ⟨j₀, hj₀S⟩)
    have hspan_top : Submodule.span ℝ ({(⟨u, hu_ker'⟩ : LinearMap.ker (matRS rs).mulVecLin)} :
        Set (LinearMap.ker (matRS rs).mulVecLin)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_singleton (fun h0 => hu_ne0 (congrArg Subtype.val h0))]
      exact hu₀_spec.2.1.symm
    have hu₀_mem_span : (⟨u₀, hu₀_ker⟩ : LinearMap.ker (matRS rs).mulVecLin) ∈
        Submodule.span ℝ ({(⟨u, hu_ker'⟩ : LinearMap.ker (matRS rs).mulVecLin)} :
          Set (LinearMap.ker (matRS rs).mulVecLin)) := by
      rw [hspan_top]; trivial
    rw [Submodule.mem_span_singleton] at hu₀_mem_span
    obtain ⟨c, hc⟩ := hu₀_mem_span
    have hu₀_eq : u₀ = c • u := (congrArg Subtype.val hc).symm
    rw [Finset.mem_biUnion]
    refine ⟨(fun i j => X i j.1, rs), Finset.mem_univ _, Finset.mem_image.mpr ?_⟩
    refine ⟨fun i j => X i.1 j.1, ?_, rfl⟩
    dsimp only [remFiber]
    rw [dif_pos hcan, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro i
    change ∑ j : {j : Fin n // j ∈ S}, u₀ j * signReal (X i.1) j.1 = 0
    have hsum : ∑ j : {j : Fin n // j ∈ S}, u₀ j * signReal (X i.1) j.1 =
        c * ∑ j : {j : Fin n // j ∈ S}, u j * signReal (X i.1) j.1 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hu₀_eq, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [hsum, hrem_u i, mul_zero]
  have hcard_nat : (Finset.univ.filter (goodSR S R)).card ≤
      2 ^ (n * (n - m)) * 2 ^ ((m - 1) * m) * (Nat.choose m (m / 2)) ^ (n - m + 1) := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ eBlock.injective] at h1
    have h2 : Target.card ≤ (Fintype.card Out * Fintype.card RS) * (Nat.choose m (m / 2)) ^ (n - m + 1) := by
      calc Target.card ≤ ∑ p ∈ (Finset.univ : Finset (Out × RS)),
              ((remFiber p.2).image (fun rem => (p.1, p.2, rem))).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ (Finset.univ : Finset (Out × RS)), (Nat.choose m (m / 2)) ^ (n - m + 1) := by
            apply Finset.sum_le_sum
            intro p _
            exact (Finset.card_image_le).trans (hrem_card p.2)
        _ = (Finset.univ : Finset (Out × RS)).card * (Nat.choose m (m / 2)) ^ (n - m + 1) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ = (Fintype.card Out * Fintype.card RS) * (Nat.choose m (m / 2)) ^ (n - m + 1) := by
            rw [Finset.card_univ, Fintype.card_prod]
    have hOut : Fintype.card Out = 2 ^ (n * (n - m)) := by
      simp [Out, Fintype.card_fun, Fintype.card_subtype_compl, hS, ← pow_mul, mul_comm]
    have hRS : Fintype.card RS = 2 ^ ((m - 1) * m) := by
      simp [RS, Fintype.card_fun, hR, hS, ← pow_mul, mul_comm]
    rw [hOut, hRS] at h2
    exact le_trans h1 h2
  have hcast : ((Finset.univ.filter (goodSR S R)).card : ℝ) ≤
      (2 : ℝ) ^ (n * (n - m)) * (2 : ℝ) ^ ((m - 1) * m) * ((Nat.choose m (m / 2) : ℝ)) ^ (n - m + 1) := by
    exact_mod_cast hcard_nat
  have hexp_total : n * (n - m) + (m - 1) * m + m * (n - m + 1) = n * n := by
    zify [hmn, hm]
    ring
  rw [div_pow, ← pow_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  calc ((Finset.univ.filter (goodSR S R)).card : ℝ) * (2 : ℝ) ^ (m * (n - m + 1))
      ≤ ((2 : ℝ) ^ (n * (n - m)) * (2 : ℝ) ^ ((m - 1) * m) * ((Nat.choose m (m / 2) : ℝ)) ^ (n - m + 1)) *
        (2 : ℝ) ^ (m * (n - m + 1)) :=
        mul_le_mul_of_nonneg_right hcast (by positivity)
    _ = ((Nat.choose m (m / 2) : ℝ)) ^ (n - m + 1) *
        ((2 : ℝ) ^ (n * (n - m)) * (2 : ℝ) ^ ((m - 1) * m) * (2 : ℝ) ^ (m * (n - m + 1))) := by ring
    _ = ((Nat.choose m (m / 2) : ℝ)) ^ (n - m + 1) * (2 : ℝ) ^ (n * n) := by
        rw [← pow_add, ← pow_add, hexp_total]

theorem prove_claim_10 : claim_10 := by
  classical
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (4 / 5 : ℝ) < 1)
  refine ⟨max 4 N₀, ?_⟩
  intro n hn p _ hp
  have hn4 : 4 ≤ n := le_trans (le_max_left 4 N₀) hn
  have hn1 : 1 ≤ n := by omega
  have hnN₀ : N₀ ≤ n := le_trans (le_max_right 4 N₀) hn
  have hp2 : 2 < p := by
    have hge16 : (16 : ℝ) ≤ (n : ℝ) ^ ((n : ℝ) / 2) := by
      have h1 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      have h2 : (2 : ℝ) ≤ (n : ℝ) / 2 := by linarith
      calc (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (n : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
        _ ≤ (n : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) h2
    have hltp : (2 : ℝ) < (p : ℝ) := by linarith
    exact_mod_cast hltp
  set K : Finset ℕ :=
    (Finset.Icc n (n * n)).filter (fun k : ℕ =>
      100 / Real.sqrt (n : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)))
  let spanOf (X : Fin n → Fin n → Bool) : Submodule (ZMod p) (Fin n → ZMod p) :=
    Submodule.span (ZMod p) (Set.range (fun i : Fin n => signVec (p := p) (X i)))
  let evV (V : Submodule (ZMod p) (Fin n → ZMod p)) : Finset (Fin n → Fin n → Bool) :=
    Finset.univ.filter (fun X => spanOf X = V)
  let evAll : Finset (Fin n → Fin n → Bool) :=
    K.biUnion (fun k => (combGrassmannian n p k).biUnion evV)
  -- Step 1: Rewrite double sum of probAV as evAll.card / 2^(n*n) using pairwise disjointness
  have hsum_eq :
      ∑ k ∈ K, ∑ V ∈ combGrassmannian n p k, probAV n p V =
        (evAll.card : ℝ) / (2 : ℝ) ^ (n * n) := by
    have hdisjV : ∀ k : ℕ, ((combGrassmannian n p k : Set _)).PairwiseDisjoint evV := by
      intro k V₁ _ V₂ _ hne
      change Disjoint (evV V₁) (evV V₂)
      rw [Finset.disjoint_left]
      intro X h1 h2
      have e1 : spanOf X = V₁ := (Finset.mem_filter.mp h1).2
      have e2 : spanOf X = V₂ := (Finset.mem_filter.mp h2).2
      exact hne (e1.symm.trans e2)
    have hdisjK : (K : Set ℕ).PairwiseDisjoint (fun k => (combGrassmannian n p k).biUnion evV) := by
      intro k₁ _ k₂ _ hne
      change Disjoint ((combGrassmannian n p k₁).biUnion evV) ((combGrassmannian n p k₂).biUnion evV)
      rw [Finset.disjoint_left]
      intro X h1 h2
      obtain ⟨V₁, hV₁, hX₁⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨V₂, hV₂, hX₂⟩ := Finset.mem_biUnion.mp h2
      have hVeq : V₁ = V₂ := ((Finset.mem_filter.mp hX₁).2).symm.trans (Finset.mem_filter.mp hX₂).2
      subst hVeq
      exact Finset.disjoint_left.mp (combGrassmannian_disjoint hn1 hne) hV₁ hV₂
    have hcard_evAll : evAll.card = ∑ k ∈ K, ∑ V ∈ combGrassmannian n p k, (evV V).card := by
      dsimp only [evAll]
      rw [Finset.card_biUnion hdisjK]
      apply Finset.sum_congr rfl
      intro k _
      exact Finset.card_biUnion (hdisjV k)
    rw [hcard_evAll, Nat.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro V _
    rfl
  rw [hsum_eq]
  -- Step 2: Every X ∈ evAll has a nonzero kernel vector of signMatReal X with support < n / 2500
  let evSmall : Finset (Fin n → Fin n → Bool) :=
    Finset.univ.filter (fun X =>
      ∃ a : Fin n → ℝ, a ≠ 0 ∧ (signMatReal X).mulVec a = 0 ∧
        2500 * (Finset.univ.filter (fun j : Fin n => a j ≠ 0)).card < n)
  have hevAll_sub : evAll ⊆ evSmall := by
    intro X hX
    obtain ⟨k, hkK, hXk⟩ := Finset.mem_biUnion.mp hX
    obtain ⟨V, hVgr, hXV⟩ := Finset.mem_biUnion.mp hXk
    have hVmem := mem_combGrassmannian.mp hVgr
    have hspanX : spanOf X = V := (Finset.mem_filter.mp hXV).2
    obtain ⟨aZ, haZ_ne, haZ_orth⟩ := exists_int_normal_of_hyperplane hn1 hp hp2 hVmem.1
    let aR : Fin n → ℝ := fun j => (aZ j : ℝ)
    have haR_ne : aR ≠ 0 := by
      intro h0
      apply haZ_ne
      funext j
      have : (aZ j : ℝ) = 0 := congrFun h0 j
      exact_mod_cast this
    have haR_orth : ∀ b : Fin n → Bool, signVec (p := p) b ∈ V →
        ∑ j : Fin n, aR j * signReal b j = 0 := by
      intro b hbV
      have hZ := haZ_orth b hbV
      have hcast : ((∑ j : Fin n, aZ j * signInt b j : ℤ) : ℝ) = 0 := by exact_mod_cast hZ
      rw [Int.cast_sum] at hcast
      rw [← hcast]
      apply Finset.sum_congr rfl
      intro j _
      rw [Int.cast_mul, signInt_cast_real]
    have haR_ker : (signMatReal X).mulVec aR = 0 := by
      funext i
      have hXiV : signVec (p := p) (X i) ∈ V := by
        rw [← hspanX]
        exact Submodule.subset_span ⟨i, rfl⟩
      have h0 := haR_orth (X i) hXiV
      simpa [signMatReal, Matrix.mulVec, dotProduct, mul_comm] using h0
    set S₀ := Finset.univ.filter (fun j : Fin n => aR j ≠ 0)
    have hcube_sub : Finset.univ.filter (fun b : Fin n → Bool => signVec (p := p) b ∈ V) ⊆
        Finset.univ.filter (fun b : Fin n → Bool => ∑ j : Fin n, aR j * signReal b j = 0) := by
      intro b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, haR_orth b (Finset.mem_filter.mp hb).2⟩
    have hprob_lb : 50 / Real.sqrt (n : ℝ) < probXIn n p V := by
      rw [probXIn_eq_card_cube_div hp2]
      have hk_ge : 100 / Real.sqrt (n : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) :=
        (Finset.mem_filter.mp hkK).2
      have h2inv : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / (n : ℝ))) := by
        have hle : (-1 : ℝ) ≤ -(1 / (n : ℝ)) := by
          have : (1 : ℝ) / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn1) (by positivity)
          linarith
        calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
          _ ≤ (2 : ℝ) ^ (-(1 / (n : ℝ))) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
      have hdiv_gt : (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - 1 / (n : ℝ)) / (2 : ℝ) ^ n <
          (((pmCube n p).filter (· ∈ V)).card : ℝ) / (2 : ℝ) ^ n :=
        div_lt_div_of_pos_right hVmem.2.1 (by positivity)
      have hrpow_eq : (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - 1 / (n : ℝ)) / (2 : ℝ) ^ n =
          (2 : ℝ) ^ (-(1 / (n : ℝ))) * (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      rw [hrpow_eq] at hdiv_gt
      have h50 : 50 / Real.sqrt (n : ℝ) ≤
          (2 : ℝ) ^ (-(1 / (n : ℝ))) * (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) := by
        calc 50 / Real.sqrt (n : ℝ) = (1 / 2 : ℝ) * (100 / Real.sqrt (n : ℝ)) := by ring
          _ ≤ (2 : ℝ) ^ (-(1 / (n : ℝ))) * (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) :=
              mul_le_mul h2inv hk_ge (by positivity) (by positivity)
      exact lt_of_le_of_lt h50 hdiv_gt
    have hprob_ub : probXIn n p V ≤ 1 / Real.sqrt ((S₀.card : ℝ) + 1) := by
      unfold probXIn
      have hcard1 : ((Finset.univ.filter (fun b : Fin n → Bool => signVec (p := p) b ∈ V)).card : ℝ) ≤
          ((Finset.univ.filter (fun b : Fin n → Bool => ∑ j : Fin n, aR j * signReal b j = 0)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hcube_sub
      have hLO : ((Finset.univ.filter (fun b : Fin n → Bool => ∑ j : Fin n, aR j * signReal b j = 0)).card : ℝ) ≤
          (Nat.choose S₀.card (S₀.card / 2) : ℝ) * (2 : ℝ) ^ (n - S₀.card) := by
        exact_mod_cast card_zero_dot_support_le aR
      have hS₀_le : S₀.card ≤ n := by
        calc S₀.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = n := Fintype.card_fin n
      have hpow_split : (2 : ℝ) ^ (n - S₀.card) / (2 : ℝ) ^ n = 1 / (2 : ℝ) ^ S₀.card := by
        have hadd : (n - S₀.card) + S₀.card = n := Nat.sub_add_cancel hS₀_le
        rw [show (2 : ℝ) ^ n = (2 : ℝ) ^ (n - S₀.card + S₀.card) by rw [hadd], pow_add]
        have hp1 : (2 : ℝ) ^ (n - S₀.card) ≠ 0 := by positivity
        have hp2' : (2 : ℝ) ^ S₀.card ≠ 0 := by positivity
        field_simp
      calc ((Finset.univ.filter (fun b : Fin n → Bool => signVec (p := p) b ∈ V)).card : ℝ) / (2 : ℝ) ^ n
          ≤ ((Nat.choose S₀.card (S₀.card / 2) : ℝ) * (2 : ℝ) ^ (n - S₀.card)) / (2 : ℝ) ^ n :=
            div_le_div_of_nonneg_right (hcard1.trans hLO) (by positivity)
        _ = (Nat.choose S₀.card (S₀.card / 2) : ℝ) * ((2 : ℝ) ^ (n - S₀.card) / (2 : ℝ) ^ n) := by ring
        _ = (Nat.choose S₀.card (S₀.card / 2) : ℝ) / (2 : ℝ) ^ S₀.card := by rw [hpow_split]; ring
        _ ≤ 1 / Real.sqrt ((S₀.card : ℝ) + 1) := central_choose_div_pow_le_inv_sqrt S₀.card
    have hlt_sqrt : 50 / Real.sqrt (n : ℝ) < 1 / Real.sqrt ((S₀.card : ℝ) + 1) :=
      lt_of_lt_of_le hprob_lb hprob_ub
    have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hsqrt_m_pos : 0 < Real.sqrt ((S₀.card : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hcross : 50 * Real.sqrt ((S₀.card : ℝ) + 1) < Real.sqrt (n : ℝ) := by
      rw [div_lt_div_iff₀ hsqrt_n_pos hsqrt_m_pos] at hlt_sqrt
      linarith
    have hsq_lt : (50 * Real.sqrt ((S₀.card : ℝ) + 1)) ^ 2 < (Real.sqrt (n : ℝ)) ^ 2 := by
      nlinarith
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq_lt
    have h2500_R : 2500 * (S₀.card : ℝ) < (n : ℝ) := by linarith
    have h2500 : 2500 * S₀.card < n := by exact_mod_cast h2500_R
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, aR, haR_ne, haR_ker, h2500⟩
  -- Step 3: Split evSmall into m = 2 (hasColPair) and 4 ≤ m ≤ n / 2500 (goodSR)
  let evGe4 : Finset (Fin n → Fin n → Bool) :=
    (Finset.Icc 4 (n / 2500)).biUnion (fun m =>
      (Finset.powersetCard m (Finset.univ : Finset (Fin n))).biUnion (fun S =>
        (Finset.powersetCard (m - 1) (Finset.univ : Finset (Fin n))).biUnion (fun R =>
          Finset.univ.filter (goodSR S R))))
  have hevSmall_sub : evSmall ⊆ Finset.univ.filter (hasColPair (n := n)) ∪ evGe4 := by
    intro X hX
    obtain ⟨a₀, ha₀_ne, ha₀_ker, ha₀_small⟩ := (Finset.mem_filter.mp hX).2
    have hex_m : ∃ m : ℕ, ∃ a : Fin n → ℝ, a ≠ 0 ∧ (signMatReal X).mulVec a = 0 ∧
        (Finset.univ.filter (fun j : Fin n => a j ≠ 0)).card = m :=
      ⟨_, a₀, ha₀_ne, ha₀_ker, rfl⟩
    set m : ℕ := Nat.find hex_m with hm_def
    obtain ⟨a, ha_ne, ha_ker, ha_card⟩ := Nat.find_spec hex_m
    rw [← hm_def] at ha_card
    have hmin : ∀ a' : Fin n → ℝ, a' ≠ 0 → (signMatReal X).mulVec a' = 0 →
        m ≤ (Finset.univ.filter (fun j : Fin n => a' j ≠ 0)).card := by
      intro a' ha' hker'
      exact Nat.find_min' hex_m ⟨a', ha', hker', rfl⟩
    have hm_le : m ≤ (Finset.univ.filter (fun j : Fin n => a₀ j ≠ 0)).card :=
      hmin a₀ ha₀_ne ha₀_ker
    have hm_small : 2500 * m < n := by omega
    have hm_ne0 : m ≠ 0 := by
      intro hm0
      rw [hm0, Finset.card_eq_zero] at ha_card
      apply ha_ne
      funext j
      by_contra hne
      have : j ∈ Finset.univ.filter (fun j : Fin n => a j ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
      rw [ha_card] at this
      exact Finset.notMem_empty j this
    have hm_ne1 : m ≠ 1 := by
      intro hm1
      rw [hm1, Finset.card_eq_one] at ha_card
      obtain ⟨j₀, hj₀⟩ := ha_card
      have hj0_mem : j₀ ∈ Finset.univ.filter (fun j : Fin n => a j ≠ 0) := by rw [hj₀]; simp
      have haj0 : a j₀ ≠ 0 := (Finset.mem_filter.mp hj0_mem).2
      have hi0 := congrFun ha_ker ⟨0, by omega⟩
      simp only [signMatReal, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi0
      rw [Finset.sum_eq_single j₀] at hi0
      · exact mul_ne_zero (signReal_ne_zero _ j₀) haj0 hi0
      · intro j _ hjne
        have : a j = 0 := by
          by_contra hne
          have hmem : j ∈ Finset.univ.filter (fun j : Fin n => a j ≠ 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
          rw [hj₀, Finset.mem_singleton] at hmem
          exact hjne hmem
        rw [this, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    have hm_ne3 : m ≠ 3 := by
      intro hm3
      obtain ⟨a', ha'_ne, ha'_ker, ha'_card⟩ := no_min_support_three hn1 X a ha_ker (hm3 ▸ ha_card)
      have hle := hmin a' ha'_ne ha'_ker
      omega
    rw [Finset.mem_union]
    by_cases hm2 : m = 2
    · left
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hm2, Finset.card_eq_two] at ha_card
      obtain ⟨u, v, huv, hSeq⟩ := ha_card
      have hu_mem : u ∈ Finset.univ.filter (fun j : Fin n => a j ≠ 0) := by rw [hSeq]; simp
      have hv_mem : v ∈ Finset.univ.filter (fun j : Fin n => a j ≠ 0) := by rw [hSeq]; simp
      have hau : a u ≠ 0 := (Finset.mem_filter.mp hu_mem).2
      have hav : a v ≠ 0 := (Finset.mem_filter.mp hv_mem).2
      have hrow : ∀ i : Fin n, signReal (X i) u * a u + signReal (X i) v * a v = 0 := by
        intro i
        have hi := congrFun ha_ker i
        simp only [signMatReal, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
        rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (Fin n)))] at hi
        · rw [Finset.sum_pair huv] at hi; exact hi
        · intro j _ hj
          have haj : a j = 0 := by
            by_contra hne
            have hmem : j ∈ Finset.univ.filter (fun j : Fin n => a j ≠ 0) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
            rw [hSeq] at hmem
            exact hj hmem
          rw [haj, mul_zero]
      have hcase : (∀ i : Fin n, X i u = X i v) ∨ (∀ i : Fin n, X i u = !(X i v)) := by
        have hi0 := hrow ⟨0, by omega⟩
        cases hu0 : X ⟨0, by omega⟩ u <;> cases hv0 : X ⟨0, by omega⟩ v <;>
          simp [signReal, hu0, hv0] at hi0
        · left; intro i
          have hi := hrow i
          cases hiu : X i u <;> cases hiv : X i v <;> simp [signReal, hiu, hiv] at hi ⊢ <;>
            first | rfl | (exfalso; apply hau; linarith)
        · right; intro i
          have hi := hrow i
          cases hiu : X i u <;> cases hiv : X i v <;> simp [signReal, hiu, hiv] at hi ⊢ <;>
            first | rfl | (exfalso; apply hau; linarith)
        · right; intro i
          have hi := hrow i
          cases hiu : X i u <;> cases hiv : X i v <;> simp [signReal, hiu, hiv] at hi ⊢ <;>
            first | rfl | (exfalso; apply hau; linarith)
        · left; intro i
          have hi := hrow i
          cases hiu : X i u <;> cases hiv : X i v <;> simp [signReal, hiu, hiv] at hi ⊢ <;>
            first | rfl | (exfalso; apply hau; linarith)
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · exact ⟨u, v, hlt, hcase⟩
      · refine ⟨v, u, hgt, ?_⟩
        rcases hcase with h1 | h2
        · left; intro i; exact (h1 i).symm
        · right; intro i; have := congrArg Bool.not (h2 i); simpa using this.symm
    · right
      have hm4 : 4 ≤ m := by omega
      obtain ⟨R, hRcard, hgood⟩ := exists_SR_of_min_support hm4 X a ha_ker ha_card hmin
      dsimp only [evGe4]
      rw [Finset.mem_biUnion]
      refine ⟨m, Finset.mem_Icc.mpr ⟨hm4, by omega⟩, ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨Finset.univ.filter (fun j : Fin n => a j ≠ 0),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ha_card⟩, ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨R, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hRcard⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩⟩
  -- Step 4: Bound evGe4.card / 2^(n*n) ≤ n * (2/5)^n
  have hevGe4_bound : (evGe4.card : ℝ) / (2 : ℝ) ^ (n * n) ≤ (n : ℝ) * (2 / 5 : ℝ) ^ n := by
    have hcard_sum : (evGe4.card : ℝ) / (2 : ℝ) ^ (n * n) ≤
        ∑ m ∈ Finset.Icc 4 (n / 2500),
          ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
            ∑ R ∈ Finset.powersetCard (m - 1) (Finset.univ : Finset (Fin n)),
              ((Finset.univ.filter (goodSR S R)).card : ℝ) / (2 : ℝ) ^ (n * n) := by
      have hnat : evGe4.card ≤
          ∑ m ∈ Finset.Icc 4 (n / 2500),
            ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
              ∑ R ∈ Finset.powersetCard (m - 1) (Finset.univ : Finset (Fin n)),
                (Finset.univ.filter (goodSR S R)).card := by
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun m _ => ?_)
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun S _ => ?_)
        exact Finset.card_biUnion_le
      have hcast : (evGe4.card : ℝ) ≤
          ∑ m ∈ Finset.Icc 4 (n / 2500),
            ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
              ∑ R ∈ Finset.powersetCard (m - 1) (Finset.univ : Finset (Fin n)),
                ((Finset.univ.filter (goodSR S R)).card : ℝ) := by
        exact_mod_cast hnat
      calc (evGe4.card : ℝ) / (2 : ℝ) ^ (n * n)
          ≤ (∑ m ∈ Finset.Icc 4 (n / 2500),
              ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
                ∑ R ∈ Finset.powersetCard (m - 1) (Finset.univ : Finset (Fin n)),
                  ((Finset.univ.filter (goodSR S R)).card : ℝ)) / (2 : ℝ) ^ (n * n) :=
            div_le_div_of_nonneg_right hcast (by positivity)
        _ = _ := by simp_rw [Finset.sum_div]
    refine hcard_sum.trans ?_
    have hterm_m : ∀ m ∈ Finset.Icc 4 (n / 2500),
        (∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
          ∑ R ∈ Finset.powersetCard (m - 1) (Finset.univ : Finset (Fin n)),
            ((Finset.univ.filter (goodSR S R)).card : ℝ) / (2 : ℝ) ^ (n * n)) ≤
        (2 / 5 : ℝ) ^ n := by
      intro m hm
      have hm4 : 4 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmle : m ≤ n / 2500 := (Finset.mem_Icc.mp hm).2
      have h2500m : 2500 * m ≤ n := by omega
      have hinner : ∀ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
          ∀ R ∈ Finset.powersetCard (m - 1) (Finset.univ : Finset (Fin n)),
            ((Finset.univ.filter (goodSR S R)).card : ℝ) / (2 : ℝ) ^ (n * n) ≤
              (3 / 8 : ℝ) ^ (n - m + 1) := by
        intro S hS R hR
        have hSc : S.card = m := (Finset.mem_powersetCard.mp hS).2
        have hRc : R.card = m - 1 := (Finset.mem_powersetCard.mp hR).2
        refine (card_goodSR_le (by omega) (by omega) S R hSc hRc).trans ?_
        exact pow_le_pow_left₀ (by positivity) (central_choose_div_pow_le_three_eighths hm4) _
      calc (∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
              ∑ R ∈ Finset.powersetCard (m - 1) (Finset.univ : Finset (Fin n)),
                ((Finset.univ.filter (goodSR S R)).card : ℝ) / (2 : ℝ) ^ (n * n))
          ≤ ∑ _S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
              ∑ _R ∈ Finset.powersetCard (m - 1) (Finset.univ : Finset (Fin n)),
                (3 / 8 : ℝ) ^ (n - m + 1) :=
            Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun R hR => hinner S hS R hR
        _ = (Nat.choose n m : ℝ) * (Nat.choose n (m - 1) : ℝ) * (3 / 8 : ℝ) ^ (n - m + 1) := by
            simp [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, mul_assoc]
        _ ≤ (2 / 5 : ℝ) ^ n := choose_prod_three_eighths_le hm4 h2500m
    calc (∑ m ∈ Finset.Icc 4 (n / 2500),
            ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
              ∑ R ∈ Finset.powersetCard (m - 1) (Finset.univ : Finset (Fin n)),
                ((Finset.univ.filter (goodSR S R)).card : ℝ) / (2 : ℝ) ^ (n * n))
        ≤ ∑ _m ∈ Finset.Icc 4 (n / 2500), (2 / 5 : ℝ) ^ n := Finset.sum_le_sum hterm_m
      _ = ((Finset.Icc 4 (n / 2500)).card : ℝ) * (2 / 5 : ℝ) ^ n := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (2 / 5 : ℝ) ^ n := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hcard_le : (Finset.Icc 4 (n / 2500)).card ≤ n := by
            rw [Nat.card_Icc]; omega
          exact_mod_cast hcard_le
  -- Step 5: Combine m = 2 and m ≥ 4 bounds
  have hcard_comb : (evAll.card : ℝ) ≤
      ((Finset.univ.filter (hasColPair (n := n))).card : ℝ) + (evGe4.card : ℝ) := by
    have hnat : evAll.card ≤ (Finset.univ.filter (hasColPair (n := n))).card + evGe4.card :=
      (Finset.card_le_card (hevAll_sub.trans hevSmall_sub)).trans (Finset.card_union_le _ _)
    exact_mod_cast hnat
  have h25 : (2 / 5 : ℝ) ^ n = (4 / 5 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, ← div_eq_mul_inv, ← div_pow]
    norm_num
  have htail_le : (n : ℝ) * (4 / 5 : ℝ) ^ n ≤ ε * (n : ℝ) ^ 2 := by
    have hpow_le : (4 / 5 : ℝ) ^ n ≤ (4 / 5 : ℝ) ^ N₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hnN₀
    have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      nlinarith
    calc (n : ℝ) * (4 / 5 : ℝ) ^ n ≤ (n : ℝ) ^ 2 * (4 / 5 : ℝ) ^ N₀ :=
          mul_le_mul hn_le_sq hpow_le (by positivity) (by positivity)
      _ ≤ (n : ℝ) ^ 2 * ε := mul_le_mul_of_nonneg_left hN₀.le (by positivity)
      _ = ε * (n : ℝ) ^ 2 := by ring
  calc (evAll.card : ℝ) / (2 : ℝ) ^ (n * n)
      ≤ ((Finset.univ.filter (hasColPair (n := n))).card : ℝ) / (2 : ℝ) ^ (n * n) +
        (evGe4.card : ℝ) / (2 : ℝ) ^ (n * n) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right hcard_comb (by positivity)
    _ ≤ (n : ℝ) ^ 2 * (2 : ℝ) ^ (-(n : ℝ)) + (n : ℝ) * (2 / 5 : ℝ) ^ n :=
        add_le_add (card_hasColPair_le n) hevGe4_bound
    _ = ((n : ℝ) ^ 2 + (n : ℝ) * (4 / 5 : ℝ) ^ n) * (2 : ℝ) ^ (-(n : ℝ)) := by
        rw [h25]; ring
    _ ≤ ((n : ℝ) ^ 2 + ε * (n : ℝ) ^ 2) * (2 : ℝ) ^ (-(n : ℝ)) :=
        mul_le_mul_of_nonneg_right (add_le_add (le_refl _) htail_le) (by positivity)
    _ = (1 + ε) * (n : ℝ) ^ 2 * (2 : ℝ) ^ (-(n : ℝ)) := by ring

end Audit.A3562

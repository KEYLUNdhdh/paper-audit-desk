import Mathlib

set_option autoImplicit false

namespace Audit.A3416

open scoped BigOperators

/-- Dual code C^⊥ = {x ∈ E^n | ∑ i, x i * c i = 0 for all c ∈ C}. -/
def dualCode (E : Type*) [Field E] (n : ℕ) (C : Submodule E (Fin n → E)) :
    Submodule E (Fin n → E) where
  carrier := {x | ∀ c ∈ C, ∑ i : Fin n, x i * c i = 0}
  add_mem' hx hy c hc := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx c hc, hy c hc, add_zero]
  zero_mem' c _ := by simp
  smul_mem' a x hx c hc := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx c hc, mul_zero]

/-- An (n, k) scalar linear MDS code over E: dim_E(C) = k and any k coordinates determine C. -/
def IsMDS (E : Type*) [Field E] (n k : ℕ) (C : Submodule E (Fin n → E)) : Prop :=
  Module.finrank E C = k ∧
  ∀ S : Finset (Fin n), S.card = k →
    Function.Injective (fun c : C => fun j : S => c.1 j.1)

/-- Generalized Reed-Solomon code GRS_E(n, k, ω, v). -/
noncomputable def GRSCode (E : Type*) [Field E] (n k : ℕ) (ω v : Fin n → E) :
    Submodule E (Fin n → E) :=
  LinearMap.range
    ({ toFun := fun f : Polynomial.degreeLT E k => fun i : Fin n => v i * f.1.eval (ω i)
       map_add' := fun f g => by ext i; simp [mul_add]
       map_smul' := fun a f => by ext i; simp [mul_left_comm] } :
      Polynomial.degreeLT E k →ₗ[E] (Fin n → E))

/-- Reed-Solomon code RS_E(n, k, ω) = GRS_E(n, k, ω, 1). -/
noncomputable def RSCode (E : Type*) [Field E] (n k : ℕ) (ω : Fin n → E) :
    Submodule E (Fin n → E) :=
  GRSCode E n k ω (fun _ => 1)

/-- Linear repair scheme over F for node i of C using helper nodes R with bandwidth ≤ b. -/
def HasLinearRepair (F E : Type*) [Field F] [Field E] [Algebra F E]
    {n : ℕ} (C : Submodule E (Fin n → E)) (i : Fin n) (R : Finset (Fin n)) (b : ℕ) : Prop :=
  ∃ (dims : R → ℕ)
    (queries : ∀ j : R, E →ₗ[F] (Fin (dims j) → F))
    (recover : (∀ j : R, Fin (dims j) → F) →ₗ[F] E),
    (∑ j : R, dims j ≤ b) ∧
    ∀ c ∈ C, recover (fun j : R => queries j (c j.1)) = c i

/-- i-th smallest prime congruent to 1 modulo s (0-indexed). -/
noncomputable def nthPrimeMod1 (s i : ℕ) : ℕ :=
  Nat.nth (fun q => Nat.Prime q ∧ q ≡ 1 [MOD s]) i

/-- Row space of an m × n matrix over E viewed as a subspace of (Fin n → E) over F. -/
def rowSpaceOver (F E : Type*) [Field F] [Field E] [Algebra F E] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) E) : Submodule F (Fin n → E) :=
  Submodule.span F (Set.range (fun i : Fin m => fun j : Fin n => A i j))

/-- F-span of the j-th column entries of an m × n matrix over E. -/
def colSpanOver (F E : Type*) [Field F] [Field E] [Algebra F E] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) E) (j : Fin n) : Submodule F E :=
  Submodule.span F (Set.range (fun i : Fin m => A i j))

/-- Theorem 1 (Guruswami-Wootters characterization of linear repair schemes). -/
def claim_1 : Prop :=
  ∀ (F E : Type) [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (n k b : ℕ) (C : Submodule E (Fin n → E)) (_ : IsMDS E n k C) (i : Fin n),
    let l := Module.finrank F E
    HasLinearRepair F E C i (Finset.univ.erase i) b ↔
    ∃ P : Finset (Fin n → E),
      (↑P ⊆ (dualCode E n C : Set (Fin n → E))) ∧
      P.card = l ∧
      Module.finrank F (Submodule.span F ((fun x : Fin n → E => x i) '' (P : Set (Fin n → E)))) = l ∧
      ∑ j ∈ Finset.univ.erase i,
        Module.finrank F (Submodule.span F ((fun x : Fin n → E => x j) '' (P : Set (Fin n → E)))) ≤ b

/-- Theorem 3 (Warm-up RS code with π(r) optimally repairable coordinates). -/
def claim_2 : Prop :=
  ∀ (n k : ℕ) (_ : 0 < k) (_ : k ≤ n),
    ∃ (F E : Type) (_ : Field F) (_ : Fintype F) (_ : Field E) (_ : Fintype E)
      (_ : Algebra F E) (ω : Fin n → E),
      Function.Injective ω ∧
      ∃ S : Finset (Fin n),
        S.card = Nat.primeCounting (n - k) ∧
        ∀ i ∈ S, ∃ d : ℕ, k < d ∧ d ≤ n - 1 ∧
          ∀ R : Finset (Fin n), i ∉ R → R.card = d →
            ∃ b : ℕ, b * (d + 1 - k) = d * Module.finrank F E ∧
              HasLinearRepair F E (RSCode E n k ω) i R b

/-- Theorem 4 (Main construction: RS codes achieving the cut-set bound for all nodes). -/
def claim_3 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (k d n : ℕ) (_ : 0 < k) (_ : k < d) (_ : d < n)
    (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K]
    (α : Fin n → K),
    let s := d - k + 1
    (∀ i : Fin n,
      Module.finrank (ZMod p) (IntermediateField.adjoin (ZMod p) ({α i} : Set K)) =
        nthPrimeMod1 s i.1) →
    Module.finrank (IntermediateField.adjoin (ZMod p) (Set.range α)) K = s →
    IsMDS K n k (RSCode K n k α) ∧
    ∀ (i : Fin n) (R : Finset (Fin n)), i ∉ R → R.card = d →
      ∃ b : ℕ, b * (d + 1 - k) = d * Module.finrank (ZMod p) K ∧
        HasLinearRepair (ZMod p) K (RSCode K n k α) i R b

/-- Lemma 1 (Explicit F_i-subspace S_i satisfying dim_{F_i} S_i = p_i and ∑ S_i α_i^t = K). -/
def claim_4 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (k d n : ℕ) (_ : 0 < k) (_ : k < d) (_ : d < n)
    (ps : Fin n → ℕ) (_ : Function.Injective ps)
    (_ : ∀ j : Fin n, Nat.Prime (ps j))
    (_ : ∀ j : Fin n, ps j ≡ 1 [MOD (d - k + 1)])
    (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K]
    (α : Fin n → K)
    (_ : ∀ j : Fin n,
      Module.finrank (ZMod p) (IntermediateField.adjoin (ZMod p) ({α j} : Set K)) = ps j)
    (_ : Module.finrank (IntermediateField.adjoin (ZMod p) (Set.range α)) K = d - k + 1)
    (β : K)
    (_ : IntermediateField.adjoin (IntermediateField.adjoin (ZMod p) (Set.range α)) ({β} : Set K) = ⊤)
    (i : Fin n),
    let s := d - k + 1
    let Fi := IntermediateField.adjoin (ZMod p) (α '' {j : Fin n | j ≠ i})
    let S₁ : Submodule Fi K := Submodule.span Fi
      {x : K | ∃ (u : Fin s) (q : Fin ((ps i - 1) / s)), x = β ^ u.1 * (α i) ^ (u.1 + q.1 * s)}
    let S₂ : Submodule Fi K := Submodule.span Fi
      {∑ t : Fin s, β ^ t.1 * (α i) ^ (ps i - 1)}
    let Si : Submodule Fi K := S₁ ⊔ S₂
    Module.finrank Fi Si = ps i ∧
    (⨆ t : Fin s, Si.map (LinearMap.mulRight Fi ((α i) ^ t.1))) = ⊤

/-- Proposition 1 (Sub-packetization of the construction). -/
def claim_5 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (k d n : ℕ) (_ : 0 < k) (_ : k < d) (_ : d < n)
    (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K]
    (α : Fin n → K),
    let s := d - k + 1
    (∀ i : Fin n,
      Module.finrank (ZMod p) (IntermediateField.adjoin (ZMod p) ({α i} : Set K)) =
        nthPrimeMod1 s i.1) →
    Module.finrank (IntermediateField.adjoin (ZMod p) (Set.range α)) K = s →
    Module.finrank (ZMod p) K = s * ∏ i : Fin n, nthPrimeMod1 s i.1

/-- Theorem 5 (Main lower bound on sub-packetization of scalar linear MSR codes). -/
def claim_6 : Prop :=
  ∀ (F E : Type) [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (n k d : ℕ) (_ : k + 1 ≤ d) (_ : d + 1 ≤ n)
    (C : Submodule E (Fin n → E)) (_ : IsMDS E n k C),
    (∀ (i : Fin n) (R : Finset (Fin n)), i ∉ R → R.card = d →
      ∃ b : ℕ, b * (d + 1 - k) = d * Module.finrank F E ∧
        HasLinearRepair F E C i R b) →
    ∏ i ∈ Finset.range (k - 1), Nat.nth Nat.Prime i ≤ Module.finrank F E

/-- Lemma 2 (Subfield criterion for finite fields). -/
def claim_7 : Prop :=
  ∀ (p n : ℕ) [Fact (Nat.Prime p)] (_ : 0 < n)
    (E : Type) [Field E] [Fintype E] (_ : Fintype.card E = p ^ n),
    (∀ K : Subfield E, ∃ m : ℕ, m ∣ n ∧ Nat.card K = p ^ m) ∧
    (∀ m : ℕ, 0 < m → m ∣ n → ∃! K : Subfield E, Nat.card K = p ^ m)

/-- Lemma 3 (Degree of compositum of finite-degree elements over a finite field). -/
def claim_8 : Prop :=
  ∀ (F E : Type) [Field F] [Fintype F] [Field E] [Algebra F E]
    (n : ℕ) (α : Fin n → E) (_ : ∀ i : Fin n, IsIntegral F (α i)),
    Module.finrank F (IntermediateField.adjoin F (Set.range α)) =
      Finset.univ.lcm (fun i : Fin n =>
        Module.finrank F (IntermediateField.adjoin F ({α i} : Set E)))

/-- Lemma 4 (Dimension of span of vector sums). -/
def claim_9 : Prop :=
  ∀ (F : Type) [Field F] (m n : ℕ) (a b : Fin n → Fin m → F),
    Module.finrank F (Submodule.span F (Set.range (fun i => a i + b i))) ≤
      Module.finrank F (Submodule.span F (Set.range a)) +
      Module.finrank F (Submodule.span F (Set.range b))

/-- Lemma 5 (Row-space dimension bound and equality inheritance on column subsets). -/
def claim_10 : Prop :=
  ∀ (F E : Type) [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (m n : ℕ) (A : Matrix (Fin m) (Fin n) E),
    Module.finrank F (rowSpaceOver F E A) ≤
      ∑ j : Fin n, Module.finrank F (colSpanOver F E A j) ∧
    ((Module.finrank F (rowSpaceOver F E A) =
        ∑ j : Fin n, Module.finrank F (colSpanOver F E A j)) →
      ∀ J : Finset (Fin n),
        Module.finrank F (Submodule.span F
          (Set.range (fun i : Fin m => fun j : J => A i j.1))) =
        ∑ j ∈ J, Module.finrank F (colSpanOver F E A j))

/-- Claim 1 (Field independence of parity-check matrix ratios for an MSR code). -/
def claim_11 : Prop :=
  ∀ (F E : Type) [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (n k : ℕ) (hk2 : k + 2 ≤ n)
    (C : Submodule E (Fin n → E)) (_ : IsMDS E n k C)
    (_ : ∀ i : Fin n, ∃ b : ℕ,
      b * (n - k) = (n - 1) * Module.finrank F E ∧
      HasLinearRepair F E C i (Finset.univ.erase i) b)
    (H : Matrix (Fin (n - k)) (Fin n) E)
    (_ : ∀ c : Fin n → E, c ∈ C ↔ H.mulVec c = 0)
    (_ : ∀ (u v : Fin (n - k)),
      H u ⟨k + v.1, by omega⟩ = if u = v then 1 else 0)
    (_ : ∀ j : Fin k, H ⟨0, by omega⟩ ⟨j.1, by omega⟩ = 1),
    ∀ j : Fin (k - 1),
      let α : Fin (k - 1) → E := fun t =>
        H ⟨1, by omega⟩ ⟨t.1, by omega⟩ / H ⟨1, by omega⟩ ⟨k - 1, by omega⟩
      α j ∉ IntermediateField.adjoin F (α '' {t : Fin (k - 1) | t ≠ j})

/-- Existence of an (n, k) scalar linear MDS code over a degree-l extension E of F
    achieving the cut-set bound with repair degree d over F. -/
def HasOptimalScalarMSR (F : Type) [Field F] [Fintype F] (n k d l : ℕ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra F E),
    Module.finrank F E = l ∧
    ∃ C : Submodule E (Fin n → E),
      IsMDS E n k C ∧
      ∀ (i : Fin n) (R : Finset (Fin n)), i ∉ R → R.card = d →
        ∃ b : ℕ, b * (d + 1 - k) = d * l ∧ HasLinearRepair F E C i R b

/-- Theorem 2 (Asymptotic and explicit bounds on the smallest possible sub-packetization). -/
def claim_12 : Prop :=
  (∀ s : ℕ, 2 ≤ s → ∀ ε : ℝ, 0 < ε →
    ∃ N₀ : ℕ, ∀ n k d : ℕ, 0 < k → N₀ ≤ k → k + 1 ≤ d → d + 1 ≤ n → d + 1 - k = s →
      ∀ (F : Type) [Field F] [Fintype F],
        (∀ l : ℕ, HasOptimalScalarMSR F n k d l →
          Real.exp ((1 - ε) * (k : ℝ) * Real.log (k : ℝ)) ≤ (l : ℝ)) ∧
        (∃ l : ℕ, HasOptimalScalarMSR F n k d l ∧
          (l : ℝ) ≤ Real.exp ((1 + ε) * (n : ℝ) * Real.log (n : ℝ)))) ∧
  (∃ S₀ : ℕ, ∀ (F : Type) [Field F] [Fintype F] (n k d : ℕ),
    0 < k → k + 1 ≤ d → d + 1 ≤ n →
      let s := d + 1 - k
      S₀ ≤ s →
        ∃ l : ℕ, HasOptimalScalarMSR F n k d l ∧
          l ≤ s * ∏ i ∈ Finset.range n, nthPrimeMod1 s i)

-- ============================================================
-- Proof of claim_7 (Lemma 2: Subfield criterion)
-- ============================================================

private lemma card_eq_pow_finrank {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] :
    Fintype.card E = Fintype.card F ^ Module.finrank F E := by
  have e := Module.finBasis F E
  have h1 : Fintype.card E = Fintype.card (Fin (Module.finrank F E) → F) :=
    Fintype.card_congr e.equivFun.toEquiv
  rw [h1, Fintype.card_fun, Fintype.card_fin]

private lemma sub_one_dvd_pow_sub_one_nat (a k : ℕ) : a - 1 ∣ a ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · obtain ⟨c, hc⟩ := ih
      refine ⟨a * c + 1, ?_⟩
      have h1 : 1 ≤ a ^ k := Nat.one_le_pow k a ha
      have h2 : a ^ (k + 1) = a * a ^ k := by rw [pow_succ, mul_comm]
      zify [ha, h1, Nat.one_le_pow (k + 1) a ha] at hc ⊢
      rw [pow_succ]
      nlinarith

private lemma frobenius_fixed_subfield {E : Type*} [Field E]
    (p m : ℕ) [Fact (Nat.Prime p)] [CharP E p] :
    ∃ K : Subfield E, ∀ x : E, x ∈ K ↔ x ^ (p ^ m) = x := by
  have hne : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : Nat.Prime p).ne_zero
  let K : Subfield E :=
    { carrier := {x : E | x ^ (p ^ m) = x}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [mul_pow, ha, hb]
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [add_pow_char_pow, ha, hb]
      zero_mem' := by simp [zero_pow hne]
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        have h1 : (-a) ^ (p ^ m) + a ^ (p ^ m) = 0 := by
          rw [← add_pow_char_pow, neg_add_cancel, zero_pow hne]
        rw [ha] at h1
        exact eq_neg_of_add_eq_zero_left h1
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [inv_pow, ha] }
  exact ⟨K, fun _ => Iff.rfl⟩

private lemma card_frobenius_fixed {E : Type*} [Field E] [Fintype E]
    (p n m : ℕ) [Fact (Nat.Prime p)] [CharP E p] (hcard : Fintype.card E = p ^ n)
    (hm : 0 < m) (hdvd : m ∣ n) :
    ∃ K : Subfield E, (∀ x : E, x ∈ K ↔ x ^ (p ^ m) = x) ∧ Nat.card K = p ^ m := by
  classical
  obtain ⟨K, hK⟩ := frobenius_fixed_subfield (E := E) p m
  refine ⟨K, hK, ?_⟩
  have hp : Nat.Prime p := Fact.out
  have hpm_gt : 1 < p ^ m := one_lt_pow₀ hp.one_lt (by omega)
  have hpn_gt : 1 < p ^ n := one_lt_pow₀ hp.one_lt (by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hcard
      exact absurd hcard (ne_of_gt Fintype.one_lt_card)
    · omega)
  have hsub_dvd : p ^ m - 1 ∣ p ^ n - 1 := by
    obtain ⟨k, rfl⟩ := hdvd
    rw [pow_mul]
    exact sub_one_dvd_pow_sub_one_nat (p ^ m) k
  have hpoly_dvd : (Polynomial.X ^ (p ^ m) - Polynomial.X : Polynomial E) ∣
      (Polynomial.X ^ (p ^ n) - Polynomial.X : Polynomial E) := by
    have h1 : (Polynomial.X ^ (p ^ m - 1) - (1 : Polynomial E)) ∣
        (Polynomial.X ^ (p ^ n - 1) - (1 : Polynomial E)) := by
      obtain ⟨c, hc⟩ := hsub_dvd
      rw [hc, pow_mul]
      exact sub_one_dvd_pow_sub_one (Polynomial.X ^ (p ^ m - 1)) c
    have hX1 : (Polynomial.X ^ (p ^ m) - Polynomial.X : Polynomial E) =
        Polynomial.X * (Polynomial.X ^ (p ^ m - 1) - (1 : Polynomial E)) := by
      rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega)]
    have hX2 : (Polynomial.X ^ (p ^ n) - Polynomial.X : Polynomial E) =
        Polynomial.X * (Polynomial.X ^ (p ^ n - 1) - (1 : Polynomial E)) := by
      rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hX1, hX2]
    exact mul_dvd_mul_left Polynomial.X h1
  have hAll_ne : (Polynomial.X ^ (p ^ n) - Polynomial.X : Polynomial E) ≠ 0 := by
    intro h0
    have := congrArg (fun g : Polynomial E => g.coeff (p ^ n)) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte, Polynomial.coeff_X,
      Polynomial.coeff_zero] at this
    have hne1 : 1 ≠ p ^ n := by omega
    simp only [hne1, ↓reduceIte, sub_zero] at this
    exact one_ne_zero this
  have hP_ne : (Polynomial.X ^ (p ^ m) - Polynomial.X : Polynomial E) ≠ 0 := by
    intro h0
    have := congrArg (fun g : Polynomial E => g.coeff (p ^ m)) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte, Polynomial.coeff_X,
      Polynomial.coeff_zero] at this
    have hne1 : 1 ≠ p ^ m := by omega
    simp only [hne1, ↓reduceIte, sub_zero] at this
    exact one_ne_zero this
  have hroots_all : (Polynomial.X ^ (p ^ n) - Polynomial.X : Polynomial E).roots =
      Finset.univ.val := by
    have hmem : ∀ a : E, a ∈ (Polynomial.X ^ (p ^ n) - Polynomial.X : Polynomial E).roots := by
      intro a
      rw [Polynomial.mem_roots hAll_ne, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, sub_eq_zero, ← hcard]
      exact FiniteField.pow_card a
    have hnd : (Finset.univ : Finset E).val.Nodup := Finset.univ.nodup
    have hle : (Finset.univ : Finset E).val ≤
        (Polynomial.X ^ (p ^ n) - Polynomial.X : Polynomial E).roots := by
      rw [Multiset.le_iff_subset hnd]
      intro a _; exact hmem a
    have hcard_le : (Polynomial.X ^ (p ^ n) - Polynomial.X : Polynomial E).roots.card ≤ p ^ n := by
      refine (Polynomial.card_roots' _).trans ?_
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_X, max_le_iff]
      exact ⟨le_rfl, by omega⟩
    have hcard_univ : (Finset.univ : Finset E).val.card = p ^ n := hcard
    exact (Multiset.eq_of_le_of_card_le hle (by omega)).symm
  obtain ⟨Q, hQ⟩ := hpoly_dvd
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hQ
    exact hAll_ne hQ
  have hdeg_P : (Polynomial.X ^ (p ^ m) - Polynomial.X : Polynomial E).natDegree = p ^ m := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simp only [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hpm_gt
  have hdeg_all : (Polynomial.X ^ (p ^ n) - Polynomial.X : Polynomial E).natDegree = p ^ n := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simp only [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hpn_gt
  have hdeg_Q : Q.natDegree + p ^ m = p ^ n := by
    have := congrArg Polynomial.natDegree hQ
    rw [hdeg_all, Polynomial.natDegree_mul hP_ne hQ_ne, hdeg_P] at this
    omega
  have hroots_mul : (Polynomial.X ^ (p ^ n) - Polynomial.X : Polynomial E).roots =
      (Polynomial.X ^ (p ^ m) - Polynomial.X : Polynomial E).roots + Q.roots := by
    rw [hQ, Polynomial.roots_mul (mul_ne_zero hP_ne hQ_ne)]
  have hP_card : (Polynomial.X ^ (p ^ m) - Polynomial.X : Polynomial E).roots.card = p ^ m := by
    have h1 : (Polynomial.X ^ (p ^ m) - Polynomial.X : Polynomial E).roots.card ≤ p ^ m :=
      (Polynomial.card_roots' (Polynomial.X ^ (p ^ m) - Polynomial.X : Polynomial E)).trans hdeg_P.le
    have h2 : Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
    have h3 : (Polynomial.X ^ (p ^ n) - Polynomial.X : Polynomial E).roots.card = p ^ n := by
      rw [hroots_all]; exact hcard
    rw [hroots_mul, Multiset.card_add] at h3
    omega
  have hP_nd : (Polynomial.X ^ (p ^ m) - Polynomial.X : Polynomial E).roots.Nodup := by
    have hnd_all : (Polynomial.X ^ (p ^ n) - Polynomial.X : Polynomial E).roots.Nodup := by
      rw [hroots_all]; exact Finset.univ.nodup
    rw [hroots_mul] at hnd_all
    exact Multiset.nodup_of_le (Multiset.le_add_right _ _) hnd_all
  have hK_eq : (Finset.univ.filter (fun x : E => x ∈ K)).val =
      (Polynomial.X ^ (p ^ m) - Polynomial.X : Polynomial E).roots := by
    apply (Multiset.Nodup.ext (Finset.nodup _) hP_nd).mpr
    intro x
    simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and, hK,
      Polynomial.mem_roots hP_ne, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, sub_eq_zero]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change (Finset.univ.filter (fun x : E => x ∈ K)).val.card = p ^ m
  rw [hK_eq, hP_card]

theorem prove_claim_7 : claim_7 := by
  intro p n hp hn E _ _ hcard
  have hp' : Nat.Prime p := Fact.out
  have hchar : CharP E p := by
    obtain ⟨q, hcharq⟩ := CharP.exists E
    have hq_ne : q ≠ 0 := CharP.char_ne_zero_of_finite E q
    have hq_pr : Nat.Prime q := (CharP.char_is_prime_or_zero E q).resolve_right hq_ne
    obtain ⟨k, _, hqcard⟩ := FiniteField.card E q
    have hpeq : q = p := by
      have h1 : p ^ n = q ^ (k : ℕ) := hcard.symm.trans hqcard
      have hdvd : p ∣ q ^ (k : ℕ) := by
        rw [← h1]
        exact dvd_pow_self p (by omega)
      exact ((Nat.prime_dvd_prime_iff_eq hp' hq_pr).mp (hp'.dvd_of_dvd_pow hdvd)).symm
    subst hpeq
    exact hcharq
  have : CharP E p := hchar
  constructor
  · intro K
    classical
    have : Fintype K := Fintype.ofFinite K
    have : CharP K p := (RingHom.charP_iff_charP K.subtype p).mpr hchar
    obtain ⟨m, _, hmcard⟩ := FiniteField.card K p
    let : Algebra K E := K.subtype.toAlgebra
    have hEcard : Fintype.card E = (Fintype.card K) ^ Module.finrank K E :=
      card_eq_pow_finrank (F := K) (E := E)
    rw [hcard, hmcard, ← pow_mul] at hEcard
    have hn_eq : n = (m : ℕ) * Module.finrank K E :=
      Nat.pow_right_injective hp'.two_le hEcard
    refine ⟨(m : ℕ), ⟨Module.finrank K E, hn_eq⟩, ?_⟩
    rw [Nat.card_eq_fintype_card, hmcard]
  · intro m hm hdvd
    obtain ⟨K, hKmem, hKcard⟩ := card_frobenius_fixed (E := E) p n m hcard hm hdvd
    refine ⟨K, hKcard, ?_⟩
    intro K' hK'card
    classical
    have : Fintype K := Fintype.ofFinite K
    have : Fintype K' := Fintype.ofFinite K'
    have hsub : (K' : Set E) ⊆ (K : Set E) := by
      intro x hx
      rw [SetLike.mem_coe, hKmem]
      have hcard' : Fintype.card K' = p ^ m := by
        rw [← Nat.card_eq_fintype_card]; exact hK'card
      have hpow : (⟨x, hx⟩ : K') ^ (p ^ m) = (⟨x, hx⟩ : K') := by
        rw [← hcard']; exact FiniteField.pow_card (⟨x, hx⟩ : K')
      exact congrArg Subtype.val hpow
    have heq_set : (K' : Set E) = (K : Set E) := by
      apply Set.eq_of_subset_of_ncard_le hsub
      have h1 : (K' : Set E).ncard = Nat.card K' := Nat.card_coe_set_eq _
      have h2 : (K : Set E).ncard = Nat.card K := Nat.card_coe_set_eq _
      omega
    exact SetLike.ext' heq_set

-- ============================================================
-- Proof of claim_8 (Lemma 3)
-- ============================================================

theorem prove_claim_8 : claim_8 := by
  intro F E _ _ _ _ n α hint
  classical
  let L := IntermediateField.adjoin F (Set.range α)
  have hfinL : FiniteDimensional F L := by
    refine IntermediateField.finiteDimensional_adjoin ?_
    rintro x ⟨i, rfl⟩
    exact hint i
  have : FiniteDimensional F L := hfinL
  have : Finite L := Module.finite_of_finite F
  have : Fintype L := Fintype.ofFinite L
  let q := Fintype.card F
  let d : Fin n → ℕ := fun i => Module.finrank F (IntermediateField.adjoin F ({α i} : Set E))
  let m : ℕ := Finset.univ.lcm d
  have hposL : 0 < Module.finrank F L := Module.finrank_pos
  have hd_dvd : ∀ i : Fin n, d i ∣ Module.finrank F L := by
    intro i
    have hle : IntermediateField.adjoin F ({α i} : Set E) ≤ L :=
      IntermediateField.adjoin_le_iff.mpr (by
        rintro x rfl; exact IntermediateField.subset_adjoin F _ ⟨i, rfl⟩)
    exact IntermediateField.finrank_dvd_of_le_right hle
  have hm_dvd : m ∣ Module.finrank F L := Finset.lcm_dvd fun i _ => hd_dvd i
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd hposL
  obtain ⟨p, hcharF⟩ := CharP.exists F
  have hp_ne : p ≠ 0 := CharP.char_ne_zero_of_finite F p
  have hp : Nat.Prime p := (CharP.char_is_prime_or_zero F p).resolve_right hp_ne
  have : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨k, _, hqcard⟩ := FiniteField.card F p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  have hLcard : Fintype.card L = p ^ ((k : ℕ) * Module.finrank F L) := by
    rw [card_eq_pow_finrank (F := F) (E := L), hqcard, ← pow_mul]
  have hkm_pos : 0 < (k : ℕ) * m := Nat.mul_pos k.pos hm_pos
  have hkm_dvd : (k : ℕ) * m ∣ (k : ℕ) * Module.finrank F L := Nat.mul_dvd_mul_left (k : ℕ) hm_dvd
  obtain ⟨Km, hKm_mem, hKm_card⟩ :=
    card_frobenius_fixed (E := L) p ((k : ℕ) * Module.finrank F L) ((k : ℕ) * m) hLcard hkm_pos hkm_dvd
  have hq_pow : p ^ ((k : ℕ) * m) = q ^ m := by rw [pow_mul, ← hqcard]
  have hF_sub : ∀ c : F, algebraMap F L c ∈ Km := by
    intro c
    rw [hKm_mem, hq_pow, ← map_pow]
    have hc : c ^ q ^ m = c := by
      induction m with
      | zero => simp
      | succ r ih => rw [pow_succ, pow_mul, ih, FiniteField.pow_card]
    rw [hc]
  have hα_sub : ∀ i : Fin n, (⟨α i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩ : L) ∈ Km := by
    intro i
    rw [hKm_mem, hq_pow]
    let Li := IntermediateField.adjoin F ({α i} : Set E)
    have : FiniteDimensional F Li := IntermediateField.finiteDimensional_adjoin (by
      rintro x rfl; exact hint i)
    have : Finite Li := Module.finite_of_finite F
    have : Fintype Li := Fintype.ofFinite Li
    have hLi_card : Fintype.card Li = q ^ d i := card_eq_pow_finrank (F := F) (E := Li)
    have hdi_dvd : d i ∣ m := Finset.dvd_lcm (Finset.mem_univ i)
    obtain ⟨t, ht⟩ := hdi_dvd
    have hα_Li : (⟨α i, IntermediateField.subset_adjoin F _ rfl⟩ : Li) ^ (q ^ d i) =
        ⟨α i, IntermediateField.subset_adjoin F _ rfl⟩ := by
      rw [← hLi_card]; exact FiniteField.pow_card _
    have hα_E : α i ^ (q ^ d i) = α i := congrArg Subtype.val hα_Li
    have hpow_m : α i ^ (q ^ m) = α i := by
      rw [ht]
      clear ht
      induction t with
      | zero => simp
      | succ s ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hα_E]
    exact Subtype.ext hpow_m
  let KmE : IntermediateField F E :=
    { carrier := {x : E | ∃ hx : x ∈ L, (⟨x, hx⟩ : L) ∈ Km}
      mul_mem' := fun {a b} ⟨haL, haK⟩ ⟨hbL, hbK⟩ =>
        ⟨L.mul_mem haL hbL, Km.mul_mem haK hbK⟩
      one_mem' := ⟨L.one_mem, Km.one_mem⟩
      add_mem' := fun {a b} ⟨haL, haK⟩ ⟨hbL, hbK⟩ =>
        ⟨L.add_mem haL hbL, Km.add_mem haK hbK⟩
      zero_mem' := ⟨L.zero_mem, Km.zero_mem⟩
      inv_mem' := fun {a} ⟨haL, haK⟩ => ⟨L.inv_mem haL, Km.inv_mem haK⟩
      algebraMap_mem' := fun c => ⟨L.algebraMap_mem c, hF_sub c⟩ }
  have hL_le_KmE : L ≤ KmE := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨i, rfl⟩
    exact ⟨IntermediateField.subset_adjoin F _ ⟨i, rfl⟩, hα_sub i⟩)
  have hcard_eq : Fintype.card L = p ^ ((k : ℕ) * m) := by
    have : Fintype Km := Fintype.ofFinite Km
    have h1 : Nat.card Km = Fintype.card L := by
      rw [Nat.card_eq_fintype_card]
      refine Fintype.card_congr ?_
      exact
        { toFun := Subtype.val
          invFun := fun x => ⟨x, (hL_le_KmE x.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [← h1, hKm_card]
  have hmul_eq : (k : ℕ) * Module.finrank F L = (k : ℕ) * m :=
    Nat.pow_right_injective hp.two_le (hLcard.symm.trans hcard_eq)
  exact Nat.eq_of_mul_eq_mul_left k.pos hmul_eq

-- ============================================================
-- Proof of claim_9 (Lemma 4)
-- ============================================================

theorem prove_claim_9 : claim_9 := by
  intro F _ m n a b
  let A : Submodule F (Fin m → F) := Submodule.span F (Set.range a)
  let B : Submodule F (Fin m → F) := Submodule.span F (Set.range b)
  let C : Submodule F (Fin m → F) := Submodule.span F (Set.range (fun i => a i + b i))
  have hle : C ≤ A ⊔ B := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨i, rfl⟩) (Submodule.subset_span ⟨i, rfl⟩)
  have h1 : Module.finrank F C ≤ Module.finrank F ↥(A ⊔ B) := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq A B
  change Module.finrank F C ≤ Module.finrank F A + Module.finrank F B
  omega

-- ============================================================
-- Proof of claim_10 (Lemma 5)
-- ============================================================

private lemma finrank_rowSpace_le_sum {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {m : ℕ} {ι : Type*} [Fintype ι]
    (A : Fin m → ι → E) :
    Module.finrank F (Submodule.span F (Set.range A)) ≤
      ∑ j : ι, Module.finrank F (Submodule.span F (Set.range (fun i : Fin m => A i j))) := by
  let V : ι → Submodule F E := fun j => Submodule.span F (Set.range (fun i : Fin m => A i j))
  let P : Submodule F (ι → E) := Submodule.pi Set.univ V
  have hle : Submodule.span F (Set.range A) ≤ P := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩ j _
    exact Submodule.subset_span ⟨i, rfl⟩
  have hP_finrank : Module.finrank F P = ∑ j : ι, Module.finrank F (V j) := by
    let e : P ≃ₗ[F] (∀ j : ι, V j) :=
      { toFun := fun v j => ⟨v.1 j, v.2 j (Set.mem_univ j)⟩
        invFun := fun v => ⟨fun j => (v j).1, fun j _ => (v j).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [e.finrank_eq, Module.finrank_pi_fintype]
  exact (Submodule.finrank_mono hle).trans hP_finrank.le

theorem prove_claim_10 : claim_10 := by
  intro F E _ _ _ _ _ m n A
  have hle : Module.finrank F (rowSpaceOver F E A) ≤
      ∑ j : Fin n, Module.finrank F (colSpanOver F E A j) :=
    finrank_rowSpace_le_sum (F := F) (E := E) (fun i j => A i j)
  refine ⟨hle, fun heq J => ?_⟩
  let AJ : Fin m → J → E := fun i j => A i j.1
  let AJc : Fin m → (Jᶜ : Finset (Fin n)) → E := fun i j => A i j.1
  have hle_J : Module.finrank F (Submodule.span F (Set.range AJ)) ≤
      ∑ j ∈ J, Module.finrank F (colSpanOver F E A j) := by
    have h := finrank_rowSpace_le_sum (F := F) (E := E) AJ
    change Module.finrank F (Submodule.span F (Set.range AJ)) ≤
      ∑ j : J, Module.finrank F (colSpanOver F E A j.1) at h
    rw [Finset.sum_coe_sort J (fun j => Module.finrank F (colSpanOver F E A j))] at h
    exact h
  have hle_Jc : Module.finrank F (Submodule.span F (Set.range AJc)) ≤
      ∑ j ∈ Jᶜ, Module.finrank F (colSpanOver F E A j) := by
    have h := finrank_rowSpace_le_sum (F := F) (E := E) AJc
    change Module.finrank F (Submodule.span F (Set.range AJc)) ≤
      ∑ j : (Jᶜ : Finset (Fin n)), Module.finrank F (colSpanOver F E A j.1) at h
    rw [Finset.sum_coe_sort Jᶜ (fun j => Module.finrank F (colSpanOver F E A j))] at h
    exact h
  let φ : rowSpaceOver F E A →ₗ[F]
      (Submodule.span F (Set.range AJ)) × (Submodule.span F (Set.range AJc)) :=
    { toFun := fun v =>
        (⟨fun j : J => v.1 j.1, by
            have hv := v.2
            refine Submodule.span_induction
              (p := fun w _ => (fun j : J => w j.1) ∈ Submodule.span F (Set.range AJ))
              (fun _ hw => by rcases hw with ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩)
              (Submodule.zero_mem _)
              (fun _ _ _ _ hx hy => (Submodule.span F (Set.range AJ)).add_mem hx hy)
              (fun c _ _ hx => (Submodule.span F (Set.range AJ)).smul_mem c hx)
              hv⟩,
         ⟨fun j : (Jᶜ : Finset (Fin n)) => v.1 j.1, by
            have hv := v.2
            refine Submodule.span_induction
              (p := fun w _ => (fun j : (Jᶜ : Finset (Fin n)) => w j.1) ∈ Submodule.span F (Set.range AJc))
              (fun _ hw => by rcases hw with ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩)
              (Submodule.zero_mem _)
              (fun _ _ _ _ hx hy => (Submodule.span F (Set.range AJc)).add_mem hx hy)
              (fun c _ _ hx => (Submodule.span F (Set.range AJc)).smul_mem c hx)
              hv⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    apply Subtype.ext
    funext j
    by_cases hj : j ∈ J
    · exact congrFun (congrArg Subtype.val (congrArg Prod.fst hxy)) ⟨j, hj⟩
    · exact congrFun (congrArg Subtype.val (congrArg Prod.snd hxy)) ⟨j, Finset.mem_compl.mpr hj⟩
  have hφ_le : Module.finrank F (rowSpaceOver F E A) ≤
      Module.finrank F (Submodule.span F (Set.range AJ)) +
      Module.finrank F (Submodule.span F (Set.range AJc)) := by
    rw [← Module.finrank_prod]
    exact LinearMap.finrank_le_finrank_of_injective hφ_inj
  have hsum_split : ∑ j : Fin n, Module.finrank F (colSpanOver F E A j) =
      (∑ j ∈ J, Module.finrank F (colSpanOver F E A j)) +
      (∑ j ∈ Jᶜ, Module.finrank F (colSpanOver F E A j)) := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  change Module.finrank F (Submodule.span F (Set.range AJ)) = _
  omega

-- ============================================================
-- Helper properties of nthPrimeMod1 & Proof of claim_5 (Prop 1)
-- ============================================================

private lemma nthPrimeMod1_spec {s : ℕ} (hs : s ≠ 0) (i : ℕ) :
    Nat.Prime (nthPrimeMod1 s i) ∧ nthPrimeMod1 s i ≡ 1 [MOD s] :=
  Nat.nth_mem_of_infinite (Nat.infinite_setOfPred_prime_modEq_one hs) i

private lemma nthPrimeMod1_strictMono {s : ℕ} (hs : s ≠ 0) :
    StrictMono (nthPrimeMod1 s) :=
  Nat.nth_strictMono (Nat.infinite_setOfPred_prime_modEq_one hs)

private lemma finset_lcm_of_distinct_primes {ι : Type*} (S : Finset ι)
    (ps : ι → ℕ) (hprime : ∀ i ∈ S, Nat.Prime (ps i))
    (hinj : Set.InjOn ps S) :
    S.lcm ps = ∏ i ∈ S, ps i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.lcm_insert, Finset.prod_insert ha]
    have hprimeT : ∀ i ∈ T, Nat.Prime (ps i) := fun i hi => hprime i (Finset.mem_insert_of_mem hi)
    have hinjT : Set.InjOn ps T := hinj.mono (Finset.subset_insert a T)
    rw [ih hprimeT hinjT]
    have hcop : Nat.Coprime (ps a) (∏ i ∈ T, ps i) := by
      refine Nat.Coprime.prod_right fun i hi => ?_
      have hpa := hprime a (Finset.mem_insert_self a T)
      have hpi := hprimeT i hi
      have hne : ps a ≠ ps i := fun heq => ha (hinj (Finset.mem_insert_self a T)
        (Finset.mem_insert_of_mem hi) heq ▸ hi)
      exact (Nat.coprime_primes hpa hpi).mpr hne
    exact hcop.lcm_eq_mul

theorem prove_claim_5 : claim_5 := by
  intro p _ k d n hk hkd hdn K _ _ _ α s hdeg hfinK
  have hs : s ≠ 0 := by omega
  let F := IntermediateField.adjoin (ZMod p) (Set.range α)
  have hF_deg : Module.finrank (ZMod p) F = ∏ i : Fin n, nthPrimeMod1 s i.1 := by
    have h8 := prove_claim_8 (ZMod p) K n α (fun i => Algebra.IsIntegral.isIntegral (α i))
    rw [h8]
    have hcongr : Finset.univ.lcm (fun i : Fin n =>
        Module.finrank (ZMod p) (IntermediateField.adjoin (ZMod p) ({α i} : Set K))) =
        Finset.univ.lcm (fun i : Fin n => nthPrimeMod1 s i.1) := by
      congr 1; funext i; exact hdeg i
    rw [hcongr]
    apply finset_lcm_of_distinct_primes Finset.univ (fun i : Fin n => nthPrimeMod1 s i.1)
    · intro i _; exact (nthPrimeMod1_spec hs i.1).1
    · intro i _ j _ hij
      exact Fin.ext ((nthPrimeMod1_strictMono hs).injective hij)
  have hmul := Module.finrank_mul_finrank (ZMod p) F K
  rw [hF_deg, hfinK, mul_comm] at hmul
  exact hmul.symm

-- ============================================================
-- Proof of claim_4 (Lemma 1)
-- ============================================================

private lemma finrank_span_range_le {R V ι : Type*} [Field R] [AddCommGroup V] [Module R V]
    [Fintype ι] (f : ι → V) :
    Module.finrank R (Submodule.span R (Set.range f)) ≤ Fintype.card ι := by
  classical
  let φ : (ι → R) →ₗ[R] V :=
    { toFun := fun c => ∑ i : ι, c i • f i
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [Finset.smul_sum, mul_smul] }
  have hle : Submodule.span R (Set.range f) ≤ LinearMap.range φ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    simp [φ, Pi.single_apply]
  calc Module.finrank R (Submodule.span R (Set.range f))
      ≤ Module.finrank R (LinearMap.range φ) := Submodule.finrank_mono hle
    _ ≤ Module.finrank R (ι → R) := LinearMap.finrank_range_le φ
    _ = Fintype.card ι := Module.finrank_pi R

private lemma finrank_span_singleton_le_one {R V : Type*} [Field R] [AddCommGroup V] [Module R V]
    (v : V) :
    Module.finrank R (Submodule.span R ({v} : Set V)) ≤ 1 := by
  have h : ({v} : Set V) = Set.range (fun _ : Fin 1 => v) := by
    ext x; simp [eq_comm]
  rw [h]
  simpa using finrank_span_range_le (R := R) (fun _ : Fin 1 => v)

private lemma finrank_iSup_le_sum {R V ι : Type*} [Field R] [AddCommGroup V] [Module R V]
    [FiniteDimensional R V] (T : Finset ι) (S : ι → Submodule R V) :
    Module.finrank R ↥(⨆ t ∈ T, S t) ≤ ∑ t ∈ T, Module.finrank R (S t) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    rw [Finset.iSup_insert, Finset.sum_insert ha]
    have := Submodule.finrank_sup_add_finrank_inf_eq (S a) (⨆ t ∈ U, S t)
    omega

theorem prove_claim_4 : claim_4 := by
  intro p _ k d n hk hkd hdn ps hps_inj hps_prime hps_mod K _ _ _ α hα_deg hK_deg β hβ_gen i s Fi S₁ S₂ Si
  have hs_pos : 0 < s := by omega
  let F := IntermediateField.adjoin (ZMod p) (Set.range α)
  let m := (ps i - 1) / s
  have hpi_gt : 1 < ps i := (hps_prime i).one_lt
  have hms : m * s = ps i - 1 := by
    have hdvd : s ∣ ps i - 1 := (Nat.modEq_iff_dvd' (by omega)).mp (hps_mod i).symm
    exact Nat.div_mul_cancel hdvd
  have hFi_le_F : Fi ≤ F := IntermediateField.adjoin_le_iff.mpr (by
    rintro x ⟨j, _, rfl⟩
    exact IntermediateField.subset_adjoin (ZMod p) _ ⟨j, rfl⟩)
  have hF_deg : Module.finrank (ZMod p) F = ∏ j : Fin n, ps j := by
    have h8 := prove_claim_8 (ZMod p) K n α (fun j => Algebra.IsIntegral.isIntegral (α j))
    rw [h8]
    have hcongr : Finset.univ.lcm (fun j : Fin n =>
        Module.finrank (ZMod p) (IntermediateField.adjoin (ZMod p) ({α j} : Set K))) =
        Finset.univ.lcm ps := by
      congr 1; funext j; exact hα_deg j
    rw [hcongr]
    exact finset_lcm_of_distinct_primes Finset.univ ps (fun j _ => hps_prime j)
      (fun a _ b _ h => hps_inj h)
  have hFi_deg : Module.finrank (ZMod p) Fi = ∏ j ∈ Finset.univ.erase i, ps j := by
    let e : Fin (n - 1) ≃ {j : Fin n // j ≠ i} :=
      (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique])).symm
    let α' : Fin (n - 1) → K := fun t => α (e t).1
    have hrange : Set.range α' = α '' {j : Fin n | j ≠ i} := by
      ext x
      constructor
      · rintro ⟨t, rfl⟩; exact ⟨(e t).1, (e t).2, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨e.symm ⟨j, hj⟩, by simp [α']⟩
    have hFi_eq : Fi = IntermediateField.adjoin (ZMod p) (Set.range α') := by rw [hrange]
    have h8 := prove_claim_8 (ZMod p) K (n - 1) α' (fun t => Algebra.IsIntegral.isIntegral (α' t))
    rw [hFi_eq, h8]
    have hcongr : Finset.univ.lcm (fun t : Fin (n - 1) =>
        Module.finrank (ZMod p) (IntermediateField.adjoin (ZMod p) ({α' t} : Set K))) =
        Finset.univ.lcm (fun t : Fin (n - 1) => ps (e t).1) := by
      congr 1; funext t; exact hα_deg (e t).1
    rw [hcongr]
    rw [finset_lcm_of_distinct_primes Finset.univ (fun t : Fin (n - 1) => ps (e t).1)
      (fun t _ => hps_prime (e t).1)
      (fun a _ b _ hab => e.injective (Subtype.ext (hps_inj hab)))]
    rw [← Finset.prod_coe_sort (Finset.univ.erase i) ps]
    refine Fintype.prod_equiv (e.trans (Equiv.subtypeEquivRight (by simp))) _ _ (fun _ => rfl)
  have hK_over_Zp : Module.finrank (ZMod p) K = s * ∏ j : Fin n, ps j := by
    have hmul := Module.finrank_mul_finrank (ZMod p) F K
    rw [hF_deg, hK_deg, mul_comm] at hmul
    exact hmul.symm
  have hK_over_Fi : Module.finrank Fi K = s * ps i := by
    have hmul := Module.finrank_mul_finrank (ZMod p) Fi K
    rw [hFi_deg, hK_over_Zp, ← Finset.mul_prod_erase Finset.univ ps (Finset.mem_univ i)] at hmul
    have hprod_pos : 0 < ∏ j ∈ Finset.univ.erase i, ps j :=
      Finset.prod_pos fun j _ => (hps_prime j).pos
    have hmul' : (∏ j ∈ Finset.univ.erase i, ps j) * Module.finrank Fi K =
        (∏ j ∈ Finset.univ.erase i, ps j) * (s * ps i) := by
      calc (∏ j ∈ Finset.univ.erase i, ps j) * Module.finrank Fi K
          = s * (ps i * ∏ j ∈ Finset.univ.erase i, ps j) := hmul
        _ = (∏ j ∈ Finset.univ.erase i, ps j) * (s * ps i) := by ring
    exact Nat.eq_of_mul_eq_mul_left hprod_pos hmul'
  have hαi_ne : α i ≠ 0 := by
    intro h0
    have hdeg1 := hα_deg i
    rw [h0] at hdeg1
    have hadj : IntermediateField.adjoin (ZMod p) ({(0 : K)} : Set K) = ⊥ := by
      rw [eq_bot_iff, IntermediateField.adjoin_le_iff]
      rintro x rfl
      exact (⊥ : IntermediateField (ZMod p) K).zero_mem
    rw [hadj, IntermediateField.finrank_bot] at hdeg1
    omega
  let Kspan : Submodule Fi K := ⨆ t : Fin s, Si.map (LinearMap.mulRight Fi ((α i) ^ t.1))
  have hKspan_top : Kspan = ⊤ := by
    -- Show Fi(α i) = F as sets, and {α_i^(u + t) : t < ps i} spans F over Fi
    let F_submod : Submodule Fi K :=
      { carrier := (F : Set K)
        add_mem' := fun ha hb => F.add_mem ha hb
        zero_mem' := F.zero_mem
        smul_mem' := fun c x hx => F.mul_mem (hFi_le_F c.2) hx }
    have hF_submod_fin : Module.finrank Fi F_submod = ps i := by
      classical
      have : Fintype F := Fintype.ofFinite F
      have : Fintype Fi := Fintype.ofFinite Fi
      have : Fintype F_submod := Fintype.ofFinite F_submod
      have hcardF : Fintype.card F_submod = p ^ (∏ j : Fin n, ps j) := by
        have h1 : Fintype.card F_submod = Fintype.card F := rfl
        rw [h1, card_eq_pow_finrank (F := ZMod p) (E := F), ZMod.card, hF_deg]
      have hcardFi : Fintype.card Fi = p ^ (∏ j ∈ Finset.univ.erase i, ps j) := by
        rw [card_eq_pow_finrank (F := ZMod p) (E := Fi), ZMod.card, hFi_deg]
      have hcard_rel : Fintype.card F_submod =
          (Fintype.card Fi) ^ Module.finrank Fi F_submod := by
        have e := Module.finBasis Fi F_submod
        have h1 : Fintype.card F_submod = Fintype.card (Fin (Module.finrank Fi F_submod) → Fi) :=
          Fintype.card_congr e.equivFun.toEquiv
        rw [h1, Fintype.card_fun, Fintype.card_fin]
      rw [hcardF, hcardFi, ← pow_mul] at hcard_rel
      have hp' : Nat.Prime p := Fact.out
      have hexp := Nat.pow_right_injective hp'.two_le hcard_rel
      rw [← Finset.mul_prod_erase Finset.univ ps (Finset.mem_univ i), mul_comm (ps i)] at hexp
      have hprod_pos : 0 < ∏ j ∈ Finset.univ.erase i, ps j :=
        Finset.prod_pos fun j _ => (hps_prime j).pos
      exact (Nat.eq_of_mul_eq_mul_left hprod_pos hexp).symm
    have hli_pow : LinearIndependent Fi (fun t : Fin (ps i) => (α i) ^ t.1) := by
      let Fiα : IntermediateField Fi K := IntermediateField.adjoin Fi ({α i} : Set K)
      have hFiα_le : Fiα ≤ IntermediateField.extendScalars hFi_le_F :=
        IntermediateField.adjoin_le_iff.mpr (by
          rintro _ rfl
          exact IntermediateField.subset_adjoin (ZMod p) _ ⟨i, rfl⟩)
      have hF_le : F ≤ Fiα.restrictScalars (ZMod p) :=
        IntermediateField.adjoin_le_iff.mpr (by
          rintro _ ⟨j, rfl⟩
          by_cases hji : j = i
          · subst hji; exact IntermediateField.subset_adjoin Fi _ rfl
          · exact Fiα.algebraMap_mem
              ⟨α j, IntermediateField.subset_adjoin (ZMod p) _ ⟨j, hji, rfl⟩⟩)
      have hFiα_mem_iff : ∀ x : K, x ∈ Fiα ↔ x ∈ F :=
        fun x => ⟨fun hx => hFiα_le hx, fun hx => hF_le hx⟩
      have hFiα_fin : Module.finrank Fi Fiα = ps i := by
        let e : Fiα ≃ₗ[Fi] F_submod :=
          { toFun := fun x => ⟨x.1, (hFiα_mem_iff x.1).mp x.2⟩
            invFun := fun x => ⟨x.1, (hFiα_mem_iff x.1).mpr x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        rw [e.finrank_eq, hF_submod_fin]
      let pb := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := Fi) (α i))
      have hpb_dim : pb.dim = ps i := by
        have h1 : Module.finrank Fi Fiα = pb.dim := pb.finrank
        omega
      have hli_pb : LinearIndependent Fi (fun t : Fin (ps i) => (pb.gen : Fiα) ^ t.1) := by
        have h := pb.basis.linearIndependent.comp (Fin.cast hpb_dim.symm) (Fin.cast_injective _)
        have hfun : (fun t : Fin (ps i) => (pb.gen : Fiα) ^ t.1) =
            (⇑pb.basis ∘ Fin.cast hpb_dim.symm) := by
          funext t; simp [pb]
        rw [hfun]; exact h
      have hinj : Function.Injective (Fiα.val.toLinearMap) := Fiα.val.injective
      have hliK := hli_pb.map' Fiα.val.toLinearMap (LinearMap.ker_eq_bot.mpr hinj)
      have hfunK : (fun t : Fin (ps i) => (α i) ^ t.1) =
          (⇑Fiα.val.toLinearMap ∘ fun t : Fin (ps i) => (pb.gen : Fiα) ^ t.1) := by
        funext t
        change (α i) ^ t.1 = ((pb.gen ^ t.1 : Fiα) : K)
        simp [pb]
      rw [hfunK]; exact hliK
    -- Strong induction on u < s: β^u * y ∈ Kspan for all y ∈ F
    have hF_sub : ∀ (u : ℕ) (hu : u < s),
        ∀ y : K, y ∈ F → β ^ u * y ∈ Kspan := by
      intro u
      induction u using Nat.strong_induction_on with
      | _ u ih =>
        intro hu
        have hlt : ∀ t : ℕ, t < ps i - 1 → β ^ u * (α i) ^ (u + t) ∈ Kspan := by
          intro t ht
          have hq_lt : t / s < m := by
            rw [← hms] at ht
            exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          have hr_lt : t % s < s := Nat.mod_lt t hs_pos
          have hmemS1 : β ^ u * (α i) ^ (u + (t / s) * s) ∈ Si :=
            Submodule.mem_sup_left (Submodule.subset_span ⟨⟨u, hu⟩, ⟨t / s, hq_lt⟩, rfl⟩)
          have heq : β ^ u * (α i) ^ (u + t) =
              (β ^ u * (α i) ^ (u + (t / s) * s)) * (α i) ^ (t % s) := by
            rw [mul_assoc, ← pow_add]
            congr 2
            have hdiv := Nat.div_add_mod t s
            rw [mul_comm] at hdiv
            omega
          rw [heq]
          exact Submodule.mem_iSup_of_mem ⟨t % s, hr_lt⟩ ⟨_, hmemS1, rfl⟩
        have hlast : β ^ u * (α i) ^ (u + (ps i - 1)) ∈ Kspan := by
          have hsum_in : (∑ t : Fin s, β ^ t.1 * (α i) ^ (u + (ps i - 1))) ∈ Kspan := by
            have hmemS2 : (∑ t : Fin s, β ^ t.1 * (α i) ^ (ps i - 1)) ∈ Si :=
              Submodule.mem_sup_right (Submodule.subset_span rfl)
            have heq : (∑ t : Fin s, β ^ t.1 * (α i) ^ (u + (ps i - 1))) =
                (∑ t : Fin s, β ^ t.1 * (α i) ^ (ps i - 1)) * (α i) ^ u := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro t _
              rw [mul_assoc, ← pow_add, add_comm]
            rw [heq]
            exact Submodule.mem_iSup_of_mem ⟨u, hu⟩ ⟨_, hmemS2, rfl⟩
          have hbelow : ∀ t : Fin s, t.1 < u → β ^ t.1 * (α i) ^ (u + (ps i - 1)) ∈ Kspan := by
            intro t ht
            exact ih t.1 ht (lt_trans ht hu) ((α i) ^ (u + (ps i - 1)))
              (F.toSubalgebra.pow_mem (IntermediateField.subset_adjoin (ZMod p) _ ⟨i, rfl⟩)
                (u + (ps i - 1)))
          have habove : ∀ t : Fin s, u < t.1 → β ^ t.1 * (α i) ^ (u + (ps i - 1)) ∈ Kspan := by
            intro t ht
            let r := t.1 - u
            have hm_pos : 0 < m := by
              rcases Nat.eq_zero_or_pos m with hm0 | hm'
              · rw [hm0, zero_mul] at hms; omega
              · exact hm'
            let q' := m - 1
            let j' := s - r
            have hq'_lt : q' < m := by omega
            have hj'_lt : j' < s := by omega
            have hmemS1 : β ^ t.1 * (α i) ^ (t.1 + q' * s) ∈ Si :=
              Submodule.mem_sup_left (Submodule.subset_span ⟨t, ⟨q', hq'_lt⟩, rfl⟩)
            have heq : β ^ t.1 * (α i) ^ (u + (ps i - 1)) =
                (β ^ t.1 * (α i) ^ (t.1 + q' * s)) * (α i) ^ j' := by
              rw [mul_assoc, ← pow_add]
              congr 2
              have hms' : (m - 1) * s + s = ps i - 1 := by
                calc (m - 1) * s + s = (m - 1 + 1) * s := by ring
                  _ = m * s := by rw [Nat.sub_add_cancel hm_pos]
                  _ = ps i - 1 := hms
              dsimp only [q', j', r]
              omega
            rw [heq]
            exact Submodule.mem_iSup_of_mem
              (p := fun k : Fin s => Si.map (LinearMap.mulRight Fi ((α i) ^ k.1)))
              ⟨j', hj'_lt⟩ ⟨β ^ t.1 * (α i) ^ (t.1 + q' * s), hmemS1, rfl⟩
          have hother : (∑ t ∈ Finset.univ.erase (⟨u, hu⟩ : Fin s),
              β ^ t.1 * (α i) ^ (u + (ps i - 1))) ∈ Kspan := by
            refine Kspan.sum_mem fun t ht => ?_
            have hne : t ≠ ⟨u, hu⟩ := (Finset.mem_erase.mp ht).1
            have hne_val : t.1 ≠ u := fun h => hne (Fin.ext h)
            rcases lt_or_gt_of_ne hne_val with hlt' | hgt'
            · exact hbelow t hlt'
            · exact habove t hgt'
          have hsplit : β ^ u * (α i) ^ (u + (ps i - 1)) =
              (∑ t : Fin s, β ^ t.1 * (α i) ^ (u + (ps i - 1))) -
              (∑ t ∈ Finset.univ.erase (⟨u, hu⟩ : Fin s),
                β ^ t.1 * (α i) ^ (u + (ps i - 1))) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨u, hu⟩)]
            ring
          rw [hsplit]
          exact Kspan.sub_mem hsum_in hother
        have hall : ∀ t : ℕ, t < ps i → β ^ u * (α i) ^ (u + t) ∈ Kspan := by
          intro t ht
          rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt ht) with h1 | h2
          · exact hlt t h1
          · rw [h2]; exact hlast
        have hF_span : ∀ y : K, y ∈ F → y ∈ Submodule.span Fi
            (Set.range (fun t : Fin (ps i) => (α i) ^ (u + t.1))) := by
          let B : Submodule Fi K := Submodule.span Fi
            (Set.range (fun t : Fin (ps i) => (α i) ^ (u + t.1)))
          have hB_le : B ≤ F_submod := by
            rw [Submodule.span_le]
            rintro _ ⟨t, rfl⟩
            exact F.toSubalgebra.pow_mem
              (IntermediateField.subset_adjoin (ZMod p) _ ⟨i, rfl⟩) (u + t.1)
          have hli_shift : LinearIndependent Fi (fun t : Fin (ps i) => (α i) ^ (u + t.1)) := by
            have hmul_inj : Function.Injective (LinearMap.mulLeft Fi ((α i) ^ u)) :=
              fun x y h => mul_left_cancel₀ (pow_ne_zero u hαi_ne) h
            have hli' := hli_pow.map' (LinearMap.mulLeft Fi ((α i) ^ u))
              (LinearMap.ker_eq_bot.mpr hmul_inj)
            have hfun : (fun t : Fin (ps i) => (α i) ^ (u + t.1)) =
                (⇑(LinearMap.mulLeft Fi ((α i) ^ u)) ∘ fun t : Fin (ps i) => (α i) ^ t.1) := by
              funext t; simp [pow_add]
            rw [hfun]; exact hli'
          have hB_fin : Module.finrank Fi B = ps i := by
            rw [finrank_span_eq_card hli_shift, Fintype.card_fin]
          have hB_eq : B = F_submod :=
            Submodule.eq_of_le_of_finrank_eq hB_le (by rw [hB_fin, hF_submod_fin])
          intro y hy
          change y ∈ B
          rw [hB_eq]; exact hy
        intro y hy
        have hy_span := hF_span y hy
        refine Submodule.span_induction
          (p := fun w _ => β ^ u * w ∈ Kspan)
          (fun _ hw => by rcases hw with ⟨t, rfl⟩; exact hall t.1 t.2)
          (by rw [mul_zero]; exact Kspan.zero_mem)
          (fun a b _ _ ha hb => by rw [mul_add]; exact Kspan.add_mem ha hb)
          (fun c a _ ha => by
            have hcomm : β ^ u * (c • a) = c • (β ^ u * a) := by
              change β ^ u * (c.1 * a) = c.1 * (β ^ u * a); ring
            rw [hcomm]; exact Kspan.smul_mem c ha)
          hy_span
    rw [eq_top_iff]
    intro x _
    let pb := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := F) β)
    have hβ_gen' : IntermediateField.adjoin F ({β} : Set K) = ⊤ := hβ_gen
    have hpb_dim : pb.dim = s := by
      have h1 : Module.finrank F (IntermediateField.adjoin F ({β} : Set K)) = pb.dim := pb.finrank
      have h2 : Module.finrank F (IntermediateField.adjoin F ({β} : Set K)) = Module.finrank F K := by
        rw [hβ_gen', IntermediateField.finrank_top']
      change Module.finrank F K = s at hK_deg
      omega
    have hx_mem : x ∈ IntermediateField.adjoin F ({β} : Set K) := by rw [hβ_gen']; trivial
    have hx_repr := pb.basis.sum_repr ⟨x, hx_mem⟩
    have hx_eq : x = ∑ u : Fin pb.dim, (pb.basis.repr ⟨x, hx_mem⟩ u).1 * β ^ u.1 := by
      have hval := congrArg (IntermediateField.adjoin F ({β} : Set K)).val hx_repr
      rw [map_sum] at hval
      change (∑ u : Fin pb.dim, (pb.basis.repr ⟨x, hx_mem⟩ u).1 * ((pb.basis u : _) : K)) = x at hval
      calc x = ∑ u : Fin pb.dim, (pb.basis.repr ⟨x, hx_mem⟩ u).1 * ((pb.basis u : _) : K) := hval.symm
        _ = ∑ u : Fin pb.dim, (pb.basis.repr ⟨x, hx_mem⟩ u).1 * β ^ u.1 := by
            apply Finset.sum_congr rfl
            intro u _
            simp [pb]
    rw [hx_eq]
    refine Kspan.sum_mem fun u _ => ?_
    rw [mul_comm]
    exact hF_sub u.1 (hpb_dim ▸ u.2) _ (pb.basis.repr ⟨x, hx_mem⟩ u).2
  have hSi_le : Module.finrank Fi Si ≤ ps i := by
    have hS1_le : Module.finrank Fi S₁ ≤ s * m := by
      let f : Fin s × Fin ((ps i - 1) / s) → K :=
        fun q => β ^ q.1.1 * (α i) ^ (q.1.1 + q.2.1 * s)
      have hsub : S₁ ≤ Submodule.span Fi (Set.range f) := by
        rw [Submodule.span_le]
        rintro _ ⟨u, q, rfl⟩
        exact Submodule.subset_span ⟨(u, q), rfl⟩
      have hcard_le : Module.finrank Fi (Submodule.span Fi (Set.range f)) ≤
          Fintype.card (Fin s × Fin ((ps i - 1) / s)) := finrank_span_range_le f
      have hcard_eq : Fintype.card (Fin s × Fin ((ps i - 1) / s)) = s * m := by
        simp [m]
      exact (Submodule.finrank_mono hsub).trans (hcard_le.trans hcard_eq.le)
    have hS2_le : Module.finrank Fi S₂ ≤ 1 := finrank_span_singleton_le_one _
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
    have hms' : s * m + 1 = ps i := by rw [mul_comm, hms]; omega
    change Module.finrank Fi ↥(S₁ ⊔ S₂) ≤ ps i
    omega
  have hSi_ge : ps i ≤ Module.finrank Fi Si := by
    have htop_le : Module.finrank Fi Kspan ≤ ∑ t : Fin s,
        Module.finrank Fi (Si.map (LinearMap.mulRight Fi ((α i) ^ t.1))) := by
      have hEq : Kspan = ⨆ t ∈ (Finset.univ : Finset (Fin s)),
          Si.map (LinearMap.mulRight Fi ((α i) ^ t.1)) := by
        simp [Kspan]
      rw [hEq]
      exact finrank_iSup_le_sum Finset.univ
        (fun t : Fin s => Si.map (LinearMap.mulRight Fi ((α i) ^ t.1)))
    have hsum_le : ∑ t : Fin s,
        Module.finrank Fi (Si.map (LinearMap.mulRight Fi ((α i) ^ t.1))) ≤
        s * Module.finrank Fi Si := by
      calc ∑ t : Fin s, Module.finrank Fi (Si.map (LinearMap.mulRight Fi ((α i) ^ t.1)))
          ≤ ∑ _t : Fin s, Module.finrank Fi Si :=
            Finset.sum_le_sum fun t _ => Submodule.finrank_map_le _ _
        _ = s * Module.finrank Fi Si := by simp
    have hKspan_fin : Module.finrank Fi Kspan = s * ps i := by
      rw [hKspan_top, finrank_top, hK_over_Fi]
    have hmul_le : s * ps i ≤ s * Module.finrank Fi Si := by
      rw [← hKspan_fin]
      exact htop_le.trans hsum_le
    exact Nat.le_of_mul_le_mul_left hmul_le hs_pos
  exact ⟨le_antisymm hSi_le hSi_ge, hKspan_top⟩

-- ============================================================
-- Trace Duality & Proof of claim_1 (Theorem 1)
-- ============================================================

private noncomputable def traceDualEquiv (F E : Type*) [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] : E ≃ₗ[F] (E →ₗ[F] F) :=
  (Algebra.traceForm F E).toDual (traceForm_nondegenerate F E)

private lemma trace_eq_zero_of_mul_all {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {x : E}
    (h : ∀ y : E, Algebra.trace F E (y * x) = 0) : x = 0 := by
  have hnd := traceForm_nondegenerate F E
  exact hnd.1 x fun y => by
    rw [Algebra.traceForm_apply, mul_comm]
    exact h y

theorem prove_claim_1 : claim_1 := by
  intro F E _ _ _ _ _ n k b C _ i l
  classical
  constructor
  · rintro ⟨dims, queries, recover, hbw, hrec⟩
    let R := Finset.univ.erase i
    let bE := Module.finBasis F E
    let eTr := traceDualEquiv F E
    let γ : ∀ j : R, Fin (dims j) → E :=
      fun j r => eTr.symm ((LinearMap.proj r).comp (queries j))
    have hγ : ∀ (j : R) (r : Fin (dims j)) (y : E),
        queries j y r = Algebra.trace F E (γ j r * y) := by
      intro j r y
      have h1 := LinearEquiv.apply_symm_apply eTr ((LinearMap.proj r).comp (queries j))
      have h2 : (eTr (γ j r)) y = ((LinearMap.proj r).comp (queries j)) y :=
        congrArg (fun f : E →ₗ[F] F => f y) h1
      change Algebra.trace F E (γ j r * y) = queries j y r at h2
      exact h2.symm
    let a : Fin l → ∀ j : R, Fin (dims j) → F := fun t j r =>
      Algebra.trace F E (bE t * recover (Pi.single j (Pi.single r 1)))
    have hrecover_eq : ∀ (t : Fin l) (v : ∀ j : R, Fin (dims j) → F),
        Algebra.trace F E (bE t * recover v) =
          ∑ j : R, ∑ r : Fin (dims j), a t j r * v j r := by
      intro t v
      have hv : v = ∑ j : R, ∑ r : Fin (dims j), v j r • Pi.single j (Pi.single r (1 : F)) := by
        ext j r
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single r]
          · simp [Pi.single_eq_same]
          · intro r' _ hr'; simp [Pi.single_eq_same, Pi.single_eq_of_ne hr'.symm]
          · intro hr; exact absurd (Finset.mem_univ r) hr
        · intro j' _ hj'
          apply Finset.sum_eq_zero
          intro r' _
          simp [Pi.single_eq_of_ne hj'.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      conv_lhs => rw [hv]
      rw [map_sum, Finset.mul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_sum, Finset.mul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [map_smul, mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
    let x : Fin l → (Fin n → E) := fun t j =>
      if hj : j = i then bE t
      else - ∑ r : Fin (dims ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩),
        a t ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩ r •
          γ ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩ r
    have hx_dual : ∀ t : Fin l, x t ∈ dualCode E n C := by
      intro t c hc
      apply trace_eq_zero_of_mul_all (F := F)
      intro lam
      have hlam_c : lam • c ∈ C := C.smul_mem lam hc
      have hrec_lam := hrec (lam • c) hlam_c
      have hlhs : Algebra.trace F E (lam * ∑ j : Fin n, x t j * c j) =
          Algebra.trace F E (bE t * (lam * c i)) -
            ∑ j : R, ∑ r : Fin (dims j), a t j r * queries j (lam * c j.1) r := by
        rw [Finset.mul_sum, map_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hi_term : Algebra.trace F E (lam * (x t i * c i)) =
            Algebra.trace F E (bE t * (lam * c i)) := by
          simp only [x, ↓reduceDIte]
          congr 1; ring
        rw [hi_term, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        rw [← Finset.sum_coe_sort R (fun j => Algebra.trace F E (lam * (x t j * c j)))]
        apply Finset.sum_congr rfl
        intro j _
        have hjne : j.1 ≠ i := (Finset.mem_erase.mp j.2).1
        simp only [x, hjne, ↓reduceDIte, neg_mul, mul_neg, map_neg]
        congr 1
        rw [Finset.sum_mul, Finset.mul_sum, map_sum]
        apply Finset.sum_congr rfl
        intro r _
        have hmul : lam * ((a t j r • γ j r) * c j.1) =
            a t j r • (γ j r * (lam * c j.1)) := by
          rw [Algebra.smul_def, Algebra.smul_def]; ring
        rw [hmul, map_smul, smul_eq_mul, hγ j r (lam * c j.1)]
      rw [hlhs, ← hrecover_eq t (fun j : R => queries j (lam * c j.1))]
      have harg : (fun j : R => queries j (lam * c j.1)) =
          (fun j : R => queries j ((lam • c) j.1)) := rfl
      rw [harg, hrec_lam]
      change Algebra.trace F E (bE t * (lam * c i)) -
        Algebra.trace F E (bE t * (lam * c i)) = 0
      ring
    have hx_inj : Function.Injective x := by
      intro t₁ t₂ h
      have h1 : x t₁ i = x t₂ i := congrFun h i
      simp only [x, ↓reduceDIte] at h1
      exact bE.injective h1
    refine ⟨Finset.univ.image x, ?_, ?_, ?_, ?_⟩
    · intro w hw
      rw [Finset.mem_coe, Finset.mem_image] at hw
      obtain ⟨t, _, rfl⟩ := hw
      exact hx_dual t
    · rw [Finset.card_image_of_injective _ hx_inj, Finset.card_fin]
    · have himg : (fun w : Fin n → E => w i) '' (Finset.univ.image x : Set (Fin n → E)) =
          Set.range bE := by
        ext y
        simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and,
          Set.mem_range]
        constructor
        · rintro ⟨w, ⟨t, rfl⟩, rfl⟩; exact ⟨t, by simp [x]⟩
        · rintro ⟨t, rfl⟩; exact ⟨x t, ⟨t, rfl⟩, by simp [x]⟩
      rw [himg, bE.span_eq, finrank_top]
    · have hterm : ∀ j : R,
          Module.finrank F (Submodule.span F
            ((fun w : Fin n → E => w j.1) '' (Finset.univ.image x : Set (Fin n → E)))) ≤ dims j := by
        intro j
        have hsub : Submodule.span F
            ((fun w : Fin n → E => w j.1) '' (Finset.univ.image x : Set (Fin n → E))) ≤
            Submodule.span F (Set.range (γ j)) := by
          rw [Submodule.span_le]
          rintro _ ⟨w, hw, rfl⟩
          rw [Finset.mem_coe, Finset.mem_image] at hw
          obtain ⟨t, _, rfl⟩ := hw
          have hjne : j.1 ≠ i := (Finset.mem_erase.mp j.2).1
          simp only [x, hjne, ↓reduceDIte]
          apply Submodule.neg_mem
          refine Submodule.sum_mem _ fun r _ => ?_
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
        have hle := finrank_span_range_le (R := F) (γ j)
        rw [Fintype.card_fin] at hle
        exact (Submodule.finrank_mono hsub).trans hle
      rw [← Finset.sum_coe_sort R]
      exact (Finset.sum_le_sum fun j _ => hterm j).trans hbw
  · rintro ⟨P, hP_dual, hP_card, hP_i, hP_bw⟩
    let R := Finset.univ.erase i
    let V : R → Submodule F E :=
      fun j => Submodule.span F ((fun x : Fin n → E => x j.1) '' (P : Set (Fin n → E)))
    let dims : R → ℕ := fun j => Module.finrank F (V j)
    let bj : ∀ j : R, Module.Basis (Fin (dims j)) F (V j) := fun j => Module.finBasis F (V j)
    let queries : ∀ j : R, E →ₗ[F] (Fin (dims j) → F) := fun j =>
      { toFun := fun y r => Algebra.trace F E ((bj j r).1 * y)
        map_add' := fun y₁ y₂ => by ext r; simp [mul_add, map_add]
        map_smul' := fun c y => by
          ext r
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul_comm, map_smul] }
    let T : E →ₗ[F] (P → F) :=
      { toFun := fun y w => Algebra.trace F E (w.1 i * y)
        map_add' := fun y₁ y₂ => by ext w; simp [mul_add, map_add]
        map_smul' := fun c y => by
          ext w
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul_comm, map_smul] }
    have hT_inj : Function.Injective T := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      have hspan_top : Submodule.span F
          ((fun x : Fin n → E => x i) '' (P : Set (Fin n → E))) = ⊤ :=
        Submodule.eq_top_of_finrank_eq hP_i
      apply trace_eq_zero_of_mul_all (F := F)
      intro z
      have hz : z ∈ Submodule.span F ((fun x : Fin n → E => x i) '' (P : Set (Fin n → E))) := by
        rw [hspan_top]; trivial
      refine Submodule.span_induction
        (p := fun w _ => Algebra.trace F E (w * y) = 0)
        (fun _ hw => by
          rcases hw with ⟨x, hx, rfl⟩
          exact congrFun hy ⟨x, hx⟩)
        (by simp)
        (fun a b _ _ ha hb => by rw [add_mul, map_add, ha, hb, add_zero])
        (fun c a _ ha => by rw [smul_mul_assoc, map_smul, ha, smul_zero])
        hz
    obtain ⟨T_left, hT_left⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hT_inj)
    let coeff : P → ∀ j : R, Fin (dims j) → F := fun w j r =>
      (bj j).repr ⟨w.1 j.1, Submodule.subset_span ⟨w.1, w.2, rfl⟩⟩ r
    let combine : (∀ j : R, Fin (dims j) → F) →ₗ[F] (P → F) :=
      { toFun := fun v w => - ∑ j : R, ∑ r : Fin (dims j), coeff w j r * v j r
        map_add' := fun v₁ v₂ => by
          ext w
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, neg_add]
        map_smul' := fun c v => by
          ext w
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
          rw [mul_neg, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro r _
          ring }
    refine ⟨dims, queries, T_left.comp combine, ?_, ?_⟩
    · rw [Finset.sum_coe_sort R (fun j => Module.finrank F (Submodule.span F
        ((fun x : Fin n → E => x j) '' (P : Set (Fin n → E)))))]
      exact hP_bw
    · intro c hc
      have hcomb : combine (fun j : R => queries j (c j.1)) = T (c i) := by
        ext w
        have hdual := hP_dual w.2 c hc
        have htr0 : Algebra.trace F E (∑ j : Fin n, w.1 j * c j) = 0 := by rw [hdual, map_zero]
        rw [map_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at htr0
        have hi_eq : Algebra.trace F E (w.1 i * c i) =
            - ∑ j ∈ R, Algebra.trace F E (w.1 j * c j) := eq_neg_of_add_eq_zero_left htr0
        change (- ∑ j : R, ∑ r : Fin (dims j), coeff w j r * queries j (c j.1) r) =
          Algebra.trace F E (w.1 i * c i)
        rw [hi_eq, ← Finset.sum_coe_sort R (fun j => Algebra.trace F E (w.1 j * c j))]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        have hw_repr : w.1 j.1 = ∑ r : Fin (dims j), coeff w j r • (bj j r).1 := by
          have h1 := (bj j).sum_repr ⟨w.1 j.1, Submodule.subset_span ⟨w.1, w.2, rfl⟩⟩
          have h2 := congrArg Subtype.val h1
          rw [Submodule.coe_sum] at h2
          simpa only [coeff, SetLike.val_smul] using h2.symm
        conv_rhs => rw [hw_repr]
        rw [Finset.sum_mul, map_sum]
        apply Finset.sum_congr rfl
        intro r _
        simp only [queries, LinearMap.coe_mk, AddHom.coe_mk, smul_mul_assoc, map_smul, smul_eq_mul]
      change T_left (combine (fun j : R => queries j (c j.1))) = c i
      rw [hcomb]
      exact LinearMap.congr_fun hT_left (c i)

-- ============================================================
-- Reed-Solomon MDS + Lagrange Duality + Subfield-Trace Repair Engine
-- ============================================================

private lemma RSCode_isMDS {E : Type*} [Field E] {n k : ℕ} (hkn : k ≤ n)
    {ω : Fin n → E} (hω : Function.Injective ω) :
    IsMDS E n k (RSCode E n k ω) := by
  classical
  let evalMap : Polynomial.degreeLT E k →ₗ[E] (Fin n → E) :=
    { toFun := fun f i => (1 : E) * f.1.eval (ω i)
      map_add' := fun f g => by ext i; simp [mul_add]
      map_smul' := fun a f => by ext i; simp [mul_left_comm] }
  have heval_inj_on : ∀ (S : Finset (Fin n)), S.card = k →
      ∀ f : Polynomial.degreeLT E k, (∀ j ∈ S, f.1.eval (ω j) = 0) → f = 0 := by
    intro S hS f hf
    apply Subtype.ext
    by_contra hne
    have hdeg : f.1.natDegree < k := by
      have hfdeg : f.1.degree < k := Polynomial.mem_degreeLT.mp f.2
      rwa [Polynomial.degree_eq_natDegree hne, Nat.cast_lt] at hfdeg
    have hroots_sub : S.image ω ⊆ f.1.roots.toFinset := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
      exact hf j hj
    have hcard_le : k ≤ f.1.natDegree := by
      calc k = S.card := hS.symm
        _ = (S.image ω).card := (Finset.card_image_of_injective S hω).symm
        _ ≤ f.1.roots.toFinset.card := Finset.card_le_card hroots_sub
        _ ≤ f.1.roots.card := Multiset.toFinset_card_le _
        _ ≤ f.1.natDegree := Polynomial.card_roots' f.1
    omega
  have heval_inj : Function.Injective evalMap := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq (by simpa using hkn : k ≤ (Finset.univ : Finset (Fin n)).card)
    apply heval_inj_on S hS f
    intro j _
    have := congrFun hf j
    simpa [evalMap] using this
  constructor
  · have hrange : RSCode E n k ω = LinearMap.range evalMap := rfl
    rw [hrange, LinearMap.finrank_range_of_inj heval_inj]
    rw [(Polynomial.degreeLTEquiv E k).finrank_eq, Module.finrank_fin_fun]
  · intro S hS c₁ c₂ hEq
    apply Subtype.ext
    obtain ⟨f₁, hf₁⟩ := c₁.2
    obtain ⟨f₂, hf₂⟩ := c₂.2
    have hzero : f₁ - f₂ = 0 := by
      apply heval_inj_on S hS (f₁ - f₂)
      intro j hj
      have h1 := congrFun hf₁ j
      have h2 := congrFun hf₂ j
      have h3 : c₁.1 j = c₂.1 j := congrFun hEq ⟨j, hj⟩
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] at h1 h2
      change (f₁.1 - f₂.1).eval (ω j) = 0
      rw [Polynomial.eval_sub, h1, h2, h3, sub_self]
    have hf_eq : f₁ = f₂ := sub_eq_zero.mp hzero
    rw [← hf₁, ← hf₂, hf_eq]

private lemma lagrange_sum_eq_zero {E : Type*} [Field E] {n : ℕ}
    {ω : Fin n → E} (hω : Function.Injective ω)
    {P : Polynomial E} (hP : P.degree < (n - 1 : ℕ)) :
    ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, (ω i - ω j))⁻¹ * P.eval (ω i) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hP_lt_n : P.degree < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_fin]
    exact lt_of_lt_of_le hP (by exact_mod_cast Nat.sub_le n 1)
  have hinterp := Lagrange.eq_interpolate (s := Finset.univ) (v := ω) (f := P)
    (fun a _ b _ h => hω h) hP_lt_n
  have hcoeff0 : P.coeff (n - 1) = 0 := by
    by_cases hP0 : P = 0
    · simp [hP0]
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rwa [Polynomial.degree_eq_natDegree hP0, Nat.cast_lt] at hP
  have hcoeff_eq := congrArg (fun q : Polynomial E => q.coeff (n - 1)) hinterp
  rw [hcoeff0] at hcoeff_eq
  rw [Lagrange.interpolate_apply] at hcoeff_eq
  have hsum_coeff : (∑ i : Fin n, Polynomial.C (P.eval (ω i)) * Lagrange.basis Finset.univ ω i).coeff (n - 1) =
      ∑ i : Fin n, P.eval (ω i) * (Lagrange.basis Finset.univ ω i).coeff (n - 1) := by
    change (Polynomial.lcoeff E (n - 1)) (∑ i : Fin n, Polynomial.C (P.eval (ω i)) * Lagrange.basis Finset.univ ω i) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [Polynomial.lcoeff_apply]
  rw [hsum_coeff] at hcoeff_eq
  have hbasis_coeff : ∀ i : Fin n,
      (Lagrange.basis Finset.univ ω i).coeff (n - 1) =
      (∏ j ∈ Finset.univ.erase i, (ω i - ω j))⁻¹ := by
    intro i
    have hdeg := Lagrange.natDegree_basis (s := Finset.univ) (v := ω)
      (fun a _ b _ h => hω h) (Finset.mem_univ i)
    rw [Finset.card_fin] at hdeg
    rw [← hdeg]
    exact Lagrange.leadingCoeff_basis (s := Finset.univ) (v := ω)
      (fun a _ b _ h => hω h) (Finset.mem_univ i)
  calc ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, (ω i - ω j))⁻¹ * P.eval (ω i)
      = ∑ i : Fin n, P.eval (ω i) * (Lagrange.basis Finset.univ ω i).coeff (n - 1) := by
          apply Finset.sum_congr rfl; intro i _; rw [hbasis_coeff i, mul_comm]
    _ = 0 := hcoeff_eq.symm

private lemma GRSCode_le_dualCode_RSCode {E : Type*} [Field E] {n k : ℕ}
    {ω : Fin n → E} (hω : Function.Injective ω) :
    let v : Fin n → E := fun i => (∏ j ∈ Finset.univ.erase i, (ω i - ω j))⁻¹
    GRSCode E n (n - k) ω v ≤ dualCode E n (RSCode E n k ω) := by
  intro v x hx c hc
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨f, rfl⟩ := hc
  change ∑ i : Fin n, (v i * g.1.eval (ω i)) * (1 * f.1.eval (ω i)) = 0
  by_cases hfg : f.1 * g.1 = 0
  · refine Finset.sum_eq_zero fun i _ => ?_
    have hev : f.1.eval (ω i) * g.1.eval (ω i) = 0 := by
      rw [← Polynomial.eval_mul, hfg, Polynomial.eval_zero]
    calc (v i * g.1.eval (ω i)) * (1 * f.1.eval (ω i))
        = v i * (f.1.eval (ω i) * g.1.eval (ω i)) := by ring
      _ = 0 := by rw [hev, mul_zero]
  · have hf_ne : f.1 ≠ 0 := left_ne_zero_of_mul hfg
    have hg_ne : g.1 ≠ 0 := right_ne_zero_of_mul hfg
    have hf_deg : f.1.natDegree < k := by
      have h := Polynomial.mem_degreeLT.mp f.2
      rwa [Polynomial.degree_eq_natDegree hf_ne, Nat.cast_lt] at h
    have hg_deg : g.1.natDegree < n - k := by
      have h := Polynomial.mem_degreeLT.mp g.2
      rwa [Polynomial.degree_eq_natDegree hg_ne, Nat.cast_lt] at h
    have hP_deg : (f.1 * g.1).degree < (n - 1 : ℕ) := by
      rw [Polynomial.degree_eq_natDegree hfg, Polynomial.natDegree_mul hf_ne hg_ne, Nat.cast_lt]
      omega
    have hsum := lagrange_sum_eq_zero hω hP_deg
    have hEq : ∑ i : Fin n, (v i * g.1.eval (ω i)) * (1 * f.1.eval (ω i)) =
        ∑ i : Fin n, v i * (f.1 * g.1).eval (ω i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Polynomial.eval_mul]
      ring
    rw [hEq]
    exact hsum

private lemma RSCode_hasLinearRepair_of_subspace {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E]
    (Fi : IntermediateField F E) {n k d : ℕ} (hkd : k < d) (hdn : d < n)
    {ω : Fin n → E} (hω : Function.Injective ω)
    (i : Fin n) (hω_Fi : ∀ j : Fin n, j ≠ i → ω j ∈ Fi)
    (Si : Submodule Fi E)
    (hSi_span : (⨆ t : Fin (d - k + 1), Si.map (LinearMap.mulRight Fi ((ω i) ^ t.1))) = ⊤)
    (R : Finset (Fin n)) (hiR : i ∉ R) (hR : R.card = d) :
    HasLinearRepair F E (RSCode E n k ω) i R
      (d * Module.finrank Fi Si * Module.finrank F Fi) := by
  classical
  have : Fintype Fi := Fintype.ofFinite Fi
  let s := d - k + 1
  let r := Module.finrank Fi Si
  let f := Module.finrank F Fi
  let eSi := Module.finBasis Fi Si
  let bFi := Module.finBasis F Fi
  let v : Fin n → E := fun j => (∏ u ∈ Finset.univ.erase j, (ω j - ω u))⁻¹
  let S_miss : Finset (Fin n) := (Finset.univ.erase i) \ R
  let hpoly : Polynomial E := ∏ u ∈ S_miss, (Polynomial.X - Polynomial.C (ω u))
  have hS_miss_card : S_miss.card = n - 1 - d := by
    have hR_sub : R ⊆ Finset.univ.erase i := fun j hj =>
      Finset.mem_erase.mpr ⟨fun hji => hiR (hji ▸ hj), Finset.mem_univ j⟩
    rw [Finset.card_sdiff_of_subset hR_sub, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_fin, hR]
  have hh_deg : hpoly.natDegree = n - 1 - d := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun u _ => Polynomial.monic_X_sub_C (ω u))]
    simp [hS_miss_card]
  have hdual_t : ∀ (t : Fin s) (c : Fin n → E), c ∈ RSCode E n k ω →
      ∑ j : Fin n, v j * (ω j) ^ t.1 * hpoly.eval (ω j) * c j = 0 := by
    intro t c hc
    let g : Polynomial E := Polynomial.X ^ t.1 * hpoly
    have hg_mem : g ∈ Polynomial.degreeLT E (n - k) := by
      rw [Polynomial.mem_degreeLT]
      by_cases hg0 : g = 0
      · simp [hg0]
      · rw [Polynomial.degree_eq_natDegree hg0, Nat.cast_lt]
        have hle := Polynomial.natDegree_mul_le (p := Polynomial.X ^ t.1) (q := hpoly)
        rw [Polynomial.natDegree_X_pow, hh_deg] at hle
        have ht : t.1 < d - k + 1 := t.2
        change (Polynomial.X ^ t.1 * hpoly).natDegree < n - k
        omega
    have hgrs : (fun j : Fin n => v j * g.eval (ω j)) ∈ GRSCode E n (n - k) ω v :=
      ⟨⟨g, hg_mem⟩, rfl⟩
    have hsum0 := GRSCode_le_dualCode_RSCode (k := k) hω hgrs c hc
    refine (Eq.trans ?_ hsum0)
    apply Finset.sum_congr rfl
    intro j _
    simp only [g, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  have hvi_ne : v i ≠ 0 := by
    apply inv_ne_zero
    exact Finset.prod_ne_zero_iff.mpr fun u hu =>
      sub_ne_zero.mpr fun heq => (Finset.mem_erase.mp hu).1 (hω heq).symm
  have hhi_ne : hpoly.eval (ω i) ≠ 0 := by
    simp only [hpoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun u hu =>
      sub_ne_zero.mpr fun heq => (Finset.mem_erase.mp (Finset.mem_sdiff.mp hu).1).1 (hω heq).symm
  have hvhi_ne : v i * hpoly.eval (ω i) ≠ 0 := mul_ne_zero hvi_ne hhi_ne
  let T : E →ₗ[Fi] (Fin r × Fin s → Fi) :=
    { toFun := fun y p => Algebra.trace Fi E ((eSi p.1).1 * (ω i) ^ p.2.1 * (v i * hpoly.eval (ω i)) * y)
      map_add' := fun y₁ y₂ => by ext p; simp [mul_add, map_add]
      map_smul' := fun c y => by
        ext p
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul_comm, map_smul] }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hmul_y : (v i * hpoly.eval (ω i)) * y = 0 := by
      apply trace_eq_zero_of_mul_all (F := Fi)
      intro z
      have hz_top : z ∈ ⨆ t : Fin s, Si.map (LinearMap.mulRight Fi ((ω i) ^ t.1)) := by
        rw [hSi_span]; trivial
      have hle_ker : (⨆ t : Fin s, Si.map (LinearMap.mulRight Fi ((ω i) ^ t.1))) ≤
          LinearMap.ker ((Algebra.trace Fi E).comp (LinearMap.mulRight Fi ((v i * hpoly.eval (ω i)) * y))) := by
        rw [iSup_le_iff]
        intro t
        rw [Submodule.map_le_iff_le_comap]
        have hSi_eq : Si = Submodule.span Fi (Set.range (fun m : Fin r => (eSi m).1)) := by
          apply le_antisymm
          · intro w hw
            have hrepr := eSi.sum_repr ⟨w, hw⟩
            have hval := congrArg Subtype.val hrepr
            simp only [Submodule.coe_sum, Submodule.coe_smul] at hval
            rw [← hval]
            exact Submodule.sum_mem _ fun m _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
          · rw [Submodule.span_le]; rintro _ ⟨m, rfl⟩; exact (eSi m).2
        rw [hSi_eq, Submodule.span_le]
        rintro _ ⟨m, rfl⟩
        change Algebra.trace Fi E (((eSi m).1 * (ω i) ^ t.1) * ((v i * hpoly.eval (ω i)) * y)) = 0
        rw [← mul_assoc]
        exact congrFun hy (m, t)
      exact hle_ker hz_top
    exact (mul_eq_zero.mp hmul_y).resolve_left hvhi_ne
  obtain ⟨T_left, hT_left⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hT_inj)
  let pairEquiv : Fin r × Fin f ≃ Fin (r * f) := finProdFinEquiv
  let dims : R → ℕ := fun _ => r * f
  let queries : ∀ j : R, E →ₗ[F] (Fin (r * f) → F) := fun j =>
    { toFun := fun y idx =>
        let pq := pairEquiv.symm idx
        bFi.repr (Algebra.trace Fi E ((eSi pq.1).1 * v j.1 * hpoly.eval (ω j.1) * y)) pq.2
      map_add' := fun y₁ y₂ => by
        ext idx
        simp [mul_add, map_add]
      map_smul' := fun c y => by
        funext idx
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        have hsmul : (eSi (pairEquiv.symm idx).1).1 * v j.1 * hpoly.eval (ω j.1) * (c • y) =
            (algebraMap F Fi c) • ((eSi (pairEquiv.symm idx).1).1 * v j.1 * hpoly.eval (ω j.1) * y) := by
          rw [mul_smul_comm, IsScalarTower.algebraMap_smul]
        rw [hsmul, map_smul, IsScalarTower.algebraMap_smul, map_smul, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul] }
  let rebuild : (∀ j : R, Fin (r * f) → F) →ₗ[F] (Fin r × Fin s → Fi) :=
    { toFun := fun vals p =>
        - ∑ j : R,
            (⟨ω j.1, hω_Fi j.1 (fun hji => hiR (hji ▸ j.2))⟩ : Fi) ^ p.2.1 *
              ∑ q : Fin f, vals j (pairEquiv (p.1, q)) • bFi q
      map_add' := fun v₁ v₂ => by
        funext p
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, mul_add, neg_add]
      map_smul' := fun c v => by
        funext p
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        rw [smul_neg, Finset.smul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [← mul_smul_comm]
        congr 1
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro q _
        rw [mul_smul] }
  let recover : (∀ j : R, Fin (r * f) → F) →ₗ[F] E :=
    (T_left.restrictScalars F).comp rebuild
  refine ⟨dims, queries, recover, ?_, ?_⟩
  · simp only [dims, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hR, smul_eq_mul]
    rw [mul_assoc]
  · intro c hc
    have hreb : rebuild (fun j : R => queries j (c j.1)) = T (c i) := by
      funext p
      have hsum_val : ∀ j : R,
          ∑ q : Fin f, queries j (c j.1) (pairEquiv (p.1, q)) • bFi q =
          Algebra.trace Fi E ((eSi p.1).1 * v j.1 * hpoly.eval (ω j.1) * c j.1) := by
        intro j
        have h1 : ∀ q : Fin f,
            queries j (c j.1) (pairEquiv (p.1, q)) =
            bFi.repr (Algebra.trace Fi E ((eSi p.1).1 * v j.1 * hpoly.eval (ω j.1) * c j.1)) q := by
          intro q
          simp [queries]
        simp_rw [h1]
        exact bFi.sum_repr _
      change (- ∑ j : R,
          (⟨ω j.1, hω_Fi j.1 (fun hji => hiR (hji ▸ j.2))⟩ : Fi) ^ p.2.1 *
            ∑ q : Fin f, queries j (c j.1) (pairEquiv (p.1, q)) • bFi q) =
          Algebra.trace Fi E ((eSi p.1).1 * (ω i) ^ p.2.1 * (v i * hpoly.eval (ω i)) * c i)
      simp_rw [hsum_val]
      have hdual := hdual_t p.2 c hc
      have htr0 : Algebra.trace Fi E ((eSi p.1).1 *
          ∑ j : Fin n, v j * (ω j) ^ p.2.1 * hpoly.eval (ω j) * c j) = 0 := by
        rw [hdual, mul_zero, map_zero]
      rw [Finset.mul_sum, map_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at htr0
      have hi_eq : Algebra.trace Fi E ((eSi p.1).1 * (v i * (ω i) ^ p.2.1 * hpoly.eval (ω i) * c i)) =
          - ∑ j ∈ Finset.univ.erase i,
              Algebra.trace Fi E ((eSi p.1).1 * (v j * (ω j) ^ p.2.1 * hpoly.eval (ω j) * c j)) :=
        eq_neg_of_add_eq_zero_left htr0
      have hi_rearr : (eSi p.1).1 * (ω i) ^ p.2.1 * (v i * hpoly.eval (ω i)) * c i =
          (eSi p.1).1 * (v i * (ω i) ^ p.2.1 * hpoly.eval (ω i) * c i) := by ring
      rw [hi_rearr, hi_eq]
      congr 1
      have hR_sub : R ⊆ Finset.univ.erase i := fun j hj =>
        Finset.mem_erase.mpr ⟨fun hji => hiR (hji ▸ hj), Finset.mem_univ j⟩
      rw [← Finset.sum_subset hR_sub]
      · rw [← Finset.sum_coe_sort R]
        apply Finset.sum_congr rfl
        intro j _
        let ωj_Fi : Fi := ⟨ω j.1, hω_Fi j.1 (fun hji => hiR (hji ▸ j.2))⟩
        have hsmul_in : (eSi p.1).1 * (v j.1 * (ω j.1) ^ p.2.1 * hpoly.eval (ω j.1) * c j.1) =
            (ωj_Fi ^ p.2.1) • ((eSi p.1).1 * v j.1 * hpoly.eval (ω j.1) * c j.1) := by
          change _ = ((ωj_Fi ^ p.2.1 : Fi) : E) * _
          have hcoe : ((ωj_Fi ^ p.2.1 : Fi) : E) = (ω j.1) ^ p.2.1 := by simp [ωj_Fi]
          rw [hcoe]; ring
        rw [hsmul_in, map_smul, smul_eq_mul]
      · intro j hj_erase hj_notR
        have hj_miss : j ∈ S_miss := Finset.mem_sdiff.mpr ⟨hj_erase, hj_notR⟩
        have hh0 : hpoly.eval (ω j) = 0 := by
          simp only [hpoly, Polynomial.eval_prod]
          exact Finset.prod_eq_zero hj_miss (by simp)
        simp [hh0]
    change T_left (rebuild (fun j : R => queries j (c j.1))) = c i
    rw [hreb]
    exact LinearMap.congr_fun hT_left (c i)

-- ============================================================
-- Existence of element of prescribed degree in a finite field
-- ============================================================

private lemma exists_elem_of_finrank {p n d : ℕ} [Fact (Nat.Prime p)] (_hn : 0 < n)
    (E : Type*) [Field E] [Fintype E] [Algebra (ZMod p) E]
    (hcard : Fintype.card E = p ^ n) (hd : 0 < d) (hdvd : d ∣ n) :
    ∃ α : E, Module.finrank (ZMod p) (IntermediateField.adjoin (ZMod p) ({α} : Set E)) = d := by
  classical
  have hp : Nat.Prime p := Fact.out
  have : CharP E p := charP_of_injective_algebraMap (algebraMap (ZMod p) E).injective p
  obtain ⟨K, _, hKcard⟩ := card_frobenius_fixed (E := E) p n d hcard hd hdvd
  have : Fintype K := Fintype.ofFinite K
  have hKcard' : Fintype.card K = p ^ d := by rw [← Nat.card_eq_fintype_card]; exact hKcard
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  let α : E := (g : K).1
  let L : IntermediateField (ZMod p) E := IntermediateField.adjoin (ZMod p) ({α} : Set E)
  have hL_le_K : (L : Set E) ⊆ (K : Set E) := by
    let K_if : IntermediateField (ZMod p) E :=
      { K with
        algebraMap_mem' := fun c => by
          have hc : algebraMap (ZMod p) E c = (c.val : E) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val c]
            rw [map_natCast]
          rw [hc]
          exact natCast_mem K c.val }
    have hle : L ≤ K_if := IntermediateField.adjoin_le_iff.mpr (by
      rintro _ rfl; exact (g : K).2)
    exact fun x hx => hle hx
  have hK_le_L : (K : Set E) ⊆ (L : Set E) := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0]; exact L.zero_mem
    · let u : Kˣ := Units.mk0 ⟨x, hx⟩ (fun h => hx0 (congrArg Subtype.val h))
      obtain ⟨k, hk⟩ := hg u
      have hpow_in : α ^ k ∈ L := by
        cases k with
        | ofNat m =>
          simpa using L.toSubalgebra.pow_mem (IntermediateField.subset_adjoin (ZMod p) _ rfl) m
        | negSucc m =>
          rw [zpow_negSucc]
          exact L.inv_mem (L.toSubalgebra.pow_mem (IntermediateField.subset_adjoin (ZMod p) _ rfl) (m + 1))
      have heq : α ^ k = x := by
        have h1 : ((g ^ k : Kˣ) : K) = (u : K) := congrArg Units.val hk
        have h2 : (((g ^ k : Kˣ) : K) : E) = x := congrArg Subtype.val h1
        rw [← h2]
        have h3 : ((((g : K) : E)) ^ k) = (((g ^ k : Kˣ) : K) : E) := by
          cases k with
          | ofNat m => simp
          | negSucc m => simp
        exact h3
      rwa [heq] at hpow_in
  have : Fintype L := Fintype.ofFinite L
  have hLcard : Fintype.card L = p ^ d := by
    rw [← hKcard']
    refine Fintype.card_congr ?_
    exact
      { toFun := fun x => ⟨x.1, hL_le_K x.2⟩
        invFun := fun x => ⟨x.1, hK_le_L x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hLcard2 : Fintype.card L = p ^ Module.finrank (ZMod p) L := by
    rw [card_eq_pow_finrank (F := ZMod p) (E := L), ZMod.card]
  exact ⟨α, Nat.pow_right_injective hp.two_le (hLcard2.symm.trans hLcard)⟩

-- ============================================================
-- Proof of claim_2 (Theorem 3)
-- ============================================================

theorem prove_claim_2 : claim_2 := by
  intro n k hk hkn
  classical
  let r := n - k
  let m := Nat.primeCounting r
  have hm_lt_n : m < n := by
    have hle : m ≤ r := by
      have h1 : m = ((Finset.range (r + 1)).filter Nat.Prime).card := by
        simp only [m, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      rw [h1]
      have hsub : (Finset.range (r + 1)).filter Nat.Prime ⊆ Finset.Icc 1 r := by
        intro x hx
        rw [Finset.mem_filter, Finset.mem_range] at hx
        rw [Finset.mem_Icc]
        exact ⟨hx.2.one_lt.le, Nat.lt_succ_iff.mp hx.1⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    omega
  obtain ⟨q, hqn, hq_prime⟩ := Nat.exists_infinite_primes (max n 2)
  have : Fact (Nat.Prime q) := ⟨hq_prime⟩
  let ps : Fin m → ℕ := fun i => Nat.nth Nat.Prime i.1
  have hps_prime : ∀ i : Fin m, Nat.Prime (ps i) :=
    fun i => Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.1
  have hps_inj : Function.Injective ps := fun a b h =>
    Fin.ext ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h)
  have hps_le_r : ∀ i : Fin m, ps i ≤ r := by
    intro i
    have hlt : Nat.primeCounting' (ps i) < Nat.primeCounting' (r + 1) := by
      rw [Nat.primeCounting'_nth_eq]
      exact i.2
    have hlt_val : ps i < r + 1 := by
      by_contra hge
      push Not at hge
      have hmono := Nat.monotone_primeCounting' hge
      omega
    omega
  let L : ℕ := ∏ i : Fin m, ps i
  have hL_pos : 0 < L := Finset.prod_pos fun i _ => (hps_prime i).pos
  have : NeZero L := ⟨hL_pos.ne'⟩
  let E := GaloisField q L
  have : Fintype E := Fintype.ofFinite E
  have hE_card : Fintype.card E = q ^ L := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card q L hL_pos.ne']
  have hE_fin : Module.finrank (ZMod q) E = L := by
    have h1 := card_eq_pow_finrank (F := ZMod q) (E := E)
    rw [hE_card, ZMod.card] at h1
    exact (Nat.pow_right_injective hq_prime.two_le h1).symm
  have hex_α : ∀ i : Fin m, ∃ a : E,
      Module.finrank (ZMod q) (IntermediateField.adjoin (ZMod q) ({a} : Set E)) = ps i := by
    intro i
    exact exists_elem_of_finrank hL_pos E hE_card (hps_prime i).pos
      (Finset.dvd_prod_of_mem ps (Finset.mem_univ i))
  choose α_m hα_m using hex_α
  let ω : Fin n → E := fun j =>
    if hj : j.1 < m then α_m ⟨j.1, hj⟩
    else algebraMap (ZMod q) E (j.1 : ZMod q)
  have hα_deg_gt : ∀ i : Fin m, 1 < Module.finrank (ZMod q) (IntermediateField.adjoin (ZMod q) ({α_m i} : Set E)) := by
    intro i; rw [hα_m i]; exact (hps_prime i).one_lt
  have hα_not_base : ∀ (i : Fin m) (c : ZMod q), α_m i ≠ algebraMap (ZMod q) E c := by
    intro i c hEq
    have hle : IntermediateField.adjoin (ZMod q) ({α_m i} : Set E) = ⊥ := by
      rw [eq_bot_iff, IntermediateField.adjoin_le_iff]
      rintro _ rfl
      rw [hEq]
      exact (⊥ : IntermediateField (ZMod q) E).algebraMap_mem c
    have h1 := hα_deg_gt i
    rw [hle, IntermediateField.finrank_bot] at h1
    omega
  have hω_inj : Function.Injective ω := by
    intro a b hab
    by_cases ha : a.1 < m <;> by_cases hb : b.1 < m
    · simp only [ω, ha, hb, ↓reduceDIte] at hab
      have hdeg_eq : ps ⟨a.1, ha⟩ = ps ⟨b.1, hb⟩ := by
        rw [← hα_m ⟨a.1, ha⟩, ← hα_m ⟨b.1, hb⟩, hab]
      have hidx := hps_inj hdeg_eq
      exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) hidx)
    · simp only [ω, ha, hb, ↓reduceDIte] at hab
      exact absurd hab (hα_not_base ⟨a.1, ha⟩ _)
    · simp only [ω, ha, hb, ↓reduceDIte] at hab
      exact absurd hab.symm (hα_not_base ⟨b.1, hb⟩ _)
    · simp only [ω, ha, hb, ↓reduceDIte] at hab
      have hcast : (a.1 : ZMod q) = (b.1 : ZMod q) := (algebraMap (ZMod q) E).injective hab
      have ha_lt : a.1 < q := lt_of_lt_of_le a.2 (le_trans (le_max_left n 2) hqn)
      have hb_lt : b.1 < q := lt_of_lt_of_le b.2 (le_trans (le_max_left n 2) hqn)
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hval
      exact Fin.ext hval
  let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.1 < m)
  have hS_card : S.card = m := by
    let emb : Fin m ↪ Fin n :=
      ⟨fun i => ⟨i.1, lt_trans i.2 hm_lt_n⟩,
        fun a b h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)⟩
    have hS_eq : S = Finset.univ.map emb := by
      ext j
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      constructor
      · intro hj; exact ⟨⟨j.1, hj⟩, rfl⟩
      · rintro ⟨i, rfl⟩; exact i.2
    rw [hS_eq, Finset.card_map, Finset.card_fin]
  refine ⟨ZMod q, E, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ω, hω_inj, S, hS_card, ?_⟩
  intro i hiS
  have hi_lt : i.1 < m := (Finset.mem_filter.mp hiS).2
  let i' : Fin m := ⟨i.1, hi_lt⟩
  let di : ℕ := ps i' + k - 1
  have hpi_gt1 : 1 < ps i' := (hps_prime i').one_lt
  have hpi_le_r : ps i' ≤ r := hps_le_r i'
  refine ⟨di, by omega, by omega, ?_⟩
  intro R hiR hR
  let Fi : IntermediateField (ZMod q) E :=
    IntermediateField.adjoin (ZMod q) (α_m '' {j : Fin m | j ≠ i'})
  have hFi_deg : Module.finrank (ZMod q) Fi = ∏ j ∈ Finset.univ.erase i', ps j := by
    let e : Fin (m - 1) ≃ {j : Fin m // j ≠ i'} :=
      (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique])).symm
    let α' : Fin (m - 1) → E := fun t => α_m (e t).1
    have hrange : Set.range α' = α_m '' {j : Fin m | j ≠ i'} := by
      ext x
      constructor
      · rintro ⟨t, rfl⟩; exact ⟨(e t).1, (e t).2, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨e.symm ⟨j, hj⟩, by simp [α']⟩
    have hFi_eq : Fi = IntermediateField.adjoin (ZMod q) (Set.range α') := by rw [hrange]
    have h8 := prove_claim_8 (ZMod q) E (m - 1) α' (fun t => Algebra.IsIntegral.isIntegral (α' t))
    rw [hFi_eq, h8]
    have hcongr : Finset.univ.lcm (fun t : Fin (m - 1) =>
        Module.finrank (ZMod q) (IntermediateField.adjoin (ZMod q) ({α' t} : Set E))) =
        Finset.univ.lcm (fun t : Fin (m - 1) => ps (e t).1) := by
      congr 1; funext t; exact hα_m (e t).1
    rw [hcongr]
    rw [finset_lcm_of_distinct_primes Finset.univ (fun t : Fin (m - 1) => ps (e t).1)
      (fun t _ => hps_prime (e t).1)
      (fun a _ b _ hab => e.injective (Subtype.ext (hps_inj hab)))]
    rw [← Finset.prod_coe_sort (Finset.univ.erase i') ps]
    refine Fintype.prod_equiv (e.trans (Equiv.subtypeEquivRight (by simp))) _ _ (fun _ => rfl)
  have hE_over_Fi : Module.finrank Fi E = ps i' := by
    have hmul := Module.finrank_mul_finrank (ZMod q) Fi E
    rw [hFi_deg, hE_fin] at hmul
    have hL_split : L = (∏ j ∈ Finset.univ.erase i', ps j) * ps i' := by
      rw [mul_comm]; exact (Finset.mul_prod_erase Finset.univ ps (Finset.mem_univ i')).symm
    have hmul2 : (∏ j ∈ Finset.univ.erase i', ps j) * Module.finrank Fi E =
        (∏ j ∈ Finset.univ.erase i', ps j) * ps i' := hmul.trans hL_split
    have hprod_pos : 0 < ∏ j ∈ Finset.univ.erase i', ps j :=
      Finset.prod_pos fun j _ => (hps_prime j).pos
    exact Nat.eq_of_mul_eq_mul_left hprod_pos hmul2
  have hω_in_Fi : ∀ j : Fin n, j ≠ i → ω j ∈ Fi := by
    intro j hji
    by_cases hj : j.1 < m
    · simp only [ω, hj, ↓reduceDIte]
      have hjne : (⟨j.1, hj⟩ : Fin m) ≠ i' :=
        fun h => hji (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
      exact IntermediateField.subset_adjoin (ZMod q) _ ⟨⟨j.1, hj⟩, hjne, rfl⟩
    · simp only [ω, hj, ↓reduceDIte]
      exact Fi.algebraMap_mem _
  let Si : Submodule Fi E := Submodule.span Fi ({(1 : E)} : Set E)
  have hSi_fin : Module.finrank Fi Si = 1 := by
    have hle : Module.finrank Fi Si ≤ 1 := finrank_span_singleton_le_one (R := Fi) (1 : E)
    have hpos : 0 < Module.finrank Fi Si := by
      have hnt : Nontrivial Si := ⟨⟨⟨1, Submodule.subset_span rfl⟩, 0, fun h =>
        one_ne_zero (congrArg Subtype.val h)⟩⟩
      exact Module.finrank_pos
    omega
  have hSi_span : (⨆ t : Fin (di - k + 1), Si.map (LinearMap.mulRight Fi ((ω i) ^ t.1))) = ⊤ := by
    have hdi_eq : di - k + 1 = ps i' := by omega
    have hωi_eq : ω i = α_m i' := by simp [ω, hi_lt, i']
    let Fiα : IntermediateField Fi E := IntermediateField.adjoin Fi ({ω i} : Set E)
    have hFiα_top : Fiα = ⊤ := by
      have hdeg_all : Module.finrank (ZMod q) (IntermediateField.adjoin (ZMod q) (Set.range α_m)) = L := by
        have h8 := prove_claim_8 (ZMod q) E m α_m (fun j => Algebra.IsIntegral.isIntegral (α_m j))
        rw [h8]
        have hcongr : Finset.univ.lcm (fun j : Fin m =>
            Module.finrank (ZMod q) (IntermediateField.adjoin (ZMod q) ({α_m j} : Set E))) =
            Finset.univ.lcm ps := by
          congr 1; funext j; exact hα_m j
        rw [hcongr]
        exact finset_lcm_of_distinct_primes Finset.univ ps (fun j _ => hps_prime j)
          (fun a _ b _ h => hps_inj h)
      have hall_top : IntermediateField.adjoin (ZMod q) (Set.range α_m) = ⊤ :=
        IntermediateField.eq_of_le_of_finrank_eq le_top (by rw [hdeg_all, IntermediateField.finrank_top', hE_fin])
      have hall_le : IntermediateField.adjoin (ZMod q) (Set.range α_m) ≤ Fiα.restrictScalars (ZMod q) :=
        IntermediateField.adjoin_le_iff.mpr (by
          rintro _ ⟨j, rfl⟩
          by_cases hji : j = i'
          · subst hji; rw [← hωi_eq]; exact IntermediateField.subset_adjoin Fi _ rfl
          · exact Fiα.algebraMap_mem ⟨α_m j, IntermediateField.subset_adjoin (ZMod q) _ ⟨j, hji, rfl⟩⟩)
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ IntermediateField.adjoin (ZMod q) (Set.range α_m) := by rw [hall_top]; trivial
      exact hall_le hx
    let pb := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := Fi) (ω i))
    have hpb_dim : pb.dim = ps i' := by
      have h1 : Module.finrank Fi Fiα = pb.dim := pb.finrank
      have h2 : Module.finrank Fi Fiα = Module.finrank Fi E := by
        rw [hFiα_top, IntermediateField.finrank_top']
      omega
    rw [eq_top_iff]
    intro x _
    have hx_mem : x ∈ Fiα := by rw [hFiα_top]; trivial
    have hx_repr := pb.basis.sum_repr ⟨x, hx_mem⟩
    have hval := congrArg Fiα.val hx_repr
    rw [map_sum] at hval
    have hx_eq : x = ∑ t : Fin pb.dim, (pb.basis.repr ⟨x, hx_mem⟩ t) • ((1 : E) * (ω i) ^ t.1) := by
      calc x = ∑ t : Fin pb.dim, (pb.basis.repr ⟨x, hx_mem⟩ t).1 * ((pb.basis t : Fiα) : E) := hval.symm
        _ = ∑ t : Fin pb.dim, (pb.basis.repr ⟨x, hx_mem⟩ t) • ((1 : E) * (ω i) ^ t.1) := by
            apply Finset.sum_congr rfl
            intro t _
            simp [pb, IntermediateField.smul_def]
    rw [hx_eq]
    refine Submodule.sum_mem _ fun t _ => ?_
    refine Submodule.smul_mem _ _ ?_
    exact Submodule.mem_iSup_of_mem
      (p := fun u : Fin (di - k + 1) => Si.map (LinearMap.mulRight Fi ((ω i) ^ u.1)))
      ⟨t.1, by omega⟩ ⟨(1 : E), Submodule.subset_span rfl, rfl⟩
  have hrep := RSCode_hasLinearRepair_of_subspace (F := ZMod q) Fi (by omega : k < di)
    (by omega : di < n) hω_inj i hω_in_Fi Si hSi_span R hiR hR
  refine ⟨di * Module.finrank Fi Si * Module.finrank (ZMod q) Fi, ?_, hrep⟩
  rw [hSi_fin, mul_one, hFi_deg, hE_fin]
  have hdi_eq : di + 1 - k = ps i' := by omega
  rw [hdi_eq]
  have hL_split : (∏ j ∈ Finset.univ.erase i', ps j) * ps i' = L := by
    rw [mul_comm]; exact Finset.mul_prod_erase Finset.univ ps (Finset.mem_univ i')
  rw [mul_assoc, hL_split]

-- ============================================================
-- Proof of claim_3 (Theorem 4: Main Construction)
-- ============================================================

theorem prove_claim_3 : claim_3 := by
  intro p _ k d n hk hkd hdn K _ _ _ α s hα_deg hK_deg
  classical
  have hs : s ≠ 0 := by omega
  let ps : Fin n → ℕ := fun j => nthPrimeMod1 s j.1
  have hps_prime : ∀ j : Fin n, Nat.Prime (ps j) := fun j => (nthPrimeMod1_spec hs j.1).1
  have hps_mod : ∀ j : Fin n, ps j ≡ 1 [MOD s] := fun j => (nthPrimeMod1_spec hs j.1).2
  have hps_inj : Function.Injective ps := fun a b h =>
    Fin.ext ((nthPrimeMod1_strictMono hs).injective h)
  have hα_inj : Function.Injective α := by
    intro a b hab
    have hdeg_eq : ps a = ps b := by
      change nthPrimeMod1 s a.1 = nthPrimeMod1 s b.1
      rw [← hα_deg a, ← hα_deg b, hab]
    exact hps_inj hdeg_eq
  refine ⟨RSCode_isMDS (by omega : k ≤ n) hα_inj, ?_⟩
  intro i R hiR hR
  let F := IntermediateField.adjoin (ZMod p) (Set.range α)
  let Fi := IntermediateField.adjoin (ZMod p) (α '' {j : Fin n | j ≠ i})
  -- Primitive element β of finite field K over F
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  let β : K := (g : K)
  have hβ_gen : IntermediateField.adjoin F ({β} : Set K) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx0 : x = 0
    · rw [hx0]; exact (IntermediateField.adjoin F ({β} : Set K)).zero_mem
    · let u : Kˣ := Units.mk0 x hx0
      obtain ⟨m, hm⟩ := hg u
      have hpow : β ^ m ∈ IntermediateField.adjoin F ({β} : Set K) := by
        cases m with
        | ofNat r =>
          rw [Int.ofNat_eq_natCast, zpow_natCast]
          exact (IntermediateField.adjoin F ({β} : Set K)).toSubalgebra.pow_mem
            (IntermediateField.subset_adjoin F _ rfl) r
        | negSucc r =>
          rw [zpow_negSucc]
          exact (IntermediateField.adjoin F ({β} : Set K)).inv_mem
            ((IntermediateField.adjoin F ({β} : Set K)).toSubalgebra.pow_mem
              (IntermediateField.subset_adjoin F _ rfl) (r + 1))
      have heq : β ^ m = x := by
        have h1 : ((g ^ m : Kˣ) : K) = (u : K) := congrArg Units.val hm
        simpa [β, u] using h1
      rwa [heq] at hpow
  obtain ⟨hSi_fin, hSi_span⟩ :=
    prove_claim_4 p k d n hk hkd hdn ps hps_inj hps_prime hps_mod K α hα_deg hK_deg β hβ_gen i
  let S₁ : Submodule Fi K := Submodule.span Fi
    {x : K | ∃ (u : Fin s) (q : Fin ((ps i - 1) / s)), x = β ^ u.1 * (α i) ^ (u.1 + q.1 * s)}
  let S₂ : Submodule Fi K := Submodule.span Fi
    {∑ t : Fin s, β ^ t.1 * (α i) ^ (ps i - 1)}
  let Si : Submodule Fi K := S₁ ⊔ S₂
  have hα_in_Fi : ∀ j : Fin n, j ≠ i → α j ∈ Fi := fun j hji =>
    IntermediateField.subset_adjoin (ZMod p) _ ⟨j, hji, rfl⟩
  have hrep := RSCode_hasLinearRepair_of_subspace (F := ZMod p) Fi hkd hdn hα_inj i hα_in_Fi
    Si hSi_span R hiR hR
  have hK_fin : Module.finrank (ZMod p) K = s * ∏ j : Fin n, ps j :=
    prove_claim_5 p k d n hk hkd hdn K α hα_deg hK_deg
  have hFi_deg : Module.finrank (ZMod p) Fi = ∏ j ∈ Finset.univ.erase i, ps j := by
    let e : Fin (n - 1) ≃ {j : Fin n // j ≠ i} :=
      (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique])).symm
    let α' : Fin (n - 1) → K := fun t => α (e t).1
    have hrange : Set.range α' = α '' {j : Fin n | j ≠ i} := by
      ext x
      constructor
      · rintro ⟨t, rfl⟩; exact ⟨(e t).1, (e t).2, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨e.symm ⟨j, hj⟩, by simp [α']⟩
    have hFi_eq : Fi = IntermediateField.adjoin (ZMod p) (Set.range α') := by rw [hrange]
    have h8 := prove_claim_8 (ZMod p) K (n - 1) α' (fun t => Algebra.IsIntegral.isIntegral (α' t))
    rw [hFi_eq, h8]
    have hcongr : Finset.univ.lcm (fun t : Fin (n - 1) =>
        Module.finrank (ZMod p) (IntermediateField.adjoin (ZMod p) ({α' t} : Set K))) =
        Finset.univ.lcm (fun t : Fin (n - 1) => ps (e t).1) := by
      congr 1; funext t; exact hα_deg (e t).1
    rw [hcongr]
    rw [finset_lcm_of_distinct_primes Finset.univ (fun t : Fin (n - 1) => ps (e t).1)
      (fun t _ => hps_prime (e t).1)
      (fun a _ b _ hab => e.injective (Subtype.ext (hps_inj hab)))]
    rw [← Finset.prod_coe_sort (Finset.univ.erase i) ps]
    refine Fintype.prod_equiv (e.trans (Equiv.subtypeEquivRight (by simp))) _ _ (fun _ => rfl)
  refine ⟨d * Module.finrank Fi Si * Module.finrank (ZMod p) Fi, ?_, hrep⟩
  have hsi_eq : d + 1 - k = s := by omega
  rw [hsi_eq, hSi_fin, hFi_deg, hK_fin]
  have hprod : ps i * ∏ j ∈ Finset.univ.erase i, ps j = ∏ j : Fin n, ps j :=
    Finset.mul_prod_erase Finset.univ ps (Finset.mem_univ i)
  calc d * ps i * (∏ j ∈ Finset.univ.erase i, ps j) * s
      = d * (s * (ps i * ∏ j ∈ Finset.univ.erase i, ps j)) := by ring
    _ = d * (s * ∏ j : Fin n, ps j) := by rw [hprod]

-- ============================================================
-- Systematic Parity-Check Matrix Helpers & Proof of claim_11 (Claim 1)
-- ============================================================

private lemma dualCode_eq_vecMul_of_sysH {E : Type*} [Field E] {n k : ℕ} (hkn : k ≤ n)
    {C : Submodule E (Fin n → E)}
    (H : Matrix (Fin (n - k)) (Fin n) E)
    (hH_ker : ∀ c : Fin n → E, c ∈ C ↔ H.mulVec c = 0)
    (hH_id : ∀ u v : Fin (n - k), H u ⟨k + v.1, by omega⟩ = if u = v then 1 else 0)
    {x : Fin n → E} (hx : x ∈ dualCode E n C) :
    x = H.vecMul (fun u : Fin (n - k) => x ⟨k + u.1, by omega⟩) := by
  let b : Fin (n - k) → E := fun u => x ⟨k + u.1, by omega⟩
  have hHb_dual : H.vecMul b ∈ dualCode E n C := by
    intro c hc
    have hHc : H.mulVec c = 0 := (hH_ker c).mp hc
    calc ∑ i : Fin n, H.vecMul b i * c i
        = ∑ i : Fin n, (∑ u : Fin (n - k), b u * H u i) * c i := by
            apply Finset.sum_congr rfl; intro i _; simp [Matrix.vecMul, dotProduct]
      _ = ∑ u : Fin (n - k), b u * ∑ i : Fin n, H u i * c i := by
            simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
            rw [Finset.sum_comm]
      _ = ∑ u : Fin (n - k), b u * (H.mulVec c u) := rfl
      _ = 0 := by simp [hHc]
  let y : Fin n → E := x - H.vecMul b
  have hy_dual : y ∈ dualCode E n C := (dualCode E n C).sub_mem hx hHb_dual
  have hy_last : ∀ u : Fin (n - k), y ⟨k + u.1, by omega⟩ = 0 := by
    intro u
    simp only [y, Pi.sub_apply, Matrix.vecMul, dotProduct]
    have hsum : ∑ v : Fin (n - k), b v * H v ⟨k + u.1, by omega⟩ = b u := by
      rw [Finset.sum_eq_single u]
      · simp [hH_id u u]
      · intro v _ hvu; simp [hH_id v u, hvu]
      · intro hu; exact absurd (Finset.mem_univ u) hu
    rw [hsum]
    exact sub_self _
  have hy_zero : y = 0 := by
    funext i
    by_cases hi : i.1 < k
    · -- Construct codeword c_i with 1 at i, 0 at other < k, and -H u i at k + u
      let ci : Fin n → E := fun j =>
        if hj : j.1 < k then (if j = i then 1 else 0)
        else - H ⟨j.1 - k, by omega⟩ i
      have hci_mem : ci ∈ C := by
        rw [hH_ker]
        funext u
        change ∑ j : Fin n, H u j * ci j = 0
        have hsplit : ∑ j : Fin n, H u j * ci j =
            (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k), H u j * ci j) +
            (∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.1 < k), H u j * ci j) :=
          (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j.1 < k) _).symm
        rw [hsplit]
        have hpart1 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k), H u j * ci j = H u i := by
          rw [Finset.sum_eq_single i]
          · simp [ci, hi]
          · intro j hj hji
            have hjlt : j.1 < k := (Finset.mem_filter.mp hj).2
            simp [ci, hjlt, hji]
          · intro hi'; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) hi'
        have hpart2 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.1 < k), H u j * ci j = - H u i := by
          let ku : Fin n := ⟨k + u.1, by omega⟩
          rw [Finset.sum_eq_single ku]
          · have hku_not : ¬ ku.1 < k := by simp [ku]
            have hidx : (⟨ku.1 - k, by omega⟩ : Fin (n - k)) = u := Fin.ext (by simp [ku])
            simp only [ci, hku_not, ↓reduceDIte, hidx]
            have h1 : H u ku = 1 := by simpa [ku] using hH_id u u
            rw [h1, one_mul]
          · intro j hj hju
            have hjge : ¬ j.1 < k := (Finset.mem_filter.mp hj).2
            let v : Fin (n - k) := ⟨j.1 - k, by omega⟩
            have hj_eq : j = ⟨k + v.1, by omega⟩ := Fin.ext (by dsimp [v]; omega)
            have huv : u ≠ v := fun h => hju (Fin.ext (by
              have h1 := congrArg Fin.val h
              dsimp [ku, v] at h1 ⊢
              omega))
            rw [hj_eq, hH_id u v]
            simp [huv]
          · intro hku'; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ ku, by simp [ku]⟩) hku'
        rw [hpart1, hpart2, add_neg_cancel]
      have hdot := hy_dual ci hci_mem
      have hsplit : ∑ j : Fin n, y j * ci j =
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k), y j * ci j) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.1 < k), y j * ci j) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j.1 < k) _).symm
      rw [hsplit] at hdot
      have hpart1 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k), y j * ci j = y i := by
        rw [Finset.sum_eq_single i]
        · simp [ci, hi]
        · intro j hj hji
          have hjlt : j.1 < k := (Finset.mem_filter.mp hj).2
          simp [ci, hjlt, hji]
        · intro hi'; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) hi'
      have hpart2 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.1 < k), y j * ci j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjge : ¬ j.1 < k := (Finset.mem_filter.mp hj).2
        let u : Fin (n - k) := ⟨j.1 - k, by omega⟩
        have hj_eq : j = ⟨k + u.1, by omega⟩ := Fin.ext (by dsimp [u]; omega)
        rw [hj_eq, hy_last u, zero_mul]
      rw [hpart1, hpart2, add_zero] at hdot
      exact hdot
    · let u : Fin (n - k) := ⟨i.1 - k, by omega⟩
      have hi_eq : i = ⟨k + u.1, by omega⟩ := Fin.ext (by dsimp [u]; omega)
      rw [hi_eq]; exact hy_last u
  exact sub_eq_zero.mp hy_zero

private lemma MDS_sysH_cols_injective {E : Type*} [Field E] {n k : ℕ} (hkn : k ≤ n)
    {C : Submodule E (Fin n → E)} (hMDS : IsMDS E n k C)
    (H : Matrix (Fin (n - k)) (Fin n) E)
    (hH_ker : ∀ c : Fin n → E, c ∈ C ↔ H.mulVec c = 0)
    (hH_id : ∀ u v : Fin (n - k), H u ⟨k + v.1, by omega⟩ = if u = v then 1 else 0)
    (J : Finset (Fin n)) (hJ : J.card = n - k) :
    Function.Injective (fun b : Fin (n - k) → E => fun j : J => H.vecMul b j.1) := by
  classical
  let φ : (Fin (n - k) → E) →ₗ[E] (J → E) :=
    { toFun := fun b j => H.vecMul b j.1
      map_add' := fun a b => by
        funext j
        simp [Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        funext j
        simp [Matrix.vecMul, dotProduct, mul_assoc, Finset.mul_sum] }
  change Function.Injective φ
  rw [injective_iff_map_eq_zero]
  intro b hb
  let S : Finset (Fin n) := Jᶜ
  have hS_card : S.card = k := by
    have h1 := Finset.card_compl J
    rw [Fintype.card_fin, hJ] at h1
    change Jᶜ.card = k
    omega
  let resS : C →ₗ[E] (S → E) :=
    { toFun := fun c s => c.1 s.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hresS_inj : Function.Injective resS := hMDS.2 S hS_card
  have hresS_fin : Module.finrank E C = Module.finrank E (S → E) := by
    simp [hMDS.1, hS_card]
  have hresS_surj : Function.Surjective resS :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hresS_fin).mp hresS_inj
  have hHb_dual : H.vecMul b ∈ dualCode E n C := by
    intro c hc
    have hHc : H.mulVec c = 0 := (hH_ker c).mp hc
    calc ∑ i : Fin n, H.vecMul b i * c i
        = ∑ i : Fin n, (∑ u : Fin (n - k), b u * H u i) * c i := by
            apply Finset.sum_congr rfl; intro i _; simp [Matrix.vecMul, dotProduct]
      _ = ∑ u : Fin (n - k), b u * ∑ i : Fin n, H u i * c i := by
            simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
            rw [Finset.sum_comm]
      _ = ∑ u : Fin (n - k), b u * (H.mulVec c u) := rfl
      _ = 0 := by simp [hHc]
  have hHb_zero : H.vecMul b = 0 := by
    funext i
    by_cases hi : i ∈ J
    · exact congrFun hb ⟨i, hi⟩
    · have hiS : i ∈ S := Finset.mem_compl.mpr hi
      obtain ⟨c, hc⟩ := hresS_surj (Pi.single ⟨i, hiS⟩ (1 : E))
      have hdot := hHb_dual c.1 c.2
      have hsplit : ∑ t : Fin n, H.vecMul b t * c.1 t =
          (∑ t ∈ J, H.vecMul b t * c.1 t) + (∑ t ∈ S, H.vecMul b t * c.1 t) := by
        rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
      rw [hsplit] at hdot
      have hJ0 : ∑ t ∈ J, H.vecMul b t * c.1 t = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have h0 : H.vecMul b t = 0 := congrFun hb ⟨t, ht⟩
        rw [h0, zero_mul]
      have hS_eq : ∑ t ∈ S, H.vecMul b t * c.1 t = H.vecMul b i := by
        rw [Finset.sum_eq_single i]
        · have hci : c.1 i = 1 := by
            have := congrFun hc ⟨i, hiS⟩
            simpa [resS] using this
          rw [hci, mul_one]
        · intro t ht hti
          have hct : c.1 t = 0 := by
            have := congrFun hc ⟨t, ht⟩
            have hne : (⟨t, ht⟩ : S) ≠ ⟨i, hiS⟩ := fun h => hti (congrArg Subtype.val h)
            simpa [resS, Pi.single_eq_of_ne hne] using this
          rw [hct, mul_zero]
        · intro h; exact absurd hiS h
      rw [hJ0, zero_add, hS_eq] at hdot
      exact hdot
  funext u
  have h1 := congrFun hHb_zero ⟨k + u.1, by omega⟩
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at h1
  rw [Finset.sum_eq_single u] at h1
  · simpa [hH_id u u] using h1
  · intro v _ hvu; simp [hH_id v u, hvu]
  · intro hu; exact absurd (Finset.mem_univ u) hu

private lemma MDS_sysH_entry_ne_zero {E : Type*} [Field E] {n k : ℕ} (hkn : k ≤ n)
    {C : Submodule E (Fin n → E)} (hMDS : IsMDS E n k C)
    (H : Matrix (Fin (n - k)) (Fin n) E)
    (hH_ker : ∀ c : Fin n → E, c ∈ C ↔ H.mulVec c = 0)
    (hH_id : ∀ u v : Fin (n - k), H u ⟨k + v.1, by omega⟩ = if u = v then 1 else 0)
    (u : Fin (n - k)) (t : Fin k) :
    H u ⟨t.1, by omega⟩ ≠ 0 := by
  classical
  intro h0
  let emb : Fin (n - k) ↪ Fin n :=
    ⟨fun v => ⟨k + v.1, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let lastR : Finset (Fin n) := Finset.univ.map emb
  let ku : Fin n := emb u
  let ti : Fin n := ⟨t.1, by omega⟩
  have hku_mem : ku ∈ lastR := Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩
  have hti_not : ti ∉ lastR := by
    intro hmem
    rw [Finset.mem_map] at hmem
    obtain ⟨v, _, hv⟩ := hmem
    have h1 : (⟨k + v.1, by omega⟩ : Fin n).1 = (⟨t.1, by omega⟩ : Fin n).1 := congrArg Fin.val hv
    dsimp at h1
    have htlt := t.2
    omega
  let J : Finset (Fin n) := insert ti (lastR.erase ku)
  have hJ_card : J.card = n - k := by
    have hti_not' : ti ∉ lastR.erase ku := fun h => hti_not (Finset.mem_of_mem_erase h)
    change (insert ti (lastR.erase ku)).card = n - k
    rw [Finset.card_insert_of_notMem hti_not', Finset.card_erase_of_mem hku_mem]
    dsimp only [lastR]
    rw [Finset.card_map, Finset.card_fin]
    have hpos : 0 < n - k := lt_of_le_of_lt (Nat.zero_le u.1) u.2
    omega
  have hinj := MDS_sysH_cols_injective hkn hMDS H hH_ker hH_id J hJ_card
  let b : Fin (n - k) → E := Pi.single u (1 : E)
  have hb_eq : (fun j : J => H.vecMul b j.1) = (fun j : J => H.vecMul 0 j.1) := by
    funext j
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    have hrow : ∑ v : Fin (n - k), b v * H v j.1 = H u j.1 := by
      rw [Finset.sum_eq_single u]
      · simp [b]
      · intro v _ hvu; simp [b, Pi.single_eq_of_ne hvu]
      · intro hu; exact absurd (Finset.mem_univ u) hu
    rw [hrow]
    have hj := j.2
    rw [Finset.mem_insert] at hj
    rcases hj with hjEq | hj_erase
    · rw [hjEq]; exact h0
    · obtain ⟨hjk, hjlast⟩ := Finset.mem_erase.mp hj_erase
      rw [Finset.mem_map] at hjlast
      obtain ⟨v, _, hv⟩ := hjlast
      have huv : u ≠ v := fun h => hjk (by dsimp only [ku]; rw [← hv, h])
      rw [← hv]
      have h1 := hH_id u v
      simp only [huv, ↓reduceIte] at h1
      exact h1
  have hb0 : b = 0 := hinj hb_eq
  have h1 : b u = 0 := congrFun hb0 u
  simp [b] at h1

theorem prove_claim_11 : claim_11 := by
  intro F E _ _ _ _ _ n k hk2 C hMDS hrep H hH_ker hH_id hH_row0 j α
  classical
  have hk_ge2 : 2 ≤ k := by have := j.2; omega
  let r := n - k
  have hr_ge2 : 2 ≤ r := by omega
  let l := Module.finrank F E
  have hl_pos : 0 < l := Module.finrank_pos
  let jn : Fin n := ⟨j.1, by omega⟩
  obtain ⟨b_bw, hbw_eq, hrep_j⟩ := hrep jn
  obtain ⟨P, hP_dual, hP_card, hP_j, hP_bw⟩ :=
    (prove_claim_1 F E n k b_bw C hMDS jn).mp hrep_j
  let eP : Fin l ≃ P := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hP_card])).symm
  let B : Matrix (Fin l) (Fin r) E := fun t u => (eP t).1 ⟨k + u.1, by omega⟩
  have hBH_eq : ∀ (t : Fin l) (i : Fin n), (B * H) t i = (eP t).1 i := by
    intro t i
    have hx := dualCode_eq_vecMul_of_sysH (by omega : k ≤ n) H hH_ker hH_id (hP_dual (eP t).2)
    have h1 := congrFun hx i
    change ∑ u : Fin r, B t u * H u i = (eP t).1 i
    simpa [Matrix.vecMul, dotProduct, B] using h1.symm
  have hcol_eq_P : ∀ i : Fin n,
      colSpanOver F E (B * H) i =
      Submodule.span F ((fun x : Fin n → E => x i) '' (P : Set (Fin n → E))) := by
    intro i
    dsimp only [colSpanOver]
    congr 1
    ext y
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨(eP t).1, (eP t).2, (hBH_eq t i).symm⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨eP.symm ⟨x, hx⟩, ?_⟩
      rw [hBH_eq]
      have hsymm : eP (eP.symm ⟨x, hx⟩) = ⟨x, hx⟩ := eP.apply_symm_apply ⟨x, hx⟩
      rw [hsymm]
  let tdim : Fin n → ℕ := fun i => Module.finrank F (colSpanOver F E (B * H) i)
  have htdim_j : tdim jn = l := by dsimp only [tdim]; rw [hcol_eq_P jn]; exact hP_j
  have htdim_sum : ∑ i ∈ Finset.univ.erase jn, tdim i ≤ b_bw := by
    have hcongr : ∑ i ∈ Finset.univ.erase jn, tdim i =
        ∑ i ∈ Finset.univ.erase jn,
          Module.finrank F (Submodule.span F ((fun x : Fin n → E => x i) '' (P : Set (Fin n → E)))) :=
      Finset.sum_congr rfl fun i _ => by dsimp only [tdim]; rw [hcol_eq_P i]
    rw [hcongr]
    exact hP_bw
  have hW_fin : Module.finrank F (rowSpaceOver F E B) = l := by
    have hle : Module.finrank F (rowSpaceOver F E B) ≤ l := by
      have h := finrank_span_range_le (R := F) (fun t : Fin l => fun u : Fin r => B t u)
      rw [Fintype.card_fin] at h
      exact h
    have hge : l ≤ Module.finrank F (rowSpaceOver F E B) := by
      let ev_j : (Fin r → E) →ₗ[F] E :=
        { toFun := fun v => ∑ u : Fin r, v u * H u jn
          map_add' := fun a b => by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun c a => by
            simp only [RingHom.id_apply, Pi.smul_apply, smul_mul_assoc, Finset.smul_sum] }
      have himg : colSpanOver F E (B * H) jn ≤ (rowSpaceOver F E B).map ev_j := by
        rw [colSpanOver, Submodule.span_le]
        rintro _ ⟨t, rfl⟩
        exact ⟨fun u => B t u, Submodule.subset_span ⟨t, rfl⟩, rfl⟩
      calc l = Module.finrank F (colSpanOver F E (B * H) jn) := htdim_j.symm
        _ ≤ Module.finrank F ((rowSpaceOver F E B).map ev_j) := Submodule.finrank_mono himg
        _ ≤ Module.finrank F (rowSpaceOver F E B) := Submodule.finrank_map_le _ _
    omega
  have hJ_ge : ∀ J : Finset (Fin n), J.card = r → l ≤ ∑ i ∈ J, tdim i := by
    intro J hJ
    let mapJ : (Fin r → E) →ₗ[F] (J → E) :=
      { toFun := fun v i => ∑ u : Fin r, v u * H u i.1
        map_add' := fun a b => by ext i; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c a => by
          ext i
          simp only [RingHom.id_apply, Pi.smul_apply, smul_mul_assoc, Finset.smul_sum] }
    have hmapJ_inj : Function.Injective mapJ :=
      MDS_sysH_cols_injective (by omega : k ≤ n) hMDS H hH_ker hH_id J hJ
    have hmap_sub : (rowSpaceOver F E B).map mapJ ≤
        Submodule.span F (Set.range (fun t : Fin l => fun i : J => (B * H) t i.1)) := by
      rw [Submodule.map_le_iff_le_comap, rowSpaceOver, Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact Submodule.subset_span ⟨t, rfl⟩
    have hle_sum : Module.finrank F
        (Submodule.span F (Set.range (fun t : Fin l => fun i : J => (B * H) t i.1))) ≤
        ∑ i ∈ J, tdim i := by
      have h := finrank_rowSpace_le_sum (F := F) (E := E) (fun t : Fin l => fun i : J => (B * H) t i.1)
      change Module.finrank F _ ≤ ∑ i : J, tdim i.1 at h
      rwa [Finset.sum_coe_sort J tdim] at h
    have hdim_inj : l ≤ Module.finrank F ((rowSpaceOver F E B).map mapJ) := by
      let f_sub : rowSpaceOver F E B →ₗ[F] ((rowSpaceOver F E B).map mapJ) :=
        (mapJ.domRestrict (rowSpaceOver F E B)).codRestrict _ (fun v => Submodule.mem_map_of_mem v.2)
      have hf_inj : Function.Injective f_sub := fun a b h =>
        Subtype.ext (hmapJ_inj (congrArg Subtype.val h))
      have hW_le := LinearMap.finrank_le_finrank_of_injective hf_inj
      omega
    exact hdim_inj.trans ((Submodule.finrank_mono hmap_sub).trans hle_sum)
  let U := Finset.univ.erase jn
  have hU_card : U.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ jn), Finset.card_fin]
  have hdouble : ∑ J ∈ U.powersetCard r, ∑ i ∈ J, tdim i =
      (n - 2).choose (r - 1) * ∑ i ∈ U, tdim i := by
    have hswap : ∑ J ∈ U.powersetCard r, ∑ i ∈ J, tdim i =
        ∑ i ∈ U, ∑ J ∈ (U.powersetCard r).filter (fun J => i ∈ J), tdim i := by
      calc ∑ J ∈ U.powersetCard r, ∑ i ∈ J, tdim i
          = ∑ J ∈ U.powersetCard r, ∑ i ∈ U, if i ∈ J then tdim i else 0 := by
              apply Finset.sum_congr rfl
              intro J hJ
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hJ).1]
        _ = ∑ i ∈ U, ∑ J ∈ U.powersetCard r, if i ∈ J then tdim i else 0 := Finset.sum_comm
        _ = ∑ i ∈ U, ∑ J ∈ (U.powersetCard r).filter (fun J => i ∈ J), tdim i := by
              apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_filter]
    rw [hswap, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hiU
    rw [Finset.sum_const, smul_eq_mul]
    congr 1
    have hbij : ((U.powersetCard r).filter (fun J => i ∈ J)).card =
        ((U.erase i).powersetCard (r - 1)).card := by
      refine Finset.card_bij (fun J _ => J.erase i) ?_ ?_ ?_
      · intro J hJ
        obtain ⟨hJpc, hiJ⟩ := Finset.mem_filter.mp hJ
        obtain ⟨hJU, hJcard⟩ := Finset.mem_powersetCard.mp hJpc
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.erase_subset_erase i hJU, by rw [Finset.card_erase_of_mem hiJ, hJcard]⟩
      · intro J₁ hJ₁ J₂ hJ₂ hEq
        have hi₁ := (Finset.mem_filter.mp hJ₁).2
        have hi₂ := (Finset.mem_filter.mp hJ₂).2
        rw [← Finset.insert_erase hi₁, ← Finset.insert_erase hi₂, hEq]
      · intro K hK
        obtain ⟨hKU, hKcard⟩ := Finset.mem_powersetCard.mp hK
        have hiK : i ∉ K := fun h => (Finset.mem_erase.mp (hKU h)).1 rfl
        refine ⟨insert i K, ?_, Finset.erase_insert hiK⟩
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hiU, hKU.trans (Finset.erase_subset i U)⟩, ?_⟩,
          Finset.mem_insert_self i K⟩
        rw [Finset.card_insert_of_notMem hiK, hKcard]
        omega
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hiU, hU_card]
    have hnm : n - 1 - 1 = n - 2 := by omega
    rw [hnm]
  have hchoose_id : r * (n - 1).choose r = (n - 1) * (n - 2).choose (r - 1) := by
    have h1 := Nat.add_one_mul_choose_eq (n - 2) (r - 1)
    have hnm : n - 2 + 1 = n - 1 := by omega
    have hrm : r - 1 + 1 = r := by omega
    rw [hnm, hrm, mul_comm ((n - 1).choose r) r] at h1
    exact h1.symm
  have hsum_eq : ∑ J ∈ U.powersetCard r, ∑ i ∈ J, tdim i =
      ∑ _J ∈ U.powersetCard r, l := by
    have hge_sum : ∑ _J ∈ U.powersetCard r, l ≤ ∑ J ∈ U.powersetCard r, ∑ i ∈ J, tdim i :=
      Finset.sum_le_sum fun J hJ => hJ_ge J (Finset.mem_powersetCard.mp hJ).2
    have hle_mul : r * (∑ J ∈ U.powersetCard r, ∑ i ∈ J, tdim i) ≤
        r * (∑ _J ∈ U.powersetCard r, l) := by
      rw [hdouble, Finset.sum_const, Finset.card_powersetCard, hU_card, smul_eq_mul]
      calc r * ((n - 2).choose (r - 1) * ∑ i ∈ U, tdim i)
          ≤ r * ((n - 2).choose (r - 1) * b_bw) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ htdim_sum)
        _ = (n - 2).choose (r - 1) * (b_bw * r) := by ring
        _ = (n - 2).choose (r - 1) * ((n - 1) * l) := by rw [hbw_eq]
        _ = ((n - 1) * (n - 2).choose (r - 1)) * l := by ring
        _ = (r * (n - 1).choose r) * l := by rw [hchoose_id]
        _ = r * ((n - 1).choose r * l) := by ring
    have hle_sum : ∑ J ∈ U.powersetCard r, ∑ i ∈ J, tdim i ≤ ∑ _J ∈ U.powersetCard r, l :=
      Nat.le_of_mul_le_mul_left hle_mul (by omega : 0 < r)
    exact le_antisymm hle_sum hge_sum
  have hJ_eq : ∀ J ∈ U.powersetCard r, ∑ i ∈ J, tdim i = l := by
    intro J hJ
    by_contra hne
    have hgt : l < ∑ i ∈ J, tdim i := lt_of_le_of_ne (hJ_ge J (Finset.mem_powersetCard.mp hJ).2) (Ne.symm hne)
    have hstrict : ∑ _K ∈ U.powersetCard r, l < ∑ K ∈ U.powersetCard r, ∑ i ∈ K, tdim i :=
      Finset.sum_lt_sum (fun K hK => hJ_ge K (Finset.mem_powersetCard.mp hK).2) ⟨J, hJ, hgt⟩
    omega
  let lastEmb : Fin r ↪ Fin n :=
    ⟨fun u => ⟨k + u.1, by omega⟩,
      fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let Jlast : Finset (Fin n) := Finset.univ.map lastEmb
  have hJlast_sub : Jlast ⊆ U := by
    intro i hi
    rw [Finset.mem_map] at hi
    obtain ⟨u, _, rfl⟩ := hi
    refine Finset.mem_erase.mpr ⟨fun hEq => ?_, Finset.mem_univ _⟩
    have h1 : (⟨k + u.1, by omega⟩ : Fin n).1 = (⟨j.1, by omega⟩ : Fin n).1 := congrArg Fin.val hEq
    dsimp at h1
    have hjlt := j.2
    omega
  have hJlast_card : Jlast.card = r := by rw [Finset.card_map, Finset.card_fin]
  have htdim_const : ∀ a ∈ U, ∀ b ∈ U, tdim a = tdim b := by
    intro a ha b hb
    by_cases hab : a = b
    · rw [hab]
    · let V := (U.erase a).erase b
      have hb_in : b ∈ U.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩
      have hV_card : r - 1 ≤ V.card := by
        rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem ha, hU_card]
        omega
      obtain ⟨J0, hJ0_sub, hJ0_card⟩ := Finset.exists_subset_card_eq hV_card
      have ha_not : a ∉ J0 := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hJ0_sub h))).1 rfl
      have hb_not : b ∉ J0 := fun h => (Finset.mem_erase.mp (hJ0_sub h)).1 rfl
      have hJ0_U : J0 ⊆ U := hJ0_sub.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
      have hJa : insert a J0 ∈ U.powersetCard r := by
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.insert_subset_iff.mpr ⟨ha, hJ0_U⟩,
          by rw [Finset.card_insert_of_notMem ha_not, hJ0_card]; omega⟩
      have hJb : insert b J0 ∈ U.powersetCard r := by
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.insert_subset_iff.mpr ⟨hb, hJ0_U⟩,
          by rw [Finset.card_insert_of_notMem hb_not, hJ0_card]; omega⟩
      have h1 := hJ_eq _ hJa
      have h2 := hJ_eq _ hJb
      rw [Finset.sum_insert ha_not] at h1
      rw [Finset.sum_insert hb_not] at h2
      omega
  let t0 := tdim ⟨k + 0, by omega⟩
  have htdim_eq_t0 : ∀ i ∈ U, tdim i = t0 := by
    intro i hi
    have h0U : (⟨k + 0, by omega⟩ : Fin n) ∈ U :=
      hJlast_sub (Finset.mem_map.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩)
    exact htdim_const i hi _ h0U
  have hr_mul_t0 : r * t0 = l := by
    have h1 := hJ_eq Jlast (Finset.mem_powersetCard.mpr ⟨hJlast_sub, hJlast_card⟩)
    have h2 : ∑ i ∈ Jlast, tdim i = r * t0 := by
      calc ∑ i ∈ Jlast, tdim i
          = ∑ _i ∈ Jlast, t0 := Finset.sum_congr rfl fun i hi => htdim_eq_t0 i (hJlast_sub hi)
        _ = Jlast.card * t0 := by rw [Finset.sum_const, smul_eq_mul]
        _ = r * t0 := by rw [hJlast_card]
    rw [h2] at h1
    exact h1
  have ht0_pos : 0 < t0 := by
    rcases Nat.eq_zero_or_pos t0 with ht0 | ht0
    · rw [ht0, mul_zero] at hr_mul_t0; omega
    · exact ht0
  let W : Submodule F (Fin r → E) := rowSpaceOver F E B
  let Au : Fin r → Submodule F E := fun u => colSpanOver F E B u
  have hAu_eq : ∀ u : Fin r, Au u = colSpanOver F E (B * H) ⟨k + u.1, by omega⟩ := by
    intro u
    dsimp only [Au, colSpanOver]
    congr 1; congr 1; funext t
    rw [hBH_eq t ⟨k + u.1, by omega⟩]
  have hAu_fin : ∀ u : Fin r, Module.finrank F (Au u) = t0 := by
    intro u
    rw [hAu_eq u]
    exact htdim_eq_t0 ⟨k + u.1, by omega⟩
      (hJlast_sub (Finset.mem_map.mpr ⟨u, Finset.mem_univ _, rfl⟩))
  let P_Au : Submodule F (Fin r → E) := Submodule.pi Set.univ Au
  have hW_le_P : W ≤ P_Au := by
    dsimp only [W, rowSpaceOver]
    rw [Submodule.span_le]
    rintro _ ⟨t, rfl⟩ u _
    exact Submodule.subset_span ⟨t, rfl⟩
  have hP_fin : Module.finrank F P_Au = l := by
    let e : P_Au ≃ₗ[F] (∀ u : Fin r, Au u) :=
      { toFun := fun v u => ⟨v.1 u, v.2 u (Set.mem_univ u)⟩
        invFun := fun v => ⟨fun u => (v u).1, fun u _ => (v u).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [e.finrank_eq, Module.finrank_pi_fintype]
    simp only [hAu_fin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hr_mul_t0]
  have hW_eq_P : W = P_Au := Submodule.eq_of_le_of_finrank_eq hW_le_P (by rw [hW_fin, hP_fin])
  have hcol_eq_sup : ∀ i : Fin n,
      colSpanOver F E (B * H) i = ⨆ u : Fin r, (Au u).map (LinearMap.mulRight F (H u i)) := by
    intro i
    let ev_i : (Fin r → E) →ₗ[F] E :=
      { toFun := fun v => ∑ u : Fin r, v u * H u i
        map_add' := fun a b => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c a => by
          simp only [RingHom.id_apply, Pi.smul_apply, smul_mul_assoc, Finset.smul_sum] }
    have hmap_W : W.map ev_i = colSpanOver F E (B * H) i := by
      dsimp only [W, rowSpaceOver, colSpanOver]
      rw [Submodule.map_span]
      congr 1
      ext y
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, rfl⟩
      · rintro ⟨t, rfl⟩; exact ⟨fun u => B t u, ⟨t, rfl⟩, rfl⟩
    rw [← hmap_W, hW_eq_P]
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      intro v hv
      change ∑ u : Fin r, v u * H u i ∈ ⨆ u : Fin r, (Au u).map (LinearMap.mulRight F (H u i))
      refine Submodule.sum_mem _ fun u _ => ?_
      exact Submodule.mem_iSup_of_mem u ⟨v u, hv u (Set.mem_univ u), rfl⟩
    · rw [iSup_le_iff]
      intro u
      rw [Submodule.map_le_iff_le_comap]
      intro x hx
      refine ⟨Pi.single u x, ?_, ?_⟩
      · intro v _
        by_cases hvu : v = u
        · subst hvu; simpa using hx
        · simp [Pi.single_eq_of_ne hvu]
      · simp only [ev_i, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single u]
        · simp
        · intro v _ hvu; simp [Pi.single_eq_of_ne hvu]
        · intro hu; exact absurd (Finset.mem_univ u) hu
  let u0 : Fin r := ⟨0, by omega⟩
  let u1 : Fin r := ⟨1, by omega⟩
  have hu01 : u0 ≠ u1 := fun h => by have := congrArg Fin.val h; dsimp [u0, u1] at this; omega
  have hH_ne : ∀ (u : Fin r) (t : Fin k), H u ⟨t.1, by omega⟩ ≠ 0 :=
    MDS_sysH_entry_ne_zero (by omega : k ≤ n) hMDS H hH_ker hH_id
  have hA1_mul_eq_A0 : ∀ t : Fin k, t.1 ≠ j.1 →
      (Au u1).map (LinearMap.mulRight F (H u1 ⟨t.1, by omega⟩)) = Au u0 := by
    intro t htj
    have htU : (⟨t.1, by omega⟩ : Fin n) ∈ U :=
      Finset.mem_erase.mpr ⟨fun h => htj (congrArg Fin.val h), Finset.mem_univ _⟩
    let S_t := colSpanOver F E (B * H) ⟨t.1, by omega⟩
    have hSt_fin : Module.finrank F S_t = t0 := htdim_eq_t0 _ htU
    have hmap_fin : ∀ u : Fin r,
        Module.finrank F ((Au u).map (LinearMap.mulRight F (H u ⟨t.1, by omega⟩))) = t0 := by
      intro u
      have hinj : Function.Injective (LinearMap.mulRight F (H u ⟨t.1, by omega⟩)) :=
        fun a b h => mul_right_cancel₀ (hH_ne u t) h
      have h1 : Module.finrank F ((Au u).map (LinearMap.mulRight F (H u ⟨t.1, by omega⟩))) =
          Module.finrank F (Au u) :=
        (Submodule.equivMapOfInjective (LinearMap.mulRight F (H u ⟨t.1, by omega⟩)) hinj (Au u)).finrank_eq.symm
      rw [h1, hAu_fin u]
    have hle1 : (Au u1).map (LinearMap.mulRight F (H u1 ⟨t.1, by omega⟩)) ≤ S_t := by
      dsimp only [S_t]
      rw [hcol_eq_sup]
      exact le_iSup (fun u : Fin r => (Au u).map (LinearMap.mulRight F (H u ⟨t.1, by omega⟩))) u1
    have hle0 : (Au u0).map (LinearMap.mulRight F (H u0 ⟨t.1, by omega⟩)) ≤ S_t := by
      dsimp only [S_t]
      rw [hcol_eq_sup]
      exact le_iSup (fun u : Fin r => (Au u).map (LinearMap.mulRight F (H u ⟨t.1, by omega⟩))) u0
    have heq1 : (Au u1).map (LinearMap.mulRight F (H u1 ⟨t.1, by omega⟩)) = S_t :=
      Submodule.eq_of_le_of_finrank_eq hle1 (by rw [hmap_fin u1, hSt_fin])
    have heq0 : (Au u0).map (LinearMap.mulRight F (H u0 ⟨t.1, by omega⟩)) = S_t :=
      Submodule.eq_of_le_of_finrank_eq hle0 (by rw [hmap_fin u0, hSt_fin])
    have hA0_id : (Au u0).map (LinearMap.mulRight F (H u0 ⟨t.1, by omega⟩)) = Au u0 := by
      rw [hH_row0 t]
      ext x; simp
    rw [heq1, ← heq0, hA0_id]
  let tk : Fin k := ⟨k - 1, by omega⟩
  have htk_ne : tk.1 ≠ j.1 := by dsimp [tk]; have := j.2; omega
  have hA1_hk : (Au u1).map (LinearMap.mulRight F (H u1 ⟨k - 1, by omega⟩)) = Au u0 :=
    hA1_mul_eq_A0 tk htk_ne
  let Stab : IntermediateField F E :=
    { carrier := {γ : E | ∀ x ∈ Au u1, x * γ ∈ Au u1}
      mul_mem' := fun {a b} ha hb x hx => by
        rw [← mul_assoc]; exact hb _ (ha x hx)
      one_mem' := fun x hx => by simpa using hx
      add_mem' := fun {a b} ha hb x hx => by
        rw [mul_add]; exact (Au u1).add_mem (ha x hx) (hb x hx)
      zero_mem' := fun x _ => by simp
      algebraMap_mem' := fun c x hx => by
        have h1 : x * algebraMap F E c = c • x := by rw [Algebra.smul_def, mul_comm]
        rw [h1]; exact (Au u1).smul_mem c hx
      inv_mem' := fun {γ} hγ => by
        by_cases hγ0 : γ = 0
        · intro x _; simp [hγ0]
        · let fγ : Au u1 →ₗ[F] Au u1 :=
            { toFun := fun x => ⟨x.1 * γ, hγ x.1 x.2⟩
              map_add' := fun a b => Subtype.ext (add_mul a.1 b.1 γ)
              map_smul' := fun c a => Subtype.ext (by simp) }
          have hf_inj : Function.Injective fγ := fun a b h =>
            Subtype.ext (mul_right_cancel₀ hγ0 (congrArg Subtype.val h))
          have hf_surj : Function.Surjective fγ :=
            (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hf_inj
          intro y hy
          obtain ⟨⟨x, hx⟩, hxy⟩ := hf_surj ⟨y, hy⟩
          have hxy' : x * γ = y := congrArg Subtype.val hxy
          have hinv : y * γ⁻¹ = x := by rw [← hxy', mul_assoc, mul_inv_cancel₀ hγ0, mul_one]
          rwa [hinv] }
  have hα_in_Stab : ∀ t : Fin (k - 1), t ≠ j → α t ∈ Stab := by
    intro t htj x hx
    have ht_ne : t.1 ≠ j.1 := fun h => htj (Fin.ext h)
    have h1 := hA1_mul_eq_A0 ⟨t.1, by omega⟩ ht_ne
    have hmem0 : x * H u1 ⟨t.1, by omega⟩ ∈ Au u0 := by
      rw [← h1]; exact ⟨x, hx, rfl⟩
    rw [← hA1_hk] at hmem0
    obtain ⟨y, hy, hyEq⟩ := hmem0
    have hyEq' : y * H u1 ⟨k - 1, by omega⟩ = x * H u1 ⟨t.1, by omega⟩ := hyEq
    have hhk_ne : H u1 ⟨k - 1, by omega⟩ ≠ 0 := hH_ne u1 tk
    have hEq : x * α t = y := by
      change x * (H u1 ⟨t.1, by omega⟩ / H u1 ⟨k - 1, by omega⟩) = y
      rw [mul_div_assoc', ← hyEq', mul_div_cancel_right₀ y hhk_ne]
    rwa [hEq]
  have hadj_le_Stab : IntermediateField.adjoin F (α '' {t : Fin (k - 1) | t ≠ j}) ≤ Stab :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨t, htj, rfl⟩; exact hα_in_Stab t htj)
  have hdisj : Au u0 ⊓ (Au u1).map (LinearMap.mulRight F (H u1 jn)) = ⊥ := by
    let M : Fin r → Submodule F E := fun u => (Au u).map (LinearMap.mulRight F (H u jn))
    have hM_fin : ∀ u : Fin r, Module.finrank F (M u) = t0 := by
      intro u
      have hinj : Function.Injective (LinearMap.mulRight F (H u jn)) :=
        fun a b h => mul_right_cancel₀ (hH_ne u ⟨j.1, by omega⟩) h
      have h1 : Module.finrank F (M u) = Module.finrank F (Au u) :=
        (Submodule.equivMapOfInjective (LinearMap.mulRight F (H u jn)) hinj (Au u)).finrank_eq.symm
      rw [h1, hAu_fin u]
    have hM0_eq : M u0 = Au u0 := by
      change (Au u0).map (LinearMap.mulRight F (H u0 ⟨j.1, by omega⟩)) = Au u0
      rw [hH_row0 ⟨j.1, by omega⟩]
      ext x
      simp
    let rest : Finset (Fin r) := (Finset.univ.erase u0).erase u1
    have hrest_card : rest.card = r - 2 := by
      have hu1_in : u1 ∈ Finset.univ.erase u0 := Finset.mem_erase.mpr ⟨Ne.symm hu01, Finset.mem_univ u1⟩
      rw [Finset.card_erase_of_mem hu1_in, Finset.card_erase_of_mem (Finset.mem_univ u0),
        Finset.card_fin]
      omega
    have hsup_eq : (⨆ u : Fin r, M u) = (M u0 ⊔ M u1) ⊔ (⨆ u ∈ rest, M u) := by
      apply le_antisymm
      · rw [iSup_le_iff]
        intro u
        by_cases h0 : u = u0
        · subst h0; exact le_sup_of_le_left le_sup_left
        · by_cases h1 : u = u1
          · subst h1; exact le_sup_of_le_left le_sup_right
          · exact le_sup_of_le_right (le_biSup M (Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h0, Finset.mem_univ u⟩⟩))
      · refine sup_le (sup_le (le_iSup M u0) (le_iSup M u1)) (iSup₂_le fun u _ => le_iSup M u)
    have htot : Module.finrank F ↥(⨆ u : Fin r, M u) = l := by
      rw [← hcol_eq_sup jn]; exact htdim_j
    have hrest_le : Module.finrank F ↥(⨆ u ∈ rest, M u) ≤ (r - 2) * t0 := by
      calc Module.finrank F ↥(⨆ u ∈ rest, M u)
          ≤ ∑ u ∈ rest, Module.finrank F (M u) := finrank_iSup_le_sum rest M
        _ = ∑ _u ∈ rest, t0 := Finset.sum_congr rfl fun u _ => hM_fin u
        _ = (r - 2) * t0 := by rw [Finset.sum_const, hrest_card, smul_eq_mul]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (M u0 ⊔ M u1) (⨆ u ∈ rest, M u)
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (M u0) (M u1)
    rw [← hsup_eq, htot] at h1
    rw [hM_fin u0, hM_fin u1] at h2
    have hrt : (r - 2) * t0 + t0 + t0 = l := by
      calc (r - 2) * t0 + t0 + t0 = (r - 2 + 2) * t0 := by ring
        _ = r * t0 := by rw [Nat.sub_add_cancel hr_ge2]
        _ = l := hr_mul_t0
    have hinf0 : Module.finrank F ↥(M u0 ⊓ M u1) = 0 := by omega
    rw [← hM0_eq]
    exact Submodule.finrank_eq_zero.mp hinf0
  intro hmem
  have hαj_Stab : α j ∈ Stab := hadj_le_Stab hmem
  have hAu1_nt : Nontrivial (Au u1) :=
    Module.nontrivial_of_finrank_pos (by rw [hAu_fin u1]; exact ht0_pos)
  obtain ⟨⟨x, hx⟩, hx_ne⟩ := exists_ne (0 : Au u1)
  have hx0 : x ≠ 0 := fun h => hx_ne (Subtype.ext h)
  have hxα : x * α j ∈ Au u1 := hαj_Stab x hx
  have hmem0 : x * H u1 jn ∈ Au u0 := by
    rw [← hA1_hk]
    refine ⟨x * α j, hxα, ?_⟩
    have hhk_ne : H u1 ⟨k - 1, by omega⟩ ≠ 0 := hH_ne u1 tk
    change (x * (H u1 ⟨j.1, by omega⟩ / H u1 ⟨k - 1, by omega⟩)) * H u1 ⟨k - 1, by omega⟩ =
      x * H u1 jn
    rw [mul_div_assoc', div_mul_cancel₀ _ hhk_ne]
  have hmem1 : x * H u1 jn ∈ (Au u1).map (LinearMap.mulRight F (H u1 jn)) := ⟨x, hx, rfl⟩
  have hboth : x * H u1 jn ∈ Au u0 ⊓ (Au u1).map (LinearMap.mulRight F (H u1 jn)) := ⟨hmem0, hmem1⟩
  rw [hdisj, Submodule.mem_bot] at hboth
  exact mul_ne_zero hx0 (hH_ne u1 ⟨j.1, by omega⟩) hboth

-- ============================================================
-- Number-Theoretic Lemmas & Factored Proof of claim_6 (Theorem 5)
-- ============================================================

private lemma nat_prod_dvd_of_pairwise_coprime {ι : Type*} (S : Finset ι) (f : ι → ℕ) (N : ℕ)
    (hcop : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Nat.Coprime (f a) (f b))
    (hdvd : ∀ a ∈ S, f a ∣ N) :
    (∏ a ∈ S, f a) ∣ N := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.prod_insert ha]
    have hT_dvd : (∏ b ∈ T, f b) ∣ N :=
      ih (fun x hx y hy hxy => hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
         (fun x hx => hdvd x (Finset.mem_insert_of_mem hx))
    have ha_dvd : f a ∣ N := hdvd a (Finset.mem_insert_self a T)
    have hca : Nat.Coprime (f a) (∏ b ∈ T, f b) :=
      Nat.Coprime.prod_right fun b hb =>
        hcop a (Finset.mem_insert_self a T) b (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb))
    exact hca.mul_dvd_of_dvd_of_dvd ha_dvd hT_dvd

private lemma prod_nthPrime_le_of_distinct_primes {m : ℕ} (qs : Fin m → ℕ)
    (hprime : ∀ i : Fin m, Nat.Prime (qs i)) (hinj : Function.Injective qs) :
    ∏ i ∈ Finset.range m, Nat.nth Nat.Prime i ≤ ∏ i : Fin m, qs i := by
  classical
  let S : Finset ℕ := Finset.univ.image qs
  have hS_card : S.card = m := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  let e : Fin m ↪o ℕ := S.orderEmbOfFin hS_card
  have he_prime : ∀ i : Fin m, Nat.Prime (e i) := by
    intro i
    have hmem : e i ∈ S := Finset.orderEmbOfFin_mem S hS_card i
    rw [Finset.mem_image] at hmem
    obtain ⟨j, _, hj⟩ := hmem
    rw [← hj]
    exact hprime j
  have he_ge : ∀ i : Fin m, Nat.nth Nat.Prime i.1 ≤ e i := by
    intro ⟨i, hi⟩
    induction i with
    | zero =>
      have h0 : Nat.nth Nat.Prime 0 = 2 := by
        have hcnt : Nat.count Nat.Prime 2 = 0 := by decide
        rw [← hcnt]
        exact Nat.nth_count Nat.prime_two
      rw [h0]
      exact (he_prime ⟨0, hi⟩).two_le
    | succ r ih =>
      have hprev : Nat.nth Nat.Prime r ≤ e ⟨r, by omega⟩ := ih (by omega)
      have hlt : e ⟨r, by omega⟩ < e ⟨r + 1, hi⟩ := e.strictMono (by simp)
      have hlt2 : Nat.nth Nat.Prime r < e ⟨r + 1, hi⟩ := lt_of_le_of_lt hprev hlt
      by_contra hnot
      push Not at hnot
      have hcnt1 : Nat.count Nat.Prime (Nat.nth Nat.Prime (r + 1)) = r + 1 :=
        Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (r + 1)
      have hcnt2 : Nat.count Nat.Prime (Nat.nth Nat.Prime r + 1) = r + 1 := by
        rw [Nat.count_succ, ite_eq_left_iff.mpr (fun h => absurd (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime r) h),
          Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime r]
      have hmono1 := Nat.count_monotone Nat.Prime (Nat.succ_le_of_lt hlt2)
      have hmono2 := Nat.count_monotone Nat.Prime (Nat.succ_le_of_lt hnot)
      rw [hcnt2] at hmono1
      rw [hcnt1, Nat.count_succ, ite_eq_left_iff.mpr (fun h => absurd (he_prime ⟨r + 1, hi⟩) h)] at hmono2
      omega
  have hprod_S : ∏ i : Fin m, qs i = ∏ i : Fin m, e i := by
    have h1 : ∏ x ∈ S, x = ∏ i : Fin m, qs i :=
      Finset.prod_image (f := id) (g := qs) (fun a _ b _ h => hinj h)
    have h2 : ∏ x ∈ S, x = ∏ i : Fin m, e i := by
      have himg : Finset.univ.image (fun i : Fin m => e i) = S := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem S hS_card i
        · intro hx
          have hrange := Finset.range_orderEmbOfFin S hS_card
          have hx' : x ∈ (S : Set ℕ) := hx
          rw [← hrange] at hx'
          exact hx'
      rw [← himg]
      exact Finset.prod_image (f := id) (g := fun i : Fin m => e i) (fun a _ b _ h => e.injective h)
    exact h1.symm.trans h2
  rw [hprod_S, ← Fin.prod_univ_eq_prod_range (fun i => Nat.nth Nat.Prime i) m]
  exact Finset.prod_le_prod (fun i _ => he_ge i)

private lemma lcm_ge_prod_nthPrime_of_not_dvd {m : ℕ} (ds : Fin m → ℕ)
    (hpos : ∀ i : Fin m, 0 < ds i)
    (hnot : ∀ j : Fin m, ¬ (ds j ∣ (Finset.univ.erase j).lcm ds)) :
    ∏ i ∈ Finset.range m, Nat.nth Nat.Prime i ≤ Finset.univ.lcm ds := by
  classical
  have hex_p : ∀ j : Fin m, ∃ q : ℕ, Nat.Prime q ∧
      q ^ (ds j).factorization q ∣ ds j ∧
      ¬ (q ^ (ds j).factorization q ∣ (Finset.univ.erase j).lcm ds) := by
    intro j
    by_contra hall
    push Not at hall
    apply hnot j
    have hd_ne : ds j ≠ 0 := (hpos j).ne'
    have hfac_eq : ds j = ∏ q ∈ (ds j).primeFactors, q ^ (ds j).factorization q := by
      have h1 := Nat.prod_factorization_pow_eq_self hd_ne
      rw [Finsupp.prod, Nat.support_factorization] at h1
      exact h1.symm
    rw [hfac_eq]
    refine nat_prod_dvd_of_pairwise_coprime (ds j).primeFactors
      (fun q => q ^ (ds j).factorization q) ((Finset.univ.erase j).lcm ds) ?_ ?_
    · intro a ha b hb hab
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
        (Nat.prime_of_mem_primeFactors hb)).mpr hab).pow _ _
    · intro a ha
      exact hall a (Nat.prime_of_mem_primeFactors ha) (Nat.ordProj_dvd (ds j) a)
  choose qs hqs_prime hqs_dvd hqs_not using hex_p
  have hqs_inj : Function.Injective qs := by
    intro a b hab
    by_contra hne
    have hlt_ab : (ds b).factorization (qs a) < (ds a).factorization (qs a) := by
      by_contra hge
      push Not at hge
      apply hqs_not a
      have h1 : qs a ^ (ds a).factorization (qs a) ∣ qs a ^ (ds b).factorization (qs a) :=
        pow_dvd_pow (qs a) hge
      have h2 : qs a ^ (ds b).factorization (qs a) ∣ ds b := Nat.ordProj_dvd (ds b) (qs a)
      have h3 : ds b ∣ (Finset.univ.erase a).lcm ds :=
        Finset.dvd_lcm (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ b⟩)
      exact (h1.trans h2).trans h3
    have hlt_ba : (ds a).factorization (qs b) < (ds b).factorization (qs b) := by
      by_contra hge
      push Not at hge
      apply hqs_not b
      have h1 : qs b ^ (ds b).factorization (qs b) ∣ qs b ^ (ds a).factorization (qs b) :=
        pow_dvd_pow (qs b) hge
      have h2 : qs b ^ (ds a).factorization (qs b) ∣ ds a := Nat.ordProj_dvd (ds a) (qs b)
      have h3 : ds a ∣ (Finset.univ.erase b).lcm ds :=
        Finset.dvd_lcm (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a⟩)
      exact (h1.trans h2).trans h3
    rw [hab] at hlt_ab
    omega
  have hqs_dvd_lcm : ∀ j : Fin m, qs j ∣ Finset.univ.lcm ds := by
    intro j
    have hpow_pos : 0 < (ds j).factorization (qs j) := by
      by_contra h0
      have heq0 : (ds j).factorization (qs j) = 0 := by omega
      have hnotj := hqs_not j
      rw [heq0, pow_zero] at hnotj
      exact hnotj (one_dvd _)
    have h1 : qs j ∣ qs j ^ (ds j).factorization (qs j) := dvd_pow_self (qs j) hpow_pos.ne'
    exact (h1.trans (hqs_dvd j)).trans (Finset.dvd_lcm (Finset.mem_univ j))
  have hprod_dvd : (∏ j : Fin m, qs j) ∣ Finset.univ.lcm ds :=
    nat_prod_dvd_of_pairwise_coprime Finset.univ qs (Finset.univ.lcm ds)
      (fun a _ b _ hab => (Nat.coprime_primes (hqs_prime a) (hqs_prime b)).mpr (fun h => hab (hqs_inj h)))
      (fun j _ => hqs_dvd_lcm j)
  have hlcm_pos : 0 < Finset.univ.lcm ds := by
    have hne : Finset.univ.lcm ds ≠ 0 := by
      rw [Finset.lcm_ne_zero_iff]
      intro i _; exact (hpos i).ne'
    exact Nat.pos_of_ne_zero hne
  exact (prod_nthPrime_le_of_distinct_primes qs hqs_prime hqs_inj).trans
    (Nat.le_of_dvd hlcm_pos hprod_dvd)

private lemma apply_fin_cast_eq {α β : Type*} {d : α → ℕ} (g : ∀ a, Fin (d a) → β)
    {a b : α} (h : a = b) (r : Fin (d b)) :
    g a (Fin.cast (congrArg d h.symm) r) = g b r := by
  subst h; rfl

private lemma puncture_MDS_and_repair {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E]
    {n k d : ℕ} (hkd : k + 1 ≤ d) (hdn : d + 1 ≤ n)
    (C : Submodule E (Fin n → E)) (hMDS : IsMDS E n k C)
    (hrep : ∀ (i : Fin n) (R : Finset (Fin n)), i ∉ R → R.card = d →
      ∃ b : ℕ, b * (d + 1 - k) = d * Module.finrank F E ∧ HasLinearRepair F E C i R b) :
    ∃ C' : Submodule E (Fin (d + 1) → E),
      IsMDS E (d + 1) k C' ∧
      ∀ i : Fin (d + 1), ∃ b : ℕ,
        b * (d + 1 - k) = d * Module.finrank F E ∧
        HasLinearRepair F E C' i (Finset.univ.erase i) b := by
  classical
  let n' := d + 1
  let proj : (Fin n → E) →ₗ[E] (Fin n' → E) :=
    { toFun := fun c i => c ⟨i.1, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let C' : Submodule E (Fin n' → E) := C.map proj
  have hproj_inj_C : ∀ c₁ c₂ : C, proj c₁.1 = proj c₂.1 → c₁ = c₂ := by
    intro c₁ c₂ hEq
    let kEmb : Fin k ↪ Fin n :=
      ⟨fun t => ⟨t.1, by omega⟩, fun a b h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)⟩
    let Sk : Finset (Fin n) := Finset.univ.map kEmb
    have hSk_card : Sk.card = k := by rw [Finset.card_map, Finset.card_fin]
    apply hMDS.2 Sk hSk_card
    funext s
    obtain ⟨t, _, ht⟩ := Finset.mem_map.mp s.2
    have h1 := congrFun hEq ⟨t.1, by omega⟩
    have hs_eq : s.1 = ⟨t.1, by omega⟩ := ht.symm
    simpa [proj, hs_eq] using h1
  refine ⟨C', ?_, ?_⟩
  · constructor
    · let e : C ≃ₗ[E] C' :=
        LinearEquiv.ofBijective
          ((proj.domRestrict C).codRestrict C' (fun c => Submodule.mem_map_of_mem c.2))
          ⟨fun a b h => hproj_inj_C a b (congrArg Subtype.val h),
           fun y => by obtain ⟨c, hc, hcy⟩ := y.2; exact ⟨⟨c, hc⟩, Subtype.ext hcy⟩⟩
      rw [← e.finrank_eq, hMDS.1]
    · intro S' hS' c₁' c₂' hEq
      obtain ⟨c₁, hc₁, hc₁_eq⟩ := c₁'.2
      obtain ⟨c₂, hc₂, hc₂_eq⟩ := c₂'.2
      let liftEmb : Fin n' ↪ Fin n :=
        ⟨fun i => ⟨i.1, by omega⟩, fun a b h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)⟩
      let S : Finset (Fin n) := S'.map liftEmb
      have hS_card : S.card = k := by rw [Finset.card_map, hS']
      have hEq_C : (⟨c₁, hc₁⟩ : C) = ⟨c₂, hc₂⟩ := by
        apply hMDS.2 S hS_card
        funext s
        obtain ⟨s', hs', hs_eq⟩ := Finset.mem_map.mp s.2
        have h1 : c₁'.1 s' = c₂'.1 s' := congrFun hEq ⟨s', hs'⟩
        rw [← hc₁_eq, ← hc₂_eq] at h1
        have hs_val : s.1 = ⟨s'.1, by omega⟩ := hs_eq.symm
        change c₁ s.1 = c₂ s.1
        rw [hs_val]
        exact h1
      have hc_eq : c₁ = c₂ := congrArg Subtype.val hEq_C
      apply Subtype.ext
      rw [← hc₁_eq, ← hc₂_eq, hc_eq]
  · intro i
    let liftEmb : Fin n' ↪ Fin n :=
      ⟨fun t => ⟨t.1, by omega⟩, fun a b h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)⟩
    let i_n : Fin n := liftEmb i
    let R_n : Finset (Fin n) := (Finset.univ.erase i).map liftEmb
    have hiR : i_n ∉ R_n := by
      intro hmem
      rw [Finset.mem_map] at hmem
      obtain ⟨t, ht, hti⟩ := hmem
      exact (Finset.mem_erase.mp ht).1 (liftEmb.injective hti)
    have hR_card : R_n.card = d := by
      rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      omega
    obtain ⟨b, hb_eq, dims, queries, recover, hbw, hrec⟩ := hrep i_n R_n hiR hR_card
    refine ⟨b, hb_eq, ?_⟩
    let eR : (Finset.univ.erase i) ≃ R_n :=
      { toFun := fun t => ⟨liftEmb t.1, Finset.mem_map.mpr ⟨t.1, t.2, rfl⟩⟩
        invFun := fun s =>
          let h := Finset.mem_map.mp s.2
          ⟨Classical.choose h, (Classical.choose_spec h).1⟩
        left_inv := fun t => by
          apply Subtype.ext
          apply liftEmb.injective
          exact (Classical.choose_spec (Finset.mem_map.mp (Finset.mem_map.mpr ⟨t.1, t.2, rfl⟩))).2
        right_inv := fun s => by
          apply Subtype.ext
          exact (Classical.choose_spec (Finset.mem_map.mp s.2)).2 }
    let dims' : (Finset.univ.erase i) → ℕ := fun t => dims (eR t)
    let queries' : ∀ t : Finset.univ.erase i, E →ₗ[F] (Fin (dims' t) → F) :=
      fun t => queries (eR t)
    let reindex : (∀ t : Finset.univ.erase i, Fin (dims' t) → F) →ₗ[F]
        (∀ s : R_n, Fin (dims s) → F) :=
      { toFun := fun vals s r =>
          vals (eR.symm s) (Fin.cast (congrArg dims (eR.apply_symm_apply s).symm) r)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine ⟨dims', queries', recover.comp reindex, ?_, ?_⟩
    · have hsum : ∑ t : Finset.univ.erase i, dims' t = ∑ s : R_n, dims s :=
        Fintype.sum_equiv eR dims' dims (fun _ => rfl)
      rw [hsum]; exact hbw
    · rintro c' ⟨c, hc, rfl⟩
      have harg : reindex (fun t : Finset.univ.erase i => queries' t (proj c t.1)) =
          (fun s : R_n => queries s (c s.1)) := by
        funext s r
        change queries (eR (eR.symm s)) (c (liftEmb (eR.symm s).1))
            (Fin.cast (congrArg dims (eR.apply_symm_apply s).symm) r) =
          queries s (c s.1) r
        have hEq : eR (eR.symm s) = s := eR.apply_symm_apply s
        have hval : liftEmb (eR.symm s).1 = (eR (eR.symm s)).1 := rfl
        rw [hval]
        exact apply_fin_cast_eq (fun a : R_n => queries a (c a.1)) hEq r
      simp only [LinearMap.comp_apply, harg]
      exact hrec c hc

private lemma exists_normalized_sysH {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E]
    {n' k : ℕ} (hk_n' : k + 2 ≤ n')
    (C' : Submodule E (Fin n' → E)) (hMDS' : IsMDS E n' k C')
    (hrep' : ∀ i : Fin n', ∃ b : ℕ,
      b * (n' - k) = (n' - 1) * Module.finrank F E ∧
      HasLinearRepair F E C' i (Finset.univ.erase i) b) :
    ∃ (C'' : Submodule E (Fin n' → E)) (H : Matrix (Fin (n' - k)) (Fin n') E),
      IsMDS E n' k C'' ∧
      (∀ i : Fin n', ∃ b : ℕ,
        b * (n' - k) = (n' - 1) * Module.finrank F E ∧
        HasLinearRepair F E C'' i (Finset.univ.erase i) b) ∧
      (∀ c : Fin n' → E, c ∈ C'' ↔ H.mulVec c = 0) ∧
      (∀ u v : Fin (n' - k), H u ⟨k + v.1, by omega⟩ = if u = v then 1 else 0) ∧
      (∀ t : Fin k, H ⟨0, by omega⟩ ⟨t.1, by omega⟩ = 1) := by
  classical
  let r := n' - k
  let πk : C' →ₗ[E] (Fin k → E) :=
    { toFun := fun c t => c.1 ⟨t.1, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hπk_inj : Function.Injective πk := by
    let kEmb : Fin k ↪ Fin n' :=
      ⟨fun t => ⟨t.1, by omega⟩, fun a b h => Fin.ext (congrArg (Fin.val : Fin n' → ℕ) h)⟩
    let Sk : Finset (Fin n') := Finset.univ.map kEmb
    have hSk_card : Sk.card = k := by rw [Finset.card_map, Finset.card_fin]
    intro c₁ c₂ hEq
    apply hMDS'.2 Sk hSk_card
    funext s
    obtain ⟨t, _, ht⟩ := Finset.mem_map.mp s.2
    have h1 : c₁.1 ⟨t.1, by omega⟩ = c₂.1 ⟨t.1, by omega⟩ := congrFun hEq t
    have hs_val : s.1 = ⟨t.1, by omega⟩ := ht.symm
    change c₁.1 s.1 = c₂.1 s.1
    rw [hs_val]
    exact h1
  have hπk_fin : Module.finrank E C' = Module.finrank E (Fin k → E) := by
    rw [hMDS'.1, Module.finrank_fin_fun]
  let ek : C' ≃ₗ[E] (Fin k → E) :=
    LinearEquiv.ofBijective πk
      ⟨hπk_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hπk_fin).mp hπk_inj⟩
  let H₀ : Matrix (Fin r) (Fin n') E := fun u i =>
    if hi : i.1 < k then - (ek.symm (Pi.single ⟨i.1, hi⟩ (1 : E))).1 ⟨k + u.1, by omega⟩
    else if u.1 = i.1 - k then 1 else 0
  have hH₀_id : ∀ u v : Fin r, H₀ u ⟨k + v.1, by omega⟩ = if u = v then 1 else 0 := by
    intro u v
    have hnot : ¬ k + v.1 < k := by omega
    simp only [H₀, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
    by_cases huv : u = v
    · subst huv; simp
    · have hval : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
      simp [huv, hval]
  have hH₀_ker : ∀ c : Fin n' → E, c ∈ C' ↔ H₀.mulVec c = 0 := by
    intro c
    let c0 : C' := ek.symm (fun t : Fin k => c ⟨t.1, by omega⟩)
    have hc0_first : ∀ t : Fin k, c0.1 ⟨t.1, by omega⟩ = c ⟨t.1, by omega⟩ := by
      intro t
      have h1 := ek.apply_symm_apply (fun t : Fin k => c ⟨t.1, by omega⟩)
      exact congrFun h1 t
    have hc0_last : ∀ u : Fin r,
        c0.1 ⟨k + u.1, by omega⟩ =
          - ∑ t : Fin k, H₀ u ⟨t.1, by omega⟩ * c ⟨t.1, by omega⟩ := by
      intro u
      have hdecomp : (fun t : Fin k => c ⟨t.1, by omega⟩) =
          ∑ t : Fin k, c ⟨t.1, by omega⟩ • Pi.single t (1 : E) := by
        ext t
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single t]
        · simp
        · intro t' _ ht'; simp [Pi.single_eq_of_ne ht'.symm]
        · intro ht; exact absurd (Finset.mem_univ t) ht
      have hc0_eq : c0 = ∑ t : Fin k, c ⟨t.1, by omega⟩ • ek.symm (Pi.single t (1 : E)) := by
        dsimp only [c0]; rw [hdecomp, map_sum]
        apply Finset.sum_congr rfl; intro t _; rw [map_smul]
      have hval := congrArg (fun z : C' => z.1 ⟨k + u.1, by omega⟩) hc0_eq
      rw [Submodule.coe_sum, Finset.sum_apply] at hval
      rw [hval, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro t _
      change c ⟨t.1, by omega⟩ * (ek.symm (Pi.single t (1 : E))).1 ⟨k + u.1, by omega⟩ =
        -(H₀ u ⟨t.1, by omega⟩ * c ⟨t.1, by omega⟩)
      have hHt : H₀ u ⟨t.1, by omega⟩ = - (ek.symm (Pi.single t (1 : E))).1 ⟨k + u.1, by omega⟩ := by
        dsimp only [H₀]
        simp only [t.2, ↓reduceDIte]
      rw [hHt]; ring
    have hmul_eq : ∀ u : Fin r,
        H₀.mulVec c u = (∑ t : Fin k, H₀ u ⟨t.1, by omega⟩ * c ⟨t.1, by omega⟩) +
          c ⟨k + u.1, by omega⟩ := by
      intro u
      change ∑ i : Fin n', H₀ u i * c i = _
      have hsplit : ∑ i : Fin n', H₀ u i * c i =
          (∑ i ∈ Finset.univ.filter (fun i : Fin n' => i.1 < k), H₀ u i * c i) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin n' => ¬ i.1 < k), H₀ u i * c i) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n' => i.1 < k) _).symm
      rw [hsplit]
      congr 1
      · refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
        · intro t _; exact ⟨⟨t.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩, rfl⟩
        · intro i _; rfl
      · let ku : Fin n' := ⟨k + u.1, by omega⟩
        rw [Finset.sum_eq_single ku]
        · have h1 := hH₀_id u u
          simp only [↓reduceIte] at h1
          rw [h1, one_mul]
        · intro i hi hiku
          have hige : ¬ i.1 < k := (Finset.mem_filter.mp hi).2
          let v : Fin r := ⟨i.1 - k, by omega⟩
          have hi_eq : i = ⟨k + v.1, by omega⟩ := Fin.ext (by dsimp [v]; omega)
          have huv : u ≠ v := fun h => hiku (Fin.ext (by
            have h1 := congrArg Fin.val h
            dsimp [ku, v] at h1 ⊢
            omega))
          rw [hi_eq, hH₀_id u v]
          simp [huv]
        · intro hku'; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ ku, by simp [ku]⟩) hku'
    constructor
    · intro hc
      have heq_c : (⟨c, hc⟩ : C') = c0 := by
        apply ek.injective
        ext t; exact (hc0_first t).symm
      funext u
      rw [hmul_eq u]
      have hku : c ⟨k + u.1, by omega⟩ = c0.1 ⟨k + u.1, by omega⟩ :=
        congrArg (fun z : C' => z.1 ⟨k + u.1, by omega⟩) heq_c
      rw [hku, hc0_last u, add_neg_cancel]
      rfl
    · intro h0
      have hc_eq : c = c0.1 := by
        funext i
        by_cases hi : i.1 < k
        · exact (hc0_first ⟨i.1, hi⟩).symm
        · let u : Fin r := ⟨i.1 - k, by omega⟩
          have hi_eq : i = ⟨k + u.1, by omega⟩ := Fin.ext (by dsimp [u]; omega)
          have hu0 := congrFun h0 u
          rw [hmul_eq u] at hu0
          rw [hi_eq, hc0_last u]
          exact eq_neg_of_add_eq_zero_right hu0
      rw [hc_eq]; exact c0.2
  have hrow0_ne : ∀ t : Fin k, H₀ ⟨0, by omega⟩ ⟨t.1, by omega⟩ ≠ 0 :=
    MDS_sysH_entry_ne_zero (by omega : k ≤ n') hMDS' H₀ hH₀_ker hH₀_id ⟨0, by omega⟩
  let sc : Fin n' → E := fun i => if hi : i.1 < k then H₀ ⟨0, by omega⟩ ⟨i.1, by omega⟩ else 1
  have hsc_ne : ∀ i : Fin n', sc i ≠ 0 := by
    intro i
    by_cases hi : i.1 < k
    · simp only [sc, hi, ↓reduceDIte]; exact hrow0_ne ⟨i.1, hi⟩
    · simp [sc, hi]
  let diagMap : (Fin n' → E) ≃ₗ[E] (Fin n' → E) :=
    { toFun := fun c i => sc i * c i
      invFun := fun c i => (sc i)⁻¹ * c i
      left_inv := fun c => by funext i; simp [inv_mul_cancel_left₀ (hsc_ne i)]
      right_inv := fun c => by funext i; simp [mul_inv_cancel_left₀ (hsc_ne i)]
      map_add' := fun a b => by funext i; simp [mul_add]
      map_smul' := fun a b => by funext i; simp [mul_left_comm] }
  let C'' : Submodule E (Fin n' → E) := C'.map diagMap.toLinearMap
  let H : Matrix (Fin r) (Fin n') E := fun u i => H₀ u i * (sc i)⁻¹
  refine ⟨C'', H, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · let e : C' ≃ₗ[E] C'' :=
        LinearEquiv.ofBijective
          ((diagMap.toLinearMap.domRestrict C').codRestrict C'' (fun c => Submodule.mem_map_of_mem c.2))
          ⟨fun a b h => Subtype.ext (diagMap.injective (congrArg Subtype.val h)),
           fun y => by obtain ⟨c, hc, hcy⟩ := y.2; exact ⟨⟨c, hc⟩, Subtype.ext hcy⟩⟩
      rw [← e.finrank_eq, hMDS'.1]
    · intro S hS c₁ c₂ hEq
      obtain ⟨a₁, ha₁, ha₁_eq⟩ := c₁.2
      obtain ⟨a₂, ha₂, ha₂_eq⟩ := c₂.2
      have ha_eq : (⟨a₁, ha₁⟩ : C') = ⟨a₂, ha₂⟩ := by
        apply hMDS'.2 S hS
        funext s
        have h1 : c₁.1 s.1 = c₂.1 s.1 := congrFun hEq s
        rw [← ha₁_eq, ← ha₂_eq] at h1
        exact mul_left_cancel₀ (hsc_ne s.1) h1
      have ha_eq' : a₁ = a₂ := congrArg Subtype.val ha_eq
      apply Subtype.ext
      rw [← ha₁_eq, ← ha₂_eq, ha_eq']
  · intro i
    obtain ⟨b, hb_eq, dims, queries, recover, hbw, hrec⟩ := hrep' i
    refine ⟨b, hb_eq, dims,
      fun j => (queries j).comp (LinearMap.mulLeft F (sc j.1)⁻¹),
      (LinearMap.mulLeft F (sc i)).comp recover, hbw, ?_⟩
    rintro c'' ⟨c', hc', rfl⟩
    have harg : (fun j : Finset.univ.erase i =>
        ((queries j).comp (LinearMap.mulLeft F (sc j.1)⁻¹)) (diagMap c' j.1)) =
        (fun j : Finset.univ.erase i => queries j (c' j.1)) := by
      funext j
      simp [diagMap, inv_mul_cancel_left₀ (hsc_ne j.1)]
    change sc i * recover (fun j : Finset.univ.erase i =>
      ((queries j).comp (LinearMap.mulLeft F (sc j.1)⁻¹)) (diagMap c' j.1)) = sc i * c' i
    rw [harg, hrec c' hc']
  · intro c
    have hmul_eq : H.mulVec c = H₀.mulVec (diagMap.symm c) := by
      funext u
      change ∑ i : Fin n', (H₀ u i * (sc i)⁻¹) * c i = ∑ i : Fin n', H₀ u i * ((sc i)⁻¹ * c i)
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hmul_eq, ← hH₀_ker (diagMap.symm c)]
    constructor
    · rintro ⟨a, ha, rfl⟩; simpa using ha
    · intro h; exact ⟨diagMap.symm c, h, diagMap.apply_symm_apply c⟩
  · intro u v
    have hnot : ¬ k + v.1 < k := by omega
    simp only [H, sc, hnot, ↓reduceDIte, inv_one, mul_one]
    exact hH₀_id u v
  · intro t
    simp only [H, sc, t.2, ↓reduceDIte]
    exact mul_inv_cancel₀ (hrow0_ne t)

theorem prove_claim_6 : claim_6 := by
  intro F E _ _ _ _ _ n k d hkd hdn C hMDS hrep
  classical
  by_cases hk2 : k ≤ 1
  · have hk0 : k - 1 = 0 := by omega
    rw [hk0, Finset.range_zero, Finset.prod_empty]
    exact Module.finrank_pos
  push Not at hk2
  obtain ⟨C', hMDS', hrep'⟩ := puncture_MDS_and_repair hkd hdn C hMDS hrep
  have hrep'_n : ∀ i : Fin (d + 1), ∃ b : ℕ,
      b * (d + 1 - k) = (d + 1 - 1) * Module.finrank F E ∧
      HasLinearRepair F E C' i (Finset.univ.erase i) b := by
    intro i; simpa using hrep' i
  obtain ⟨C'', H, hMDS'', hrep'', hH_ker, hH_id, hH_row0⟩ :=
    exists_normalized_sysH (by omega : k + 2 ≤ d + 1) C' hMDS' hrep'_n
  have hclaim1 := prove_claim_11 F E (d + 1) k (by omega) C'' hMDS'' hrep'' H hH_ker hH_id hH_row0
  let α : Fin (k - 1) → E := fun t =>
    H ⟨1, by omega⟩ ⟨t.1, by omega⟩ / H ⟨1, by omega⟩ ⟨k - 1, by omega⟩
  let ds : Fin (k - 1) → ℕ := fun t =>
    Module.finrank F (IntermediateField.adjoin F ({α t} : Set E))
  have hds_pos : ∀ t : Fin (k - 1), 0 < ds t := fun _ => Module.finrank_pos
  have hnot_dvd : ∀ j : Fin (k - 1), ¬ (ds j ∣ (Finset.univ.erase j).lcm ds) := by
    intro j hdvd
    let Fj : IntermediateField F E :=
      IntermediateField.adjoin F (α '' {t : Fin (k - 1) | t ≠ j})
    have hFj_deg : Module.finrank F Fj = (Finset.univ.erase j).lcm ds := by
      let e : Fin (k - 2) ≃ {t : Fin (k - 1) // t ≠ j} :=
        (Fintype.equivFinOfCardEq (by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
          omega)).symm
      let α' : Fin (k - 2) → E := fun t => α (e t).1
      have hrange : Set.range α' = α '' {t : Fin (k - 1) | t ≠ j} := by
        ext x
        constructor
        · rintro ⟨t, rfl⟩; exact ⟨(e t).1, (e t).2, rfl⟩
        · rintro ⟨t, ht, rfl⟩; exact ⟨e.symm ⟨t, ht⟩, by simp [α']⟩
      have hFj_eq : Fj = IntermediateField.adjoin F (Set.range α') := by rw [hrange]
      have h8 := prove_claim_8 F E (k - 2) α' (fun t => Algebra.IsIntegral.isIntegral (α' t))
      rw [hFj_eq, h8]
      have hcongr : Finset.univ.lcm (fun t : Fin (k - 2) =>
          Module.finrank F (IntermediateField.adjoin F ({α' t} : Set E))) =
          Finset.univ.lcm (fun t : Fin (k - 2) => ds (e t).1) := rfl
      rw [hcongr]
      apply Nat.dvd_antisymm
      · refine Finset.lcm_dvd fun t _ => Finset.dvd_lcm (Finset.mem_erase.mpr ⟨(e t).2, Finset.mem_univ _⟩)
      · refine Finset.lcm_dvd fun t ht => ?_
        have hne : t ≠ j := (Finset.mem_erase.mp ht).1
        have h1 : ds t = ds (e (e.symm ⟨t, hne⟩)).1 := by simp
        rw [h1]
        exact Finset.dvd_lcm (Finset.mem_univ _)
    obtain ⟨p, hcharF⟩ := CharP.exists F
    have hp_ne : p ≠ 0 := CharP.char_ne_zero_of_finite F p
    have hp : Nat.Prime p := (CharP.char_is_prime_or_zero F p).resolve_right hp_ne
    have : Fact (Nat.Prime p) := ⟨hp⟩
    obtain ⟨a, _, hFcard⟩ := FiniteField.card F p
    have hEcard : Fintype.card E = p ^ ((a : ℕ) * Module.finrank F E) := by
      rw [card_eq_pow_finrank (F := F) (E := E), hFcard, ← pow_mul]
    have : Fintype Fj := Fintype.ofFinite Fj
    have hFjcard : Fintype.card Fj = p ^ ((a : ℕ) * Module.finrank F Fj) := by
      rw [card_eq_pow_finrank (F := F) (E := Fj), hFcard, ← pow_mul]
    have hsub_ex := (prove_claim_7 p ((a : ℕ) * Module.finrank F Fj)
      (Nat.mul_pos a.pos Module.finrank_pos) Fj hFjcard).2
      ((a : ℕ) * ds j) (Nat.mul_pos a.pos (hds_pos j))
      (Nat.mul_dvd_mul_left (a : ℕ) (hFj_deg.symm ▸ hdvd))
    obtain ⟨K_in_Fj, hK_card, _⟩ := hsub_ex
    let K1 : Subfield E := K_in_Fj.map Fj.val.toRingHom
    have hK1_card : Nat.card K1 = p ^ ((a : ℕ) * ds j) := by
      have : Fintype K_in_Fj := Fintype.ofFinite K_in_Fj
      have : Fintype K1 := Fintype.ofFinite K1
      rw [← hK_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      symm
      refine Fintype.card_congr ?_
      exact
        { toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y => ⟨⟨y.1, by
              obtain ⟨z, _, hz⟩ := y.2
              have hz' : z.1 = y.1 := hz
              rw [← hz']; exact z.2⟩, by
              obtain ⟨z, hz, hz_eq⟩ := y.2
              have hz' : z.1 = y.1 := hz_eq
              have hsub : (⟨y.1, by rw [← hz']; exact z.2⟩ : Fj) = z := Subtype.ext hz'.symm
              simpa [hsub] using hz⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    let L_j : IntermediateField F E := IntermediateField.adjoin F ({α j} : Set E)
    have : Fintype L_j := Fintype.ofFinite L_j
    have hLj_card : Nat.card L_j.toSubfield = p ^ ((a : ℕ) * ds j) := by
      rw [Nat.card_eq_fintype_card]
      have h1 : Fintype.card L_j.toSubfield = Fintype.card L_j := rfl
      rw [h1, card_eq_pow_finrank (F := F) (E := L_j), hFcard, ← pow_mul]
    have hdj_dvd_E : ds j ∣ Module.finrank F E := by
      have hmul := Module.finrank_mul_finrank F L_j E
      exact ⟨Module.finrank L_j E, hmul.symm⟩
    have huniq := (prove_claim_7 p ((a : ℕ) * Module.finrank F E)
      (Nat.mul_pos a.pos Module.finrank_pos) E hEcard).2
      ((a : ℕ) * ds j) (Nat.mul_pos a.pos (hds_pos j))
      (Nat.mul_dvd_mul_left (a : ℕ) hdj_dvd_E)
    obtain ⟨U_sf, _, hU_uniq⟩ := huniq
    have hEq_sf : L_j.toSubfield = K1 :=
      (hU_uniq L_j.toSubfield hLj_card).trans (hU_uniq K1 hK1_card).symm
    have hα_in_K1 : α j ∈ K1 := by
      rw [← hEq_sf]
      exact IntermediateField.subset_adjoin F ({α j} : Set E) rfl
    obtain ⟨z, _, hz⟩ := hα_in_K1
    have hα_in_Fj : α j ∈ Fj := by rw [← hz]; exact z.2
    exact hclaim1 j hα_in_Fj
  have hlcm_le : Finset.univ.lcm ds ≤ Module.finrank F E := by
    have h8 := prove_claim_8 F E (k - 1) α (fun t => Algebra.IsIntegral.isIntegral (α t))
    rw [← h8]
    exact Submodule.finrank_le (IntermediateField.adjoin F (Set.range α)).toSubmodule
  exact (lcm_ge_prod_nthPrime_of_not_dvd ds hds_pos hnot_dvd).trans hlcm_le

end Audit.A3416

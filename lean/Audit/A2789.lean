import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

set_option autoImplicit false

namespace Audit.A2789

def IsMonomialIdeal {n : ℕ} {k : Type} [Field k]
    (I : Ideal (MvPolynomial (Fin n) k)) : Prop :=
  ∃ S : Set (Fin n →₀ ℕ),
    I = Ideal.span ((fun u => MvPolynomial.monomial u (1 : k)) '' S)

def IsGradedMonomialSeq {n : ℕ} {k : Type} [Field k]
    (a : ℕ → Ideal (MvPolynomial (Fin n) k)) : Prop :=
  (∀ m : ℕ, 1 ≤ m → IsMonomialIdeal (a m)) ∧
  (∀ p q : ℕ, 1 ≤ p → 1 ≤ q → a p * a q ≤ a (p + q)) ∧
  (∃ m : ℕ, 1 ≤ m ∧ a m ≠ ⊥)

noncomputable def innerProd {n : ℕ} (u α : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, u i * α i

def expToReal {n : ℕ} (β : Fin n →₀ ℕ) : Fin n → ℝ :=
  fun i => (β i : ℝ)

noncomputable def valMonomialPoly {n : ℕ} {k : Type} [Field k]
    (α : Fin n → ℝ) (f : MvPolynomial (Fin n) k) : ℝ :=
  sInf ((fun β => innerProd (expToReal β) α) '' (f.support : Set (Fin n →₀ ℕ)))

noncomputable def valMonomialIdeal {n : ℕ} {k : Type} [Field k]
    (α : Fin n → ℝ) (I : Ideal (MvPolynomial (Fin n) k)) : ℝ :=
  sInf ((fun f => valMonomialPoly α f) '' {f : MvPolynomial (Fin n) k | f ∈ I ∧ f ≠ 0})

noncomputable def valMonomialSeq {n : ℕ} {k : Type} [Field k]
    (α : Fin n → ℝ) (a : ℕ → Ideal (MvPolynomial (Fin n) k)) : ℝ :=
  sInf {r : ℝ | ∃ m : ℕ, 1 ≤ m ∧ a m ≠ ⊥ ∧ r = valMonomialIdeal α (a m) / (m : ℝ)}

def newtonPolyIdeal {n : ℕ} {k : Type} [Field k]
    (I : Ideal (MvPolynomial (Fin n) k)) : Set (Fin n → ℝ) :=
  convexHull ℝ {u : Fin n → ℝ | ∃ β : Fin n →₀ ℕ,
    u = expToReal β ∧ MvPolynomial.monomial β (1 : k) ∈ I}

noncomputable def newtonPolySeq {n : ℕ} {k : Type} [Field k]
    (a : ℕ → Ideal (MvPolynomial (Fin n) k)) : Set (Fin n → ℝ) :=
  closure (⋃ (m : ℕ) (_ : 1 ≤ m), (fun u => (1 / (m : ℝ)) • u) '' newtonPolyIdeal (a m))

def exampleP : Set (Fin 2 → ℝ) :=
  {u : Fin 2 → ℝ | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ 1 ≤ (u 0 + 1) * u 1}

/-- Lemma 2.3 (Fekete lemma for subadditive sequences in [0, infty]). -/
def claim_1 : Prop :=
  ∀ (α : ℕ → ENNReal),
    (∀ p q : ℕ, 1 ≤ p → 1 ≤ q → α (p + q) ≤ α p + α q) →
    let S : Set ℕ := {m : ℕ | 1 ≤ m ∧ α m ≠ ⊤}
    S.Nonempty →
    (∀ p q : ℕ, p ∈ S → q ∈ S → p + q ∈ S) ∧
    Filter.Tendsto (fun m : ℕ => α m / (m : ENNReal))
      (Filter.atTop ⊓ Filter.principal S)
      (nhds (⨅ (m : ℕ) (_ : 1 ≤ m), α m / (m : ENNReal)))

/-- Lemma 2.6 (limit of phi(t)/t for increasing super-multiplicative phi). -/
def claim_2 : Prop :=
  ∀ (φ : ℝ → ℝ),
    (∀ t : ℝ, 0 < t → 0 ≤ φ t) →
    (∀ s t : ℝ, 0 < s → s ≤ t → φ s ≤ φ t) →
    (∀ (t : ℝ) (m : ℕ), 0 < t → 1 ≤ m → (m : ℝ) * φ t ≤ φ ((m : ℝ) * t)) →
    Filter.Tendsto (fun t : ℝ => ENNReal.ofReal (φ t / t))
      Filter.atTop
      (nhds (⨆ (t : ℝ) (_ : 0 < t), ENNReal.ofReal (φ t / t)))

/-- Lemma 8.3 (duality between monomial valuations and Newton body P(a_bullet)). -/
def claim_3 : Prop :=
  ∀ (n : ℕ) (k : Type) [Field k] [CharZero k]
    (a : ℕ → Ideal (MvPolynomial (Fin n) k)),
    IsGradedMonomialSeq a →
    (∀ α : Fin n → ℝ, (∀ i, 0 ≤ α i) →
      valMonomialSeq α a = sInf ((fun u => innerProd u α) '' newtonPolySeq a)) ∧
    newtonPolySeq a =
      {u : Fin n → ℝ | (∀ i, 0 ≤ u i) ∧
        ∀ α : Fin n → ℝ, (∀ i, 0 ≤ α i) → valMonomialSeq α a ≤ innerProd u α}

/-- Example 8.5 (valuation formula as printed). -/
def claim_4 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k],
    ∃ (I : ℕ → Ideal (MvPolynomial (Fin 2) k)),
      IsGradedMonomialSeq I ∧
      newtonPolySeq I = exampleP ∧
      ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b →
        valMonomialSeq (fun i : Fin 2 => if i = 0 then a else b) I =
          2 * Real.sqrt (a * b) - a

/-- Lemma A.5 (intersections of decreasing ideals in a complete local Noetherian ring). -/
def claim_5 : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (I_seq J_seq : ℕ → Ideal R),
    (∀ N : ℕ, 1 ≤ N → I_seq (N + 1) ≤ I_seq N) →
    (∀ N : ℕ, 1 ≤ N → J_seq (N + 1) ≤ J_seq N) →
    let I : Ideal R := ⨅ (N : ℕ) (_ : 1 ≤ N), I_seq N
    let J : Ideal R := ⨅ (N : ℕ) (_ : 1 ≤ N), J_seq N
    I * J = (⨅ (N : ℕ) (_ : 1 ≤ N), I_seq N * J_seq N) ∧
    ∀ (I' : Ideal R), (⨅ (N : ℕ) (_ : 1 ≤ N), (I' + I_seq N)) = I' + I

private lemma subadd_iter {α : ℕ → ENNReal}
    (hsub : ∀ p q, 1 ≤ p → 1 ≤ q → α (p + q) ≤ α p + α q)
    {a m} (ha : 1 ≤ a) (hm : 1 ≤ m) :
    ∀ k : ℕ, α (a + k * m) ≤ α a + (k : ENNReal) * α m := by
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    rw [show a + (k + 1) * m = (a + k * m) + m by ring]
    calc α (a + k * m + m) ≤ α (a + k * m) + α m := hsub _ _ (by omega) hm
      _ ≤ (α a + (k : ENNReal) * α m) + α m := add_le_add ih le_rfl
      _ = α a + ((k + 1 : ℕ) : ENNReal) * α m := by push_cast; ring

theorem prove_claim_1 : claim_1 := by
  intro α hsub S hS
  refine ⟨fun p q hp hq => ⟨by have := hp.1; have := hq.1; omega, ne_of_lt (lt_of_le_of_lt (hsub p q hp.1 hq.1)
      (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hp.2, lt_top_iff_ne_top.mpr hq.2⟩))⟩, ?_⟩
  set T := ⨅ (m : ℕ) (_ : 1 ≤ m), α m / (m : ENNReal)
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun τ hτ => ?_⟩
  · rw [Filter.eventually_inf_principal]; filter_upwards with p hp
    exact lt_of_lt_of_le ha (iInf₂_le (f := fun (m : ℕ) (_ : 1 ≤ m) => α m / (m : ENNReal)) p hp.1)
  · rcases (by simpa [T, iInf_lt_iff] using hτ : ∃ m, ∃ (_ : 1 ≤ m), α m / (m : ENNReal) < τ) with ⟨m, hm, hmtau⟩
    have hmpos : 0 < m := by omega
    have hαm_ne : α m ≠ ⊤ := fun htop => by
      rw [htop, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top m)] at hmtau; exact not_top_lt hmtau
    obtain ⟨c0, hc01, hc02⟩ := exists_between hmtau
    set c := min c0 (α m / (m : ENNReal) + 1)
    have hdiv_ne : α m / (m : ENNReal) ≠ ⊤ := ENNReal.div_ne_top hαm_ne (Nat.cast_ne_zero.mpr (by omega))
    have hc1 : α m / (m : ENNReal) < c := lt_min hc01 (ENNReal.lt_add_right hdiv_ne one_ne_zero)
    have hc2 : c < τ := lt_of_le_of_lt (min_le_left _ _) hc02
    have hc_ne : c ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hdiv_ne, ENNReal.one_ne_top⟩) (min_le_right _ _)
    set τ' := c.toReal
    have hτ'2 : ENNReal.ofReal τ' < τ := by rwa [ENNReal.ofReal_toReal hc_ne]
    have hτ'_pos : (α m).toReal / (m : ℝ) < τ' := by
      have h1 : α m / (m : ENNReal) = ENNReal.ofReal ((α m).toReal / (m : ℝ)) := by
        rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hmpos), ENNReal.ofReal_toReal hαm_ne, ENNReal.ofReal_natCast]
      have h2 : ENNReal.ofReal ((α m).toReal / (m : ℝ)) < ENNReal.ofReal τ' := by rwa [← h1, ENNReal.ofReal_toReal hc_ne]
      by_contra hle; exact not_lt_of_ge (ENNReal.ofReal_le_ofReal (le_of_not_gt hle)) h2
    have hδ : 0 < τ' - (α m).toReal / (m : ℝ) := sub_pos.mpr hτ'_pos
    have hres : ∀ q : Fin m, ∃ N : ℕ, ∀ p ∈ S, p % m = q.1 → N ≤ p → α p / (p : ENNReal) < τ := by
      intro q; by_cases hq : ∃ p0 ∈ S, p0 % m = q.1
      · rcases hq with ⟨p0, hp0S, hp0mod⟩
        refine ⟨max p0 (Nat.ceil ((α p0).toReal / (τ' - (α m).toReal / (m : ℝ))) + 1), fun p hpS hpmod hpN => ?_⟩
        have hp0le := le_trans (le_max_left _ _) hpN
        set k := p / m - p0 / m
        have hpeq : p = p0 + k * m := by
          have h1 : (p / m) * m + p % m = p := by rw [mul_comm]; exact Nat.div_add_mod p m
          have h2 : (p0 / m) * m + p0 % m = p0 := by rw [mul_comm]; exact Nat.div_add_mod p0 m
          have h3 : p0 / m ≤ p / m := Nat.div_le_div_right hp0le
          have h4 : p % m = p0 % m := hpmod.trans hp0mod.symm
          have h5 : k * m = (p / m) * m - (p0 / m) * m := Nat.sub_mul (p / m) (p0 / m) m
          have h6 : (p0 / m) * m ≤ (p / m) * m := Nat.mul_le_mul_right m h3
          omega
        have hsubk : α p ≤ α p0 + (k : ENNReal) * α m := hpeq ▸ subadd_iter hsub hp0S.1 hm k
        have hrhs := ENNReal.add_ne_top.mpr ⟨hp0S.2, ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) hαm_ne⟩
        have htoReal : (α p).toReal ≤ (α p0).toReal + (k : ℝ) * (α m).toReal := by
          have := ENNReal.toReal_mono hrhs hsubk
          rwa [ENNReal.toReal_add hp0S.2 (ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) hαm_ne),
            ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
        have hp1 := hpS.1
        have hppos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
        have hmposR : (0 : ℝ) < m := by exact_mod_cast hmpos
        have hkdiv : (k : ℝ) / p ≤ 1 / m := by
          rw [div_le_div_iff₀ hppos hmposR]
          have : (k : ℝ) * m ≤ p := by exact_mod_cast (show k * m ≤ p by linarith)
          linarith
        have hαm_nn : 0 ≤ (α m).toReal := ENNReal.toReal_nonneg
        have hstep1 : (α p).toReal / p ≤ (α p0).toReal / p + (α m).toReal / m := by
          calc (α p).toReal / p ≤ ((α p0).toReal + (k : ℝ) * (α m).toReal) / p :=
              div_le_div_of_nonneg_right htoReal (le_of_lt hppos)
            _ = (α p0).toReal / p + ((k : ℝ) / p) * (α m).toReal := by ring
            _ ≤ (α p0).toReal / p + (1 / m) * (α m).toReal := by gcongr
            _ = (α p0).toReal / p + (α m).toReal / m := by ring
        have hpbig : (α p0).toReal / (τ' - (α m).toReal / m) < p := by
          have h1 : (Nat.ceil ((α p0).toReal / (τ' - (α m).toReal / m)) : ℝ) + 1 ≤ p := by
            exact_mod_cast le_trans (le_max_right _ _) hpN
          linarith [Nat.le_ceil ((α p0).toReal / (τ' - (α m).toReal / m))]
        have hstep2 : (α p0).toReal / p < τ' - (α m).toReal / m := by
          rw [div_lt_iff₀ hppos]; linarith [(div_lt_iff₀ hδ).mp hpbig]
        have hltR : (α p).toReal / p < τ' := by linarith
        rw [show α p / (p : ENNReal) = ENNReal.ofReal ((α p).toReal / p) by
          rw [ENNReal.ofReal_div_of_pos hppos, ENNReal.ofReal_toReal hpS.2, ENNReal.ofReal_natCast]]
        exact lt_trans ((ENNReal.ofReal_lt_ofReal_iff (by linarith [show 0 ≤ (α p).toReal / p by positivity])).mpr hltR) hτ'2
      · exact ⟨0, fun p hpS hpmod _ => False.elim (hq ⟨p, hpS, hpmod⟩)⟩
    choose N hN using hres
    rw [Filter.eventually_inf_principal, Filter.eventually_atTop]
    exact ⟨Finset.univ.sup N, fun p hpM hpS =>
      hN ⟨p % m, Nat.mod_lt p hmpos⟩ p hpS rfl (le_trans (Finset.le_sup (Finset.mem_univ _)) hpM)⟩

theorem prove_claim_2 : claim_2 := by
  intro φ hnn hmono hsuper
  set L := ⨆ (t : ℝ) (_ : 0 < t), ENNReal.ofReal (φ t / t)
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · rcases (by simpa [L, lt_iSup_iff] using ha : ∃ s, ∃ (_ : 0 < s), a < ENNReal.ofReal (φ s / s)) with ⟨s, hs, has⟩
    set τ := a.toReal
    have ha_eq : a = ENNReal.ofReal τ := (ENNReal.ofReal_toReal (ne_top_of_lt has)).symm
    have hτ_lt : τ < φ s / s := by
      rw [ha_eq] at has; by_contra hle; exact not_lt_of_ge (ENNReal.ofReal_le_ofReal (le_of_not_gt hle)) has
    have hts_lt : τ * s < φ s := (lt_div_iff₀ hs).mp hτ_lt
    have hφs_pos : 0 < φ s := by nlinarith [ENNReal.toReal_nonneg (a := a)]
    have hdiff : 0 < φ s - τ * s := by linarith
    rw [Filter.eventually_atTop]
    refine ⟨max s (s * φ s / (φ s - τ * s) + 1), fun t ht => ?_⟩
    have hst := le_trans (le_max_left _ _) ht
    have htpos : 0 < t := lt_of_lt_of_le hs hst
    set m := Nat.floor (t / s)
    have hm1 : 1 ≤ m := Nat.le_floor (by simpa using (one_le_div hs).mpr hst)
    have hm_le : (m : ℝ) * s ≤ t := (le_div_iff₀ hs).mp (Nat.floor_le (by positivity))
    have ht_lt : t < ((m : ℝ) + 1) * s := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one (t / s))
    have hms_pos : 0 < (m : ℝ) * s := mul_pos (by exact_mod_cast (show 0 < m by omega)) hs
    have hφ_ge : (m : ℝ) * φ s ≤ φ t := le_trans (hsuper s m hs hm1) (hmono _ t hms_pos hm_le)
    have hkey : s * φ s < t * (φ s - τ * s) := by
      linarith [(div_lt_iff₀ hdiff).mp (show s * φ s / (φ s - τ * s) < t by linarith [le_trans (le_max_right _ _) ht])]
    have hlt_real : τ < φ t / t := by
      rw [lt_div_iff₀ htpos]
      have h1 : (t - s) * φ s < (m : ℝ) * s * φ s := mul_lt_mul_of_pos_right (by linarith) hφs_pos
      nlinarith
    rw [ha_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hlt_real)).mpr hlt_real
  · rw [Filter.eventually_atTop]
    exact ⟨1, fun t ht => lt_of_le_of_lt
      (le_iSup₂ (f := fun (x : ℝ) (_ : 0 < x) => ENNReal.ofReal (φ x / x)) t (by linarith)) hb⟩

private lemma mem_monomialIdeal_support {n : ℕ} {k : Type} [Field k]
    {I : Ideal (MvPolynomial (Fin n) k)} (hI : IsMonomialIdeal I)
    {f : MvPolynomial (Fin n) k} (hf : f ∈ I) {β : Fin n →₀ ℕ} (hβ : β ∈ f.support) :
    MvPolynomial.monomial β (1 : k) ∈ I := by
  rcases hI with ⟨S, rfl⟩
  let M : Ideal (MvPolynomial (Fin n) k) :=
    { carrier := {g | ∀ γ ∈ g.support, MvPolynomial.monomial γ (1 : k) ∈
        Ideal.span ((fun u => MvPolynomial.monomial u (1 : k)) '' S)}
      add_mem' := fun hg1 hg2 γ hγ => (Finset.mem_union.mp (MvPolynomial.support_add hγ)).elim (hg1 γ) (hg2 γ)
      zero_mem' := fun γ hγ => by simp at hγ
      smul_mem' := fun r g hg γ hγ => by
        have hc : (r * g).coeff γ ≠ 0 := MvPolynomial.mem_support_iff.mp hγ
        rw [MvPolynomial.coeff_mul] at hc
        obtain ⟨x, hxmem, hxn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
        have hsub := hg x.2 (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hxn))
        rw [show MvPolynomial.monomial γ (1 : k) = MvPolynomial.monomial x.1 1 * MvPolynomial.monomial x.2 1 by
          rw [MvPolynomial.monomial_mul, mul_one, Finset.mem_antidiagonal.mp hxmem]]
        exact Ideal.mul_mem_left _ _ hsub }
  have hle : Ideal.span ((fun u => MvPolynomial.monomial u (1 : k)) '' S) ≤ M := by
    rw [Ideal.span_le]; rintro g ⟨u, hu, rfl⟩ γ hγ
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγ)]
    exact Ideal.subset_span ⟨u, hu, rfl⟩
  exact hle hf β hβ

private lemma innerProd_nonneg {n : ℕ} {u α : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i) (hα : ∀ i, 0 ≤ α i) :
    0 ≤ innerProd u α := Finset.sum_nonneg fun i _ => mul_nonneg (hu i) (hα i)

private lemma innerProd_smul {n : ℕ} (c : ℝ) (u α : Fin n → ℝ) :
    innerProd (c • u) α = c * innerProd u α := by simp [innerProd, Finset.mul_sum, mul_assoc]

private lemma innerProd_add {n : ℕ} (u v α : Fin n → ℝ) :
    innerProd (u + v) α = innerProd u α + innerProd v α := by simp [innerProd, add_mul, Finset.sum_add_distrib]

private lemma valMonomialPoly_nonneg {n : ℕ} {k : Type} [Field k] {α : Fin n → ℝ}
    (hα : ∀ i, 0 ≤ α i) (f : MvPolynomial (Fin n) k) : 0 ≤ valMonomialPoly α f := by
  apply Real.sInf_nonneg; rintro _ ⟨_, _, rfl⟩; exact innerProd_nonneg (fun _ => Nat.cast_nonneg _) hα

private lemma valMonomialPoly_monomial {n : ℕ} {k : Type} [Field k] (α : Fin n → ℝ) (β : Fin n →₀ ℕ) :
    valMonomialPoly α (MvPolynomial.monomial β (1 : k)) = innerProd (expToReal β) α := by
  classical
  unfold valMonomialPoly
  have hsupp : ((MvPolynomial.monomial β (1 : k)).support : Set (Fin n →₀ ℕ)) = {β} := by
    ext γ; simp [MvPolynomial.support_monomial, one_ne_zero]
  rw [hsupp, Set.image_singleton, csInf_singleton]

private lemma valMonomialIdeal_nonneg {n : ℕ} {k : Type} [Field k] {α : Fin n → ℝ}
    (hα : ∀ i, 0 ≤ α i) (I : Ideal (MvPolynomial (Fin n) k)) : 0 ≤ valMonomialIdeal α I := by
  apply Real.sInf_nonneg; rintro _ ⟨f, _, rfl⟩; exact valMonomialPoly_nonneg hα f

private lemma newtonPolyIdeal_subset_nonneg {n : ℕ} {k : Type} [Field k] (I : Ideal (MvPolynomial (Fin n) k)) :
    newtonPolyIdeal I ⊆ {u : Fin n → ℝ | ∀ i, 0 ≤ u i} := by
  apply convexHull_min
  · rintro _ ⟨_, rfl, _⟩ _; exact Nat.cast_nonneg _
  · exact fun _ hx _ hy _ _ ha hb _ i => add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

private lemma newtonPolyIdeal_nonempty_iff {n : ℕ} {k : Type} [Field k]
    {I : Ideal (MvPolynomial (Fin n) k)} (hI : IsMonomialIdeal I) :
    (newtonPolyIdeal I).Nonempty ↔ I ≠ ⊥ := by
  constructor
  · intro hne hbot; rw [hbot] at hne
    have hempty : {u : Fin n → ℝ | ∃ β : Fin n →₀ ℕ, u = expToReal β ∧
        MvPolynomial.monomial β (1 : k) ∈ (⊥ : Ideal (MvPolynomial (Fin n) k))} = ∅ := by ext u; simp
    unfold newtonPolyIdeal at hne; rw [hempty, convexHull_empty] at hne; exact Set.not_nonempty_empty hne
  · intro hne
    have hbot : ∃ f ∈ I, f ≠ (0 : MvPolynomial (Fin n) k) := by
      by_contra h; exact hne (eq_bot_iff.mpr fun f hf => Ideal.mem_bot.mpr (by_contra fun hf0 => h ⟨f, hf, hf0⟩))
    rcases hbot with ⟨f, hfI, hf0⟩
    rcases (Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hf0)) with ⟨β, hβ⟩
    exact ⟨expToReal β, subset_convexHull ℝ _ ⟨β, rfl, mem_monomialIdeal_support hI hfI hβ⟩⟩

private lemma valMonomialIdeal_eq_sInf_newton {n : ℕ} {k : Type} [Field k]
    {I : Ideal (MvPolynomial (Fin n) k)} (hI : IsMonomialIdeal I) (hne : I ≠ ⊥)
    {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i) :
    valMonomialIdeal α I = sInf ((fun u => innerProd u α) '' newtonPolyIdeal I) := by
  set E := {u : Fin n → ℝ | ∃ β : Fin n →₀ ℕ, u = expToReal β ∧ MvPolynomial.monomial β (1 : k) ∈ I}
  have hE_ne : E.Nonempty := by
    have hbot : ∃ f ∈ I, f ≠ (0 : MvPolynomial (Fin n) k) := by
      by_contra h; exact hne (eq_bot_iff.mpr fun f hf => Ideal.mem_bot.mpr (by_contra fun hf0 => h ⟨f, hf, hf0⟩))
    rcases hbot with ⟨f, hfI, hf0⟩
    rcases (Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hf0)) with ⟨β, hβ⟩
    exact ⟨expToReal β, β, rfl, mem_monomialIdeal_support hI hfI hβ⟩
  have hconv_ne : (newtonPolyIdeal I).Nonempty := hE_ne.mono (subset_convexHull ℝ E)
  have hE_bdd : BddBelow ((fun u => innerProd u α) '' E) := by
    refine ⟨0, ?_⟩; rintro _ ⟨_, ⟨_, rfl, _⟩, rfl⟩; exact innerProd_nonneg (fun _ => Nat.cast_nonneg _) hα
  have hconv_bdd : BddBelow ((fun u => innerProd u α) '' newtonPolyIdeal I) := by
    refine ⟨0, ?_⟩; rintro _ ⟨_, hu, rfl⟩; exact innerProd_nonneg (newtonPolyIdeal_subset_nonneg I hu) hα
  have hI_ne : ({f : MvPolynomial (Fin n) k | f ∈ I ∧ f ≠ 0}).Nonempty := by
    rcases hE_ne with ⟨_, β, _, hβ⟩; exact ⟨MvPolynomial.monomial β 1, hβ, by simp⟩
  have hI_bdd : BddBelow ((fun f => valMonomialPoly α f) '' {f | f ∈ I ∧ f ≠ 0}) := by
    refine ⟨0, ?_⟩; rintro _ ⟨f, _, rfl⟩; exact valMonomialPoly_nonneg hα f
  have h1 : valMonomialIdeal α I = sInf ((fun u => innerProd u α) '' E) := by
    apply le_antisymm
    · apply le_csInf (hE_ne.image _); rintro _ ⟨_, ⟨β, rfl, hβ⟩, rfl⟩
      dsimp only; rw [← valMonomialPoly_monomial (k := k) α β]
      exact csInf_le hI_bdd ⟨MvPolynomial.monomial β 1, ⟨hβ, by simp⟩, rfl⟩
    · apply le_csInf (hI_ne.image _); rintro _ ⟨f, ⟨hfI, hf0⟩, rfl⟩
      have hsupp := Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hf0)
      apply le_csInf (hsupp.to_set.image _); rintro _ ⟨β, hβ, rfl⟩
      exact csInf_le hE_bdd ⟨expToReal β, ⟨β, rfl, mem_monomialIdeal_support hI hfI hβ⟩, rfl⟩
  have h2 : sInf ((fun u => innerProd u α) '' newtonPolyIdeal I) = sInf ((fun u => innerProd u α) '' E) := by
    apply le_antisymm
    · exact csInf_le_csInf hconv_bdd (hE_ne.image _) (Set.image_mono (subset_convexHull ℝ E))
    · apply le_csInf (hconv_ne.image _); rintro _ ⟨u, hu, rfl⟩
      set c := sInf ((fun v => innerProd v α) '' E)
      have hsub : newtonPolyIdeal I ⊆ {v : Fin n → ℝ | c ≤ innerProd v α} :=
        convexHull_min (fun v hv => csInf_le hE_bdd ⟨v, hv, rfl⟩) fun x hx y hy a b ha hb hab => by
          change c ≤ innerProd (a • x + b • y) α
          have hx' : c ≤ innerProd x α := hx; have hy' : c ≤ innerProd y α := hy
          rw [innerProd_add, innerProd_smul, innerProd_smul]
          calc c = (a + b) * c := by rw [hab, one_mul]
            _ = a * c + b * c := by ring
            _ ≤ a * innerProd x α + b * innerProd y α :=
              add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
      exact hsub hu
  rw [h1, h2]

private lemma newtonPolyIdeal_add_single_real {n : ℕ} {k : Type} [Field k]
    {I : Ideal (MvPolynomial (Fin n) k)} {u : Fin n → ℝ} (hu : u ∈ newtonPolyIdeal I)
    (j : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    u + t • Pi.single j (1 : ℝ) ∈ newtonPolyIdeal I := by
  have hnat : ∀ m : ℕ, u + (m : ℝ) • Pi.single j (1 : ℝ) ∈ newtonPolyIdeal I := fun m => by
    have hsub : newtonPolyIdeal I ⊆ {v | v + (m : ℝ) • Pi.single j (1 : ℝ) ∈ newtonPolyIdeal I} := by
      apply convexHull_min
      · rintro _ ⟨β, rfl, hβ⟩
        refine subset_convexHull ℝ _ ⟨β + Finsupp.single j m, ?_, ?_⟩
        · ext i; by_cases hij : i = j
          · subst hij; simp [expToReal, Pi.single_eq_same]
          · simp [expToReal, Pi.single_apply, Finsupp.single_apply, hij, Ne.symm hij]
        · rw [show MvPolynomial.monomial (β + Finsupp.single j m) (1 : k) =
            MvPolynomial.monomial (Finsupp.single j m) 1 * MvPolynomial.monomial β 1 by
            rw [MvPolynomial.monomial_mul, mul_one, add_comm]]
          exact Ideal.mul_mem_left _ _ hβ
      · intro x hx y hy a b ha hb hab
        change a • x + b • y + (m : ℝ) • Pi.single j 1 ∈ newtonPolyIdeal I
        rw [show a • x + b • y + (m : ℝ) • Pi.single j 1 =
          a • (x + (m : ℝ) • Pi.single j 1) + b • (y + (m : ℝ) • Pi.single j 1) by
          rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]]
        exact convex_convexHull ℝ _ hx hy ha hb hab
    exact hsub hu
  set m := Nat.ceil t + 1
  have hm_pos : (0 : ℝ) < m := by positivity
  have htm : t ≤ m := by linarith [Nat.le_ceil t, show (m : ℝ) = (Nat.ceil t : ℝ) + 1 by exact_mod_cast rfl]
  have hcomb := convex_convexHull ℝ _ hu (hnat m)
    (show 0 ≤ 1 - t / (m : ℝ) by linarith [(div_le_one hm_pos).mpr htm])
    (div_nonneg ht (le_of_lt hm_pos)) (show (1 - t / (m : ℝ)) + t / (m : ℝ) = 1 by ring)
  have heq : (1 - t / (m : ℝ)) • u + (t / (m : ℝ)) • (u + (m : ℝ) • Pi.single j (1 : ℝ)) =
      u + t • Pi.single j (1 : ℝ) := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [ne_of_gt hm_pos]; ring
  rwa [heq] at hcomb

private lemma newtonPolyIdeal_add_subset {n : ℕ} {k : Type} [Field k]
    {I J K : Ideal (MvPolynomial (Fin n) k)} (hmul : I * J ≤ K)
    {u v : Fin n → ℝ} (hu : u ∈ newtonPolyIdeal I) (hv : v ∈ newtonPolyIdeal J) :
    u + v ∈ newtonPolyIdeal K := by
  have h1 : ∀ β, MvPolynomial.monomial β (1 : k) ∈ I → expToReal β + v ∈ newtonPolyIdeal K := fun β hβ => by
    have hsub : newtonPolyIdeal J ⊆ {w | expToReal β + w ∈ newtonPolyIdeal K} := by
      apply convexHull_min
      · rintro _ ⟨γ, rfl, hγ⟩
        refine subset_convexHull ℝ _ ⟨β + γ, by ext i; simp [expToReal], ?_⟩
        rw [show MvPolynomial.monomial (β + γ) (1 : k) =
          MvPolynomial.monomial β 1 * MvPolynomial.monomial γ 1 by rw [MvPolynomial.monomial_mul, mul_one]]
        exact hmul (Ideal.mul_mem_mul hβ hγ)
      · intro x hx y hy a b ha hb hab
        change expToReal β + (a • x + b • y) ∈ newtonPolyIdeal K
        rw [show expToReal β + (a • x + b • y) = a • (expToReal β + x) + b • (expToReal β + y) by
          rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]]
        exact convex_convexHull ℝ _ hx hy ha hb hab
    exact hsub hv
  have hsub2 : newtonPolyIdeal I ⊆ {w | w + v ∈ newtonPolyIdeal K} := by
    apply convexHull_min
    · rintro _ ⟨β, rfl, hβ⟩; exact h1 β hβ
    · intro x hx y hy a b ha hb hab
      change (a • x + b • y) + v ∈ newtonPolyIdeal K
      rw [show (a • x + b • y) + v = a • (x + v) + b • (y + v) by
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]]
      exact convex_convexHull ℝ _ hx hy ha hb hab
  exact hsub2 hu

private lemma newtonPolySeq_nat_smul {n : ℕ} {k : Type} [Field k]
    {a : ℕ → Ideal (MvPolynomial (Fin n) k)}
    (hgrad : ∀ p q, 1 ≤ p → 1 ≤ q → a p * a q ≤ a (p + q))
    {p} (hp : 1 ≤ p) {u} (hu : u ∈ newtonPolyIdeal (a p)) :
    ∀ c, 1 ≤ c → (c : ℝ) • u ∈ newtonPolyIdeal (a (c * p)) := by
  intro c hc; induction c with
  | zero => omega
  | succ c ih =>
    cases c with
    | zero => simpa using hu
    | succ c' =>
      have hsum := newtonPolyIdeal_add_subset (hgrad _ _ (by nlinarith) hp) (ih (by omega)) hu
      rw [show ((c' + 1 : ℕ) : ℝ) • u + u = ((c' + 2 : ℕ) : ℝ) • u by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring,
        show (c' + 1) * p + p = (c' + 2) * p by ring] at hsum
      exact hsum

private lemma newtonPolySeq_convex {n : ℕ} {k : Type} [Field k]
    {a : ℕ → Ideal (MvPolynomial (Fin n) k)} (ha : IsGradedMonomialSeq a) :
    Convex ℝ (newtonPolySeq a) := by
  set U := ⋃ (m : ℕ) (_ : 1 ≤ m), (fun u => (1 / (m : ℝ)) • u) '' newtonPolyIdeal (a m)
  have hU_rat : ∀ x ∈ U, ∀ y ∈ U, ∀ c d : ℕ, 1 ≤ c → c < d →
      ((c : ℝ) / d) • x + ((d - c : ℕ) / (d : ℝ)) • y ∈ U := by
    intro x hx y hy c d hc hcd
    rcases Set.mem_iUnion₂.mp hx with ⟨p, hp, u, hu, rfl⟩
    rcases Set.mem_iUnion₂.mp hy with ⟨q, hq, v, hv, rfl⟩
    have hcq : 1 ≤ c * q := Nat.mul_pos hc hq
    have hdc : 1 ≤ (d - c) * p := Nat.mul_pos (by omega) hp
    have hu' := newtonPolySeq_nat_smul ha.2.1 hp hu (c * q) hcq
    have hv' := newtonPolySeq_nat_smul ha.2.1 hq hv ((d - c) * p) hdc
    have hsum := newtonPolyIdeal_add_subset (ha.2.1 _ _ (Nat.mul_pos hcq hp) (Nat.mul_pos hdc hq)) hu' hv'
    rw [show c * q * p + (d - c) * p * q = d * p * q by
      have : c * q * p + (d - c) * p * q = (c + (d - c)) * (p * q) := by ring
      rw [this, Nat.add_sub_cancel' (le_of_lt hcd)]; ring] at hsum
    refine Set.mem_iUnion₂.mpr ⟨d * p * q, Nat.mul_pos (Nat.mul_pos (by omega) hp) hq, _, hsum, ?_⟩
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; field_simp [hd0, hp0, hq0]
  intro x hx y hy s t hs ht hst
  by_cases hs0 : s = 0
  · subst hs0; have ht1 : t = 1 := (by linarith); subst ht1; simpa using hy
  by_cases ht0 : t = 0
  · subst ht0; have hs1 : s = 1 := (by linarith); subst hs1; simpa using hx
  have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
  have hs_lt1 : s < 1 := by linarith [lt_of_le_of_ne ht (Ne.symm ht0)]
  change x ∈ closure U at hx; change y ∈ closure U at hy; change s • x + t • y ∈ closure U
  rw [Metric.mem_closure_iff] at hx hy ⊢
  intro ε hε
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show max 0 (s - ε / (4 * (‖x‖ + ‖y‖ + 1))) <
      min 1 (s + ε / (4 * (‖x‖ + ‖y‖ + 1))) by
    have hfrac : 0 < ε / (4 * (‖x‖ + ‖y‖ + 1)) := div_pos hε (by positivity)
    exact lt_min (max_lt zero_lt_one (by linarith)) (max_lt (by linarith) (by linarith)))
  have hr_pos : (0 : ℝ) < r := lt_of_le_of_lt (le_max_left _ _) hr1
  have hr_lt1 : (r : ℝ) < 1 := lt_of_lt_of_le hr2 (min_le_left _ _)
  have hr_close : |((r : ℝ) - s)| < ε / (4 * (‖x‖ + ‖y‖ + 1)) := abs_lt.mpr
    ⟨by linarith [le_max_right (0 : ℝ) (s - ε / (4 * (‖x‖ + ‖y‖ + 1)))],
     by linarith [min_le_right (1 : ℝ) (s + ε / (4 * (‖x‖ + ‖y‖ + 1)))]⟩
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr (by exact_mod_cast hr_pos)
  set c := r.num.toNat; set d := r.den
  have hcd : c < d := by
    have hq : r < 1 := by exact_mod_cast hr_lt1
    rw [← Rat.num_div_den r] at hq
    have h1 : (r.num : ℚ) < r.den := (div_lt_one (by exact_mod_cast r.pos)).mp hq
    have h2 : r.num < (r.den : ℤ) := by exact_mod_cast h1
    omega
  have hr_eq : (r : ℝ) = c / d := by
    rw [Rat.cast_def, ← Int.toNat_of_nonneg (le_of_lt hnum_pos)]; push_cast; rfl
  have h1r_eq : 1 - (r : ℝ) = ((d - c : ℕ) : ℝ) / d := by
    rw [hr_eq, Nat.cast_sub (le_of_lt hcd)]; field_simp [show (d : ℝ) ≠ 0 by exact_mod_cast (show d ≠ 0 by omega)]
  obtain ⟨x', hx'U, hxx'⟩ := hx (ε / 4) (by linarith)
  obtain ⟨y', hy'U, hyy'⟩ := hy (ε / 4) (by linarith)
  refine ⟨((c : ℝ) / d) • x' + ((d - c : ℕ) / (d : ℝ)) • y', hU_rat x' hx'U y' hy'U c d (by omega) hcd, ?_⟩
  rw [← hr_eq, ← h1r_eq]; rw [dist_eq_norm] at hxx' hyy' ⊢
  rw [show (s • x + t • y) - ((r : ℝ) • x' + (1 - (r : ℝ)) • y') =
      ((s - (r : ℝ)) • x + ((r : ℝ) - s) • y) + ((r : ℝ) • (x - x') + (1 - (r : ℝ)) • (y - y')) by
    rw [show t = 1 - s by linarith]; ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring]
  have h1 : ‖(s - (r : ℝ)) • x + ((r : ℝ) - s) • y‖ < ε / 4 := by
    have ha1 : ‖(s - (r : ℝ)) • x + ((r : ℝ) - s) • y‖ ≤ |(r : ℝ) - s| * (‖x‖ + ‖y‖) := by
      calc _ ≤ ‖(s - (r : ℝ)) • x‖ + ‖((r : ℝ) - s) • y‖ := norm_add_le _ _
        _ = |s - (r : ℝ)| * ‖x‖ + |(r : ℝ) - s| * ‖y‖ := by simp [norm_smul]
        _ = |(r : ℝ) - s| * (‖x‖ + ‖y‖) := by rw [abs_sub_comm]; ring
    have ha2 := mul_le_mul_of_nonneg_left (show ‖x‖ + ‖y‖ ≤ ‖x‖ + ‖y‖ + 1 by linarith) (abs_nonneg ((r : ℝ) - s))
    have ha3 := (lt_div_iff₀ (show (0 : ℝ) < 4 * (‖x‖ + ‖y‖ + 1) by positivity)).mp hr_close
    linarith
  have h2 : ‖(r : ℝ) • (x - x') + (1 - (r : ℝ)) • (y - y')‖ < ε / 4 + ε / 4 := by
    calc _ ≤ ‖(r : ℝ) • (x - x')‖ + ‖(1 - (r : ℝ)) • (y - y')‖ := norm_add_le _ _
      _ = |(r : ℝ)| * ‖x - x'‖ + |1 - (r : ℝ)| * ‖y - y'‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 1 * ‖x - x'‖ + 1 * ‖y - y'‖ := by
        rw [abs_of_pos hr_pos, abs_of_pos (by linarith)]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_of_lt hr_lt1) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      _ < ε / 4 + ε / 4 := by linarith
  linarith [norm_add_le ((s - (r : ℝ)) • x + ((r : ℝ) - s) • y) ((r : ℝ) • (x - x') + (1 - (r : ℝ)) • (y - y'))]

theorem prove_claim_3 : claim_3 := by
  intro n k _ _ a ha
  set U := ⋃ (m : ℕ) (_ : 1 ≤ m), (fun u => (1 / (m : ℝ)) • u) '' newtonPolyIdeal (a m)
  have hU_ne : U.Nonempty := by
    rcases ha.2.2 with ⟨m0, hm0, hm0ne⟩
    obtain ⟨v, hv⟩ := (newtonPolyIdeal_nonempty_iff (ha.1 m0 hm0)).mpr hm0ne
    exact ⟨(1 / (m0 : ℝ)) • v, Set.mem_iUnion₂.mpr ⟨m0, hm0, v, hv, rfl⟩⟩
  have hP_ne : (newtonPolySeq a).Nonempty := hU_ne.mono subset_closure
  have hP_nonneg : newtonPolySeq a ⊆ {u : Fin n → ℝ | ∀ i, 0 ≤ u i} :=
    closure_minimal (fun _ hu => by
      rcases Set.mem_iUnion₂.mp hu with ⟨m, _, v, hv, rfl⟩
      exact fun i => mul_nonneg (by positivity) (newtonPolyIdeal_subset_nonneg (a m) hv i))
      (by rw [show {u : Fin n → ℝ | ∀ i, 0 ≤ u i} = ⋂ i, {u : Fin n → ℝ | 0 ≤ u i} by ext; simp]
          exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))
  have hpart1 : ∀ α : Fin n → ℝ, (∀ i, 0 ≤ α i) →
      valMonomialSeq α a = sInf ((fun u => innerProd u α) '' newtonPolySeq a) := by
    intro α hα
    have hset_ne : {r : ℝ | ∃ m, 1 ≤ m ∧ a m ≠ ⊥ ∧ r = valMonomialIdeal α (a m) / m}.Nonempty := by
      rcases ha.2.2 with ⟨m0, hm0, hm0ne⟩; exact ⟨_, m0, hm0, hm0ne, rfl⟩
    have hset_bdd : BddBelow {r : ℝ | ∃ m, 1 ≤ m ∧ a m ≠ ⊥ ∧ r = valMonomialIdeal α (a m) / m} := by
      refine ⟨0, ?_⟩; rintro _ ⟨m, _, _, rfl⟩; exact div_nonneg (valMonomialIdeal_nonneg hα (a m)) (Nat.cast_nonneg m)
    have hP_bdd : BddBelow ((fun u => innerProd u α) '' newtonPolySeq a) := by
      refine ⟨0, ?_⟩; rintro _ ⟨_, hu, rfl⟩; exact innerProd_nonneg (hP_nonneg hu) hα
    have hU_bdd := hP_bdd.mono (Set.image_mono subset_closure)
    have hclos : sInf ((fun u => innerProd u α) '' newtonPolySeq a) = sInf ((fun u => innerProd u α) '' U) := by
      apply le_antisymm
      · exact csInf_le_csInf hP_bdd (hU_ne.image _) (Set.image_mono subset_closure)
      · apply le_csInf (hP_ne.image _); rintro _ ⟨u, hu, rfl⟩
        have hcont : Continuous (fun v : Fin n → ℝ => innerProd v α) := by unfold innerProd; fun_prop
        exact closure_minimal (fun v hv => csInf_le hU_bdd ⟨v, hv, rfl⟩) (isClosed_le continuous_const hcont) hu
    rw [hclos]
    apply le_antisymm
    · apply le_csInf (hU_ne.image _); rintro _ ⟨_, hu, rfl⟩
      rcases Set.mem_iUnion₂.mp hu with ⟨m, hm, v, hv, rfl⟩
      have hmne := (newtonPolyIdeal_nonempty_iff (ha.1 m hm)).mp ⟨v, hv⟩
      have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have hv_bdd : BddBelow ((fun w => innerProd w α) '' newtonPolyIdeal (a m)) := by
        refine ⟨0, ?_⟩; rintro _ ⟨_, hw, rfl⟩; exact innerProd_nonneg (newtonPolyIdeal_subset_nonneg (a m) hw) hα
      have h1 := csInf_le hset_bdd ⟨m, hm, hmne, rfl⟩
      have h2 : valMonomialIdeal α (a m) ≤ innerProd v α := by
        rw [valMonomialIdeal_eq_sInf_newton (ha.1 m hm) hmne hα]; exact csInf_le hv_bdd ⟨v, hv, rfl⟩
      calc valMonomialSeq α a ≤ valMonomialIdeal α (a m) / m := h1
        _ ≤ innerProd v α / m := div_le_div_of_nonneg_right h2 (le_of_lt hmpos)
        _ = innerProd ((1 / (m : ℝ)) • v) α := by rw [innerProd_smul]; ring
    · apply le_csInf hset_ne; rintro _ ⟨m, hm, hmne, rfl⟩
      have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      rw [le_div_iff₀ hmpos, valMonomialIdeal_eq_sInf_newton (ha.1 m hm) hmne hα]
      apply le_csInf (((newtonPolyIdeal_nonempty_iff (ha.1 m hm)).mpr hmne).image _); rintro _ ⟨v, hv, rfl⟩
      have hle := csInf_le hU_bdd ⟨_, Set.mem_iUnion₂.mpr ⟨m, hm, v, hv, rfl⟩, rfl⟩
      dsimp only at hle; rw [innerProd_smul] at hle
      have h3 := mul_le_mul_of_nonneg_right hle (le_of_lt hmpos)
      calc _ ≤ 1 / (m : ℝ) * innerProd v α * m := h3
        _ = innerProd v α := by field_simp [ne_of_gt hmpos]
  refine ⟨hpart1, ?_⟩
  ext u0; constructor
  · intro hu0
    refine ⟨hP_nonneg hu0, fun α hα => ?_⟩
    rw [hpart1 α hα]
    have hP_bdd : BddBelow ((fun u => innerProd u α) '' newtonPolySeq a) := by
      refine ⟨0, ?_⟩; rintro _ ⟨_, hu, rfl⟩; exact innerProd_nonneg (hP_nonneg hu) hα
    exact csInf_le hP_bdd ⟨u0, hu0, rfl⟩
  · rintro ⟨_, hu0_ineq⟩
    by_contra hnot
    obtain ⟨L, b, hLu0, hLP⟩ := geometric_hahn_banach_point_closed (newtonPolySeq_convex ha) isClosed_closure hnot
    let α : Fin n → ℝ := fun i => L (Pi.single i 1)
    have hL_eq : ∀ u : Fin n → ℝ, L u = innerProd u α := fun u => by
      conv_lhs => rw [show u = ∑ i : Fin n, u i • Pi.single i 1 by ext j; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]; simp [innerProd, α, map_smul]
    have hP_shift : ∀ u ∈ newtonPolySeq a, ∀ (j : Fin n) (t : ℝ), 0 ≤ t → u + t • Pi.single j (1 : ℝ) ∈ newtonPolySeq a := by
      intro u hu j t ht
      have hsub : newtonPolySeq a ⊆ (fun v : Fin n → ℝ => v + t • Pi.single j (1 : ℝ)) ⁻¹' newtonPolySeq a :=
        closure_minimal (fun _ hv => by
          rcases Set.mem_iUnion₂.mp hv with ⟨m, hm, w, hw, rfl⟩
          have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
          exact subset_closure (Set.mem_iUnion₂.mpr ⟨m, hm, _,
            newtonPolyIdeal_add_single_real hw j (mul_nonneg (le_of_lt hmpos) ht), by
            ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [ne_of_gt hmpos]⟩))
          (isClosed_closure.preimage (continuous_id.add continuous_const))
      exact hsub hu
    have hα_nn : ∀ i, 0 ≤ α i := fun i => by
      by_contra hneg
      rcases hP_ne with ⟨u1, hu1⟩
      set t := max 0 ((L u1 - b) / (-α i) + 1)
      have hgt := hLP _ (hP_shift u1 hu1 i t (le_max_left _ _))
      rw [map_add, map_smul, smul_eq_mul] at hgt
      have hpos : 0 < -α i := by linarith [lt_of_not_ge hneg]
      have ht_ge : (L u1 - b) / (-α i) + 1 ≤ t := le_max_right _ _
      have hmul := mul_le_mul_of_nonneg_right ht_ge (le_of_lt hpos)
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hpos), one_mul, mul_neg] at hmul
      change b < L u1 + t * α i at hgt; linarith
    have hval_ge : b ≤ valMonomialSeq α a := by
      rw [hpart1 α hα_nn]
      apply le_csInf (hP_ne.image _); rintro _ ⟨u, hu, rfl⟩; dsimp only; rw [← hL_eq u]; exact le_of_lt (hLP u hu)
    rw [hL_eq u0] at hLu0; linarith [hu0_ineq α hα_nn]

theorem refute_claim_4 : ¬ claim_4 := by
  intro h; rcases h ℚ with ⟨I, _, _, hval⟩
  have h91 := hval 9 1 (by norm_num) (by norm_num)
  have hα_nn : ∀ i : Fin 2, 0 ≤ (fun j : Fin 2 => if j = 0 then (9 : ℝ) else 1) i := fun i => by fin_cases i <;> norm_num
  have hnn : 0 ≤ valMonomialSeq (fun j : Fin 2 => if j = 0 then (9 : ℝ) else 1) I := by
    apply Real.sInf_nonneg; rintro _ ⟨m, _, _, rfl⟩; exact div_nonneg (valMonomialIdeal_nonneg hα_nn (I m)) (Nat.cast_nonneg m)
  rw [show Real.sqrt ((9 : ℝ) * 1) = 3 by rw [mul_one, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h91
  linarith

private lemma krull_ideal_inter {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (K : Ideal R) :
    (⨅ l : ℕ, K + IsLocalRing.maximalIdeal R ^ l) = K := by
  apply le_antisymm _ (le_iInf fun _ => le_sup_left)
  intro x hx
  haveI : Module.Finite R (R ⧸ K) := Module.Finite.of_surjective (Submodule.mkQ K) (Submodule.mkQ_surjective K)
  have hbot := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := R ⧸ K)
    (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have hmem : Ideal.Quotient.mk K x ∈ ⨅ i : ℕ, IsLocalRing.maximalIdeal R ^ i • (⊤ : Submodule R (R ⧸ K)) := by
    rw [Submodule.mem_iInf]; intro l
    rcases Submodule.mem_sup.mp ((Submodule.mem_iInf _).mp hx l) with ⟨k, hk, y, hy, rfl⟩
    rw [show Ideal.Quotient.mk K (k + y) = y • Ideal.Quotient.mk K (1 : R) by
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hk, zero_add]
      change Ideal.Quotient.mk K y = Ideal.Quotient.mk K (y * 1); rw [mul_one]]
    exact Submodule.smul_mem_smul hy trivial
  rw [hbot, Submodule.mem_bot] at hmem; exact Ideal.Quotient.eq_zero_iff_mem.mp hmem

private lemma isLocalRing_quotient_of_ne_top {R : Type} [CommRing R] [IsLocalRing R]
    {J : Ideal R} (hJ : J ≠ ⊤) : IsLocalRing (R ⧸ J) := by
  haveI : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  refine IsLocalRing.of_nonunits_add fun a b ha hb hsum => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hxm : x + y ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).mpr
    (IsLocalRing.nonunits_add (fun hu => ha (hu.map _)) (fun hu => hb (hu.map _)))
  rcases hsum with ⟨u, hu⟩
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (R ⧸ J)ˣ).1
  have hmemJ : (x + y) * z - 1 ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (by
    rw [map_sub, map_mul, map_one, map_add, ← hu, hz]; simp)
  have h1 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
    simpa using (IsLocalRing.maximalIdeal R).sub_mem (Ideal.mul_mem_right z _ hxm) (IsLocalRing.le_maximalIdeal hJ hmemJ)
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

private lemma isArtinianRing_quotient_pow_max {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (k : ℕ) : IsArtinianRing (R ⧸ IsLocalRing.maximalIdeal R ^ k) := by
  by_cases hk : k = 0
  · subst hk
    haveI : Subsingleton (R ⧸ IsLocalRing.maximalIdeal R ^ 0) := by
      rw [pow_zero, Ideal.one_eq_top]; exact Ideal.Quotient.subsingleton_iff.mpr rfl
    infer_instance
  · have hne : IsLocalRing.maximalIdeal R ^ k ≠ ⊤ := fun ht =>
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_unique (ht ▸ Ideal.pow_le_self hk))
    haveI := isLocalRing_quotient_of_ne_top hne
    rw [isArtinianRing_iff_isNilpotent_maximalIdeal]
    refine ⟨k, ?_⟩; rw [Ideal.zero_eq_bot, eq_bot_iff]
    have hle : IsLocalRing.maximalIdeal (R ⧸ IsLocalRing.maximalIdeal R ^ k) ≤
        Ideal.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ k)) (IsLocalRing.maximalIdeal R) :=
      fun a ha => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact Ideal.mem_map_of_mem _ ((IsLocalRing.mem_maximalIdeal _).mpr fun hu =>
          ((IsLocalRing.mem_maximalIdeal _).mp ha) (hu.map _))
    calc _ ≤ (Ideal.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ k)) (IsLocalRing.maximalIdeal R)) ^ k :=
        Ideal.pow_right_mono hle k
      _ = Ideal.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ k)) (IsLocalRing.maximalIdeal R ^ k) :=
        (Ideal.map_pow _ _ _).symm
      _ = ⊥ := by rw [eq_bot_iff, Ideal.map_le_iff_le_comap]; exact fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx

private lemma chevalley_lemma {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] (I_seq : ℕ → Ideal R)
    (hdec : ∀ N, 1 ≤ N → I_seq (N + 1) ≤ I_seq N) :
    let I := ⨅ (N : ℕ) (_ : 1 ≤ N), I_seq N
    ∀ l, ∃ N, 1 ≤ N ∧ I_seq N ≤ I + IsLocalRing.maximalIdeal R ^ l := by
  intro I l; set 𝔪 := IsLocalRing.maximalIdeal R
  have hanti : ∀ a b, 1 ≤ a → a ≤ b → I_seq b ≤ I_seq a := fun a b ha hab => by
    induction hab with
    | refl => exact le_rfl
    | @step m hm ih => exact le_trans (hdec m (le_trans ha hm)) ih
  have hstab_raw : ∀ k, ∃ n0, 1 ≤ n0 ∧ k ≤ n0 ∧ ∀ n, n0 ≤ n → I_seq n + 𝔪 ^ k = I_seq n0 + 𝔪 ^ k := by
    intro k; haveI := isArtinianRing_quotient_pow_max (R := R) k
    let f : ℕ →o (Ideal (R ⧸ 𝔪 ^ k))ᵒᵈ :=
      { toFun := fun n => OrderDual.toDual (Ideal.map (Ideal.Quotient.mk (𝔪 ^ k)) (I_seq (n + 1)))
        monotone' := fun a b hab => Ideal.map_mono (hanti (a + 1) (b + 1) (by omega) (by omega)) }
    obtain ⟨m0, hm0⟩ := IsArtinian.monotone_stabilizes f
    refine ⟨max (m0 + 1) k, by omega, by omega, fun n hn => ?_⟩
    have hmap : Ideal.map (Ideal.Quotient.mk (𝔪 ^ k)) (I_seq n) =
        Ideal.map (Ideal.Quotient.mk (𝔪 ^ k)) (I_seq (max (m0 + 1) k)) := by
      have h4 : Ideal.map (Ideal.Quotient.mk (𝔪 ^ k)) (I_seq (n - 1 + 1)) =
          Ideal.map (Ideal.Quotient.mk (𝔪 ^ k)) (I_seq (max (m0 + 1) k - 1 + 1)) :=
        congrArg OrderDual.ofDual ((hm0 (n - 1) (by omega)).symm.trans (hm0 (max (m0 + 1) k - 1) (by omega)))
      rwa [show n - 1 + 1 = n by omega, show max (m0 + 1) k - 1 + 1 = max (m0 + 1) k by omega] at h4
    have hcomap := congrArg (Ideal.comap (Ideal.Quotient.mk (𝔪 ^ k))) hmap
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at hcomap
    change I_seq n + RingHom.ker (Ideal.Quotient.mk (𝔪 ^ k)) =
      I_seq (max (m0 + 1) k) + RingHom.ker (Ideal.Quotient.mk (𝔪 ^ k)) at hcomap
    rwa [Ideal.mk_ker] at hcomap
  choose n_raw hn_raw using hstab_raw
  let N : ℕ → ℕ := Nat.rec (n_raw 0) fun k prev => max prev (n_raw (k + 1))
  have hN_ge : ∀ k, n_raw k ≤ N k := fun k => by cases k with | zero => exact le_rfl | succ _ => exact le_max_right _ _
  have hN_mono : ∀ k, N k ≤ N (k + 1) := fun _ => le_max_left _ _
  have hN_pos : ∀ k, 1 ≤ N k := fun k => le_trans (hn_raw k).1 (hN_ge k)
  have hN_gek : ∀ k, k ≤ N k := fun k => le_trans (hn_raw k).2.1 (hN_ge k)
  let M : ℕ → Ideal R := fun k => I_seq (N k) + 𝔪 ^ k
  have hM_step : ∀ k, M (k + 1) + 𝔪 ^ k = M k := fun k => calc
    M (k + 1) + 𝔪 ^ k = I_seq (N (k + 1)) + (𝔪 ^ (k + 1) + 𝔪 ^ k) := sup_assoc _ _ _
    _ = I_seq (N (k + 1)) + 𝔪 ^ k := by rw [show 𝔪 ^ (k + 1) + 𝔪 ^ k = 𝔪 ^ k from sup_eq_right.mpr (Ideal.pow_le_pow_right (Nat.le_succ k))]
    _ = I_seq (N k) + 𝔪 ^ k := ((hn_raw k).2.2 _ (le_trans (hN_ge k) (hN_mono k))).trans ((hn_raw k).2.2 _ (hN_ge k)).symm
  by_contra hnot
  have hnl : ¬ I_seq (N l) ≤ I + 𝔪 ^ l := fun hle => hnot ⟨N l, hN_pos l, hle⟩
  obtain ⟨x0, hx0I, hx0not⟩ : ∃ x ∈ I_seq (N l), x ∉ I + 𝔪 ^ l := by
    by_contra h; exact hnl fun x hx => by_contra fun hxn => h ⟨x, hx, hxn⟩
  have hx0M : x0 ∈ M l := Submodule.mem_sup_left hx0I
  have hlift : ∀ k x, x ∈ M k → ∃ z ∈ M (k + 1), x - z ∈ 𝔪 ^ k := fun k x hx => by
    rw [← hM_step k] at hx; rcases Submodule.mem_sup.mp hx with ⟨z, hz, w, hw, hzw⟩
    exact ⟨z, hz, by rw [show x - z = w by rw [← hzw]; ring]; exact hw⟩
  let hseq : ∀ d : ℕ, Σ' x : R, x ∈ M (l + d) := Nat.rec ⟨x0, by simpa using hx0M⟩ fun d ih =>
    ⟨Classical.choose (hlift (l + d) ih.1 ih.2), (Classical.choose_spec (hlift (l + d) ih.1 ih.2)).1⟩
  let y : ℕ → R := fun d => (hseq d).1
  have hy0 : y 0 = x0 := rfl
  have hy_step : ∀ d, y d - y (d + 1) ∈ 𝔪 ^ (l + d) := fun d =>
    (Classical.choose_spec (hlift (l + d) (hseq d).1 (hseq d).2)).2
  let f : ℕ → R := fun k => if k ≤ l then x0 else y (k - l)
  have hf_step : ∀ k, f k - f (k + 1) ∈ 𝔪 ^ k := fun k => by
    by_cases hkl : k + 1 ≤ l
    · simp [f, show k ≤ l by omega, hkl]
    · by_cases hk : k ≤ l
      · rw [show k = l by omega, show f l = y 0 by simp [f, hy0], show f (l + 1) = y 1 by simp [f]]
        simpa using hy_step 0
      · rw [show f k = y (k - l) by simp [f, hk],
          show f (k + 1) = y (k - l + 1) by simp [f, hkl, show k + 1 - l = k - l + 1 by omega],
          ← show 𝔪 ^ (l + (k - l)) = 𝔪 ^ k by congr 1; omega]
        exact hy_step (k - l)
  have hf_cauchy : ∀ {m n}, m ≤ n → f m ≡ f n [SMOD (𝔪 ^ m • (⊤ : Submodule R R))] := fun hmn => by
    rw [SModEq.sub_mem, smul_eq_mul, ← Ideal.one_eq_top, mul_one]
    induction hmn with
    | refl => simp
    | @step k hk ih =>
      rw [show f _ - f (k + 1) = (f _ - f k) + (f k - f (k + 1)) by ring]
      exact (𝔪 ^ _).add_mem ih (Ideal.pow_le_pow_right hk (hf_step k))
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := 𝔪) (M := R) f hf_cauchy
  have hL_diff : ∀ k, f k - L ∈ 𝔪 ^ k := fun k => by
    have hk := hL k; rwa [SModEq.sub_mem, smul_eq_mul, ← Ideal.one_eq_top, mul_one] at hk
  have hL_notI : L ∉ I := fun hLI => hx0not (by
    rw [show x0 = L + (x0 - L) by ring]
    exact Submodule.add_mem_sup hLI (by simpa [f] using hL_diff l))
  apply hL_notI; rw [Submodule.mem_iInf]; intro n0; rw [Submodule.mem_iInf]; intro hn0
  rw [← krull_ideal_inter (I_seq n0), Submodule.mem_iInf]; intro k
  set K := max l (max n0 k)
  have hfK : f K ∈ M K := by
    by_cases hKl : K ≤ l
    · rw [le_antisymm hKl (le_max_left _ _)]; simpa [f] using hx0M
    · rw [show f K = y (K - l) by simp [f, hKl]]
      simpa [show l + (K - l) = K by omega] using (hseq (K - l)).2
  have hL_MK : L ∈ M K := by
    rw [show L = f K + (L - f K) by ring]
    exact (M K).add_mem hfK (Submodule.mem_sup_right (by simpa [neg_sub] using (𝔪 ^ K).neg_mem (hL_diff K)))
  exact (sup_le_sup (hanti n0 (N K) hn0 (le_trans (le_trans (le_max_left _ _) (le_max_right l _)) (hN_gek K)))
    (Ideal.pow_le_pow_right (le_trans (le_max_right _ _) (le_max_right l _)))) hL_MK

theorem prove_claim_5 : claim_5 := by
  intro R _ _ _ _ I_seq J_seq hIdec hJdec I J
  set 𝔪 := IsLocalRing.maximalIdeal R
  have hIanti : ∀ a b, 1 ≤ a → a ≤ b → I_seq b ≤ I_seq a := fun a b ha hab => by
    induction hab with | refl => exact le_rfl | @step m hm ih => exact le_trans (hIdec m (le_trans ha hm)) ih
  have hJanti : ∀ a b, 1 ≤ a → a ≤ b → J_seq b ≤ J_seq a := fun a b ha hab => by
    induction hab with | refl => exact le_rfl | @step m hm ih => exact le_trans (hJdec m (le_trans ha hm)) ih
  have hchevI := chevalley_lemma I_seq hIdec
  have hchevJ := chevalley_lemma J_seq hJdec
  refine ⟨le_antisymm (le_iInf fun N => le_iInf fun hN => Ideal.mul_mono (iInf₂_le N hN) (iInf₂_le N hN)) ?_,
    fun I' => le_antisymm ?_ (le_iInf fun N => le_iInf fun hN => sup_le_sup_left (iInf₂_le N hN) I')⟩
  · rw [← krull_ideal_inter (I * J)]; refine le_iInf fun l => ?_
    obtain ⟨N1, hN1, hIN1⟩ := hchevI l; obtain ⟨N2, hN2, hJN2⟩ := hchevJ l
    calc (⨅ (M : ℕ) (_ : 1 ≤ M), I_seq M * J_seq M) ≤ I_seq (max N1 N2) * J_seq (max N1 N2) :=
        iInf₂_le _ (le_trans hN1 (le_max_left _ _))
      _ ≤ (I + 𝔪 ^ l) * (J + 𝔪 ^ l) := Ideal.mul_mono (le_trans (hIanti _ _ hN1 (le_max_left _ _)) hIN1)
          (le_trans (hJanti _ _ hN2 (le_max_right _ _)) hJN2)
      _ ≤ I * J + 𝔪 ^ l := by
        rw [mul_add, add_mul, add_mul]
        exact sup_le (sup_le le_sup_left (le_trans Ideal.mul_le_left le_sup_right))
          (sup_le (le_trans Ideal.mul_le_right le_sup_right) (le_trans Ideal.mul_le_right le_sup_right))
  · rw [← krull_ideal_inter (I' + I)]; refine le_iInf fun l => ?_
    obtain ⟨N, hN, hIN⟩ := hchevI l
    calc (⨅ (M : ℕ) (_ : 1 ≤ M), (I' + I_seq M)) ≤ I' + I_seq N := iInf₂_le N hN
      _ ≤ I' + (I + 𝔪 ^ l) := sup_le_sup_left hIN I'
      _ = (I' + I) + 𝔪 ^ l := by rw [add_assoc]

end Audit.A2789

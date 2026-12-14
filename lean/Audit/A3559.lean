import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3559

/-! Shift automorphisms on Polynomial ℂ and RatFunc ℂ -/

noncomputable def shiftP (δ : ℂ) (p : Polynomial ℂ) : Polynomial ℂ :=
  p.comp (Polynomial.X + Polynomial.C δ)

noncomputable def shiftPRingHom (δ : ℂ) : Polynomial ℂ →+* Polynomial ℂ where
  toFun := shiftP δ
  map_one' := by simp [shiftP]
  map_mul' p q := by simp [shiftP, Polynomial.mul_comp]
  map_zero' := by simp [shiftP]
  map_add' p q := by simp [shiftP, Polynomial.add_comp]

theorem shiftP_comp (δ₁ δ₂ : ℂ) (p : Polynomial ℂ) :
    shiftP δ₁ (shiftP δ₂ p) = shiftP (δ₁ + δ₂) p := by
  simp only [shiftP, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp,
             Polynomial.C_comp, map_add]
  congr 1; abel

theorem shiftP_zero_shift (p : Polynomial ℂ) : shiftP 0 p = p := by
  simp [shiftP]

theorem shiftP_injective (δ : ℂ) : Function.Injective (shiftP δ) := by
  intro p q h
  have := congrArg (shiftP (-δ)) h
  simpa [shiftP_comp, shiftP_zero_shift] using this

noncomputable def shiftR (δ : ℂ) : RatFunc ℂ →+* RatFunc ℂ :=
  IsFractionRing.lift
    (g := (algebraMap (Polynomial ℂ) (RatFunc ℂ)).comp (shiftPRingHom δ))
    ((IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)).comp (shiftP_injective δ))

def IsPolyR (f : RatFunc ℂ) : Prop :=
  ∃ p : Polynomial ℂ, f = algebraMap (Polynomial ℂ) (RatFunc ℂ) p

noncomputable def constR (c : ℂ) : RatFunc ℂ :=
  algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c)

/-! Young diagram definitions (0-indexed rows λ 0 ≥ λ 1 ≥ ...) -/

def IsYoungDiagram (lam : ℕ → ℕ) : Prop :=
  Antitone lam ∧ ∃ H : ℕ, ∀ r : ℕ, H ≤ r → lam r = 0

def InYoungDiagram (lam : ℕ → ℕ) (a s : ℕ) : Prop :=
  (a = 0 ∧ s ≤ lam 0) ∨
  (s = 0 ∧ (a = 0 ∨ 0 < lam (a - 1))) ∨
  (0 < a ∧ 0 < s ∧ s ≤ lam (a - 1))

def OnYoungBoundary (lam : ℕ → ℕ) (a s : ℕ) : Prop :=
  InYoungDiagram lam a s ∧ lam a ≤ s

/-! Rational GL(Ñ|M̃) Q-system with bosonic and fermionic QQ-relations -/

def IsQSystemOn (hbar : ℂ) (Nmax Mmax : ℕ) (Q : Finset ℕ → Finset ℕ → RatFunc ℂ) : Prop :=
  -- Bosonic QQ-relation on bosonic indices
  (∀ (A J : Finset ℕ) (a b : ℕ),
    insert a (insert b A) ⊆ Finset.range Nmax → J ⊆ Finset.range Mmax →
    a ∉ A → b ∉ A → a ≠ b →
    ∃ c : ℂ, c ≠ 0 ∧
      Q (insert a (insert b A)) J * Q A J =
        constR c * (shiftR (hbar / 2) (Q (insert a A) J) * shiftR (-(hbar / 2)) (Q (insert b A) J) -
                    shiftR (-(hbar / 2)) (Q (insert a A) J) * shiftR (hbar / 2) (Q (insert b A) J))) ∧
  -- Bosonic QQ-relation on fermionic indices
  (∀ (A J : Finset ℕ) (i j : ℕ),
    A ⊆ Finset.range Nmax → insert i (insert j J) ⊆ Finset.range Mmax →
    i ∉ J → j ∉ J → i ≠ j →
    ∃ c : ℂ, c ≠ 0 ∧
      Q A (insert i (insert j J)) * Q A J =
        constR c * (shiftR (hbar / 2) (Q A (insert i J)) * shiftR (-(hbar / 2)) (Q A (insert j J)) -
                    shiftR (-(hbar / 2)) (Q A (insert i J)) * shiftR (hbar / 2) (Q A (insert j J)))) ∧
  -- Fermionic QQ-relation
  (∀ (A J : Finset ℕ) (a j : ℕ),
    insert a A ⊆ Finset.range Nmax → insert j J ⊆ Finset.range Mmax →
    a ∉ A → j ∉ J →
    ∃ c : ℂ, c ≠ 0 ∧
      Q (insert a A) J * Q A (insert j J) =
        constR c * (shiftR (hbar / 2) (Q (insert a A) (insert j J)) * shiftR (-(hbar / 2)) (Q A J) -
                    shiftR (-(hbar / 2)) (Q (insert a A) (insert j J)) * shiftR (hbar / 2) (Q A J)))

/-! Hook-length product for a 2-row Young diagram (lam1, lam2) with lam2 ≤ lam1 -/

def hookProd2Row (lam1 lam2 : ℕ) : ℕ :=
  (∏ s ∈ Finset.range lam2, (lam1 - s + 1)) *
  (∏ s ∈ Finset.range (lam1 - lam2), (lam1 - lam2 - s)) *
  (∏ s ∈ Finset.range lam2, (lam2 - s))

/-! Two-row SU(2) Young diagram (L - M, M) -/

def su2Diagram (L M : ℕ) : ℕ → ℕ
  | 0 => L - M
  | 1 => M
  | _ + 2 => 0

/-! =======================================================================
    ALL 5 FORMALIZED CLAIMS OF arXiv:1608.06504v3
    ======================================================================= -/

/-- Main Lemma (Section IV.C / Appendix B): Polynomiality lemma for GL(N|M) Q-systems. -/
def claim_1 : Prop :=
  ∀ (lam : ℕ → ℕ) (H : ℕ),
    Antitone lam →
    (∀ r : ℕ, H ≤ r → lam r = 0) →
    ∀ (hbar : ℂ), hbar ≠ 0 →
    ∀ (Q : Finset ℕ → Finset ℕ → RatFunc ℂ),
      IsQSystemOn hbar H (lam 0) Q →
      (∀ a s : ℕ, InYoungDiagram lam a s → IsPolyR (Q (Finset.range a) (Finset.range s))) →
      (∀ a s : ℕ, OnYoungBoundary lam a s → Q (Finset.range a) (Finset.range s) = 1) →
      ∀ (N M : ℕ), OnYoungBoundary lam N M →
        ∀ A J : Finset ℕ, A ⊆ Finset.range N → J ⊆ Finset.range M → IsPolyR (Q A J)

/-- Section IV.A, Eqs. (8)-(9): Printed equivalence between polynomial T in Baxter Eq. (8) and Remainder Eq. (9). -/
def claim_2 : Prop :=
  ∀ (L : ℕ), 1 ≤ L →
    ∀ (hbar : ℂ), hbar ≠ 0 →
      ∀ (Q : Polynomial ℂ), Q.Monic → 1 ≤ Q.natDegree →
        ((∃ T : Polynomial ℂ,
          shiftP (hbar / 2) (Polynomial.X ^ L) * shiftP (-hbar) Q +
          shiftP (-(hbar / 2)) (Polynomial.X ^ L) * shiftP hbar Q = T * Q) ↔
         (shiftP hbar (Polynomial.X ^ L) * shiftP (-(hbar / 2)) Q +
          shiftP (-hbar) (Polynomial.X ^ L) * shiftP (hbar / 2) Q) %ₘ Q = 0)

/-- Section IV.A, Eq. (10): Polynomial Wronskian partner Q̃ yields polynomial T solving Baxter Eq. (8). -/
def claim_3 : Prop :=
  ∀ (L : ℕ) (hbar c : ℂ), c ≠ 0 →
    ∀ (Q Qt : Polynomial ℂ),
      Polynomial.C c * Polynomial.X ^ L =
        shiftP (hbar / 2) Q * shiftP (-(hbar / 2)) Qt -
        shiftP (-(hbar / 2)) Q * shiftP (hbar / 2) Qt →
      let T : Polynomial ℂ :=
        Polynomial.C c⁻¹ *
          (shiftP hbar Q * shiftP (-hbar) Qt - shiftP (-hbar) Q * shiftP hbar Qt)
      shiftP (hbar / 2) (Polynomial.X ^ L) * shiftP (-hbar) Q +
      shiftP (-(hbar / 2)) (Polynomial.X ^ L) * shiftP hbar Q = T * Q

/-- Appendix A / Section II, Eq. (3): Hook-length multiplicity for 2-row SU(2) Young diagram (L - M, M). -/
def claim_4 : Prop :=
  ∀ (L M : ℕ), 1 ≤ M → 2 * M ≤ L →
    Nat.choose L (M - 1) ≤ Nat.choose L M ∧
    L.factorial = (Nat.choose L M - Nat.choose L (M - 1)) * hookProd2Row (L - M) M

/-- Appendix A: Momentum quantisation condition Q(ℏ/2)^L - Q(-ℏ/2)^L = 0 follows from the SU(2) Q-system. -/
def claim_5 : Prop :=
  ∀ (L M : ℕ), 1 ≤ L → 2 * M ≤ L →
    ∀ (hbar : ℂ), hbar ≠ 0 →
      ∀ (Q : Finset ℕ → Finset ℕ → RatFunc ℂ),
        IsQSystemOn hbar 2 (L - M) Q →
        Q ∅ ∅ = algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ L) →
        (∀ a s : ℕ, InYoungDiagram (su2Diagram L M) a s →
          IsPolyR (Q (Finset.range a) (Finset.range s))) →
        (∀ a s : ℕ, OnYoungBoundary (su2Diagram L M) a s →
          Q (Finset.range a) (Finset.range s) = 1) →
        (∀ A J : Finset ℕ, A ⊆ Finset.range 2 → J ⊆ Finset.range 0 → Q A J ≠ 0) →
        ∃ Q10 : Polynomial ℂ,
          Q (Finset.range 1) ∅ = algebraMap (Polynomial ℂ) (RatFunc ℂ) Q10 ∧
          (Q10.eval (hbar / 2)) ^ L - (Q10.eval (-(hbar / 2))) ^ L = 0

/-! =======================================================================
    HELPER LEMMAS FOR shiftP, shiftR, AND FINITE-DIFFERENCE POLYNOMIALITY
    ======================================================================= -/

private theorem shiftR_algebraMap (δ : ℂ) (p : Polynomial ℂ) :
    shiftR δ (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (shiftP δ p) := by
  rw [shiftR, IsFractionRing.lift_algebraMap]; rfl

private theorem shiftR_constR (δ c : ℂ) : shiftR δ (constR c) = constR c := by
  rw [constR, shiftR_algebraMap]; simp [shiftP]

private theorem shiftR_comp (δ₁ δ₂ : ℂ) (f : RatFunc ℂ) :
    shiftR δ₁ (shiftR δ₂ f) = shiftR (δ₁ + δ₂) f := by
  rw [← RatFunc.num_div_denom f]
  simp only [map_div₀, shiftR_algebraMap, shiftP_comp]

private theorem shiftR_zero_shift (f : RatFunc ℂ) : shiftR 0 f = f := by
  rw [← RatFunc.num_div_denom f]
  simp only [map_div₀, shiftR_algebraMap, shiftP_zero_shift]

private theorem isPolyR_constR (c : ℂ) : IsPolyR (constR c) :=
  ⟨Polynomial.C c, rfl⟩

private theorem isPolyR_one : IsPolyR (1 : RatFunc ℂ) :=
  ⟨1, by simp⟩

private theorem isPolyR_mul {f g : RatFunc ℂ} (hf : IsPolyR f) (hg : IsPolyR g) :
    IsPolyR (f * g) := by
  rcases hf with ⟨p, rfl⟩; rcases hg with ⟨q, rfl⟩
  exact ⟨p * q, by simp⟩

private theorem isPolyR_shift {f : RatFunc ℂ} (δ : ℂ) (hf : IsPolyR f) :
    IsPolyR (shiftR δ f) := by
  rcases hf with ⟨p, rfl⟩
  exact ⟨shiftP δ p, shiftR_algebraMap δ p⟩

private theorem isPolyR_of_const_mul {c : ℂ} (hc : c ≠ 0) {f : RatFunc ℂ}
    (hf : IsPolyR (constR c * f)) : IsPolyR f := by
  rcases hf with ⟨p, hp⟩
  refine ⟨Polynomial.C c⁻¹ * p, ?_⟩
  have hcR : constR c ≠ 0 := by
    intro h0
    have h1 : (Polynomial.C c : Polynomial ℂ) = 0 :=
      IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) (by simpa [constR] using h0)
    exact hc (Polynomial.C_eq_zero.1 h1)
  apply mul_left_cancel₀ hcR
  rw [hp, map_mul, ← mul_assoc, constR, ← map_mul, ← Polynomial.C_mul, mul_inv_cancel₀ hc,
      Polynomial.C_1, map_one, one_mul]

private theorem eval_shiftP (δ z : ℂ) (p : Polynomial ℂ) :
    (shiftP δ p).eval z = p.eval (z + δ) := by
  simp [shiftP, Polynomial.eval_comp]

private theorem isPolyR_of_shift_sub {hbar : ℂ} (hh : hbar ≠ 0) {f : RatFunc ℂ}
    (hdiff : IsPolyR (shiftR (hbar / 2) f - shiftR (-(hbar / 2)) f)) :
    IsPolyR f := by
  rcases hdiff with ⟨r, hr⟩
  set p := f.num
  set q := f.denom
  have hq0 : q ≠ 0 := RatFunc.denom_ne_zero f
  have hcop : IsCoprime p q := RatFunc.isCoprime_num_denom f
  by_cases hdeg : q.degree = 0
  · -- q is a nonzero constant polynomial, so f = p / q is a polynomial!
    have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_degree_eq_zero hdeg
    have hq0c : q.coeff 0 ≠ 0 := by
      intro hc; apply hq0; rw [hqC, hc, Polynomial.C_0]
    refine ⟨Polynomial.C (q.coeff 0)⁻¹ * p, ?_⟩
    rw [← RatFunc.num_div_denom f]
    change algebraMap (Polynomial ℂ) (RatFunc ℂ) p / algebraMap (Polynomial ℂ) (RatFunc ℂ) q = _
    have hqR : algebraMap (Polynomial ℂ) (RatFunc ℂ) q ≠ 0 := by
      intro h0; exact hq0 (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) (by simpa using h0))
    have hq1 : Polynomial.C (q.coeff 0)⁻¹ * q = 1 := by
      nth_rw 2 [hqC]
      rw [← Polynomial.C_mul, inv_mul_cancel₀ hq0c, Polynomial.C_1]
    rw [div_eq_iff hqR, map_mul, mul_right_comm, ← map_mul, hq1, map_one, one_mul]
  · -- q has degree >= 1; pick a root z0 maximizing Re(z0 / hbar)!
    exfalso
    have hq_roots_ne : q.roots.toFinset.Nonempty := by
      rcases IsAlgClosed.exists_root q hdeg with ⟨z, hz⟩
      exact ⟨z, Multiset.mem_toFinset.2 ((Polynomial.mem_roots hq0).2 hz)⟩
    rcases Finset.exists_max_image q.roots.toFinset (fun z => (z / hbar).re) hq_roots_ne with
      ⟨z0, hz0_mem, hz0_max⟩
    have hz0_root : q.eval z0 = 0 := (Polynomial.mem_roots hq0).1 (Multiset.mem_toFinset.1 hz0_mem)
    -- Clear denominators in shiftR (hbar/2) f - shiftR (-hbar/2) f = r
    have hqp0 : algebraMap (Polynomial ℂ) (RatFunc ℂ) (shiftP (hbar / 2) q) ≠ 0 := by
      intro h0
      exact hq0 (shiftP_injective (hbar / 2)
        ((IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) (by simpa using h0)).trans (by simp [shiftP])))
    have hqm0 : algebraMap (Polynomial ℂ) (RatFunc ℂ) (shiftP (-(hbar / 2)) q) ≠ 0 := by
      intro h0
      exact hq0 (shiftP_injective (-(hbar / 2))
        ((IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) (by simpa using h0)).trans (by simp [shiftP])))
    have hrat : algebraMap (Polynomial ℂ) (RatFunc ℂ) (shiftP (hbar / 2) p) /
                  algebraMap (Polynomial ℂ) (RatFunc ℂ) (shiftP (hbar / 2) q) -
                algebraMap (Polynomial ℂ) (RatFunc ℂ) (shiftP (-(hbar / 2)) p) /
                  algebraMap (Polynomial ℂ) (RatFunc ℂ) (shiftP (-(hbar / 2)) q) =
                algebraMap (Polynomial ℂ) (RatFunc ℂ) r := by
      rw [← hr, ← RatFunc.num_div_denom f]
      simp only [map_div₀, shiftR_algebraMap]
      rfl
    have hpoly_eq : shiftP (hbar / 2) p * shiftP (-(hbar / 2)) q -
                    shiftP (-(hbar / 2)) p * shiftP (hbar / 2) q =
                    r * shiftP (hbar / 2) q * shiftP (-(hbar / 2)) q := by
      apply IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
      simp only [map_sub, map_mul]
      rw [div_sub_div _ _ hqp0 hqm0, div_eq_iff (mul_ne_zero hqp0 hqm0)] at hrat
      linear_combination hrat
    -- Evaluate at u0 := z0 + hbar / 2
    have hev := congrArg (Polynomial.eval (z0 + hbar / 2)) hpoly_eq
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, eval_shiftP] at hev
    have hm1 : z0 + hbar / 2 + -(hbar / 2) = z0 := by ring
    have hp1 : z0 + hbar / 2 + hbar / 2 = z0 + hbar := by ring
    rw [hm1, hp1, hz0_root, mul_zero, zero_sub, mul_zero] at hev
    have hprod0 : p.eval z0 * q.eval (z0 + hbar) = 0 := by
      have : -(p.eval z0 * q.eval (z0 + hbar)) = 0 := hev
      exact neg_eq_zero.1 this
    rcases mul_eq_zero.1 hprod0 with hpz0 | hqzh
    · rcases hcop with ⟨a, b, hab⟩
      have h1 := congrArg (Polynomial.eval z0) hab
      simp [hpz0, hz0_root] at h1
    · have hmem : z0 + hbar ∈ q.roots.toFinset :=
        Multiset.mem_toFinset.2 ((Polynomial.mem_roots hq0).2 hqzh)
      have hle := hz0_max (z0 + hbar) hmem
      have hre : ((z0 + hbar) / hbar).re = (z0 / hbar).re + 1 := by
        rw [add_div, div_self hh]; simp
      linarith

private theorem isPolyR_of_shift_sub' {hbar : ℂ} (hh : hbar ≠ 0) {f : RatFunc ℂ}
    (hdiff : IsPolyR (shiftR (-(hbar / 2)) f - shiftR (hbar / 2) f)) :
    IsPolyR f := by
  apply isPolyR_of_shift_sub hh
  rcases hdiff with ⟨p, hp⟩
  refine ⟨-p, ?_⟩
  rw [map_neg, ← hp]; ring

/-! =======================================================================
    PROOF OF CLAIM 3 (WRONSKIAN => BAXTER) AND REFUTATION OF CLAIM 2 (EQ. 9)
    ======================================================================= -/

theorem prove_claim_3 : claim_3 := by
  intro L hbar c hc Q Qt hw T
  have h1' : Polynomial.C c * shiftP (hbar / 2) (Polynomial.X ^ L) =
      shiftP hbar Q * Qt - Q * shiftP hbar Qt := by
    have ha := congrArg (shiftP (hbar / 2)) hw
    simp only [shiftP, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.C_comp] at ha
    change Polynomial.C c * shiftP (hbar / 2) (Polynomial.X ^ L) =
      shiftP (hbar / 2) (shiftP (hbar / 2) Q) * shiftP (hbar / 2) (shiftP (-(hbar / 2)) Qt) -
      shiftP (hbar / 2) (shiftP (-(hbar / 2)) Q) * shiftP (hbar / 2) (shiftP (hbar / 2) Qt) at ha
    rw [shiftP_comp, shiftP_comp, shiftP_comp, shiftP_comp,
        show hbar / 2 + hbar / 2 = hbar by ring,
        show hbar / 2 + -(hbar / 2) = 0 by ring, shiftP_zero_shift, shiftP_zero_shift] at ha
    exact ha
  have h2' : Polynomial.C c * shiftP (-(hbar / 2)) (Polynomial.X ^ L) =
      Q * shiftP (-hbar) Qt - shiftP (-hbar) Q * Qt := by
    have hb := congrArg (shiftP (-(hbar / 2))) hw
    simp only [shiftP, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.C_comp] at hb
    change Polynomial.C c * shiftP (-(hbar / 2)) (Polynomial.X ^ L) =
      shiftP (-(hbar / 2)) (shiftP (hbar / 2) Q) * shiftP (-(hbar / 2)) (shiftP (-(hbar / 2)) Qt) -
      shiftP (-(hbar / 2)) (shiftP (-(hbar / 2)) Q) * shiftP (-(hbar / 2)) (shiftP (hbar / 2) Qt) at hb
    rw [shiftP_comp, shiftP_comp, shiftP_comp, shiftP_comp,
        show -(hbar / 2) + hbar / 2 = 0 by ring,
        show -(hbar / 2) + -(hbar / 2) = -hbar by ring, shiftP_zero_shift, shiftP_zero_shift] at hb
    exact hb
  have hcpoly : Polynomial.C c *
      (shiftP (hbar / 2) (Polynomial.X ^ L) * shiftP (-hbar) Q +
       shiftP (-(hbar / 2)) (Polynomial.X ^ L) * shiftP hbar Q) =
      (shiftP hbar Q * shiftP (-hbar) Qt - shiftP (-hbar) Q * shiftP hbar Qt) * Q := by
    linear_combination shiftP (-hbar) Q * h1' + shiftP hbar Q * h2'
  have hmul := congrArg (Polynomial.C c⁻¹ * ·) hcpoly
  dsimp only [T]
  rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1, one_mul] at hmul
  rw [hmul]; ring

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  let Q : Polynomial ℂ := Polynomial.X - Polynomial.C (1 / 2 : ℂ)
  have hQ_monic : Q.Monic := Polynomial.monic_X_sub_C (1 / 2 : ℂ)
  have hQ_deg : 1 ≤ Q.natDegree := by simp [Q]
  have hiff := h 4 (by omega) Complex.I Complex.I_ne_zero Q hQ_monic hQ_deg
  -- LHS holds via prove_claim_3 using Qt = X^4 + X^3 + X^2 + 5/16 and c = -3i
  let Qt : Polynomial ℂ :=
    Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.C (5 / 16 : ℂ)
  have hw : Polynomial.C (-3 * Complex.I) * Polynomial.X ^ 4 =
      shiftP (Complex.I / 2) Q * shiftP (-(Complex.I / 2)) Qt -
      shiftP (-(Complex.I / 2)) Q * shiftP (Complex.I / 2) Qt := by
    apply Polynomial.funext
    intro z
    simp only [Q, Qt, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
               Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, eval_shiftP]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
    have hI4 : Complex.I ^ 4 = 1 := by rw [pow_succ, hI3]; linear_combination -hI2
    have hI5 : Complex.I ^ 5 = Complex.I := by rw [pow_succ, hI4, one_mul]
    ring_nf
    simp only [hI5, hI4, hI3, hI2]
    ring
  have hcne : (-3 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  have hLHS : ∃ T : Polynomial ℂ,
      shiftP (Complex.I / 2) (Polynomial.X ^ 4) * shiftP (-Complex.I) Q +
      shiftP (-(Complex.I / 2)) (Polynomial.X ^ 4) * shiftP Complex.I Q = T * Q :=
    ⟨_, prove_claim_3 4 Complex.I (-3 * Complex.I) hcne Q Qt hw⟩
  have hRHS := hiff.1 hLHS
  have hdvd : Q ∣ (shiftP Complex.I (Polynomial.X ^ 4) * shiftP (-(Complex.I / 2)) Q +
                   shiftP (-Complex.I) (Polynomial.X ^ 4) * shiftP (Complex.I / 2) Q) :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hQ_monic).1 hRHS
  rcases hdvd with ⟨R, hR⟩
  have hev := congrArg (Polynomial.eval (1 / 2 : ℂ)) hR
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
             Polynomial.eval_sub, Polynomial.eval_C, eval_shiftP, Q] at hev
  have h0 : ((1 / 2 : ℂ) - 1 / 2) = 0 := by ring
  rw [h0, zero_mul] at hev
  have hval : ((1 / 2 : ℂ) + Complex.I) ^ 4 * (1 / 2 + -(Complex.I / 2) - 1 / 2) +
              ((1 / 2 : ℂ) + -Complex.I) ^ 4 * (1 / 2 + Complex.I / 2 - 1 / 2) = (-3 / 2 : ℂ) := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
    have hI4 : Complex.I ^ 4 = 1 := by rw [pow_succ, hI3]; linear_combination -hI2
    have hI5 : Complex.I ^ 5 = Complex.I := by rw [pow_succ, hI4, one_mul]
    ring_nf
    simp only [hI5, hI4, hI3, hI2]
    ring
  rw [hval] at hev
  norm_num at hev

/-! =======================================================================
    PROOF OF CLAIM 4: HOOK-LENGTH FORMULA FOR 2-ROW SU(2) YOUNG DIAGRAM
    ======================================================================= -/

private theorem prod_range_sub (n : ℕ) : (∏ s ∈ Finset.range n, (n - s)) = n.factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ', Nat.sub_zero, Nat.factorial_succ, mul_comm]
    congr 1
    rw [← ih]
    exact Finset.prod_congr rfl fun x _ => by omega

private theorem prod_range_shift (a b : ℕ) :
    (∏ s ∈ Finset.range b, (a + b - s)) * a.factorial = (a + b).factorial := by
  induction b with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ', Nat.sub_zero]
    have hcong : (∏ x ∈ Finset.range k, (a + (k + 1) - (x + 1))) =
        ∏ x ∈ Finset.range k, (a + k - x) :=
      Finset.prod_congr rfl fun x _ => by omega
    rw [hcong]
    calc (∏ x ∈ Finset.range k, (a + k - x)) * (a + (k + 1)) * a.factorial
        = (a + (k + 1)) * ((∏ x ∈ Finset.range k, (a + k - x)) * a.factorial) := by ring
      _ = (a + k + 1) * (a + k).factorial := by rw [ih, show a + (k + 1) = a + k + 1 by omega]
      _ = (a + (k + 1)).factorial := by rw [← Nat.factorial_succ, show a + k + 1 = a + (k + 1) by omega]

theorem prove_claim_4 : claim_4 := by
  intro L M hM h2M
  have hLM : M ≤ L - M := by omega
  have hle : Nat.choose L (M - 1) ≤ Nat.choose L M := by
    have h1 : Nat.choose L (M - 1) * (L - M + 1) = Nat.choose L M * M := by
      have hsucc := Nat.choose_succ_right_eq L (M - 1)
      have hme : M - 1 + 1 = M := by omega
      have hle2 : L - (M - 1) = L - M + 1 := by omega
      rw [hme, hle2] at hsucc
      linarith
    have hgt : M ≤ L - M + 1 := by omega
    nlinarith
  refine ⟨hle, ?_⟩
  -- Compute hookProd2Row (L - M) M = ((L - M + 1)! / (L - 2M + 1)) * M!
  have hhook : hookProd2Row (L - M) M * (L - 2 * M + 1) = (L - M + 1).factorial * M.factorial := by
    dsimp only [hookProd2Row]
    have h3 : (∏ s ∈ Finset.range M, (M - s)) = M.factorial := prod_range_sub M
    have h2 : (∏ s ∈ Finset.range (L - M - M), (L - M - M - s)) = (L - 2 * M).factorial := by
      have heq : L - M - M = L - 2 * M := by omega
      rw [heq]; exact prod_range_sub (L - 2 * M)
    have h1 : (∏ s ∈ Finset.range M, (L - M - s + 1)) * (L - 2 * M + 1).factorial =
        (L - M + 1).factorial := by
      have := prod_range_shift (L - 2 * M + 1) M
      have hsum : (L - 2 * M + 1) + M = L - M + 1 := by omega
      rw [hsum] at this
      rw [← this]
      congr 1
      apply Finset.prod_congr rfl
      intro s hs
      have hlt : s < M := Finset.mem_range.1 hs
      omega
    rw [h3, h2]
    have hfac : (L - 2 * M).factorial * (L - 2 * M + 1) = (L - 2 * M + 1).factorial := by
      rw [Nat.factorial_succ, mul_comm]
    calc (∏ s ∈ Finset.range M, (L - M - s + 1)) * (L - 2 * M).factorial * M.factorial * (L - 2 * M + 1)
        = ((∏ s ∈ Finset.range M, (L - M - s + 1)) * ((L - 2 * M).factorial * (L - 2 * M + 1))) * M.factorial := by ring
      _ = ((∏ s ∈ Finset.range M, (L - M - s + 1)) * (L - 2 * M + 1).factorial) * M.factorial := by rw [hfac]
      _ = (L - M + 1).factorial * M.factorial := by rw [h1]
  have hpos : 0 < L - 2 * M + 1 := by omega
  -- Multiply desired equality by (L - 2*M + 1)
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [mul_assoc, hhook]
  have hcM : Nat.choose L M * (M.factorial * (L - M).factorial) = L.factorial := by
    rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial (by omega)
  have hcM1 : Nat.choose L (M - 1) * ((M - 1).factorial * (L - (M - 1)).factorial) = L.factorial := by
    rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial (by omega)
  have hfac1 : (L - M + 1).factorial = (L - M + 1) * (L - M).factorial := Nat.factorial_succ (L - M)
  have hfac2 : M.factorial = M * (M - 1).factorial := by
    have : M = (M - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.factorial_succ]
    rw [← this]
  have hLM1 : L - (M - 1) = L - M + 1 := by omega
  rw [hLM1] at hcM1
  have hsub_mul : (Nat.choose L M - Nat.choose L (M - 1)) * ((L - M + 1).factorial * M.factorial) =
      Nat.choose L M * ((L - M + 1).factorial * M.factorial) -
      Nat.choose L (M - 1) * ((L - M + 1).factorial * M.factorial) := Nat.sub_mul _ _ _
  rw [hsub_mul]
  have ht1 : Nat.choose L M * ((L - M + 1).factorial * M.factorial) = L.factorial * (L - M + 1) := by
    rw [hfac1]
    calc Nat.choose L M * ((L - M + 1) * (L - M).factorial * M.factorial)
        = (Nat.choose L M * (M.factorial * (L - M).factorial)) * (L - M + 1) := by ring
      _ = L.factorial * (L - M + 1) := by rw [hcM]
  have ht2 : Nat.choose L (M - 1) * ((L - M + 1).factorial * M.factorial) = L.factorial * M := by
    rw [hfac2]
    calc Nat.choose L (M - 1) * ((L - M + 1).factorial * (M * (M - 1).factorial))
        = (Nat.choose L (M - 1) * ((M - 1).factorial * (L - M + 1).factorial)) * M := by ring
      _ = L.factorial * M := by rw [hcM1]
  rw [ht1, ht2]
  have hdist : L.factorial * (L - M + 1) - L.factorial * M = L.factorial * (L - M + 1 - M) :=
    (Nat.mul_sub_left_distrib L.factorial (L - M + 1) M).symm
  rw [hdist]
  congr 1; omega

/-! =======================================================================
    DESNANOT-JACOBI IDENTITY OVER ANY FIELD (VIA ADJUGATE + t*I PERTURBATION)
    ======================================================================= -/

private def delRC {α R : Type} (M : Matrix (Fin 2 ⊕ α) (Fin 2 ⊕ α) R) (r c : Fin 2) :
    Matrix (Unit ⊕ α) (Unit ⊕ α) R :=
  Matrix.of fun i j =>
    match i, j with
    | Sum.inl (), Sum.inl () => M (Sum.inl (r + 1)) (Sum.inl (c + 1))
    | Sum.inl (), Sum.inr y => M (Sum.inl (r + 1)) (Sum.inr y)
    | Sum.inr x, Sum.inl () => M (Sum.inr x) (Sum.inl (c + 1))
    | Sum.inr x, Sum.inr y => M (Sum.inr x) (Sum.inr y)

private def swapFin2 {α : Type} (r : Fin 2) : Equiv.Perm (Fin 2 ⊕ α) :=
  Equiv.sumCongr (Equiv.addRight r) (Equiv.refl α)

private theorem sign_swapFin2 {α : Type} [Fintype α] [DecidableEq α] (r : Fin 2) :
    Equiv.Perm.sign (swapFin2 (α := α) r) = if r = 0 then 1 else -1 := by
  fin_cases r
  · have : swapFin2 (α := α) 0 = 1 := by ext x; rcases x with i | a <;> simp [swapFin2]
    change Equiv.Perm.sign (swapFin2 (α := α) 0) = if (0 : Fin 2) = 0 then 1 else -1
    simp [this]
  · have hswap : swapFin2 (α := α) 1 = Equiv.swap (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2)) := by
      ext x
      rcases x with i | a
      · fin_cases i <;> simp [swapFin2, Equiv.swap_apply_def]
      · simp [swapFin2, Equiv.swap_apply_def]
    change Equiv.Perm.sign (swapFin2 (α := α) 1) = if (1 : Fin 2) = 0 then 1 else -1
    rw [hswap, Equiv.Perm.sign_swap (fun h => (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj h))]
    simp

private def fin2SumEquiv (α : Type) : (Unit ⊕ (Unit ⊕ α)) ≃ (Fin 2 ⊕ α) where
  toFun
    | Sum.inl () => Sum.inl 0
    | Sum.inr (Sum.inl ()) => Sum.inl 1
    | Sum.inr (Sum.inr x) => Sum.inr x
  invFun
    | Sum.inl 0 => Sum.inl ()
    | Sum.inl 1 => Sum.inr (Sum.inl ())
    | Sum.inr x => Sum.inr (Sum.inr x)
  left_inv := by rintro (⟨⟩ | ⟨⟨⟩ | x⟩) <;> rfl
  right_inv := by
    rintro (i | x)
    · fin_cases i <;> rfl
    · rfl

private theorem adjugate_fin2_eq_delRC {α R : Type} [Fintype α] [DecidableEq α] [CommRing R]
    (M : Matrix (Fin 2 ⊕ α) (Fin 2 ⊕ α) R) (r c : Fin 2) :
    M.adjugate (Sum.inl c) (Sum.inl r) = (if r = c then (1 : R) else -1) * (delRC M r c).det := by
  rw [Matrix.adjugate_apply]
  -- Permute rows by swapFin2 r and cols by swapFin2 c so (inl r, inl c) moves to (inl 0, inl 0)!
  let N := M.updateRow (Sum.inl r) (Pi.single (Sum.inl c) 1)
  let N' := N.submatrix (swapFin2 r) (swapFin2 c)
  have hdet_perm : N'.det = ((Equiv.Perm.sign (swapFin2 (α := α) r) *
      Equiv.Perm.sign (swapFin2 (α := α) c) : ℤˣ) : R) * N.det := by
    have h1 : (N.submatrix (swapFin2 r) id).det = (Equiv.Perm.sign (swapFin2 (α := α) r) : R) * N.det :=
      Matrix.det_permute (swapFin2 r) N
    have h2 : N'.det = (Equiv.Perm.sign (swapFin2 (α := α) c) : R) * (N.submatrix (swapFin2 r) id).det := by
      have := Matrix.det_permute' (swapFin2 c) (N.submatrix (swapFin2 r) id)
      simpa [N', Matrix.submatrix_submatrix] using this
    rw [h2, h1, ← mul_assoc, Units.val_mul, Int.cast_mul, mul_comm (Equiv.Perm.sign (swapFin2 r) : R)]
  have hN'_eq : N'.reindex (fin2SumEquiv α).symm (fin2SumEquiv α).symm =
      Matrix.fromBlocks (1 : Matrix Unit Unit R) 0
        (Matrix.of fun i _ => match i with
          | Sum.inl () => M (Sum.inl (r + 1)) (Sum.inl c)
          | Sum.inr x => M (Sum.inr x) (Sum.inl c))
        (delRC M r c) := by
    ext i j
    rcases i with ⟨⟩ | (⟨⟩ | x) <;> rcases j with ⟨⟩ | (⟨⟩ | y) <;>
      simp [N', N, Matrix.reindex_apply, fin2SumEquiv, swapFin2, delRC, Matrix.fromBlocks,
            Matrix.updateRow_apply, Pi.single_apply]
    all_goals (fin_cases r <;> fin_cases c <;> simp)
  have hN'_det : N'.det = (delRC M r c).det := by
    rw [← Matrix.det_reindex_self (fin2SumEquiv α).symm N', hN'_eq, Matrix.det_fromBlocks_zero₁₂]
    simp
  rw [hN'_det] at hdet_perm
  have hsgn : ((Equiv.Perm.sign (swapFin2 (α := α) r) *
      Equiv.Perm.sign (swapFin2 (α := α) c) : ℤˣ) : R) = if r = c then 1 else -1 := by
    rw [sign_swapFin2, sign_swapFin2]
    fin_cases r <;> fin_cases c <;> simp
  rw [hsgn] at hdet_perm
  split_ifs at hdet_perm ⊢
  · simpa using hdet_perm.symm
  · have := congrArg (- ·) hdet_perm
    simpa using this.symm

private theorem desnanot_jacobi_of_det_ne_zero {α K : Type} [Fintype α] [DecidableEq α] [Field K]
    (M : Matrix (Fin 2 ⊕ α) (Fin 2 ⊕ α) K) (hdet : M.det ≠ 0) :
    M.det * (Matrix.toBlocks₂₂ M).det =
      (delRC M 0 0).det * (delRC M 1 1).det - (delRC M 1 0).det * (delRC M 0 1).det := by
  let P : Matrix (Fin 2 ⊕ α) (Fin 2 ⊕ α) K :=
    Matrix.fromBlocks (Matrix.toBlocks₁₁ M.adjugate) 0 (Matrix.toBlocks₂₁ M.adjugate) 1
  have hMP : M * P = Matrix.fromBlocks (M.det • (1 : Matrix (Fin 2) (Fin 2) K))
      (Matrix.toBlocks₁₂ M) 0 (Matrix.toBlocks₂₂ M) := by
    have hma := Matrix.mul_adjugate M
    ext i j
    rcases j with c | y
    · have hcol : (M * P) i (Sum.inl c) = (M * M.adjugate) i (Sum.inl c) := by
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, P, Matrix.fromBlocks_apply₁₁,
                   Matrix.fromBlocks_apply₂₁, Matrix.toBlocks₁₁, Matrix.toBlocks₂₁, Matrix.of_apply]
      rw [hcol, hma]
      rcases i with r | x
      · simp [Matrix.fromBlocks, Matrix.one_apply]
      · simp [Matrix.fromBlocks, Matrix.one_apply]
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, P, Matrix.fromBlocks_apply₁₂,
                 Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
                 zero_add, Matrix.one_apply, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
                 ↓reduceIte]
      rcases i with r | x <;> simp [Matrix.fromBlocks, Matrix.toBlocks₁₂, Matrix.toBlocks₂₂]
  have hdet_eq := congrArg Matrix.det hMP
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, mul_one, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet_eq
  have h22 : (Matrix.toBlocks₁₁ M.adjugate).det =
      (delRC M 0 0).det * (delRC M 1 1).det - (delRC M 1 0).det * (delRC M 0 1).det := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.toBlocks₁₁, Matrix.of_apply, adjugate_fin2_eq_delRC]
    simp
  rw [h22] at hdet_eq
  have hcancel : M.det * ((delRC M 0 0).det * (delRC M 1 1).det -
      (delRC M 1 0).det * (delRC M 0 1).det) = M.det * (M.det * (Matrix.toBlocks₂₂ M).det) := by
    rw [hdet_eq]; ring
  exact (mul_left_cancel₀ hdet hcancel).symm

private theorem desnanot_jacobi {α K : Type} [Fintype α] [DecidableEq α] [Field K]
    (M : Matrix (Fin 2 ⊕ α) (Fin 2 ⊕ α) K) :
    M.det * (Matrix.toBlocks₂₂ M).det =
      (delRC M 0 0).det * (delRC M 1 1).det - (delRC M 1 0).det * (delRC M 0 1).det := by
  -- Lift M to RatFunc K via M_t = C(M) + t * I (always invertible since det is monic in t!)
  let MtP : Matrix (Fin 2 ⊕ α) (Fin 2 ⊕ α) (Polynomial K) :=
    M.map Polynomial.C + (Polynomial.X : Polynomial K) • (1 : Matrix (Fin 2 ⊕ α) (Fin 2 ⊕ α) (Polynomial K))
  let ι : Polynomial K →+* RatFunc K := algebraMap (Polynomial K) (RatFunc K)
  let Mt : Matrix (Fin 2 ⊕ α) (Fin 2 ⊕ α) (RatFunc K) := MtP.map ι
  have hdet_ne : Mt.det ≠ 0 := by
    have hdet_poly : MtP.det ≠ 0 := by
      -- det(M + X*I) is a monic polynomial of degree n + 2, hence nonzero!
      have hchar : MtP = Matrix.scalar (Fin 2 ⊕ α) (Polynomial.X : Polynomial K) - (-M).map Polynomial.C := by
        apply Matrix.ext; intro i j
        simp [MtP, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]; ring
      rw [hchar]
      exact (Matrix.charpoly_monic (-M)).ne_zero
    change (ι.mapMatrix MtP).det ≠ 0
    rw [← RingHom.map_det ι MtP]
    intro h0
    exact hdet_poly (IsFractionRing.injective (Polynomial K) (RatFunc K) (by simpa [ι] using h0))
  have hdj := desnanot_jacobi_of_det_ne_zero Mt hdet_ne
  -- Pull back from RatFunc K to Polynomial K
  have hdjP : MtP.det * (Matrix.toBlocks₂₂ MtP).det =
      (delRC MtP 0 0).det * (delRC MtP 1 1).det - (delRC MtP 1 0).det * (delRC MtP 0 1).det := by
    apply IsFractionRing.injective (Polynomial K) (RatFunc K)
    change ι _ = ι _
    simp only [map_mul, map_sub, RingHom.map_det]
    have hB : ι.mapMatrix (Matrix.toBlocks₂₂ MtP) = Matrix.toBlocks₂₂ Mt := rfl
    have hD : ∀ r c, ι.mapMatrix (delRC MtP r c) = delRC Mt r c := fun r c => by
      apply Matrix.ext; intro i j; rcases i with _ | _ <;> rcases j with _ | _ <;> rfl
    have hM : ι.mapMatrix MtP = Mt := rfl
    rw [hM, hB, hD 0 0, hD 1 1, hD 1 0, hD 0 1]
    exact hdj
  -- Evaluate at t = 0
  have hev := congrArg (Polynomial.evalRingHom 0) hdjP
  simp only [map_mul, map_sub, RingHom.map_det] at hev
  have hM0 : (Polynomial.evalRingHom 0).mapMatrix MtP = M := by
    apply Matrix.ext; intro i j; simp [MtP, Matrix.one_apply]; split_ifs <;> simp
  have hB0 : (Polynomial.evalRingHom 0).mapMatrix (Matrix.toBlocks₂₂ MtP) = Matrix.toBlocks₂₂ M := by
    apply Matrix.ext; intro i j; simp [MtP, Matrix.toBlocks₂₂, Matrix.one_apply]; split_ifs <;> simp
  have hD0 : ∀ r c, (Polynomial.evalRingHom 0).mapMatrix (delRC MtP r c) = delRC M r c := fun r c => by
    apply Matrix.ext; intro i j
    rcases i with _ | _ <;> rcases j with _ | _ <;> (simp [MtP, delRC, Matrix.one_apply]; try (split_ifs <;> simp))
  rw [hM0, hB0, hD0 0 0, hD0 1 1, hD0 1 0, hD0 0 1] at hev
  exact hev

/-! =======================================================================
    KAZAKOV-TSUBOI DETERMINANT FORMULA & BOSONIC QQ-RELATIONS
    ======================================================================= -/

private noncomputable def shiftHalfP (hbar : ℂ) (s : ℤ) (p : Polynomial ℂ) : Polynomial ℂ :=
  shiftP ((s : ℂ) * (hbar / 2)) p

private theorem shiftHalfP_add (hbar : ℂ) (s₁ s₂ : ℤ) (p : Polynomial ℂ) :
    shiftHalfP hbar s₁ (shiftHalfP hbar s₂ p) = shiftHalfP hbar (s₁ + s₂) p := by
  simp only [shiftHalfP, shiftP_comp, Int.cast_add]; congr 1; ring

private theorem shiftHalfP_zero (hbar : ℂ) (p : Polynomial ℂ) :
    shiftHalfP hbar 0 p = p := by
  simp [shiftHalfP, shiftP_zero_shift]

-- Generalized KT matrix for ordered lists of indices (a_0..a_{k-1}) and (j_0..j_{l-1})
-- When k >= l (d = k - l): k x k matrix with d p-columns [d-1, d-3, ..., -(d-1)] and l r-columns [r^[s]]
private noncomputable def ktMatGe (hbar : ℂ)
    (p q : ℕ → Polynomial ℂ) (r : ℕ → ℕ → Polynomial ℂ)
    {k l : ℕ} (a : Fin k → ℕ) (j : Fin l → ℕ) (rshift : ℤ) (hkl : l ≤ k) :
    Matrix (Fin k) (Fin (k - l) ⊕ Fin l) (Polynomial ℂ) :=
  Matrix.of fun u col =>
    match col with
    | Sum.inl t => shiftHalfP hbar ((k - l : ℤ) - 1 - 2 * (t.val : ℤ)) (p (a u))
    | Sum.inr v => shiftHalfP hbar rshift (r (a u) (j v))

private noncomputable def ktMatLe (hbar : ℂ)
    (p q : ℕ → Polynomial ℂ) (r : ℕ → ℕ → Polynomial ℂ)
    {k l : ℕ} (a : Fin k → ℕ) (j : Fin l → ℕ) (rshift : ℤ) (hlk : k ≤ l) :
    Matrix (Fin (l - k) ⊕ Fin k) (Fin l) (Polynomial ℂ) :=
  Matrix.of fun row v =>
    match row with
    | Sum.inl t => shiftHalfP hbar ((l - k : ℤ) - 1 - 2 * (t.val : ℤ)) (q (j v))
    | Sum.inr u => shiftHalfP hbar rshift (r (a u) (j v))

private def finSumEquiv (a b : ℕ) : Fin a ⊕ Fin b ≃ Fin (a + b) :=
  finSumFinEquiv

private noncomputable def detKTGe (hbar : ℂ)
    (p q : ℕ → Polynomial ℂ) (r : ℕ → ℕ → Polynomial ℂ)
    {k l : ℕ} (a : Fin k → ℕ) (j : Fin l → ℕ) (rshift : ℤ) (hkl : l ≤ k) : Polynomial ℂ :=
  let e : (Fin (k - l) ⊕ Fin l) ≃ Fin k :=
    (finSumFinEquiv).trans (finCongr (Nat.sub_add_cancel hkl))
  ((ktMatGe hbar p q r a j rshift hkl).submatrix id e.symm).det

private noncomputable def detKTLe (hbar : ℂ)
    (p q : ℕ → Polynomial ℂ) (r : ℕ → ℕ → Polynomial ℂ)
    {k l : ℕ} (a : Fin k → ℕ) (j : Fin l → ℕ) (rshift : ℤ) (hlk : k ≤ l) : Polynomial ℂ :=
  let e : (Fin (l - k) ⊕ Fin k) ≃ Fin l :=
    (finSumFinEquiv).trans (finCongr (Nat.sub_add_cancel hlk))
  ((ktMatLe hbar p q r a j rshift hlk).submatrix e.symm id).det

-- Canonical Kazakov-Tsuboi determinant on Finsets I, K using canonical sorted embeddings
private noncomputable def detKT (hbar : ℂ)
    (p q : ℕ → Polynomial ℂ) (r : ℕ → ℕ → Polynomial ℂ)
    (I K : Finset ℕ) : Polynomial ℂ :=
  let a : Fin I.card → ℕ := fun u => (I.orderEmbOfFin rfl) u
  let j : Fin K.card → ℕ := fun v => (K.orderEmbOfFin rfl) v
  if hkl : K.card ≤ I.card then
    detKTGe hbar p q r a j ((I.card - K.card : ℕ) : ℤ) hkl
  else
    detKTLe hbar p q r a j ((K.card - I.card : ℕ) : ℤ) (le_of_not_ge hkl)

-- Shift invariance of r-columns modulo the p-columns when r^- - r^+ = p * q!
private theorem detKTGe_rshift_step (hbar : ℂ)
    (p q : ℕ → Polynomial ℂ) (r : ℕ → ℕ → Polynomial ℂ)
    (hr : ∀ x y, shiftHalfP hbar (-1) (r x y) - shiftHalfP hbar 1 (r x y) = p x * q y)
    {k l : ℕ} (a : Fin k → ℕ) (j : Fin l → ℕ) (hkl : l ≤ k)
    (t : Fin (k - l)) :
    let s : ℤ := (k - l : ℤ) - 1 - 2 * (t.val : ℤ)
    detKTGe hbar p q r a j (s + 1) hkl = detKTGe hbar p q r a j (s - 1) hkl := by
  intro s
  -- Changing each r-column v by adding q(j v)^[s] * (p-column t) preserves det!
  -- Prove by induction on m ≤ l (replacing columns v < m one by one)!
  let e : (Fin (k - l) ⊕ Fin l) ≃ Fin k :=
    (finSumFinEquiv).trans (finCongr (Nat.sub_add_cancel hkl))
  let M (m : ℕ) : Matrix (Fin k) (Fin k) (Polynomial ℂ) :=
    Matrix.of fun u c =>
      match e.symm c with
      | Sum.inl t' => shiftHalfP hbar ((k - l : ℤ) - 1 - 2 * (t'.val : ℤ)) (p (a u))
      | Sum.inr v => shiftHalfP hbar (if v.val < m then s - 1 else s + 1) (r (a u) (j v))
  have hstep : ∀ m : ℕ, m < l → (M (m + 1)).det = (M m).det := by
    intro m hm
    let vm : Fin l := ⟨m, hm⟩
    let c_target : Fin k := e (Sum.inr vm)
    let c_p : Fin k := e (Sum.inl t)
    have hne : c_target ≠ c_p := by
      intro heq; have := e.injective heq; exact Sum.inr_ne_inl this
    have hcol : M (m + 1) =
        (M m).updateCol c_target (fun u => M m u c_target + shiftHalfP hbar s (q (j vm)) * M m u c_p) := by
      apply Matrix.ext; intro u c
      by_cases hc : c = c_target
      · subst hc
        simp only [Matrix.updateCol_self, M, Matrix.of_apply, c_target, c_p, Equiv.symm_apply_apply,
                   vm, lt_self_iff_false, ↓reduceIte, Nat.lt_succ_self]
        have hrel := congrArg (shiftPRingHom ((s : ℂ) * (hbar / 2))) (hr (a u) (j ⟨m, hm⟩))
        simp only [map_sub, map_mul, shiftPRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hrel
        change shiftHalfP hbar s (shiftHalfP hbar (-1) (r (a u) (j ⟨m, hm⟩))) -
               shiftHalfP hbar s (shiftHalfP hbar 1 (r (a u) (j ⟨m, hm⟩))) =
               shiftHalfP hbar s (p (a u)) * shiftHalfP hbar s (q (j ⟨m, hm⟩)) at hrel
        rw [shiftHalfP_add, shiftHalfP_add] at hrel
        have hs1 : s + -1 = s - 1 := by ring
        rw [hs1] at hrel
        have hrel' : shiftHalfP hbar (s - 1) (r (a u) (j ⟨m, hm⟩)) =
            shiftHalfP hbar (s + 1) (r (a u) (j ⟨m, hm⟩)) +
            shiftHalfP hbar s (q (j ⟨m, hm⟩)) * shiftHalfP hbar s (p (a u)) := by
          linear_combination hrel
        exact hrel'
      · simp only [Matrix.updateCol_ne hc, M, Matrix.of_apply]
        cases hsc : e.symm c with
        | inl t' => rfl
        | inr v =>
          have hvm : v ≠ vm := fun h => hc (by rw [← Equiv.apply_symm_apply e c, hsc, h])
          have hv_ne : v.val ≠ m := fun h => hvm (Fin.ext h)
          have hiff : (v.val < m + 1) ↔ (v.val < m) := by omega
          simp [hiff]
    rw [hcol]
    -- det(updateCol c_target (col c_target + α • col c_p)) = det
    change ((M m).updateCol c_target
        ((fun u => M m u c_target) + (shiftHalfP hbar s (q (j vm)) • fun u => M m u c_p))).det = (M m).det
    rw [Matrix.det_updateCol_add, Matrix.updateCol_eq_self, Matrix.det_updateCol_smul]
    have hzero : ((M m).updateCol c_target (fun u => M m u c_p)).det = 0 :=
      Matrix.det_zero_of_column_eq hne.symm (fun u => by simp [Matrix.updateCol_apply, hne.symm])
    rw [hzero, mul_zero, add_zero]
  have hall : ∀ m : ℕ, m ≤ l → (M m).det = (M 0).det := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih => intro hml; rw [hstep m (by omega), ih (by omega)]
  have hM0 : M 0 = (ktMatGe hbar p q r a j (s + 1) hkl).submatrix id e.symm := by
    apply Matrix.ext; intro u c
    simp only [M, Matrix.submatrix_apply, id_eq, ktMatGe, Matrix.of_apply]
    cases e.symm c <;> simp
  have hMl : M l = (ktMatGe hbar p q r a j (s - 1) hkl).submatrix id e.symm := by
    apply Matrix.ext; intro u c
    simp only [M, Matrix.submatrix_apply, id_eq, ktMatGe, Matrix.of_apply]
    cases hsc : e.symm c with
    | inl t' => rfl
    | inr v => simp [v.isLt]
  have := hall l (le_refl l)
  rw [hM0, hMl] at this
  exact this.symm

-- Iterated shift invariance: rshift = d equals rshift = d - 2*m for any m ≤ d!
private theorem detKTGe_rshift_eq (hbar : ℂ)
    (p q : ℕ → Polynomial ℂ) (r : ℕ → ℕ → Polynomial ℂ)
    (hr : ∀ x y, shiftHalfP hbar (-1) (r x y) - shiftHalfP hbar 1 (r x y) = p x * q y)
    {k l : ℕ} (a : Fin k → ℕ) (j : Fin l → ℕ) (hkl : l ≤ k)
    (m : ℕ) (hm : m ≤ k - l) :
    detKTGe hbar p q r a j ((k - l : ℕ) : ℤ) hkl =
      detKTGe hbar p q r a j (((k - l : ℕ) : ℤ) - 2 * (m : ℤ)) hkl := by
  induction m with
  | zero => simp
  | succ m' ih =>
    rw [ih (by omega)]
    have hstep := detKTGe_rshift_step hbar p q r hr a j hkl ⟨m', by omega⟩
    dsimp only at hstep
    have hs1 : ((k - l : ℤ) - 1 - 2 * (m' : ℤ)) + 1 = ((k - l : ℕ) : ℤ) - 2 * (m' : ℤ) := by
      rw [Nat.cast_sub hkl]; ring
    have hs2 : ((k - l : ℤ) - 1 - 2 * (m' : ℤ)) - 1 = ((k - l : ℕ) : ℤ) - 2 * ((m' + 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hkl, Nat.cast_add, Nat.cast_one]; ring
    rw [hs1, hs2] at hstep
    exact hstep

-- Symmetric shift invariance for detKTLe (by transpose!)
private theorem detKTLe_eq_detKTGe_transpose (hbar : ℂ)
    (p q : ℕ → Polynomial ℂ) (r : ℕ → ℕ → Polynomial ℂ)
    {k l : ℕ} (a : Fin k → ℕ) (j : Fin l → ℕ) (rshift : ℤ) (hlk : k ≤ l) :
    detKTLe hbar p q r a j rshift hlk =
      detKTGe hbar q p (fun y x => r x y) j a rshift hlk := by
  unfold detKTLe detKTGe
  rw [← Matrix.det_transpose]
  congr 1
  apply Matrix.ext; intro u v
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, ktMatLe, ktMatGe, Matrix.of_apply]
  cases ((finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hlk))).symm v) <;> rfl

private theorem detKTLe_rshift_eq (hbar : ℂ)
    (p q : ℕ → Polynomial ℂ) (r : ℕ → ℕ → Polynomial ℂ)
    (hr : ∀ x y, shiftHalfP hbar (-1) (r x y) - shiftHalfP hbar 1 (r x y) = p x * q y)
    {k l : ℕ} (a : Fin k → ℕ) (j : Fin l → ℕ) (hlk : k ≤ l)
    (m : ℕ) (hm : m ≤ l - k) :
    detKTLe hbar p q r a j ((l - k : ℕ) : ℤ) hlk =
      detKTLe hbar p q r a j (((l - k : ℕ) : ℤ) - 2 * (m : ℤ)) hlk := by
  rw [detKTLe_eq_detKTGe_transpose, detKTLe_eq_detKTGe_transpose]
  exact detKTGe_rshift_eq hbar q p (fun y x => r x y)
    (fun y x => by rw [hr x y, mul_comm]) j a hlk m hm

-- Shifting a whole detKTGe / detKTLe shifts every entry!
private theorem shiftHalfP_detKTGe (hbar : ℂ)
    (p q : ℕ → Polynomial ℂ) (r : ℕ → ℕ → Polynomial ℂ)
    {k l : ℕ} (a : Fin k → ℕ) (j : Fin l → ℕ) (rshift s : ℤ) (hkl : l ≤ k) :
    shiftHalfP hbar s (detKTGe hbar p q r a j rshift hkl) =
      let e : (Fin (k - l) ⊕ Fin l) ≃ Fin k :=
        (finSumFinEquiv).trans (finCongr (Nat.sub_add_cancel hkl))
      (Matrix.of fun u c =>
        match e.symm c with
        | Sum.inl t => shiftHalfP hbar (s + ((k - l : ℤ) - 1 - 2 * (t.val : ℤ))) (p (a u))
        | Sum.inr v => shiftHalfP hbar (s + rshift) (r (a u) (j v))).det := by
  unfold detKTGe
  change shiftPRingHom ((s : ℂ) * (hbar / 2)) _ = _
  rw [RingHom.map_det]
  congr 1; apply Matrix.ext; intro u c
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq, ktMatGe, Matrix.of_apply]
  cases ((finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hkl))).symm c) with
  | inl t => exact shiftHalfP_add hbar s _ _
  | inr v => exact shiftHalfP_add hbar s _ _

private theorem shiftHalfP_detKTLe (hbar : ℂ)
    (p q : ℕ → Polynomial ℂ) (r : ℕ → ℕ → Polynomial ℂ)
    {k l : ℕ} (a : Fin k → ℕ) (j : Fin l → ℕ) (rshift s : ℤ) (hlk : k ≤ l) :
    shiftHalfP hbar s (detKTLe hbar p q r a j rshift hlk) =
      let e : (Fin (l - k) ⊕ Fin k) ≃ Fin l :=
        (finSumFinEquiv).trans (finCongr (Nat.sub_add_cancel hlk))
      (Matrix.of fun c v =>
        match e.symm c with
        | Sum.inl t => shiftHalfP hbar (s + ((l - k : ℤ) - 1 - 2 * (t.val : ℤ))) (q (j v))
        | Sum.inr u => shiftHalfP hbar (s + rshift) (r (a u) (j v))).det := by
  unfold detKTLe
  change shiftPRingHom ((s : ℂ) * (hbar / 2)) _ = _
  rw [RingHom.map_det]
  congr 1; apply Matrix.ext; intro c v
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq, ktMatLe, Matrix.of_apply]
  cases ((finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hlk))).symm c) with
  | inl t => exact shiftHalfP_add hbar s _ _
  | inr u => exact shiftHalfP_add hbar s _ _

-- Helper: permuting rows of any matrix only multiplies det by a unit (±1)
private theorem det_reindex_pm {α β R : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [CommRing R] (e₁ e₂ : α ≃ β) (M : Matrix α α R) :
    ∃ ε : ℤˣ, (M.submatrix e₁.symm e₂.symm).det = (ε : R) * M.det := by
  let σ : Equiv.Perm α := e₂.trans e₁.symm
  have hsub : M.submatrix e₁.symm e₂.symm = (M.submatrix σ id).submatrix e₂.symm e₂.symm := by
    apply Matrix.ext; intro i j; simp [σ, Matrix.submatrix_apply]
  rw [hsub, Matrix.det_submatrix_equiv_self e₂.symm, Matrix.det_permute σ M]
  exact ⟨Equiv.Perm.sign σ, rfl⟩

private theorem det_submatrix_perm_eq {α β R : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [CommRing R] (A : Matrix β β R) (eR eC : α ≃ β) :
    (A.submatrix eR eC).det = (Equiv.Perm.sign (eR.trans eC.symm) : R) * A.det := by
  have h : A.submatrix eR eC = (A.submatrix eC eC).submatrix (eR.trans eC.symm) id := by
    apply Matrix.ext; intro i j; simp [Matrix.submatrix_apply]
  rw [h, Matrix.det_permute (eR.trans eC.symm), Matrix.det_submatrix_equiv_self eC]

-- Helper: lift a Matrix over Polynomial ℂ to RatFunc ℂ and apply desnanot_jacobi!
private theorem desnanot_jacobi_poly {α : Type} [Fintype α] [DecidableEq α]
    (M : Matrix (Fin 2 ⊕ α) (Fin 2 ⊕ α) (Polynomial ℂ)) :
    M.det * (Matrix.toBlocks₂₂ M).det =
      (delRC M 0 0).det * (delRC M 1 1).det - (delRC M 1 0).det * (delRC M 0 1).det := by
  let ι : Polynomial ℂ →+* RatFunc ℂ := algebraMap (Polynomial ℂ) (RatFunc ℂ)
  apply IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
  change ι _ = ι _
  simp only [map_mul, map_sub, RingHom.map_det]
  have hM : ι.mapMatrix M = M.map ι := rfl
  have hB : ι.mapMatrix (Matrix.toBlocks₂₂ M) = Matrix.toBlocks₂₂ (M.map ι) := rfl
  have hD : ∀ r c, ι.mapMatrix (delRC M r c) = delRC (M.map ι) r c := fun r c => by
    apply Matrix.ext; intro i j; rcases i with _ | _ <;> rcases j with _ | _ <;> rfl
  rw [hM, hB, hD 0 0, hD 1 1, hD 1 0, hD 0 1]
  exact desnanot_jacobi (M.map ι)

-- Helper: build row equivalence Fin 2 ⊕ Fin (k - 2) ≃ Fin k placing a, b at 0, 1!
private theorem exists_fin2_split {I : Finset ℕ} {a b : ℕ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) :
    let Ia := I.erase a
    let Ib := I.erase b
    let Iab := Ia.erase b
    ∃ (eI : (Fin 2 ⊕ Fin Iab.card) ≃ Fin I.card)
      (eIa : (Unit ⊕ Fin Iab.card) ≃ Fin Ia.card)
      (eIb : (Unit ⊕ Fin Iab.card) ≃ Fin Ib.card),
      (I.orderEmbOfFin rfl (eI (Sum.inl 0)) = a) ∧
      (I.orderEmbOfFin rfl (eI (Sum.inl 1)) = b) ∧
      (∀ x : Fin Iab.card, I.orderEmbOfFin rfl (eI (Sum.inr x)) = Iab.orderEmbOfFin rfl x) ∧
      (Ia.orderEmbOfFin rfl (eIa (Sum.inl ())) = b) ∧
      (∀ x : Fin Iab.card, Ia.orderEmbOfFin rfl (eIa (Sum.inr x)) = Iab.orderEmbOfFin rfl x) ∧
      (Ib.orderEmbOfFin rfl (eIb (Sum.inl ())) = a) ∧
      (∀ x : Fin Iab.card, Ib.orderEmbOfFin rfl (eIb (Sum.inr x)) = Iab.orderEmbOfFin rfl x) := by
  intro Ia Ib Iab
  have hb_Ia : b ∈ Ia := Finset.mem_erase.2 ⟨hab.symm, hb⟩
  have ha_Ib : a ∈ Ib := Finset.mem_erase.2 ⟨hab, ha⟩
  have hIab_sub_Ia : Iab ⊆ Ia := Finset.erase_subset b Ia
  have hIab_sub_Ib : Iab ⊆ Ib := by
    intro x hx; rw [Finset.mem_erase] at hx ⊢
    exact ⟨hx.1, (Finset.mem_erase.1 hx.2).2⟩
  have hIab_sub_I : Iab ⊆ I := hIab_sub_Ia.trans (Finset.erase_subset a I)
  -- Helper: given S and T ⊆ S, orderEmb gives map Fin T.card → Fin S.card
  let toIdx (S : Finset ℕ) (x : ℕ) (hx : x ∈ S) : Fin S.card :=
    (S.orderIsoOfFin rfl).symm ⟨x, hx⟩
  have toIdx_spec : ∀ (S : Finset ℕ) (x : ℕ) (hx : x ∈ S),
      S.orderEmbOfFin rfl (toIdx S x hx) = x := by
    intro S x hx
    change ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨x, hx⟩)).1 = x
    simp
  let fI : Fin 2 ⊕ Fin Iab.card → Fin I.card
    | Sum.inl 0 => toIdx I a ha
    | Sum.inl 1 => toIdx I b hb
    | Sum.inr x => toIdx I (Iab.orderEmbOfFin rfl x) (hIab_sub_I (Iab.orderEmbOfFin_mem rfl x))
  let fIa : Unit ⊕ Fin Iab.card → Fin Ia.card
    | Sum.inl () => toIdx Ia b hb_Ia
    | Sum.inr x => toIdx Ia (Iab.orderEmbOfFin rfl x) (hIab_sub_Ia (Iab.orderEmbOfFin_mem rfl x))
  let fIb : Unit ⊕ Fin Iab.card → Fin Ib.card
    | Sum.inl () => toIdx Ib a ha_Ib
    | Sum.inr x => toIdx Ib (Iab.orderEmbOfFin rfl x) (hIab_sub_Ib (Iab.orderEmbOfFin_mem rfl x))
  have hfI_val : ∀ u, I.orderEmbOfFin rfl (fI u) =
      match u with | Sum.inl 0 => a | Sum.inl 1 => b | Sum.inr x => Iab.orderEmbOfFin rfl x := by
    rintro (i | x)
    · fin_cases i <;> exact toIdx_spec I _ _
    · exact toIdx_spec I _ _
  have hfIa_val : ∀ u, Ia.orderEmbOfFin rfl (fIa u) =
      match u with | Sum.inl () => b | Sum.inr x => Iab.orderEmbOfFin rfl x := by
    rintro (⟨⟩ | x) <;> exact toIdx_spec Ia _ _
  have hfIb_val : ∀ u, Ib.orderEmbOfFin rfl (fIb u) =
      match u with | Sum.inl () => a | Sum.inr x => Iab.orderEmbOfFin rfl x := by
    rintro (⟨⟩ | x) <;> exact toIdx_spec Ib _ _
  have ha_nIab : a ∉ Iab := fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 h).2).1 rfl
  have hb_nIab : b ∉ Iab := fun h => (Finset.mem_erase.1 h).1 rfl
  have hfI_inj : Function.Injective fI := by
    intro u v heq
    have hval := congrArg (I.orderEmbOfFin rfl) heq
    rw [hfI_val u, hfI_val v] at hval
    rcases u with iu | xu <;> rcases v with iv | xv
    · fin_cases iu <;> fin_cases iv <;> simp_all
    · fin_cases iu
      · dsimp only at hval
        have hm := Iab.orderEmbOfFin_mem rfl xv; rw [← hval] at hm; exact absurd hm ha_nIab
      · dsimp only at hval
        have hm := Iab.orderEmbOfFin_mem rfl xv; rw [← hval] at hm; exact absurd hm hb_nIab
    · fin_cases iv
      · dsimp only at hval
        have hm := Iab.orderEmbOfFin_mem rfl xu; rw [hval] at hm; exact absurd hm ha_nIab
      · dsimp only at hval
        have hm := Iab.orderEmbOfFin_mem rfl xu; rw [hval] at hm; exact absurd hm hb_nIab
    · exact congrArg Sum.inr ((Iab.orderEmbOfFin rfl).injective hval)
  have hfIa_inj : Function.Injective fIa := by
    intro u v heq
    have hval := congrArg (Ia.orderEmbOfFin rfl) heq
    rw [hfIa_val u, hfIa_val v] at hval
    rcases u with ⟨⟩ | xu <;> rcases v with ⟨⟩ | xv
    · rfl
    · dsimp only at hval
      have hm := Iab.orderEmbOfFin_mem rfl xv; rw [← hval] at hm; exact absurd hm hb_nIab
    · dsimp only at hval
      have hm := Iab.orderEmbOfFin_mem rfl xu; rw [hval] at hm; exact absurd hm hb_nIab
    · exact congrArg Sum.inr ((Iab.orderEmbOfFin rfl).injective hval)
  have hfIb_inj : Function.Injective fIb := by
    intro u v heq
    have hval := congrArg (Ib.orderEmbOfFin rfl) heq
    rw [hfIb_val u, hfIb_val v] at hval
    rcases u with ⟨⟩ | xu <;> rcases v with ⟨⟩ | xv
    · rfl
    · dsimp only at hval
      have hm := Iab.orderEmbOfFin_mem rfl xv; rw [← hval] at hm; exact absurd hm ha_nIab
    · dsimp only at hval
      have hm := Iab.orderEmbOfFin_mem rfl xu; rw [hval] at hm; exact absurd hm ha_nIab
    · exact congrArg Sum.inr ((Iab.orderEmbOfFin rfl).injective hval)
  have hcardIa : Ia.card + 1 = I.card := by
    have := Finset.card_erase_add_one ha; exact this
  have hcardIab : Iab.card + 1 = Ia.card := Finset.card_erase_add_one hb_Ia
  have hcardIb : Ib.card + 1 = I.card := Finset.card_erase_add_one hb
  have hbijI : Function.Bijective fI :=
    (Fintype.bijective_iff_injective_and_card fI).2 ⟨hfI_inj, by simp; omega⟩
  have hbijIa : Function.Bijective fIa :=
    (Fintype.bijective_iff_injective_and_card fIa).2 ⟨hfIa_inj, by simp; omega⟩
  have hbijIb : Function.Bijective fIb :=
    (Fintype.bijective_iff_injective_and_card fIb).2 ⟨hfIb_inj, by simp; omega⟩
  exact ⟨Equiv.ofBijective fI hbijI, Equiv.ofBijective fIa hbijIa, Equiv.ofBijective fIb hbijIb,
         hfI_val (Sum.inl 0), hfI_val (Sum.inl 1), fun x => hfI_val (Sum.inr x),
         hfIa_val (Sum.inl ()), fun x => hfIa_val (Sum.inr x),
         hfIb_val (Sum.inl ()), fun x => hfIb_val (Sum.inr x)⟩

-- Core Bosonic QQ-relation for detKT on I, Case 1: |I| ≥ |K| + 2
private theorem detKT_bosonic_I_case1 (hbar : ℂ)
    (p q : ℕ → Polynomial ℂ) (r : ℕ → ℕ → Polynomial ℂ)
    (hr : ∀ x y, shiftHalfP hbar (-1) (r x y) - shiftHalfP hbar 1 (r x y) = p x * q y)
    (I K : Finset ℕ) (hcase1 : K.card + 2 ≤ I.card) {a b : ℕ}
    (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) :
    ∃ ε : ℤˣ,
      detKT hbar p q r ((I.erase a).erase b) K * detKT hbar p q r I K =
        (ε : Polynomial ℂ) *
          (shiftHalfP hbar 1 (detKT hbar p q r (I.erase a) K) *
           shiftHalfP hbar (-1) (detKT hbar p q r (I.erase b) K) -
           shiftHalfP hbar (-1) (detKT hbar p q r (I.erase a) K) *
           shiftHalfP hbar 1 (detKT hbar p q r (I.erase b) K)) := by
  set Ia := I.erase a
  set Ib := I.erase b
  set Iab := Ia.erase b
  have hb_Ia : b ∈ Ia := Finset.mem_erase.2 ⟨hab.symm, hb⟩
  have hcardIa : Ia.card + 1 = I.card := Finset.card_erase_add_one ha
  have hcardIb : Ib.card + 1 = I.card := Finset.card_erase_add_one hb
  have hcardIab : Iab.card + 1 = Ia.card := Finset.card_erase_add_one hb_Ia
  rcases exists_fin2_split ha hb hab with
    ⟨eI, eIa, eIb, heI0, heI1, heIr, heIa0, heIar, heIb0, heIbr⟩
  let aI : Fin I.card → ℕ := fun u => I.orderEmbOfFin rfl u
  let aIa : Fin Ia.card → ℕ := fun u => Ia.orderEmbOfFin rfl u
  let aIb : Fin Ib.card → ℕ := fun u => Ib.orderEmbOfFin rfl u
  let aIab : Fin Iab.card → ℕ := fun u => Iab.orderEmbOfFin rfl u
  let jK : Fin K.card → ℕ := fun v => K.orderEmbOfFin rfl v
  set d := I.card - K.card with hd_def
  have hd2 : 2 ≤ d := by omega
  have hKI : K.card ≤ I.card := by omega
  have hKIa : K.card ≤ Ia.card := by omega
  have hKIb : K.card ≤ Ib.card := by omega
  have hKIab : K.card ≤ Iab.card := by omega
  let eCol : (Fin 2 ⊕ (Fin (d - 2) ⊕ Fin K.card)) ≃ (Fin d ⊕ Fin K.card) :=
    { toFun := fun
        | Sum.inl 0 => Sum.inl ⟨0, by omega⟩
        | Sum.inl 1 => Sum.inl ⟨d - 1, by omega⟩
        | Sum.inr (Sum.inl t) => Sum.inl ⟨t.val + 1, by omega⟩
        | Sum.inr (Sum.inr v) => Sum.inr v
      invFun := fun
        | Sum.inl u =>
          if h0 : u.val = 0 then Sum.inl 0
          else if hlast : u.val = d - 1 then Sum.inl 1
          else Sum.inr (Sum.inl ⟨u.val - 1, by omega⟩)
        | Sum.inr v => Sum.inr (Sum.inr v)
      left_inv := by
        rintro (i | (t | v))
        · fin_cases i
          · simp
          · simp [show d - 1 ≠ 0 by omega]
        · simp [show t.val + 1 ≠ 0 by omega, show t.val + 1 ≠ d - 1 by omega]
        · rfl
      right_inv := by
        rintro (u | v)
        · by_cases h0 : u.val = 0
          · simp only [h0, ↓reduceDIte]; congr 1; apply Fin.ext; exact h0.symm
          · by_cases hlast : u.val = d - 1
            · simp only [h0, hlast, show d - 1 ≠ 0 by omega, ↓reduceDIte]; congr 1; apply Fin.ext; exact hlast.symm
            · simp only [h0, hlast, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
        · rfl }
  let eFin : (Fin d ⊕ Fin K.card) ≃ Fin I.card :=
    finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hKI))
  let eC : (Fin 2 ⊕ (Fin (d - 2) ⊕ Fin K.card)) ≃ Fin I.card := eCol.trans eFin
  let eR2 : (Fin (d - 2) ⊕ Fin K.card) ≃ Fin Iab.card :=
    finSumFinEquiv.trans (finCongr (by omega : d - 2 + K.card = Iab.card))
  let eRow : (Fin 2 ⊕ (Fin (d - 2) ⊕ Fin K.card)) ≃ Fin I.card :=
    (Equiv.sumCongr (Equiv.refl (Fin 2)) eR2).trans eI
  let M : Matrix (Fin 2 ⊕ (Fin (d - 2) ⊕ Fin K.card)) (Fin 2 ⊕ (Fin (d - 2) ⊕ Fin K.card)) (Polynomial ℂ) :=
    Matrix.of fun row col =>
      let ai := aI (eRow row)
      match col with
      | Sum.inl 0 => shiftHalfP hbar ((d : ℤ) - 1) (p ai)
      | Sum.inl 1 => shiftHalfP hbar (-((d : ℤ) - 1)) (p ai)
      | Sum.inr (Sum.inl t) => shiftHalfP hbar ((d : ℤ) - 3 - 2 * (t.val : ℤ)) (p ai)
      | Sum.inr (Sum.inr v) => shiftHalfP hbar ((d : ℤ) - 2) (r ai (jK v))
  have hM_eq : detKT hbar p q r I K =
      ((ktMatGe hbar p q r aI jK ((d : ℤ) - 2) hKI).submatrix id eFin.symm).det := by
    simp only [detKT, hKI, ↓reduceDIte]
    have := detKTGe_rshift_eq hbar p q r hr aI jK hKI 1 (by omega)
    simpa [d, detKTGe, eFin] using this
  have hM_sub : M = ((ktMatGe hbar p q r aI jK ((d : ℤ) - 2) hKI).submatrix id eFin.symm).submatrix eRow eC := by
    apply Matrix.ext; intro row col
    simp only [M, Matrix.submatrix_apply, id_eq, eC, Equiv.trans_apply, Equiv.symm_apply_apply,
               ktMatGe, Matrix.of_apply]
    rcases col with i | (t | v)
    · fin_cases i
      · simp [eCol, d, Nat.cast_sub hKI]
      · simp only [eCol, Equiv.coe_fn_mk, Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
        congr 1; rw [Nat.cast_sub hKI]; ring
    · simp only [eCol, Equiv.coe_fn_mk, Nat.cast_add, Nat.cast_one]
      congr 1; rw [Nat.cast_sub hKI]; ring
    · simp [eCol]
  rcases det_reindex_pm eRow.symm eC.symm ((ktMatGe hbar p q r aI jK ((d : ℤ) - 2) hKI).submatrix id eFin.symm) with ⟨εM, hεM⟩
  have hdetM : M.det = (εM : Polynomial ℂ) * detKT hbar p q r I K := by
    rw [hM_eq, hM_sub]; simpa using hεM
  have hIab_eq : (Matrix.toBlocks₂₂ M).det = detKT hbar p q r Iab K := by
    simp only [detKT, hKIab, ↓reduceDIte, detKTGe]
    let eSub : (Fin (Iab.card - K.card) ⊕ Fin K.card) ≃ (Fin (d - 2) ⊕ Fin K.card) :=
      Equiv.sumCongr (finCongr (by omega)) (Equiv.refl _)
    rw [← Matrix.det_reindex_self eR2 (Matrix.toBlocks₂₂ M)]
    congr 1; apply Matrix.ext; intro u v
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, id_eq, Matrix.toBlocks₂₂, M, ktMatGe,
               Matrix.of_apply, eRow, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
               Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    have hau : aI (eI (Sum.inr u)) = aIab u := heIr u
    rw [hau]
    have h1 : (eR2.symm v : Fin (d - 2) ⊕ Fin K.card) =
        eSub ((finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hKIab))).symm v) := by
      apply eR2.injective
      rw [Equiv.apply_symm_apply]
      cases h2 : (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hKIab))).symm v with
      | inl t =>
        have hw := congrArg (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hKIab))) h2
        rw [Equiv.apply_symm_apply] at hw
        rw [hw]; ext; simp [eR2, eSub, finSumFinEquiv]
      | inr c =>
        have hw := congrArg (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hKIab))) h2
        rw [Equiv.apply_symm_apply] at hw
        rw [hw]; ext; simp [eR2, eSub, finSumFinEquiv]; omega
    rw [h1]
    cases (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hKIab))).symm v with
    | inl t =>
      simp only [eSub, Equiv.sumCongr_apply, Sum.map_inl, finCongr_apply, Fin.val_cast, aIab, jK]
      exact congrArg (fun z => shiftHalfP hbar z _) (by omega)
    | inr c =>
      simp only [eSub, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply, aIab, jK]
      exact congrArg (fun z => shiftHalfP hbar z _) (by omega)
  let eColP : (Unit ⊕ (Fin (d - 2) ⊕ Fin K.card)) ≃ (Fin (d - 1) ⊕ Fin K.card) :=
    { toFun := fun
        | Sum.inl () => Sum.inl ⟨0, by omega⟩
        | Sum.inr (Sum.inl t) => Sum.inl ⟨t.val + 1, by omega⟩
        | Sum.inr (Sum.inr v) => Sum.inr v
      invFun := fun
        | Sum.inl u => if h0 : u.val = 0 then Sum.inl () else Sum.inr (Sum.inl ⟨u.val - 1, by omega⟩)
        | Sum.inr v => Sum.inr (Sum.inr v)
      left_inv := by
        rintro (⟨⟩ | (t | v))
        · simp
        · simp [show t.val + 1 ≠ 0 by omega]
        · rfl
      right_inv := by
        rintro (u | v)
        · by_cases h0 : u.val = 0
          · simp [h0, Fin.ext_iff]
          · simp [h0, Fin.ext_iff]; omega
        · rfl }
  let eColM : (Unit ⊕ (Fin (d - 2) ⊕ Fin K.card)) ≃ (Fin (d - 1) ⊕ Fin K.card) :=
    { toFun := fun
        | Sum.inl () => Sum.inl ⟨d - 2, by omega⟩
        | Sum.inr (Sum.inl t) => Sum.inl ⟨t.val, by omega⟩
        | Sum.inr (Sum.inr v) => Sum.inr v
      invFun := fun
        | Sum.inl u => if hlast : u.val = d - 2 then Sum.inl () else Sum.inr (Sum.inl ⟨u.val, by omega⟩)
        | Sum.inr v => Sum.inr (Sum.inr v)
      left_inv := by
        rintro (⟨⟩ | (t | v))
        · simp
        · simp [show t.val ≠ d - 2 by omega]
        · rfl
      right_inv := by
        rintro (u | v)
        · by_cases hlast : u.val = d - 2
          · simp [hlast, Fin.ext_iff]
          · simp [hlast, Fin.ext_iff]
        · rfl }
  have hminor : ∀ (S : Finset ℕ) (hKS : K.card ≤ S.card) (hcardS : S.card + 1 = I.card)
      (eS : (Unit ⊕ Fin Iab.card) ≃ Fin S.card) (rIdx : Fin 2)
      (h0 : aI (eI (Sum.inl (rIdx + 1))) = S.orderEmbOfFin rfl (eS (Sum.inl ())))
      (hr' : ∀ x, aI (eI (Sum.inr x)) = S.orderEmbOfFin rfl (eS (Sum.inr x))),
      let eRowS : (Unit ⊕ (Fin (d - 2) ⊕ Fin K.card)) ≃ Fin S.card :=
        (Equiv.sumCongr (Equiv.refl Unit) eR2).trans eS
      let eFinS : (Fin (d - 1) ⊕ Fin K.card) ≃ Fin S.card :=
        finSumFinEquiv.trans (finCongr (by omega : d - 1 + K.card = S.card))
      let σP : Equiv.Perm (Unit ⊕ (Fin (d - 2) ⊕ Fin K.card)) := eRowS.trans (eColP.trans eFinS).symm
      let σM : Equiv.Perm (Unit ⊕ (Fin (d - 2) ⊕ Fin K.card)) := eRowS.trans (eColM.trans eFinS).symm
      (delRC M rIdx 1).det = (Equiv.Perm.sign σP : Polynomial ℂ) * shiftHalfP hbar 1 (detKT hbar p q r S K) ∧
      (delRC M rIdx 0).det = (Equiv.Perm.sign σM : Polynomial ℂ) * shiftHalfP hbar (-1) (detKT hbar p q r S K) := by
    intro S hKS hcardS eS rIdx h0 hr' eRowS eFinS σP σM
    have hS_a : ∀ i : Unit ⊕ (Fin (d - 2) ⊕ Fin K.card),
        aI (eRow (match i with | Sum.inl () => Sum.inl (rIdx + 1) | Sum.inr x => Sum.inr x)) =
        S.orderEmbOfFin rfl (eRowS i) := by
      rintro (⟨⟩ | x)
      · exact h0
      · exact hr' (eR2 x)
    constructor
    · have hS_eq : detKT hbar p q r S K = detKTGe hbar p q r (S.orderEmbOfFin rfl) jK (((S.card - K.card : ℕ) : ℤ) - 2) hKS := by
        simp only [detKT, hKS, ↓reduceDIte]
        have := detKTGe_rshift_eq hbar p q r hr (S.orderEmbOfFin rfl) jK hKS 1 (by omega)
        simpa using this
      rw [hS_eq, shiftHalfP_detKTGe]
      dsimp only
      set A := Matrix.of fun (u c : Fin S.card) =>
        match (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hKS))).symm c with
        | Sum.inl t => shiftHalfP hbar (1 + ((S.card - K.card : ℤ) - 1 - 2 * (t.val : ℤ))) (p (S.orderEmbOfFin rfl u))
        | Sum.inr v => shiftHalfP hbar (1 + (((S.card - K.card : ℕ) : ℤ) - 2)) (r (S.orderEmbOfFin rfl u) (jK v))
      have hdel : delRC M rIdx 1 = A.submatrix eRowS (eColP.trans eFinS) := by
        apply Matrix.ext; intro i j
        simp only [delRC, M, A, Matrix.submatrix_apply, Matrix.of_apply, Equiv.trans_apply]
        have hai := hS_a i
        have h11 : (1 : Fin 2) + 1 = 0 := rfl
        have hsub_col : ∀ w : Unit ⊕ (Fin (d - 2) ⊕ Fin K.card),
            (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hKS))).symm (eFinS (eColP w)) =
            (Equiv.sumCongr (finCongr (by omega : d - 1 = S.card - K.card)) (Equiv.refl _)) (eColP w) := by
          intro w
          apply (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hKS))).injective
          rw [Equiv.apply_symm_apply]
          cases eColP w with
          | inl t => ext; simp [eFinS, finSumFinEquiv]
          | inr v => ext; simp [eFinS, finSumFinEquiv]; omega
        rw [hsub_col j]
        rcases i with ⟨⟩ | x <;> rcases j with ⟨⟩ | (t | v) <;>
          simp only [h11, eColP, Equiv.coe_fn_mk, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
                     finCongr_apply, Fin.val_cast, Equiv.refl_apply]
        · rw [← hai]; exact congrArg (fun z => shiftHalfP hbar z _) (by omega)
        · rw [← hai]; exact congrArg (fun z => shiftHalfP hbar z _) (by omega)
        · rw [← hai]; exact congrArg (fun z => shiftHalfP hbar z _) (by omega)
        · rw [← hai]; exact congrArg (fun z => shiftHalfP hbar z _) (by omega)
        · rw [← hai]; exact congrArg (fun z => shiftHalfP hbar z _) (by omega)
        · rw [← hai]; exact congrArg (fun z => shiftHalfP hbar z _) (by omega)
      rw [hdel, det_submatrix_perm_eq]
      congr 1; congr 1
      apply Matrix.ext; intro u c
      simp only [A, Matrix.of_apply]
      cases (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hKS))).symm c <;> rfl
    · simp only [detKT, hKS, ↓reduceDIte]
      rw [shiftHalfP_detKTGe]
      dsimp only
      set A := Matrix.of fun (u c : Fin S.card) =>
        match (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hKS))).symm c with
        | Sum.inl t => shiftHalfP hbar (-1 + ((S.card - K.card : ℤ) - 1 - 2 * (t.val : ℤ))) (p (S.orderEmbOfFin rfl u))
        | Sum.inr v => shiftHalfP hbar (-1 + ((S.card - K.card : ℕ) : ℤ)) (r (S.orderEmbOfFin rfl u) (jK v))
      have hdel : delRC M rIdx 0 = A.submatrix eRowS (eColM.trans eFinS) := by
        apply Matrix.ext; intro i j
        simp only [delRC, M, A, Matrix.submatrix_apply, Matrix.of_apply, Equiv.trans_apply]
        have hai := hS_a i
        have h01 : (0 : Fin 2) + 1 = 1 := rfl
        have hsub_col : ∀ w : Unit ⊕ (Fin (d - 2) ⊕ Fin K.card),
            (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hKS))).symm (eFinS (eColM w)) =
            (Equiv.sumCongr (finCongr (by omega : d - 1 = S.card - K.card)) (Equiv.refl _)) (eColM w) := by
          intro w
          apply (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hKS))).injective
          rw [Equiv.apply_symm_apply]
          cases eColM w with
          | inl t => ext; simp [eFinS, finSumFinEquiv]
          | inr v => ext; simp [eFinS, finSumFinEquiv]; omega
        rw [hsub_col j]
        rcases i with ⟨⟩ | x <;> rcases j with ⟨⟩ | (t | v) <;>
          simp only [h01, eColM, Equiv.coe_fn_mk, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
                     finCongr_apply, Fin.val_cast, Equiv.refl_apply]
        · rw [← hai]; exact congrArg (fun z => shiftHalfP hbar z _) (by omega)
        · rw [← hai]; exact congrArg (fun z => shiftHalfP hbar z _) (by omega)
        · rw [← hai]; exact congrArg (fun z => shiftHalfP hbar z _) (by omega)
        · rw [← hai]; exact congrArg (fun z => shiftHalfP hbar z _) (by omega)
        · rw [← hai]; exact congrArg (fun z => shiftHalfP hbar z _) (by omega)
        · rw [← hai]; exact congrArg (fun z => shiftHalfP hbar z _) (by omega)
      rw [hdel, det_submatrix_perm_eq]
      congr 1; congr 1
      apply Matrix.ext; intro u c
      simp only [A, Matrix.of_apply]
      cases (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hKS))).symm c <;> rfl
  have hmA := hminor Ia hKIa hcardIa eIa 0 (by simpa [aI, heI1] using heIa0.symm)
    (fun x => by simpa [aI, heIr x] using (heIar x).symm)
  have hmB := hminor Ib hKIb hcardIb eIb 1 (by simpa [aI, heI0] using heIb0.symm)
    (fun x => by simpa [aI, heIr x] using (heIbr x).symm)
  let eFinIa : (Fin (d - 1) ⊕ Fin K.card) ≃ Fin Ia.card :=
    finSumFinEquiv.trans (finCongr (by omega : d - 1 + K.card = Ia.card))
  let eFinIb : (Fin (d - 1) ⊕ Fin K.card) ≃ Fin Ib.card :=
    finSumFinEquiv.trans (finCongr (by omega : d - 1 + K.card = Ib.card))
  let eRowIa := (Equiv.sumCongr (Equiv.refl Unit) eR2).trans eIa
  let eRowIb := (Equiv.sumCongr (Equiv.refl Unit) eR2).trans eIb
  let σPA := eRowIa.trans (eColP.trans eFinIa).symm
  let σMA := eRowIa.trans (eColM.trans eFinIa).symm
  let σPB := eRowIb.trans (eColP.trans eFinIb).symm
  let σMB := eRowIb.trans (eColM.trans eFinIb).symm
  let τ : Equiv.Perm (Unit ⊕ (Fin (d - 2) ⊕ Fin K.card)) := eColP.trans eColM.symm
  have hσA : σPA = τ.symm * σMA := by
    ext x; simp [σPA, σMA, τ, Equiv.Perm.mul_apply]
  have hσB : σPB = τ.symm * σMB := by
    ext x; simp [σPB, σMB, τ, Equiv.Perm.mul_apply]
  have hsgn_eq : Equiv.Perm.sign σMA * Equiv.Perm.sign σPB =
      Equiv.Perm.sign σPA * Equiv.Perm.sign σMB := by
    rw [hσA, hσB, map_mul, map_mul, mul_left_comm, mul_assoc]
  have hdj := desnanot_jacobi_poly M
  rw [hdetM, hIab_eq, hmA.1, hmA.2, hmB.1, hmB.2] at hdj
  refine ⟨εM⁻¹ * (-(Equiv.Perm.sign σPA * Equiv.Perm.sign σMB)), ?_⟩
  have hdj' : (εM : Polynomial ℂ) * (detKT hbar p q r Iab K * detKT hbar p q r I K) =
      ((-(Equiv.Perm.sign σPA * Equiv.Perm.sign σMB) : ℤˣ) : Polynomial ℂ) *
        (shiftHalfP hbar 1 (detKT hbar p q r Ia K) * shiftHalfP hbar (-1) (detKT hbar p q r Ib K) -
         shiftHalfP hbar (-1) (detKT hbar p q r Ia K) * shiftHalfP hbar 1 (detKT hbar p q r Ib K)) := by
    have hs1 : ((Equiv.Perm.sign σMA : ℤˣ) : Polynomial ℂ) * ((Equiv.Perm.sign σPB : ℤˣ) : Polynomial ℂ) =
        ((Equiv.Perm.sign σPA : ℤˣ) : Polynomial ℂ) * ((Equiv.Perm.sign σMB : ℤˣ) : Polynomial ℂ) := by
      have := congrArg (fun z : ℤˣ => ((z : ℤ) : Polynomial ℂ)) hsgn_eq
      simpa [Units.val_mul, Int.cast_mul] using this
    simp only [Units.val_neg, Units.val_mul, Int.cast_neg, Int.cast_mul]
    dsimp only [σPA, σMA, σPB, σMB, eRowIa, eRowIb, eFinIa, eFinIb] at hdj hs1 ⊢
    linear_combination hdj + (shiftHalfP hbar (-1) (detKT hbar p q r Ia K) * shiftHalfP hbar 1 (detKT hbar p q r Ib K)) * hs1
  have hmul := congrArg (fun x => ((εM⁻¹ : ℤˣ) : Polynomial ℂ) * x) hdj'
  have hinv : ((εM⁻¹ : ℤˣ) : Polynomial ℂ) * ((εM : ℤˣ) : Polynomial ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, inv_mul_cancel]; simp
  simp only [Units.val_mul, Int.cast_mul]
  linear_combination hmul - (detKT hbar p q r Iab K * detKT hbar p q r I K) * hinv

-- Core Bosonic QQ-relation for detKT on I, Case 2: |I| = |K| + 1
private theorem detKT_bosonic_I_case2 (hbar : ℂ)
    (p q : ℕ → Polynomial ℂ) (r : ℕ → ℕ → Polynomial ℂ)
    (hr : ∀ x y, shiftHalfP hbar (-1) (r x y) - shiftHalfP hbar 1 (r x y) = p x * q y)
    (I K : Finset ℕ) (hcase2 : K.card + 1 = I.card) {a b : ℕ}
    (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) :
    ∃ ε : ℤˣ,
      detKT hbar p q r ((I.erase a).erase b) K * detKT hbar p q r I K =
        (ε : Polynomial ℂ) *
          (shiftHalfP hbar 1 (detKT hbar p q r (I.erase a) K) *
           shiftHalfP hbar (-1) (detKT hbar p q r (I.erase b) K) -
           shiftHalfP hbar (-1) (detKT hbar p q r (I.erase a) K) *
           shiftHalfP hbar 1 (detKT hbar p q r (I.erase b) K)) := by
  set Ia := I.erase a
  set Ib := I.erase b
  set Iab := Ia.erase b
  have hb_Ia : b ∈ Ia := Finset.mem_erase.2 ⟨hab.symm, hb⟩
  have hcardIa : Ia.card + 1 = I.card := Finset.card_erase_add_one ha
  have hcardIb : Ib.card + 1 = I.card := Finset.card_erase_add_one hb
  have hcardIab : Iab.card + 1 = Ia.card := Finset.card_erase_add_one hb_Ia
  rcases exists_fin2_split ha hb hab with
    ⟨eI, eIa, eIb, heI0, heI1, heIr, heIa0, heIar, heIb0, heIbr⟩
  let aI : Fin I.card → ℕ := fun u => I.orderEmbOfFin rfl u
  let aIab : Fin Iab.card → ℕ := fun u => Iab.orderEmbOfFin rfl u
  let jK : Fin K.card → ℕ := fun v => K.orderEmbOfFin rfl v
  have hKI : K.card ≤ I.card := by omega
  have hKIa : K.card = Ia.card := by omega
  have hKIb : K.card = Ib.card := by omega
  let eK : (Unit ⊕ Fin Iab.card) ≃ Fin K.card :=
    (Equiv.sumCongr (finOneEquiv.symm) (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr (by omega : 1 + Iab.card = K.card)))
  let M : Matrix (Fin 2 ⊕ (Unit ⊕ Fin Iab.card)) (Fin 2 ⊕ (Unit ⊕ Fin Iab.card)) (Polynomial ℂ) :=
    Matrix.of fun row col =>
      match row, col with
      | Sum.inl 0, Sum.inl 0 => 0
      | Sum.inl 0, Sum.inl 1 => p a
      | Sum.inl 0, Sum.inr c => shiftHalfP hbar 1 (r a (jK (eK c)))
      | Sum.inl 1, Sum.inl 0 => 0
      | Sum.inl 1, Sum.inl 1 => p b
      | Sum.inl 1, Sum.inr c => shiftHalfP hbar 1 (r b (jK (eK c)))
      | Sum.inr (Sum.inl ()), Sum.inl 0 => 1
      | Sum.inr (Sum.inl ()), Sum.inl 1 => -1
      | Sum.inr (Sum.inl ()), Sum.inr c => q (jK (eK c))
      | Sum.inr (Sum.inr x), Sum.inl 0 => 0
      | Sum.inr (Sum.inr x), Sum.inl 1 => p (aIab x)
      | Sum.inr (Sum.inr x), Sum.inr c => shiftHalfP hbar 1 (r (aIab x) (jK (eK c)))
  have hM_det : ∃ εM : ℤˣ, M.det = (εM : Polynomial ℂ) * detKT hbar p q r I K := by
    let M1 := M.updateCol (Sum.inl 1) (fun row => M row (Sum.inl 1) + M row (Sum.inl 0))
    have hM1_det : M1.det = M.det := by
      change (M.updateCol (Sum.inl 1) ((fun row => M row (Sum.inl 1)) + (fun row => M row (Sum.inl 0)))).det = M.det
      have h01 : (Sum.inl 0 : Fin 2 ⊕ (Unit ⊕ Fin Iab.card)) ≠ Sum.inl 1 :=
        fun h => (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj h)
      have hzero : (M.updateCol (Sum.inl 1) (fun row => M row (Sum.inl 0))).det = 0 :=
        Matrix.det_zero_of_column_eq h01 (fun r' => by simp [Matrix.updateCol_apply, h01])
      rw [Matrix.det_updateCol_add, Matrix.updateCol_eq_self, hzero, add_zero]
    let eR : Unit ⊕ Fin I.card ≃ Fin 2 ⊕ (Unit ⊕ Fin Iab.card) :=
      { toFun := fun
          | Sum.inl () => Sum.inr (Sum.inl ())
          | Sum.inr u => match eI.symm u with
            | Sum.inl i => Sum.inl i
            | Sum.inr x => Sum.inr (Sum.inr x)
        invFun := fun
          | Sum.inl i => Sum.inr (eI (Sum.inl i))
          | Sum.inr (Sum.inl ()) => Sum.inl ()
          | Sum.inr (Sum.inr x) => Sum.inr (eI (Sum.inr x))
        left_inv := by
          rintro (⟨⟩ | u)
          · rfl
          · dsimp only; rcases h : eI.symm u with i | x <;> dsimp only <;> rw [← h, Equiv.apply_symm_apply]
        right_inv := by
          rintro (i | (⟨⟩ | x)) <;> simp }
    let eFinI : (Fin (I.card - K.card) ⊕ Fin K.card) ≃ Fin I.card :=
      finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hKI))
    let eC : Unit ⊕ Fin I.card ≃ Fin 2 ⊕ (Unit ⊕ Fin Iab.card) :=
      { toFun := fun
          | Sum.inl () => Sum.inl 0
          | Sum.inr u => match eFinI.symm u with
            | Sum.inl _ => Sum.inl 1
            | Sum.inr v => Sum.inr (eK.symm v)
        invFun := fun
          | Sum.inl 0 => Sum.inl ()
          | Sum.inl 1 => Sum.inr (eFinI (Sum.inl ⟨0, by omega⟩))
          | Sum.inr c => Sum.inr (eFinI (Sum.inr (eK c)))
        left_inv := by
          rintro (⟨⟩ | u)
          · rfl
          · dsimp only
            rcases h : eFinI.symm u with t | v
            · have ht : t = ⟨0, by omega⟩ := Fin.ext (by omega)
              subst ht; dsimp only; rw [← h, Equiv.apply_symm_apply]
            · dsimp only; rw [Equiv.apply_symm_apply, ← h, Equiv.apply_symm_apply]
        right_inv := by
          rintro (i | c)
          · fin_cases i <;> simp
          · simp }
    rcases det_reindex_pm eR.symm eC.symm M1 with ⟨ε, hε⟩
    simp only [Equiv.symm_symm] at hε
    have hblock : M1.submatrix eR eC =
        Matrix.fromBlocks (1 : Matrix Unit Unit (Polynomial ℂ))
          (Matrix.of fun _ u => match eFinI.symm u with | Sum.inl _ => 0 | Sum.inr v => q (jK v))
          0 ((ktMatGe hbar p q r aI jK 1 hKI).submatrix id eFinI.symm) := by
      apply Matrix.ext; intro i j
      rcases i with ⟨⟩ | u <;> rcases j with ⟨⟩ | v
      · simp [M1, M, eR, eC, Matrix.fromBlocks, Matrix.updateCol_apply]
      · simp only [M1, M, eR, eC, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
        rcases hfv : eFinI.symm v with t | c <;> simp [hfv, Matrix.updateCol_apply]
      · simp only [M1, M, eR, eC, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        rcases hiu : eI.symm u with idx | x
        · fin_cases idx <;> simp [hiu, Matrix.updateCol_apply]
        · simp [hiu, Matrix.updateCol_apply]
      · simp only [M1, M, eR, eC, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, id_eq,
                   ktMatGe, Matrix.of_apply]
        have hiu_val : ∀ (i0 : Fin 2), eI.symm u = Sum.inl i0 → aI u = (if i0 = 0 then a else b) := by
          intro i0 h0
          have hu : u = eI (Sum.inl i0) := by rw [← h0, Equiv.apply_symm_apply]
          rw [hu]; fin_cases i0
          · simpa [aI] using heI0
          · simpa [aI] using heI1
        have hix_val : ∀ x, eI.symm u = Sum.inr x → aI u = aIab x := by
          intro x hx
          have hu : u = eI (Sum.inr x) := by rw [← hx, Equiv.apply_symm_apply]
          rw [hu]; exact heIr x
        rcases hiu : eI.symm u with idx | x
        · have hau := hiu_val idx hiu
          rcases hfv : eFinI.symm v with t | c
          · have ht0 : (I.card - K.card : ℤ) - 1 - 2 * (t.val : ℤ) = 0 := by omega
            fin_cases idx <;>
              simp [M1, M, hiu, hfv, hau, ht0, shiftHalfP_zero, Matrix.updateCol_apply]
          · fin_cases idx <;> simp [M1, M, hiu, hfv, hau, Matrix.updateCol_apply]
        · have hau := hix_val x hiu
          rcases hfv : eFinI.symm v with t | c
          · have ht0 : (I.card - K.card : ℤ) - 1 - 2 * (t.val : ℤ) = 0 := by omega
            simp [M1, M, hiu, hfv, hau, ht0, shiftHalfP_zero, Matrix.updateCol_apply]
          · simp [M1, M, hiu, hfv, hau, Matrix.updateCol_apply]
    have hdet_sub : (M1.submatrix eR eC).det = detKT hbar p q r I K := by
      rw [hblock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
      simp only [detKT, hKI, ↓reduceDIte, detKTGe, eFinI]
      have h1 : ((I.card - K.card : ℕ) : ℤ) = 1 := by omega
      rw [h1]
    rw [hdet_sub, hM1_det] at hε
    refine ⟨ε⁻¹, ?_⟩
    have hinv : ((ε⁻¹ : ℤˣ) : Polynomial ℂ) * ((ε : ℤˣ) : Polynomial ℂ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, inv_mul_cancel]; simp
    have h1 := congrArg (fun x => ((ε⁻¹ : ℤˣ) : Polynomial ℂ) * x) hε
    rw [← mul_assoc, hinv, one_mul] at h1
    exact h1.symm
  have hIab_det : ∃ εIab : ℤˣ, (Matrix.toBlocks₂₂ M).det = (εIab : Polynomial ℂ) * detKT hbar p q r Iab K := by
    have hnot : ¬ K.card ≤ Iab.card := by omega
    simp only [detKT, hnot, ↓reduceDIte, detKTLe]
    let eFinK : (Fin (K.card - Iab.card) ⊕ Fin Iab.card) ≃ Fin K.card :=
      finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel (by omega : Iab.card ≤ K.card)))
    let eRowSub : (Unit ⊕ Fin Iab.card) ≃ Fin K.card :=
      (Equiv.sumCongr (finOneEquiv.symm.trans (finCongr (by omega : 1 = K.card - Iab.card))) (Equiv.refl _)).trans eFinK
    have hsub : Matrix.toBlocks₂₂ M =
        ((ktMatLe hbar p q r aIab jK 1 (by omega : Iab.card ≤ K.card)).submatrix eFinK.symm id).submatrix eRowSub eK := by
      apply Matrix.ext; intro i j
      rcases i with ⟨⟩ | x
      · simp only [Matrix.toBlocks₂₂, M, Matrix.submatrix_apply, id_eq, eRowSub, Equiv.trans_apply,
                   Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_apply_apply, ktMatLe, Matrix.of_apply]
        have ht0 : ((K.card : ℤ) - (Iab.card : ℤ)) - 1 - 2 * ((finCongr (by omega : 1 = K.card - Iab.card) (finOneEquiv.symm ())).val : ℤ) = 0 := by
          simp; omega
        rw [ht0, shiftHalfP_zero]
      · simp only [Matrix.toBlocks₂₂, M, Matrix.submatrix_apply, id_eq, eRowSub, Equiv.trans_apply,
                   Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply, Equiv.symm_apply_apply,
                   ktMatLe, Matrix.of_apply]
    rcases det_reindex_pm eRowSub.symm eK.symm
      ((ktMatLe hbar p q r aIab jK 1 (by omega : Iab.card ≤ K.card)).submatrix eFinK.symm id) with ⟨ε, hε⟩
    refine ⟨ε, ?_⟩
    rw [hsub]
    have h1 : ((K.card - Iab.card : ℕ) : ℤ) = 1 := by omega
    rw [h1]
    simpa [eFinK] using hε
  have hminor2 : ∀ (S : Finset ℕ) (hKS : K.card = S.card) (eS : (Unit ⊕ Fin Iab.card) ≃ Fin S.card)
      (rIdx : Fin 2) (h0 : aI (eI (Sum.inl (rIdx + 1))) = S.orderEmbOfFin rfl (eS (Sum.inl ())))
      (hr' : ∀ x, aI (eI (Sum.inr x)) = S.orderEmbOfFin rfl (eS (Sum.inr x))),
      let σS : Equiv.Perm (Unit ⊕ Fin Iab.card) := (eS.trans (finCongr hKS.symm)).trans eK.symm
      (delRC M rIdx 1).det = -(Equiv.Perm.sign σS : Polynomial ℂ) * shiftHalfP hbar 1 (detKT hbar p q r S K) ∧
      (delRC M rIdx 0).det = (Equiv.Perm.sign σS : Polynomial ℂ) * shiftHalfP hbar (-1) (detKT hbar p q r S K) := by
    intro S hKS eS rIdx h0 hr' σS
    have haS : ∀ u : Unit ⊕ Fin Iab.card,
        (match u with | Sum.inl () => aI (eI (Sum.inl (rIdx + 1))) | Sum.inr x => aIab x) =
        S.orderEmbOfFin rfl (eS u) := by
      rintro (⟨⟩ | x)
      · exact h0
      · dsimp only [aIab]; rw [← heIr x]; exact hr' x
    have hKS_le : K.card ≤ S.card := le_of_eq hKS
    have hS_det : ∀ s : ℤ, shiftHalfP hbar s (detKT hbar p q r S K) =
        (Matrix.of fun (u v : Fin K.card) => shiftHalfP hbar s (r (S.orderEmbOfFin rfl (finCongr hKS u)) (jK v))).det := by
      intro s
      simp only [detKT, hKS_le, ↓reduceDIte]
      rw [shiftHalfP_detKTGe]
      rw [← Matrix.det_reindex_self (finCongr hKS.symm)]
      congr 1; apply Matrix.ext; intro u v
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, finCongr_symm]
      have hsub0 : (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hKS_le))).symm (finCongr hKS v) = Sum.inr v := by
        apply (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hKS_le))).injective
        rw [Equiv.apply_symm_apply]; ext; simp [finSumFinEquiv]; omega
      rw [hsub0]
      have hzero : ((S.card - K.card : ℕ) : ℤ) = 0 := by omega
      rw [hzero, add_zero]
    let eTop : Equiv.Perm (Unit ⊕ (Unit ⊕ Fin Iab.card)) :=
      { toFun := fun
          | Sum.inl () => Sum.inr (Sum.inl ())
          | Sum.inr (Sum.inl ()) => Sum.inl ()
          | Sum.inr (Sum.inr x) => Sum.inr (Sum.inr x)
        invFun := fun
          | Sum.inl () => Sum.inr (Sum.inl ())
          | Sum.inr (Sum.inl ()) => Sum.inl ()
          | Sum.inr (Sum.inr x) => Sum.inr (Sum.inr x)
        left_inv := by rintro (⟨⟩ | (⟨⟩ | x)) <;> rfl
        right_inv := by rintro (⟨⟩ | (⟨⟩ | x)) <;> rfl }
    have heTop_swap : eTop = Equiv.swap (Sum.inl ()) (Sum.inr (Sum.inl ())) := by
      ext x; rcases x with ⟨⟩ | (⟨⟩ | x) <;> simp [eTop, Equiv.swap_apply_def]
    have hsign_top : (Equiv.Perm.sign eTop : Polynomial ℂ) = -1 := by
      rw [heTop_swap, Equiv.Perm.sign_swap (fun h => Sum.inl_ne_inr h)]; simp
    constructor
    · have htop : (delRC M rIdx 1).submatrix eTop id =
          Matrix.fromBlocks (1 : Matrix Unit Unit (Polynomial ℂ))
            (Matrix.of fun _ c => q (jK (eK c)))
            0 (Matrix.of fun u c => shiftHalfP hbar 1 (r (S.orderEmbOfFin rfl (eS u)) (jK (eK c)))) := by
        apply Matrix.ext; intro i j
        rcases i with ⟨⟩ | (⟨⟩ | x) <;> rcases j with ⟨⟩ | c
        · simp [delRC, M, eTop, Matrix.fromBlocks]
        · simp [delRC, M, eTop, Matrix.fromBlocks]
        · fin_cases rIdx <;> simp [delRC, M, eTop, Matrix.fromBlocks]
        · have ha0 := haS (Sum.inl ())
          fin_cases rIdx <;> simp [delRC, M, eTop, Matrix.fromBlocks] <;>
            rw [← ha0] <;> simp [aI, heI0, heI1]
        · simp [delRC, M, eTop, Matrix.fromBlocks]
        · have hax := haS (Sum.inr x)
          simp [delRC, M, eTop, Matrix.fromBlocks, ← hax]
      have hdet1 : ((delRC M rIdx 1).submatrix eTop id).det =
          (Equiv.Perm.sign eTop : Polynomial ℂ) * (delRC M rIdx 1).det :=
        Matrix.det_permute eTop (delRC M rIdx 1)
      rw [htop, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, hsign_top] at hdet1
      have hsubB : (Matrix.of fun u c => shiftHalfP hbar 1 (r (S.orderEmbOfFin rfl (eS u)) (jK (eK c)))) =
          (Matrix.of fun (u v : Fin K.card) => shiftHalfP hbar 1 (r (S.orderEmbOfFin rfl (finCongr hKS u)) (jK v))).submatrix
            (eS.trans (finCongr hKS.symm)) eK := by
        apply Matrix.ext; intro u c; simp
      have hdetB : (Matrix.of fun u c => shiftHalfP hbar 1 (r (S.orderEmbOfFin rfl (eS u)) (jK (eK c)))).det =
          (Equiv.Perm.sign σS : Polynomial ℂ) * shiftHalfP hbar 1 (detKT hbar p q r S K) := by
        rw [hsubB, hS_det 1]
        exact det_submatrix_perm_eq _ (eS.trans (finCongr hKS.symm)) eK
      rw [hdetB] at hdet1
      dsimp only [σS] at hdet1 ⊢
      linear_combination hdet1
    · let B := (delRC M rIdx 0).submatrix eTop id
      have hdet0 : B.det = -(delRC M rIdx 0).det := by
        have := Matrix.det_permute eTop (delRC M rIdx 0)
        rw [hsign_top] at this
        simpa [B] using this
      let target (u : Unit ⊕ Fin Iab.card) : Polynomial ℂ := p (S.orderEmbOfFin rfl (eS u))
      let Bfinal : Matrix (Unit ⊕ (Unit ⊕ Fin Iab.card)) (Unit ⊕ (Unit ⊕ Fin Iab.card)) (Polynomial ℂ) :=
        Matrix.fromBlocks (-1 : Matrix Unit Unit (Polynomial ℂ))
          (Matrix.of fun _ c => q (jK (eK c)))
          0 (Matrix.of fun u c => shiftHalfP hbar (-1) (r (S.orderEmbOfFin rfl (eS u)) (jK (eK c))))
      have hB_row0 : ∀ j, B (Sum.inl ()) j = match j with | Sum.inl () => -1 | Sum.inr c => q (jK (eK c)) := by
        rintro (⟨⟩ | c) <;> simp [B, delRC, M, eTop]
      have hB_rowU : ∀ (u : Unit ⊕ Fin Iab.card) (j : Unit ⊕ (Unit ⊕ Fin Iab.card)),
          B (Sum.inr u) j + target u * B (Sum.inl ()) j = Bfinal (Sum.inr u) j := by
        intro u j
        have hau := haS u
        rcases u with ⟨⟩ | x <;> rcases j with ⟨⟩ | c
        · fin_cases rIdx <;> simp [B, Bfinal, target, delRC, M, eTop, Matrix.fromBlocks, ← hau, aI, heI0, heI1]
        · have hrel := hr (S.orderEmbOfFin rfl (eS (Sum.inl ()))) (jK (eK c))
          fin_cases rIdx <;>
            (simp [← hau, aI, heI0, heI1] at hrel;
             simp [B, Bfinal, target, delRC, M, eTop, Matrix.fromBlocks, ← hau, aI, heI0, heI1];
             linear_combination -hrel)
        · simp [B, Bfinal, target, delRC, M, eTop, Matrix.fromBlocks, ← hau]
        · have hrel := hr (S.orderEmbOfFin rfl (eS (Sum.inr x))) (jK (eK c))
          simp only [← hau] at hrel
          simp [B, Bfinal, target, delRC, M, eTop, Matrix.fromBlocks, ← hau]
          linear_combination -hrel
      have hB_eq_det : Bfinal.det = B.det := by
        let stepMat (T : Finset (Unit ⊕ Fin Iab.card)) :
            Matrix (Unit ⊕ (Unit ⊕ Fin Iab.card)) (Unit ⊕ (Unit ⊕ Fin Iab.card)) (Polynomial ℂ) :=
          Matrix.of fun i j =>
            match i with
            | Sum.inl () => B (Sum.inl ()) j
            | Sum.inr u => if u ∈ T then Bfinal (Sum.inr u) j else B (Sum.inr u) j
        have hind : ∀ T : Finset (Unit ⊕ Fin Iab.card), (stepMat T).det = B.det := by
          intro T
          induction T using Finset.induction_on with
          | empty =>
            have : stepMat ∅ = B := by apply Matrix.ext; intro i j; rcases i with ⟨⟩ | u <;> simp [stepMat]
            rw [this]
          | @insert u T hu ih =>
            have hupd : stepMat (insert u T) =
                (stepMat T).updateRow (Sum.inr u) ((stepMat T (Sum.inr u)) + (target u • stepMat T (Sum.inl ()))) := by
              apply Matrix.ext; intro i j
              rcases i with ⟨⟩ | v
              · simp [stepMat, Matrix.updateRow_ne]
              · by_cases hv : v = u
                · subst hv
                  simp [stepMat, Matrix.updateRow_self, hu, hB_rowU]
                · simp [stepMat, Matrix.updateRow_ne (fun h => hv (Sum.inr.inj h)), hv]
            have hzero : ((stepMat T).updateRow (Sum.inr u) (stepMat T (Sum.inl ()))).det = 0 :=
              Matrix.det_zero_of_row_eq (fun h => Sum.inr_ne_inl h)
                (by rw [Matrix.updateRow_self, Matrix.updateRow_ne (fun h => Sum.inl_ne_inr h)])
            rw [hupd, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul,
                hzero, mul_zero, add_zero, ih]
        have huniv : stepMat Finset.univ = Bfinal := by
          apply Matrix.ext; intro i j; rcases i with ⟨⟩ | u
          · rcases j with ⟨⟩ | c <;> simp [stepMat, Bfinal, hB_row0, Matrix.fromBlocks]
          · simp [stepMat]
        rw [← huniv]; exact hind Finset.univ
      have hBfinal_det : Bfinal.det = -(Equiv.Perm.sign σS : Polynomial ℂ) * shiftHalfP hbar (-1) (detKT hbar p q r S K) := by
        rw [show Bfinal.det = (-1 : Matrix Unit Unit (Polynomial ℂ)).det *
            (Matrix.of fun u c => shiftHalfP hbar (-1) (r (S.orderEmbOfFin rfl (eS u)) (jK (eK c)))).det
          from Matrix.det_fromBlocks_zero₂₁ _ _ _]
        simp only [Matrix.det_unique, Matrix.neg_apply, Matrix.one_apply_eq]
        have hsubB : (Matrix.of fun u c => shiftHalfP hbar (-1) (r (S.orderEmbOfFin rfl (eS u)) (jK (eK c)))) =
            (Matrix.of fun (u v : Fin K.card) => shiftHalfP hbar (-1) (r (S.orderEmbOfFin rfl (finCongr hKS u)) (jK v))).submatrix
              (eS.trans (finCongr hKS.symm)) eK := by
          apply Matrix.ext; intro u c; simp
        rw [hsubB, hS_det (-1), det_submatrix_perm_eq _ (eS.trans (finCongr hKS.symm)) eK]
        dsimp only [σS]
        ring
      rw [hBfinal_det, hdet0] at hB_eq_det
      dsimp only [σS] at hB_eq_det ⊢
      linear_combination hB_eq_det
  rcases hM_det with ⟨εM, hεM⟩
  rcases hIab_det with ⟨εIab, hεIab⟩
  have hmA := hminor2 Ia hKIa eIa 0 (by simpa [aI, heI1] using heIa0.symm)
    (fun x => by simpa [aI, heIr x] using (heIar x).symm)
  have hmB := hminor2 Ib hKIb eIb 1 (by simpa [aI, heI0] using heIb0.symm)
    (fun x => by simpa [aI, heIr x] using (heIbr x).symm)
  let σA : Equiv.Perm (Unit ⊕ Fin Iab.card) := (eIa.trans (finCongr hKIa.symm)).trans eK.symm
  let σB : Equiv.Perm (Unit ⊕ Fin Iab.card) := (eIb.trans (finCongr hKIb.symm)).trans eK.symm
  have hdj := desnanot_jacobi_poly M
  rw [hεM, hεIab, hmA.1, hmA.2, hmB.1, hmB.2] at hdj
  refine ⟨(εM * εIab)⁻¹ * (Equiv.Perm.sign σA * Equiv.Perm.sign σB), ?_⟩
  have hinv : (((εM * εIab)⁻¹ : ℤˣ) : Polynomial ℂ) * ((εM : ℤˣ) : Polynomial ℂ) * ((εIab : ℤˣ) : Polynomial ℂ) = 1 := by
    rw [mul_assoc, ← Int.cast_mul, ← Units.val_mul, ← Int.cast_mul, ← Units.val_mul, inv_mul_cancel]; simp
  have hmul := congrArg (fun x => (((εM * εIab)⁻¹ : ℤˣ) : Polynomial ℂ) * x) hdj
  simp only [Units.val_mul, Int.cast_mul] at hmul ⊢
  linear_combination hmul - (detKT hbar p q r Iab K * detKT hbar p q r I K) * hinv

-- Core Bosonic QQ-relation for detKT on I, Case 3: |I| = |K| (≥ 2)
private theorem detKT_bosonic_I_case3 (hbar : ℂ)
    (p q : ℕ → Polynomial ℂ) (r : ℕ → ℕ → Polynomial ℂ)
    (hr : ∀ x y, shiftHalfP hbar (-1) (r x y) - shiftHalfP hbar 1 (r x y) = p x * q y)
    (I K : Finset ℕ) (hKI : K.card = I.card) {a b : ℕ}
    (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) :
    ∃ ε : ℤˣ,
      detKT hbar p q r ((I.erase a).erase b) K * detKT hbar p q r I K =
        (ε : Polynomial ℂ) *
          (shiftHalfP hbar 1 (detKT hbar p q r (I.erase a) K) *
           shiftHalfP hbar (-1) (detKT hbar p q r (I.erase b) K) -
           shiftHalfP hbar (-1) (detKT hbar p q r (I.erase a) K) *
           shiftHalfP hbar 1 (detKT hbar p q r (I.erase b) K)) := by
  set Ia := I.erase a
  set Ib := I.erase b
  set Iab := Ia.erase b
  have hb_Ia : b ∈ Ia := Finset.mem_erase.2 ⟨hab.symm, hb⟩
  have hcardIa : Ia.card + 1 = I.card := Finset.card_erase_add_one ha
  have hcardIb : Ib.card + 1 = I.card := Finset.card_erase_add_one hb
  have hcardIab : Iab.card + 1 = Ia.card := Finset.card_erase_add_one hb_Ia
  rcases exists_fin2_split ha hb hab with
    ⟨eI, eIa, eIb, heI0, heI1, heIr, heIa0, heIar, heIb0, heIbr⟩
  let aI : Fin I.card → ℕ := fun u => I.orderEmbOfFin rfl u
  let aIab : Fin Iab.card → ℕ := fun u => Iab.orderEmbOfFin rfl u
  let jK : Fin K.card → ℕ := fun v => K.orderEmbOfFin rfl v
  let eK : (Fin 2 ⊕ Fin Iab.card) ≃ Fin K.card :=
    finSumFinEquiv.trans (finCongr (by omega : 2 + Iab.card = K.card))
  let M : Matrix (Fin 2 ⊕ (Fin 2 ⊕ Fin Iab.card)) (Fin 2 ⊕ (Fin 2 ⊕ Fin Iab.card)) (Polynomial ℂ) :=
    Matrix.of fun row col =>
      match row, col with
      | Sum.inl 0, Sum.inl _ => 0
      | Sum.inl 0, Sum.inr c => r a (jK (eK c))
      | Sum.inl 1, Sum.inl _ => 0
      | Sum.inl 1, Sum.inr c => r b (jK (eK c))
      | Sum.inr (Sum.inl 0), Sum.inl 0 => 1
      | Sum.inr (Sum.inl 0), Sum.inl 1 => 0
      | Sum.inr (Sum.inl 0), Sum.inr c => shiftHalfP hbar 1 (q (jK (eK c)))
      | Sum.inr (Sum.inl 1), Sum.inl 0 => 0
      | Sum.inr (Sum.inl 1), Sum.inl 1 => 1
      | Sum.inr (Sum.inl 1), Sum.inr c => shiftHalfP hbar (-1) (q (jK (eK c)))
      | Sum.inr (Sum.inr x), Sum.inl _ => 0
      | Sum.inr (Sum.inr x), Sum.inr c => r (aIab x) (jK (eK c))
  have hM_det : ∃ εM : ℤˣ, M.det = (εM : Polynomial ℂ) * detKT hbar p q r I K := by
    let eR : (Fin 2 ⊕ Fin I.card) ≃ (Fin 2 ⊕ (Fin 2 ⊕ Fin Iab.card)) :=
      { toFun := fun
          | Sum.inl i => Sum.inr (Sum.inl i)
          | Sum.inr u => match eI.symm u with
            | Sum.inl i => Sum.inl i
            | Sum.inr x => Sum.inr (Sum.inr x)
        invFun := fun
          | Sum.inl i => Sum.inr (eI (Sum.inl i))
          | Sum.inr (Sum.inl i) => Sum.inl i
          | Sum.inr (Sum.inr x) => Sum.inr (eI (Sum.inr x))
        left_inv := by
          rintro (i | u)
          · rfl
          · dsimp only; rcases h : eI.symm u with idx | x <;> dsimp only <;> rw [← h, Equiv.apply_symm_apply]
        right_inv := by rintro (i | (j | x)) <;> simp }
    let eC : (Fin 2 ⊕ Fin I.card) ≃ (Fin 2 ⊕ (Fin 2 ⊕ Fin Iab.card)) :=
      Equiv.sumCongr (Equiv.refl (Fin 2)) ((finCongr hKI.symm).trans eK.symm)
    rcases det_reindex_pm eR.symm eC.symm M with ⟨ε, hε⟩
    simp only [Equiv.symm_symm] at hε
    have hblock : M.submatrix eR eC =
        Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℂ))
          (Matrix.of fun i v => shiftHalfP hbar (if i = 0 then 1 else -1) (q (jK (finCongr hKI.symm v))))
          0 (Matrix.of fun u v => r (aI u) (jK (finCongr hKI.symm v))) := by
      apply Matrix.ext; intro i j
      rcases i with i0 | u <;> rcases j with j0 | v
      · fin_cases i0 <;> fin_cases j0 <;> simp [M, eR, eC, Matrix.fromBlocks]
      · fin_cases i0 <;> simp [M, eR, eC, Matrix.fromBlocks]
      · rcases hiu : eI.symm u with idx | x
        · fin_cases idx <;> fin_cases j0 <;> simp [M, eR, eC, Matrix.fromBlocks, hiu]
        · fin_cases j0 <;> simp [M, eR, eC, Matrix.fromBlocks, hiu]
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, eR, eC,
                   Equiv.coe_fn_mk, Equiv.sumCongr_apply, Sum.map_inr, Equiv.trans_apply,
                   Equiv.apply_symm_apply]
        rcases hiu : eI.symm u with idx | x
        · have hu : u = eI (Sum.inl idx) := by rw [← hiu, Equiv.apply_symm_apply]
          rw [hu]; fin_cases idx
          · simp [M, aI, heI0]
          · simp [M, aI, heI1]
        · have hu : u = eI (Sum.inr x) := by rw [← hiu, Equiv.apply_symm_apply]
          dsimp only [M, Matrix.of_apply, aI, aIab]
          rw [Equiv.apply_symm_apply, hu, heIr x]
    have hdetI : (Matrix.of fun (u v : Fin I.card) => r (aI u) (jK (finCongr hKI.symm v))).det =
        detKT hbar p q r I K := by
      have hKI_le : K.card ≤ I.card := le_of_eq hKI
      simp only [detKT, hKI_le, ↓reduceDIte, detKTGe]
      congr 1; apply Matrix.ext; intro u v
      simp only [Matrix.submatrix_apply, id_eq, ktMatGe, Matrix.of_apply]
      have hsub : (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hKI_le))).symm v = Sum.inr (finCongr hKI.symm v) := by
        apply (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hKI_le))).injective
        rw [Equiv.apply_symm_apply]; ext; simp [finSumFinEquiv]; omega
      rw [hsub]
      dsimp only
      have hz : ((I.card - K.card : ℕ) : ℤ) = 0 := by omega
      rw [hz, shiftHalfP_zero]
    rw [hblock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, hdetI] at hε
    refine ⟨ε⁻¹, ?_⟩
    have hinv : ((ε⁻¹ : ℤˣ) : Polynomial ℂ) * ((ε : ℤˣ) : Polynomial ℂ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, inv_mul_cancel]; simp
    have h1 := congrArg (fun x => ((ε⁻¹ : ℤˣ) : Polynomial ℂ) * x) hε
    rw [← mul_assoc, hinv, one_mul] at h1
    exact h1.symm
  have hIab_det : ∃ εIab : ℤˣ, (Matrix.toBlocks₂₂ M).det = (εIab : Polynomial ℂ) * detKT hbar p q r Iab K := by
    have hnot : ¬ K.card ≤ Iab.card := by omega
    simp only [detKT, hnot, ↓reduceDIte]
    rw [detKTLe_rshift_eq hbar p q r hr aIab jK (by omega : Iab.card ≤ K.card) 1 (by omega)]
    unfold detKTLe
    let eFinK : (Fin (K.card - Iab.card) ⊕ Fin Iab.card) ≃ Fin K.card :=
      finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel (by omega : Iab.card ≤ K.card)))
    let eRowSub : (Fin 2 ⊕ Fin Iab.card) ≃ Fin K.card :=
      (Equiv.sumCongr (finCongr (by omega : 2 = K.card - Iab.card)) (Equiv.refl _)).trans eFinK
    have hsub : Matrix.toBlocks₂₂ M =
        ((ktMatLe hbar p q r aIab jK (((K.card - Iab.card : ℕ) : ℤ) - 2 * 1) (by omega : Iab.card ≤ K.card)).submatrix eFinK.symm id).submatrix eRowSub eK := by
      apply Matrix.ext; intro i j
      rcases i with t | x
      · fin_cases t <;>
        · simp only [Matrix.toBlocks₂₂, M, Matrix.submatrix_apply, id_eq, eRowSub, Equiv.trans_apply,
                     Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_apply_apply, ktMatLe, Matrix.of_apply,
                     finCongr_apply, Fin.val_cast]
          congr 1; omega
      · simp only [Matrix.toBlocks₂₂, M, Matrix.submatrix_apply, id_eq, eRowSub, Equiv.trans_apply,
                   Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply, Equiv.symm_apply_apply,
                   ktMatLe, Matrix.of_apply]
        have hz : ((K.card - Iab.card : ℕ) : ℤ) - 2 * 1 = 0 := by omega
        rw [hz, shiftHalfP_zero]
    rcases det_reindex_pm eRowSub.symm eK.symm
      ((ktMatLe hbar p q r aIab jK (((K.card - Iab.card : ℕ) : ℤ) - 2 * 1) (by omega : Iab.card ≤ K.card)).submatrix eFinK.symm id) with ⟨ε, hε⟩
    refine ⟨ε, ?_⟩
    rw [hsub]; simpa [eFinK] using hε
  let ePerm0 : Equiv.Perm (Unit ⊕ (Fin 2 ⊕ Fin Iab.card)) :=
    { toFun := fun
        | Sum.inl () => Sum.inr (Sum.inl 1)
        | Sum.inr (Sum.inl 0) => Sum.inr (Sum.inl 0)
        | Sum.inr (Sum.inl 1) => Sum.inl ()
        | Sum.inr (Sum.inr x) => Sum.inr (Sum.inr x)
      invFun := fun
        | Sum.inl () => Sum.inr (Sum.inl 1)
        | Sum.inr (Sum.inl 0) => Sum.inr (Sum.inl 0)
        | Sum.inr (Sum.inl 1) => Sum.inl ()
        | Sum.inr (Sum.inr x) => Sum.inr (Sum.inr x)
      left_inv := by
        rintro (⟨⟩ | (i | x))
        · rfl
        · fin_cases i <;> rfl
        · rfl
      right_inv := by
        rintro (⟨⟩ | (i | x))
        · rfl
        · fin_cases i <;> rfl
        · rfl }
  let ePerm1 : Equiv.Perm (Unit ⊕ (Fin 2 ⊕ Fin Iab.card)) :=
    { toFun := fun
        | Sum.inl () => Sum.inr (Sum.inl 0)
        | Sum.inr (Sum.inl 0) => Sum.inl ()
        | Sum.inr (Sum.inl 1) => Sum.inr (Sum.inl 1)
        | Sum.inr (Sum.inr x) => Sum.inr (Sum.inr x)
      invFun := fun
        | Sum.inl () => Sum.inr (Sum.inl 0)
        | Sum.inr (Sum.inl 0) => Sum.inl ()
        | Sum.inr (Sum.inl 1) => Sum.inr (Sum.inl 1)
        | Sum.inr (Sum.inr x) => Sum.inr (Sum.inr x)
      left_inv := by
        rintro (⟨⟩ | (i | x))
        · rfl
        · fin_cases i <;> rfl
        · rfl
      right_inv := by
        rintro (⟨⟩ | (i | x))
        · rfl
        · fin_cases i <;> rfl
        · rfl }
  have hsgn0 : (Equiv.Perm.sign ePerm0 : Polynomial ℂ) = -1 := by
    have : ePerm0 = Equiv.swap (Sum.inl ()) (Sum.inr (Sum.inl (1 : Fin 2))) := by
      ext x; rcases x with ⟨⟩ | (i | x)
      · simp [ePerm0, Equiv.swap_apply_def]
      · fin_cases i <;> simp [ePerm0, Equiv.swap_apply_def]
      · simp [ePerm0, Equiv.swap_apply_def]
    rw [this, Equiv.Perm.sign_swap (fun h => Sum.inl_ne_inr h)]; simp
  have hsgn1 : (Equiv.Perm.sign ePerm1 : Polynomial ℂ) = -1 := by
    have : ePerm1 = Equiv.swap (Sum.inl ()) (Sum.inr (Sum.inl (0 : Fin 2))) := by
      ext x; rcases x with ⟨⟩ | (i | x)
      · simp [ePerm1, Equiv.swap_apply_def]
      · fin_cases i <;> simp [ePerm1, Equiv.swap_apply_def]
      · simp [ePerm1, Equiv.swap_apply_def]
    rw [this, Equiv.Perm.sign_swap (fun h => Sum.inl_ne_inr h)]; simp
  let eSwap2 : Equiv.Perm (Fin 2 ⊕ Fin Iab.card) :=
    Equiv.sumCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl _)
  have hsgnSwap2 : (Equiv.Perm.sign eSwap2 : Polynomial ℂ) = -1 := by
    have : eSwap2 = Equiv.swap (Sum.inl (0 : Fin 2)) (Sum.inl 1) := by
      ext x; rcases x with i | y
      · fin_cases i <;> simp [eSwap2, Equiv.swap_apply_def]
      · simp [eSwap2, Equiv.swap_apply_def]
    rw [this, Equiv.Perm.sign_swap (fun h => (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj h))]; simp
  have hminor3 : ∀ (S : Finset ℕ) (hSK : S.card + 1 = K.card) (eS : (Unit ⊕ Fin Iab.card) ≃ Fin S.card)
      (rIdx : Fin 2) (h0 : aI (eI (Sum.inl (rIdx + 1))) = S.orderEmbOfFin rfl (eS (Sum.inl ())))
      (hr' : ∀ x, aI (eI (Sum.inr x)) = S.orderEmbOfFin rfl (eS (Sum.inr x))),
      ∃ sS : ℤˣ,
        (delRC M rIdx 0).det = -(sS : Polynomial ℂ) * shiftHalfP hbar 1 (detKT hbar p q r S K) ∧
        (delRC M rIdx 1).det = (sS : Polynomial ℂ) * shiftHalfP hbar (-1) (detKT hbar p q r S K) := by
    intro S hSK eS rIdx h0 hr'
    let eFinS : (Fin (K.card - S.card) ⊕ Fin S.card) ≃ Fin K.card :=
      finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel (by omega : S.card ≤ K.card)))
    let eRowS : (Fin 2 ⊕ Fin Iab.card) ≃ Fin K.card :=
      { toFun := fun
          | Sum.inl 0 => eFinS (Sum.inl ⟨0, by omega⟩)
          | Sum.inl 1 => eFinS (Sum.inr (eS (Sum.inl ())))
          | Sum.inr x => eFinS (Sum.inr (eS (Sum.inr x)))
        invFun := fun u => match eFinS.symm u with
          | Sum.inl _ => Sum.inl 0
          | Sum.inr s => match eS.symm s with
            | Sum.inl () => Sum.inl 1
            | Sum.inr x => Sum.inr x
        left_inv := by
          rintro (i | x)
          · fin_cases i <;> simp
          · simp
        right_inv := by
          intro u
          dsimp only
          rcases hu : eFinS.symm u with t | s
          · have ht : t = ⟨0, by omega⟩ := Fin.ext (by omega)
            subst ht; dsimp only; rw [← hu, Equiv.apply_symm_apply]
          · dsimp only
            rcases hs : eS.symm s with ⟨⟩ | x <;> dsimp only <;>
              rw [← hs, Equiv.apply_symm_apply, ← hu, Equiv.apply_symm_apply] }
    let σS : Equiv.Perm (Fin 2 ⊕ Fin Iab.card) := eRowS.trans eK.symm
    refine ⟨Equiv.Perm.sign σS, ?_, ?_⟩
    · have hnot : ¬ K.card ≤ S.card := by omega
      have hS_le : S.card ≤ K.card := by omega
      have ha0 : aI (eI (Sum.inl (rIdx + 1))) = S.orderEmbOfFin rfl (eS (Sum.inl ())) := h0
      let B := (delRC M rIdx 0).submatrix ePerm0 id
      have hB_eq : B = Matrix.fromBlocks (1 : Matrix Unit Unit (Polynomial ℂ))
          (Matrix.of fun _ c => shiftHalfP hbar (-1) (q (jK (eK c))))
          0 (Matrix.of fun row c =>
            match row with
            | Sum.inl 0 => shiftHalfP hbar 1 (q (jK (eK c)))
            | Sum.inl 1 => r (S.orderEmbOfFin rfl (eS (Sum.inl ()))) (jK (eK c))
            | Sum.inr x => r (S.orderEmbOfFin rfl (eS (Sum.inr x))) (jK (eK c))) := by
        apply Matrix.ext; intro i j
        rcases i with ⟨⟩ | (i0 | x) <;> rcases j with ⟨⟩ | c
        · simp [B, delRC, M, ePerm0, Matrix.fromBlocks]
        · simp [B, delRC, M, ePerm0, Matrix.fromBlocks]
        · fin_cases i0
          · simp [B, delRC, M, ePerm0, Matrix.fromBlocks]
          · fin_cases rIdx <;> simp [B, delRC, M, ePerm0, Matrix.fromBlocks]
        · fin_cases i0
          · simp [B, delRC, M, ePerm0, Matrix.fromBlocks]
          · fin_cases rIdx <;> simp [B, delRC, M, ePerm0, Matrix.fromBlocks, ← ha0, aI, heI0, heI1]
        · simp [B, delRC, M, ePerm0, Matrix.fromBlocks]
        · have hax := hr' x
          simp only [B, delRC, M, ePerm0, Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₂₂,
                     Matrix.of_apply, Equiv.coe_fn_mk]
          dsimp only [aIab]; rw [← heIr x]; exact congrArg (fun z => r z _) hax
      have hdet0 : B.det = -(delRC M rIdx 0).det := by
        have := Matrix.det_permute ePerm0 (delRC M rIdx 0)
        rw [hsgn0] at this; simpa [B] using this
      rw [hB_eq, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] at hdet0
      have hS_shift : shiftHalfP hbar 1 (detKT hbar p q r S K) =
          (Matrix.of fun (u v : Fin K.card) =>
            match eFinS.symm u with
            | Sum.inl _ => shiftHalfP hbar 1 (q (jK v))
            | Sum.inr s => r (S.orderEmbOfFin rfl s) (jK v)).det := by
        simp only [detKT, hnot, ↓reduceDIte]
        rw [detKTLe_rshift_eq hbar p q r hr (S.orderEmbOfFin rfl) jK hS_le 1 (by omega), shiftHalfP_detKTLe]
        dsimp only
        congr 1; apply Matrix.ext; intro u v
        simp only [Matrix.of_apply, eFinS]
        cases (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hS_le))).symm u with
        | inl t =>
          dsimp only
          have ht0 : 1 + (((K.card : ℤ) - (S.card : ℤ)) - 1 - 2 * (t.val : ℤ)) = 1 := by omega
          rw [ht0]
        | inr s =>
          dsimp only
          have hz : 1 + (((K.card - S.card : ℕ) : ℤ) - 2 * ((1 : ℕ) : ℤ)) = 0 := by omega
          rw [hz, shiftHalfP_zero]
      have hsub : (Matrix.of fun row c =>
            match row with
            | Sum.inl 0 => shiftHalfP hbar 1 (q (jK (eK c)))
            | Sum.inl 1 => r (S.orderEmbOfFin rfl (eS (Sum.inl ()))) (jK (eK c))
            | Sum.inr x => r (S.orderEmbOfFin rfl (eS (Sum.inr x))) (jK (eK c))) =
          (Matrix.of fun (u v : Fin K.card) =>
            match eFinS.symm u with
            | Sum.inl _ => shiftHalfP hbar 1 (q (jK v))
            | Sum.inr s => r (S.orderEmbOfFin rfl s) (jK v)).submatrix eRowS eK := by
        apply Matrix.ext; intro row c
        rcases row with i0 | x
        · fin_cases i0 <;> simp [eRowS]
        · simp [eRowS]
      rw [hsub, det_submatrix_perm_eq _ eRowS eK, ← hS_shift] at hdet0
      dsimp only [σS]
      linear_combination hdet0
    · have hnot : ¬ K.card ≤ S.card := by omega
      have hS_le : S.card ≤ K.card := by omega
      have ha0 : aI (eI (Sum.inl (rIdx + 1))) = S.orderEmbOfFin rfl (eS (Sum.inl ())) := h0
      let B := (delRC M rIdx 1).submatrix ePerm1 id
      have hB_eq : B = Matrix.fromBlocks (1 : Matrix Unit Unit (Polynomial ℂ))
          (Matrix.of fun _ c => shiftHalfP hbar 1 (q (jK (eK c))))
          0 (Matrix.of fun row c =>
            match row with
            | Sum.inl 0 => r (S.orderEmbOfFin rfl (eS (Sum.inl ()))) (jK (eK c))
            | Sum.inl 1 => shiftHalfP hbar (-1) (q (jK (eK c)))
            | Sum.inr x => r (S.orderEmbOfFin rfl (eS (Sum.inr x))) (jK (eK c))) := by
        apply Matrix.ext; intro i j
        rcases i with ⟨⟩ | (i0 | x) <;> rcases j with ⟨⟩ | c
        · simp [B, delRC, M, ePerm1, Matrix.fromBlocks]
        · simp [B, delRC, M, ePerm1, Matrix.fromBlocks]
        · fin_cases i0
          · fin_cases rIdx <;> simp [B, delRC, M, ePerm1, Matrix.fromBlocks]
          · simp [B, delRC, M, ePerm1, Matrix.fromBlocks]
        · fin_cases i0
          · fin_cases rIdx <;> simp [B, delRC, M, ePerm1, Matrix.fromBlocks, ← ha0, aI, heI0, heI1]
          · simp [B, delRC, M, ePerm1, Matrix.fromBlocks]
        · simp [B, delRC, M, ePerm1, Matrix.fromBlocks]
        · have hax := hr' x
          simp only [B, delRC, M, ePerm1, Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₂₂,
                     Matrix.of_apply, Equiv.coe_fn_mk]
          dsimp only [aIab]; rw [← heIr x]; exact congrArg (fun z => r z _) hax
      have hdet1 : B.det = -(delRC M rIdx 1).det := by
        have := Matrix.det_permute ePerm1 (delRC M rIdx 1)
        rw [hsgn1] at this; simpa [B] using this
      rw [hB_eq, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] at hdet1
      have hS_shift : shiftHalfP hbar (-1) (detKT hbar p q r S K) =
          (Matrix.of fun (u v : Fin K.card) =>
            match eFinS.symm u with
            | Sum.inl _ => shiftHalfP hbar (-1) (q (jK v))
            | Sum.inr s => r (S.orderEmbOfFin rfl s) (jK v)).det := by
        simp only [detKT, hnot, ↓reduceDIte]
        rw [shiftHalfP_detKTLe]
        dsimp only
        congr 1; apply Matrix.ext; intro u v
        simp only [Matrix.of_apply, eFinS]
        cases (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hS_le))).symm u with
        | inl t =>
          dsimp only
          have ht0 : -1 + (((K.card : ℤ) - (S.card : ℤ)) - 1 - 2 * (t.val : ℤ)) = -1 := by omega
          rw [ht0]
        | inr s =>
          dsimp only
          have hz : -1 + ((K.card - S.card : ℕ) : ℤ) = 0 := by omega
          rw [hz, shiftHalfP_zero]
      have hsub : (Matrix.of fun row c =>
            match row with
            | Sum.inl 0 => r (S.orderEmbOfFin rfl (eS (Sum.inl ()))) (jK (eK c))
            | Sum.inl 1 => shiftHalfP hbar (-1) (q (jK (eK c)))
            | Sum.inr x => r (S.orderEmbOfFin rfl (eS (Sum.inr x))) (jK (eK c))) =
          ((Matrix.of fun (u v : Fin K.card) =>
            match eFinS.symm u with
            | Sum.inl _ => shiftHalfP hbar (-1) (q (jK v))
            | Sum.inr s => r (S.orderEmbOfFin rfl s) (jK v)).submatrix eRowS eK).submatrix eSwap2 id := by
        apply Matrix.ext; intro row c
        rcases row with i0 | x
        · fin_cases i0 <;> simp [eRowS, eSwap2]
        · have hsx : eSwap2 (Sum.inr x) = Sum.inr x := rfl
          simp [hsx, eRowS]
      rw [hsub, Matrix.det_permute eSwap2, hsgnSwap2, det_submatrix_perm_eq _ eRowS eK, ← hS_shift] at hdet1
      dsimp only [σS]
      linear_combination hdet1
  rcases hM_det with ⟨εM, hεM⟩
  rcases hIab_det with ⟨εIab, hεIab⟩
  rcases hminor3 Ia (by omega) eIa 0 (by simpa [aI, heI1] using heIa0.symm)
    (fun x => by simpa [aI, heIr x] using (heIar x).symm) with ⟨sA, hA0, hA1⟩
  rcases hminor3 Ib (by omega) eIb 1 (by simpa [aI, heI0] using heIb0.symm)
    (fun x => by simpa [aI, heIr x] using (heIbr x).symm) with ⟨sB, hB0, hB1⟩
  have hdj := desnanot_jacobi_poly M
  rw [hεM, hεIab, hA0, hA1, hB0, hB1] at hdj
  refine ⟨(εM * εIab)⁻¹ * (-(sA * sB)), ?_⟩
  have hinv : (((εM * εIab)⁻¹ : ℤˣ) : Polynomial ℂ) * ((εM : ℤˣ) : Polynomial ℂ) * ((εIab : ℤˣ) : Polynomial ℂ) = 1 := by
    rw [mul_assoc, ← Int.cast_mul, ← Units.val_mul, ← Int.cast_mul, ← Units.val_mul, inv_mul_cancel]; simp
  have hmul := congrArg (fun x => (((εM * εIab)⁻¹ : ℤˣ) : Polynomial ℂ) * x) hdj
  simp only [Units.val_neg, Units.val_mul, Int.cast_neg, Int.cast_mul] at hmul ⊢
  linear_combination hmul - (detKT hbar p q r Iab K * detKT hbar p q r I K) * hinv

-- Core Bosonic QQ-relation for detKT on I when |I| ≥ |K| and |I| ≥ 2!
private theorem detKT_bosonic_I (hbar : ℂ)
    (p q : ℕ → Polynomial ℂ) (r : ℕ → ℕ → Polynomial ℂ)
    (hr : ∀ x y, shiftHalfP hbar (-1) (r x y) - shiftHalfP hbar 1 (r x y) = p x * q y)
    (I K : Finset ℕ) (hge : K.card ≤ I.card) {a b : ℕ}
    (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) :
    ∃ ε : ℤˣ,
      detKT hbar p q r ((I.erase a).erase b) K * detKT hbar p q r I K =
        (ε : Polynomial ℂ) *
          (shiftHalfP hbar 1 (detKT hbar p q r (I.erase a) K) *
           shiftHalfP hbar (-1) (detKT hbar p q r (I.erase b) K) -
           shiftHalfP hbar (-1) (detKT hbar p q r (I.erase a) K) *
           shiftHalfP hbar 1 (detKT hbar p q r (I.erase b) K)) := by
  by_cases hcase1 : K.card + 2 ≤ I.card
  · exact detKT_bosonic_I_case1 hbar p q r hr I K hcase1 ha hb hab
  · by_cases hcase2 : K.card + 1 = I.card
    · exact detKT_bosonic_I_case2 hbar p q r hr I K hcase2 ha hb hab
    · exact detKT_bosonic_I_case3 hbar p q r hr I K (by omega) ha hb hab

-- Symmetry of detKT under swapping (I, K) and (p, q, r^T)
private theorem detKT_swap (hbar : ℂ)
    (p q : ℕ → Polynomial ℂ) (r : ℕ → ℕ → Polynomial ℂ) (I K : Finset ℕ) :
    detKT hbar p q r I K = detKT hbar q p (fun y x => r x y) K I := by
  unfold detKT
  by_cases h1 : K.card ≤ I.card
  · by_cases h2 : I.card ≤ K.card
    · simp only [h1, h2, ↓reduceDIte]
      have heq : I.card = K.card := le_antisymm h2 h1
      unfold detKTGe
      rw [← Matrix.det_transpose]
      rw [← Matrix.det_reindex_self (finCongr heq)]
      congr 1; apply Matrix.ext; intro u v
      simp only [Matrix.reindex_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
                 ktMatGe, Matrix.of_apply, finCongr_symm]
      have hsub1 : (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel h1))).symm (finCongr heq.symm v) = Sum.inr v := by
        apply (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel h1))).injective
        rw [Equiv.apply_symm_apply]; ext; simp [finSumFinEquiv]; omega
      have hsub2 : (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel h2))).symm v = Sum.inr (finCongr heq.symm v) := by
        apply (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel h2))).injective
        rw [Equiv.apply_symm_apply]; ext; simp [finSumFinEquiv]; omega
      have hsub1' : (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel h1))).symm (finCongr heq.symm u) = Sum.inr u := by
        apply (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel h1))).injective
        rw [Equiv.apply_symm_apply]; ext; simp [finSumFinEquiv]; omega
      rw [hsub1', hsub2]
      have hz1 : ((I.card - K.card : ℕ) : ℤ) = 0 := by omega
      have hz2 : ((K.card - I.card : ℕ) : ℤ) = 0 := by omega
      rw [hz1, hz2]
    · simp only [h1, h2, ↓reduceDIte]
      exact (detKTLe_eq_detKTGe_transpose hbar q p (fun y x => r x y)
        (K.orderEmbOfFin rfl) (I.orderEmbOfFin rfl) ((I.card - K.card : ℕ) : ℤ) h1).symm
  · have h2 : I.card ≤ K.card := le_of_not_ge h1
    simp only [h1, h2, ↓reduceDIte]
    exact detKTLe_eq_detKTGe_transpose hbar p q r
      (I.orderEmbOfFin rfl) (K.orderEmbOfFin rfl) ((K.card - I.card : ℕ) : ℤ) h2

private theorem detKT_bosonic_K (hbar : ℂ)
    (p q : ℕ → Polynomial ℂ) (r : ℕ → ℕ → Polynomial ℂ)
    (hr : ∀ x y, shiftHalfP hbar (-1) (r x y) - shiftHalfP hbar 1 (r x y) = p x * q y)
    (I K : Finset ℕ) (hge : I.card ≤ K.card) {i j : ℕ}
    (hi : i ∈ K) (hj : j ∈ K) (hij : i ≠ j) :
    ∃ ε : ℤˣ,
      detKT hbar p q r I ((K.erase i).erase j) * detKT hbar p q r I K =
        (ε : Polynomial ℂ) *
          (shiftHalfP hbar 1 (detKT hbar p q r I (K.erase i)) *
           shiftHalfP hbar (-1) (detKT hbar p q r I (K.erase j)) -
           shiftHalfP hbar (-1) (detKT hbar p q r I (K.erase i)) *
           shiftHalfP hbar 1 (detKT hbar p q r I (K.erase j))) := by
  rw [detKT_swap hbar p q r I ((K.erase i).erase j), detKT_swap hbar p q r I K,
      detKT_swap hbar p q r I (K.erase i), detKT_swap hbar p q r I (K.erase j)]
  exact detKT_bosonic_I hbar q p (fun y x => r x y)
    (fun y x => by rw [hr x y, mul_comm]) K I hge hi hj hij

-- Base cases of detKT: (0,0), (1,0), (0,1), (1,1)
private theorem detKT_empty_empty (hbar : ℂ) (p q : ℕ → Polynomial ℂ) (r : ℕ → ℕ → Polynomial ℂ) :
    detKT hbar p q r ∅ ∅ = 1 := by
  simp [detKT, detKTGe]

private theorem detKT_singleton_empty (hbar : ℂ) (p q : ℕ → Polynomial ℂ) (r : ℕ → ℕ → Polynomial ℂ) (a : ℕ) :
    detKT hbar p q r {a} ∅ = p a := by
  simp only [detKT, Finset.card_singleton, Finset.card_empty, Nat.zero_le, ↓reduceDIte, detKTGe]
  rw [← Matrix.det_reindex_self (finCongr (Finset.card_singleton a)), Matrix.det_unique]
  have ha : ∀ u : Fin ({a} : Finset ℕ).card, ({a} : Finset ℕ).orderEmbOfFin rfl u = a := fun u =>
    Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem _ rfl u)
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, id_eq, ktMatGe, Matrix.of_apply,
             Fin.default_eq_zero]
  split
  · rename_i t _
    have ht0 : t.val = 0 := by have := t.isLt; simp at this; omega
    simp [ha, ht0, shiftHalfP_zero]
  · rename_i v _
    exact Fin.elim0 v

private theorem detKT_empty_singleton (hbar : ℂ) (p q : ℕ → Polynomial ℂ) (r : ℕ → ℕ → Polynomial ℂ) (j : ℕ) :
    detKT hbar p q r ∅ {j} = q j := by
  rw [detKT_swap]
  exact detKT_singleton_empty hbar q p (fun y x => r x y) j

private theorem detKT_singleton_singleton (hbar : ℂ) (p q : ℕ → Polynomial ℂ) (r : ℕ → ℕ → Polynomial ℂ) (a j : ℕ) :
    detKT hbar p q r {a} {j} = r a j := by
  simp only [detKT, Finset.card_singleton, le_refl, ↓reduceDIte, detKTGe]
  rw [← Matrix.det_reindex_self (finCongr (Finset.card_singleton a)), Matrix.det_unique]
  have ha : ∀ u : Fin ({a} : Finset ℕ).card, ({a} : Finset ℕ).orderEmbOfFin rfl u = a := fun u =>
    Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem _ rfl u)
  have hj : ∀ v : Fin ({j} : Finset ℕ).card, ({j} : Finset ℕ).orderEmbOfFin rfl v = j := fun v =>
    Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem _ rfl v)
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, id_eq, ktMatGe, Matrix.of_apply,
             Fin.default_eq_zero]
  split
  · rename_i t _
    exact absurd t.isLt (by simp)
  · rename_i v _
    simp [ha, hj, shiftHalfP_zero]

/-! =======================================================================
    PROOF OF CLAIM 1: POLYNOMIALITY LEMMA (WINGS + N x M RECTANGLE)
    ======================================================================= -/

-- Column height of Young diagram lam at 1-indexed column m: number of rows r < H with m ≤ lam r
private def colHeight (lam : ℕ → ℕ) (H m : ℕ) : ℕ :=
  ((Finset.range H).filter (fun r => m ≤ lam r)).card

private theorem colHeight_spec {lam : ℕ → ℕ} {H : ℕ} (hanti : Antitone lam)
    (hH : ∀ r, H ≤ r → lam r = 0) {m : ℕ} (hm : 1 ≤ m) :
    let h := colHeight lam H m
    h ≤ H ∧ (∀ r, r < h → m ≤ lam r) ∧ lam h < m := by
  intro h
  have hsub : (Finset.range H).filter (fun r => m ≤ lam r) = Finset.range h := by
    -- Downward-closed subset of Finset.range H equals Finset.range of its card!
    have hdown : ∀ r₁ r₂, r₁ ≤ r₂ → r₂ ∈ (Finset.range H).filter (fun r => m ≤ lam r) →
        r₁ ∈ (Finset.range H).filter (fun r => m ≤ lam r) := by
      intro r₁ r₂ hle hr2
      simp only [Finset.mem_filter, Finset.mem_range] at hr2 ⊢
      exact ⟨by omega, le_trans hr2.2 (hanti hle)⟩
    -- Prove every x ∈ S has x < S.card, and S.card ∉ S (actually by Finset.eq_of_subset_of_card_le)
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Finset.mem_range]
      have hsub_x : Finset.range (x + 1) ⊆ (Finset.range H).filter (fun r => m ≤ lam r) := by
        intro y hy; exact hdown y x (by rw [Finset.mem_range] at hy; omega) hx
      have hcard := Finset.card_le_card hsub_x
      rw [Finset.card_range] at hcard
      change x + 1 ≤ h at hcard
      omega
    · simp [h, colHeight]
  have hhH : h ≤ H := by
    have := Finset.card_le_card (Finset.filter_subset (fun r => m ≤ lam r) (Finset.range H))
    simpa [h, colHeight] using this
  refine ⟨hhH, ?_, ?_⟩
  · intro r hr
    have hmem : r ∈ (Finset.range H).filter (fun r => m ≤ lam r) := by rw [hsub]; exact Finset.mem_range.2 hr
    exact (Finset.mem_filter.1 hmem).2
  · by_contra hge
    push_neg at hge
    have hh_lt : h < H := by
      by_contra hHle
      have := hH h (by omega)
      omega
    have hmem : h ∈ (Finset.range H).filter (fun r => m ≤ lam r) :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 hh_lt, hge⟩
    rw [hsub, Finset.mem_range] at hmem
    exact lt_irrefl h hmem

-- Upper wing induction: Q (range N) ((range M).erase j) is polynomial for all j < M!
private theorem upper_wing_poly {lam : ℕ → ℕ} {H : ℕ} (hanti : Antitone lam)
    (hH : ∀ r, H ≤ r → lam r = 0) {hbar : ℂ} (hh : hbar ≠ 0)
    {Q : Finset ℕ → Finset ℕ → RatFunc ℂ}
    (hQ : IsQSystemOn hbar H (lam 0) Q)
    (hbd : ∀ a s, OnYoungBoundary lam a s → Q (Finset.range a) (Finset.range s) = 1)
    {N M : ℕ} (hNM : OnYoungBoundary lam N M) :
    ∀ j : ℕ, j < M → IsPolyR (Q (Finset.range N) ((Finset.range M).erase j)) := by
  have hM_le : M ≤ lam 0 := by
    rcases hNM.1 with ⟨_, hle⟩ | ⟨h0, _⟩ | ⟨ha, _, hle⟩
    · exact hle
    · omega
    · exact le_trans hle (hanti (Nat.zero_le _))
  -- Generalized induction on t (0 ≤ t ≤ M): at height a0 with lam a0 ≤ t and (a0 = 0 ∨ t ≤ lam (a0 - 1)),
  -- for all j < t, Q (range a0) ((range t).erase j) is polynomial!
  have hgen : ∀ (t : ℕ), t ≤ M → ∀ (a0 : ℕ), a0 ≤ H →
      OnYoungBoundary lam a0 t →
      ∀ j : ℕ, j < t → IsPolyR (Q (Finset.range a0) ((Finset.range t).erase j)) := by
    intro t
    induction t with
    | zero => intro _ _ _ _ j hj; omega
    | succ t ih =>
      intro htM a0 ha0H ha0_bd j hj
      have ht1 : 1 ≤ t + 1 := by omega
      rcases colHeight_spec hanti hH ht1 with ⟨hhH, hh_ge, hh_lt⟩
      set h := colHeight lam H (t + 1)
      have ha0_le_h : a0 ≤ h := by
        by_contra hgt
        have h1 : lam (a0 - 1) < t + 1 := lt_of_le_of_lt (hanti (by omega : h ≤ a0 - 1)) hh_lt
        rcases ha0_bd.1 with ⟨ha00, _⟩ | ⟨h0, _⟩ | ⟨_, _, hle⟩
        · omega
        · omega
        · omega
      -- Step 1: Going up column (t+1) from a = a0 to a = h preserves polynomiality downward!
      have hup : ∀ (d : ℕ) (a : ℕ), a + d = h → a0 ≤ a →
          IsPolyR (Q (Finset.range h) ((Finset.range (t + 1)).erase j)) →
          IsPolyR (Q (Finset.range a) ((Finset.range (t + 1)).erase j)) := by
        intro d
        induction d with
        | zero => intro a ha _ hp; rw [show a = h by omega]; exact hp
        | succ d ihd =>
          intro a ha ha0a hp
          have hstep : IsPolyR (Q (Finset.range (a + 1)) ((Finset.range (t + 1)).erase j)) :=
            ihd (a + 1) (by omega) (by omega) hp
          -- Both (a, t+1) and (a+1, t+1) are on the boundary!
          have hbd_a : OnYoungBoundary lam a (t + 1) := by
            refine ⟨?_, le_trans (hanti ha0a) ha0_bd.2⟩
            by_cases ha0 : a = 0
            · left; exact ⟨ha0, by omega⟩
            · right; right; exact ⟨by omega, by omega, hh_ge (a - 1) (by omega)⟩
          have hbd_a1 : OnYoungBoundary lam (a + 1) (t + 1) := by
            refine ⟨?_, le_trans (hanti (by omega : a0 ≤ a + 1)) ha0_bd.2⟩
            right; right; exact ⟨by omega, by omega, hh_ge a (by omega)⟩
          have hQa : Q (Finset.range a) (Finset.range (t + 1)) = 1 := hbd a (t + 1) hbd_a
          have hQa1 : Q (Finset.range (a + 1)) (Finset.range (t + 1)) = 1 := hbd (a + 1) (t + 1) hbd_a1
          -- Fermionic QQ with A = range a, a_idx = a, J = (range (t+1)).erase j, j_idx = j
          have hAsub : insert a (Finset.range a) ⊆ Finset.range H := by
            rw [← Finset.range_add_one]; exact Finset.range_mono (by omega)
          have hJsub : insert j ((Finset.range (t + 1)).erase j) ⊆ Finset.range (lam 0) := by
            rw [Finset.insert_erase (Finset.mem_range.2 hj)]; exact Finset.range_mono (by omega)
          rcases hQ.2.2 (Finset.range a) ((Finset.range (t + 1)).erase j) a j hAsub hJsub
            Finset.notMem_range_self (Finset.notMem_erase j _) with ⟨c, hc, hrel⟩
          rw [← Finset.range_add_one, Finset.insert_erase (Finset.mem_range.2 hj), hQa, hQa1] at hrel
          simp only [map_one, one_mul, mul_one] at hrel
          apply isPolyR_of_shift_sub' hh
          apply isPolyR_of_const_mul hc
          rw [← hrel]
          exact hstep
      apply hup (h - a0) a0 (by omega) (le_refl _)
      -- Step 2: At top a = h of column (t+1):
      have hbd_ht : OnYoungBoundary lam h t := by
        refine ⟨?_, by omega⟩
        by_cases hh0 : h = 0
        · left; exact ⟨hh0, by omega⟩
        · by_cases ht0 : t = 0
          · right; left; exact ⟨ht0, Or.inr (by have := hh_ge (h - 1) (by omega); omega)⟩
          · right; right; exact ⟨by omega, by omega, by have := hh_ge (h - 1) (by omega); omega⟩
      by_cases hjt : j = t
      · -- j = t: (range (t+1)).erase t = range t, which is on the boundary => Q = 1!
        rw [hjt]
        have her : (Finset.range (t + 1)).erase t = Finset.range t := by
          ext x; simp only [Finset.mem_erase, Finset.mem_range]; omega
        rw [her, hbd h t hbd_ht]
        exact isPolyR_one
      · -- j < t: Bosonic-2 QQ on fermionic indices {j, t} with A = range h, J = (range t).erase j!
        have hjlt : j < t := by omega
        have hbd_ht1 : OnYoungBoundary lam h (t + 1) := by
          refine ⟨?_, by omega⟩
          by_cases hh0 : h = 0
          · left; exact ⟨hh0, by omega⟩
          · right; right; exact ⟨by omega, by omega, hh_ge (h - 1) (by omega)⟩
        have hQht1 : Q (Finset.range h) (Finset.range (t + 1)) = 1 := hbd h (t + 1) hbd_ht1
        have hQht : Q (Finset.range h) (Finset.range t) = 1 := hbd h t hbd_ht
        have hAsub : Finset.range h ⊆ Finset.range H := Finset.range_mono hhH
        have hins_jt : insert j (insert t ((Finset.range t).erase j)) = Finset.range (t + 1) := by
          ext x; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_range]; omega
        have hins_t : insert t ((Finset.range t).erase j) = (Finset.range (t + 1)).erase j := by
          ext x; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_range]; omega
        have hins_j : insert j ((Finset.range t).erase j) = Finset.range t :=
          Finset.insert_erase (Finset.mem_range.2 hjlt)
        have hJsub : insert j (insert t ((Finset.range t).erase j)) ⊆ Finset.range (lam 0) := by
          rw [hins_jt]; exact Finset.range_mono (by omega)
        rcases hQ.2.1 (Finset.range h) ((Finset.range t).erase j) j t hAsub hJsub
          (Finset.notMem_erase j _) (fun hm => by simp [Finset.mem_erase, Finset.mem_range] at hm)
          (by omega) with ⟨c, hc, hrel⟩
        rw [hins_jt, hins_j, hins_t, hQht1, hQht] at hrel
        simp only [map_one, one_mul, mul_one] at hrel
        apply isPolyR_of_shift_sub' hh
        apply isPolyR_of_const_mul hc
        rw [← hrel]
        exact ih (by omega) h hhH hbd_ht j hjlt
  have hNH : N ≤ H := by
    by_contra hgt
    have := hH (N - 1) (by omega)
    rcases hNM.1 with ⟨hN0, _⟩ | ⟨_, hN0 | hpos⟩ | ⟨_, _, hle⟩ <;> omega
  exact hgen M (le_refl M) N hNH hNM

-- Transpose a Young diagram lam to lam'(c) = colHeight lam H (c + 1)!
private def transposeDiagram (lam : ℕ → ℕ) (H : ℕ) (c : ℕ) : ℕ :=
  colHeight lam H (c + 1)

private theorem transpose_antitone (lam : ℕ → ℕ) (H : ℕ) : Antitone (transposeDiagram lam H) := by
  intro c₁ c₂ hle
  dsimp only [transposeDiagram, colHeight]
  apply Finset.card_le_card
  intro r hr
  simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
  exact ⟨hr.1, by omega⟩

private theorem transpose_zero {lam : ℕ → ℕ} {H : ℕ} (hanti : Antitone lam)
    (c : ℕ) (hc : lam 0 ≤ c) : transposeDiagram lam H c = 0 := by
  simp only [transposeDiagram, colHeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r _
  have : lam r ≤ lam 0 := hanti (Nat.zero_le r)
  omega

private theorem transpose_onBoundary {lam : ℕ → ℕ} {H : ℕ} (hanti : Antitone lam)
    (hH : ∀ r, H ≤ r → lam r = 0) {a s : ℕ} :
    OnYoungBoundary (transposeDiagram lam H) s a ↔ OnYoungBoundary lam a s := by
  constructor
  · rintro ⟨hin, hle⟩
    have haH : a ≤ H := by
      rcases hin with ⟨_, h⟩ | ⟨_, h | h⟩ | ⟨_, _, h⟩
      · exact le_trans h (colHeight_spec hanti hH (by omega)).1
      · omega
      · omega
      · exact le_trans h (colHeight_spec hanti hH (by omega)).1
    have hlam_a : lam a ≤ s := by
      by_contra hgt
      push_neg at hgt
      have ha_lt_H : a < H := by by_contra hge; have := hH a (by omega); omega
      have hmem : a ∈ (Finset.range H).filter (fun r => s + 1 ≤ lam r) :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 ha_lt_H, by omega⟩
      have hspec := colHeight_spec hanti hH (m := s + 1) (by omega)
      -- a < colHeight lam H (s + 1) = transposeDiagram lam H s ≤ a, contradiction!
      have hsub : Finset.range (a + 1) ⊆ (Finset.range H).filter (fun r => s + 1 ≤ lam r) := by
        intro r hr; rw [Finset.mem_range] at hr
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), le_trans (by omega) (hanti (by omega : r ≤ a))⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_range] at hc
      change a + 1 ≤ transposeDiagram lam H s at hc
      omega
    refine ⟨?_, hlam_a⟩
    rcases hin with ⟨hs0, hle0⟩ | ⟨ha0, hrest⟩ | ⟨hspos, hapos, hle1⟩
    · subst hs0
      by_cases ha0 : a = 0
      · left; exact ⟨ha0, Nat.zero_le _⟩
      · right; left; refine ⟨rfl, Or.inr ?_⟩
        have hspec := colHeight_spec hanti hH (m := 1) (by omega)
        have : 1 ≤ lam (a - 1) := hspec.2.1 (a - 1) (by change a - 1 < transposeDiagram lam H 0; omega)
        omega
    · subst ha0
      left; refine ⟨rfl, ?_⟩
      rcases hrest with rfl | hpos
      · exact Nat.zero_le _
      · by_contra hgt; push_neg at hgt
        have := transpose_zero (H := H) hanti (s - 1) (by omega)
        omega
    · right; right
      refine ⟨hapos, hspos, ?_⟩
      have hspec := colHeight_spec hanti hH (m := s) (by omega)
      have hlt : a - 1 < colHeight lam H s := by
        change a ≤ colHeight lam H (s - 1 + 1) at hle1
        have : s - 1 + 1 = s := by omega
        rw [this] at hle1; omega
      exact hspec.2.1 (a - 1) hlt
  · rintro ⟨hin, hle⟩
    have htr_le : transposeDiagram lam H s ≤ a := by
      have hspec := colHeight_spec hanti hH (m := s + 1) (by omega)
      by_contra hgt; push_neg at hgt
      have := hspec.2.1 a hgt
      omega
    refine ⟨?_, htr_le⟩
    rcases hin with ⟨ha0, hle0⟩ | ⟨hs0, hrest⟩ | ⟨hapos, hspos, hle1⟩
    · subst ha0
      by_cases hs0 : s = 0
      · left; exact ⟨hs0, Nat.zero_le _⟩
      · right; left; refine ⟨rfl, Or.inr ?_⟩
        have h0H : 0 < H := by by_contra h0; have := hH 0 (by omega); omega
        have hmem : 0 ∈ (Finset.range H).filter (fun r => s ≤ lam r) :=
          Finset.mem_filter.2 ⟨Finset.mem_range.2 h0H, hle0⟩
        have hpos := Finset.card_pos.2 ⟨0, hmem⟩
        have : s - 1 + 1 = s := by omega
        change 0 < colHeight lam H (s - 1 + 1); rw [this]; exact hpos
    · subst hs0
      left; refine ⟨rfl, ?_⟩
      rcases hrest with rfl | hpos
      · exact Nat.zero_le _
      · have hsub : Finset.range a ⊆ (Finset.range H).filter (fun r => 1 ≤ lam r) := by
          intro r hr; rw [Finset.mem_range] at hr
          have haH : a - 1 < H := by by_contra hge; have := hH (a - 1) (by omega); omega
          exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), le_trans (by omega) (hanti (by omega : r ≤ a - 1))⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_range] at hc
        exact hc
    · right; right
      refine ⟨hspos, hapos, ?_⟩
      have hsub : Finset.range a ⊆ (Finset.range H).filter (fun r => s ≤ lam r) := by
        intro r hr; rw [Finset.mem_range] at hr
        have haH : a - 1 < H := by by_contra hge; have := hH (a - 1) (by omega); omega
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), le_trans hle1 (hanti (by omega : r ≤ a - 1))⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_range] at hc
      have : s - 1 + 1 = s := by omega
      change a ≤ colHeight lam H (s - 1 + 1); rw [this]; exact hc

-- Right wing induction via transpose!
private theorem right_wing_poly {lam : ℕ → ℕ} {H : ℕ} (hanti : Antitone lam)
    (hH : ∀ r, H ≤ r → lam r = 0) {hbar : ℂ} (hh : hbar ≠ 0)
    {Q : Finset ℕ → Finset ℕ → RatFunc ℂ}
    (hQ : IsQSystemOn hbar H (lam 0) Q)
    (hbd : ∀ a s, OnYoungBoundary lam a s → Q (Finset.range a) (Finset.range s) = 1)
    {N M : ℕ} (hNM : OnYoungBoundary lam N M) :
    ∀ a : ℕ, a < N → IsPolyR (Q ((Finset.range N).erase a) (Finset.range M)) := by
  let lam' := transposeDiagram lam H
  let Q' : Finset ℕ → Finset ℕ → RatFunc ℂ := fun J A => Q A J
  have hlam'_0 : lam' 0 ≤ H := (colHeight_spec hanti hH (m := 1) (by omega)).1
  have hQ' : IsQSystemOn hbar (lam 0) (lam' 0) Q' := by
    refine ⟨?_, ?_, ?_⟩
    · intro J A i j hJ hA hi hj hij
      exact hQ.2.1 A J i j (hA.trans (Finset.range_mono hlam'_0)) hJ hi hj hij
    · intro J A a b hJ hA ha hb hab
      exact hQ.1 A J a b (hA.trans (Finset.range_mono hlam'_0)) hJ ha hb hab
    · intro J A j a hJ hA hj ha
      rcases hQ.2.2 A J a j (hA.trans (Finset.range_mono hlam'_0)) hJ ha hj with ⟨c, hc, hrel⟩
      exact ⟨c, hc, by simpa [Q', mul_comm] using hrel⟩
  have hbd' : ∀ s a, OnYoungBoundary lam' s a → Q' (Finset.range s) (Finset.range a) = 1 :=
    fun s a h => hbd a s ((transpose_onBoundary hanti hH).1 h)
  have hMN' : OnYoungBoundary lam' M N := (transpose_onBoundary hanti hH).2 hNM
  exact upper_wing_poly (transpose_antitone lam H) (transpose_zero hanti) hh hQ' hbd' hMN'

/-! =======================================================================
    AUTOMATIC NON-VANISHING OF KAZAKOV-TSUBOI DETERMINANTS
    ======================================================================= -/

private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private theorem eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (z : ℂ) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

private theorem coeff_shiftP (δ : ℂ) (q : Polynomial ℂ) (k : ℕ) :
    (shiftP δ q).coeff k =
      ∑ i ∈ Finset.range (q.natDegree + 1),
        if k ≤ i then q.coeff i * (i.choose k : ℂ) * δ ^ (i - k) else 0 := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow q]
  change (shiftPRingHom δ (∑ i ∈ Finset.range (q.natDegree + 1),
    Polynomial.C (q.coeff i) * Polynomial.X ^ i)).coeff k = _
  rw [map_sum, coeff_finset_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h1 : shiftPRingHom δ (Polynomial.C (q.coeff i) * Polynomial.X ^ i) =
      Polynomial.C (q.coeff i) * (Polynomial.X + Polynomial.C δ) ^ i := by
    change shiftP δ (Polynomial.C (q.coeff i) * Polynomial.X ^ i) = _
    simp [shiftP, Polynomial.mul_comp, Polynomial.pow_comp]
  rw [h1, Polynomial.coeff_C_mul, add_pow, coeff_finset_sum]
  have h2 : (∑ j ∈ Finset.range (i + 1),
      (Polynomial.X ^ j * Polynomial.C δ ^ (i - j) * (i.choose j : Polynomial ℂ)).coeff k) =
      if k ≤ i then (i.choose k : ℂ) * δ ^ (i - k) else 0 := by
    have hterm : ∀ j ∈ Finset.range (i + 1),
        (Polynomial.X ^ j * Polynomial.C δ ^ (i - j) * (i.choose j : Polynomial ℂ)).coeff k =
          if j = k then (i.choose j : ℂ) * δ ^ (i - j) else 0 := by
      intro j _
      rw [← map_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul, mul_comm (Polynomial.X ^ j),
          Polynomial.coeff_C_mul_X_pow]
      by_cases hjk : k = j
      · subst hjk; simp [mul_comm]
      · simp [hjk, Ne.symm hjk]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hki : k ≤ i
    · have hkmem : k ∈ Finset.range (i + 1) := Finset.mem_range.2 (by omega)
      simp [hki, hkmem]
    · have hkmem : k ∉ Finset.range (i + 1) := by simp only [Finset.mem_range]; omega
      simp [hki, hkmem]
  rw [h2]
  split_ifs <;> ring

private theorem shiftP_natDegree (δ : ℂ) (q : Polynomial ℂ) :
    (shiftP δ q).natDegree = q.natDegree := by
  have hle : ∀ (δ' : ℂ) (p : Polynomial ℂ), (shiftP δ' p).natDegree ≤ p.natDegree := by
    intro δ' p
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_shiftP]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    split_ifs with hki
    · omega
    · rfl
  apply le_antisymm (hle δ q)
  have hback := hle (-δ) (shiftP δ q)
  rw [shiftP_comp, neg_add_cancel, shiftP_zero_shift] at hback
  exact hback

private theorem shiftP_leadingCoeff (δ : ℂ) (q : Polynomial ℂ) :
    (shiftP δ q).leadingCoeff = q.leadingCoeff := by
  simp only [Polynomial.leadingCoeff, shiftP_natDegree, coeff_shiftP]
  rw [Finset.sum_range_succ]
  have h0 : ∑ i ∈ Finset.range q.natDegree,
      (if q.natDegree ≤ i then q.coeff i * (i.choose q.natDegree : ℂ) * δ ^ (i - q.natDegree) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    have hnot : ¬ q.natDegree ≤ i := by omega
    simp [hnot]
  rw [h0, zero_add]
  simp

private theorem shiftP_sub_leading {hbar : ℂ} (hh : hbar ≠ 0) {p q : Polynomial ℂ} (hp : p ≠ 0)
    (heq : shiftP (-(hbar / 2)) q - shiftP (hbar / 2) q = p) :
    q ≠ 0 ∧ q.natDegree = p.natDegree + 1 ∧
      p.leadingCoeff = -(((p.natDegree + 1 : ℕ) : ℂ)) * hbar * q.leadingCoeff := by
  have hq0 : q ≠ 0 := by
    intro h0; subst h0; simp [shiftP] at heq; exact hp heq.symm
  have hq_pos : 1 ≤ q.natDegree := by
    by_contra hlt
    have h0 : q.natDegree = 0 := by omega
    have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    rw [hqC] at heq
    simp [shiftP] at heq
    exact hp heq.symm
  set d := q.natDegree
  have hcoeff_ge : ∀ k, d ≤ k → p.coeff k = 0 := by
    intro k hk
    rw [← heq, Polynomial.coeff_sub]
    by_cases hkeq : k = d
    · subst hkeq
      have h1 : (shiftP (-(hbar / 2)) q).coeff d = q.leadingCoeff := by
        have h := shiftP_leadingCoeff (-(hbar / 2)) q
        rw [Polynomial.leadingCoeff, shiftP_natDegree] at h
        exact h
      have h2 : (shiftP (hbar / 2) q).coeff d = q.leadingCoeff := by
        have h := shiftP_leadingCoeff (hbar / 2) q
        rw [Polynomial.leadingCoeff, shiftP_natDegree] at h
        exact h
      rw [h1, h2, sub_self]
    · have hgt : d < k := by omega
      have h1 : (shiftP (-(hbar / 2)) q).coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [shiftP_natDegree]; exact hgt)
      have h2 : (shiftP (hbar / 2) q).coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [shiftP_natDegree]; exact hgt)
      rw [h1, h2, sub_self]
  have hcoeff_prev : p.coeff (d - 1) = -((d : ℂ)) * hbar * q.leadingCoeff := by
    rw [← heq, Polynomial.coeff_sub, coeff_shiftP, coeff_shiftP]
    have hsum : ∀ δ : ℂ,
        (∑ i ∈ Finset.range (d + 1),
          if d - 1 ≤ i then q.coeff i * (i.choose (d - 1) : ℂ) * δ ^ (i - (d - 1)) else 0) =
        q.coeff (d - 1) + q.coeff d * (d : ℂ) * δ := by
      intro δ
      set d' := d - 1
      have hd1 : d = d' + 1 := by omega
      have hrng : Finset.range (d + 1) = Finset.range (d' + 1 + 1) := by rw [hd1]
      rw [hrng, Finset.sum_range_succ, Finset.sum_range_succ]
      have hpre : ∑ i ∈ Finset.range d',
          (if d' ≤ i then q.coeff i * (i.choose d' : ℂ) * δ ^ (i - d') else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi; rw [Finset.mem_range] at hi
        have hnot : ¬ d' ≤ i := by omega
        simp [hnot]
      rw [hpre, zero_add]
      have hch1 : d'.choose d' = 1 := Nat.choose_self d'
      have hch2 : (d' + 1).choose d' = d := by
        rw [← hd1, ← Nat.choose_symm (by omega : d' ≤ d), show d - d' = 1 by omega,
            Nat.choose_one_right]
      have hsub1 : d' + 1 - d' = 1 := by omega
      have hle1 : d' ≤ d' + 1 := by omega
      rw [if_pos (le_refl d'), if_pos hle1, hch1, hch2, Nat.sub_self, hsub1, ← hd1]
      simp
    rw [hsum (-(hbar / 2)), hsum (hbar / 2)]
    change (q.coeff (d - 1) + q.leadingCoeff * (d : ℂ) * -(hbar / 2)) -
        (q.coeff (d - 1) + q.leadingCoeff * (d : ℂ) * (hbar / 2)) = _
    ring
  have hcoeff_prev_ne : p.coeff (d - 1) ≠ 0 := by
    rw [hcoeff_prev]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 (Nat.cast_ne_zero.2 (by omega))) hh)
      (Polynomial.leadingCoeff_ne_zero.2 hq0)
  have hp_deg : p.natDegree = d - 1 := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk; exact hcoeff_ge k (by omega)
    · exact Polynomial.le_natDegree_of_ne_zero hcoeff_prev_ne
  refine ⟨hq0, by omega, ?_⟩
  have hdd : d - 1 + 1 = d := by omega
  rw [Polynomial.leadingCoeff, hp_deg, hcoeff_prev, hdd]

private theorem isPolyR_of_shift_sub'_deg {hbar c : ℂ} (hh : hbar ≠ 0) (hc : c ≠ 0)
    {f g : RatFunc ℂ} {p : Polynomial ℂ} (hp0 : p ≠ 0)
    (hf : f = algebraMap (Polynomial ℂ) (RatFunc ℂ) p)
    (hrel : f = constR c * (shiftR (-(hbar / 2)) g - shiftR (hbar / 2) g)) :
    ∃ q : Polynomial ℂ, g = algebraMap (Polynomial ℂ) (RatFunc ℂ) q ∧
      q ≠ 0 ∧ q.natDegree = p.natDegree + 1 := by
  have hg_poly : IsPolyR g := by
    apply isPolyR_of_shift_sub' hh
    apply isPolyR_of_const_mul hc
    rw [← hrel, hf]; exact ⟨p, rfl⟩
  rcases hg_poly with ⟨q, hq⟩
  have hpeq : shiftP (-(hbar / 2)) q - shiftP (hbar / 2) q = Polynomial.C c⁻¹ * p := by
    apply IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
    simp only [map_sub, map_mul, ← shiftR_algebraMap, ← hq]
    have h1 := congrArg (constR c⁻¹ * ·) hrel
    dsimp only [constR] at h1
    rw [hf, ← mul_assoc, ← map_mul (algebraMap (Polynomial ℂ) (RatFunc ℂ)) (Polynomial.C c⁻¹) (Polynomial.C c),
        ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1, map_one, one_mul] at h1
    exact h1.symm
  have hcp_ne : Polynomial.C c⁻¹ * p ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.2 (inv_ne_zero hc)) hp0
  rcases shiftP_sub_leading hh hcp_ne hpeq with ⟨hq0, hqdeg, _⟩
  have hcp_deg : (Polynomial.C c⁻¹ * p).natDegree = p.natDegree := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hc)]
  exact ⟨q, hq, hq0, by omega⟩

-- Upper wing with exact degree formula!
private theorem upper_wing_poly_deg {lam : ℕ → ℕ} {H : ℕ} (hanti : Antitone lam)
    (hH : ∀ r, H ≤ r → lam r = 0) {hbar : ℂ} (hh : hbar ≠ 0)
    {Q : Finset ℕ → Finset ℕ → RatFunc ℂ}
    (hQ : IsQSystemOn hbar H (lam 0) Q)
    (hbd : ∀ a s, OnYoungBoundary lam a s → Q (Finset.range a) (Finset.range s) = 1)
    {N M : ℕ} (hNM : OnYoungBoundary lam N M) :
    ∀ j : ℕ, j < M →
      ∃ q : Polynomial ℂ, Q (Finset.range N) ((Finset.range M).erase j) =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) q ∧
        q ≠ 0 ∧ q.natDegree = (colHeight lam H (j + 1) - N) + (M - 1 - j) := by
  have hM_le : M ≤ lam 0 := by
    rcases hNM.1 with ⟨_, hle⟩ | ⟨h0, _⟩ | ⟨_, _, hle⟩
    · exact hle
    · omega
    · exact le_trans hle (hanti (Nat.zero_le _))
  have hcol_anti : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → colHeight lam H m₂ ≤ colHeight lam H m₁ := by
    intro m₁ m₂ hm
    apply Finset.card_le_card
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
    exact ⟨hr.1, le_trans hm hr.2⟩
  have hgen : ∀ (t : ℕ), t ≤ M → ∀ (a0 : ℕ), a0 ≤ H →
      OnYoungBoundary lam a0 t →
      ∀ j : ℕ, j < t →
        ∃ q : Polynomial ℂ, Q (Finset.range a0) ((Finset.range t).erase j) =
          algebraMap (Polynomial ℂ) (RatFunc ℂ) q ∧
          q ≠ 0 ∧ q.natDegree = (colHeight lam H (j + 1) - a0) + (t - 1 - j) := by
    intro t
    induction t with
    | zero => intro _ _ _ _ j hj; omega
    | succ t ih =>
      intro htM a0 ha0H ha0_bd j hj
      have ht1 : 1 ≤ t + 1 := by omega
      rcases colHeight_spec hanti hH ht1 with ⟨hhH, hh_ge, hh_lt⟩
      set h := colHeight lam H (t + 1)
      have ha0_le_h : a0 ≤ h := by
        by_contra hgt
        have h1 : lam (a0 - 1) < t + 1 := lt_of_le_of_lt (hanti (by omega : h ≤ a0 - 1)) hh_lt
        rcases ha0_bd.1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
      have hup : ∀ (d : ℕ) (a : ℕ), a + d = h → a0 ≤ a →
          (∃ q : Polynomial ℂ, Q (Finset.range h) ((Finset.range (t + 1)).erase j) =
            algebraMap (Polynomial ℂ) (RatFunc ℂ) q ∧
            q ≠ 0 ∧ q.natDegree = (colHeight lam H (j + 1) - h) + (t - j)) →
          ∃ q : Polynomial ℂ, Q (Finset.range a) ((Finset.range (t + 1)).erase j) =
            algebraMap (Polynomial ℂ) (RatFunc ℂ) q ∧
            q ≠ 0 ∧ q.natDegree = (colHeight lam H (j + 1) - a) + (t - j) := by
        intro d
        induction d with
        | zero => intro a ha _ hp; rw [show a = h by omega]; exact hp
        | succ d ihd =>
          intro a ha ha0a hp
          rcases ihd (a + 1) (by omega) (by omega) hp with ⟨q1, hq1_eq, hq1_ne, hq1_deg⟩
          have hbd_a : OnYoungBoundary lam a (t + 1) := by
            refine ⟨?_, le_trans (hanti ha0a) ha0_bd.2⟩
            by_cases ha0 : a = 0
            · left; exact ⟨ha0, by omega⟩
            · right; right; exact ⟨by omega, by omega, hh_ge (a - 1) (by omega)⟩
          have hbd_a1 : OnYoungBoundary lam (a + 1) (t + 1) := by
            refine ⟨?_, le_trans (hanti (by omega : a0 ≤ a + 1)) ha0_bd.2⟩
            right; right; exact ⟨by omega, by omega, hh_ge a (by omega)⟩
          have hQa : Q (Finset.range a) (Finset.range (t + 1)) = 1 := hbd a (t + 1) hbd_a
          have hQa1 : Q (Finset.range (a + 1)) (Finset.range (t + 1)) = 1 := hbd (a + 1) (t + 1) hbd_a1
          have hAsub : insert a (Finset.range a) ⊆ Finset.range H := by
            rw [← Finset.range_add_one]; exact Finset.range_mono (by omega)
          have hJsub : insert j ((Finset.range (t + 1)).erase j) ⊆ Finset.range (lam 0) := by
            rw [Finset.insert_erase (Finset.mem_range.2 hj)]; exact Finset.range_mono (by omega)
          rcases hQ.2.2 (Finset.range a) ((Finset.range (t + 1)).erase j) a j hAsub hJsub
            Finset.notMem_range_self (Finset.notMem_erase j _) with ⟨c, hc, hrel⟩
          rw [← Finset.range_add_one, Finset.insert_erase (Finset.mem_range.2 hj), hQa, hQa1] at hrel
          simp only [map_one, one_mul, mul_one] at hrel
          rcases isPolyR_of_shift_sub'_deg hh hc hq1_ne hq1_eq hrel with ⟨q0, hq0_eq, hq0_ne, hq0_deg⟩
          have hh_le_hj : h ≤ colHeight lam H (j + 1) := hcol_anti (by omega)
          refine ⟨q0, hq0_eq, hq0_ne, ?_⟩
          omega
      have htop : ∃ q : Polynomial ℂ, Q (Finset.range h) ((Finset.range (t + 1)).erase j) =
          algebraMap (Polynomial ℂ) (RatFunc ℂ) q ∧
          q ≠ 0 ∧ q.natDegree = (colHeight lam H (j + 1) - h) + (t - j) := by
        have hbd_ht : OnYoungBoundary lam h t := by
          refine ⟨?_, by omega⟩
          by_cases hh0 : h = 0
          · left; exact ⟨hh0, by omega⟩
          · by_cases ht0 : t = 0
            · right; left; exact ⟨ht0, Or.inr (by have := hh_ge (h - 1) (by omega); omega)⟩
            · right; right; exact ⟨by omega, by omega, by have := hh_ge (h - 1) (by omega); omega⟩
        by_cases hjt : j = t
        · subst hjt
          have her : (Finset.range (j + 1)).erase j = Finset.range j := by
            ext x; simp only [Finset.mem_erase, Finset.mem_range]; omega
          rw [her, hbd h j hbd_ht]
          refine ⟨1, by simp, one_ne_zero, ?_⟩
          simp [h]
        · have hjlt : j < t := by omega
          have hbd_ht1 : OnYoungBoundary lam h (t + 1) := by
            refine ⟨?_, by omega⟩
            by_cases hh0 : h = 0
            · left; exact ⟨hh0, by omega⟩
            · right; right; exact ⟨by omega, by omega, hh_ge (h - 1) (by omega)⟩
          have hQht1 : Q (Finset.range h) (Finset.range (t + 1)) = 1 := hbd h (t + 1) hbd_ht1
          have hQht : Q (Finset.range h) (Finset.range t) = 1 := hbd h t hbd_ht
          have hAsub : Finset.range h ⊆ Finset.range H := Finset.range_mono hhH
          have hins_jt : insert j (insert t ((Finset.range t).erase j)) = Finset.range (t + 1) := by
            ext x; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_range]; omega
          have hins_t : insert t ((Finset.range t).erase j) = (Finset.range (t + 1)).erase j := by
            ext x; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_range]; omega
          have hins_j : insert j ((Finset.range t).erase j) = Finset.range t :=
            Finset.insert_erase (Finset.mem_range.2 hjlt)
          have hJsub : insert j (insert t ((Finset.range t).erase j)) ⊆ Finset.range (lam 0) := by
            rw [hins_jt]; exact Finset.range_mono (by omega)
          rcases hQ.2.1 (Finset.range h) ((Finset.range t).erase j) j t hAsub hJsub
            (Finset.notMem_erase j _) (fun hm => by simp [Finset.mem_erase, Finset.mem_range] at hm)
            (by omega) with ⟨c, hc, hrel⟩
          rw [hins_jt, hins_j, hins_t, hQht1, hQht] at hrel
          simp only [map_one, one_mul, mul_one] at hrel
          rcases ih (by omega) h hhH hbd_ht j hjlt with ⟨qprev, hqprev_eq, hqprev_ne, hqprev_deg⟩
          rcases isPolyR_of_shift_sub'_deg hh hc hqprev_ne hqprev_eq hrel with ⟨qtop, hqtop_eq, hqtop_ne, hqtop_deg⟩
          exact ⟨qtop, hqtop_eq, hqtop_ne, by omega⟩
      simpa [show t + 1 - 1 - j = t - j by omega] using hup (h - a0) a0 (by omega) (le_refl _) htop
  have hNH : N ≤ H := by
    by_contra hgt
    have := hH (N - 1) (by omega)
    rcases hNM.1 with ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _, _⟩ <;> omega
  exact hgen M (le_refl M) N hNH hNM

private theorem right_wing_poly_deg {lam : ℕ → ℕ} {H : ℕ} (hanti : Antitone lam)
    (hH : ∀ r, H ≤ r → lam r = 0) {hbar : ℂ} (hh : hbar ≠ 0)
    {Q : Finset ℕ → Finset ℕ → RatFunc ℂ}
    (hQ : IsQSystemOn hbar H (lam 0) Q)
    (hbd : ∀ a s, OnYoungBoundary lam a s → Q (Finset.range a) (Finset.range s) = 1)
    {N M : ℕ} (hNM : OnYoungBoundary lam N M) :
    ∀ a : ℕ, a < N →
      ∃ p : Polynomial ℂ, Q ((Finset.range N).erase a) (Finset.range M) =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) p ∧
        p ≠ 0 ∧ p.natDegree = (colHeight (transposeDiagram lam H) (lam 0) (a + 1) - M) + (N - 1 - a) := by
  let lam' := transposeDiagram lam H
  let Q' : Finset ℕ → Finset ℕ → RatFunc ℂ := fun J A => Q A J
  have hlam'_0 : lam' 0 ≤ H := (colHeight_spec hanti hH (m := 1) (by omega)).1
  have hQ' : IsQSystemOn hbar (lam 0) (lam' 0) Q' := by
    refine ⟨?_, ?_, ?_⟩
    · intro J A i j hJ hA hi hj hij
      exact hQ.2.1 A J i j (hA.trans (Finset.range_mono hlam'_0)) hJ hi hj hij
    · intro J A a b hJ hA ha hb hab
      exact hQ.1 A J a b (hA.trans (Finset.range_mono hlam'_0)) hJ ha hb hab
    · intro J A j a hJ hA hj ha
      rcases hQ.2.2 A J a j (hA.trans (Finset.range_mono hlam'_0)) hJ ha hj with ⟨c, hc, hrel⟩
      exact ⟨c, hc, by simpa [Q', mul_comm] using hrel⟩
  have hbd' : ∀ s a, OnYoungBoundary lam' s a → Q' (Finset.range s) (Finset.range a) = 1 :=
    fun s a h => hbd a s ((transpose_onBoundary hanti hH).1 h)
  have hMN' : OnYoungBoundary lam' M N := (transpose_onBoundary hanti hH).2 hNM
  exact upper_wing_poly_deg (transpose_antitone lam H) (transpose_zero hanti) hh hQ' hbd' hMN'

private theorem coeff_prod_eq_prod_coeff {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℂ) (w : ι → ℕ)
    (hdeg : ∀ i ∈ s, ∀ n, w i < n → (f i).coeff n = 0) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, w i) = ∏ i ∈ s, (f i).coeff (w i) ∧
    (∀ n, ∑ i ∈ s, w i < n → (∏ i ∈ s, f i).coeff n = 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun n hn => ?_⟩
    simp at hn
    rw [Finset.prod_empty, Polynomial.coeff_one]; simp [show n ≠ 0 by omega]
  | insert a s ha ih =>
    rcases ih (fun i hi => hdeg i (Finset.mem_insert_of_mem hi)) with ⟨hprod, hzero⟩
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have hmul : ∀ (p q : Polynomial ℂ) (wp wq : ℕ),
        (∀ n, wp < n → p.coeff n = 0) → (∀ n, wq < n → q.coeff n = 0) →
        (p * q).coeff (wp + wq) = p.coeff wp * q.coeff wq ∧
        (∀ n, wp + wq < n → (p * q).coeff n = 0) := by
      intro p q wp wq hp hq
      constructor
      · rw [Polynomial.coeff_mul]
        rw [Finset.sum_eq_single (wp, wq)]
        · intro x hx hne
          rw [Finset.mem_antidiagonal] at hx
          by_cases h1 : wp < x.1
          · rw [hp x.1 h1, zero_mul]
          · have h2 : wq < x.2 := by
              by_contra hle; apply hne; ext <;> omega
            rw [hq x.2 h2, mul_zero]
        · intro hnot
          exfalso; apply hnot; exact Finset.mem_antidiagonal.2 rfl
      · intro n hn
        rw [Polynomial.coeff_mul]
        apply Finset.sum_eq_zero
        intro x hx
        rw [Finset.mem_antidiagonal] at hx
        by_cases h1 : wp < x.1
        · rw [hp x.1 h1, zero_mul]
        · rw [hq x.2 (by omega), mul_zero]
    rcases hmul (f a) (∏ i ∈ s, f i) (w a) (∑ i ∈ s, w i)
      (hdeg a (Finset.mem_insert_self a s)) hzero with ⟨h1, h2⟩
    exact ⟨by rw [h1, hprod], h2⟩

private noncomputable def choosePoly (s : ℕ) : Polynomial ℂ :=
  Polynomial.C ((s.factorial : ℂ)⁻¹) * ∏ r ∈ Finset.range s, (Polynomial.X - Polynomial.C (r : ℂ))

private theorem eval_choosePoly (s n : ℕ) :
    (choosePoly s).eval (n : ℂ) = (n.choose s : ℂ) := by
  simp only [choosePoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
             Polynomial.eval_sub, Polynomial.eval_X]
  have hprod : ∏ r ∈ Finset.range s, ((n : ℂ) - (r : ℂ)) = (n.descFactorial s : ℂ) := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, Nat.cast_mul]
      by_cases hns : n < s
      · have h0 : n.descFactorial s = 0 := Nat.descFactorial_eq_zero_iff_lt.2 hns
        simp [h0]
      · rw [Nat.cast_sub (by omega)]; ring
  have hfac_ne : (s.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero s)
  rw [hprod, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc,
      inv_mul_cancel₀ hfac_ne, one_mul]

private theorem coeff_choosePoly_eq_zero {s k : ℕ} (h : s < k) :
    (choosePoly s).coeff k = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have hle : (choosePoly s).natDegree ≤ s := by
    unfold choosePoly
    calc (Polynomial.C ((s.factorial : ℂ)⁻¹) *
            ∏ r ∈ Finset.range s, (Polynomial.X - Polynomial.C (r : ℂ))).natDegree
        ≤ (∏ r ∈ Finset.range s, (Polynomial.X - Polynomial.C (r : ℂ))).natDegree :=
          Polynomial.natDegree_C_mul_le _ _
      _ ≤ ∑ r ∈ Finset.range s, (Polynomial.X - Polynomial.C (r : ℂ)).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ = s := by
          have : ∀ r ∈ Finset.range s, (Polynomial.X - Polynomial.C (r : ℂ)).natDegree = 1 :=
            fun r _ => Polynomial.natDegree_X_sub_C (r : ℂ)
          rw [Finset.sum_congr rfl this]; simp
  omega

private theorem coeff_choosePoly_self (s : ℕ) :
    (choosePoly s).coeff s = (s.factorial : ℂ)⁻¹ := by
  have hdeg : (∏ r ∈ Finset.range s, (Polynomial.X - Polynomial.C (r : ℂ))).natDegree = s := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Finset.prod_range_succ]
      have hm1 : (∏ r ∈ Finset.range s, (Polynomial.X - Polynomial.C (r : ℂ))).Monic :=
        Polynomial.monic_prod_of_monic _ _ (fun r _ => Polynomial.monic_X_sub_C (r : ℂ))
      rw [Polynomial.natDegree_mul hm1.ne_zero (Polynomial.monic_X_sub_C (s : ℂ)).ne_zero,
          ih, Polynomial.natDegree_X_sub_C]
  have hmon : (∏ r ∈ Finset.range s, (Polynomial.X - Polynomial.C (r : ℂ))).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun r _ => Polynomial.monic_X_sub_C (r : ℂ))
  have hc : (∏ r ∈ Finset.range s, (Polynomial.X - Polynomial.C (r : ℂ))).coeff s = 1 := by
    have hlead := hmon.leadingCoeff
    rw [Polynomial.leadingCoeff, hdeg] at hlead
    exact hlead
  unfold choosePoly
  rw [Polynomial.coeff_C_mul, hc, mul_one]

private theorem vandermonde_det_ne_zero {m : ℕ} (δ : Fin m → ℂ) (hδ : Function.Injective δ) :
    (Matrix.of fun (r t : Fin m) => (δ t) ^ r.val).det ≠ 0 := by
  set V : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun r t => (δ t) ^ r.val
  intro hdet
  have hdetT : V.transpose.det = 0 := by rw [Matrix.det_transpose, hdet]
  rcases Matrix.exists_mulVec_eq_zero_iff.2 hdetT with ⟨α, hα_ne, hα_mul⟩
  let P : Polynomial ℂ := ∑ r : Fin m, Polynomial.C (α r) * Polynomial.X ^ r.val
  have hP_eval : ∀ t : Fin m, P.eval (δ t) = 0 := by
    intro t
    have ht := congrFun hα_mul t
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, V, Pi.zero_apply] at ht
    simp only [P, eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
               Polynomial.eval_pow, Polynomial.eval_X]
    convert ht using 1
    apply Finset.sum_congr rfl; intro r _; ring
  have hP_zero : P = 0 := by
    by_contra hP0
    have hdeg : P.natDegree < m := by
      have hm0 : 0 < m := by
        by_contra hm; have hm' : m = 0 := by omega
        subst hm'; exact hα_ne (funext fun x => Fin.elim0 x)
      calc P.natDegree
          ≤ Finset.univ.sup (fun r : Fin m => (Polynomial.C (α r) * Polynomial.X ^ r.val).natDegree) :=
            Polynomial.natDegree_sum_le _ _
        _ ≤ m - 1 := by
            apply Finset.sup_le; intro r _
            calc (Polynomial.C (α r) * Polynomial.X ^ r.val).natDegree
                ≤ (Polynomial.X ^ r.val : Polynomial ℂ).natDegree := Polynomial.natDegree_C_mul_le _ _
              _ = r.val := Polynomial.natDegree_X_pow r.val
              _ ≤ m - 1 := by omega
        _ < m := by omega
    have hsub : Finset.univ.image δ ⊆ P.roots.toFinset := by
      intro z hz
      rcases Finset.mem_image.1 hz with ⟨t, _, rfl⟩
      exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots hP0).2 (hP_eval t))
    have hcard : m ≤ P.roots.toFinset.card := by
      calc m = (Finset.univ : Finset (Fin m)).card := by simp
        _ = (Finset.univ.image δ).card := (Finset.card_image_of_injective _ hδ).symm
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    have hle : P.roots.toFinset.card ≤ P.natDegree :=
      (Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P)
    omega
  apply hα_ne
  ext r
  have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff r.val) hP_zero
  simp only [P, coeff_finset_sum, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single r] at hcoeff
  · simpa using hcoeff
  · intro s _ hsr
    have : r.val ≠ s.val := fun h => hsr (Fin.ext h.symm)
    simp [this]
  · intro h; exact (h (Finset.mem_univ r)).elim

private theorem cauchy_vandermonde_det_ne_zero {m l k : ℕ} (e : (Fin m ⊕ Fin l) ≃ Fin k)
    (d : Fin k → ℕ) (hd : Function.Injective d)
    (e_deg : Fin l → ℕ) (he_inj : Function.Injective e_deg) :
    ((Matrix.of fun (u : Fin k) (col : Fin m ⊕ Fin l) =>
      match col with
      | Sum.inl s => ((d u).choose s.val : ℂ)
      | Sum.inr v => ((d u : ℂ) + (e_deg v : ℂ) + 1)⁻¹).submatrix id e.symm).det ≠ 0 := by
  have hmlk : m + l = k := by
    have hc := Fintype.card_congr e
    simpa [Fintype.card_sum, Fintype.card_fin] using hc
  let B : Matrix (Fin k) (Fin m ⊕ Fin l) ℂ := Matrix.of fun u col =>
    match col with
    | Sum.inl s => ((d u).choose s.val : ℂ)
    | Sum.inr v => ((d u : ℂ) + (e_deg v : ℂ) + 1)⁻¹
  change (B.submatrix id e.symm).det ≠ 0
  intro hdet
  rcases Matrix.exists_mulVec_eq_zero_iff.2 hdet with ⟨vec, hvec_ne, hvec_mul⟩
  let α : Fin m → ℂ := fun s => vec (e (Sum.inl s))
  let β : Fin l → ℂ := fun v => vec (e (Sum.inr v))
  have hrow : ∀ u : Fin k,
      (∑ s : Fin m, α s * ((d u).choose s.val : ℂ)) +
      (∑ v : Fin l, β v * ((d u : ℂ) + (e_deg v : ℂ) + 1)⁻¹) = 0 := by
    intro u
    have hu := congrFun hvec_mul u
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Pi.zero_apply] at hu
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type] at hu
    simpa [B, α, β, mul_comm] using hu
  let Q : Polynomial ℂ := ∑ s : Fin m, Polynomial.C (α s) * choosePoly s.val
  let lin : Fin l → Polynomial ℂ := fun v => Polynomial.X + Polynomial.C ((e_deg v : ℂ) + 1)
  let denom : Polynomial ℂ := ∏ v : Fin l, lin v
  let P : Polynomial ℂ :=
    Q * denom + ∑ v : Fin l, Polynomial.C (β v) * ∏ w ∈ Finset.univ.erase v, lin w
  have hlin_monic : ∀ v : Fin l, (lin v).Monic := fun v => Polynomial.monic_X_add_C _
  have hdenom_monic : denom.Monic := Polynomial.monic_prod_of_monic _ _ (fun v _ => hlin_monic v)
  have hdenom_deg : denom.natDegree = l := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun v _ => hlin_monic v)]
    have : ∀ v : Fin l, (lin v).natDegree = 1 := fun v => Polynomial.natDegree_X_add_C _
    simp [this]
  have hP_eval : ∀ u : Fin k, P.eval (d u : ℂ) = 0 := by
    intro u
    have hdu_ne : ∀ v : Fin l, (d u : ℂ) + (e_deg v : ℂ) + 1 ≠ 0 := by
      intro v
      have : (d u : ℂ) + (e_deg v : ℂ) + 1 = ((d u + e_deg v + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [this]; exact Nat.cast_ne_zero.2 (by omega)
    have hterm : ∀ v : Fin l,
        (∏ w ∈ Finset.univ.erase v, (lin w).eval (d u : ℂ)) =
        denom.eval (d u : ℂ) * ((d u : ℂ) + (e_deg v : ℂ) + 1)⁻¹ := by
      intro v
      have hprod : denom.eval (d u : ℂ) =
          (lin v).eval (d u : ℂ) * ∏ w ∈ Finset.univ.erase v, (lin w).eval (d u : ℂ) := by
        simp only [denom, Polynomial.eval_prod]
        exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)).symm
      rw [hprod]
      have hlin_ev : (lin v).eval (d u : ℂ) = (d u : ℂ) + (e_deg v : ℂ) + 1 := by
        simp [lin]; ring
      rw [hlin_ev, mul_right_comm, mul_inv_cancel₀ (hdu_ne v), one_mul]
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, eval_finset_sum,
               Polynomial.eval_C, Polynomial.eval_prod]
    rw [Finset.sum_congr rfl (fun v _ => by rw [hterm v])]
    have hQ_ev : Q.eval (d u : ℂ) = ∑ s : Fin m, α s * ((d u).choose s.val : ℂ) := by
      simp only [Q, eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, eval_choosePoly]
    rw [hQ_ev]
    calc (∑ s : Fin m, α s * ↑((d u).choose s.val)) * denom.eval ↑(d u) +
          ∑ v : Fin l, β v * (denom.eval ↑(d u) * (↑(d u) + ↑(e_deg v) + 1)⁻¹)
        = denom.eval ↑(d u) * ((∑ s : Fin m, α s * ↑((d u).choose s.val)) +
            ∑ v : Fin l, β v * (↑(d u) + ↑(e_deg v) + 1)⁻¹) := by
          rw [mul_add]
          congr 1
          · ring
          · rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro v _; ring
      _ = 0 := by rw [hrow u, mul_zero]
  have hP_zero : P = 0 := by
    by_contra hP0
    have hk_pos : 0 < k := by
      by_contra hk0; have hk' : k = 0 := by omega
      subst hk'; exact hvec_ne (funext fun x => Fin.elim0 x)
    have hP_deg : P.natDegree < k := by
      have hQD : (Q * denom).natDegree < k := by
        by_cases hml : m = 0
        · have hQ0 : Q = 0 := by
            simp only [Q]
            apply Finset.sum_eq_zero; intro s _; exact absurd s.isLt (by omega)
          rw [hQ0, zero_mul, Polynomial.natDegree_zero]; exact hk_pos
        · have hQ_le : Q.natDegree ≤ m - 1 := by
            rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
            intro n hn
            simp only [Q, coeff_finset_sum, Polynomial.coeff_C_mul]
            apply Finset.sum_eq_zero; intro s _
            rw [coeff_choosePoly_eq_zero (by omega), mul_zero]
          calc (Q * denom).natDegree ≤ Q.natDegree + denom.natDegree := Polynomial.natDegree_mul_le
            _ ≤ (m - 1) + l := by rw [hdenom_deg]; omega
            _ < k := by omega
      have hsum_lt : (∑ v : Fin l, Polynomial.C (β v) * ∏ w ∈ Finset.univ.erase v, lin w).natDegree < k := by
        by_cases hl0 : l = 0
        · subst hl0; simp [hk_pos]
        · calc (∑ v : Fin l, Polynomial.C (β v) * ∏ w ∈ Finset.univ.erase v, lin w).natDegree
              ≤ Finset.univ.sup (fun v : Fin l =>
                  (Polynomial.C (β v) * ∏ w ∈ Finset.univ.erase v, lin w).natDegree) :=
                Polynomial.natDegree_sum_le _ _
            _ ≤ l - 1 := by
                apply Finset.sup_le; intro v _
                calc (Polynomial.C (β v) * ∏ w ∈ Finset.univ.erase v, lin w).natDegree
                    ≤ (∏ w ∈ Finset.univ.erase v, lin w).natDegree := Polynomial.natDegree_C_mul_le _ _
                  _ ≤ ∑ w ∈ Finset.univ.erase v, (lin w).natDegree := Polynomial.natDegree_prod_le _ _
                  _ = l - 1 := by
                      have : ∀ w ∈ Finset.univ.erase v, (lin w).natDegree = 1 :=
                        fun w _ => Polynomial.natDegree_X_add_C _
                      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v)]
                      simp
            _ < k := by omega
      exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt hQD hsum_lt)
    have hdC : Function.Injective (fun u : Fin k => (d u : ℂ)) :=
      fun u₁ u₂ h => hd (Nat.cast_injective h)
    have hsub : Finset.univ.image (fun u : Fin k => (d u : ℂ)) ⊆ P.roots.toFinset := by
      intro z hz
      rcases Finset.mem_image.1 hz with ⟨u, _, rfl⟩
      exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots hP0).2 (hP_eval u))
    have hcard : k ≤ P.roots.toFinset.card := by
      calc k = (Finset.univ : Finset (Fin k)).card := by simp
        _ = (Finset.univ.image (fun u : Fin k => (d u : ℂ))).card :=
            (Finset.card_image_of_injective _ hdC).symm
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    have hle : P.roots.toFinset.card ≤ P.natDegree :=
      (Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P)
    omega
  -- Evaluate P = 0 at -((e_deg v : ℂ) + 1) to get β v = 0!
  have hβ0 : ∀ v : Fin l, β v = 0 := by
    intro v
    set z : ℂ := -((e_deg v : ℂ) + 1)
    have hlin_self : (lin v).eval z = 0 := by simp [lin, z]
    have hdenom_z : denom.eval z = 0 := by
      simp only [denom, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ v) hlin_self
    have hev := congrArg (Polynomial.eval z) hP_zero
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, hdenom_z, mul_zero, zero_add,
               eval_finset_sum, Polynomial.eval_C, Polynomial.eval_prod,
               Polynomial.eval_zero] at hev
    rw [Finset.sum_eq_single v] at hev
    · have hprod_ne : (∏ w ∈ Finset.univ.erase v, (lin w).eval z) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro w hw
        have hwv : w ≠ v := (Finset.mem_erase.1 hw).1
        simp only [lin, z, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        intro h0
        have heq : (e_deg w : ℂ) = (e_deg v : ℂ) := by linear_combination h0
        exact hwv (he_inj (Nat.cast_injective heq))
      exact (mul_eq_zero.1 hev).resolve_right hprod_ne
    · intro w _ hwv
      have hv_mem : v ∈ Finset.univ.erase w := Finset.mem_erase.2 ⟨hwv.symm, Finset.mem_univ v⟩
      rw [Finset.prod_eq_zero hv_mem hlin_self, mul_zero]
    · intro h; exact (h (Finset.mem_univ v)).elim
  have hQ_zero : Q = 0 := by
    have hQD0 : Q * denom = 0 := by
      simpa [P, hβ0] using hP_zero
    exact (mul_eq_zero.1 hQD0).resolve_right hdenom_monic.ne_zero
  have hα0 : ∀ s : Fin m, α s = 0 := by
    by_contra hne
    push_neg at hne
    have hS_ne : (Finset.univ.filter (fun s : Fin m => α s ≠ 0)).Nonempty := by
      rcases hne with ⟨s, hs⟩
      exact ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ s, hs⟩⟩
    rcases Finset.exists_max_image _ (fun s : Fin m => s.val) hS_ne with ⟨s0, hs0_mem, hs0_max⟩
    have hs0_ne : α s0 ≠ 0 := (Finset.mem_filter.1 hs0_mem).2
    have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff s0.val) hQ_zero
    simp only [Q, coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at hcoeff
    rw [Finset.sum_eq_single s0] at hcoeff
    · rw [coeff_choosePoly_self] at hcoeff
      exact mul_ne_zero hs0_ne (inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero s0.val))) hcoeff
    · intro s _ hss0
      by_cases hαs : α s = 0
      · rw [hαs, zero_mul]
      · have hle := hs0_max s (Finset.mem_filter.2 ⟨Finset.mem_univ s, hαs⟩)
        have hlt : s.val < s0.val := lt_of_le_of_ne hle (fun h => hss0 (Fin.ext h))
        rw [coeff_choosePoly_eq_zero hlt, mul_zero]
    · intro h; exact (h (Finset.mem_univ s0)).elim
  apply hvec_ne
  ext i
  have hi : e (e.symm i) = i := e.apply_symm_apply i
  rw [← hi]
  cases h : e.symm i with
  | inl s => exact hα0 s
  | inr v => exact hβ0 v

private theorem detKTGe_ne_zero {hbar : ℂ} (hh : hbar ≠ 0)
    (p q : ℕ → Polynomial ℂ) (r : ℕ → ℕ → Polynomial ℂ)
    (hr : ∀ x y, shiftHalfP hbar (-1) (r x y) - shiftHalfP hbar 1 (r x y) = p x * q y)
    {k l : ℕ} (a : Fin k → ℕ) (j : Fin l → ℕ) (rshift : ℤ) (hkl : l ≤ k)
    (hp0 : ∀ u : Fin k, p (a u) ≠ 0)
    (hpd : ∀ u₁ u₂ : Fin k, u₁ < u₂ → (p (a u₂)).natDegree < (p (a u₁)).natDegree)
    (hq0 : ∀ v : Fin l, q (j v) ≠ 0)
    (hqd : ∀ v₁ v₂ : Fin l, v₁ < v₂ → (q (j v₂)).natDegree < (q (j v₁)).natDegree) :
    detKTGe hbar p q r a j rshift hkl ≠ 0 := by
  set m := k - l
  let e : (Fin m ⊕ Fin l) ≃ Fin k :=
    (finSumFinEquiv).trans (finCongr (Nat.sub_add_cancel hkl))
  let M : Matrix (Fin k) (Fin k) (Polynomial ℂ) :=
    (ktMatGe hbar p q r a j rshift hkl).submatrix id e.symm
  change M.det ≠ 0
  let δ : Fin m → ℂ := fun t => (((m : ℤ) - 1 - 2 * (t.val : ℤ) : ℤ) : ℂ) * (hbar / 2)
  have hδ_inj : Function.Injective δ := by
    intro t₁ t₂ h
    have h2 : (((m : ℤ) - 1 - 2 * (t₁.val : ℤ) : ℤ) : ℂ) = (((m : ℤ) - 1 - 2 * (t₂.val : ℤ) : ℤ) : ℂ) :=
      mul_right_cancel₀ (div_ne_zero hh two_ne_zero) h
    have h3 : (m : ℤ) - 1 - 2 * (t₁.val : ℤ) = (m : ℤ) - 1 - 2 * (t₂.val : ℤ) :=
      Int.cast_injective h2
    exact Fin.ext (by omega)
  let V : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun r t => (δ t) ^ r.val
  have hV_unit : IsUnit V.det := isUnit_iff_ne_zero.2 (vandermonde_det_ne_zero δ hδ_inj)
  let W : Matrix (Fin m) (Fin m) ℂ := V⁻¹
  have hVW : V * W = 1 := Matrix.mul_nonsing_inv V hV_unit
  have hVW_entry : ∀ (r s : Fin m), ∑ t : Fin m, (δ t) ^ r.val * W t s = if r = s then 1 else 0 := by
    intro r s
    have h := congrFun (congrFun hVW r) s
    simpa [V, Matrix.mul_apply, Matrix.one_apply] using h
  let T : Matrix (Fin m ⊕ Fin l) (Fin m ⊕ Fin l) ℂ := Matrix.of fun x y =>
    match x, y with
    | Sum.inl t, Sum.inl s => W t s
    | Sum.inr v, Sum.inr w => if v = w then 1 else 0
    | _, _ => 0
  let M' : Matrix (Fin k) (Fin k) (Polynomial ℂ) :=
    M * ((T.submatrix e.symm e.symm).map Polynomial.C)
  suffices hM'_ne : M'.det ≠ 0 by
    intro h0; apply hM'_ne; rw [Matrix.det_mul, h0, zero_mul]
  let d : Fin k → ℕ := fun u => (p (a u)).natDegree
  let e_deg : Fin l → ℕ := fun v => (q (j v)).natDegree
  have hd_inj : Function.Injective d := by
    intro u₁ u₂ h
    rcases lt_trichotomy u₁ u₂ with hlt | heq | hgt
    · exact absurd h (ne_of_gt (hpd u₁ u₂ hlt))
    · exact heq
    · exact absurd h (ne_of_lt (hpd u₂ u₁ hgt))
  have he_inj : Function.Injective e_deg := by
    intro v₁ v₂ h
    rcases lt_trichotomy v₁ v₂ with hlt | heq | hgt
    · exact absurd h (ne_of_gt (hqd v₁ v₂ hlt))
    · exact heq
    · exact absurd h (ne_of_lt (hqd v₂ v₁ hgt))
  -- Entries of M' at column e (inl s) and e (inr v)
  have hM'_inl : ∀ (u : Fin k) (s : Fin m),
      M' u (e (Sum.inl s)) = ∑ t : Fin m, Polynomial.C (W t s) * shiftP (δ t) (p (a u)) := by
    intro u s
    simp only [M', Matrix.mul_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq]
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    have h2 : ∑ v : Fin l, M u (e (Sum.inr v)) * Polynomial.C (T (e.symm (e (Sum.inr v))) (e.symm (e (Sum.inl s)))) = 0 := by
      apply Finset.sum_eq_zero; intro v _; simp [T]
    rw [h2, add_zero]
    apply Finset.sum_congr rfl; intro t _
    simp only [M, ktMatGe, T, Matrix.submatrix_apply, Matrix.of_apply, id_eq, Equiv.symm_apply_apply,
               shiftHalfP, δ]
    have hklZ : (m : ℤ) = (k : ℤ) - (l : ℤ) := Nat.cast_sub hkl
    rw [hklZ, mul_comm]
  have hM'_inr : ∀ (u : Fin k) (v : Fin l),
      M' u (e (Sum.inr v)) = shiftHalfP hbar rshift (r (a u) (j v)) := by
    intro u v
    simp only [M', Matrix.mul_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq]
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    have h1 : ∑ t : Fin m, M u (e (Sum.inl t)) * Polynomial.C (T (e.symm (e (Sum.inl t))) (e.symm (e (Sum.inr v)))) = 0 := by
      apply Finset.sum_eq_zero; intro t _; simp [T]
    rw [h1, zero_add, Finset.sum_eq_single v]
    · simp [M, ktMatGe, T]
    · intro w _ hwv; simp [T, hwv]
    · intro h; exact (h (Finset.mem_univ v)).elim
  -- Degree & leading coeff bounds for M' u (e (inl s))
  have hcoeff_inl_zero : ∀ (u : Fin k) (s : Fin m) (n : ℕ), d u < n + s.val →
      (M' u (e (Sum.inl s))).coeff n = 0 := by
    intro u s n hgt
    rw [hM'_inl, coeff_finset_sum]
    have hrewrite : (∑ t : Fin m, (Polynomial.C (W t s) * shiftP (δ t) (p (a u))).coeff n) =
        ∑ i ∈ Finset.range (d u + 1),
          if n ≤ i then (p (a u)).coeff i * (i.choose n : ℂ) *
            (∑ t : Fin m, (δ t) ^ (i - n) * W t s) else 0 := by
      trans (∑ t : Fin m, ∑ i ∈ Finset.range (d u + 1),
          if n ≤ i then W t s * ((p (a u)).coeff i * (i.choose n : ℂ) * (δ t) ^ (i - n)) else 0)
      · apply Finset.sum_congr rfl; intro t _
        rw [Polynomial.coeff_C_mul, coeff_shiftP, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        split_ifs with hni
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro t _; ring
        · simp
    rw [hrewrite]
    apply Finset.sum_eq_zero
    intro i hi; rw [Finset.mem_range] at hi
    split_ifs with hni
    · have him : i - n < m := by omega
      have hne : (⟨i - n, him⟩ : Fin m) ≠ s := by intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [hVW_entry ⟨i - n, him⟩ s]; simp [hne]
    · rfl
  have hcoeff_inl_top : ∀ (u : Fin k) (s : Fin m), s.val ≤ d u →
      (M' u (e (Sum.inl s))).coeff (d u - s.val) =
        (p (a u)).leadingCoeff * ((d u).choose s.val : ℂ) := by
    intro u s hsd
    rw [hM'_inl, coeff_finset_sum]
    have hrewrite : (∑ t : Fin m, (Polynomial.C (W t s) * shiftP (δ t) (p (a u))).coeff (d u - s.val)) =
        ∑ i ∈ Finset.range (d u + 1),
          if d u - s.val ≤ i then (p (a u)).coeff i * (i.choose (d u - s.val) : ℂ) *
            (∑ t : Fin m, (δ t) ^ (i - (d u - s.val)) * W t s) else 0 := by
      trans (∑ t : Fin m, ∑ i ∈ Finset.range (d u + 1),
          if d u - s.val ≤ i then W t s * ((p (a u)).coeff i * (i.choose (d u - s.val) : ℂ) *
            (δ t) ^ (i - (d u - s.val))) else 0)
      · apply Finset.sum_congr rfl; intro t _
        rw [Polynomial.coeff_C_mul, coeff_shiftP, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        split_ifs with hni
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro t _; ring
        · simp
    rw [hrewrite, Finset.sum_range_succ]
    have hpre : ∑ i ∈ Finset.range (d u),
        (if d u - s.val ≤ i then (p (a u)).coeff i * (i.choose (d u - s.val) : ℂ) *
          (∑ t : Fin m, (δ t) ^ (i - (d u - s.val)) * W t s) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro i hi; rw [Finset.mem_range] at hi
      split_ifs with hni
      · have him : i - (d u - s.val) < m := by omega
        have hne : (⟨i - (d u - s.val), him⟩ : Fin m) ≠ s := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [hVW_entry ⟨i - (d u - s.val), him⟩ s]; simp [hne]
      · rfl
    rw [hpre, zero_add]
    have hle : d u - s.val ≤ d u := Nat.sub_le _ _
    have hsub : d u - (d u - s.val) = s.val := by omega
    rw [if_pos hle, hsub]
    have hsum1 : ∑ t : Fin m, (δ t) ^ s.val * W t s = 1 := by
      simpa using hVW_entry s s
    rw [hsum1, mul_one, Nat.choose_symm hsd]
    rfl
  -- Degree & leading coeff of r (a u) (j v)
  have hr_deg_lead : ∀ (u : Fin k) (v : Fin l),
      (r (a u) (j v)).natDegree = d u + e_deg v + 1 ∧
      (r (a u) (j v)).leadingCoeff =
        -((p (a u)).leadingCoeff * (q (j v)).leadingCoeff) /
          (hbar * ((d u : ℂ) + (e_deg v : ℂ) + 1)) := by
    intro u v
    have hpq0 : p (a u) * q (j v) ≠ 0 := mul_ne_zero (hp0 u) (hq0 v)
    have hrel_uv : shiftP (-(hbar / 2)) (r (a u) (j v)) - shiftP (hbar / 2) (r (a u) (j v)) =
        p (a u) * q (j v) := by
      simpa [shiftHalfP] using hr (a u) (j v)
    rcases shiftP_sub_leading hh hpq0 hrel_uv with ⟨_, hdeg, hlead⟩
    have hpq_deg : (p (a u) * q (j v)).natDegree = d u + e_deg v :=
      Polynomial.natDegree_mul (hp0 u) (hq0 v)
    have hpq_lead : (p (a u) * q (j v)).leadingCoeff = (p (a u)).leadingCoeff * (q (j v)).leadingCoeff :=
      Polynomial.leadingCoeff_mul _ _
    refine ⟨by omega, ?_⟩
    rw [hpq_lead, hpq_deg] at hlead
    have hden_ne : hbar * ((d u : ℂ) + (e_deg v : ℂ) + 1) ≠ 0 := by
      apply mul_ne_zero hh
      have : (d u : ℂ) + (e_deg v : ℂ) + 1 = ((d u + e_deg v + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [this]; exact Nat.cast_ne_zero.2 (by omega)
    rw [eq_div_iff hden_ne]
    push_cast at hlead
    linear_combination hlead
  have hcoeff_inr_zero : ∀ (u : Fin k) (v : Fin l) (n : ℕ), d u + e_deg v + 1 < n →
      (M' u (e (Sum.inr v))).coeff n = 0 := by
    intro u v n hgt
    rw [hM'_inr, shiftHalfP]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [shiftP_natDegree, (hr_deg_lead u v).1]
    exact hgt
  have hcoeff_inr_top : ∀ (u : Fin k) (v : Fin l),
      (M' u (e (Sum.inr v))).coeff (d u + e_deg v + 1) =
        -((p (a u)).leadingCoeff * (q (j v)).leadingCoeff) /
          (hbar * ((d u : ℂ) + (e_deg v : ℂ) + 1)) := by
    intro u v
    rw [hM'_inr, shiftHalfP]
    have hdeg := (hr_deg_lead u v).1
    have hlead := shiftP_leadingCoeff ((rshift : ℂ) * (hbar / 2)) (r (a u) (j v))
    rw [Polynomial.leadingCoeff, shiftP_natDegree, hdeg] at hlead
    rw [hlead, (hr_deg_lead u v).2]
  -- Define leading-coefficient matrix A (Fin k × Fin k over ℂ)
  let B : Matrix (Fin k) (Fin m ⊕ Fin l) ℂ := Matrix.of fun u col =>
    match col with
    | Sum.inl s => ((d u).choose s.val : ℂ)
    | Sum.inr v => ((d u : ℂ) + (e_deg v : ℂ) + 1)⁻¹
  let A : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun u col =>
    match e.symm col with
    | Sum.inl s => (p (a u)).leadingCoeff * ((d u).choose s.val : ℂ)
    | Sum.inr v => -((p (a u)).leadingCoeff * (q (j v)).leadingCoeff) /
        (hbar * ((d u : ℂ) + (e_deg v : ℂ) + 1))
  -- Total degree D_tot
  have hd_ge_rev : ∀ u : Fin k, k - 1 - u.val ≤ d u := by
    intro u
    have : ∀ (t : ℕ) (u' : Fin k), u'.val + t = k - 1 → t ≤ d u' := by
      intro t
      induction t with
      | zero => intro u' _; exact Nat.zero_le _
      | succ t iht =>
        intro u' hu'
        have hu'lt := u'.isLt
        have hu1 : u'.val + 1 < k := by omega
        have hlt : d ⟨u'.val + 1, hu1⟩ < d u' := hpd u' ⟨u'.val + 1, hu1⟩ (by simp [Fin.lt_def])
        have hle := iht ⟨u'.val + 1, hu1⟩ (by dsimp; omega)
        omega
    have hult := u.isLt
    exact this (k - 1 - u.val) u (by omega)
  have hsum_le : ∑ s : Fin m, s.val ≤ ∑ u : Fin k, d u := by
    have h1 : ∑ u : Fin k, (k - 1 - u.val) ≤ ∑ u : Fin k, d u :=
      Finset.sum_le_sum (fun u _ => hd_ge_rev u)
    have h2 : ∑ u : Fin k, u.val = ∑ u : Fin k, (k - 1 - u.val) := by
      refine Fintype.sum_equiv (Fin.revPerm) _ _ (fun u => ?_)
      simp only [Fin.revPerm_apply, Fin.val_rev]
      have := u.isLt; omega
    have h3 : ∑ s : Fin m, s.val ≤ ∑ u : Fin k, u.val := by
      have hm_le_k : m ≤ k := Nat.sub_le k l
      rw [Fin.sum_univ_eq_sum_range (fun x => x) m, Fin.sum_univ_eq_sum_range (fun x => x) k]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono hm_le_k)
    omega
  set D_tot : ℕ := (∑ u : Fin k, d u) + (∑ v : Fin l, (e_deg v + 1)) - (∑ s : Fin m, s.val)
  -- Show M'.det.coeff D_tot = A.det!
  have hdet_coeff : M'.det.coeff D_tot = A.det := by
    rw [Matrix.det_apply, Matrix.det_apply, coeff_finset_sum]
    apply Finset.sum_congr rfl
    intro σ _
    have hsign : ∀ (f : Polynomial ℂ), ((Equiv.Perm.sign σ) • f).coeff D_tot =
        (Equiv.Perm.sign σ) • f.coeff D_tot := by
      intro f
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
      · rw [h1]; simp
      · rw [hm1]; simp
    rw [hsign]
    congr 1
    by_cases hbad : ∃ i : Fin k, ∃ s : Fin m, e.symm i = Sum.inl s ∧ d (σ i) < s.val
    · rcases hbad with ⟨i0, s0, hi0_eq, hdi0⟩
      have hpoly0 : M' (σ i0) i0 = 0 := by
        ext n
        have hcol : M' (σ i0) i0 = M' (σ i0) (e (Sum.inl s0)) := by
          congr 1; rw [← hi0_eq, Equiv.apply_symm_apply]
        rw [hcol, hcoeff_inl_zero (σ i0) s0 n (by omega), Polynomial.coeff_zero]
      have hA0 : A (σ i0) i0 = 0 := by
        simp only [A, Matrix.of_apply, hi0_eq]
        rw [Nat.choose_eq_zero_of_lt hdi0, Nat.cast_zero, mul_zero]
      rw [Finset.prod_eq_zero (f := fun i => M' (σ i) i) (Finset.mem_univ i0) hpoly0,
          Polynomial.coeff_zero,
          Finset.prod_eq_zero (f := fun i => A (σ i) i) (Finset.mem_univ i0) hA0]
    · push Not at hbad
      let w : Fin k → ℕ := fun i =>
        match e.symm i with
        | Sum.inl s => d (σ i) - s.val
        | Sum.inr v => d (σ i) + e_deg v + 1
      have hw_sum : ∑ i : Fin k, w i = D_tot := by
        have hadd : (∑ i : Fin k, w i) + (∑ s : Fin m, s.val) =
            (∑ u : Fin k, d u) + (∑ v : Fin l, (e_deg v + 1)) := by
          have hd_eq : ∑ u : Fin k, d u = ∑ i : Fin k, d (σ i) :=
            (Equiv.sum_comp σ d).symm
          have hs_eq : ∑ s : Fin m, s.val =
              ∑ i : Fin k, match e.symm i with | Sum.inl s => s.val | Sum.inr _ => 0 := by
            rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
            simp
          have hv_eq : ∑ v : Fin l, (e_deg v + 1) =
              ∑ i : Fin k, match e.symm i with | Sum.inl _ => 0 | Sum.inr v => e_deg v + 1 := by
            rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
            simp
          rw [hd_eq, hs_eq, hv_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _
          dsimp only [w]
          cases h : e.symm i with
          | inl s => have hle := hbad i s h; simp [h]; omega
          | inr v => simp [h]; omega
        dsimp only [D_tot]
        omega
      have hw_deg : ∀ i ∈ (Finset.univ : Finset (Fin k)), ∀ n, w i < n → (M' (σ i) i).coeff n = 0 := by
        intro i _ n hn
        have hcol : M' (σ i) i = M' (σ i) (e (e.symm i)) := by
          congr 1; exact (e.apply_symm_apply i).symm
        rw [hcol]
        dsimp only [w] at hn
        cases h : e.symm i with
        | inl s =>
          rw [h] at hn
          dsimp only at hn
          have hle := hbad i s h
          exact hcoeff_inl_zero (σ i) s n (by omega)
        | inr v =>
          rw [h] at hn
          dsimp only at hn
          exact hcoeff_inr_zero (σ i) v n hn
      have hw_top : ∀ i : Fin k, (M' (σ i) i).coeff (w i) = A (σ i) i := by
        intro i
        have hcol : M' (σ i) i = M' (σ i) (e (e.symm i)) := by
          congr 1; exact (e.apply_symm_apply i).symm
        rw [hcol]
        dsimp only [w, A, Matrix.of_apply]
        cases h : e.symm i with
        | inl s => exact hcoeff_inl_top (σ i) s (hbad i s h)
        | inr v => exact hcoeff_inr_top (σ i) v
      rw [← hw_sum, (coeff_prod_eq_prod_coeff Finset.univ (fun i => M' (σ i) i) w hw_deg).1]
      exact Finset.prod_congr rfl (fun i _ => hw_top i)
  -- Show A.det ≠ 0 by factoring out row and column scalars from B.submatrix id e.symm!
  have hA_det_ne : A.det ≠ 0 := by
    let rowScale : Fin k → ℂ := fun u => (p (a u)).leadingCoeff
    let colScale : Fin k → ℂ := fun col =>
      match e.symm col with
      | Sum.inl _ => 1
      | Sum.inr v => -(q (j v)).leadingCoeff / hbar
    have hA_fac : A = Matrix.diagonal rowScale * (B.submatrix id e.symm) * Matrix.diagonal colScale := by
      ext u col
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply, id_eq, A, B,
                 Matrix.of_apply, rowScale, colScale]
      cases h : e.symm col with
      | inl s => ring
      | inr v => simp only [div_eq_mul_inv, mul_inv]; ring
    have hB_det_ne : (B.submatrix id e.symm).det ≠ 0 := by
      have hcv := cauchy_vandermonde_det_ne_zero e d hd_inj e_deg he_inj
      convert hcv using 2
      ext u col
      simp only [Matrix.submatrix_apply, id_eq, B, Matrix.of_apply]
      cases e.symm col <;> rfl
    rw [hA_fac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    refine mul_ne_zero (mul_ne_zero ?_ hB_det_ne) ?_
    · rw [Finset.prod_ne_zero_iff]
      intro u _; exact Polynomial.leadingCoeff_ne_zero.2 (hp0 u)
    · rw [Finset.prod_ne_zero_iff]
      intro col _
      dsimp only [colScale]
      cases e.symm col with
      | inl _ => exact one_ne_zero
      | inr v => exact div_ne_zero (neg_ne_zero.2 (Polynomial.leadingCoeff_ne_zero.2 (hq0 v))) hh
  intro hM0
  rw [hM0, Polynomial.coeff_zero] at hdet_coeff
  exact hA_det_ne hdet_coeff.symm

private theorem detKT_ne_zero {hbar : ℂ} (hh : hbar ≠ 0)
    (p q : ℕ → Polynomial ℂ) (r : ℕ → ℕ → Polynomial ℂ)
    (hr : ∀ x y, shiftHalfP hbar (-1) (r x y) - shiftHalfP hbar 1 (r x y) = p x * q y)
    (I K : Finset ℕ)
    (hp0 : ∀ a ∈ I, p a ≠ 0)
    (hpd : ∀ a₁ ∈ I, ∀ a₂ ∈ I, a₁ < a₂ → (p a₂).natDegree < (p a₁).natDegree)
    (hq0 : ∀ j ∈ K, q j ≠ 0)
    (hqd : ∀ j₁ ∈ K, ∀ j₂ ∈ K, j₁ < j₂ → (q j₂).natDegree < (q j₁).natDegree) :
    detKT hbar p q r I K ≠ 0 := by
  unfold detKT
  dsimp only
  split_ifs with hkl
  · exact detKTGe_ne_zero hh p q r hr _ _ _ hkl
      (fun u => hp0 _ (Finset.orderEmbOfFin_mem I rfl u))
      (fun u₁ u₂ h => hpd _ (Finset.orderEmbOfFin_mem I rfl u₁) _ (Finset.orderEmbOfFin_mem I rfl u₂)
        ((I.orderEmbOfFin rfl).strictMono h))
      (fun v => hq0 _ (Finset.orderEmbOfFin_mem K rfl v))
      (fun v₁ v₂ h => hqd _ (Finset.orderEmbOfFin_mem K rfl v₁) _ (Finset.orderEmbOfFin_mem K rfl v₂)
        ((K.orderEmbOfFin rfl).strictMono h))
  · rw [detKTLe_eq_detKTGe_transpose]
    exact detKTGe_ne_zero hh q p (fun y x => r x y)
      (fun y x => by rw [hr x y, mul_comm]) _ _ _ (le_of_not_ge hkl)
      (fun v => hq0 _ (Finset.orderEmbOfFin_mem K rfl v))
      (fun v₁ v₂ h => hqd _ (Finset.orderEmbOfFin_mem K rfl v₁) _ (Finset.orderEmbOfFin_mem K rfl v₂)
        ((K.orderEmbOfFin rfl).strictMono h))
      (fun u => hp0 _ (Finset.orderEmbOfFin_mem I rfl u))
      (fun u₁ u₂ h => hpd _ (Finset.orderEmbOfFin_mem I rfl u₁) _ (Finset.orderEmbOfFin_mem I rfl u₂)
        ((I.orderEmbOfFin rfl).strictMono h))

theorem prove_claim_1 : claim_1 := by
  classical
  intro lam H hanti hH hbar hh Q hQ hpoly hbd N M hNM
  have hNH : N ≤ H := by
    by_contra hgt; have := hH (N - 1) (by omega)
    rcases hNM.1 with ⟨hN0, _⟩ | ⟨_, hN0 | hpos⟩ | ⟨_, _, hle⟩ <;> omega
  have hM_le : M ≤ lam 0 := by
    rcases hNM.1 with ⟨_, hle⟩ | ⟨h0, _⟩ | ⟨_, _, hle⟩
    · exact hle
    · omega
    · exact le_trans hle (hanti (Nat.zero_le _))
  -- Step 1: Extract polynomials p a = Q_{\bar a | \bar\emptyset} and q j = Q_{\bar\emptyset | \bar j} with exact degrees
  have hp_ex : ∀ a : ℕ, a < N →
      ∃ p : Polynomial ℂ, Q ((Finset.range N).erase a) (Finset.range M) =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) p ∧
        p ≠ 0 ∧ p.natDegree = (colHeight (transposeDiagram lam H) (lam 0) (a + 1) - M) + (N - 1 - a) :=
    right_wing_poly_deg hanti hH hh hQ hbd hNM
  have hq_ex : ∀ j : ℕ, j < M →
      ∃ q : Polynomial ℂ, Q (Finset.range N) ((Finset.range M).erase j) =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) q ∧
        q ≠ 0 ∧ q.natDegree = (colHeight lam H (j + 1) - N) + (M - 1 - j) :=
    upper_wing_poly_deg hanti hH hh hQ hbd hNM
  let p : ℕ → Polynomial ℂ := fun a => if h : a < N then Classical.choose (hp_ex a h) else 0
  let q : ℕ → Polynomial ℂ := fun j => if h : j < M then Classical.choose (hq_ex j h) else 0
  have hp_spec : ∀ a : ℕ, a < N → Q ((Finset.range N).erase a) (Finset.range M) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (p a) := fun a ha => by
    simp only [p, ha, ↓reduceDIte]; exact (Classical.choose_spec (hp_ex a ha)).1
  have hp_ne : ∀ a : ℕ, a < N → p a ≠ 0 := fun a ha => by
    simp only [p, ha, ↓reduceDIte]; exact (Classical.choose_spec (hp_ex a ha)).2.1
  have hp_deg : ∀ a : ℕ, a < N →
      (p a).natDegree = (colHeight (transposeDiagram lam H) (lam 0) (a + 1) - M) + (N - 1 - a) := fun a ha => by
    simp only [p, ha, ↓reduceDIte]; exact (Classical.choose_spec (hp_ex a ha)).2.2
  have hp_strict : ∀ a₁ a₂ : ℕ, a₁ < N → a₂ < N → a₁ < a₂ → (p a₂).natDegree < (p a₁).natDegree := by
    intro a₁ a₂ ha₁ ha₂ hlt
    rw [hp_deg a₁ ha₁, hp_deg a₂ ha₂]
    have hcol : colHeight (transposeDiagram lam H) (lam 0) (a₂ + 1) ≤
        colHeight (transposeDiagram lam H) (lam 0) (a₁ + 1) := by
      apply Finset.card_le_card; intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
      exact ⟨hr.1, by omega⟩
    omega
  have hq_spec : ∀ j : ℕ, j < M → Q (Finset.range N) ((Finset.range M).erase j) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (q j) := fun j hj => by
    simp only [q, hj, ↓reduceDIte]; exact (Classical.choose_spec (hq_ex j hj)).1
  have hq_ne : ∀ j : ℕ, j < M → q j ≠ 0 := fun j hj => by
    simp only [q, hj, ↓reduceDIte]; exact (Classical.choose_spec (hq_ex j hj)).2.1
  have hq_deg : ∀ j : ℕ, j < M →
      (q j).natDegree = (colHeight lam H (j + 1) - N) + (M - 1 - j) := fun j hj => by
    simp only [q, hj, ↓reduceDIte]; exact (Classical.choose_spec (hq_ex j hj)).2.2
  have hq_strict : ∀ j₁ j₂ : ℕ, j₁ < M → j₂ < M → j₁ < j₂ → (q j₂).natDegree < (q j₁).natDegree := by
    intro j₁ j₂ hj₁ hj₂ hlt
    rw [hq_deg j₁ hj₁, hq_deg j₂ hj₂]
    have hcol : colHeight lam H (j₂ + 1) ≤ colHeight lam H (j₁ + 1) := by
      apply Finset.card_le_card; intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
      exact ⟨hr.1, by omega⟩
    omega
  -- Step 2: For each a < N, j < M, fermionic QQ gives c_{a,j} ≠ 0 and polynomial r a j!
  have hQNM : Q (Finset.range N) (Finset.range M) = 1 := hbd N M hNM
  have hr_ex : ∀ a j : ℕ, a < N → j < M →
      ∃ (c : ℂ) (rp : Polynomial ℂ), c ≠ 0 ∧
        Q ((Finset.range N).erase a) ((Finset.range M).erase j) =
          constR c⁻¹ * algebraMap (Polynomial ℂ) (RatFunc ℂ) rp ∧
        shiftHalfP hbar (-1) rp - shiftHalfP hbar 1 rp = p a * q j := by
    intro a j ha hj
    have hAsub : insert a ((Finset.range N).erase a) ⊆ Finset.range H := by
      rw [Finset.insert_erase (Finset.mem_range.2 ha)]; exact Finset.range_mono hNH
    have hJsub : insert j ((Finset.range M).erase j) ⊆ Finset.range (lam 0) := by
      rw [Finset.insert_erase (Finset.mem_range.2 hj)]; exact Finset.range_mono hM_le
    rcases hQ.2.2 ((Finset.range N).erase a) ((Finset.range M).erase j) a j hAsub hJsub
      (Finset.notMem_erase a _) (Finset.notMem_erase j _) with ⟨c, hc, hrel⟩
    rw [Finset.insert_erase (Finset.mem_range.2 ha), Finset.insert_erase (Finset.mem_range.2 hj), hQNM] at hrel
    simp only [map_one, one_mul, mul_one] at hrel
    have hpoly_aj : IsPolyR (Q ((Finset.range N).erase a) ((Finset.range M).erase j)) := by
      apply isPolyR_of_shift_sub' hh
      apply isPolyR_of_const_mul hc
      rw [← hrel]
      exact isPolyR_mul ⟨q j, hq_spec j hj⟩ ⟨p a, hp_spec a ha⟩
    rcases hpoly_aj with ⟨rp0, hrp0⟩
    refine ⟨c, Polynomial.C c * rp0, hc, ?_, ?_⟩
    · dsimp only [constR]
      rw [hrp0, map_mul, ← mul_assoc, ← map_mul, ← Polynomial.C_mul,
          inv_mul_cancel₀ hc, Polynomial.C_1, map_one, one_mul]
    · apply IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
      simp only [map_sub, map_mul, shiftHalfP, Int.cast_neg, Int.cast_one, neg_one_mul, one_mul]
      rw [← shiftR_algebraMap, ← shiftR_algebraMap, ← hp_spec a ha, ← hq_spec j hj,
          mul_comm (Q ((Finset.range N).erase a) (Finset.range M)), hrel, hrp0]
      simp only [map_mul, shiftR_algebraMap, constR]
      have hsc : ∀ δ, shiftP δ (Polynomial.C c) = Polynomial.C c := fun δ => by simp [shiftP]
      rw [hsc, hsc]
      ring
  let r : ℕ → ℕ → Polynomial ℂ := fun a j =>
    if h : a < N ∧ j < M then
      Classical.choose (Classical.choose_spec (hr_ex a j h.1 h.2))
    else 0
  have hr_rel : ∀ a j : ℕ, shiftHalfP hbar (-1) (r a j) - shiftHalfP hbar 1 (r a j) = p a * q j := by
    intro a j
    by_cases h : a < N ∧ j < M
    · simp only [r, h, ↓reduceDIte]
      exact (Classical.choose_spec (Classical.choose_spec (hr_ex a j h.1 h.2))).2.2
    · have hpq0 : p a * q j = 0 := by
        by_cases ha : a < N
        · have hj : ¬ j < M := fun hj => h ⟨ha, hj⟩
          simp [q, hj]
        · simp [p, ha]
      simp [r, h, hpq0, shiftHalfP, shiftP]
  -- Step 3: Strong induction on n = I.card + K.card!
  have hind : ∀ (n : ℕ) (I K : Finset ℕ), I ⊆ Finset.range N → K ⊆ Finset.range M →
      I.card + K.card = n →
      ∃ γ : ℂ, γ ≠ 0 ∧ Q (Finset.range N \ I) (Finset.range M \ K) =
        constR γ * algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r I K) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro I K hIN hKM hcard
      by_cases hI2 : 2 ≤ I.card ∧ K.card ≤ I.card
      · -- Bosonic-1 step on I!
        rcases Finset.one_lt_card.1 (by omega : 1 < I.card) with ⟨a, ha, b, hb, hab⟩
        set Ia := I.erase a
        set Ib := I.erase b
        set Iab := Ia.erase b
        have hb_Ia : b ∈ Ia := Finset.mem_erase.2 ⟨hab.symm, hb⟩
        have hIa_sub : Ia ⊆ Finset.range N := (Finset.erase_subset a I).trans hIN
        have hIb_sub : Ib ⊆ Finset.range N := (Finset.erase_subset b I).trans hIN
        have hIab_sub : Iab ⊆ Finset.range N := (Finset.erase_subset b Ia).trans hIa_sub
        have hcIa : Ia.card + 1 = I.card := Finset.card_erase_add_one ha
        have hcIb : Ib.card + 1 = I.card := Finset.card_erase_add_one hb
        have hcIab : Iab.card + 1 = Ia.card := Finset.card_erase_add_one hb_Ia
        rcases ih (Ia.card + K.card) (by omega) Ia K hIa_sub hKM rfl with ⟨γa, hγa, hQa⟩
        rcases ih (Ib.card + K.card) (by omega) Ib K hIb_sub hKM rfl with ⟨γb, hγb, hQb⟩
        rcases ih (Iab.card + K.card) (by omega) Iab K hIab_sub hKM rfl with ⟨γ0, hγ0, hQ0⟩
        -- Apply Bosonic-1 QQ to A = range N \ I, a, b, J = range M \ K!
        have haN : a ∈ Finset.range N := hIN ha
        have hbN : b ∈ Finset.range N := hIN hb
        have hins_a : insert a (Finset.range N \ I) = Finset.range N \ Ia := by
          ext x; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase, Ia]
          by_cases hxa : x = a
          · subst hxa; simp [haN]
          · simp [hxa]
        have hins_b : insert b (Finset.range N \ I) = Finset.range N \ Ib := by
          ext x; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase, Ib]
          by_cases hxb : x = b
          · subst hxb; simp [hbN]
          · simp [hxb]
        have hins_ab : insert a (insert b (Finset.range N \ I)) = Finset.range N \ Iab := by
          ext x; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase, Iab, Ia]
          by_cases hxa : x = a
          · subst hxa; simp [haN, hab]
          · by_cases hxb : x = b
            · subst hxb; simp [hbN]
            · simp [hxa, hxb]
        have hAsub : insert a (insert b (Finset.range N \ I)) ⊆ Finset.range H := by
          rw [hins_ab]; exact Finset.sdiff_subset.trans (Finset.range_mono hNH)
        have hJsub : Finset.range M \ K ⊆ Finset.range (lam 0) :=
          Finset.sdiff_subset.trans (Finset.range_mono hM_le)
        rcases hQ.1 (Finset.range N \ I) (Finset.range M \ K) a b hAsub hJsub
          (fun h => (Finset.mem_sdiff.1 h).2 ha) (fun h => (Finset.mem_sdiff.1 h).2 hb) hab with ⟨c, hc, hrel⟩
        rw [hins_ab, hins_a, hins_b, hQ0, hQa, hQb] at hrel
        rcases detKT_bosonic_I hbar p q r hr_rel I K hI2.2 ha hb hab with ⟨ε, hε⟩
        have hD_rel : algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r Iab K) *
            algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r I K) =
            constR (ε : ℂ) *
              (shiftR (hbar / 2) (algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r Ia K)) *
               shiftR (-(hbar / 2)) (algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r Ib K)) -
               shiftR (-(hbar / 2)) (algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r Ia K)) *
               shiftR (hbar / 2) (algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r Ib K))) := by
          have := congrArg (algebraMap (Polynomial ℂ) (RatFunc ℂ)) hε
          simp only [map_mul, map_sub, shiftHalfP, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul] at this
          rw [← shiftR_algebraMap, ← shiftR_algebraMap, ← shiftR_algebraMap, ← shiftR_algebraMap] at this
          convert this using 2
          simp [constR]
        have hdet_ne : detKT hbar p q r Iab K ≠ 0 :=
          detKT_ne_zero hh p q r hr_rel Iab K
            (fun x hx => hp_ne x (Finset.mem_range.1 (hIab_sub hx)))
            (fun x₁ hx₁ x₂ hx₂ hlt => hp_strict x₁ x₂
              (Finset.mem_range.1 (hIab_sub hx₁)) (Finset.mem_range.1 (hIab_sub hx₂)) hlt)
            (fun y hy => hq_ne y (Finset.mem_range.1 (hKM hy)))
            (fun y₁ hy₁ y₂ hy₂ hlt => hq_strict y₁ y₂
              (Finset.mem_range.1 (hKM hy₁)) (Finset.mem_range.1 (hKM hy₂)) hlt)
        have hQ0_ne : constR γ0 * algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r Iab K) ≠ 0 := by
          refine mul_ne_zero ?_ ?_
          · intro h0
            exact hγ0 (Polynomial.C_eq_zero.1
              (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) (by simpa [constR] using h0)))
          · intro h0
            exact hdet_ne (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) (by simpa using h0))
        have hε_ne : ((ε : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 (Units.ne_zero ε)
        have hγ_ne : c * γa * γb * (γ0 * ((ε : ℤ) : ℂ))⁻¹ ≠ 0 := by
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc hγa) hγb) (inv_ne_zero (mul_ne_zero hγ0 hε_ne))
        refine ⟨c * γa * γb * (γ0 * ((ε : ℤ) : ℂ))⁻¹, hγ_ne, ?_⟩
        have hconst_mul : ∀ x y : ℂ, constR (x * y) = constR x * constR y := fun x y => by
          simp [constR]
        have hconst_inv : ∀ x : ℂ, x ≠ 0 → constR x * constR x⁻¹ = 1 := fun x hx => by
          rw [← hconst_mul, mul_inv_cancel₀ hx]; simp [constR]
        have hrel' : (constR γ0 * algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r Iab K)) *
            Q (Finset.range N \ I) (Finset.range M \ K) =
            (constR γ0 * algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r Iab K)) *
              (constR (c * γa * γb * (γ0 * ((ε : ℤ) : ℂ))⁻¹) *
                algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r I K)) := by
          rw [hrel]
          simp only [map_mul, shiftR_constR]
          have h1 : constR γ0 * constR (c * γa * γb * (γ0 * ((ε : ℤ) : ℂ))⁻¹) =
              constR (c * γa * γb) * constR (((ε : ℤ) : ℂ)⁻¹) := by
            rw [← hconst_mul, ← hconst_mul]; congr 1; field_simp [hγ0, hε_ne]
          have h2 : constR (((ε : ℤ) : ℂ)⁻¹) * constR ((ε : ℤ) : ℂ) = 1 := by
            rw [mul_comm]; exact hconst_inv _ hε_ne
          calc constR c * (constR γa * shiftR (hbar / 2) (algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r Ia K)) *
                  (constR γb * shiftR (-(hbar / 2)) (algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r Ib K))) -
                  constR γa * shiftR (-(hbar / 2)) (algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r Ia K)) *
                  (constR γb * shiftR (hbar / 2) (algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r Ib K))))
              = constR (c * γa * γb) * (shiftR (hbar / 2) (algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r Ia K)) *
                  shiftR (-(hbar / 2)) (algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r Ib K)) -
                  shiftR (-(hbar / 2)) (algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r Ia K)) *
                  shiftR (hbar / 2) (algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r Ib K))) := by
                simp only [hconst_mul]; ring
            _ = constR (c * γa * γb) * (constR (((ε : ℤ) : ℂ)⁻¹) *
                  (algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r Iab K) *
                   algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r I K))) := by
                rw [hD_rel, ← mul_assoc (constR (((ε : ℤ) : ℂ)⁻¹)), h2, one_mul]
            _ = _ := by rw [← mul_assoc (constR (c * γa * γb)), ← h1]; ring
        exact mul_left_cancel₀ hQ0_ne hrel'
      · by_cases hK2 : 2 ≤ K.card ∧ I.card ≤ K.card
        · -- Bosonic-2 step on K!
          rcases Finset.one_lt_card.1 (by omega : 1 < K.card) with ⟨i, hi, j, hj, hij⟩
          set Ki := K.erase i
          set Kj := K.erase j
          set Kij := Ki.erase j
          have hj_Ki : j ∈ Ki := Finset.mem_erase.2 ⟨hij.symm, hj⟩
          have hKi_sub : Ki ⊆ Finset.range M := (Finset.erase_subset i K).trans hKM
          have hKj_sub : Kj ⊆ Finset.range M := (Finset.erase_subset j K).trans hKM
          have hKij_sub : Kij ⊆ Finset.range M := (Finset.erase_subset j Ki).trans hKi_sub
          have hcKi : Ki.card + 1 = K.card := Finset.card_erase_add_one hi
          have hcKj : Kj.card + 1 = K.card := Finset.card_erase_add_one hj
          have hcKij : Kij.card + 1 = Ki.card := Finset.card_erase_add_one hj_Ki
          rcases ih (I.card + Ki.card) (by omega) I Ki hIN hKi_sub rfl with ⟨γi, hγi, hQi⟩
          rcases ih (I.card + Kj.card) (by omega) I Kj hIN hKj_sub rfl with ⟨γj, hγj, hQj⟩
          rcases ih (I.card + Kij.card) (by omega) I Kij hIN hKij_sub rfl with ⟨γ0, hγ0, hQ0⟩
          have hiM : i ∈ Finset.range M := hKM hi
          have hjM : j ∈ Finset.range M := hKM hj
          have hins_i : insert i (Finset.range M \ K) = Finset.range M \ Ki := by
            ext x; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase, Ki]
            by_cases hxi : x = i
            · subst hxi; simp [hiM]
            · simp [hxi]
          have hins_j : insert j (Finset.range M \ K) = Finset.range M \ Kj := by
            ext x; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase, Kj]
            by_cases hxj : x = j
            · subst hxj; simp [hjM]
            · simp [hxj]
          have hins_ij : insert i (insert j (Finset.range M \ K)) = Finset.range M \ Kij := by
            ext x; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase, Kij, Ki]
            by_cases hxi : x = i
            · subst hxi; simp [hiM, hij]
            · by_cases hxj : x = j
              · subst hxj; simp [hjM]
              · simp [hxi, hxj]
          have hAsub : Finset.range N \ I ⊆ Finset.range H :=
            Finset.sdiff_subset.trans (Finset.range_mono hNH)
          have hJsub : insert i (insert j (Finset.range M \ K)) ⊆ Finset.range (lam 0) := by
            rw [hins_ij]; exact Finset.sdiff_subset.trans (Finset.range_mono hM_le)
          rcases hQ.2.1 (Finset.range N \ I) (Finset.range M \ K) i j hAsub hJsub
            (fun h => (Finset.mem_sdiff.1 h).2 hi) (fun h => (Finset.mem_sdiff.1 h).2 hj) hij with ⟨c, hc, hrel⟩
          rw [hins_ij, hins_i, hins_j, hQ0, hQi, hQj] at hrel
          rcases detKT_bosonic_K hbar p q r hr_rel I K hK2.2 hi hj hij with ⟨ε, hε⟩
          have hD_rel : algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r I Kij) *
              algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r I K) =
              constR (ε : ℂ) *
                (shiftR (hbar / 2) (algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r I Ki)) *
                 shiftR (-(hbar / 2)) (algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r I Kj)) -
                 shiftR (-(hbar / 2)) (algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r I Ki)) *
                 shiftR (hbar / 2) (algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r I Kj))) := by
            have := congrArg (algebraMap (Polynomial ℂ) (RatFunc ℂ)) hε
            simp only [map_mul, map_sub, shiftHalfP, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul] at this
            rw [← shiftR_algebraMap, ← shiftR_algebraMap, ← shiftR_algebraMap, ← shiftR_algebraMap] at this
            convert this using 2
            simp [constR]
          have hdet_ne : detKT hbar p q r I Kij ≠ 0 :=
            detKT_ne_zero hh p q r hr_rel I Kij
              (fun x hx => hp_ne x (Finset.mem_range.1 (hIN hx)))
              (fun x₁ hx₁ x₂ hx₂ hlt => hp_strict x₁ x₂
                (Finset.mem_range.1 (hIN hx₁)) (Finset.mem_range.1 (hIN hx₂)) hlt)
              (fun y hy => hq_ne y (Finset.mem_range.1 (hKij_sub hy)))
              (fun y₁ hy₁ y₂ hy₂ hlt => hq_strict y₁ y₂
                (Finset.mem_range.1 (hKij_sub hy₁)) (Finset.mem_range.1 (hKij_sub hy₂)) hlt)
          have hQ0_ne : constR γ0 * algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r I Kij) ≠ 0 := by
            refine mul_ne_zero ?_ ?_
            · intro h0
              exact hγ0 (Polynomial.C_eq_zero.1
                (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) (by simpa [constR] using h0)))
            · intro h0
              exact hdet_ne (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) (by simpa using h0))
          have hε_ne : ((ε : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 (Units.ne_zero ε)
          have hγ_ne : c * γi * γj * (γ0 * ((ε : ℤ) : ℂ))⁻¹ ≠ 0 :=
            mul_ne_zero (mul_ne_zero (mul_ne_zero hc hγi) hγj) (inv_ne_zero (mul_ne_zero hγ0 hε_ne))
          refine ⟨c * γi * γj * (γ0 * ((ε : ℤ) : ℂ))⁻¹, hγ_ne, ?_⟩
          have hconst_mul : ∀ x y : ℂ, constR (x * y) = constR x * constR y := fun x y => by
            simp [constR]
          have hconst_inv : ∀ x : ℂ, x ≠ 0 → constR x * constR x⁻¹ = 1 := fun x hx => by
            rw [← hconst_mul, mul_inv_cancel₀ hx]; simp [constR]
          have hrel' : (constR γ0 * algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r I Kij)) *
              Q (Finset.range N \ I) (Finset.range M \ K) =
              (constR γ0 * algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r I Kij)) *
                (constR (c * γi * γj * (γ0 * ((ε : ℤ) : ℂ))⁻¹) *
                  algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r I K)) := by
            rw [hrel]
            simp only [map_mul, shiftR_constR]
            have h1 : constR γ0 * constR (c * γi * γj * (γ0 * ((ε : ℤ) : ℂ))⁻¹) =
                constR (c * γi * γj) * constR (((ε : ℤ) : ℂ)⁻¹) := by
              rw [← hconst_mul, ← hconst_mul]; congr 1; field_simp [hγ0, hε_ne]
            have h2 : constR (((ε : ℤ) : ℂ)⁻¹) * constR ((ε : ℤ) : ℂ) = 1 := by
              rw [mul_comm]; exact hconst_inv _ hε_ne
            calc constR c * (constR γi * shiftR (hbar / 2) (algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r I Ki)) *
                    (constR γj * shiftR (-(hbar / 2)) (algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r I Kj))) -
                    constR γi * shiftR (-(hbar / 2)) (algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r I Ki)) *
                    (constR γj * shiftR (hbar / 2) (algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r I Kj))))
                = constR (c * γi * γj) * (shiftR (hbar / 2) (algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r I Ki)) *
                    shiftR (-(hbar / 2)) (algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r I Kj)) -
                    shiftR (-(hbar / 2)) (algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r I Ki)) *
                    shiftR (hbar / 2) (algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r I Kj))) := by
                  simp only [hconst_mul]; ring
              _ = constR (c * γi * γj) * (constR (((ε : ℤ) : ℂ)⁻¹) *
                    (algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r I Kij) *
                     algebraMap (Polynomial ℂ) (RatFunc ℂ) (detKT hbar p q r I K))) := by
                  rw [hD_rel, ← mul_assoc (constR (((ε : ℤ) : ℂ)⁻¹)), h2, one_mul]
              _ = _ := by rw [← mul_assoc (constR (c * γi * γj)), ← h1]; ring
          exact mul_left_cancel₀ hQ0_ne hrel'
        · -- Base cases: I.card ≤ 1 and K.card ≤ 1!
          have hI1 : I.card ≤ 1 := by omega
          have hK1 : K.card ≤ 1 := by omega
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hI1 with hI0 | hIeq1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hK1 with hK0 | hKeq1
          · -- (0, 0)
            rw [Finset.card_eq_zero.1 hI0, Finset.card_eq_zero.1 hK0]
            refine ⟨1, one_ne_zero, ?_⟩
            simp [detKT_empty_empty, hQNM, constR]
          · -- (0, 1)
            rw [Finset.card_eq_zero.1 hI0]
            rcases Finset.card_eq_one.1 hKeq1 with ⟨j, rfl⟩
            have hjM : j < M := Finset.mem_range.1 (hKM (Finset.mem_singleton_self j))
            refine ⟨1, one_ne_zero, ?_⟩
            rw [Finset.sdiff_empty, Finset.sdiff_singleton_eq_erase, detKT_empty_singleton, hq_spec j hjM]
            simp [constR]
          · -- (1, 0)
            rw [Finset.card_eq_zero.1 hK0]
            rcases Finset.card_eq_one.1 hIeq1 with ⟨a, rfl⟩
            have haN : a < N := Finset.mem_range.1 (hIN (Finset.mem_singleton_self a))
            refine ⟨1, one_ne_zero, ?_⟩
            rw [Finset.sdiff_empty, Finset.sdiff_singleton_eq_erase, detKT_singleton_empty, hp_spec a haN]
            simp [constR]
          · -- (1, 1)
            rcases Finset.card_eq_one.1 hIeq1 with ⟨a, rfl⟩
            rcases Finset.card_eq_one.1 hKeq1 with ⟨j, rfl⟩
            have haN : a < N := Finset.mem_range.1 (hIN (Finset.mem_singleton_self a))
            have hjM : j < M := Finset.mem_range.1 (hKM (Finset.mem_singleton_self j))
            let c := Classical.choose (hr_ex a j haN hjM)
            have hspec := Classical.choose_spec (Classical.choose_spec (hr_ex a j haN hjM))
            refine ⟨c⁻¹, inv_ne_zero hspec.1, ?_⟩
            rw [Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase, detKT_singleton_singleton]
            have hr_eq : r a j = Classical.choose (Classical.choose_spec (hr_ex a j haN hjM)) := by
              simp [r, haN, hjM]
            rw [hr_eq]
            exact hspec.2.1
  intro A J hAN hJM
  set I := Finset.range N \ A
  set K := Finset.range M \ J
  have hAI : Finset.range N \ I = A := Finset.sdiff_sdiff_eq_self hAN
  have hJK : Finset.range M \ K = J := Finset.sdiff_sdiff_eq_self hJM
  rcases hind (I.card + K.card) I K Finset.sdiff_subset Finset.sdiff_subset rfl with ⟨γ, _, hQeq⟩
  rw [hAI, hJK] at hQeq
  rw [hQeq]
  exact isPolyR_mul (isPolyR_constR γ) ⟨detKT hbar p q r I K, rfl⟩

/-! =======================================================================
    PROOF OF CLAIM 5: MOMENTUM QUANTISATION CONDITION FROM SU(2) Q-SYSTEM
    ======================================================================= -/

private theorem wronskian_momentum_quant {L : ℕ} (hL : 1 ≤ L) {hbar c : ℂ} (hh : hbar ≠ 0) (hc : c ≠ 0)
    (Q Qt : Polynomial ℂ)
    (hw : Polynomial.C c * Polynomial.X ^ L =
      shiftP (hbar / 2) Q * shiftP (-(hbar / 2)) Qt -
      shiftP (-(hbar / 2)) Q * shiftP (hbar / 2) Qt) :
    (Q.eval (hbar / 2)) ^ L - (Q.eval (-(hbar / 2))) ^ L = 0 := by
  have hQ0 : Q ≠ 0 := by
    intro h0; rw [h0] at hw
    have hev := congrArg (Polynomial.eval 1) hw
    simp [eval_shiftP, hc] at hev
  -- Split Q into linear factors over ℂ
  have hsplit : Q = Polynomial.C Q.leadingCoeff * (Q.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.splits Q).natDegree_eq_card_roots.symm).symm
  -- Case 1: Q^+ and Q^- share a root (i.e. ∃ r s ∈ Q.roots, r - s = hbar)
  by_cases hex : ∃ r ∈ Q.roots, ∃ s ∈ Q.roots, r - s = hbar
  · rcases hex with ⟨r, hr, s, hs, hrs⟩
    have hr0 : Q.eval r = 0 := (Polynomial.mem_roots hQ0).1 hr
    have hs0 : Q.eval s = 0 := (Polynomial.mem_roots hQ0).1 hs
    set z := s + hbar / 2
    have hzr : z + hbar / 2 = r := by dsimp only [z]; linear_combination -hrs
    have hzs : z + -(hbar / 2) = s := by dsimp only [z]; ring
    have hev := congrArg (Polynomial.eval z) hw
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
               Polynomial.eval_sub, eval_shiftP, hzr, hzs, hr0, hs0, zero_mul, sub_self] at hev
    have hz0 : z = 0 := by
      rcases mul_eq_zero.1 hev with hc0 | hpow0
      · exact absurd hc0 hc
      · exact eq_zero_of_pow_eq_zero hpow0
    have hr_val : r = hbar / 2 := by rw [← hzr, hz0, zero_add]
    have hs_val : s = -(hbar / 2) := by rw [← hzs, hz0, zero_add]
    have hqp0 : Q.eval (hbar / 2) = 0 := by rw [← hr_val]; exact hr0
    have hqm0 : Q.eval (-(hbar / 2)) = 0 := by rw [← hs_val]; exact hs0
    rw [hqp0, hqm0, zero_pow (by omega), sub_self]
  · -- Case 2: No two roots differ by hbar! Multiply Baxter equation over all roots r ∈ Q.roots!
    push_neg at hex
    have hbax := prove_claim_3 L hbar c hc Q Qt hw
    -- For each root r ∈ Q.roots: (r + hbar/2)^L * Q(r - hbar) = -((r - hbar/2)^L * Q(r + hbar))
    have hroot_eq : ∀ r ∈ Q.roots,
        (r + hbar / 2) ^ L * Q.eval (r - hbar) = -((r - hbar / 2) ^ L * Q.eval (r + hbar)) := by
      intro r hr
      have hr0 : Q.eval r = 0 := (Polynomial.mem_roots hQ0).1 hr
      have hev := congrArg (Polynomial.eval r) hbax
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
                 eval_shiftP, hr0, mul_zero] at hev
      have h1 : r + -hbar = r - hbar := by ring
      have h2 : r + -(hbar / 2) = r - hbar / 2 := by ring
      rw [h1, h2] at hev
      linear_combination hev
    -- Take product over all r ∈ Q.roots!
    have hprod_eq : (Q.roots.map (fun r => (r + hbar / 2) ^ L * Q.eval (r - hbar))).prod =
        (Q.roots.map (fun r => -((r - hbar / 2) ^ L * Q.eval (r + hbar)))).prod := by
      congr 1; exact Multiset.map_congr rfl hroot_eq
    -- Helper: Q.eval z = Q.leadingCoeff * ∏_{s ∈ Q.roots} (z - s)
    have hevalQ : ∀ z : ℂ, Q.eval z = Q.leadingCoeff * (Q.roots.map (fun s => z - s)).prod := by
      intro z
      conv_lhs => rw [hsplit]
      simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
    -- Product of (r + hbar/2)^L over Q.roots = ((-1)^m * Q.leadingCoeff⁻¹ * Q.eval (-hbar/2))^L
    have hlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hQ0
    have hsign_prod : ∀ (S : Multiset ℂ) (f : ℂ → ℂ),
        (S.map (fun r => -(f r))).prod = (-1 : ℂ) ^ (Multiset.card S) * (S.map f).prod := by
      intro S f
      induction S using Multiset.induction_on with
      | empty => simp
      | cons a s ih => simp [ih]; ring
    have hmul_prod : ∀ (S : Multiset ℂ) (f g : ℂ → ℂ),
        (S.map (fun r => f r * g r)).prod = (S.map f).prod * (S.map g).prod := by
      intro S f g
      induction S using Multiset.induction_on with
      | empty => simp
      | cons a s ih => simp [ih]; ring
    have hconst_prod : ∀ (S : Multiset ℂ) (a : ℂ),
        (S.map (fun _ => a)).prod = a ^ (Multiset.card S) := by
      intro S a
      induction S using Multiset.induction_on with
      | empty => simp
      | cons x s ih => simp [ih, pow_succ']
    have hpow_prod : ∀ (S : Multiset ℂ) (f : ℂ → ℂ) (k : ℕ),
        (S.map (fun r => (f r) ^ k)).prod = ((S.map f).prod) ^ k := by
      intro S f k
      induction S using Multiset.induction_on with
      | empty => simp
      | cons x s ih => simp [ih, mul_pow]
    set m := Multiset.card Q.roots
    set P_minus := (Q.roots.map (fun r => (Q.roots.map (fun s => r - s - hbar)).prod)).prod
    set P_plus := (Q.roots.map (fun r => (Q.roots.map (fun s => r - s + hbar)).prod)).prod
    -- Relate P_plus and P_minus by swapping r and s!
    have hswap : ∀ (S T : Multiset ℂ) (f : ℂ → ℂ → ℂ),
        (S.map (fun r => (T.map (fun s => f r s)).prod)).prod =
        (T.map (fun s => (S.map (fun r => f r s)).prod)).prod := by
      intro S T f
      induction S using Multiset.induction_on with
      | empty => simp [hconst_prod]
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, ih]
        rw [← hmul_prod]
    have hP_rel : P_plus = (-1 : ℂ) ^ (m * m) * P_minus := by
      dsimp only [P_plus, P_minus]
      rw [hswap Q.roots Q.roots (fun r s => r - s + hbar)]
      have h1 : ∀ s : ℂ, (Q.roots.map (fun r => r - s + hbar)).prod =
          (-1 : ℂ) ^ m * (Q.roots.map (fun r => s - r - hbar)).prod := by
        intro s
        rw [← hsign_prod]
        congr 1; exact Multiset.map_congr rfl (fun r _ => by ring)
      rw [Multiset.map_congr rfl (fun s _ => h1 s), hmul_prod, hconst_prod, ← pow_mul]
    have hP_ne : P_minus ≠ 0 := by
      dsimp only [P_minus]
      apply Multiset.prod_ne_zero
      intro hx
      rcases Multiset.mem_map.1 hx with ⟨r, hr, hr0⟩
      apply Multiset.prod_ne_zero (s := Q.roots.map (fun s => r - s - hbar)) _ hr0
      intro hy
      rcases Multiset.mem_map.1 hy with ⟨s, hs, hs0⟩
      exact hex r hr s hs (by linear_combination hs0)
    -- Rewrite hprod_eq in terms of Q.eval (±hbar/2) and P_minus!
    have hLHS_simp : (Q.roots.map (fun r => (r + hbar / 2) ^ L * Q.eval (r - hbar))).prod =
        ((-1 : ℂ) ^ m * (Q.roots.map (fun r => -(hbar / 2) - r)).prod) ^ L * (Q.leadingCoeff ^ m * P_minus) := by
      rw [hmul_prod, hpow_prod]
      congr 1
      · congr 1
        rw [← hsign_prod]
        congr 1; exact Multiset.map_congr rfl (fun r _ => by ring)
      · have hq : ∀ r ∈ Q.roots, Q.eval (r - hbar) = Q.leadingCoeff * (Q.roots.map (fun s => r - s - hbar)).prod := by
          intro r _
          rw [hevalQ]
          congr 2; exact Multiset.map_congr rfl (fun s _ => by ring)
        rw [Multiset.map_congr rfl hq, hmul_prod, hconst_prod]
    have hRHS_simp : (Q.roots.map (fun r => -((r - hbar / 2) ^ L * Q.eval (r + hbar)))).prod =
        (-1 : ℂ) ^ m * (((-1 : ℂ) ^ m * (Q.roots.map (fun r => hbar / 2 - r)).prod) ^ L * (Q.leadingCoeff ^ m * P_plus)) := by
      rw [hsign_prod, hmul_prod, hpow_prod]
      congr 2
      · congr 1
        rw [← hsign_prod]
        congr 1; exact Multiset.map_congr rfl (fun r _ => by ring)
      · have hq : ∀ r ∈ Q.roots, Q.eval (r + hbar) = Q.leadingCoeff * (Q.roots.map (fun s => r - s + hbar)).prod := by
          intro r _
          rw [hevalQ]
          congr 2; exact Multiset.map_congr rfl (fun s _ => by ring)
        rw [Multiset.map_congr rfl hq, hmul_prod, hconst_prod]
    rw [hLHS_simp, hRHS_simp, hP_rel] at hprod_eq
    have hsign_even : (-1 : ℂ) ^ m * (-1 : ℂ) ^ (m * m) = 1 := by
      rw [← pow_add]
      have hev : Even (m + m * m) := by
        rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨k + 2 * k * k, by rw [hk]; ring⟩
        · exact ⟨2 * k * k + 3 * k + 1, by rw [hk]; ring⟩
      exact Even.neg_one_pow hev
    have hfac_ne : ((-1 : ℂ) ^ m) ^ L * Q.leadingCoeff ^ m * P_minus ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero m hlc)) hP_ne
      exact pow_ne_zero L (pow_ne_zero m (by norm_num))
    have hcancel : (((-1 : ℂ) ^ m) ^ L * Q.leadingCoeff ^ m * P_minus) *
        ((Q.roots.map (fun r => -(hbar / 2) - r)).prod) ^ L =
        (((-1 : ℂ) ^ m) ^ L * Q.leadingCoeff ^ m * P_minus) *
        ((Q.roots.map (fun r => hbar / 2 - r)).prod) ^ L := by
      calc (((-1 : ℂ) ^ m) ^ L * Q.leadingCoeff ^ m * P_minus) * ((Q.roots.map (fun r => -(hbar / 2) - r)).prod) ^ L
          = ((-1 : ℂ) ^ m * (Q.roots.map (fun r => -(hbar / 2) - r)).prod) ^ L * (Q.leadingCoeff ^ m * P_minus) := by
            rw [mul_pow]; ring
        _ = (-1 : ℂ) ^ m * (((-1 : ℂ) ^ m * (Q.roots.map (fun r => hbar / 2 - r)).prod) ^ L *
              (Q.leadingCoeff ^ m * ((-1 : ℂ) ^ (m * m) * P_minus))) := hprod_eq
        _ = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ (m * m)) *
              ((((-1 : ℂ) ^ m) ^ L * Q.leadingCoeff ^ m * P_minus) *
               ((Q.roots.map (fun r => hbar / 2 - r)).prod) ^ L) := by
            rw [mul_pow]; ring
        _ = _ := by rw [hsign_even, one_mul]
    have hpeq := mul_left_cancel₀ hfac_ne hcancel
    rw [hevalQ (hbar / 2), hevalQ (-(hbar / 2)), mul_pow, mul_pow, hpeq, sub_self]

theorem prove_claim_5 : claim_5 := by
  intro L M hL h2M hbar hh Q hQ hQ00 hpoly hbd hnz
  have hanti : Antitone (su2Diagram L M) := by
    intro a b hab
    match a, b with
    | 0, 0 => exact le_refl _
    | 0, 1 => simp [su2Diagram]; omega
    | 0, _ + 2 => simp [su2Diagram]
    | 1, 0 => omega
    | 1, 1 => exact le_refl _
    | 1, _ + 2 => simp [su2Diagram]
    | _ + 2, 0 => omega
    | _ + 2, 1 => omega
    | _ + 2, _ + 2 => simp [su2Diagram]
  have hH : ∀ r, 2 ≤ r → su2Diagram L M r = 0 := by
    intro r hr; rcases r with _ | _ | k <;> [omega; omega; rfl]
  by_cases hM0 : M = 0
  · -- M = 0: (1, 0) is on the boundary of (L, 0), so Q {0} ∅ = 1!
    subst hM0
    have hbd10 : OnYoungBoundary (su2Diagram L 0) 1 0 := by
      refine ⟨Or.inr (Or.inl ⟨rfl, Or.inr ?_⟩), by simp [su2Diagram]⟩
      simp [su2Diagram]; omega
    have h1 : Q (Finset.range 1) ∅ = 1 := by simpa using hbd 1 0 hbd10
    refine ⟨1, by rw [h1, map_one], by simp⟩
  · -- 1 ≤ M: (2, 0) is on the boundary of (L - M, M)!
    have hbd20 : OnYoungBoundary (su2Diagram L M) 2 0 := by
      refine ⟨Or.inr (Or.inl ⟨rfl, Or.inr ?_⟩), by simp [su2Diagram]⟩
      simp [su2Diagram]; omega
    have hlam0 : su2Diagram L M 0 = L - M := rfl
    have hQ_all := prove_claim_1 (su2Diagram L M) 2 hanti hH hbar hh Q
      (by simpa [hlam0] using hQ) hpoly hbd 2 0 hbd20
    have hQ10_poly : IsPolyR (Q (Finset.range 1) ∅) :=
      hQ_all (Finset.range 1) ∅ (Finset.range_mono (by omega)) (Finset.empty_subset _)
    have hQt_poly : IsPolyR (Q {1} ∅) :=
      hQ_all {1} ∅ (by intro x hx; simp at hx; subst hx; simp) (Finset.empty_subset _)
    rcases hQ10_poly with ⟨Q10, hQ10⟩
    rcases hQt_poly with ⟨Qt, hQt⟩
    refine ⟨Q10, hQ10, ?_⟩
    -- Bosonic-1 QQ on A = ∅, J = ∅, a = 0, b = 1!
    have hAsub : insert 0 (insert 1 (∅ : Finset ℕ)) ⊆ Finset.range 2 := by decide
    have hJsub : (∅ : Finset ℕ) ⊆ Finset.range (L - M) := Finset.empty_subset _
    rcases hQ.1 ∅ ∅ 0 1 hAsub hJsub (Finset.notMem_empty _) (Finset.notMem_empty _) (by omega) with
      ⟨c, hc, hrel⟩
    have h01 : insert 0 (insert 1 (∅ : Finset ℕ)) = Finset.range 2 := by decide
    have h0s : insert 0 (∅ : Finset ℕ) = Finset.range 1 := by decide
    have h1s : insert 1 (∅ : Finset ℕ) = {1} := rfl
    have hQ20 : Q (Finset.range 2) ∅ = 1 := by simpa using hbd 2 0 hbd20
    rw [h01, h0s, h1s, hQ20, one_mul, hQ00, hQ10, hQt] at hrel
    simp only [shiftR_algebraMap, constR] at hrel
    have hw : Polynomial.C c⁻¹ * Polynomial.X ^ L =
        shiftP (hbar / 2) Q10 * shiftP (-(hbar / 2)) Qt -
        shiftP (-(hbar / 2)) Q10 * shiftP (hbar / 2) Qt := by
      apply IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
      simp only [map_mul, map_sub]
      have h1 := congrArg (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c⁻¹) * ·) hrel
      rw [← mul_assoc (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c⁻¹))] at h1
      nth_rw 2 [← map_mul] at h1
      rw [← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1, map_one, one_mul] at h1
      exact h1
    exact wronskian_momentum_quant hL hh (inv_ne_zero hc) Q10 Qt hw

end Audit.A3559

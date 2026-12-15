import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2648s4

noncomputable def Qpoly {F : Type*} [Field F] (p : ℕ → Polynomial F) (ν : ℕ → ℕ) (j : ℕ) : Polynomial F :=
  ∏ i ∈ Finset.Icc 1 j, p i ^ ν i

def RelMod {F : Type*} [Field F] (Q M : Polynomial F) (t f : Polynomial F ⧸ Ideal.span {Q}) : Prop :=
  ∃ x y : Polynomial F, Ideal.Quotient.mk (Ideal.span {Q}) x = t ∧ Ideal.Quotient.mk (Ideal.span {Q}) y = f ∧ x - y ∈ Ideal.span {M}

def InProg {F : Type*} [Field F] {n : ℕ} (Q : Polynomial F) (p : ℕ → Polynomial F) (ν : ℕ → ℕ) (a d : Fin n → Polynomial F) (j : ℕ) (t : Polynomial F ⧸ Ideal.span {Q}) : Prop :=
  ∃ i : Fin n, d i ∣ Qpoly p ν j ∧ ¬ d i ∣ Qpoly p ν (j - 1) ∧ ∃ x : Polynomial F, Ideal.Quotient.mk (Ideal.span {Q}) x = t ∧ x - a i ∈ Ideal.span {d i}

noncomputable def alphaOf {F : Type*} [Field F] {n : ℕ} (Q : Polynomial F) (p : ℕ → Polynomial F) (ν : ℕ → ℕ) (a d : Fin n → Polynomial F) (j : ℕ) (f : Polynomial F ⧸ Ideal.span {Q}) : ℝ :=
  (Nat.card {t : Polynomial F ⧸ Ideal.span {Q} // RelMod Q (Qpoly p ν (j - 1)) t f ∧ InProg Q p ν a d j t} : ℝ) / (Nat.card {t : Polynomial F ⧸ Ideal.span {Q} // RelMod Q (Qpoly p ν (j - 1)) t f} : ℝ)

def CosetSub {F : Type*} [Field F] (Q a g : Polynomial F) (f : Polynomial F ⧸ Ideal.span {Q}) : Prop :=
  ∀ x : Polynomial F, Ideal.Quotient.mk (Ideal.span {Q}) x = f → x - a ∈ Ideal.span {g}

noncomputable def normP {F : Type*} [Field F] (q : ℕ) (x : Polynomial F) : ℝ :=
  (q : ℝ) ^ Polynomial.natDegree x

noncomputable def polyOfVec {F : Type*} [Field F] (N : ℕ) (v : Fin N → F) : Polynomial F :=
  ∑ i : Fin N, Polynomial.monomial (i : ℕ) (v i)

noncomputable def divisorsPoly {F : Type*} [Field F] [Fintype F] [DecidableEq F] (M : Polynomial F) : Finset (Polynomial F) :=
  @Finset.filter (Polynomial F) (fun g => g ∣ M) (fun g => Classical.propDecidable (g ∣ M)) (Finset.image (polyOfVec (M.natDegree + 1)) (Finset.univ : Finset (Fin (M.natDegree + 1) → F)))

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n J s : ℕ) (a d : Fin n → Polynomial F) (p : ℕ → Polynomial F) (ν : ℕ → ℕ) (Q : Polynomial F),
    0 < n →
    0 < J →
    0 < s →
    (∀ i : Fin n, Polynomial.Monic (d i)) →
    (∀ i k : Fin n, i ≤ k → normP (Fintype.card F) (d i) ≤ normP (Fintype.card F) (d k)) →
    (∀ i : Fin n, 1 < normP (Fintype.card F) (d i)) →
    (∀ x : Polynomial F, (Finset.univ.filter (fun i => d i = x)).card ≤ s) →
    (∃ i : Fin n, (Finset.univ.filter (fun k => d k = d i)).card = s) →
    (∀ i : Fin n, d i ∣ Q) →
    (∀ M : Polynomial F, (∀ i : Fin n, d i ∣ M) → Q ∣ M) →
    Q = Qpoly p ν J →
    (∀ i ∈ Finset.Icc 1 J, Polynomial.Monic (p i) ∧ Irreducible (p i) ∧ 0 < ν i) →
    (∀ i ∈ Finset.Icc 1 J, ∀ k ∈ Finset.Icc 1 J, i ≤ k → normP (Fintype.card F) (p i) ≤ normP (Fintype.card F) (p k)) →
    ∀ (f : Polynomial F ⧸ Ideal.span {Q}) (j : ℕ), 1 ≤ j → j ≤ J →
      alphaOf Q p ν a d j f ≤ ∑ r ∈ Finset.Icc 1 (ν j), ∑ g ∈ divisorsPoly (Qpoly p ν (j - 1)), ∑ i : Fin n, @ite ℝ (d i = g * p j ^ r) (Classical.propDecidable (d i = g * p j ^ r)) (@ite ℝ (CosetSub Q (a i) g f) (Classical.propDecidable (CosetSub Q (a i) g f)) ((1 : ℝ) / (normP (Fintype.card F) (p j)) ^ r) 0) 0

end Audit.A2648s4

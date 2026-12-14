import Mathlib

set_option autoImplicit false

namespace Audit.A3222s21

def RegularDeg {V : Type} (deg : V → ℤ) (k : ℤ) : Prop := ∀ v : V, deg v = k
def claim_1 : Prop :=
  ∀ (r : ℕ) (n : Fin r → ℕ) (m : Fin r → ℕ) (kdeg : Fin r → ℕ)
    (lam : ∀ i : Fin r, Fin (n i) → ℝ) (lamL : ∀ i : Fin r, Fin (n i) → ℝ)
    (b bneg : Fin r → ℕ) (degF : ∀ i : Fin r, Fin (n i) → ℤ)
    (degSigma : ((i : Fin r) → Fin (n i)) → ℤ) (degLine : ((i : Fin r) → Fin (n i)) → ℤ)
    (avg : Fin r → ℝ) (avgSigma : ℝ) (msize : ℕ) (bsigma bnegsigma : ℕ)
    (energyLine energyLapLine : ℝ) (addCount : ℤ) (simple : ∀ i : Fin r, Prop),
    (∀ i : Fin r, simple i) →
    (∀ i : Fin r, RegularDeg (degF i) (kdeg i)) →
    (let k : ℕ := ∑ i : Fin r, kdeg i
     let nn : ℕ := ∏ i : Fin r, n i
     let val : ((i : Fin r) → Fin (n i)) → ℝ := fun j => 2 - (k : ℝ) + ∑ i : Fin r, lam i (j i)
     let valL : ((i : Fin r) → Fin (n i)) → ℝ := fun j => 3 * (k : ℝ) - 4 - ∑ i : Fin r, lam i (j i)
     (∀ v : ((i : Fin r) → Fin (n i)), degSigma v = (k : ℤ)) ∧
     (∀ v : ((i : Fin r) → Fin (n i)), degLine v = 2 * ((k : ℤ) - 1)) ∧
     nn = ∏ i : Fin r, n i ∧
     avgSigma = ∑ i : Fin r, avg i ∧
     (msize : ℝ) = (1 / 2) * (nn : ℝ) * avgSigma ∧
     bsigma = ∏ i : Fin r, b i ∧
     bnegsigma = ∏ i : Fin r, bneg i ∧
     addCount = (nn : ℤ) * ((k : ℤ) - 2) ∧
     (Finset.univ.filter (fun j => val j = 2)).card = bsigma ∧
     (∀ j : (i : Fin r) → Fin (n i), val j ≠ 2 → val j < 2 ∧ -2 * ((k : ℝ) - 1) ≤ val j) ∧
     (Finset.univ.filter (fun j => val j = -2 * ((k : ℝ) - 1))).card = bnegsigma ∧
     energyLine = energyLapLine ∧
     energyLine = ∑ j : (i : Fin r) → Fin (n i), |∑ i : Fin r, lam i (j i) + 2 - (k : ℝ)| + 2 * ((k : ℝ) - 2) * (nn : ℝ) ∧
     (∀ j : (i : Fin r) → Fin (n i), valL j = 3 * (k : ℝ) - 4 - ∑ i : Fin r, lam i (j i)) ∧
     (Finset.univ.filter (fun j => valL j = 2 * (k : ℝ) - 4)).card = ∏ i : Fin r, b i ∧
     (∀ j : (i : Fin r) → Fin (n i), valL j ≠ 2 * (k : ℝ) - 4 → 2 * (k : ℝ) - 4 < valL j ∧ valL j ≤ 4 * (k : ℝ) - 6) ∧
     (Finset.univ.filter (fun j => valL j = 4 * (k : ℝ) - 6)).card = bnegsigma)

end Audit.A3222s21

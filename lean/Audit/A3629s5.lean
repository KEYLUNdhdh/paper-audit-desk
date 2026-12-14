import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s5

noncomputable def lamNat {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (r : ℕ) : ℝ :=
  if h : M.IsHermitian ∧ 1 ≤ r ∧ r ≤ m then
    h.1.eigenvalues ⟨m - r, by omega⟩
  else
    0

noncomputable def fmax {k : ℕ} (f : Fin k → ℝ) : ℝ :=
  if h : 0 < k then
    (Finset.univ.image f).max' ⟨f ⟨0, h⟩, Finset.mem_image.mpr ⟨⟨0, h⟩, Finset.mem_univ _, rfl⟩⟩
  else
    0

noncomputable def fmin {k : ℕ} (f : Fin k → ℝ) : ℝ :=
  if h : 0 < k then
    (Finset.univ.image f).min' ⟨f ⟨0, h⟩, Finset.mem_image.mpr ⟨⟨0, h⟩, Finset.mem_univ _, rfl⟩⟩
  else
    0

def loopyOf {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = j then ∑ t : Fin n, A i t else - A i j

def looplessOf {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = j then ∑ t : Fin n, (if t = i then 0 else A i t) else - A i j

def adjOfLoopy {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => if i = j then ∑ t : Fin k, Q i t else - Q i j

noncomputable def schurOf {k m : ℕ} (Q : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Q.submatrix (Fin.castAdd m) (Fin.castAdd m)
    - (Q.submatrix (Fin.castAdd m) (Fin.natAdd k))
      * (Q.submatrix (Fin.natAdd k) (Fin.natAdd k))⁻¹
      * (Q.submatrix (Fin.natAdd k) (Fin.castAdd m))

def irreducibleAdj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, Relation.ReflTransGen (fun a b : Fin n => a ≠ b ∧ A a b ≠ 0) i j

def claim_1 : Prop :=
  ∀ (k m : ℕ), 2 ≤ k → 0 < m →
    ∀ (A Q : Matrix (Fin (k + m)) (Fin (k + m)) ℝ),
      A.IsSymm →
      (∀ i j : Fin (k + m), 0 ≤ A i j) →
      Q = loopyOf A →
      irreducibleAdj A →
      IsUnit (Q.submatrix (Fin.natAdd k) (Fin.natAdd k)).det →
      let L : Matrix (Fin (k + m)) (Fin (k + m)) ℝ := looplessOf A
      let Qred : Matrix (Fin k) (Fin k) ℝ := schurOf Q
      let Ared : Matrix (Fin k) (Fin k) ℝ := adjOfLoopy Qred
      let Lred : Matrix (Fin k) (Fin k) ℝ := looplessOf Ared
      let Qaa : Matrix (Fin k) (Fin k) ℝ := Q.submatrix (Fin.castAdd m) (Fin.castAdd m)
      (∀ r : ℕ, 1 ≤ r → r ≤ k →
        lamNat Q r ≤ lamNat Qred r ∧ lamNat Qred r ≤ lamNat Qaa r ∧ lamNat Qaa r ≤ lamNat Q (r + m))
      ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ k →
        (lamNat L r + fmin (fun i : Fin (k + m) => A i i)
          ≤ lamNat Lred r + fmax (fun i : Fin k => Ared i i))
        ∧
        (lamNat Lred r + fmin (fun i : Fin k => Ared i i)
          ≤ lamNat L (r + m) + fmax (fun i : Fin (k + m) => A i i)))

end Audit.A3629s5

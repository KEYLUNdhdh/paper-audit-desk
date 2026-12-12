import Mathlib

set_option autoImplicit false

namespace Audit.A2675s4

noncomputable def fd1 (f : ℝ → ℝ) : ℝ → ℝ := deriv f

noncomputable def fd2 (f : ℝ → ℝ) : ℝ → ℝ := deriv (deriv f)

noncomputable def fd3 (f : ℝ → ℝ) : ℝ → ℝ := deriv (deriv (deriv f))

noncomputable def fd4 (f : ℝ → ℝ) : ℝ → ℝ := deriv (deriv (deriv (deriv f)))

def myDet2 (a b e f : ℝ) : ℝ := a * f - b * e

def myDet4 (a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 : ℝ) : ℝ :=
  a11 * a22 * a33 * a44 - a11 * a22 * a34 * a43 - a11 * a23 * a32 * a44 +
  a11 * a23 * a34 * a42 + a11 * a24 * a32 * a43 - a11 * a24 * a33 * a42 -
  a12 * a21 * a33 * a44 + a12 * a21 * a34 * a43 + a12 * a23 * a31 * a44 -
  a12 * a23 * a34 * a41 - a12 * a24 * a31 * a43 + a12 * a24 * a33 * a41 +
  a13 * a21 * a32 * a44 - a13 * a21 * a34 * a42 - a13 * a22 * a31 * a44 +
  a13 * a22 * a34 * a41 + a13 * a24 * a31 * a42 - a13 * a24 * a32 * a41 -
  a14 * a21 * a32 * a43 + a14 * a21 * a33 * a42 + a14 * a22 * a31 * a43 -
  a14 * a22 * a33 * a41 - a14 * a23 * a31 * a42 + a14 * a23 * a32 * a41

def claim_1 : Prop :=
  ∀ (phi1 phi2 phi3 phi4 : ℝ → ℝ) (c : ℝ),
    0 < c →
    ContDiff ℝ 4 phi1 →
    ContDiff ℝ 4 phi2 →
    ContDiff ℝ 4 phi3 →
    ContDiff ℝ 4 phi4 →
    (∀ t1 t2 t3 t4 : ℝ,
      t1 ∈ Set.Icc (0 : ℝ) 1 →
      t2 ∈ Set.Icc (0 : ℝ) 1 →
      t3 ∈ Set.Icc (0 : ℝ) 1 →
      t4 ∈ Set.Icc (0 : ℝ) 1 →
      myDet4
        (fd1 phi1 t1) (fd2 phi1 t2) (fd3 phi1 t3) (fd4 phi1 t4)
        (fd1 phi2 t1) (fd2 phi2 t2) (fd3 phi2 t3) (fd4 phi2 t4)
        (fd1 phi3 t1) (fd2 phi3 t2) (fd3 phi3 t3) (fd4 phi3 t4)
        (fd1 phi4 t1) (fd2 phi4 t2) (fd3 phi4 t3) (fd4 phi4 t4) ≠ 0) →
    (∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → phi1 t = t ∧ phi2 t = t ^ 2) →
    (∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → c < |fd3 phi3 t|) →
    ((∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → phi1 t = t ∧ phi2 t = t ^ 2) ∧
      (∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → c < |fd2 phi3 t|) ∧
      (∀ s t : ℝ,
        s ∈ Set.Icc (0 : ℝ) 1 →
        t ∈ Set.Icc (0 : ℝ) 1 →
        c < |myDet2 (fd3 phi3 s) (fd3 phi4 s) (fd4 phi3 t) (fd4 phi4 t)|))

end Audit.A2675s4

import Mathlib

set_option autoImplicit false

namespace Audit.A2670s7

def Tensor3 (a b c : ℕ) : Type :=
  Fin a → Fin b → Fin c → ℝ

noncomputable def frobNormSq {a b c : ℕ} (T : Tensor3 a b c) : ℝ :=
  ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, (T i j k) ^ 2

noncomputable def tucker3 {i1 i2 i3 r1 r2 r3 : ℕ} (C : Tensor3 r1 r2 r3)
    (U1 : Fin i1 → Fin r1 → ℝ) (U2 : Fin i2 → Fin r2 → ℝ)
    (U3 : Fin i3 → Fin r3 → ℝ) : Tensor3 i1 i2 i3 :=
  fun x y z =>
    ∑ a : Fin r1, ∑ b : Fin r2, ∑ c : Fin r3,
      C a b c * U1 x a * U2 y b * U3 z c

def OrthonormalColumns {m r : ℕ} (U : Fin m → Fin r → ℝ) : Prop :=
  ∀ a b : Fin r, ∑ i : Fin m, U i a * U i b =
    (if a = b then (1 : ℝ) else 0)

noncomputable def xSubproblemObjective {i1 i2 i3 r1 r2 r3 : ℕ} (μ : ℝ)
    (Y Sk Zk G1k G2k : Tensor3 i1 i2 i3)
    (C : Tensor3 r1 r2 r3)
    (U1 : Fin i1 → Fin r1 → ℝ) (U2 : Fin i2 → Fin r2 → ℝ)
    (U3 : Fin i3 → Fin r3 → ℝ) : ℝ :=
  μ * frobNormSq
    (fun i j l =>
      tucker3 C U1 U2 U3 i j l -
        (1 / 2 : ℝ) *
          (Y i j l - Sk i j l + Zk i j l +
            (G1k i j l - G2k i j l) / μ))

def claim_1 : Prop :=
  ∀ (i1 i2 i3 r1 r2 r3 : ℕ) (k : ℕ) (μ : ℝ), 0 < μ →
    ∀ (Y : Tensor3 i1 i2 i3) (S Z G1 G2 : ℕ → Tensor3 i1 i2 i3),
      (∃ (U1 : Fin i1 → Fin r1 → ℝ) (U2 : Fin i2 → Fin r2 → ℝ)
          (U3 : Fin i3 → Fin r3 → ℝ),
        OrthonormalColumns U1 ∧ OrthonormalColumns U2 ∧
          OrthonormalColumns U3) →
      ∃ (C : Tensor3 r1 r2 r3)
          (U1 : Fin i1 → Fin r1 → ℝ) (U2 : Fin i2 → Fin r2 → ℝ)
          (U3 : Fin i3 → Fin r3 → ℝ),
        OrthonormalColumns U1 ∧ OrthonormalColumns U2 ∧
          OrthonormalColumns U3 ∧
          ∀ (Cp : Tensor3 r1 r2 r3)
              (U1p : Fin i1 → Fin r1 → ℝ)
              (U2p : Fin i2 → Fin r2 → ℝ)
              (U3p : Fin i3 → Fin r3 → ℝ),
            OrthonormalColumns U1p → OrthonormalColumns U2p →
            OrthonormalColumns U3p →
            xSubproblemObjective μ Y (S k) (Z k) (G1 k) (G2 k)
                C U1 U2 U3 ≤
              xSubproblemObjective μ Y (S k) (Z k) (G1 k) (G2 k)
                Cp U1p U2p U3p

end Audit.A2670s7

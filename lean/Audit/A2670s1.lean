import Mathlib

set_option autoImplicit false

namespace Audit.A2670s1

def Tensor3 (a b c : ℕ) : Type := Fin a → Fin b → Fin c → ℝ

def innerTensor {a b c : ℕ} (X Y : Tensor3 a b c) : ℝ :=
  ∑ i, ∑ j, ∑ k, X i j k * Y i j k

def frobSq {a b c : ℕ} (X : Tensor3 a b c) : ℝ :=
  ∑ i, ∑ j, ∑ k, (X i j k) ^ 2

def tucker3 {r1 r2 r3 a b c : ℕ} (C : Tensor3 r1 r2 r3)
    (U1 : Matrix (Fin a) (Fin r1) ℝ) (U2 : Matrix (Fin b) (Fin r2) ℝ)
    (U3 : Matrix (Fin c) (Fin r3) ℝ) : Tensor3 a b c :=
  fun i j k => ∑ p, ∑ q, ∑ s, C p q s * U1 i p * U2 j q * U3 k s

noncomputable def objective1 {a b c : ℕ} (Y X S N Z G1 G2 : Tensor3 a b c) (mu : ℝ) : ℝ :=
  innerTensor G1 (fun i j k => Y i j k - X i j k - S i j k - N i j k)
    + innerTensor G2 (fun i j k => X i j k - Z i j k)
    + mu / 2 * (frobSq (fun i j k => Y i j k - X i j k - S i j k - N i j k)
      + frobSq (fun i j k => X i j k - Z i j k))

noncomputable def objective2 {a b c r1 r2 r3 : ℕ} (Y S N Z G1 G2 : Tensor3 a b c) (mu : ℝ)
    (C : Tensor3 r1 r2 r3) (U1 : Matrix (Fin a) (Fin r1) ℝ)
    (U2 : Matrix (Fin b) (Fin r2) ℝ) (U3 : Matrix (Fin c) (Fin r3) ℝ) : ℝ :=
  mu * frobSq (fun i j k => tucker3 C U1 U2 U3 i j k
    - (1 / 2) * (Y i j k - S i j k - N i j k + Z i j k
      + (G1 i j k - G2 i j k) / mu))

def claim_1 : Prop :=
  ∀ (a b c r1 r2 r3 : ℕ) (Y S N Z G1 G2 : Tensor3 a b c) (mu : ℝ),
    0 < mu →
    ∀ (X : Tensor3 a b c) (C : Tensor3 r1 r2 r3)
      (U1 : Matrix (Fin a) (Fin r1) ℝ) (U2 : Matrix (Fin b) (Fin r2) ℝ)
      (U3 : Matrix (Fin c) (Fin r3) ℝ),
      (Matrix.transpose U1) * U1 = 1 → (Matrix.transpose U2) * U2 = 1 →
      (Matrix.transpose U3) * U3 = 1 →
      X = tucker3 C U1 U2 U3 →
      ((∀ (X' : Tensor3 a b c) (C' : Tensor3 r1 r2 r3)
          (U1' : Matrix (Fin a) (Fin r1) ℝ) (U2' : Matrix (Fin b) (Fin r2) ℝ)
          (U3' : Matrix (Fin c) (Fin r3) ℝ),
          (Matrix.transpose U1') * U1' = 1 → (Matrix.transpose U2') * U2' = 1 →
          (Matrix.transpose U3') * U3' = 1 →
          X' = tucker3 C' U1' U2' U3' →
          objective1 Y X S N Z G1 G2 mu ≤ objective1 Y X' S N Z G1 G2 mu)
        ↔
        (∀ (C' : Tensor3 r1 r2 r3)
          (U1' : Matrix (Fin a) (Fin r1) ℝ) (U2' : Matrix (Fin b) (Fin r2) ℝ)
          (U3' : Matrix (Fin c) (Fin r3) ℝ),
          (Matrix.transpose U1') * U1' = 1 → (Matrix.transpose U2') * U2' = 1 →
          (Matrix.transpose U3') * U3' = 1 →
          objective2 Y S N Z G1 G2 mu C U1 U2 U3
            ≤ objective2 Y S N Z G1 G2 mu C' U1' U2' U3'))

end Audit.A2670s1

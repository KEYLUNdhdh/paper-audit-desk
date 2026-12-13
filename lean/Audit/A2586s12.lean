import Mathlib

set_option autoImplicit false

namespace Audit.A2586s12

def IsWeighingInt (n k : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1) ∧
  W * W.transpose = (k : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)

def IsWeighingReal (n k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, M i j = 0 ∨ M i j = 1 ∨ M i j = -1) ∧
  M * M.transpose = (k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)

def UnbiasedPair (n k : ℕ) (W₁ W₂ : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsWeighingInt n k W₁ ∧ IsWeighingInt n k W₂ ∧
  IsWeighingReal n k ((Real.sqrt (k : ℝ))⁻¹ • ((W₁ * W₂.transpose).map (fun x : ℤ => (x : ℝ))))

def RowF3 {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : Fin n → ZMod 3 :=
  fun j => ((W i j : ℤ) : ZMod 3)

def C3Code {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) : Submodule (ZMod 3) (Fin n → ZMod 3) :=
  Submodule.span (ZMod 3) (Set.range (RowF3 W))

def IsDualCodeword {n : ℕ} (W₁ : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ZMod 3) : Prop :=
  ∀ y ∈ C3Code W₁, ∑ j : Fin n, x j * y j = 0

def claim_1 : Prop :=
  ∀ (n k : ℕ) (W₁ W₂ : Matrix (Fin n) (Fin n) ℤ),
    UnbiasedPair n k W₁ W₂ →
    k ≡ 0 [MOD 3] →
    ∀ i : Fin n, IsDualCodeword W₁ (RowF3 W₂ i)

end Audit.A2586s12

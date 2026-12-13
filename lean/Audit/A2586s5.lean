import Mathlib

set_option autoImplicit false

namespace Audit.A2586s5

def IsWeighingMat {ι : Type*} [DecidableEq ι] [Fintype ι] (W : Matrix ι ι ℤ) (k : ℤ) : Prop :=
  (∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1) ∧ W * W.transpose = k • (1 : Matrix ι ι ℤ)

def IsLatinSquareMat {n : Nat} (L : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  (∀ i j, 1 ≤ L i j ∧ L i j ≤ n) ∧
  (∀ i a, 1 ≤ a → a ≤ n → ∃! j, L i j = a) ∧
  (∀ j a, 1 ≤ a → a ≤ n → ∃! i, L i j = a)

def IsSuitableMat (L1 L2 : Matrix (Fin 5) (Fin 5) ℕ) : Prop :=
  ∀ r s, ∃! j, L1 r j = L2 s j

def IsUnbiasedMat {ι : Type*} [DecidableEq ι] [Fintype ι] (W1 W2 : Matrix ι ι ℤ) : Prop :=
  ∃ M : Matrix ι ι ℤ, W1 * W2.transpose = (3 : ℤ) • M ∧ IsWeighingMat M 9

def WmatEx : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 1, 1, 1; -1, 0, 1, -1; -1, -1, 0, 1; -1, 1, -1, 0]

def L1matEx : Matrix (Fin 5) (Fin 5) ℕ :=
  !![1, 2, 3, 4, 5; 2, 3, 4, 5, 1; 3, 4, 5, 1, 2; 4, 5, 1, 2, 3; 5, 1, 2, 3, 4]

def L2matEx : Matrix (Fin 5) (Fin 5) ℕ :=
  !![1, 3, 5, 2, 4; 2, 4, 1, 3, 5; 3, 5, 2, 4, 1; 4, 1, 3, 5, 2; 5, 2, 4, 1, 3]

def C1matEx : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 0, 0; 0, 1, 1, 1; 0, 1, 1, 1; 0, 1, 1, 1]

def C2matEx : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, -1, 1; 0, 0, 0, 0; -1, 0, 1, -1; 1, 0, -1, 1]

def C3matEx : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 1, 0, -1; 1, 1, 0, -1; 0, 0, 0, 0; -1, -1, 0, 1]

def C4matEx : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, -1, 1, 0; -1, 1, -1, 0; 1, -1, 1, 0; 0, 0, 0, 0]

def C5matEx : Matrix (Fin 4) (Fin 4) ℤ := 0

def colOuterEx (W : Matrix (Fin 4) (Fin 4) ℤ) (i : Fin 4) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun a b => W a i * W b i

def CfamilyEx (i : ℕ) : Matrix (Fin 4) (Fin 4) ℤ :=
  if i = 1 then C1matEx else if i = 2 then C2matEx else if i = 3 then C3matEx else if i = 4 then C4matEx else 0

def B1matEx : Matrix (Fin 5) (Fin 5) ℕ :=
  !![1, 2, 3, 4, 5; 2, 3, 4, 5, 1; 3, 4, 5, 1, 2; 4, 5, 1, 2, 3; 5, 1, 2, 3, 4]

def B2matEx : Matrix (Fin 5) (Fin 5) ℕ :=
  !![1, 3, 5, 2, 4; 2, 4, 1, 3, 5; 3, 5, 2, 4, 1; 4, 1, 3, 5, 2; 5, 2, 4, 1, 3]

def expandBlocksEx (B : Matrix (Fin 5) (Fin 5) ℕ) : Matrix (Fin 5 × Fin 4) (Fin 5 × Fin 4) ℤ :=
  fun p q => CfamilyEx (B p.1 q.1) p.2 q.2

def blockOfEx (M : Matrix (Fin 5 × Fin 4) (Fin 5 × Fin 4) ℤ) (p q : Fin 5) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun a b => M (p, a) (q, b)

def Wtilde1Ex : Matrix (Fin 5 × Fin 4) (Fin 5 × Fin 4) ℤ := expandBlocksEx B1matEx

def Wtilde2Ex : Matrix (Fin 5 × Fin 4) (Fin 5 × Fin 4) ℤ := expandBlocksEx B2matEx

def claim_1 : Prop :=
  IsWeighingMat WmatEx 3 ∧
  IsLatinSquareMat L1matEx ∧
  IsLatinSquareMat L2matEx ∧
  IsSuitableMat L1matEx L2matEx ∧
  colOuterEx WmatEx 0 = C1matEx ∧
  colOuterEx WmatEx 1 = C2matEx ∧
  colOuterEx WmatEx 2 = C3matEx ∧
  colOuterEx WmatEx 3 = C4matEx ∧
  CfamilyEx 1 = C1matEx ∧
  CfamilyEx 2 = C2matEx ∧
  CfamilyEx 3 = C3matEx ∧
  CfamilyEx 4 = C4matEx ∧
  CfamilyEx 5 = 0 ∧
  C5matEx = 0 ∧
  B1matEx = L1matEx ∧
  B2matEx = L2matEx ∧
  (∀ p q, blockOfEx Wtilde1Ex p q = CfamilyEx (B1matEx p q)) ∧
  (∀ p q, blockOfEx Wtilde2Ex p q = CfamilyEx (B2matEx p q)) ∧
  IsWeighingMat Wtilde1Ex 9 ∧
  IsWeighingMat Wtilde2Ex 9 ∧
  IsUnbiasedMat Wtilde1Ex Wtilde2Ex

end Audit.A2586s5

import Mathlib

set_option autoImplicit false

namespace Audit.A2596s5

def isWeighingMatrix {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) (k : ℤ) : Prop :=
  (∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1) ∧
  W * W.transpose = k • (1 : Matrix (Fin n) (Fin n) ℤ)

def isLatinSquare {n : ℕ} (L : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  (∀ i j, 1 ≤ L i j ∧ L i j ≤ n) ∧
  (∀ i a b, L i a = L i b → a = b) ∧
  (∀ j a b, L a j = L b j → a = b)

def areSuitable {n : ℕ} (L1 L2 : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  ∀ i j, ∃! m, L1 i m = L2 j m

def isUnbiasedWeighing {n : ℕ} (W1 W2 : Matrix (Fin n) (Fin n) ℤ) (k : ℤ) : Prop :=
  isWeighingMatrix W1 k ∧ isWeighingMatrix W2 k ∧
  ∀ i j, (W1 * W2.transpose) i j = 0 ∨ (W1 * W2.transpose) i j = k ∨
    (W1 * W2.transpose) i j = -k

def Wex : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 1, 1, 1; -1, 0, 1, -1; -1, -1, 0, 1; -1, 1, -1, 0]

def L1ex : Matrix (Fin 5) (Fin 5) ℕ :=
  !![1, 2, 3, 4, 5; 2, 3, 4, 5, 1; 3, 4, 5, 1, 2; 4, 5, 1, 2, 3; 5, 1, 2, 3, 4]

def L2ex : Matrix (Fin 5) (Fin 5) ℕ :=
  !![1, 3, 5, 2, 4; 2, 4, 1, 3, 5; 3, 5, 2, 4, 1; 4, 1, 3, 5, 2; 5, 2, 4, 1, 3]

def Cex : ℕ → Matrix (Fin 4) (Fin 4) ℤ
  | 1 => !![0, 0, 0, 0; 0, 1, 1, 1; 0, 1, 1, 1; 0, 1, 1, 1]
  | 2 => !![1, 0, -1, 1; 0, 0, 0, 0; -1, 0, 1, -1; 1, 0, -1, 1]
  | 3 => !![1, 1, 0, -1; 1, 1, 0, -1; 0, 0, 0, 0; -1, -1, 0, 1]
  | 4 => !![1, -1, 1, 0; -1, 1, -1, 0; 1, -1, 1, 0; 0, 0, 0, 0]
  | _ => 0

def blockMat (L : Matrix (Fin 5) (Fin 5) ℕ) : Matrix (Fin 20) (Fin 20) ℤ :=
  fun i j => Cex (L ⟨i.val / 4, Nat.div_lt_of_lt_mul i.2⟩ ⟨j.val / 4, Nat.div_lt_of_lt_mul j.2⟩)
    ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩ ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩

def blockOf (T : Matrix (Fin 20) (Fin 20) ℤ) (a b : Fin 5) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun r c => T (finProdFinEquiv (a, r)) (finProdFinEquiv (b, c))

def claim_1 : Prop :=
  Wex = !![0, 1, 1, 1; -1, 0, 1, -1; -1, -1, 0, 1; -1, 1, -1, 0] ∧
  isWeighingMatrix Wex 3 ∧
  L1ex = !![1, 2, 3, 4, 5; 2, 3, 4, 5, 1; 3, 4, 5, 1, 2; 4, 5, 1, 2, 3; 5, 1, 2, 3, 4] ∧
  L2ex = !![1, 3, 5, 2, 4; 2, 4, 1, 3, 5; 3, 5, 2, 4, 1; 4, 1, 3, 5, 2; 5, 2, 4, 1, 3] ∧
  isLatinSquare L1ex ∧ isLatinSquare L2ex ∧ areSuitable L1ex L2ex ∧
  (∀ i : Fin 4, ∀ r c : Fin 4, Cex (i.val + 1) r c = Wex r i * Wex c i) ∧
  Cex 1 = !![0, 0, 0, 0; 0, 1, 1, 1; 0, 1, 1, 1; 0, 1, 1, 1] ∧
  Cex 2 = !![1, 0, -1, 1; 0, 0, 0, 0; -1, 0, 1, -1; 1, 0, -1, 1] ∧
  Cex 3 = !![1, 1, 0, -1; 1, 1, 0, -1; 0, 0, 0, 0; -1, -1, 0, 1] ∧
  Cex 4 = !![1, -1, 1, 0; -1, 1, -1, 0; 1, -1, 1, 0; 0, 0, 0, 0] ∧
  Cex 5 = 0 ∧
  (∀ a b : Fin 5, blockOf (blockMat L1ex) a b = Cex (L1ex a b)) ∧
  (∀ a b : Fin 5, blockOf (blockMat L2ex) a b = Cex (L2ex a b)) ∧
  isWeighingMatrix (blockMat L1ex) 9 ∧
  isWeighingMatrix (blockMat L2ex) 9 ∧
  isUnbiasedWeighing (blockMat L1ex) (blockMat L2ex) 9

end Audit.A2596s5

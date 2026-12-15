import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3807s45

noncomputable def H2mat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![((Real.sqrt 2 : ℂ))⁻¹, ((Real.sqrt 2 : ℂ))⁻¹], ![((Real.sqrt 2 : ℂ))⁻¹, -((Real.sqrt 2 : ℂ))⁻¹]]

noncomputable def tensorH (n : ℕ) (p : Fin n) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun a b => if ∀ i : Fin n, i ≠ p → a i = b i then H2mat (a p) (b p) else 0

def toV (n : ℕ) (x : Fin n → Fin 2) : Fin n → ZMod 2 :=
  fun i => ((x i).val : ZMod 2)

noncomputable def diag4 (n : ℕ) (phi : (Fin n → ZMod 2) → ZMod 4) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun a b => if a = b then Complex.I ^ ((phi (toV n a)).val) else 0

noncomputable def diagR (n : ℕ) (phi : (Fin n → ZMod 2) → ZMod 2) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun a b => if a = b then (if phi (toV n a) = 0 then (1 : ℂ) else -1) else 0

def Quad4 (n : ℕ) (phi : (Fin n → ZMod 2) → ZMod 4) : Prop :=
  ∃ M : Matrix (Fin n) (Fin n) (ZMod 4), ∀ v : Fin n → ZMod 2,
    phi v = ∑ i, ∑ j, ((v i).val : ZMod 4) * ((v j).val : ZMod 4) * M i j

def Quad2 (n : ℕ) (phi : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∃ M : Matrix (Fin n) (Fin n) (ZMod 2), ∀ v : Fin n → ZMod 2,
    phi v = ∑ i, ∑ j, v i * v j * M i j

def tensorUnits (n : ℕ) : Set (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)ˣ :=
  {u | ∃ p : Fin n, u.1 = tensorH n p}

def diag4Units (n : ℕ) : Set (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)ˣ :=
  {u | ∃ phi : (Fin n → ZMod 2) → ZMod 4, Quad4 n phi ∧ u.1 = diag4 n phi}

def diagRUnits (n : ℕ) : Set (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)ˣ :=
  {u | ∃ phi : (Fin n → ZMod 2) → ZMod 2, Quad2 n phi ∧ u.1 = diagR n phi}

def claim_1 : Prop :=
  ∀ (n : ℕ) (E ER : Subgroup (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)ˣ),
    ∃ L LR : Subgroup (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)ˣ,
      E ≤ L ∧ ER ≤ LR ∧
      L = Subgroup.closure ((E : Set (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)ˣ) ∪ tensorUnits n ∪ diag4Units n) ∧
      LR = Subgroup.closure ((ER : Set (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)ˣ) ∪ tensorUnits n ∪ diagRUnits n)

end Audit.A3807s45

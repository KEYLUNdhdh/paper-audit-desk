import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3065s2

structure FramedRep (α β1 β2 β3 : Type) [Fintype α] [DecidableEq α] [Fintype β1] [DecidableEq β1] [Fintype β2] [DecidableEq β2] [Fintype β3] [DecidableEq β3] : Type where
  B1 : Matrix α α ℂ
  B2 : Matrix α α ℂ
  B3 : Matrix α α ℂ
  I12 : Matrix α β3 ℂ
  J12 : Matrix β3 α ℂ
  I13 : Matrix α β2 ℂ
  J13 : Matrix β2 α ℂ
  I23 : Matrix α β1 ℂ
  J23 : Matrix β1 α ℂ

def subGen {α : Type} [Fintype α] [DecidableEq α] (Bs : List (Matrix α α ℂ)) (Gs : List (Submodule ℂ (α → ℂ))) : Submodule ℂ (α → ℂ) :=
  sInf {S | (∀ G ∈ Gs, G ≤ S) ∧ ∀ B ∈ Bs, ∀ v, v ∈ S → B.mulVec v ∈ S}

def StableN {α β1 β2 β3 : Type} [Fintype α] [DecidableEq α] [Fintype β1] [DecidableEq β1] [Fintype β2] [DecidableEq β2] [Fintype β3] [DecidableEq β3] (x : FramedRep α β1 β2 β3) : Prop :=
  subGen [x.B1, x.B2, x.B3] [(Matrix.mulVecLin x.I12).range, (Matrix.mulVecLin x.I13).range, (Matrix.mulVecLin x.I23).range] = ⊤

def StableD {α β1 β2 β3 : Type} [Fintype α] [DecidableEq α] [Fintype β1] [DecidableEq β1] [Fintype β2] [DecidableEq β2] [Fintype β3] [DecidableEq β3] (x : FramedRep α β1 β2 β3) : Prop :=
  (subGen [x.B1, x.B2] [(Matrix.mulVecLin x.I12).range] ⊔ subGen [x.B1, x.B3] [(Matrix.mulVecLin x.I13).range] ⊔ subGen [x.B2, x.B3] [(Matrix.mulVecLin x.I23).range]) = ⊤

def claim_1 : Prop :=
  ∀ (n r1 r2 r3 : ℕ) (x : FramedRep (Fin n) (Fin r1) (Fin r2) (Fin r3)),
    (x.B1 * x.B2 - x.B2 * x.B1 + x.I12 * x.J12 = 0 ∧
     x.B1 * x.B3 - x.B3 * x.B1 + x.I13 * x.J13 = 0 ∧
     x.B2 * x.B3 - x.B3 * x.B2 + x.I23 * x.J23 = 0 ∧
     x.J12 * x.B3 = 0 ∧ x.J13 * x.B2 = 0 ∧ x.J23 * x.B1 = 0 ∧
     x.B3 * x.I12 = 0 ∧ x.B2 * x.I13 = 0 ∧ x.B1 * x.I23 = 0) →
    (StableN x ↔ StableD x)

end Audit.A3065s2

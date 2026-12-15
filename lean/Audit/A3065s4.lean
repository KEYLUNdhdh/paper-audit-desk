import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3065s4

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

def subRep {α α2 β1 β12 β2 β22 β3 β32 : Type} [Fintype α] [DecidableEq α] [Fintype β1] [DecidableEq β1] [Fintype β2] [DecidableEq β2] [Fintype β3] [DecidableEq β3] [Fintype α2] [DecidableEq α2] [Fintype β12] [DecidableEq β12] [Fintype β22] [DecidableEq β22] [Fintype β32] [DecidableEq β32] (ea : α2 → α) (e1 : β12 → β1) (e2 : β22 → β2) (e3 : β32 → β3) (x : FramedRep α β1 β2 β3) : FramedRep α2 β12 β22 β32 where
  B1 := x.B1.submatrix ea ea
  B2 := x.B2.submatrix ea ea
  B3 := x.B3.submatrix ea ea
  I12 := x.I12.submatrix ea e3
  J12 := x.J12.submatrix e3 ea
  I13 := x.I13.submatrix ea e2
  J13 := x.J13.submatrix e2 ea
  I23 := x.I23.submatrix ea e1
  J23 := x.J23.submatrix e1 ea

def Flag12 {n1 n2 r11 r12 r21 r22 r31 r32 : ℕ} (x : FramedRep (Fin n1 ⊕ Fin n2) (Fin r11 ⊕ Fin r12) (Fin r21 ⊕ Fin r22) (Fin r31 ⊕ Fin r32)) : Prop :=
  (∀ a : Fin n2, ∀ b : Fin n1, x.B1 (Sum.inr a) (Sum.inl b) = 0 ∧ x.B2 (Sum.inr a) (Sum.inl b) = 0 ∧ x.B3 (Sum.inr a) (Sum.inl b) = 0) ∧
  (∀ a : Fin n2, ∀ b : Fin r31, x.I12 (Sum.inr a) (Sum.inl b) = 0) ∧
  (∀ a : Fin n2, ∀ b : Fin r21, x.I13 (Sum.inr a) (Sum.inl b) = 0) ∧
  (∀ a : Fin n2, ∀ b : Fin r11, x.I23 (Sum.inr a) (Sum.inl b) = 0) ∧
  (∀ a : Fin r32, ∀ b : Fin n1, x.J12 (Sum.inr a) (Sum.inl b) = 0) ∧
  (∀ a : Fin r22, ∀ b : Fin n1, x.J13 (Sum.inr a) (Sum.inl b) = 0) ∧
  (∀ a : Fin r12, ∀ b : Fin n1, x.J23 (Sum.inr a) (Sum.inl b) = 0)

def Flag123 {n1 n2 n3 r11 r12 r13 r21 r22 r23 r31 r32 r33 : ℕ} (x : FramedRep ((Fin n1 ⊕ Fin n2) ⊕ Fin n3) ((Fin r11 ⊕ Fin r12) ⊕ Fin r13) ((Fin r21 ⊕ Fin r22) ⊕ Fin r23) ((Fin r31 ⊕ Fin r32) ⊕ Fin r33)) : Prop :=
  (∀ a : Fin n2, ∀ b : Fin n1, x.B1 (Sum.inl (Sum.inr a)) (Sum.inl (Sum.inl b)) = 0 ∧ x.B2 (Sum.inl (Sum.inr a)) (Sum.inl (Sum.inl b)) = 0 ∧ x.B3 (Sum.inl (Sum.inr a)) (Sum.inl (Sum.inl b)) = 0) ∧
  (∀ a : Fin n3, ∀ b : Fin n1, x.B1 (Sum.inr a) (Sum.inl (Sum.inl b)) = 0 ∧ x.B2 (Sum.inr a) (Sum.inl (Sum.inl b)) = 0 ∧ x.B3 (Sum.inr a) (Sum.inl (Sum.inl b)) = 0) ∧
  (∀ a : Fin n3, ∀ b : Fin n2, x.B1 (Sum.inr a) (Sum.inl (Sum.inr b)) = 0 ∧ x.B2 (Sum.inr a) (Sum.inl (Sum.inr b)) = 0 ∧ x.B3 (Sum.inr a) (Sum.inl (Sum.inr b)) = 0) ∧
  (∀ a : Fin n2, ∀ b : Fin r31, x.I12 (Sum.inl (Sum.inr a)) (Sum.inl (Sum.inl b)) = 0) ∧
  (∀ a : Fin n3, ∀ b : Fin r31, x.I12 (Sum.inr a) (Sum.inl (Sum.inl b)) = 0) ∧
  (∀ a : Fin n3, ∀ b : Fin r32, x.I12 (Sum.inr a) (Sum.inl (Sum.inr b)) = 0) ∧
  (∀ a : Fin n2, ∀ b : Fin r21, x.I13 (Sum.inl (Sum.inr a)) (Sum.inl (Sum.inl b)) = 0) ∧
  (∀ a : Fin n3, ∀ b : Fin r21, x.I13 (Sum.inr a) (Sum.inl (Sum.inl b)) = 0) ∧
  (∀ a : Fin n3, ∀ b : Fin r22, x.I13 (Sum.inr a) (Sum.inl (Sum.inr b)) = 0) ∧
  (∀ a : Fin n2, ∀ b : Fin r11, x.I23 (Sum.inl (Sum.inr a)) (Sum.inl (Sum.inl b)) = 0) ∧
  (∀ a : Fin n3, ∀ b : Fin r11, x.I23 (Sum.inr a) (Sum.inl (Sum.inl b)) = 0) ∧
  (∀ a : Fin n3, ∀ b : Fin r12, x.I23 (Sum.inr a) (Sum.inl (Sum.inr b)) = 0) ∧
  (∀ a : Fin r32, ∀ b : Fin n1, x.J12 (Sum.inl (Sum.inr a)) (Sum.inl (Sum.inl b)) = 0) ∧
  (∀ a : Fin r33, ∀ b : Fin n1, x.J12 (Sum.inr a) (Sum.inl (Sum.inl b)) = 0) ∧
  (∀ a : Fin r33, ∀ b : Fin n2, x.J12 (Sum.inr a) (Sum.inl (Sum.inr b)) = 0) ∧
  (∀ a : Fin r22, ∀ b : Fin n1, x.J13 (Sum.inl (Sum.inr a)) (Sum.inl (Sum.inl b)) = 0) ∧
  (∀ a : Fin r23, ∀ b : Fin n1, x.J13 (Sum.inr a) (Sum.inl (Sum.inl b)) = 0) ∧
  (∀ a : Fin r23, ∀ b : Fin n2, x.J13 (Sum.inr a) (Sum.inl (Sum.inr b)) = 0) ∧
  (∀ a : Fin r12, ∀ b : Fin n1, x.J23 (Sum.inl (Sum.inr a)) (Sum.inl (Sum.inl b)) = 0) ∧
  (∀ a : Fin r13, ∀ b : Fin n1, x.J23 (Sum.inr a) (Sum.inl (Sum.inl b)) = 0) ∧
  (∀ a : Fin r13, ∀ b : Fin n2, x.J23 (Sum.inr a) (Sum.inl (Sum.inr b)) = 0)

def claim_1 : Prop :=
  (∀ (n1 n2 r11 r12 r21 r22 r31 r32 : ℕ),
    let Z12 := {x : FramedRep (Fin n1 ⊕ Fin n2) (Fin r11 ⊕ Fin r12) (Fin r21 ⊕ Fin r22) (Fin r31 ⊕ Fin r32) // Flag12 x}
    let pMap : Z12 → FramedRep (Fin n1) (Fin r11) (Fin r21) (Fin r31) × FramedRep (Fin n2) (Fin r12) (Fin r22) (Fin r32) :=
      fun z => (subRep Sum.inl Sum.inl Sum.inl Sum.inl z.1, subRep Sum.inr Sum.inr Sum.inr Sum.inr z.1)
    let etaMap : Z12 → FramedRep (Fin n1 ⊕ Fin n2) (Fin r11 ⊕ Fin r12) (Fin r21 ⊕ Fin r22) (Fin r31 ⊕ Fin r32) :=
      fun z => z.1
    pMap ⁻¹' ({x | StableN x} ×ˢ {x | StableN x}) ⊆ etaMap ⁻¹' {x | StableN x} ∧
    etaMap ⁻¹' {x | StableN x} ⊆ pMap ⁻¹' (Set.univ ×ˢ {x | StableN x})) ∧
  (∀ (n1 n2 n3 r11 r12 r13 r21 r22 r23 r31 r32 r33 : ℕ),
    let Z123 := {x : FramedRep ((Fin n1 ⊕ Fin n2) ⊕ Fin n3) ((Fin r11 ⊕ Fin r12) ⊕ Fin r13) ((Fin r21 ⊕ Fin r22) ⊕ Fin r23) ((Fin r31 ⊕ Fin r32) ⊕ Fin r33) // Flag123 x}
    let pMap : Z123 → FramedRep (Fin n1) (Fin r11) (Fin r21) (Fin r31) × FramedRep (Fin n2) (Fin r12) (Fin r22) (Fin r32) × FramedRep (Fin n3) (Fin r13) (Fin r23) (Fin r33) :=
      fun z => (subRep (fun i => Sum.inl (Sum.inl i)) (fun i => Sum.inl (Sum.inl i)) (fun i => Sum.inl (Sum.inl i)) (fun i => Sum.inl (Sum.inl i)) z.1,
                subRep (fun i => Sum.inl (Sum.inr i)) (fun i => Sum.inl (Sum.inr i)) (fun i => Sum.inl (Sum.inr i)) (fun i => Sum.inl (Sum.inr i)) z.1,
                subRep Sum.inr Sum.inr Sum.inr Sum.inr z.1)
    let etaMap : Z123 → FramedRep ((Fin n1 ⊕ Fin n2) ⊕ Fin n3) ((Fin r11 ⊕ Fin r12) ⊕ Fin r13) ((Fin r21 ⊕ Fin r22) ⊕ Fin r23) ((Fin r31 ⊕ Fin r32) ⊕ Fin r33) :=
      fun z => z.1
    pMap ⁻¹' ({x | StableN x} ×ˢ {x | StableN x} ×ˢ {x | StableN x}) ⊆ etaMap ⁻¹' {x | StableN x})

end Audit.A3065s4

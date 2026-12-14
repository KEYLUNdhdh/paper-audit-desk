import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s14

noncomputable def claim_1 : Prop :=
  ∀ (m p : ℕ) (_hm : 2 ≤ m) (_hp : 1 ≤ p),
    ∀ (A Q : Matrix (Fin m ⊕ Fin p) (Fin m ⊕ Fin p) ℝ),
      (Matrix.transpose A = A ∧ Matrix.transpose Q = Q ∧ (∀ i j, 0 ≤ A i j) ∧
        (∀ s : Finset (Fin m ⊕ Fin p), s.Nonempty → s ≠ Finset.univ → ∃ i ∈ s, ∃ j ∉ s, A i j ≠ 0) ∧
        (∀ i j, i ≠ j → Q i j = -A i j) ∧ (∀ i, Q i i = ∑ j, A i j)) →
      ∀ (Δ : ℝ) (i j : Fin p), i ≠ j →
      ∀ (At Qt : Matrix (Fin m ⊕ Fin p) (Fin m ⊕ Fin p) ℝ),
        (Matrix.transpose At = At ∧ Matrix.transpose Qt = Qt ∧ (∀ a b, 0 ≤ At a b) ∧
          (∀ s : Finset (Fin m ⊕ Fin p), s.Nonempty → s ≠ Finset.univ → ∃ a ∈ s, ∃ b ∉ s, At a b ≠ 0) ∧
          (∀ a b, a ≠ b → Qt a b = -At a b) ∧ (∀ a, Qt a a = ∑ b, At a b)) →
        ∀ (W : Matrix (Fin m ⊕ Fin p) (Fin m ⊕ Fin p) ℝ),
          W = Δ • (Matrix.of fun a b => ((fun x => if x = Sum.inr i then (1 : ℝ) else 0) a - (fun x => if x = Sum.inr i then (1 : ℝ) else 0) a) * ((fun x => if x = Sum.inr j then (1 : ℝ) else 0) b - (fun x => if x = Sum.inr j then (1 : ℝ) else 0) b)) →
          Qt = Q + W →
          ∀ (Qred : Matrix (Fin m) (Fin m) ℝ) (QintInv : Matrix (Fin p) (Fin p) ℝ),
            QintInv * Matrix.submatrix Q Sum.inr Sum.inr = 1 →
            Qred = Matrix.submatrix Q Sum.inl Sum.inl - Matrix.submatrix Q Sum.inl Sum.inr * QintInv * Matrix.submatrix Q Sum.inr Sum.inl →
            ∀ (Qtred : Matrix (Fin m) (Fin m) ℝ) (QtintInv : Matrix (Fin p) (Fin p) ℝ),
              QtintInv * Matrix.submatrix Qt Sum.inr Sum.inr = 1 →
              Qtred = Matrix.submatrix Qt Sum.inl Sum.inl - Matrix.submatrix Qt Sum.inl Sum.inr * QtintInv * Matrix.submatrix Qt Sum.inr Sum.inl →
              ∀ (Qac : Matrix (Fin m) (Fin p) ℝ),
                Qac = -Matrix.submatrix Q Sum.inl Sum.inr * QintInv →
                ∀ (R Rt Qpinv : Matrix (Fin m ⊕ Fin p) (Fin m ⊕ Fin p) ℝ),
                  (∀ a b, R a b = ∑ x, (((fun y => if y = a then (1 : ℝ) else 0) x - (fun y => if y = b then (1 : ℝ) else 0) x) * (∑ y, Qpinv x y * (((fun z => if z = a then (1 : ℝ) else 0) y - (fun z => if z = b then (1 : ℝ) else 0) y))))) →
                  (∀ a b, Rt a b = ∑ x, (((fun y => if y = a then (1 : ℝ) else 0) x - (fun y => if y = b then (1 : ℝ) else 0) x) * (∑ y, (Q + W) x y * (((fun z => if z = a then (1 : ℝ) else 0) y - (fun z => if z = b then (1 : ℝ) else 0) y))))) →
                  (∑ x, (((fun y => if y = i then (1 : ℝ) else 0) x - (fun y => if y = j then (1 : ℝ) else 0) x) * (∑ y, QintInv x y * (((fun z => if z = i then (1 : ℝ) else 0) y - (fun z => if z = j then (1 : ℝ) else 0) y))))) ≥ 0 ∧
                  Qtred = Qred + (Δ / (1 + Δ * (∑ x, (((fun y => if y = i then (1 : ℝ) else 0) x - (fun y => if y = j then (1 : ℝ) else 0) x) * (∑ y, QintInv x y * (((fun z => if z = i then (1 : ℝ) else 0) y - (fun z => if z = j then (1 : ℝ) else 0) y))))))) • (Matrix.of fun a b => (Matrix.mulVec Qac (fun y => if y = i then (1 : ℝ) else 0) - Matrix.mulVec Qac (fun y => if y = j then (1 : ℝ) else 0)) a * ((Matrix.mulVec Qac (fun y => if y = i then (1 : ℝ) else 0) - Matrix.mulVec Qac (fun y => if y = j then (1 : ℝ) else 0)) b)) ∧
                  (∀ k l, Rt k l = R k l - (Δ / (1 + Δ * R (Sum.inr i) (Sum.inr j))) * ((∑ x, (((fun y => if y = k then (1 : ℝ) else 0) x - (fun y => if y = l then (1 : ℝ) else 0) x) * (∑ y, Qpinv x y * (((fun z => if z = Sum.inr i then (1 : ℝ) else 0) y - (fun z => if z = Sum.inr j then (1 : ℝ) else 0) y))))) * (∑ x, (((fun y => if y = k then (1 : ℝ) else 0) x - (fun y => if y = l then (1 : ℝ) else 0) x) * (∑ y, Qpinv x y * (((fun z => if z = Sum.inr i then (1 : ℝ) else 0) y - (fun z => if z = Sum.inr j then (1 : ℝ) else 0) y)))))) ∧ (0 < Δ → Rt k l ≤ R k l) ∧ (Δ < 0 → Rt k l ≥ R k l))

end Audit.A3629s14

import Mathlib

set_option autoImplicit false

namespace Audit.A2669s1

def revIdx {d : ℕ} (t : Fin d) : Fin d := by
  by_cases h : t.val = 0
  · exact t
  · have ht := t.2
    exact ⟨d - t.val, by omega⟩
def subMod {d : ℕ} (t s : Fin d) : Fin d := by
  have ht := t.2
  refine ⟨(t.val + d - s.val) % d, ?_⟩
  apply Nat.mod_lt
  omega
def tProd {a b c d : ℕ} (A : Fin a → Fin b → Fin d → ℝ) (B : Fin b → Fin c → Fin d → ℝ) : Fin a → Fin c → Fin d → ℝ :=
  fun i j t => ∑ k : Fin b, ∑ s : Fin d, A i k s * B k j (subMod t s)
def conjTrans {a b d : ℕ} (A : Fin a → Fin b → Fin d → ℝ) : Fin b → Fin a → Fin d → ℝ :=
  fun i j t => star (A j i (revIdx t))
def identityTensor (a d : ℕ) : Fin a → Fin a → Fin d → ℝ :=
  fun i j t => if t.val = 0 then if i = j then 1 else 0 else 0
def IsOrthogonalTensor {a d : ℕ} (Q : Fin a → Fin a → Fin d → ℝ) : Prop :=
  tProd (conjTrans Q) Q = identityTensor a d ∧ tProd Q (conjTrans Q) = identityTensor a d
def IsFDiagonal {a b d : ℕ} (A : Fin a → Fin b → Fin d → ℝ) : Prop :=
  ∀ t i j, i.val ≠ j.val → A i j t = 0
def claim_1 : Prop :=
  ∀ (n1 n2 n3 : ℕ) (A : Fin n1 → Fin n2 → Fin n3 → ℝ),
    ∃ (U : Fin n1 → Fin n1 → Fin n3 → ℝ) (V : Fin n2 → Fin n2 → Fin n3 → ℝ) (S : Fin n1 → Fin n2 → Fin n3 → ℝ),
      IsOrthogonalTensor U ∧ IsOrthogonalTensor V ∧ IsFDiagonal S ∧ A = tProd (tProd U S) (conjTrans V)

end Audit.A2669s1

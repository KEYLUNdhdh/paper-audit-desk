import Mathlib

set_option autoImplicit false

namespace Audit.A3137s4

def initialSet {n r : ℕ} (hr : r ≤ n) : Finset (Fin n) := Finset.univ.map ⟨fun i : Fin r => ⟨i.val, lt_of_lt_of_le i.isLt hr⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
def claim_1 : Prop := ∀ {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] {n r : ℕ} (hr : r ≤ n) (M : Matrix ι {T : Finset (Fin n) // T.card = r} K) (C : Matrix (Fin r) (Fin n) K), M.rank = Nat.choose n r - 1 → Fintype.card {T : Finset (Fin n) // T.card = r} = Nat.choose n r ∧ ∃! v : {T : Finset (Fin n) // T.card = r} → K, M.mulVec v = 0 ∧ v ⟨initialSet hr, by simp [initialSet]⟩ = 1 ∧ (∀ T : Finset (Fin n), ∀ hT : T.card = r, v ⟨T, hT⟩ = v ⟨T, hT⟩) ∧ ∀ (i : Fin r) (j : Fin (n - r)), ∃ T : Finset (Fin n), ∃ hT : T.card = r, T = (initialSet hr \ {⟨i.val, lt_of_lt_of_le i.isLt hr⟩}) ∪ {⟨r + j.val, by have hj := j.isLt; omega⟩} ∧ C i ⟨r + j.val, by have hj := j.isLt; omega⟩ = (-1 : K) ^ (r + (i.val + 1)) * v ⟨T, hT⟩

end Audit.A3137s4

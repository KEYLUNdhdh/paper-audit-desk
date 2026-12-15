import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3137s5

def minorFS {α β K : Type} [CommRing K] [DecidableEq α] [DecidableEq β] [LinearOrder α] [LinearOrder β]
    (M : Matrix α β K) (I : Finset α) (J : Finset β) : K :=
  if h : J.card = I.card then
    Matrix.det fun a b => M (I.orderEmbOfFin rfl a) (J.orderEmbOfFin h b)
  else 0

def stackMat {m n r b : Nat} {F : Type} [CommRing F]
    (rvec : Fin m → Fin n → F) (C : Matrix (Fin r) (Fin n) F)
    (j : Fin b → Fin m) : Matrix (Fin (r + b)) (Fin n) F :=
  fun row col => if h : row.val < b then rvec (j ⟨row.val, h⟩) col
    else C ⟨row.val - b, by have hr := row.isLt; omega⟩ col

def claim_1 : Prop :=
  ∀ (q m n r b Kdim : Nat) (F : Type) [Field F] [Fintype F],
    Nat.Prime q → 2 ≤ b → Fintype.card F = q →
    ∀ (Mi : Fin Kdim → Matrix (Fin m) (Fin n) F)
      (x : Fin Kdim → F) (C : Matrix (Fin r) (Fin n) F)
      (S : (Fin b → Fin m) → F),
      (∀ (j : Fin b → Fin m) (σ : Equiv.Perm (Fin b)), S (j ∘ σ) = S j) →
      ∀ (J : Finset (Fin n)), J.card = r + b →
        ∑ j : Fin b → Fin m, S j *
          minorFS (stackMat
            (fun jj col => ∑ i : Fin Kdim, x i * Mi i jj col) C j)
            Finset.univ J = 0

end Audit.A3137s5

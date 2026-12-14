import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s21

def dotv {r : ℕ} {F : Type} [Field F] [DecidableEq F] (p y : Fin r → F) : F :=
  ∑ j : Fin r, p j * y j
def codeword5 {t r : ℕ} {F : Type} [Field F] [DecidableEq F]
    (p0 p1 p2 : Fin r → F) (y : Fin t → Fin r → F) :
    ((Fin t × Fin r) ⊕ Fin t ⊕ Fin 2) → F :=
  Sum.elim (fun q : Fin t × Fin r => y q.1 q.2)
    (Sum.elim (fun i : Fin t => dotv p0 (y i))
      (fun s : Fin 2 => if s = 0 then dotv p1 (∑ i : Fin t, y i) else dotv p2 (∑ i : Fin t, y i)))
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [DecidableEq F], ∀ (t r : ℕ) (p0 p1 p2 : Fin r → F),
    ∃ recover : (((Fin t × Fin r) ⊕ Fin t ⊕ Fin 2) → F) → Finset ((Fin t × Fin r) ⊕ Fin t ⊕ Fin 2) →
        (Fin t → Fin r → F),
      ∀ (y : Fin t → Fin r → F) (E : Finset ((Fin t × Fin r) ⊕ Fin t ⊕ Fin 2)),
        E.card ≤ 3 →
        recover (fun idx => if idx ∈ E then 0 else codeword5 p0 p1 p2 y idx) E = y

end Audit.A3759s21

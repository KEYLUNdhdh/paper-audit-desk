import Mathlib

set_option autoImplicit false

namespace Audit.A2765s3

open Classical

structure Graph (n : Nat) where
  adj : Fin n → Fin n → Prop

noncomputable def Simple {n : Nat} (G : Graph n) : Prop :=
  (∀ x y : Fin n, G.adj x y → G.adj y x) ∧
  (∀ x : Fin n, ¬ G.adj x x)

noncomputable def Independent {m : Nat} (G : Graph m) (S : Finset (Fin m)) : Prop :=
  ∀ ⦃x y : Fin m⦄, x ∈ S → y ∈ S → x ≠ y → ¬ G.adj x y

noncomputable def Partite {m : Nat} (G : Graph m) (r : Nat) : Prop :=
  ∃ ps : Finset (Finset (Fin m)),
    ps.card = r + 1 ∧
    (∀ P ∈ ps, Independent G P) ∧
    (∀ P ∈ ps, ∀ Q ∈ ps, P ≠ Q →
      ∀ x : Fin m, x ∈ P → x ∈ Q → False) ∧
    (∀ x : Fin m, ∃ P ∈ ps, x ∈ P)

noncomputable def ContainsSubgraph (m n : Nat) (F : Graph m) (G : Graph n) : Prop :=
  ∃ f : Fin m → Fin n,
    Function.Injective f ∧
    ∀ ⦃x y : Fin m⦄, F.adj x y → G.adj (f x) (f y)

noncomputable def edgeCount {n : Nat} (G : Graph n) : Nat :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p => p.1 < p.2 ∧ G.adj p.1 p.2)).card

def classIndex (n r x : Nat) : Nat :=
  let q := n / r
  let t := n % r
  if q = 0 then
    x
  else if x < t * (q + 1) then
    x / (q + 1)
  else
    t + (x - t * (q + 1)) / q

def turanGraph (n r : Nat) : Graph n where
  adj x y := classIndex n r x.val ≠ classIndex n r y.val

noncomputable def differenceCount {n : Nat} (G H : Graph n) : Nat :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p => p.1 < p.2 ∧ G.adj p.1 p.2 ≠ H.adj p.1 p.2)).card

noncomputable def claim_1 : Prop :=
  ∀ (r : Nat), 2 ≤ r →
    ∀ (m : Nat) (F : Graph m),
      Simple F →
      Partite F r →
      ∀ (δ : ℝ), 0 < δ →
        ∃ (ε : ℝ), 0 < ε →
          ∀ (n : Nat), r ≤ n →
            ∀ (G : Graph n),
              Simple G →
              ((edgeCount G : ℝ) >
                ((1 : ℝ) - 1 / (r : ℝ) - ε) * (n : ℝ) ^ 2 / 2) →
              ContainsSubgraph m n F G ∨
              (differenceCount G (turanGraph n r) : ℝ) < δ * (n : ℝ) ^ 2

end Audit.A2765s3

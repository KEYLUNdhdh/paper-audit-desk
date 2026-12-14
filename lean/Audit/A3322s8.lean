import Mathlib

set_option autoImplicit false

namespace Audit.A3322s8

abbrev Vert (a b c : ℕ) : Type :=
  Fin 2 ⊕ Fin a ⊕ Fin a ⊕ Fin b ⊕ Fin c

def ctr1 (a b c : ℕ) : Vert a b c :=
  Sum.inl 0

def ctr2 (a b c : ℕ) : Vert a b c :=
  Sum.inl 1

def pairL {a b c : ℕ} (i : Fin a) : Vert a b c :=
  Sum.inr (Sum.inl i)

def pairR {a b c : ℕ} (i : Fin a) : Vert a b c :=
  Sum.inr (Sum.inr (Sum.inl i))

def starLeaf {a b c : ℕ} (j : Fin b) : Vert a b c :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))

def pathVert {a b c : ℕ} (k : Fin c) : Vert a b c :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))

def relG (a b c : ℕ) : Vert a b c → Vert a b c → Prop :=
  fun x y =>
    (x = ctr1 a b c ∧ ∃ i : Fin a, y = pairL i ∨ y = pairR i) ∨
    (∃ i : Fin a, x = pairL i ∧ y = pairR i) ∨
    (x = ctr2 a b c ∧ ∃ j : Fin b, y = starLeaf j) ∨
    (∃ i j : Fin c, x = pathVert i ∧ y = pathVert j ∧ j.val = i.val + 1) ∨
    (x = ctr1 a b c ∧ ∃ k : Fin c, k.val = 0 ∧ y = pathVert k) ∨
    (x = ctr2 a b c ∧ ∃ k : Fin c, k.val + 1 = c ∧ y = pathVert k) ∨
    (c = 0 ∧ x = ctr1 a b c ∧ y = ctr2 a b c)

noncomputable def Gabc (a b c : ℕ) : SimpleGraph (Vert a b c) :=
  SimpleGraph.fromRel (relG a b c)

noncomputable def edgeDist {V : Type} (G : SimpleGraph V) (s : V) (e : Sym2 V) : ℕ :=
  let p := Quot.out e
  min (G.dist s p.1) (G.dist s p.2)

def isMetricGenerator {V : Type} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x y : V, x ≠ y → ∃ s ∈ S, G.dist s x ≠ G.dist s y

def isEdgeMetricGenerator {V : Type} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ e₁ e₂ : Sym2 V, e₁ ∈ G.edgeSet → e₂ ∈ G.edgeSet → e₁ ≠ e₂ →
    ∃ s ∈ S, edgeDist G s e₁ ≠ edgeDist G s e₂

noncomputable def dimG {V : Type} [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ isMetricGenerator G S}

noncomputable def edimG {V : Type} [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ isEdgeMetricGenerator G S}

def claim_1 : Prop :=
  ∀ a b c : ℕ, 1 ≤ a → 2 ≤ b →
    dimG (Gabc a b c) = a + b - 1 ∧ edimG (Gabc a b c) = 2 * a + b - 2

end Audit.A3322s8

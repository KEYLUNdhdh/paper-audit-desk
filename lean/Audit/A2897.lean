import Mathlib

set_option autoImplicit false

namespace Audit.A2897

/-- Degree counted as a subtype card, avoiding finiteness side conditions. -/
noncomputable def degOf {V : Type*} {s : ℕ} (G : Fin s → SimpleGraph V) (i : Fin s) (v : V) : ℕ :=
  Nat.card {w : V // (G i).Adj v w}

/-- Minimum degree at least half condition as printed: n is at most twice
every degree. The paper states the minimum degree is at least n/2. -/
def MinDegHalf {V : Type*} {s n : ℕ} (G : Fin s → SimpleGraph V) : Prop :=
  ∀ i v, n ≤ 2 * degOf G i v

/-- A matching transversal written with a fixed-point-free involution on the
covered vertices and a coloring of vertices by graph indices. The involution
pairs the two endpoints of each matching edge; fixed points are the vertices
not covered by the matching. -/
def MatchTrans {V : Type*} [DecidableEq V] {s : ℕ} (G : Fin s → SimpleGraph V)
    (p : V → V) (κ : V → Fin s) : Prop :=
  (∀ x, p (p x) = x) ∧
  (∀ x, p x ≠ x → (G (κ x)).Adj x (p x)) ∧
  (∀ x, p x ≠ x → κ (p x) = κ x) ∧
  (∀ x y, p x ≠ x → p y ≠ y → κ x = κ y → y = x ∨ y = p x)

/-- Number of covered vertices. -/
noncomputable def coveredCard {V : Type*} [Fintype V] (p : V → V) : ℕ :=
  Nat.card {x : V // p x ≠ x}

/-- Indegree in the auxiliary digraph of a matching transversal: sources u
covered, w different from the partner of u, edge u-w in the graph colored u. -/
noncomputable def indegM {V : Type*} [Fintype V] {s : ℕ} (G : Fin s → SimpleGraph V)
    (p : V → V) (κ : V → Fin s) (w : V) : ℕ :=
  Nat.card {u : V // p u ≠ u ∧ w ≠ p u ∧ (G (κ u)).Adj u w}

/-- Outdegree in the auxiliary digraph: targets w different from the partner
of u with edge u-w in the graph colored u. -/
noncomputable def outdegM {V : Type*} [Fintype V] {s : ℕ} (G : Fin s → SimpleGraph V)
    (p : V → V) (κ : V → Fin s) (u : V) : ℕ :=
  Nat.card {w : V // p u ≠ u ∧ w ≠ p u ∧ (G (κ u)).Adj u w}

/-- Number of arcs of the auxiliary digraph. -/
noncomputable def arcCardM {V : Type*} [Fintype V] {s : ℕ} (G : Fin s → SimpleGraph V)
    (p : V → V) (κ : V → Fin s) : ℕ :=
  Nat.card {q : V × V // p q.1 ≠ q.1 ∧ q.2 ≠ p q.1 ∧ (G (κ q.1)).Adj q.1 q.2}

/-- A perfect matching transversal: every vertex is covered. -/
def PerfectTrans {V : Type*} [DecidableEq V] {s : ℕ} (G : Fin s → SimpleGraph V)
    (p : V → V) (κ : V → Fin s) : Prop :=
  MatchTrans G p κ ∧ ∀ x, p x ≠ x

/-- A cycle transversal written as a cyclic sequence of vertices with an
injective assignment of graph indices to the cyclic edges. -/
def CycleTrans {V : Type*} {s ℓ : ℕ} [NeZero ℓ] (G : Fin s → SimpleGraph V)
    (x : Fin ℓ → V) (σ : Fin ℓ → Fin s) : Prop :=
  Function.Injective x ∧ Function.Injective σ ∧
  ∀ i, (G (σ i)).Adj (x i) (x (i + 1))

/-- Indegree contribution for the cycle digraph in the proof of Theorem 1:
indices i whose arc reaches y. -/
noncomputable def indegC {V : Type*} {s ℓ : ℕ} [NeZero ℓ] (G : Fin s → SimpleGraph V)
    (x : Fin ℓ → V) (σ : Fin ℓ → Fin s) (y : V) : ℕ :=
  Nat.card {i : Fin ℓ // y ≠ x (i + 1) ∧ (G (σ i)).Adj (x i) y}

/-- Total arcs of the cycle digraph: pairs of an index and a target vertex. -/
noncomputable def arcCardC {V : Type*} {s ℓ : ℕ} [NeZero ℓ] (G : Fin s → SimpleGraph V)
    (x : Fin ℓ → V) (σ : Fin ℓ → Fin s) : ℕ :=
  Nat.card {q : Fin ℓ × V // q.2 ≠ x (q.1 + 1) ∧ (G (σ q.1)).Adj (x q.1) q.2}

/-- Pairing two vertices by the involution update. -/
def pairOn {V : Type*} [DecidableEq V] (p : V → V) (a b : V) : V → V :=
  Function.update (Function.update p a b) b a

/-- Unpairing two vertices by the involution update. -/
def pairOff {V : Type*} [DecidableEq V] (p : V → V) (a b : V) : V → V :=
  Function.update (Function.update p a a) b b

theorem pairOn_self_left {V : Type*} [DecidableEq V] (p : V → V) {a b : V} (hab : a ≠ b) :
    pairOn p a b a = b := by
  rw [pairOn, Function.update_of_ne hab, Function.update_self]

theorem pairOn_self_right {V : Type*} [DecidableEq V] (p : V → V) {a b : V} :
    pairOn p a b b = a := by
  rw [pairOn, Function.update_self]

theorem pairOn_of_ne {V : Type*} [DecidableEq V] (p : V → V) {a b w : V}
    (hwa : w ≠ a) (hwb : w ≠ b) : pairOn p a b w = p w := by
  rw [pairOn, Function.update_of_ne hwb, Function.update_of_ne hwa]

theorem pairOff_self_left {V : Type*} [DecidableEq V] (p : V → V) {a b : V} (hab : a ≠ b) :
    pairOff p a b a = a := by
  rw [pairOff, Function.update_of_ne hab, Function.update_self]

theorem pairOff_self_right {V : Type*} [DecidableEq V] (p : V → V) {a b : V} :
    pairOff p a b b = b := by
  rw [pairOff, Function.update_self]

theorem pairOff_of_ne {V : Type*} [DecidableEq V] (p : V → V) {a b w : V}
    (hwa : w ≠ a) (hwb : w ≠ b) : pairOff p a b w = p w := by
  rw [pairOff, Function.update_of_ne hwb, Function.update_of_ne hwa]

theorem involutive_pairOn {V : Type*} [DecidableEq V] {p : V → V}
    (hinv : ∀ x, p (p x) = x) {a b : V} (ha : p a = a) (hb : p b = b) (hab : a ≠ b) :
    ∀ x, pairOn p a b (pairOn p a b x) = x := by
  intro w
  by_cases hwa : w = a
  · subst hwa
    rw [pairOn_self_left p hab, pairOn_self_right]
  by_cases hwb : w = b
  · subst hwb
    rw [pairOn_self_right, pairOn_self_left p hab]
  · rw [pairOn_of_ne p hwa hwb]
    have h1 : p w ≠ a := by
      intro h
      apply hwa
      calc w = p (p w) := (hinv w).symm
        _ = p a := by rw [h]
        _ = a := ha
    have h2 : p w ≠ b := by
      intro h
      apply hwb
      calc w = p (p w) := (hinv w).symm
        _ = p b := by rw [h]
        _ = b := hb
    rw [pairOn_of_ne p h1 h2, hinv]

theorem involutive_pairOff {V : Type*} [DecidableEq V] {p : V → V}
    (hinv : ∀ x, p (p x) = x) {a b : V} (hab : p a = b) (hba : p b = a) (hne : a ≠ b) :
    ∀ x, pairOff p a b (pairOff p a b x) = x := by
  intro w
  by_cases hwa : w = a
  · subst hwa
    rw [pairOff_self_left p hne, pairOff_self_left p hne]
  by_cases hwb : w = b
  · subst hwb
    rw [pairOff_self_right, pairOff_self_right]
  · rw [pairOff_of_ne p hwa hwb]
    have h1 : p w ≠ a := by
      intro h
      apply hwb
      calc w = p (p w) := (hinv w).symm
        _ = p a := by rw [h]
        _ = b := hab
    have h2 : p w ≠ b := by
      intro h
      apply hwa
      calc w = p (p w) := (hinv w).symm
        _ = p b := by rw [h]
        _ = a := hba
    rw [pairOff_of_ne p h1 h2, hinv]

theorem coveredCard_eq_filterCard {V : Type*} [Fintype V] [DecidableEq V] (p : V → V) :
    coveredCard p = (Finset.univ.filter (fun x => p x ≠ x)).card := by
  classical
  rw [coveredCard, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem coveredCard_pairOn {V : Type*} [Fintype V] [DecidableEq V] {p : V → V} {a b : V}
    (ha : p a = a) (hb : p b = b) (hab : a ≠ b) :
    coveredCard (pairOn p a b) = coveredCard p + 2 := by
  rw [coveredCard_eq_filterCard, coveredCard_eq_filterCard]
  have hset : Finset.univ.filter (fun x => pairOn p a b x ≠ x) =
      insert a (insert b (Finset.univ.filter (fun x => p x ≠ x))) := by
    ext w
    by_cases hwa : w = a
    · subst hwa
      simp [pairOn_self_left p hab, hab, Ne.symm hab]
    by_cases hwb : w = b
    · subst hwb
      simp [pairOn_self_right, hab, Ne.symm hab]
    · simp [pairOn_of_ne p hwa hwb, hwa, hwb]
  rw [hset]
  have hnb : b ∉ Finset.univ.filter (fun x => p x ≠ x) := by
    simp [hb]
  have hna : a ∉ insert b (Finset.univ.filter (fun x => p x ≠ x)) := by
    simp [ha, hab, hnb]
  rw [Finset.card_insert_of_notMem hna, Finset.card_insert_of_notMem hnb]

theorem coveredCard_pairOff {V : Type*} [Fintype V] [DecidableEq V] {p : V → V} {a b : V}
    (hab : p a = b) (hba : p b = a) (hne : a ≠ b) :
    coveredCard (pairOff p a b) + 2 = coveredCard p := by
  rw [coveredCard_eq_filterCard, coveredCard_eq_filterCard]
  have hset : Finset.univ.filter (fun x => p x ≠ x) =
      insert a (insert b (Finset.univ.filter (fun x => pairOff p a b x ≠ x))) := by
    ext w
    by_cases hwa : w = a
    · subst hwa
      simp [hab, hne, Ne.symm hne, pairOff_self_left p hne]
    by_cases hwb : w = b
    · subst hwb
      simp [hba, hne, Ne.symm hne, pairOff_self_right]
    · simp [pairOff_of_ne p hwa hwb, hwa, hwb]
  have hnb : b ∉ Finset.univ.filter (fun x => pairOff p a b x ≠ x) := by
    simp [pairOff_self_right]
  have hna : a ∉ insert b (Finset.univ.filter (fun x => pairOff p a b x ≠ x)) := by
    simp [pairOff_self_left p hne, hne, hnb]
  have hcard := congrArg Finset.card hset
  simp only [Finset.card_insert_of_notMem hnb, Finset.card_insert_of_notMem hna] at hcard
  omega

/-- Coloring update for the two endpoints of a newly paired edge. -/
def colOn {V : Type*} [DecidableEq V] {s : ℕ} (κ : V → Fin s) (a b : V) (m : Fin s) : V → Fin s :=
  Function.update (Function.update κ a m) b m

theorem colOn_self_left {V : Type*} [DecidableEq V] {s : ℕ} (κ : V → Fin s) {a b : V}
    (m : Fin s) (hab : a ≠ b) : colOn κ a b m a = m := by
  rw [colOn, Function.update_of_ne hab, Function.update_self]

theorem colOn_self_right {V : Type*} [DecidableEq V] {s : ℕ} (κ : V → Fin s) {a b : V}
    (m : Fin s) : colOn κ a b m b = m := by
  rw [colOn, Function.update_self]

theorem colOn_of_ne {V : Type*} [DecidableEq V] {s : ℕ} (κ : V → Fin s) {a b w : V}
    (m : Fin s) (hwa : w ≠ a) (hwb : w ≠ b) : colOn κ a b m w = κ w := by
  rw [colOn, Function.update_of_ne hwb, Function.update_of_ne hwa]

theorem matchTrans_pairOff {V : Type*} [DecidableEq V] {s : ℕ} {G : Fin s → SimpleGraph V}
    {p : V → V} {κ : V → Fin s} (h : MatchTrans G p κ) {a b : V}
    (hab : p a = b) (hba : p b = a) (hne : a ≠ b) :
    MatchTrans G (pairOff p a b) κ := by
  obtain ⟨hinv, hadj, hκp, horb⟩ := h
  have hne_of : ∀ w, pairOff p a b w ≠ w → w ≠ a ∧ w ≠ b ∧ p w ≠ w := by
    intro w hw
    have hwa : w ≠ a := by
      rintro rfl
      exact hw (pairOff_self_left p hne)
    have hwb : w ≠ b := by
      rintro rfl
      exact hw (pairOff_self_right p)
    exact ⟨hwa, hwb, by rw [← pairOff_of_ne p hwa hwb]; exact hw⟩
  refine ⟨involutive_pairOff hinv hab hba hne, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨hwa, hwb, hold⟩ := hne_of w hw
    rw [pairOff_of_ne p hwa hwb]
    exact hadj w hold
  · intro w hw
    obtain ⟨hwa, hwb, hold⟩ := hne_of w hw
    rw [pairOff_of_ne p hwa hwb]
    exact hκp w hold
  · intro x y hx hy hκeq
    obtain ⟨hxa, hxb, hxold⟩ := hne_of x hx
    obtain ⟨hya, hyb, hyold⟩ := hne_of y hy
    have h := horb x y hxold hyold hκeq
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [pairOff_of_ne p hxa hxb]; exact h)

theorem matchTrans_pairOn {V : Type*} [DecidableEq V] {s : ℕ} {G : Fin s → SimpleGraph V}
    {p : V → V} {κ : V → Fin s} (h : MatchTrans G p κ) {a b : V}
    (ha : p a = a) (hb : p b = b) (hab : a ≠ b) {m : Fin s}
    (hmiss : ∀ w, p w ≠ w → κ w ≠ m) (hAdj : (G m).Adj a b) :
    MatchTrans G (pairOn p a b) (colOn κ a b m) := by
  obtain ⟨hinv, hadj, hκp, horb⟩ := h
  refine ⟨involutive_pairOn hinv ha hb hab, ?_, ?_, ?_⟩
  · intro w hw
    by_cases hwa : w = a
    · subst hwa
      rw [pairOn_self_left p hab, colOn_self_left κ m hab]
      exact hAdj
    by_cases hwb : w = b
    · subst hwb
      rw [pairOn_self_right, colOn_self_right κ m]
      exact hAdj.symm
    · rw [pairOn_of_ne p hwa hwb, colOn_of_ne κ m hwa hwb]
      exact hadj w (by rw [← pairOn_of_ne p hwa hwb]; exact hw)
  · intro w hw
    by_cases hwa : w = a
    · subst hwa
      rw [pairOn_self_left p hab, colOn_self_right κ m, colOn_self_left κ m hab]
    by_cases hwb : w = b
    · subst hwb
      rw [pairOn_self_right, colOn_self_left κ m hab, colOn_self_right κ m]
    · have hold : p w ≠ w := by
        rw [← pairOn_of_ne p hwa hwb]; exact hw
      have hpwa : p w ≠ a := by
        intro hh
        apply hwa
        calc w = p (p w) := (hinv w).symm
          _ = p a := by rw [hh]
          _ = a := ha
      have hpwb : p w ≠ b := by
        intro hh
        apply hwb
        calc w = p (p w) := (hinv w).symm
          _ = p b := by rw [hh]
          _ = b := hb
      rw [pairOn_of_ne p hwa hwb, colOn_of_ne κ m hpwa hpwb, colOn_of_ne κ m hwa hwb]
      exact hκp w hold
  · intro x y hx hy hκeq
    by_cases hxa : x = a
    · rw [hxa] at hκeq ⊢
      by_cases hyb : y = b
      · rw [hyb]
        exact Or.inr (pairOn_self_left p hab).symm
      by_cases hya : y = a
      · rw [hya]
        exact Or.inl rfl
      · exfalso
        have hyold : p y ≠ y := by
          rw [← pairOn_of_ne p hya hyb]; exact hy
        rw [colOn_self_left κ m hab, colOn_of_ne κ m hya hyb] at hκeq
        exact hmiss y hyold hκeq.symm
    by_cases hxb : x = b
    · rw [hxb] at hκeq ⊢
      by_cases hya : y = a
      · rw [hya]
        exact Or.inr (pairOn_self_right p).symm
      by_cases hyb : y = b
      · rw [hyb]
        exact Or.inl rfl
      · exfalso
        have hyold : p y ≠ y := by
          rw [← pairOn_of_ne p hya hyb]; exact hy
        rw [colOn_self_right κ m, colOn_of_ne κ m hya hyb] at hκeq
        exact hmiss y hyold hκeq.symm
    · by_cases hya : y = a
      · rw [hya] at hκeq
        exfalso
        have hxold : p x ≠ x := by
          rw [← pairOn_of_ne p hxa hxb]; exact hx
        rw [colOn_of_ne κ m hxa hxb, colOn_self_left κ m hab] at hκeq
        exact hmiss x hxold hκeq
      by_cases hyb : y = b
      · rw [hyb] at hκeq
        exfalso
        have hxold : p x ≠ x := by
          rw [← pairOn_of_ne p hxa hxb]; exact hx
        rw [colOn_of_ne κ m hxa hxb, colOn_self_right κ m] at hκeq
        exact hmiss x hxold hκeq
      · have hxold : p x ≠ x := by
          rw [← pairOn_of_ne p hxa hxb]; exact hx
        have hyold : p y ≠ y := by
          rw [← pairOn_of_ne p hya hyb]; exact hy
        rw [colOn_of_ne κ m hxa hxb, colOn_of_ne κ m hya hyb] at hκeq
        have hh := horb x y hxold hyold hκeq
        rcases hh with hh | hh
        · exact Or.inl hh
        · exact Or.inr (by rw [pairOn_of_ne p hxa hxb]; exact hh)

theorem matchTrans_replace {V : Type*} [DecidableEq V] {s : ℕ} {G : Fin s → SimpleGraph V}
    {p : V → V} {κ : V → Fin s} (h : MatchTrans G p κ) {x y z : V} {i : Fin s}
    (hxy : p x = y) (hyx : p y = x) (hz : p z = z)
    (hxyadj : (G (κ x)).Adj x y) (hAdj : (G i).Adj y z)
    (hi : i = κ x ∨ ∀ w, p w ≠ w → κ w ≠ i) :
    MatchTrans G (pairOn (pairOff p x y) y z) (colOn κ y z i) := by
  obtain ⟨hinv, hadj, hκp, horb⟩ := h
  have hne_xy : x ≠ y := hxyadj.ne
  have hxcover : p x ≠ x := by rw [hxy]; exact Ne.symm hne_xy
  have hycover : p y ≠ y := by rw [hyx]; exact hne_xy
  have hzx : z ≠ x := by
    rintro rfl
    rw [hz] at hxcover
    exact hxcover rfl
  have hzy : z ≠ y := by
    rintro rfl
    rw [hz] at hycover
    exact hycover rfl
  have hyz : y ≠ z := Ne.symm hzy
  have h1 : MatchTrans G (pairOff p x y) κ :=
    matchTrans_pairOff ⟨hinv, hadj, hκp, horb⟩ hxy hyx hne_xy
  have hmiss1 : ∀ w, pairOff p x y w ≠ w → κ w ≠ i := by
    intro w hw hκeq
    have hwa : w ≠ x := by
      rintro rfl
      exact hw (pairOff_self_left p hne_xy)
    have hwb : w ≠ y := by
      rintro rfl
      exact hw (pairOff_self_right p)
    have hold : p w ≠ w := by
      rw [← pairOff_of_ne p hwa hwb]; exact hw
    rcases hi with hi | hi
    · have hh := horb w x hold hxcover (by rw [hκeq, hi])
      rcases hh with hh | hh
      · exact hwa hh.symm
      · have hwy : w = y := by
          calc w = p (p w) := (hinv w).symm
            _ = p x := by rw [← hh]
            _ = y := hxy
        exact hwb hwy
    · exact hi w hold hκeq
  have h2 := matchTrans_pairOn h1 (a := y) (b := z) (pairOff_self_right p)
    (by rw [pairOff_of_ne p hzx hzy]; exact hz) hyz hmiss1 hAdj
  exact h2

theorem coveredCard_replace {V : Type*} [Fintype V] [DecidableEq V] {p : V → V} {x y z : V}
    (hxy : p x = y) (hyx : p y = x) (hz : p z = z)
    (hne_xy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) (hzy : z ≠ y) :
    coveredCard (pairOn (pairOff p x y) y z) = coveredCard p := by
  have h1 := coveredCard_pairOff (p := p) hxy hyx hne_xy
  have h2 := coveredCard_pairOn (p := pairOff p x y)
    (pairOff_self_right (p := p) (a := x) (b := y))
    (by rw [pairOff_of_ne p hzx hzy]; exact hz) hyz
  omega


theorem sum_indegM_eq_arcCardM {V : Type*} [Fintype V] [DecidableEq V] {s : ℕ}
    (G : Fin s → SimpleGraph V) (p : V → V) (κ : V → Fin s) :
    ∑ w, indegM G p κ w = arcCardM G p κ := by
  classical
  have e : ({q : V × V // p q.1 ≠ q.1 ∧ q.2 ≠ p q.1 ∧ (G (κ q.1)).Adj q.1 q.2} ≃
      Σ w : V, {u : V // p u ≠ u ∧ w ≠ p u ∧ (G (κ u)).Adj u w}) :=
    { toFun := fun q => ⟨q.1.2, ⟨q.1.1, q.2⟩⟩,
      invFun := fun t => ⟨(t.2.1, t.1), t.2.2⟩,
      left_inv := fun q => by obtain ⟨⟨a, b⟩, h⟩ := q; rfl,
      right_inv := fun t => by obtain ⟨w, ⟨u, h⟩⟩ := t; rfl }
  calc ∑ w, indegM G p κ w
      = ∑ w, Fintype.card {u : V // p u ≠ u ∧ w ≠ p u ∧ (G (κ u)).Adj u w} := by
        apply Finset.sum_congr rfl
        intro w _
        rw [indegM, Nat.card_eq_fintype_card]
    _ = Fintype.card (Σ w : V, {u : V // p u ≠ u ∧ w ≠ p u ∧ (G (κ u)).Adj u w}) :=
        Fintype.card_sigma.symm
    _ = arcCardM G p κ := by
        rw [arcCardM, Nat.card_eq_fintype_card]
        exact (Fintype.card_congr e).symm

theorem sum_outdegM_eq_arcCardM {V : Type*} [Fintype V] [DecidableEq V] {s : ℕ}
    (G : Fin s → SimpleGraph V) (p : V → V) (κ : V → Fin s) :
    ∑ u, outdegM G p κ u = arcCardM G p κ := by
  classical
  have e : ({q : V × V // p q.1 ≠ q.1 ∧ q.2 ≠ p q.1 ∧ (G (κ q.1)).Adj q.1 q.2} ≃
      Σ u : V, {w : V // p u ≠ u ∧ w ≠ p u ∧ (G (κ u)).Adj u w}) :=
    { toFun := fun q => ⟨q.1.1, ⟨q.1.2, q.2⟩⟩,
      invFun := fun t => ⟨(t.1, t.2.1), t.2.2⟩,
      left_inv := fun q => by obtain ⟨⟨a, b⟩, h⟩ := q; rfl,
      right_inv := fun t => by obtain ⟨u, ⟨w, h⟩⟩ := t; rfl }
  calc ∑ u, outdegM G p κ u
      = ∑ u, Fintype.card {w : V // p u ≠ u ∧ w ≠ p u ∧ (G (κ u)).Adj u w} := by
        apply Finset.sum_congr rfl
        intro u _
        rw [outdegM, Nat.card_eq_fintype_card]
    _ = Fintype.card (Σ u : V, {w : V // p u ≠ u ∧ w ≠ p u ∧ (G (κ u)).Adj u w}) :=
        Fintype.card_sigma.symm
    _ = arcCardM G p κ := by
        rw [arcCardM, Nat.card_eq_fintype_card]
        exact (Fintype.card_congr e).symm

theorem coveredCard_eq_two_mul {V : Type*} [Fintype V] [DecidableEq V] {s : ℕ}
    {G : Fin s → SimpleGraph V} {p : V → V} {κ : V → Fin s} (h : MatchTrans G p κ) :
    coveredCard p =
      2 * (Finset.image κ (Finset.univ.filter (fun x => p x ≠ x))).card := by
  obtain ⟨hinv, hadj, hκp, horb⟩ := h
  set S := Finset.univ.filter (fun x => p x ≠ x) with hSdef
  have hfib : ∀ c ∈ Finset.image κ S, (S.filter (fun x => κ x = c)).card = 2 := by
    intro c hc
    obtain ⟨x0, hx0S, hκx0⟩ := Finset.mem_image.mp hc
    have hx0cov : p x0 ≠ x0 := (Finset.mem_filter.mp hx0S).2
    have hset : S.filter (fun x => κ x = c) = insert x0 {p x0} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hwS, hκw⟩
        have hwcov : p w ≠ w := (Finset.mem_filter.mp hwS).2
        have hκeq : κ w = κ x0 := by rw [hκw, hκx0]
        have hh := horb w x0 hwcov hx0cov hκeq
        rcases hh with hh | hh
        · exact Or.inl hh.symm
        · refine Or.inr ?_
          calc w = p (p w) := (hinv w).symm
            _ = p x0 := by rw [← hh]
      · rintro (rfl | rfl)
        · exact ⟨hx0S, hκx0⟩
        · have hmem : p x0 ∈ S := by
            rw [hSdef]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hinv]
            exact Ne.symm hx0cov
          exact ⟨hmem, by rw [hκp x0 hx0cov, hκx0]⟩
    rw [hset]
    have hnot : x0 ∉ ({p x0} : Finset V) := by
      simp [Ne.symm hx0cov]
    rw [Finset.card_insert_of_notMem hnot, Finset.card_singleton]
  calc coveredCard p = S.card := coveredCard_eq_filterCard p
    _ = ∑ c ∈ Finset.image κ S, (S.filter (fun x => κ x = c)).card :=
        Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    _ = ∑ _c ∈ Finset.image κ S, 2 :=
        Finset.sum_congr rfl (fun c hc => hfib c hc)
    _ = 2 * (Finset.image κ S).card := by
        rw [Finset.sum_const, smul_eq_mul]
        exact mul_comm _ _

theorem exists_missed_color {V : Type*} [Fintype V] [DecidableEq V] {ℓ : ℕ}
    {G : Fin (ℓ + 1) → SimpleGraph V} {p : V → V} {κ : V → Fin (ℓ + 1)}
    (h : MatchTrans G p κ) (hc : coveredCard p = 2 * ℓ) :
    ∃ m : Fin (ℓ + 1), ∀ w, p w ≠ w → κ w ≠ m := by
  have h2 := coveredCard_eq_two_mul h
  rw [hc] at h2
  have hcard : (Finset.image κ (Finset.univ.filter (fun x => p x ≠ x))).card = ℓ := by
    omega
  by_contra hcon
  push_neg at hcon
  have hsub : Finset.univ ⊆ Finset.image κ (Finset.univ.filter (fun x => p x ≠ x)) := by
    intro m _
    obtain ⟨w, hw1, hw2⟩ := hcon m
    exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw1⟩, hw2⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at hle
  omega

theorem exists_compl_pair {V : Type*} [Fintype V] [DecidableEq V] {ℓ : ℕ}
    {p : V → V} (hcard : Fintype.card V = 2 * ℓ + 2) (hc : coveredCard p = 2 * ℓ)
    {x : V} (hx : p x = x) :
    ∃ x', x' ≠ x ∧ p x' = x' ∧ ∀ t, p t ≠ t → t ≠ x → t ≠ x' := by
  set S := Finset.univ.filter (fun x => p x ≠ x) with hSdef
  have hScard : S.card = 2 * ℓ := by
    rw [← coveredCard_eq_filterCard p]
    exact hc
  have hcompl : (Finset.univ \ S).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard, hScard]
    omega
  have hxmem : x ∈ Finset.univ \ S := by
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ x, ?_⟩
    rw [hSdef]
    simp [hx]
  obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hcompl
  have hxab : x = a ∨ x = b := by
    rw [hset] at hxmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
    exact hxmem
  have hmem_of : ∀ t, p t ≠ t → t ∈ S := by
    intro t ht
    rw [hSdef]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩
  have hfixed_of : ∀ t ∈ Finset.univ \ S, p t = t := by
    intro t ht
    by_contra hne
    exact (Finset.mem_sdiff.mp ht).2 (hmem_of t hne)
  rcases hxab with hxa | hxb
  · refine ⟨b, by rw [hxa]; exact Ne.symm hab, hfixed_of b (by rw [hset]; simp), ?_⟩
    intro t ht htx htb
    have htS : t ∈ S := hmem_of t ht
    have htC : t ∈ Finset.univ \ S := by
      rw [hset]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact Or.inr htb
    exact (Finset.mem_sdiff.mp htC).2 htS
  · refine ⟨a, by rw [hxb]; exact hab, hfixed_of a (by rw [hset]; simp), ?_⟩
    intro t ht htx htb
    have htS : t ∈ S := hmem_of t ht
    have htC : t ∈ Finset.univ \ S := by
      rw [hset]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact Or.inl htb
    exact (Finset.mem_sdiff.mp htC).2 htS

theorem outdegM_eq_degOf_sub_one {V : Type*} [Fintype V] [DecidableEq V] {s : ℕ}
    {G : Fin s → SimpleGraph V} {p : V → V} {κ : V → Fin s} (h : MatchTrans G p κ)
    {u : V} (hu : p u ≠ u) :
    outdegM G p κ u = degOf G (κ u) u - 1 := by
  classical
  obtain ⟨hinv, hadj, hκp, horb⟩ := h
  have h1 : outdegM G p κ u =
      (Finset.univ.filter (fun w => p u ≠ u ∧ w ≠ p u ∧ (G (κ u)).Adj u w)).card := by
    rw [outdegM, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h2 : degOf G (κ u) u =
      (Finset.univ.filter (fun w => (G (κ u)).Adj u w)).card := by
    rw [degOf, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hset : Finset.univ.filter (fun w => p u ≠ u ∧ w ≠ p u ∧ (G (κ u)).Adj u w) =
      (Finset.univ.filter (fun w => (G (κ u)).Adj u w)).erase (p u) := by
    ext w
    simp [hu, Finset.mem_erase, and_comm, and_left_comm]
  have hmem : p u ∈ Finset.univ.filter (fun w => (G (κ u)).Adj u w) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj u hu⟩
  rw [h1, h2, hset, Finset.card_erase_of_mem hmem]

theorem outdegM_ge {V : Type*} [Fintype V] [DecidableEq V] {ℓ : ℕ}
    {G : Fin (ℓ + 1) → SimpleGraph V} {p : V → V} {κ : V → Fin (ℓ + 1)}
    (h : MatchTrans G p κ) (hdeg : MinDegHalf (n := 2 * ℓ + 2) G)
    {u : V} (hu : p u ≠ u) : ℓ ≤ outdegM G p κ u := by
  rw [outdegM_eq_degOf_sub_one h hu]
  have hd := hdeg (κ u) u
  omega

theorem arcCardM_ge {V : Type*} [Fintype V] [DecidableEq V] {ℓ : ℕ}
    {G : Fin (ℓ + 1) → SimpleGraph V} {p : V → V} {κ : V → Fin (ℓ + 1)}
    (h : MatchTrans G p κ) (hdeg : MinDegHalf (n := 2 * ℓ + 2) G)
    (hc : coveredCard p = 2 * ℓ) : 2 * ℓ * ℓ ≤ arcCardM G p κ := by
  have hsum := sum_outdegM_eq_arcCardM G p κ
  have hScard : (Finset.univ.filter (fun x => p x ≠ x)).card = 2 * ℓ := by
    rw [← coveredCard_eq_filterCard p]
    exact hc
  have hle1 : ∑ u ∈ Finset.univ.filter (fun x => p x ≠ x), ℓ ≤
      ∑ u ∈ Finset.univ.filter (fun x => p x ≠ x), outdegM G p κ u :=
    Finset.sum_le_sum (fun u hu => outdegM_ge h hdeg (Finset.mem_filter.mp hu).2)
  have hle2 : ∑ u ∈ Finset.univ.filter (fun x => p x ≠ x), outdegM G p κ u ≤
      ∑ u, outdegM G p κ u :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun u _ _ => Nat.zero_le _)
  have hconst : ∑ u ∈ Finset.univ.filter (fun x => p x ≠ x), ℓ = 2 * ℓ * ℓ := by
    rw [Finset.sum_const, smul_eq_mul, hScard]
  omega


theorem all_covered_of_coveredCard_eq {V : Type*} [Fintype V] [DecidableEq V] {ℓ : ℕ}
    {p : V → V} (hcard : Fintype.card V = 2 * ℓ + 2) (hc : coveredCard p = 2 * ℓ + 2) :
    ∀ x, p x ≠ x := by
  classical
  intro x
  by_contra hx
  have hfx : p x = x := hx
  have h1 : coveredCard p = (Finset.univ.filter (fun x => p x ≠ x)).card := by
    rw [coveredCard, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsub : Finset.univ.filter (fun x => p x ≠ x) ⊆ Finset.univ.erase x := by
    intro w hw
    have hw2 : p w ≠ w := (Finset.mem_filter.mp hw).2
    exact Finset.mem_erase.mpr ⟨fun h => hw2 (h ▸ hfx), Finset.mem_univ w⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hcard] at hle
  omega

theorem fixed_of_compl_pair {V : Type*} [Fintype V] [DecidableEq V] {ℓ : ℕ}
    {p : V → V} (hcard : Fintype.card V = 2 * ℓ + 2) (hc : coveredCard p = 2 * ℓ)
    {x x' : V} (hx : p x = x) (hx' : p x' = x') (hxx' : x ≠ x') :
    ∀ t, p t = t → t = x ∨ t = x' := by
  classical
  have h1 : coveredCard p = (Finset.univ.filter (fun x => p x ≠ x)).card := by
    rw [coveredCard, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hScard : (Finset.univ.filter (fun x => p x ≠ x)).card = 2 * ℓ := by
    rw [← h1]; exact hc
  have hcomplcard : (Finset.univ \ (Finset.univ.filter (fun x => p x ≠ x))).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard, hScard]
    omega
  have hsub : ({x, x'} : Finset V) ⊆
      Finset.univ \ (Finset.univ.filter (fun x => p x ≠ x)) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ t, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    rcases ht with rfl | rfl
    · exact hx
    · exact hx'
  have hpaircard : ({x, x'} : Finset V).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hxx']), Finset.card_singleton]
  have heq : ({x, x'} : Finset V) =
      Finset.univ \ (Finset.univ.filter (fun x => p x ≠ x)) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hpaircard, hcomplcard])
  intro t ht
  have htmem : t ∈ Finset.univ \ (Finset.univ.filter (fun x => p x ≠ x)) := by
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ t, ?_⟩
    simp [ht]
  rw [← heq] at htmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at htmem
  exact htmem

theorem perfect_of_add_edge {V : Type*} [Fintype V] [DecidableEq V] {ℓ : ℕ}
    {G : Fin (ℓ + 1) → SimpleGraph V} {p : V → V} {κ : V → Fin (ℓ + 1)}
    (h : MatchTrans G p κ) (hc : coveredCard p = 2 * ℓ)
    (hcard : Fintype.card V = 2 * ℓ + 2)
    {m : Fin (ℓ + 1)} (hmiss : ∀ w, p w ≠ w → κ w ≠ m)
    {x x' : V} (hx : p x = x) (hx' : p x' = x') (hxx' : x ≠ x')
    (hAdj : (G m).Adj x x') :
    ∃ p' κ', PerfectTrans G p' κ' := by
  refine ⟨pairOn p x x', colOn κ x x' m, matchTrans_pairOn h hx hx' hxx' hmiss hAdj, ?_⟩
  have hcc : coveredCard (pairOn p x x') = 2 * ℓ + 2 := by
    rw [coveredCard_pairOn hx hx' hxx', hc]
  exact all_covered_of_coveredCard_eq hcard hcc

theorem perfect_of_replace_add {V : Type*} [Fintype V] [DecidableEq V] {ℓ : ℕ}
    {G : Fin (ℓ + 1) → SimpleGraph V} {p : V → V} {κ : V → Fin (ℓ + 1)}
    (h : MatchTrans G p κ) (hc : coveredCard p = 2 * ℓ)
    (hcard : Fintype.card V = 2 * ℓ + 2)
    {m : Fin (ℓ + 1)} (hmiss : ∀ w, p w ≠ w → κ w ≠ m)
    {y x x' : V} (hy : p y ≠ y) (hx : p x = x) (hx' : p x' = x') (hxx' : x ≠ x')
    (hAdj1 : (G (κ y)).Adj y x) (hAdj2 : (G m).Adj x' (p y)) :
    ∃ p' κ', PerfectTrans G p' κ' := by
  obtain ⟨hinv, hadj, hκp, horb⟩ := h
  have hyx : p y = p y := rfl
  have hpy : p (p y) = y := hinv y
  have hyne : y ≠ p y := Ne.symm hy
  have hxy : x ≠ y := by
    intro hh
    apply hy
    rw [← hh]
    exact hx
  have hwx : p y ≠ x := by
    intro hh
    have h1 : p x = y := by
      rw [← hh]
      exact hinv y
    rw [hx] at h1
    exact hxy h1
  have hx'y : x' ≠ y := by
    intro hh
    apply hy
    rw [← hh]
    exact hx'
  have hx'w : x' ≠ p y := by
    intro hh
    have h1 : p (p y) ≠ p y := by
      rw [hinv]
      exact Ne.symm hy
    rw [← hh] at h1
    exact h1 hx'
  have h1cov : coveredCard (pairOff p y (p y)) + 2 = coveredCard p :=
    coveredCard_pairOff rfl hpy hyne
  have h1 : MatchTrans G (pairOff p y (p y)) κ :=
    matchTrans_pairOff ⟨hinv, hadj, hκp, horb⟩ rfl hpy hyne
  obtain ⟨hinv1, hadj1, hκp1, horb1⟩ := h1
  have hmiss1 : ∀ w, pairOff p y (p y) w ≠ w → κ w ≠ κ y := by
    intro w hw hκeq
    have hwy : w ≠ y := by
      rintro rfl
      exact hw (pairOff_self_left p hyne)
    have hww : w ≠ p y := by
      rintro rfl
      exact hw (pairOff_self_right p)
    have hold : p w ≠ w := by
      rw [← pairOff_of_ne p hwy hww]; exact hw
    have hh := horb w y hold hy hκeq
    rcases hh with hh | hh
    · exact hwy hh.symm
    · have hwy2 : w = p y := by
        calc w = p (p w) := (hinv w).symm
          _ = p y := by rw [← hh]
      exact hww hwy2
  have hp1x : pairOff p y (p y) x = x := by
    rw [pairOff_of_ne p hxy (Ne.symm hwx)]
    exact hx
  have h2 : MatchTrans G (pairOn (pairOff p y (p y)) y x) (colOn κ y x (κ y)) :=
    matchTrans_pairOn ⟨hinv1, hadj1, hκp1, horb1⟩ (pairOff_self_left p hyne) hp1x (Ne.symm hxy) hmiss1 hAdj1
  obtain ⟨hinv2, hadj2, hκp2, horb2⟩ := h2
  have hp2x' : pairOn (pairOff p y (p y)) y x x' = x' := by
    rw [pairOn_of_ne _ hx'y (Ne.symm hxx'), pairOff_of_ne p hx'y hx'w]
    exact hx'
  have hp2w : pairOn (pairOff p y (p y)) y x (p y) = p y := by
    rw [pairOn_of_ne _ hy hwx]
    exact pairOff_self_right p (a := y) (b := p y)
  have hmiss2 : ∀ w, pairOn (pairOff p y (p y)) y x w ≠ w →
      colOn κ y x (κ y) w ≠ m := by
    intro w hw hκeq
    by_cases hwy : w = y
    · rw [hwy] at hκeq
      rw [colOn_self_left κ (κ y) (Ne.symm hxy)] at hκeq
      exact hmiss y hy hκeq
    by_cases hwx2 : w = x
    · rw [hwx2] at hκeq
      rw [colOn_self_right κ (κ y)] at hκeq
      exact hmiss y hy hκeq
    · have hw1 : pairOff p y (p y) w ≠ w := by
        rw [← pairOn_of_ne (pairOff p y (p y)) hwy hwx2]; exact hw
      have hold : p w ≠ w := by
        have hne1 : w ≠ p y := by
          intro hh
          apply hw1
          rw [hh]
          exact pairOff_self_right p (a := y) (b := p y)
        rw [← pairOff_of_ne p hwy hne1]; exact hw1
      rw [colOn_of_ne κ (κ y) hwy hwx2] at hκeq
      exact hmiss w hold hκeq
  have h3 : MatchTrans G (pairOn (pairOn (pairOff p y (p y)) y x) x' (p y))
      (colOn (colOn κ y x (κ y)) x' (p y) m) :=
    matchTrans_pairOn ⟨hinv2, hadj2, hκp2, horb2⟩ hp2x' hp2w hx'w hmiss2 hAdj2
  refine ⟨pairOn (pairOn (pairOff p y (p y)) y x) x' (p y),
    colOn (colOn κ y x (κ y)) x' (p y) m, h3, ?_⟩
  have hcc1 : coveredCard (pairOn (pairOff p y (p y)) y x) =
      coveredCard (pairOff p y (p y)) + 2 :=
    coveredCard_pairOn (pairOff_self_left p hyne) hp1x (Ne.symm hxy)
  have hcc2 : coveredCard (pairOn (pairOn (pairOff p y (p y)) y x) x' (p y)) =
      coveredCard (pairOn (pairOff p y (p y)) y x) + 2 :=
    coveredCard_pairOn hp2x' hp2w hx'w
  have hcc : coveredCard (pairOn (pairOn (pairOff p y (p y)) y x) x' (p y)) = 2 * ℓ + 2 := by
    omega
  exact all_covered_of_coveredCard_eq hcard hcc

theorem exists_arc_and_adj {V : Type*} [Fintype V] [DecidableEq V] {ℓ : ℕ}
    {G : Fin (ℓ + 1) → SimpleGraph V} {p : V → V} {κ : V → Fin (ℓ + 1)}
    (h : MatchTrans G p κ) (hdeg : MinDegHalf (n := 2 * ℓ + 2) G)
    (hc : coveredCard p = 2 * ℓ) (hcard : Fintype.card V = 2 * ℓ + 2)
    (hamb : ∀ p' κ', PerfectTrans G p' κ' → False)
    {x x' : V} (hx : p x = x) (hx' : p x' = x') (hxx' : x ≠ x')
    (hcompl : ∀ t, p t = t → t = x ∨ t = x')
    {m : Fin (ℓ + 1)} (hmiss : ∀ w, p w ≠ w → κ w ≠ m)
    (hindeg : ℓ ≤ indegM G p κ x) :
    ∃ y, p y ≠ y ∧ x ≠ p y ∧ (G (κ y)).Adj y x ∧ (G m).Adj x' (p y) := by
  classical
  obtain ⟨hinv, hadj, hκp, horb⟩ := h
  by_contra hcon
  push_neg at hcon
  have hcov1 : coveredCard p =
      (Finset.univ.filter (fun x => p x ≠ x)).card := by
    rw [coveredCard, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hScard : (Finset.univ.filter (fun x => p x ≠ x)).card = 2 * ℓ := by
    rw [← hcov1]; exact hc
  have hSrc : indegM G p κ x =
      (Finset.univ.filter (fun u => p u ≠ u ∧ x ≠ p u ∧ (G (κ u)).Adj u x)).card := by
    rw [indegM, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hdeg1 : degOf G m x' =
      (Finset.univ.filter (fun w => (G m).Adj x' w)).card := by
    rw [degOf, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hdegge : 2 * ℓ + 2 ≤ 2 * degOf G m x' := hdeg m x'
  have hNmSub : Finset.univ.filter (fun w => (G m).Adj x' w) ⊆
      Finset.univ.filter (fun x => p x ≠ x) := by
    intro w hw
    have hadj' : (G m).Adj x' w := (Finset.mem_filter.mp hw).2
    have hwx : w ≠ x := by
      rintro rfl
      obtain ⟨p', κ', hp'⟩ := perfect_of_add_edge ⟨hinv, hadj, hκp, horb⟩ hc hcard
        hmiss hx' hx (Ne.symm hxx') hadj'
      exact hamb p' κ' hp'
    have hwx' : w ≠ x' := by
      rintro rfl
      exact hadj'.ne rfl
    have hpw : p w ≠ w := by
      by_contra hfix
      have hfeq : p w = w := hfix
      rcases hcompl w hfeq with hh | hh
      · exact hwx hh
      · exact hwx' hh
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hpw⟩
  have hPsub : Finset.image p
      (Finset.univ.filter (fun u => p u ≠ u ∧ x ≠ p u ∧ (G (κ u)).Adj u x)) ⊆
      Finset.univ.filter (fun x => p x ≠ x) := by
    intro w hw
    obtain ⟨u, hu, huw⟩ := Finset.mem_image.mp hw
    have hu2 := (Finset.mem_filter.mp hu).2
    have hpcov : p (p u) ≠ p u := by
      rw [hinv]
      exact Ne.symm hu2.1
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ w, huw ▸ hpcov⟩
  have hdisj : Disjoint (Finset.univ.filter (fun w => (G m).Adj x' w))
      (Finset.image p
        (Finset.univ.filter (fun u => p u ≠ u ∧ x ≠ p u ∧ (G (κ u)).Adj u x))) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have hadj' : (G m).Adj x' w := (Finset.mem_filter.mp hw1).2
    obtain ⟨u, hu, huw⟩ := Finset.mem_image.mp hw2
    have hu2 := (Finset.mem_filter.mp hu).2
    rw [← huw] at hadj'
    exact hcon u hu2.1 hu2.2.1 hu2.2.2 hadj'
  have hSrcCard : ℓ ≤ (Finset.univ.filter
      (fun u => p u ≠ u ∧ x ≠ p u ∧ (G (κ u)).Adj u x)).card := by
    rw [← hSrc]; exact hindeg
  have hPcard : (Finset.univ.filter
      (fun u => p u ≠ u ∧ x ≠ p u ∧ (G (κ u)).Adj u x)).card ≤
      (Finset.image p
        (Finset.univ.filter (fun u => p u ≠ u ∧ x ≠ p u ∧ (G (κ u)).Adj u x))).card := by
    have hinj : Function.Injective p := Function.Involutive.injective hinv
    rw [Finset.card_image_of_injective _ hinj]
  have hunion : (Finset.univ.filter (fun w => (G m).Adj x' w)) ∪
      (Finset.image p
        (Finset.univ.filter (fun u => p u ≠ u ∧ x ≠ p u ∧ (G (κ u)).Adj u x))) ⊆
      Finset.univ.filter (fun x => p x ≠ x) :=
    Finset.union_subset hNmSub hPsub
  have hcardle := Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint hdisj, hScard] at hcardle
  omega

theorem claim4_bound {V : Type*} [Fintype V] [DecidableEq V] {ℓ : ℕ}
    {G : Fin (ℓ + 1) → SimpleGraph V} {p : V → V} {κ : V → Fin (ℓ + 1)}
    (h : MatchTrans G p κ) (hdeg : MinDegHalf (n := 2 * ℓ + 2) G)
    (hc : coveredCard p = 2 * ℓ) (hcard : Fintype.card V = 2 * ℓ + 2)
    (hamb : ∀ p' κ', PerfectTrans G p' κ' → False)
    {x : V} (hx : p x = x) : (indegM G p κ x : ℤ) ≤ ℓ - 1 := by
  by_contra hgt
  have hindeg : ℓ ≤ indegM G p κ x := by
    have h1 : (ℓ : ℤ) ≤ indegM G p κ x := by omega
    exact_mod_cast h1
  obtain ⟨m, hmiss⟩ := exists_missed_color h hc
  obtain ⟨x', hx'ne, hx', hprop⟩ := exists_compl_pair hcard hc hx
  have hcompl : ∀ t, p t = t → t = x ∨ t = x' :=
    fixed_of_compl_pair hcard hc hx hx' (Ne.symm hx'ne)
  obtain ⟨y, hy, hxy, hadj1, hadj2⟩ := exists_arc_and_adj h hdeg hc hcard hamb
    hx hx' (Ne.symm hx'ne) hcompl hmiss hindeg
  obtain ⟨p', κ', hp'⟩ := perfect_of_replace_add h hc hcard hmiss hy hx hx'
    (Ne.symm hx'ne) hadj1 hadj2
  exact hamb p' κ' hp'


theorem exists_swap1 {V : Type*} [Fintype V] [DecidableEq V] {ℓ : ℕ}
    {G : Fin (ℓ + 1) → SimpleGraph V} {p : V → V} {κ : V → Fin (ℓ + 1)}
    (h : MatchTrans G p κ) {x y : V} (hx : p x ≠ x) (hxy : p x = y) (hyx : p y = x)
    {m i : Fin (ℓ + 1)} (hmiss : ∀ w, p w ≠ w → κ w ≠ m) (hi : i = m ∨ i = κ x)
    {z : V} (hz : p z = z) (hAdj : (G i).Adj y z)
    (hindeg : ℓ + 1 ≤ indegM G p κ x) :
    ∃ p' κ', MatchTrans G p' κ' ∧ coveredCard p' = coveredCard p ∧ p' x = x ∧
      ℓ + 1 ≤ indegM G p' κ' x := by
  classical
  obtain ⟨hinv, hadj, hκp, horb⟩ := h
  have hne_xy : x ≠ y := by
    rw [hxy] at hx
    exact Ne.symm hx
  have hycover : p y ≠ y := by
    rw [hyx]
    exact hne_xy
  have hxadj : (G (κ x)).Adj x y := by
    rw [← hxy]
    exact hadj x hx
  have hi' : i = κ x ∨ ∀ w, p w ≠ w → κ w ≠ i := by
    rcases hi with hi | hi
    · refine Or.inr (fun w hw hκw => ?_)
      rw [hi] at hκw
      exact hmiss w hw hκw
    · exact Or.inl hi
  have hzx : z ≠ x := by
    intro hh
    subst hh
    exact hx hz
  have hzy : z ≠ y := by
    intro hh
    subst hh
    exact hycover hz
  have hyz : y ≠ z := Ne.symm hzy
  have hmatch : MatchTrans G (pairOn (pairOff p x y) y z) (colOn κ y z i) :=
    matchTrans_replace ⟨hinv, hadj, hκp, horb⟩ hxy hyx hz hxadj hAdj hi'
  have hcov : coveredCard (pairOn (pairOff p x y) y z) = coveredCard p :=
    coveredCard_replace hxy hyx hz hne_xy hyz hzx hzy
  have hp'x : pairOn (pairOff p x y) y z x = x := by
    rw [pairOn_of_ne (pairOff p x y) hne_xy (Ne.symm hzx),
      pairOff_self_left p hne_xy]
  have hSrc : indegM G p κ x =
      (Finset.univ.filter (fun u => p u ≠ u ∧ x ≠ p u ∧ (G (κ u)).Adj u x)).card := by
    rw [indegM, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hSrc' : indegM G (pairOn (pairOff p x y) y z) (colOn κ y z i) x =
      (Finset.univ.filter (fun u => pairOn (pairOff p x y) y z u ≠ u ∧
        x ≠ pairOn (pairOff p x y) y z u ∧
        (G (colOn κ y z i u)).Adj u x)).card := by
    rw [indegM, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsub : Finset.univ.filter (fun u => p u ≠ u ∧ x ≠ p u ∧ (G (κ u)).Adj u x) ⊆
      Finset.univ.filter (fun u => pairOn (pairOff p x y) y z u ≠ u ∧
        x ≠ pairOn (pairOff p x y) y z u ∧
        (G (colOn κ y z i u)).Adj u x) := by
    intro u hu
    have hu2 := (Finset.mem_filter.mp hu).2
    have hu1 : p u ≠ u := hu2.1
    have hux : u ≠ x := by
      intro hh
      subst hh
      exact hu2.2.2.ne rfl
    have huy : u ≠ y := by
      intro hh
      subst hh
      exact hu2.2.1 hyx.symm
    have huz : u ≠ z := by
      intro hh
      subst hh
      exact hu1 hz
    have hp'u : pairOn (pairOff p x y) y z u = p u := by
      rw [pairOn_of_ne _ huy huz, pairOff_of_ne p hux huy]
    have hκ'u : colOn κ y z i u = κ u := colOn_of_ne κ i huy huz
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ u, by rw [hp'u]; exact hu1, by rw [hp'u]; exact hu2.2.1,
      by rw [hκ'u]; exact hu2.2.2⟩
  have hcardle := Finset.card_le_card hsub
  refine ⟨pairOn (pairOff p x y) y z, colOn κ y z i, hmatch, hcov, hp'x, ?_⟩
  omega

theorem exists_swap2 {V : Type*} [Fintype V] [DecidableEq V] {ℓ : ℕ}
    {G : Fin (ℓ + 1) → SimpleGraph V} {p : V → V} {κ : V → Fin (ℓ + 1)}
    (h : MatchTrans G p κ) {x y u z : V} {m k : Fin (ℓ + 1)}
    (hx : p x ≠ x) (hxy : p x = y) (hyx : p y = x) (hu : p u ≠ u)
    (hu1 : u ≠ x) (hu2 : u ≠ y) (hz : p z = z)
    (hmiss : ∀ w, p w ≠ w → κ w ≠ m) (hkx : κ x = k)
    (hAdjYu : (G k).Adj y u) (hAdjUz : (G m).Adj (p u) z) :
    ∃ p' κ', MatchTrans G p' κ' ∧ coveredCard p' = coveredCard p ∧ p' x = x ∧
      (indegM G p κ x : ℤ) ≤ indegM G p' κ' x + 1 := by
  classical
  obtain ⟨hinv, hadj, hκp, horb⟩ := h
  have hne_xy : x ≠ y := by
    rw [hxy] at hx
    exact Ne.symm hx
  have hycover : p y ≠ y := by
    rw [hyx]
    exact hne_xy
  have hκy : κ y = k := by
    have hh := hκp y hycover
    rw [hyx, hkx] at hh
    exact hh.symm
  have hkm : k ≠ m := by
    rw [← hkx]
    exact hmiss x hx
  have hux : p u ≠ x := by
    intro hh
    apply hu2
    calc u = p (p u) := (hinv u).symm
      _ = p x := by rw [hh]
      _ = y := hxy
  have huy : p u ≠ y := by
    intro hh
    apply hu1
    calc u = p (p u) := (hinv u).symm
      _ = p y := by rw [hh]
      _ = x := hyx
  have huz : u ≠ z := by
    intro hh
    subst hh
    exact hu hz
  have hpuz : p u ≠ z := by
    intro hh
    have h1 : p (p u) ≠ p u := by
      rw [hinv]
      exact Ne.symm hu
    rw [hh] at h1
    exact h1 hz
  have hxz : x ≠ z := by
    intro hh
    subst hh
    exact hx hz
  have hyz : y ≠ z := by
    intro hh
    subst hh
    exact hycover hz
  have h1match : MatchTrans G (pairOff p x y) κ :=
    matchTrans_pairOff ⟨hinv, hadj, hκp, horb⟩ hxy hyx hne_xy
  have hp1u : pairOff p x y u = p u := pairOff_of_ne p hu1 hu2
  have hp1pu : pairOff p x y (p u) = u := by
    rw [pairOff_of_ne p hux huy]
    exact hinv u
  have h2match : MatchTrans G (pairOff (pairOff p x y) u (p u)) κ :=
    matchTrans_pairOff h1match hp1u hp1pu (Ne.symm hu)
  obtain ⟨hinv1, hadj1, hκp1, horb1⟩ := h2match
  have hp2y : pairOff (pairOff p x y) u (p u) y = y := by
    rw [pairOff_of_ne _ (Ne.symm hu2) (Ne.symm huy)]
    exact pairOff_self_right p (a := x) (b := y)
  have hp2u : pairOff (pairOff p x y) u (p u) u = u :=
    pairOff_self_left _ (Ne.symm hu)
  have hmiss3 : ∀ w, pairOff (pairOff p x y) u (p u) w ≠ w → κ w ≠ k := by
    intro w hw hκeq
    have hwu : w ≠ u := by
      rintro rfl
      exact hw (pairOff_self_left _ (Ne.symm hu))
    have hwpu : w ≠ p u := by
      rintro rfl
      exact hw (pairOff_self_right (pairOff p x y) (a := u) (b := p u))
    have hw1 : pairOff p x y w ≠ w := by
      rw [← pairOff_of_ne (pairOff p x y) hwu hwpu]; exact hw
    have hwx : w ≠ x := by
      rintro rfl
      exact hw1 (pairOff_self_left p hne_xy)
    have hwy : w ≠ y := by
      rintro rfl
      exact hw1 (pairOff_self_right p)
    have hold : p w ≠ w := by
      rw [← pairOff_of_ne p hwx hwy]; exact hw1
    have hh := horb w x hold hx (by rw [hκeq, hkx])
    rcases hh with hh | hh
    · exact hwx hh.symm
    · have hwy2 : w = p x := by
        calc w = p (p w) := (hinv w).symm
          _ = p x := by rw [← hh]
      rw [hxy] at hwy2
      exact hwy hwy2
  have h3match : MatchTrans G (pairOn (pairOff (pairOff p x y) u (p u)) y u)
      (colOn κ y u k) :=
    matchTrans_pairOn ⟨hinv1, hadj1, hκp1, horb1⟩ hp2y hp2u (Ne.symm hu2) hmiss3 hAdjYu
  obtain ⟨hinv3, hadj3, hκp3, horb3⟩ := h3match
  have hp3pu : pairOn (pairOff (pairOff p x y) u (p u)) y u (p u) = p u := by
    rw [pairOn_of_ne _ huy hu]
    exact pairOff_self_right (pairOff p x y) (a := u) (b := p u)
  have hp3z : pairOn (pairOff (pairOff p x y) u (p u)) y u z = z := by
    rw [pairOn_of_ne _ (Ne.symm hyz) (Ne.symm huz),
      pairOff_of_ne _ (Ne.symm huz) (Ne.symm hpuz), pairOff_of_ne p (Ne.symm hxz) (Ne.symm hyz)]
    exact hz
  have hmiss4 : ∀ w, pairOn (pairOff (pairOff p x y) u (p u)) y u w ≠ w →
      colOn κ y u k w ≠ m := by
    intro w hw hκeq
    by_cases hwy : w = y
    · rw [hwy] at hκeq
      rw [colOn_self_left κ k (Ne.symm hu2)] at hκeq
      exact hkm hκeq
    by_cases hwu : w = u
    · rw [hwu] at hκeq
      rw [colOn_self_right κ k] at hκeq
      exact hkm hκeq
    · have hw2 : pairOff (pairOff p x y) u (p u) w ≠ w := by
        rw [← pairOn_of_ne (pairOff (pairOff p x y) u (p u)) hwy hwu]; exact hw
      have hwpu : w ≠ p u := by
        intro hh
        apply hw2
        rw [hh]
        exact pairOff_self_right (pairOff p x y) (a := u) (b := p u)
      rw [colOn_of_ne κ k hwy hwu] at hκeq
      have hw1 : pairOff p x y w ≠ w := by
        rw [← pairOff_of_ne (pairOff p x y) hwu hwpu]; exact hw2
      have hwx : w ≠ x := by
        rintro rfl
        exact hw1 (pairOff_self_left p hne_xy)
      have hwy2 : w ≠ y := by
        rintro rfl
        exact hw1 (pairOff_self_right p)
      have hold : p w ≠ w := by
        rw [← pairOff_of_ne p hwx hwy2]; exact hw1
      exact hmiss w hold hκeq
  have h4match : MatchTrans G
      (pairOn (pairOn (pairOff (pairOff p x y) u (p u)) y u) (p u) z)
      (colOn (colOn κ y u k) (p u) z m) :=
    matchTrans_pairOn ⟨hinv3, hadj3, hκp3, horb3⟩ hp3pu hp3z hpuz
      (fun w hw => hmiss4 w hw) hAdjUz
  refine ⟨pairOn (pairOn (pairOff (pairOff p x y) u (p u)) y u) (p u) z,
    colOn (colOn κ y u k) (p u) z m, h4match, ?_, ?_, ?_⟩
  · have c1 := coveredCard_pairOff (p := p) hxy hyx hne_xy
    have c2 := coveredCard_pairOff (p := pairOff p x y) hp1u hp1pu (Ne.symm hu)
    have c3 := coveredCard_pairOn (p := pairOff (pairOff p x y) u (p u)) hp2y hp2u (Ne.symm hu2)
    have c4 := coveredCard_pairOn
      (p := pairOn (pairOff (pairOff p x y) u (p u)) y u) hp3pu hp3z hpuz
    omega
  · have hx1 : pairOff (pairOff p x y) u (p u) x = x := by
      rw [pairOff_of_ne _ (Ne.symm hu1) (Ne.symm hux)]
      exact pairOff_self_left p hne_xy
    rw [pairOn_of_ne _ (Ne.symm hux) hxz,
      pairOn_of_ne _ hne_xy (Ne.symm hu1)]
    exact hx1
  · have hSrc : indegM G p κ x =
        (Finset.univ.filter (fun u => p u ≠ u ∧ x ≠ p u ∧ (G (κ u)).Adj u x)).card := by
      rw [indegM, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hSrc4 : indegM G (pairOn (pairOn (pairOff (pairOff p x y) u (p u)) y u) (p u) z)
        (colOn (colOn κ y u k) (p u) z m) x =
        (Finset.univ.filter (fun t => pairOn (pairOn (pairOff (pairOff p x y) u (p u)) y u) (p u) z t ≠ t ∧
          x ≠ pairOn (pairOn (pairOff (pairOff p x y) u (p u)) y u) (p u) z t ∧
          (G (colOn (colOn κ y u k) (p u) z m t)).Adj t x)).card := by
      rw [indegM, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hval : ∀ w, w ≠ x → w ≠ y → w ≠ u → w ≠ p u → w ≠ z →
        pairOn (pairOn (pairOff (pairOff p x y) u (p u)) y u) (p u) z w = p w ∧
        colOn (colOn κ y u k) (p u) z m w = κ w := by
      intro w hwx hwy hwu hwpu hwz
      constructor
      · rw [pairOn_of_ne _ hwpu hwz, pairOn_of_ne _ hwy hwu,
          pairOff_of_ne _ hwu hwpu, pairOff_of_ne p hwx hwy]
      · rw [colOn_of_ne _ m hwpu hwz, colOn_of_ne κ k hwy hwu]
    have hySrc : y ∈ Finset.univ.filter (fun t =>
        pairOn (pairOn (pairOff (pairOff p x y) u (p u)) y u) (p u) z t ≠ t ∧
        x ≠ pairOn (pairOn (pairOff (pairOff p x y) u (p u)) y u) (p u) z t ∧
        (G (colOn (colOn κ y u k) (p u) z m t)).Adj t x) := by
      have hp4y : pairOn (pairOn (pairOff (pairOff p x y) u (p u)) y u) (p u) z y = u := by
        rw [pairOn_of_ne _ (Ne.symm huy) hyz,
          pairOn_self_left _ (Ne.symm hu2)]
      have hκ4y : colOn (colOn κ y u k) (p u) z m y = k := by
        rw [colOn_of_ne _ m (Ne.symm huy) hyz, colOn_self_left κ k (Ne.symm hu2)]
      have hadjyk : (G k).Adj y x := by
        have hh := hadj y hycover
        rw [hκy, hyx] at hh
        exact hh
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ y, by rw [hp4y]; exact hu2,
        by rw [hp4y]; exact Ne.symm hu1, by rw [hκ4y]; exact hadjyk⟩
    have hyNotSrc : y ∉ Finset.univ.filter
        (fun u => p u ≠ u ∧ x ≠ p u ∧ (G (κ u)).Adj u x) := by
      intro hySrc
      exact (Finset.mem_filter.mp hySrc).2.2.1 hyx.symm
    have hsub : Finset.univ.filter (fun u => p u ≠ u ∧ x ≠ p u ∧ (G (κ u)).Adj u x)         \ ({u, p u} : Finset V) ⊆
        (Finset.univ.filter (fun t =>
          pairOn (pairOn (pairOff (pairOff p x y) u (p u)) y u) (p u) z t ≠ t ∧
          x ≠ pairOn (pairOn (pairOff (pairOff p x y) u (p u)) y u) (p u) z t ∧
          (G (colOn (colOn κ y u k) (p u) z m t)).Adj t x)).erase y := by
      intro w hw
      have hwSrc : w ∈ Finset.univ.filter
          (fun u => p u ≠ u ∧ x ≠ p u ∧ (G (κ u)).Adj u x) :=
        (Finset.mem_sdiff.mp hw).1
      have hw2 := (Finset.mem_filter.mp hwSrc).2
      have hwnot : w ∉ ({u, p u} : Finset V) := (Finset.mem_sdiff.mp hw).2
      have hwu : w ≠ u := by
        intro hh
        apply hwnot
        rw [hh]
        simp
      have hwpu : w ≠ p u := by
        intro hh
        apply hwnot
        rw [hh]
        simp
      have hwx : w ≠ x := by
        intro hh
        subst hh
        exact hw2.2.2.ne rfl
      have hwy : w ≠ y := by
        intro hh
        subst hh
        exact hw2.2.1 hyx.symm
      have hwz : w ≠ z := by
        intro hh
        subst hh
        exact hw2.1 hz
      obtain ⟨hp4w, hκ4w⟩ := hval w hwx hwy hwu hwpu hwz
      rw [Finset.mem_erase]
      exact ⟨hwy, Finset.mem_filter.mpr ⟨Finset.mem_univ w,
        by rw [hp4w]; exact hw2.1, by rw [hp4w]; exact hw2.2.1,
        by rw [hκ4w]; exact hw2.2.2⟩⟩
    have hcard1 : (Finset.univ.filter
        (fun u => p u ≠ u ∧ x ≠ p u ∧ (G (κ u)).Adj u x)).card ≤
        (Finset.univ.filter (fun u => p u ≠ u ∧ x ≠ p u ∧ (G (κ u)).Adj u x)           \ ({u, p u} : Finset V)).card + 2 := by
      have hcov : Finset.univ.filter (fun u => p u ≠ u ∧ x ≠ p u ∧ (G (κ u)).Adj u x) ⊆
          (Finset.univ.filter (fun u => p u ≠ u ∧ x ≠ p u ∧ (G (κ u)).Adj u x)             \ ({u, p u} : Finset V)) ∪ ({u, p u} : Finset V) := by
        intro w hw
        by_cases hwu : w = u
        · rw [hwu]
          simp
        by_cases hwpu : w = p u
        · rw [hwpu]
          simp
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, by
            simp [hwu, hwpu]⟩)
      have hle := Finset.card_le_card hcov
      have hunion := Finset.card_union_le
        (Finset.univ.filter (fun u => p u ≠ u ∧ x ≠ p u ∧ (G (κ u)).Adj u x)           \ ({u, p u} : Finset V)) ({u, p u} : Finset V)
      have hpair : ({u, p u} : Finset V).card ≤ 2 := by
        have hh := Finset.card_insert_le u ({p u} : Finset V)
        simp only [Finset.card_singleton] at hh
        exact hh
      omega
    have hcard2 := Finset.card_le_card hsub
    have hcard3 : ((Finset.univ.filter (fun t =>
        pairOn (pairOn (pairOff (pairOff p x y) u (p u)) y u) (p u) z t ≠ t ∧
        x ≠ pairOn (pairOn (pairOff (pairOff p x y) u (p u)) y u) (p u) z t ∧
        (G (colOn (colOn κ y u k) (p u) z m t)).Adj t x )).erase y).card + 1 =
        (Finset.univ.filter (fun t =>
          pairOn (pairOn (pairOff (pairOff p x y) u (p u)) y u) (p u) z t ≠ t ∧
          x ≠ pairOn (pairOn (pairOff (pairOff p x y) u (p u)) y u) (p u) z t ∧
          (G (colOn (colOn κ y u k) (p u) z m t)).Adj t x)).card := by
      rw [Finset.card_erase_of_mem hySrc]
      have hpos : 0 < (Finset.univ.filter (fun t =>
          pairOn (pairOn (pairOff (pairOff p x y) u (p u)) y u) (p u) z t ≠ t ∧
          x ≠ pairOn (pairOn (pairOff (pairOff p x y) u (p u)) y u) (p u) z t ∧
          (G (colOn (colOn κ y u k) (p u) z m t)).Adj t x)).card :=
        Finset.card_pos.mpr ⟨y, hySrc⟩
      omega
    rw [hSrc, hSrc4]
    omega


theorem claim5_bound {V : Type*} [Fintype V] [DecidableEq V] {ℓ : ℕ}
    {G : Fin (ℓ + 1) → SimpleGraph V} {p : V → V} {κ : V → Fin (ℓ + 1)}
    (h : MatchTrans G p κ) (hdeg : MinDegHalf (n := 2 * ℓ + 2) G)
    (hc : coveredCard p = 2 * ℓ) (hcard : Fintype.card V = 2 * ℓ + 2)
    (hamb : ∀ p' κ', PerfectTrans G p' κ' → False)
    (x : V) : (indegM G p κ x : ℤ) ≤ ℓ := by
  classical
  obtain ⟨hinv, hadj, hκp, horb⟩ := h
  by_contra hgt
  have hindegZ : (ℓ : ℤ) + 1 ≤ indegM G p κ x := by omega
  have hindeg : ℓ + 1 ≤ indegM G p κ x := by exact_mod_cast hindegZ
  by_cases hxfix : p x = x
  · have hh := claim4_bound ⟨hinv, hadj, hκp, horb⟩ hdeg hc hcard hamb hxfix
    omega
  have hx : p x ≠ x := hxfix
  have hycover : p (p x) ≠ p x := by
    rw [hinv]
    exact Ne.symm hx
  obtain ⟨m, hmiss⟩ := exists_missed_color ⟨hinv, hadj, hκp, horb⟩ hc
  have hexfix : ∃ z, p z = z := by
    by_contra hcon
    push_neg at hcon
    have hcov1 : coveredCard p = (Finset.univ.filter (fun x => p x ≠ x)).card := by
      rw [coveredCard, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilter : Finset.univ.filter (fun x => p x ≠ x) = Finset.univ :=
      Finset.eq_univ_of_forall (fun t => Finset.mem_filter.mpr ⟨Finset.mem_univ t, hcon t⟩)
    rw [hfilter, Finset.card_univ, hcard] at hcov1
    omega
  obtain ⟨z0, hz0⟩ := hexfix
  obtain ⟨z', hz'ne, hz', hprop⟩ := exists_compl_pair hcard hc hz0
  have hcompl : ∀ t, p t = t → t = z0 ∨ t = z' :=
    fixed_of_compl_pair hcard hc hz0 hz' (Ne.symm hz'ne)
  by_cases hex : ∃ i, ∃ w, (i = m ∨ i = κ x) ∧ (w = z0 ∨ w = z') ∧ (G i).Adj (p x) w
  · obtain ⟨i, w, hi, hwzone, hAdj⟩ := hex
    have hzw : p w = w := by
      rcases hwzone with rfl | rfl
      · exact hz0
      · exact hz'
    obtain ⟨p', κ', hmatch', hcov', hp'x, hindeg'⟩ :=
      exists_swap1 ⟨hinv, hadj, hκp, horb⟩ hx rfl (hinv x) hmiss hi hzw hAdj hindeg
    have hh := claim4_bound hmatch' hdeg (by rw [hcov']; exact hc) hcard hamb hp'x
    omega
  push_neg at hex
  by_cases hℓ : ℓ = 0
  · subst hℓ
    exfalso
    have hxz0 : x ≠ z0 := by
      intro hh
      subst hh
      exact hx hz0
    have hxz' : x ≠ z' := by
      intro hh
      subst hh
      exact hx hz'
    have h3 : ({x, z0, z'} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hxz0, hxz']),
        Finset.card_insert_of_notMem (by simp [Ne.symm hz'ne]), Finset.card_singleton]
    have hle := Finset.card_le_card (Finset.subset_univ ({x, z0, z'} : Finset V))
    rw [h3, Finset.card_univ, hcard] at hle
    omega
  have hℓ1 : 1 ≤ ℓ := by omega
  have hpxz0 : p x ≠ z0 := by
    intro hh
    have h1 : p (p x) ≠ p x := hycover
    rw [hh] at h1
    exact h1 hz0
  have hAdjpx : (G (κ x)).Adj (p x) x := by
    have hh := hadj (p x) hycover
    rw [hinv, hκp x hx] at hh
    exact hh
  have hκpx : κ (p x) = κ x := hκp x hx
  have hcov1 : coveredCard p = (Finset.univ.filter (fun x => p x ≠ x)).card := by
    rw [coveredCard, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hScard : (Finset.univ.filter (fun x => p x ≠ x)).card = 2 * ℓ := by
    rw [← hcov1]; exact hc
  have hNb : (Finset.univ.filter (fun w => (G (κ x)).Adj (p x) w)).card =
      degOf G (κ x) (p x) := by
    rw [degOf, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hNbge : ℓ + 1 ≤ (Finset.univ.filter (fun w => (G (κ x)).Adj (p x) w)).card := by
    rw [hNb]
    have hd := hdeg (κ x) (p x)
    omega
  have hNYeq : (Finset.univ.filter (fun w => (G (κ x)).Adj (p x) w)).filter
        (fun w => w ≠ x ∧ w ≠ p x ∧ w ≠ z0) =
      (Finset.univ.filter (fun w => (G (κ x)).Adj (p x) w)).erase x := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨hadj', hwx, -, -⟩
      exact ⟨hwx, hadj'⟩
    · rintro ⟨hwx, hadj'⟩
      refine ⟨hadj', hwx, fun hh => (hadj'.ne) (by rw [hh]), ?_⟩
      intro hh
      rw [hh] at hadj'
      exact hex (κ x) z0 (Or.inr rfl) (Or.inl rfl) hadj'
  have hNYcard : ℓ ≤ ((Finset.univ.filter (fun w => (G (κ x)).Adj (p x) w)).filter
        (fun w => w ≠ x ∧ w ≠ p x ∧ w ≠ z0)).card := by
    rw [hNYeq, Finset.card_erase_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hAdjpx⟩)]
    show ℓ ≤ (Finset.univ.filter (fun w => (G (κ x)).Adj (p x) w)).card - 1
    omega
  have hGm : (Finset.univ.filter (fun w => (G m).Adj z0 w)).card = degOf G m z0 := by
    rw [degOf, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hGmge : ℓ + 1 ≤ (Finset.univ.filter (fun w => (G m).Adj z0 w)).card := by
    rw [hGm]
    have hd := hdeg m z0
    omega
  have hGmCov : ∀ w ∈ Finset.univ.filter (fun w => (G m).Adj z0 w), p w ≠ w := by
    intro w hw
    have hadj' : (G m).Adj z0 w := (Finset.mem_filter.mp hw).2
    have hwz0 : w ≠ z0 := Ne.symm hadj'.ne
    have hwz' : w ≠ z' := by
      intro hh
      subst hh
      obtain ⟨p', κ', hp'⟩ := perfect_of_add_edge ⟨hinv, hadj, hκp, horb⟩ hc hcard
        hmiss hz0 hz' (Ne.symm hz'ne) hadj'
      exact hamb p' κ' hp'
    by_contra hfix
    have hfeq : p w = w := hfix
    rcases hcompl w hfeq with hh | hh
    · exact hwz0 hh
    · exact hwz' hh
  have hF1eq : (Finset.univ.filter (fun w => (G m).Adj z0 w)).filter
        (fun w => p w ≠ w) =
      Finset.univ.filter (fun w => (G m).Adj z0 w) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, -⟩
      exact h1
    · intro h1
      exact ⟨h1, hGmCov w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h1⟩)⟩
  have hP'mem : ∀ w ∈ (Finset.univ.filter (fun w => (G m).Adj z0 w)).filter
        (fun w => p w ≠ w), p w ∈ Finset.image p
        ((Finset.univ.filter (fun w => (G m).Adj z0 w)).filter (fun w => p w ≠ w)) :=
    fun w hw => Finset.mem_image.mpr ⟨w, hw, rfl⟩
  have hP'card : ℓ + 1 ≤ (Finset.image p
      ((Finset.univ.filter (fun w => (G m).Adj z0 w)).filter
        (fun w => p w ≠ w))).card := by
    rw [Finset.card_image_of_injective _ (Function.Involutive.injective hinv),
      hF1eq]
    exact hGmge
  have hV'eq : Finset.univ.filter (fun t => t ≠ x ∧ t ≠ p x ∧ t ≠ z0) =
      Finset.univ \ ({x, p x, z0} : Finset V) := by
    ext t
    simp [Finset.mem_sdiff]
  have hV'card : (Finset.univ.filter (fun t => t ≠ x ∧ t ≠ p x ∧ t ≠ z0)).card =
      2 * ℓ - 1 := by
    have hxz0 : x ≠ z0 := by
      intro hh
      subst hh
      exact hx hz0
    have h3 : ({x, p x, z0} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [Ne.symm hx, hxz0]),
        Finset.card_insert_of_notMem (by simp [hpxz0]), Finset.card_singleton]
    rw [hV'eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard, h3]
    omega
  have hNYsub : (Finset.univ.filter (fun w => (G (κ x)).Adj (p x) w)).filter
        (fun w => w ≠ x ∧ w ≠ p x ∧ w ≠ z0) ⊆
      Finset.univ.filter (fun t => t ≠ x ∧ t ≠ p x ∧ t ≠ z0) := by
    intro w hw
    have hw2 := (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw2⟩
  have hP''sub : (Finset.image p
      ((Finset.univ.filter (fun w => (G m).Adj z0 w)).filter
        (fun w => p w ≠ w))).erase (p x) ⊆
      Finset.univ.filter (fun t => t ≠ x ∧ t ≠ p x ∧ t ≠ z0) := by
    intro w hw
    have hwP : w ∈ Finset.image p
        ((Finset.univ.filter (fun w => (G m).Adj z0 w)).filter (fun w => p w ≠ w)) :=
      (Finset.mem_erase.mp hw).2
    have hwne : w ≠ p x := (Finset.mem_erase.mp hw).1
    obtain ⟨u, hu, huw⟩ := Finset.mem_image.mp hwP
    have hu2 := (Finset.mem_filter.mp hu).2
    have hu1 : (G m).Adj z0 u := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
    have hwc : p w ≠ w := by
      rw [← huw, hinv]
      exact Ne.symm hu2
    have hwx : w ≠ x := by
      intro hh
      have hu_eq : u = p x := by
        calc u = p (p u) := (hinv u).symm
          _ = p x := by rw [huw, hh]
      rw [hu_eq] at hu1
      exact hex m z0 (Or.inl rfl) (Or.inl rfl) hu1.symm
    have hwz0 : w ≠ z0 := by
      intro hh
      subst hh
      exact hwc hz0
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwx, hwne, hwz0⟩
  have hP''card : ℓ ≤ ((Finset.image p
      ((Finset.univ.filter (fun w => (G m).Adj z0 w)).filter
        (fun w => p w ≠ w))).erase (p x)).card := by
    by_cases hmem : p x ∈ Finset.image p
        ((Finset.univ.filter (fun w => (G m).Adj z0 w)).filter (fun w => p w ≠ w))
    · rw [Finset.card_erase_of_mem hmem]
      omega
    · rw [Finset.erase_eq_self.mpr hmem]
      omega
  have hexu : ∃ u, u ∈ (Finset.univ.filter (fun w => (G (κ x)).Adj (p x) w)).filter
        (fun w => w ≠ x ∧ w ≠ p x ∧ w ≠ z0) ∧
      u ∈ (Finset.image p
        ((Finset.univ.filter (fun w => (G m).Adj z0 w)).filter
          (fun w => p w ≠ w))).erase (p x) := by
    by_contra hcon
    push_neg at hcon
    have hdisj : Disjoint ((Finset.univ.filter (fun w => (G (κ x)).Adj (p x) w)).filter
        (fun w => w ≠ x ∧ w ≠ p x ∧ w ≠ z0))
        ((Finset.image p
          ((Finset.univ.filter (fun w => (G m).Adj z0 w)).filter
            (fun w => p w ≠ w))).erase (p x)) :=
      Finset.disjoint_left.mpr (fun a ha1 ha2 => hcon a ha1 ha2)
    have hunion : ((Finset.univ.filter (fun w => (G (κ x)).Adj (p x) w)).filter
        (fun w => w ≠ x ∧ w ≠ p x ∧ w ≠ z0)) ∪
        ((Finset.image p
          ((Finset.univ.filter (fun w => (G m).Adj z0 w)).filter
            (fun w => p w ≠ w))).erase (p x)) ⊆
        Finset.univ.filter (fun t => t ≠ x ∧ t ≠ p x ∧ t ≠ z0) :=
      Finset.union_subset hNYsub hP''sub
    have hcardle := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisj, hV'card] at hcardle
    omega
  obtain ⟨u, huNY, huP''⟩ := hexu
  have hu2 := (Finset.mem_filter.mp huNY).2
  have huAdj : (G (κ x)).Adj (p x) u := (Finset.mem_filter.mp (Finset.mem_filter.mp huNY).1).2
  have huP' : u ∈ Finset.image p
      ((Finset.univ.filter (fun w => (G m).Adj z0 w)).filter
        (fun w => p w ≠ w)) := (Finset.mem_erase.mp huP'').2
  obtain ⟨w0, hw0, hpw0⟩ := Finset.mem_image.mp huP'
  have hw02 := (Finset.mem_filter.mp hw0).2
  have hw01 : (G m).Adj z0 w0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw0).1).2
  have hw0x : w0 ≠ x := by
    intro hh
    subst hh
    exact hu2.2.1 hpw0.symm
  have hw0y : w0 ≠ p x := by
    intro hh
    subst hh
    have h2 : u = x := by
      calc u = p (p x) := by rw [← hpw0]
        _ = x := hinv x
    exact hu2.1 h2
  have hpu : p u = w0 := by
    rw [← hpw0]
    exact hinv w0
  have hAdjUz : (G m).Adj (p u) z0 := by
    rw [hpu]
    exact hw01.symm
  have hu_u : p u ≠ u := by
    rw [hpu, ← hpw0]
    exact Ne.symm hw02
  obtain ⟨p'', κ'', hmatch'', hcov'', hp''x, hindeg''⟩ :=
    exists_swap2 ⟨hinv, hadj, hκp, horb⟩ hx rfl (hinv x) hu_u hu2.1 hu2.2.1 hz0
      hmiss rfl huAdj hAdjUz
  have hh := claim4_bound hmatch'' hdeg (by rw [hcov'']; exact hc) hcard hamb hp''x
  omega

theorem counting_high {V : Type*} [Fintype V] [DecidableEq V] {ℓ : ℕ}
    (d : V → ℕ) (S : Finset V)
    (hcardV : Fintype.card V = 2 * ℓ + 2) (hcardS : S.card = 2 * ℓ)
    (hout : ∀ x ∉ S, (d x : ℤ) ≤ ℓ - 1) (hall : ∀ x, (d x : ℤ) ≤ ℓ)
    (hsum : (2 : ℤ) * ℓ * ℓ ≤ ∑ x, (d x : ℤ)) :
    ℓ + 1 ≤ (S.filter (fun x => (ℓ : ℤ) - 1 ≤ d x)).card := by
  classical
  by_contra hcon
  have hhigh : (S.filter (fun x => (ℓ : ℤ) - 1 ≤ d x)).card ≤ ℓ := by omega
  have hsplit1 := Finset.sum_add_sum_compl S (fun x => (d x : ℤ))
  have hsplit2 := Finset.sum_filter_add_sum_filter_not S
    (fun x => (ℓ : ℤ) - 1 ≤ d x) (fun x => (d x : ℤ))
  have hcardC : (Sᶜ.card : ℤ) = 2 := by
    rw [Finset.card_compl, hcardV, hcardS]
    omega
  have hboundC : ∑ x ∈ Sᶜ, (d x : ℤ) ≤ (Sᶜ.card : ℤ) * (ℓ - 1) := by
    have hh := Finset.sum_le_card_nsmul Sᶜ (fun x => (d x : ℤ)) ((ℓ : ℤ) - 1)
      (fun x hx => hout x (Finset.mem_compl.mp hx))
    rwa [nsmul_eq_mul] at hh
  have hboundH : ∑ x ∈ S.filter (fun x => (ℓ : ℤ) - 1 ≤ d x), (d x : ℤ) ≤
      ((S.filter (fun x => (ℓ : ℤ) - 1 ≤ d x)).card : ℤ) * ℓ := by
    have hh := Finset.sum_le_card_nsmul
      (S.filter (fun x => (ℓ : ℤ) - 1 ≤ d x)) (fun x => (d x : ℤ)) (ℓ : ℤ)
      (fun x _ => hall x)
    rwa [nsmul_eq_mul] at hh
  have hboundL : ∑ x ∈ S.filter (fun x => ¬ (ℓ : ℤ) - 1 ≤ d x), (d x : ℤ) ≤
      ((S.filter (fun x => ¬ (ℓ : ℤ) - 1 ≤ d x)).card : ℤ) * (ℓ - 2) := by
    have hh := Finset.sum_le_card_nsmul
      (S.filter (fun x => ¬ (ℓ : ℤ) - 1 ≤ d x)) (fun x => (d x : ℤ)) ((ℓ : ℤ) - 2)
      (fun x hx => by have h2 := (Finset.mem_filter.mp hx).2; omega)
    rwa [nsmul_eq_mul] at hh
  have hcardHL : ((S.filter (fun x => (ℓ : ℤ) - 1 ≤ d x)).card : ℤ) +
      ((S.filter (fun x => ¬ (ℓ : ℤ) - 1 ≤ d x)).card : ℤ) = 2 * ℓ := by
    have hh := Finset.card_filter_add_card_filter_not
      (s := S) (p := fun x => (ℓ : ℤ) - 1 ≤ d x)
    rw [hcardS] at hh
    exact_mod_cast hh
  have hhighZ : ((S.filter (fun x => (ℓ : ℤ) - 1 ≤ d x)).card : ℤ) ≤ ℓ := by
    exact_mod_cast hhigh
  nlinarith [hsum, hsplit1, hsplit2, hboundC, hboundH, hboundL, hcardC, hcardHL,
    hhighZ, sq_nonneg ((ℓ : ℤ) - ((S.filter (fun x => (ℓ : ℤ) - 1 ≤ d x)).card : ℤ))]

theorem claim6_bound {V : Type*} [Fintype V] [DecidableEq V] {ℓ : ℕ}
    {G : Fin (ℓ + 1) → SimpleGraph V} {p : V → V} {κ : V → Fin (ℓ + 1)}
    (h : MatchTrans G p κ) (hdeg : MinDegHalf (n := 2 * ℓ + 2) G)
    (hc : coveredCard p = 2 * ℓ) (hcard : Fintype.card V = 2 * ℓ + 2)
    (hamb : ∀ p' κ', PerfectTrans G p' κ' → False) :
    ℓ + 1 ≤ ((Finset.univ.filter (fun x => p x ≠ x)).filter
      (fun x => (ℓ : ℤ) - 1 ≤ indegM G p κ x)).card := by
  classical
  have hS1 : coveredCard p = (Finset.univ.filter (fun x => p x ≠ x)).card := by
    rw [coveredCard, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hScard : (Finset.univ.filter (fun x => p x ≠ x)).card = 2 * ℓ := by
    rw [← hS1]; exact hc
  have hout : ∀ x ∉ Finset.univ.filter (fun x => p x ≠ x),
      (indegM G p κ x : ℤ) ≤ ℓ - 1 := by
    intro x hxS
    have hfx : p x = x := by
      by_contra hne
      exact hxS (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)
    exact claim4_bound h hdeg hc hcard hamb hfx
  have hall : ∀ x, (indegM G p κ x : ℤ) ≤ ℓ :=
    fun x => claim5_bound h hdeg hc hcard hamb x
  have hsumZ : (2 : ℤ) * ℓ * ℓ ≤ ∑ x, (indegM G p κ x : ℤ) := by
    have h1 := arcCardM_ge h hdeg hc
    have h2 := sum_indegM_eq_arcCardM G p κ
    have h3 : (∑ x, (indegM G p κ x : ℤ)) = ((∑ x, indegM G p κ x : ℕ) : ℤ) :=
      (Nat.cast_sum Finset.univ _).symm
    rw [h3, h2]
    exact_mod_cast h1
  exact counting_high (indegM G p κ) (Finset.univ.filter (fun x => p x ≠ x))
    hcard hScard hout hall hsumZ


theorem claim4a_bound {V : Type*} [Fintype V] [DecidableEq V] {ℓ : ℕ}
    {G : Fin (ℓ + 1) → SimpleGraph V} {p : V → V} {κ : V → Fin (ℓ + 1)}
    (h : MatchTrans G p κ) {x y z z' : V} {m k : Fin (ℓ + 1)}
    (hx : p x ≠ x) (hxy : p x = y) (hyx : p y = x) (hz : p z = z) (hz' : p z' = z')
    (hmiss : ∀ w, p w ≠ w → κ w ≠ m) (hkx : κ x = k)
    (hmAdj : (G m).Adj y z) (hindeg_x : (ℓ : ℤ) - 1 ≤ indegM G p κ x) :
    (ℓ : ℤ) - 1 ≤ (Nat.card {u // pairOn (pairOff p x y) y z u ≠ u ∧
      x ≠ pairOn (pairOff p x y) y z u ∧ (G (colOn κ y z m u)).Adj u x ∧
      u ≠ x ∧ u ≠ z ∧ u ≠ z'} : ℤ) := by
  classical
  obtain ⟨hinv, hadj, hκp, horb⟩ := h
  have hne_xy : x ≠ y := by
    rw [hxy] at hx
    exact Ne.symm hx
  have hT : Nat.card {u // pairOn (pairOff p x y) y z u ≠ u ∧
      x ≠ pairOn (pairOff p x y) y z u ∧ (G (colOn κ y z m u)).Adj u x ∧
      u ≠ x ∧ u ≠ z ∧ u ≠ z'} =
      ((Finset.univ.filter (fun u =>
        pairOn (pairOff p x y) y z u ≠ u ∧ x ≠ pairOn (pairOff p x y) y z u ∧
        (G (colOn κ y z m u)).Adj u x)).filter
        (fun t => t ≠ x ∧ t ≠ z ∧ t ≠ z')).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_filter]
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [hT]
  have hSrc : indegM G p κ x =
      (Finset.univ.filter (fun u => p u ≠ u ∧ x ≠ p u ∧ (G (κ u)).Adj u x)).card := by
    rw [indegM, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsub : Finset.univ.filter (fun u => p u ≠ u ∧ x ≠ p u ∧ (G (κ u)).Adj u x) ⊆
      (Finset.univ.filter (fun u =>
        pairOn (pairOff p x y) y z u ≠ u ∧ x ≠ pairOn (pairOff p x y) y z u ∧
        (G (colOn κ y z m u)).Adj u x)).filter (fun t => t ≠ x ∧ t ≠ z ∧ t ≠ z') := by
    intro u hu
    have hu2 := (Finset.mem_filter.mp hu).2
    have hu1 : p u ≠ u := hu2.1
    have hux : u ≠ x := by
      intro hh
      subst hh
      exact hu2.2.2.ne rfl
    have huy : u ≠ y := by
      intro hh
      subst hh
      exact hu2.2.1 hyx.symm
    have huz : u ≠ z := by
      intro hh
      subst hh
      exact hu1 hz
    have huz' : u ≠ z' := by
      intro hh
      subst hh
      exact hu1 hz'
    have hp'u : pairOn (pairOff p x y) y z u = p u := by
      rw [pairOn_of_ne _ huy huz, pairOff_of_ne p hux huy]
    have hκ'u : colOn κ y z m u = κ u := colOn_of_ne κ m huy huz
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u,
      by rw [hp'u]; exact hu1, by rw [hp'u]; exact hu2.2.1,
      by rw [hκ'u]; exact hu2.2.2⟩, hux, huz, huz'⟩
  have hcardle := Finset.card_le_card hsub
  have h1 : ((Finset.univ.filter (fun u => p u ≠ u ∧ x ≠ p u ∧
      (G (κ u)).Adj u x)).card : ℤ) ≤
      (((Finset.univ.filter (fun u =>
        pairOn (pairOff p x y) y z u ≠ u ∧ x ≠ pairOn (pairOff p x y) y z u ∧
        (G (colOn κ y z m u)).Adj u x)).filter
        (fun t => t ≠ x ∧ t ≠ z ∧ t ≠ z')).card : ℤ) := by
    exact_mod_cast hcardle
  rw [hSrc] at hindeg_x
  omega

theorem claim4b_bound {V : Type*} [Fintype V] [DecidableEq V] {ℓ : ℕ}
    {G : Fin (ℓ + 1) → SimpleGraph V} {p : V → V} {κ : V → Fin (ℓ + 1)}
    (h : MatchTrans G p κ) (hdeg : MinDegHalf (n := 2 * ℓ + 2) G)
    (hc : coveredCard p = 2 * ℓ) (hcard : Fintype.card V = 2 * ℓ + 2)
    (hamb : ∀ p' κ', PerfectTrans G p' κ' → False)
    {x y z z' : V} {m k : Fin (ℓ + 1)}
    (hx : p x ≠ x) (hxy : p x = y) (hyx : p y = x) (hz : p z = z) (hz' : p z' = z')
    (hzz' : z ≠ z') (hmiss : ∀ w, p w ≠ w → κ w ≠ m) (hkx : κ x = k)
    (hmAdj : (G m).Adj y z) (hindeg_x : (ℓ : ℤ) - 1 ≤ indegM G p κ x) :
    ℓ + 1 ≤ Nat.card {w // (G k).Adj z' w ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z'} := by
  classical
  obtain ⟨hinv, hadj, hκp, horb⟩ := h
  have hne_xy : x ≠ y := by
    rw [hxy] at hx
    exact Ne.symm hx
  have hycover : p y ≠ y := by
    rw [hyx]
    exact hne_xy
  have hκy : κ y = k := by
    have hh := hκp y hycover
    rw [hyx, hkx] at hh
    exact hh.symm
  have hkm : k ≠ m := by
    rw [← hkx]
    exact hmiss x hx
  have hxadj : (G (κ x)).Adj x y := by
    rw [← hxy]
    exact hadj x hx
  have hxz : x ≠ z := by
    intro hh
    subst hh
    exact hx hz
  have hxz' : x ≠ z' := by
    intro hh
    subst hh
    exact hx hz'
  have hyz : y ≠ z := by
    intro hh
    subst hh
    exact hycover hz
  have hyz' : y ≠ z' := by
    intro hh
    subst hh
    exact hycover hz'
  have h1match : MatchTrans G (pairOff p x y) κ :=
    matchTrans_pairOff ⟨hinv, hadj, hκp, horb⟩ hxy hyx hne_xy
  have hkxz' : ¬ (G k).Adj x z' := by
    intro hadj'
    have hp1z' : pairOff p x y z' = z' := by
      rw [pairOff_of_ne p (Ne.symm hxz') (Ne.symm hyz')]
      exact hz'
    have hmiss1 : ∀ w, pairOff p x y w ≠ w → κ w ≠ k := by
      intro w hw hκeq
      have hwx : w ≠ x := by
        rintro rfl
        exact hw (pairOff_self_left p hne_xy)
      have hwy : w ≠ y := by
        rintro rfl
        exact hw (pairOff_self_right p)
      have hold : p w ≠ w := by
        rw [← pairOff_of_ne p hwx hwy]; exact hw
      have hh := horb w x hold hx (by rw [hκeq, hkx])
      rcases hh with hh | hh
      · exact hwx hh.symm
      · have hwy2 : w = p x := by
          calc w = p (p w) := (hinv w).symm
            _ = p x := by rw [← hh]
        rw [hxy] at hwy2
        exact hwy hwy2
    have hmatch1 : MatchTrans G (pairOn (pairOff p x y) x z') (colOn κ x z' k) :=
      matchTrans_pairOn h1match (pairOff_self_left p hne_xy) hp1z' hxz' hmiss1 hadj'
    obtain ⟨hinv1, hadj1, hκp1, horb1⟩ := hmatch1
    have hp1y : pairOn (pairOff p x y) x z' y = y := by
      rw [pairOn_of_ne (pairOff p x y) (Ne.symm hne_xy) hyz']
      exact pairOff_self_right p (a := x) (b := y)
    have hp1z : pairOn (pairOff p x y) x z' z = z := by
      rw [pairOn_of_ne (pairOff p x y) (Ne.symm hxz) hzz',
        pairOff_of_ne p (Ne.symm hxz) (Ne.symm hyz)]
      exact hz
    have hmiss2 : ∀ w, pairOn (pairOff p x y) x z' w ≠ w →
        colOn κ x z' k w ≠ m := by
      intro w hw hκeq
      by_cases hwx : w = x
      · rw [hwx] at hκeq
        rw [colOn_self_left κ k hxz'] at hκeq
        exact hkm hκeq
      by_cases hwz' : w = z'
      · rw [hwz'] at hκeq
        rw [colOn_self_right κ k] at hκeq
        exact hkm hκeq
      · have hw1 : pairOff p x y w ≠ w := by
          rw [← pairOn_of_ne (pairOff p x y) hwx hwz']; exact hw
        have hwx2 : w ≠ x := hwx
        have hwy : w ≠ y := by
          rintro rfl
          exact hw1 (pairOff_self_right p)
        have hold : p w ≠ w := by
          rw [← pairOff_of_ne p hwx2 hwy]; exact hw1
        rw [colOn_of_ne κ k hwx hwz'] at hκeq
        exact hmiss w hold hκeq
    have hmatch2 : MatchTrans G (pairOn (pairOn (pairOff p x y) x z') y z)
        (colOn (colOn κ x z' k) y z m) :=
      matchTrans_pairOn ⟨hinv1, hadj1, hκp1, horb1⟩ hp1y hp1z hyz hmiss2 hmAdj
    have c1 := coveredCard_pairOff (p := p) hxy hyx hne_xy
    have c2 := coveredCard_pairOn (p := pairOff p x y)
      (pairOff_self_left p hne_xy) hp1z' hxz'
    have c3 := coveredCard_pairOn (p := pairOn (pairOff p x y) x z') hp1y hp1z hyz
    have hcc : coveredCard (pairOn (pairOn (pairOff p x y) x z') y z) = 2 * ℓ + 2 := by
      omega
    exact hamb _ _ ⟨hmatch2, all_covered_of_coveredCard_eq hcard hcc⟩
  have hkyz' : ¬ (G k).Adj y z' := by
    intro hadj'
    have hmatch1 : MatchTrans G (pairOn (pairOff p x y) y z') (colOn κ y z' k) :=
      matchTrans_replace ⟨hinv, hadj, hκp, horb⟩ hxy hyx hz' hxadj hadj' (Or.inl hkx.symm)
    have hcov1 : coveredCard (pairOn (pairOff p x y) y z') = 2 * ℓ := by
      rw [coveredCard_replace hxy hyx hz' hne_xy hyz' (Ne.symm hxz') (Ne.symm hyz')]
      exact hc
    have hp1x : pairOn (pairOff p x y) y z' x = x := by
      rw [pairOn_of_ne _ hne_xy hxz', pairOff_self_left p hne_xy]
    have hSrc : indegM G p κ x =
        (Finset.univ.filter (fun u => p u ≠ u ∧ x ≠ p u ∧ (G (κ u)).Adj u x)).card := by
      rw [indegM, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hSrc1 : indegM G (pairOn (pairOff p x y) y z') (colOn κ y z' k) x =
        (Finset.univ.filter (fun u => pairOn (pairOff p x y) y z' u ≠ u ∧
          x ≠ pairOn (pairOff p x y) y z' u ∧
          (G (colOn κ y z' k u)).Adj u x)).card := by
      rw [indegM, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsub : Finset.univ.filter (fun u => p u ≠ u ∧ x ≠ p u ∧ (G (κ u)).Adj u x) ⊆
        Finset.univ.filter (fun u => pairOn (pairOff p x y) y z' u ≠ u ∧
          x ≠ pairOn (pairOff p x y) y z' u ∧
          (G (colOn κ y z' k u)).Adj u x) := by
      intro u hu
      have hu2 := (Finset.mem_filter.mp hu).2
      have hu1 : p u ≠ u := hu2.1
      have hux : u ≠ x := by
        intro hh
        subst hh
        exact hu2.2.2.ne rfl
      have huy : u ≠ y := by
        intro hh
        subst hh
        exact hu2.2.1 hyx.symm
      have huz' : u ≠ z' := by
        intro hh
        subst hh
        exact hu1 hz'
      have hp1u : pairOn (pairOff p x y) y z' u = p u := by
        rw [pairOn_of_ne _ huy huz', pairOff_of_ne p hux huy]
      have hκ1u : colOn κ y z' k u = κ u := colOn_of_ne κ k huy huz'
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ u, by rw [hp1u]; exact hu1, by rw [hp1u]; exact hu2.2.1,
        by rw [hκ1u]; exact hu2.2.2⟩
    have hySrc1 : y ∈ Finset.univ.filter (fun u =>
        pairOn (pairOff p x y) y z' u ≠ u ∧ x ≠ pairOn (pairOff p x y) y z' u ∧
        (G (colOn κ y z' k u)).Adj u x) := by
      have hp1y : pairOn (pairOff p x y) y z' y = z' :=
        pairOn_self_left _ hyz'
      have hκ1y : colOn κ y z' k y = k := colOn_self_left κ k hyz'
      have hadjyk : (G k).Adj y x := by
        have hh := hadj y hycover
        rw [hκy, hyx] at hh
        exact hh
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ y, by rw [hp1y]; exact Ne.symm hyz',
        by rw [hp1y]; exact hxz', by rw [hκ1y]; exact hadjyk⟩
    have hyNotSrc : y ∉ Finset.univ.filter
        (fun u => p u ≠ u ∧ x ≠ p u ∧ (G (κ u)).Adj u x) := by
      intro hySrc
      exact (Finset.mem_filter.mp hySrc).2.2.1 hyx.symm
    have hlt : (Finset.univ.filter (fun u => p u ≠ u ∧ x ≠ p u ∧
        (G (κ u)).Adj u x)).card <
        (Finset.univ.filter (fun u => pairOn (pairOff p x y) y z' u ≠ u ∧
          x ≠ pairOn (pairOff p x y) y z' u ∧
          (G (colOn κ y z' k u)).Adj u x)).card :=
      Finset.card_lt_card ⟨hsub, fun hsub2 => hyNotSrc (hsub2 hySrc1)⟩
    have hhbound := claim4_bound hmatch1 hdeg hcov1 hcard hamb hp1x
    rw [hSrc] at hindeg_x
    rw [hSrc1] at hhbound
    have hltZ : ((Finset.univ.filter (fun u => p u ≠ u ∧ x ≠ p u ∧
        (G (κ u)).Adj u x)).card : ℤ) <
        ((Finset.univ.filter (fun u => pairOn (pairOff p x y) y z' u ≠ u ∧
          x ≠ pairOn (pairOff p x y) y z' u ∧
          (G (colOn κ y z' k u)).Adj u x)).card : ℤ) := by
      exact_mod_cast hlt
    omega
  have hT : Nat.card {w // (G k).Adj z' w ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z'} =
      ((Finset.univ.filter (fun w => (G k).Adj z' w)).filter
        (fun w => w ≠ x ∧ w ≠ y ∧ w ≠ z')).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_filter]
  rw [hT]
  have hNb : (Finset.univ.filter (fun w => (G k).Adj z' w)).card = degOf G k z' := by
    rw [degOf, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hNbge : ℓ + 1 ≤ (Finset.univ.filter (fun w => (G k).Adj z' w)).card := by
    rw [hNb]
    have hd := hdeg k z'
    omega
  have hFeq : (Finset.univ.filter (fun w => (G k).Adj z' w)).filter
        (fun w => w ≠ x ∧ w ≠ y ∧ w ≠ z') =
      Finset.univ.filter (fun w => (G k).Adj z' w) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, -⟩
      exact h1
    · intro h1
      refine ⟨h1, ?_, ?_, ?_⟩
      · intro hh
        subst hh
        exact hkxz' h1.symm
      · intro hh
        subst hh
        exact hkyz' h1.symm
      · exact Ne.symm h1.ne
  rw [hFeq]
  exact hNbge

theorem claim7_bound {V : Type*} [Fintype V] [DecidableEq V] {ℓ : ℕ}
    {G : Fin (ℓ + 1) → SimpleGraph V} {p : V → V} {κ : V → Fin (ℓ + 1)}
    (h : MatchTrans G p κ) (hdeg : MinDegHalf (n := 2 * ℓ + 2) G)
    (hc : coveredCard p = 2 * ℓ) (hcard : Fintype.card V = 2 * ℓ + 2)
    (hamb : ∀ p' κ', PerfectTrans G p' κ' → False)
    {x y z z' : V} {m k : Fin (ℓ + 1)}
    (hx : p x ≠ x) (hxy : p x = y) (hyx : p y = x) (hz : p z = z) (hz' : p z' = z')
    (hzz' : z ≠ z') (hmiss : ∀ w, p w ≠ w → κ w ≠ m) (hkx : κ x = k)
    (hmAdj : (G m).Adj y z) (hindeg_x : (ℓ : ℤ) - 1 ≤ indegM G p κ x) :
    ((ℓ : ℤ) - 1 ≤ (Nat.card {u // pairOn (pairOff p x y) y z u ≠ u ∧
      x ≠ pairOn (pairOff p x y) y z u ∧ (G (colOn κ y z m u)).Adj u x ∧
      u ≠ x ∧ u ≠ z ∧ u ≠ z'} : ℤ)) ∧
    (ℓ + 1 ≤ Nat.card {w // (G k).Adj z' w ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z'}) :=
  ⟨claim4a_bound h hx hxy hyx hz hz' hmiss hkx hmAdj hindeg_x,
   claim4b_bound h hdeg hc hcard hamb hx hxy hyx hz hz' hzz' hmiss hkx hmAdj hindeg_x⟩


theorem exists_bigger_of_pattern {V : Type*} [Fintype V] [DecidableEq V] {ℓ : ℕ}
    {G : Fin (ℓ + 1) → SimpleGraph V} {p : V → V} {κ : V → Fin (ℓ + 1)}
    (h : MatchTrans G p κ) {x x' a b : V} {m1 m2 : Fin (ℓ + 1)}
    (hx : p x = x) (hx' : p x' = x') (hxx' : x ≠ x') (hab : a ≠ b) (hpa : p a = b)
    (hmiss1 : ∀ w, p w ≠ w → κ w ≠ m1) (hmiss2 : ∀ w, p w ≠ w → κ w ≠ m2)
    (hm12 : m1 ≠ m2) (hAdj1 : (G m1).Adj x a) (hAdj2 : (G m2).Adj x' b) :
    ∃ p' κ', MatchTrans G p' κ' ∧ coveredCard p' = coveredCard p + 2 := by
  obtain ⟨hinv, hadj, hκp, horb⟩ := h
  have hba : p b = a := by
    rw [← hpa]
    exact hinv a
  have hacov : p a ≠ a := by
    rw [hpa]
    exact Ne.symm hab
  have hbcov : p b ≠ b := by
    rw [hba]
    exact hab
  have hxa : x ≠ a := by
    intro hh
    subst hh
    exact hacov hx
  have hxb : x ≠ b := by
    intro hh
    subst hh
    exact hbcov hx
  have hx'a : x' ≠ a := by
    intro hh
    subst hh
    exact hacov hx'
  have hx'b : x' ≠ b := by
    intro hh
    subst hh
    exact hbcov hx'
  have h1match : MatchTrans G (pairOff p a b) κ :=
    matchTrans_pairOff ⟨hinv, hadj, hκp, horb⟩ hpa hba hab
  have hp1x : pairOff p a b x = x := by
    rw [pairOff_of_ne p hxa hxb]
    exact hx
  have hmiss1' : ∀ w, pairOff p a b w ≠ w → κ w ≠ m1 := by
    intro w hw
    have hwa : w ≠ a := by
      rintro rfl
      exact hw (pairOff_self_left p hab)
    have hwb : w ≠ b := by
      rintro rfl
      exact hw (pairOff_self_right p)
    have hold : p w ≠ w := by
      rw [← pairOff_of_ne p hwa hwb]; exact hw
    exact hmiss1 w hold
  have h2match : MatchTrans G (pairOn (pairOff p a b) x a) (colOn κ x a m1) :=
    matchTrans_pairOn h1match hp1x (pairOff_self_left p hab) hxa hmiss1' hAdj1
  obtain ⟨hinv2, hadj2, hκp2, horb2⟩ := h2match
  have hp2x' : pairOn (pairOff p a b) x a x' = x' := by
    rw [pairOn_of_ne _ (Ne.symm hxx') hx'a,
      pairOff_of_ne p hx'a hx'b]
    exact hx'
  have hp2b : pairOn (pairOff p a b) x a b = b := by
    rw [pairOn_of_ne _ (Ne.symm hxb) (Ne.symm hab)]
    exact pairOff_self_right p (a := a) (b := b)
  have hmiss2' : ∀ w, pairOn (pairOff p a b) x a w ≠ w →
      colOn κ x a m1 w ≠ m2 := by
    intro w hw hκeq
    by_cases hwx : w = x
    · rw [hwx] at hκeq
      rw [colOn_self_left κ m1 hxa] at hκeq
      exact hm12 hκeq
    by_cases hwa : w = a
    · rw [hwa] at hκeq
      rw [colOn_self_right κ m1] at hκeq
      exact hm12 hκeq
    · have hw1 : pairOff p a b w ≠ w := by
        rw [← pairOn_of_ne (pairOff p a b) hwx hwa]; exact hw
      have hwb : w ≠ b := by
        rintro rfl
        exact hw1 (pairOff_self_right p)
      have hold : p w ≠ w := by
        rw [← pairOff_of_ne p hwa hwb]; exact hw1
      rw [colOn_of_ne κ m1 hwx hwa] at hκeq
      exact hmiss2 w hold hκeq
  have h3match : MatchTrans G (pairOn (pairOn (pairOff p a b) x a) x' b)
      (colOn (colOn κ x a m1) x' b m2) :=
    matchTrans_pairOn ⟨hinv2, hadj2, hκp2, horb2⟩ hp2x' hp2b hx'b
      hmiss2' hAdj2
  refine ⟨pairOn (pairOn (pairOff p a b) x a) x' b, colOn (colOn κ x a m1) x' b m2,
    h3match, ?_⟩
  have c1 := coveredCard_pairOff (p := p) hpa hba hab
  have c2 := coveredCard_pairOn (p := pairOff p a b) hp1x (pairOff_self_left p hab) hxa
  have c3 := coveredCard_pairOn (p := pairOn (pairOff p a b) x a) hp2x' hp2b hx'b
  omega

theorem exists_matching_covered_ge {V : Type*} [Fintype V] [DecidableEq V] {ℓ : ℕ}
    {G : Fin (ℓ + 1) → SimpleGraph V}
    (hdeg : MinDegHalf (n := 2 * ℓ + 2) G) (hcard : Fintype.card V = 2 * ℓ + 2) :
    ∃ p κ, MatchTrans G p κ ∧ 2 * ℓ ≤ coveredCard p := by
  classical
  set Cand := Finset.univ.filter
    (fun pk : (V → V) × (V → Fin (ℓ + 1)) => MatchTrans G pk.1 pk.2) with hCanddef
  have hCandne : Cand.Nonempty := by
    refine ⟨(id, fun _ => ⟨0, by omega⟩), ?_⟩
    rw [hCanddef]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
    · intro x
      rfl
    · intro x hx
      exact absurd rfl hx
    · intro x hx
      exact absurd rfl hx
    · intro x y hx
      exact absurd rfl hx
  obtain ⟨⟨p, κ⟩, hmem, hmax⟩ := Finset.exists_max_image Cand
    (fun pk => coveredCard pk.1) hCandne
  have hmatch : MatchTrans G p κ := (Finset.mem_filter.mp hmem).2
  obtain ⟨hinv, hadj, hκp, horb⟩ := hmatch
  have hmatch0 : MatchTrans G p κ := ⟨hinv, hadj, hκp, horb⟩
  refine ⟨p, κ, hmatch0, ?_⟩
  by_contra hlt
  have hlt2 : coveredCard p < 2 * ℓ := by omega
  have h2 := coveredCard_eq_two_mul hmatch0
  set Im := Finset.image κ (Finset.univ.filter (fun x => p x ≠ x)) with hImdef
  set lh := Im.card with hlhdef
  have hc_eq : coveredCard p = 2 * lh := h2
  have hlhlt : lh < ℓ := by omega
  have hScard : (Finset.univ.filter (fun x => p x ≠ x)).card = 2 * lh := by
    rw [← coveredCard_eq_filterCard p]
    exact hc_eq
  have hmiss_of : ∀ m : Fin (ℓ + 1), m ∉ Im → ∀ w, p w ≠ w → κ w ≠ m := by
    intro m hm w hw hκw
    apply hm
    rw [hImdef]
    exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩, hκw⟩
  set ComplC := Finset.univ \ Im with hCdef
  have hCcard : ComplC.card = (ℓ + 1) - lh := by
    rw [hCdef, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin, hlhdef]
  have hCge : 2 ≤ ComplC.card := by omega
  obtain ⟨m1, hm1⟩ := Finset.card_pos.mp (show 0 < ComplC.card by omega)
  obtain ⟨m2, hm2mem⟩ := Finset.card_pos.mp
    (show 0 < (ComplC.erase m1).card by
      rw [Finset.card_erase_of_mem hm1]
      omega)
  have hm2 : m2 ∈ ComplC := (Finset.mem_erase.mp hm2mem).2
  have hm12 : m1 ≠ m2 := Ne.symm (Finset.mem_erase.mp hm2mem).1
  have hm1not : m1 ∉ Im := by
    rw [hCdef] at hm1
    exact (Finset.mem_sdiff.mp hm1).2
  have hm2not : m2 ∉ Im := by
    rw [hCdef] at hm2
    exact (Finset.mem_sdiff.mp hm2).2
  set ComplS := Finset.univ \ (Finset.univ.filter (fun x => p x ≠ x)) with hSdef
  have hScard2 : ComplS.card = (2 * ℓ + 2) - 2 * lh := by
    rw [hSdef, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard, hScard]
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < ComplS.card by omega)
  obtain ⟨x', hx'mem⟩ := Finset.card_pos.mp
    (show 0 < (ComplS.erase x).card by
      rw [Finset.card_erase_of_mem hx]
      omega)
  have hx'compl : x' ∈ ComplS := (Finset.mem_erase.mp hx'mem).2
  have hxx' : x ≠ x' := Ne.symm (Finset.mem_erase.mp hx'mem).1
  have hxfix : p x = x := by
    by_contra hne
    rw [hSdef] at hx
    exact (Finset.mem_sdiff.mp hx).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)
  have hx'fix : p x' = x' := by
    by_contra hne
    rw [hSdef] at hx'compl
    exact (Finset.mem_sdiff.mp hx'compl).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x', hne⟩)
  have hNoAdj : ∀ (m : Fin (ℓ + 1)), (∀ w, p w ≠ w → κ w ≠ m) →
      ∀ w w', p w = w → p w' = w' → w ≠ w' → ¬ (G m).Adj w w' := by
    intro m hm w w' hw hw' hne hadj'
    have hmatch' : MatchTrans G (pairOn p w w') (colOn κ w w' m) :=
      matchTrans_pairOn ⟨hinv, hadj, hκp, horb⟩ hw hw' hne hm hadj'
    have hcov' : coveredCard (pairOn p w w') = coveredCard p + 2 :=
      coveredCard_pairOn hw hw' hne
    have hmem' : (pairOn p w w', colOn κ w w' m) ∈ Cand := by
      rw [hCanddef]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmatch'⟩
    have hle := hmax _ hmem'
    simp only at hle
    omega
  set Nx1 := Finset.univ.filter (fun w => (G m1).Adj x w) with hNx1def
  set Nx2 := Finset.univ.filter (fun w => (G m2).Adj x' w) with hNx2def
  have hNx1sub : Nx1 ⊆ Finset.univ.filter (fun x => p x ≠ x) := by
    intro w hw
    have hadj' : (G m1).Adj x w := (Finset.mem_filter.mp hw).2
    have hpcov : p w ≠ w := by
      by_contra hfix
      have hfeq : p w = w := hfix
      exact hNoAdj m1 (hmiss_of m1 hm1not) x w hxfix hfeq hadj'.ne hadj'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hpcov⟩
  have hNx2sub : Nx2 ⊆ Finset.univ.filter (fun x => p x ≠ x) := by
    intro w hw
    have hadj' : (G m2).Adj x' w := (Finset.mem_filter.mp hw).2
    have hpcov : p w ≠ w := by
      by_contra hfix
      have hfeq : p w = w := hfix
      exact hNoAdj m2 (hmiss_of m2 hm2not) x' w hx'fix hfeq hadj'.ne hadj'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hpcov⟩
  have hNx1card : ℓ + 1 ≤ Nx1.card := by
    have h1 : Nx1.card = degOf G m1 x := by
      rw [hNx1def, degOf, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [h1]
    have hd := hdeg m1 x
    omega
  have hNx2card : ℓ + 1 ≤ Nx2.card := by
    have h1 : Nx2.card = degOf G m2 x' := by
      rw [hNx2def, degOf, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [h1]
    have hd := hdeg m2 x'
    omega
  have hsumS : ∑ w ∈ Finset.univ.filter (fun x => p x ≠ x),
        ((if w ∈ Nx1 then 1 else 0) + (if w ∈ Nx2 then 1 else 0)) =
      Nx1.card + Nx2.card := by
    rw [Finset.sum_add_distrib]
    have e1 : (Finset.univ.filter (fun x => p x ≠ x)).filter (· ∈ Nx1) = Nx1 := by
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hNx1sub]
    have e2 : (Finset.univ.filter (fun x => p x ≠ x)).filter (· ∈ Nx2) = Nx2 := by
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hNx2sub]
    rw [← Finset.card_filter, ← Finset.card_filter, e1, e2]
  have hfiber : ∑ w ∈ Finset.univ.filter (fun x => p x ≠ x),
        ((if w ∈ Nx1 then 1 else 0) + (if w ∈ Nx2 then 1 else 0)) =
      ∑ c ∈ Im, ∑ w ∈ (Finset.univ.filter (fun x => p x ≠ x)).filter (fun w => κ w = c),
        ((if w ∈ Nx1 then 1 else 0) + (if w ∈ Nx2 then 1 else 0)) := by
    symm
    apply Finset.sum_fiberwise_of_maps_to
    intro w hw
    rw [hImdef]
    exact Finset.mem_image.mpr ⟨w, hw, rfl⟩
  have hexedge : ∃ c ∈ Im, 2 < ∑ w ∈ (Finset.univ.filter (fun x => p x ≠ x)).filter
      (fun w => κ w = c), ((if w ∈ Nx1 then 1 else 0) + (if w ∈ Nx2 then 1 else 0)) := by
    by_contra hcon
    push_neg at hcon
    have hle : ∑ c ∈ Im, ∑ w ∈ (Finset.univ.filter (fun x => p x ≠ x)).filter
        (fun w => κ w = c), ((if w ∈ Nx1 then 1 else 0) + (if w ∈ Nx2 then 1 else 0)) ≤
        ∑ _c ∈ Im, 2 :=
      Finset.sum_le_sum (fun c hc => hcon c hc)
    rw [Finset.sum_const, smul_eq_mul, ← hlhdef] at hle
    omega
  obtain ⟨c0, hc0Im, hc0w⟩ := hexedge
  obtain ⟨u0, hu0S, hκu0⟩ := Finset.mem_image.mp hc0Im
  have hu0cov : p u0 ≠ u0 := (Finset.mem_filter.mp hu0S).2
  have hfibset : (Finset.univ.filter (fun x => p x ≠ x)).filter (fun w => κ w = c0) =
      {u0, p u0} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hwS, hκw⟩
      have hwcov : p w ≠ w := hwS
      have hκeq : κ w = κ u0 := by rw [hκw, hκu0]
      have hh := horb w u0 hwcov hu0cov hκeq
      rcases hh with hh | hh
      · exact Or.inl hh.symm
      · refine Or.inr ?_
        calc w = p (p w) := (hinv w).symm
          _ = p u0 := by rw [← hh]
    · rintro (rfl | rfl)
      · exact ⟨hu0cov, hκu0⟩
      · have hmem : p u0 ∈ Finset.univ.filter (fun x => p x ≠ x) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hinv]
          exact Ne.symm hu0cov
        exact ⟨by rw [hinv]; exact Ne.symm hu0cov, by rw [hκp u0 hu0cov, hκu0]⟩
  have hmem1 : ∀ w, w ∈ Nx1 ↔ (G m1).Adj x w := by
    intro w
    rw [hNx1def]
    simp
  have hmem2 : ∀ w, w ∈ Nx2 ↔ (G m2).Adj x' w := by
    intro w
    rw [hNx2def]
    simp
  rw [hfibset, Finset.sum_pair (Ne.symm hu0cov)] at hc0w
  simp only [hmem1, hmem2] at hc0w
  have hpat : ((G m1).Adj x u0 ∧ (G m2).Adj x' (p u0)) ∨
      ((G m1).Adj x (p u0) ∧ (G m2).Adj x' u0) := by
    by_cases h1 : (G m1).Adj x u0 <;> by_cases h2 : (G m1).Adj x (p u0) <;>
      by_cases h3 : (G m2).Adj x' u0 <;> by_cases h4 : (G m2).Adj x' (p u0) <;>
      simp only [h1, h2, h3, h4, if_true, if_false, and_true, true_and, false_and,
        and_false, or_true, true_or, false_or, or_false] at hc0w ⊢ <;>
      (first | omega | trivial | tauto)
  rcases hpat with ⟨hadj1, hadj2⟩ | ⟨hadj1, hadj2⟩
  · obtain ⟨p', κ', hmatch', hcov'⟩ := exists_bigger_of_pattern hmatch0
      hxfix hx'fix hxx' (Ne.symm hu0cov) rfl (hmiss_of m1 hm1not)
      (hmiss_of m2 hm2not) hm12 hadj1 hadj2
    have hmem' : (p', κ') ∈ Cand := by
      rw [hCanddef]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmatch'⟩
    have hle := hmax _ hmem'
    simp only at hle
    omega
  · obtain ⟨p', κ', hmatch', hcov'⟩ := exists_bigger_of_pattern hmatch0
      hxfix hx'fix hxx' hu0cov (hinv u0) (hmiss_of m1 hm1not)
      (hmiss_of m2 hm2not) hm12 hadj1 hadj2
    have hmem' : (p', κ') ∈ Cand := by
      rw [hCanddef]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmatch'⟩
    have hle := hmax _ hmem'
    simp only at hle
    omega


theorem exists_claim4_setup {V : Type*} [Fintype V] [DecidableEq V] {ℓ : ℕ}
    {G : Fin (ℓ + 1) → SimpleGraph V} {p : V → V} {κ : V → Fin (ℓ + 1)}
    (h : MatchTrans G p κ) (hdeg : MinDegHalf (n := 2 * ℓ + 2) G)
    (hc : coveredCard p = 2 * ℓ) (hcard : Fintype.card V = 2 * ℓ + 2)
    (hamb : ∀ p' κ', PerfectTrans G p' κ' → False) :
    ∃ x y z z' m k, p x = y ∧ p y = x ∧ p x ≠ x ∧ κ x = k ∧ p z = z ∧ p z' = z' ∧
      z ≠ z' ∧ (∀ t, p t = t → t = z ∨ t = z') ∧
      (∀ w, p w ≠ w → κ w ≠ m) ∧ (G m).Adj y z ∧
      (ℓ : ℤ) - 1 ≤ indegM G p κ x := by
  classical
  have h0 : MatchTrans G p κ := h
  obtain ⟨hinv, hadj, hκp, horb⟩ := h
  obtain ⟨m, hmiss⟩ := exists_missed_color h0 hc
  have hexfix : ∃ z, p z = z := by
    by_contra hcon
    push_neg at hcon
    have hcov1 : coveredCard p = (Finset.univ.filter (fun x => p x ≠ x)).card := by
      rw [coveredCard, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilter : Finset.univ.filter (fun x => p x ≠ x) = Finset.univ :=
      Finset.eq_univ_of_forall (fun t => Finset.mem_filter.mpr ⟨Finset.mem_univ t, hcon t⟩)
    rw [hfilter, Finset.card_univ, hcard] at hcov1
    omega
  obtain ⟨z, hz⟩ := hexfix
  obtain ⟨z', hz'ne, hz', hprop⟩ := exists_compl_pair hcard hc hz
  have hcompl : ∀ t, p t = t → t = z ∨ t = z' :=
    fixed_of_compl_pair hcard hc hz hz' (Ne.symm hz'ne)
  have hScard : (Finset.univ.filter (fun x => p x ≠ x)).card = 2 * ℓ := by
    rw [← coveredCard_eq_filterCard p]
    exact hc
  have hhigh : ℓ + 1 ≤ ((Finset.univ.filter (fun x => p x ≠ x)).filter
      (fun x => (ℓ : ℤ) - 1 ≤ indegM G p κ x)).card :=
    claim6_bound h0 hdeg hc hcard hamb
  have hPsub : Finset.image p ((Finset.univ.filter (fun x => p x ≠ x)).filter
        (fun x => (ℓ : ℤ) - 1 ≤ indegM G p κ x)) ⊆
      Finset.univ.filter (fun x => p x ≠ x) := by
    intro w hw
    obtain ⟨u, hu, huw⟩ := Finset.mem_image.mp hw
    have hu2 : p u ≠ u := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ w, ?_⟩
    rw [← huw, hinv]
    exact Ne.symm hu2
  have hNzcard : ℓ ≤ ((Finset.univ.filter (fun w => (G m).Adj z w)).filter
      (fun w => p w ≠ w)).card := by
    have h1 : (Finset.univ.filter (fun w => (G m).Adj z w)).card = degOf G m z := by
      rw [degOf, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hge : ℓ + 1 ≤ (Finset.univ.filter (fun w => (G m).Adj z w)).card := by
      rw [h1]
      have hd := hdeg m z
      omega
    have hsub : Finset.univ.filter (fun w => (G m).Adj z w) ⊆
        ((Finset.univ.filter (fun w => (G m).Adj z w)).filter (fun w => p w ≠ w)) ∪
        ({z'} : Finset V) := by
      intro w hw
      have hadj' : (G m).Adj z w := (Finset.mem_filter.mp hw).2
      by_cases hpcov : p w ≠ w
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hpcov⟩)
      · have hfeq : p w = w := not_not.mp hpcov
        have hwz : w ≠ z := Ne.symm hadj'.ne
        have hwz' : w = z' := by
          rcases hcompl w hfeq with hh | hh
          · exact absurd hh hwz
          · exact hh
        rw [hwz']
        simp
    have hle := Finset.card_le_card hsub
    have hunion := Finset.card_union_le
      ((Finset.univ.filter (fun w => (G m).Adj z w)).filter (fun w => p w ≠ w))
      ({z'} : Finset V)
    rw [Finset.card_singleton] at hunion
    omega
  have hexw : ∃ w, w ∈ Finset.image p ((Finset.univ.filter (fun x => p x ≠ x)).filter
        (fun x => (ℓ : ℤ) - 1 ≤ indegM G p κ x)) ∧
      w ∈ (Finset.univ.filter (fun w => (G m).Adj z w)).filter (fun w => p w ≠ w) := by
    by_contra hcon
    push_neg at hcon
    have hdisj : Disjoint (Finset.image p ((Finset.univ.filter (fun x => p x ≠ x)).filter
        (fun x => (ℓ : ℤ) - 1 ≤ indegM G p κ x)))
        ((Finset.univ.filter (fun w => (G m).Adj z w)).filter (fun w => p w ≠ w)) :=
      Finset.disjoint_left.mpr (fun a ha1 ha2 => hcon a ha1 ha2)
    have hunion : Finset.image p ((Finset.univ.filter (fun x => p x ≠ x)).filter
        (fun x => (ℓ : ℤ) - 1 ≤ indegM G p κ x)) ∪
        ((Finset.univ.filter (fun w => (G m).Adj z w)).filter (fun w => p w ≠ w)) ⊆
        Finset.univ.filter (fun x => p x ≠ x) :=
      Finset.union_subset hPsub (fun w hw => Finset.mem_filter.mpr
        ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2⟩)
    have hcardle := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisj, hScard] at hcardle
    have hPcard : ℓ + 1 ≤ (Finset.image p ((Finset.univ.filter (fun x => p x ≠ x)).filter
        (fun x => (ℓ : ℤ) - 1 ≤ indegM G p κ x))).card := by
      rw [Finset.card_image_of_injective _ (Function.Involutive.injective hinv)]
      exact hhigh
    omega
  obtain ⟨w, hwP, hwNz⟩ := hexw
  obtain ⟨x, hxhigh, hpx⟩ := Finset.mem_image.mp hwP
  have hx2 := (Finset.mem_filter.mp hxhigh).2
  have hxcover : p x ≠ x := (Finset.mem_filter.mp (Finset.mem_filter.mp hxhigh).1).2
  have hadjzw : (G m).Adj z w := (Finset.mem_filter.mp (Finset.mem_filter.mp hwNz).1).2
  exact ⟨x, w, z, z', m, κ x, hpx, by rw [← hpx]; exact hinv x, hxcover, rfl,
    hz, hz', Ne.symm hz'ne, hcompl, hmiss, hadjzw.symm, hx2⟩

theorem theorem2_bound {V : Type*} [Fintype V] [DecidableEq V] {ℓ : ℕ}
    {G : Fin (ℓ + 1) → SimpleGraph V}
    (hdeg : MinDegHalf (n := 2 * ℓ + 2) G) (hcard : Fintype.card V = 2 * ℓ + 2) :
    ∃ p κ, PerfectTrans G p κ := by
  classical
  by_contra hcon
  have hamb : ∀ p' κ', PerfectTrans G p' κ' → False :=
    fun p' κ' hp' => hcon ⟨p', κ', hp'⟩
  obtain ⟨p, κ, h0, hcovge⟩ := exists_matching_covered_ge hdeg hcard
  obtain ⟨hinv, hadj, hκp, horb⟩ := h0
  have hmatch0 : MatchTrans G p κ := ⟨hinv, hadj, hκp, horb⟩
  by_cases hall : ∀ t, p t ≠ t
  · exact hamb p κ ⟨hmatch0, hall⟩
  push_neg at hall
  obtain ⟨t0, ht0⟩ := hall
  have ht0eq : p t0 = t0 := ht0
  have hltcard : coveredCard p < 2 * ℓ + 2 := by
    have h1 : coveredCard p = (Finset.univ.filter (fun x => p x ≠ x)).card := by
      rw [coveredCard, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [h1]
    have hss : Finset.univ.filter (fun x => p x ≠ x) ⊂ Finset.univ :=
      ⟨Finset.subset_univ _, fun hsub => by
        have ht0S : t0 ∈ Finset.univ.filter (fun x => p x ≠ x) :=
          hsub (Finset.mem_univ t0)
        exact (Finset.mem_filter.mp ht0S).2 ht0eq⟩
    have hlt := Finset.card_lt_card hss
    rwa [Finset.card_univ, hcard] at hlt
  have hc : coveredCard p = 2 * ℓ := by
    have h2 := coveredCard_eq_two_mul hmatch0
    omega
  obtain ⟨x, y, z, z', m, k, hxy, hyx, hx, hκx, hz, hz', hzz', hcompl, hmiss,
    hmAdj, hindeg_x⟩ := exists_claim4_setup hmatch0 hdeg hc hcard hamb
  have hne_xy : x ≠ y := fun hh => hx (hxy.trans hh.symm)
  have hycover : p y ≠ y := by
    rw [hyx]
    exact hne_xy
  have hκy : κ y = k := by
    have hh := hκp y hycover
    rw [hyx, hκx] at hh
    exact hh.symm
  have hkm : k ≠ m := by
    rw [← hκx]
    exact hmiss x hx
  have hxz : x ≠ z := by
    intro hh
    subst hh
    exact hx hz
  have hxz' : x ≠ z' := by
    intro hh
    subst hh
    exact hx hz'
  have hyz : y ≠ z := by
    intro hh
    subst hh
    exact hycover hz
  have hyz' : y ≠ z' := by
    intro hh
    subst hh
    exact hycover hz'
  by_cases hℓ : ℓ = 0
  · subst hℓ
    exfalso
    have h3 : ({x, z, z'} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hxz, hxz']),
        Finset.card_insert_of_notMem (by simp [hzz']), Finset.card_singleton]
    have hle := Finset.card_le_card (Finset.subset_univ ({x, z, z'} : Finset V))
    rw [h3, Finset.card_univ, hcard] at hle
    omega
  have hℓ1 : 1 ≤ ℓ := by omega
  have hxadj : (G (κ x)).Adj x y := by
    rw [← hxy]
    exact hadj x hx
  have hmatch' : MatchTrans G (pairOn (pairOff p x y) y z) (colOn κ y z m) :=
    matchTrans_replace hmatch0 hxy hyx hz hxadj hmAdj (Or.inr hmiss)
  obtain ⟨hinv', hadj', hκp', horb'⟩ := hmatch'
  have hmatch'0 : MatchTrans G (pairOn (pairOff p x y) y z) (colOn κ y z m) :=
    ⟨hinv', hadj', hκp', horb'⟩
  have hc' : coveredCard (pairOn (pairOff p x y) y z) = 2 * ℓ := by
    rw [coveredCard_replace hxy hyx hz hne_xy hyz (Ne.symm hxz) (Ne.symm hyz)]
    exact hc
  obtain ⟨hclaim7a, hclaim7b⟩ := claim7_bound hmatch0 hdeg hc hcard hamb
    hx hxy hyx hz hz' hzz' hmiss hκx hmAdj hindeg_x
  have hp'x : pairOn (pairOff p x y) y z x = x := by
    rw [pairOn_of_ne _ hne_xy hxz, pairOff_self_left p hne_xy]
  have hp'z : pairOn (pairOff p x y) y z z = y := pairOn_self_right _
  have hp'z' : pairOn (pairOff p x y) y z z' = z' := by
    rw [pairOn_of_ne _ (Ne.symm hyz') (Ne.symm hzz'),
      pairOff_of_ne p (Ne.symm hxz') (Ne.symm hyz')]
    exact hz'
  have hSeq : Finset.univ.filter (fun t => t ≠ x ∧ t ≠ z ∧ t ≠ z') =
      Finset.univ \ ({x, z, z'} : Finset V) := by
    ext t
    simp [Finset.mem_sdiff]
  have hScard : (Finset.univ.filter (fun t => t ≠ x ∧ t ≠ z ∧ t ≠ z')).card =
      2 * ℓ - 1 := by
    have h3 : ({x, z, z'} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hxz, hxz']),
        Finset.card_insert_of_notMem (by simp [hzz']), Finset.card_singleton]
    rw [hSeq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard, h3]
    omega
  have hBcard : ℓ + 1 ≤ ((Finset.univ.filter (fun w => (G k).Adj z' w)).filter
      (fun w => w ≠ x ∧ w ≠ y ∧ w ≠ z')).card := by
    have hT : Nat.card {w // (G k).Adj z' w ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z'} =
        ((Finset.univ.filter (fun w => (G k).Adj z' w)).filter
          (fun w => w ≠ x ∧ w ≠ y ∧ w ≠ z')).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_filter]
    rwa [hT] at hclaim7b
  have hAcard : ℓ + 1 ≤ (Finset.image (pairOn (pairOff p x y) y z)
      ((Finset.univ.filter (fun w => (G k).Adj z' w)).filter
        (fun w => w ≠ x ∧ w ≠ y ∧ w ≠ z'))).card := by
    rw [Finset.card_image_of_injective _ (Function.Involutive.injective hinv')]
    exact hBcard
  have hAsub : Finset.image (pairOn (pairOff p x y) y z)
        ((Finset.univ.filter (fun w => (G k).Adj z' w)).filter
          (fun w => w ≠ x ∧ w ≠ y ∧ w ≠ z')) ⊆
      Finset.univ.filter (fun t => t ≠ x ∧ t ≠ z ∧ t ≠ z') := by
    intro w hw
    obtain ⟨t, htB, hp't⟩ := Finset.mem_image.mp hw
    have ht2 := (Finset.mem_filter.mp htB).2
    have hwx : w ≠ x := by
      intro hh
      apply ht2.1
      calc t = pairOn (pairOff p x y) y z (pairOn (pairOff p x y) y z t) :=
            (hinv' t).symm
        _ = pairOn (pairOff p x y) y z x := by rw [hp't, ← hh]
        _ = x := hp'x
    have hwz : w ≠ z := by
      intro hh
      apply ht2.2.1
      calc t = pairOn (pairOff p x y) y z (pairOn (pairOff p x y) y z t) :=
            (hinv' t).symm
        _ = pairOn (pairOff p x y) y z z := by rw [hp't, ← hh]
        _ = y := hp'z
    have hwz' : w ≠ z' := by
      intro hh
      apply ht2.2.2
      calc t = pairOn (pairOff p x y) y z (pairOn (pairOff p x y) y z t) :=
            (hinv' t).symm
        _ = pairOn (pairOff p x y) y z z' := by rw [hp't, ← hh]
        _ = z' := hp'z'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwx, hwz, hwz'⟩
  have hTcardZ : (ℓ : ℤ) - 1 ≤ (((Finset.univ.filter (fun u =>
      pairOn (pairOff p x y) y z u ≠ u ∧ x ≠ pairOn (pairOff p x y) y z u ∧
      (G (colOn κ y z m u)).Adj u x)).filter
      (fun t => t ≠ x ∧ t ≠ z ∧ t ≠ z')).card : ℤ) := by
    have hT : Nat.card {u // pairOn (pairOff p x y) y z u ≠ u ∧
        x ≠ pairOn (pairOff p x y) y z u ∧ (G (colOn κ y z m u)).Adj u x ∧
        u ≠ x ∧ u ≠ z ∧ u ≠ z'} =
        ((Finset.univ.filter (fun u =>
          pairOn (pairOff p x y) y z u ≠ u ∧ x ≠ pairOn (pairOff p x y) y z u ∧
          (G (colOn κ y z m u)).Adj u x)).filter
          (fun t => t ≠ x ∧ t ≠ z ∧ t ≠ z')).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_filter]
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rwa [hT] at hclaim7a
  have hexu : ∃ u, u ∈ Finset.image (pairOn (pairOff p x y) y z)
        ((Finset.univ.filter (fun w => (G k).Adj z' w)).filter
          (fun w => w ≠ x ∧ w ≠ y ∧ w ≠ z')) ∧
      u ∈ (Finset.univ.filter (fun u =>
        pairOn (pairOff p x y) y z u ≠ u ∧ x ≠ pairOn (pairOff p x y) y z u ∧
        (G (colOn κ y z m u)).Adj u x)).filter
        (fun t => t ≠ x ∧ t ≠ z ∧ t ≠ z') := by
    by_contra hcon
    push_neg at hcon
    have hdisj : Disjoint (Finset.image (pairOn (pairOff p x y) y z)
        ((Finset.univ.filter (fun w => (G k).Adj z' w)).filter
          (fun w => w ≠ x ∧ w ≠ y ∧ w ≠ z')))
        ((Finset.univ.filter (fun u =>
          pairOn (pairOff p x y) y z u ≠ u ∧ x ≠ pairOn (pairOff p x y) y z u ∧
          (G (colOn κ y z m u)).Adj u x)).filter
          (fun t => t ≠ x ∧ t ≠ z ∧ t ≠ z')) :=
      Finset.disjoint_left.mpr (fun a ha1 ha2 => hcon a ha1 ha2)
    have hunion : Finset.image (pairOn (pairOff p x y) y z)
          ((Finset.univ.filter (fun w => (G k).Adj z' w)).filter
            (fun w => w ≠ x ∧ w ≠ y ∧ w ≠ z')) ∪
        ((Finset.univ.filter (fun u =>
          pairOn (pairOff p x y) y z u ≠ u ∧ x ≠ pairOn (pairOff p x y) y z u ∧
          (G (colOn κ y z m u)).Adj u x)).filter
          (fun t => t ≠ x ∧ t ≠ z ∧ t ≠ z')) ⊆
        Finset.univ.filter (fun t => t ≠ x ∧ t ≠ z ∧ t ≠ z') :=
      Finset.union_subset hAsub (fun w hw => Finset.mem_filter.mpr
        ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2⟩)
    have hcardle := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisj, hScard] at hcardle
    have hcardleZ : ((Finset.image (pairOn (pairOff p x y) y z)
        ((Finset.univ.filter (fun w => (G k).Adj z' w)).filter
          (fun w => w ≠ x ∧ w ≠ y ∧ w ≠ z'))).card : ℤ) +
        (((Finset.univ.filter (fun u =>
          pairOn (pairOff p x y) y z u ≠ u ∧ x ≠ pairOn (pairOff p x y) y z u ∧
          (G (colOn κ y z m u)).Adj u x)).filter
          (fun t => t ≠ x ∧ t ≠ z ∧ t ≠ z')).card : ℤ) ≤ 2 * ℓ - 1 := by
      have hh1 : ((Finset.image (pairOn (pairOff p x y) y z)
          ((Finset.univ.filter (fun w => (G k).Adj z' w)).filter
            (fun w => w ≠ x ∧ w ≠ y ∧ w ≠ z'))).card : ℤ) +
          (((Finset.univ.filter (fun u =>
            pairOn (pairOff p x y) y z u ≠ u ∧ x ≠ pairOn (pairOff p x y) y z u ∧
            (G (colOn κ y z m u)).Adj u x)).filter
            (fun t => t ≠ x ∧ t ≠ z ∧ t ≠ z')).card : ℤ) ≤
          ((2 * ℓ - 1 : ℕ) : ℤ) := by
        exact_mod_cast hcardle
      have hh2 : ((2 * ℓ - 1 : ℕ) : ℤ) = 2 * ℓ - 1 := by
        omega
      rwa [hh2] at hh1
    have hAcardZ : ((Finset.image (pairOn (pairOff p x y) y z)
        ((Finset.univ.filter (fun w => (G k).Adj z' w)).filter
          (fun w => w ≠ x ∧ w ≠ y ∧ w ≠ z'))).card : ℤ) ≥ ℓ + 1 := by
      exact_mod_cast hAcard
    omega
  obtain ⟨u, huA, huT⟩ := hexu
  have hu2 := (Finset.mem_filter.mp huT).2
  have huSrc := (Finset.mem_filter.mp (Finset.mem_filter.mp huT).1).2
  obtain ⟨t, htB, hp't⟩ := Finset.mem_image.mp huA
  have htAdj : (G k).Adj z' t := (Finset.mem_filter.mp (Finset.mem_filter.mp htB).1).2
  have hpu : pairOn (pairOff p x y) y z u = t := by
    rw [← hp't]
    exact hinv' t
  have hmiss' : ∀ w, pairOn (pairOff p x y) y z w ≠ w →
      colOn κ y z m w ≠ k := by
    intro w hw hκeq
    by_cases hwy : w = y
    · rw [hwy] at hκeq
      rw [colOn_self_left κ m hyz] at hκeq
      exact hkm hκeq.symm
    by_cases hwz : w = z
    · rw [hwz] at hκeq
      rw [colOn_self_right κ m] at hκeq
      exact hkm hκeq.symm
    · have hwx : w ≠ x := by
        intro hh
        subst hh
        exact hw hp'x
      have hpw : pairOn (pairOff p x y) y z w = p w := by
        rw [pairOn_of_ne _ hwy hwz, pairOff_of_ne p hwx hwy]
      have hold : p w ≠ w := by
        rw [← hpw]; exact hw
      rw [colOn_of_ne κ m hwy hwz] at hκeq
      have hh := horb w x hold hx (by rw [hκeq, hκx])
      rcases hh with hh | hh
      · exact hwx hh.symm
      · have hwy2 : w = p x := by
          calc w = p (p w) := (hinv w).symm
            _ = p x := by rw [← hh]
        rw [hxy] at hwy2
        exact hwy hwy2
  have hAdj2 : (G k).Adj z' (pairOn (pairOff p x y) y z u) := by
    rw [hpu]
    exact htAdj
  obtain ⟨p'', κ'', hperf⟩ := perfect_of_replace_add hmatch'0 hc' hcard
    hmiss' huSrc.1 hp'x hp'z' hxz' huSrc.2.2 hAdj2
  exact hamb p'' κ'' hperf


theorem fin_add_one_injective {ℓ : ℕ} [NeZero ℓ] : Function.Injective (fun i : Fin ℓ => i + 1) := by
  intro a b hab
  have h2 : (finRotate ℓ) a = (finRotate ℓ) b := by
    rwa [finRotate_apply, finRotate_apply]
  exact (finRotate ℓ).injective h2

theorem card_filter_cycle_succ {V : Type*} [Fintype V] [DecidableEq V] {ℓ : ℕ} [NeZero ℓ]
    {x : Fin ℓ → V} (hxInj : Function.Injective x) (R : V → Prop) [DecidablePred R] :
    (Finset.univ.filter (fun i => R (x (i + 1)))).card =
      ((Finset.image x Finset.univ).filter R).card := by
  apply Finset.card_bij (fun i : Fin ℓ => fun _ => x (i + 1))
  · intro i hi
    have hmem : x (i + 1) ∈ Finset.image x Finset.univ :=
      Finset.mem_image.mpr ⟨i + 1, Finset.mem_univ (i + 1), rfl⟩
    exact Finset.mem_filter.mpr ⟨hmem, (Finset.mem_filter.mp hi).2⟩
  · intro a₁ _ a₂ _ hab
    exact (hxInj.comp fin_add_one_injective) hab
  · intro w hw
    have hw2 := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
    obtain ⟨j, -, hxj⟩ := Finset.mem_image.mp hw2.1
    refine ⟨(finRotate ℓ).symm j, ?_, ?_⟩
    · have h1 : (finRotate ℓ) ((finRotate ℓ).symm j) = j :=
        Equiv.apply_symm_apply _ _
      rw [finRotate_apply] at h1
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [h1, hxj]
      exact hw2.2
    · have h1 : (finRotate ℓ) ((finRotate ℓ).symm j) = j :=
        Equiv.apply_symm_apply _ _
      rw [finRotate_apply] at h1
      show x ((finRotate ℓ).symm j + 1) = w
      rw [h1]
      exact hxj

theorem arcCardC_ge {V : Type*} [Fintype V] [DecidableEq V] {ℓ s n : ℕ} [NeZero ℓ]
    {G : Fin s → SimpleGraph V} {x : Fin ℓ → V} {σ : Fin ℓ → Fin s}
    (hC : CycleTrans G x σ) (hdeg : MinDegHalf (n := n) G) :
    (ℓ : ℤ) * (n - 2) ≤ 2 * (arcCardC G x σ : ℤ) := by
  classical
  obtain ⟨hxInj, hσInj, hadjC⟩ := hC
  have e : ({q : Fin ℓ × V // q.2 ≠ x (q.1 + 1) ∧ (G (σ q.1)).Adj (x q.1) q.2} ≃
      Σ i : Fin ℓ, {z : V // z ≠ x (i + 1) ∧ (G (σ i)).Adj (x i) z}) :=
    { toFun := fun q => ⟨q.1.1, ⟨q.1.2, q.2⟩⟩,
      invFun := fun t => ⟨(t.1, t.2.1), t.2.2⟩,
      left_inv := fun q => by obtain ⟨⟨a, b⟩, h⟩ := q; rfl,
      right_inv := fun t => by obtain ⟨i, ⟨z, h⟩⟩ := t; rfl }
  have hsum : (arcCardC G x σ : ℤ) =
      ∑ i, (Nat.card {z : V // z ≠ x (i + 1) ∧ (G (σ i)).Adj (x i) z} : ℤ) := by
    calc (arcCardC G x σ : ℤ)
        = ((Fintype.card (Σ i : Fin ℓ, {z : V // z ≠ x (i + 1) ∧
            (G (σ i)).Adj (x i) z}) : ℕ) : ℤ) := by
          rw [arcCardC, Nat.card_eq_fintype_card]
          congr 1
          exact Fintype.card_congr e
      _ = ∑ i, (Nat.card {z : V // z ≠ x (i + 1) ∧ (G (σ i)).Adj (x i) z} : ℤ) := by
          rw [Fintype.card_sigma]
          push_cast
          apply Finset.sum_congr rfl
          intro i _
          rw [Nat.card_eq_fintype_card]
  have hfiber : ∀ i, (n : ℤ) - 2 ≤
      2 * (Nat.card {z : V // z ≠ x (i + 1) ∧ (G (σ i)).Adj (x i) z} : ℤ) := by
    intro i
    have h1 : Nat.card {z : V // z ≠ x (i + 1) ∧ (G (σ i)).Adj (x i) z} =
        (Finset.univ.filter (fun z => z ≠ x (i + 1) ∧ (G (σ i)).Adj (x i) z)).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h2 : degOf G (σ i) (x i) =
        (Finset.univ.filter (fun z => (G (σ i)).Adj (x i) z)).card := by
      rw [degOf, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hset : Finset.univ.filter (fun z => z ≠ x (i + 1) ∧ (G (σ i)).Adj (x i) z) =
        (Finset.univ.filter (fun z => (G (σ i)).Adj (x i) z)).erase (x (i + 1)) := by
      ext z
      simp [Finset.mem_erase, and_comm, and_left_comm]
    have hmem : x (i + 1) ∈ Finset.univ.filter (fun z => (G (σ i)).Adj (x i) z) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadjC i⟩
    have hpos : 0 < (Finset.univ.filter (fun z => (G (σ i)).Adj (x i) z)).card :=
      Finset.card_pos.mpr ⟨x (i + 1), hmem⟩
    have hd := hdeg (σ i) (x i)
    rw [h1, hset, Finset.card_erase_of_mem hmem, ← h2]
    have hdZ : (n : ℤ) ≤ 2 * (degOf G (σ i) (x i) : ℤ) := by exact_mod_cast hd
    omega
  have hle := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hfiber i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  rw [hsum, Finset.mul_sum]
  exact hle

theorem cycle_indeg_pigeonhole {V : Type*} [Fintype V] [DecidableEq V] {ℓ s : ℕ} [NeZero ℓ]
    {G : Fin s → SimpleGraph V} {x : Fin ℓ → V} {σ : Fin ℓ → Fin s}
    (hC : CycleTrans G x σ) (hdeg : MinDegHalf (n := ℓ + 1) G)
    (hcard : Fintype.card V = ℓ + 1)
    {m : Fin s} (hmiss : ∀ i, σ i ≠ m) {y : V} (hy : y ∉ Set.range x)
    (hindeg : ((ℓ + 1 : ℕ) : ℤ) - 2 < 2 * (indegC G x σ y : ℤ)) :
    ∃ i, (y ≠ x (i + 1) ∧ (G (σ i)).Adj (x i) y) ∧ (G m).Adj (x (i + 1)) y := by
  classical
  obtain ⟨hxInj, hσInj, hadjC⟩ := hC
  have hI : indegC G x σ y =
      (Finset.univ.filter (fun i => y ≠ x (i + 1) ∧ (G (σ i)).Adj (x i) y)).card := by
    rw [indegC, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcompl : Finset.univ \ (Finset.image x Finset.univ) = {y} := by
    have himgcard : (Finset.image x Finset.univ).card = ℓ := by
      rw [Finset.card_image_of_injective _ hxInj, Finset.card_univ, Fintype.card_fin]
    have hccard : (Finset.univ \ (Finset.image x Finset.univ)).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard, himgcard]
      omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hccard
    have hymem : y ∈ Finset.univ \ (Finset.image x Finset.univ) := by
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ y, fun hmem => ?_⟩
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
      exact hy ⟨i, hi⟩
    rw [ha] at hymem
    have hya : y = a := Finset.mem_singleton.mp hymem
    rw [← hya] at ha
    exact ha
  have hI' : (Finset.univ.filter (fun i => (G m).Adj (x (i + 1)) y)).card =
      degOf G m y := by
    rw [card_filter_cycle_succ hxInj (fun w => (G m).Adj w y)]
    have hTeq : (Finset.image x Finset.univ).filter (fun w => (G m).Adj w y) =
        Finset.univ.filter (fun w => (G m).Adj y w) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨-, hadj'⟩
        exact hadj'.symm
      · intro hadj'
        refine ⟨?_, hadj'.symm⟩
        by_contra hnot
        push_neg at hnot
        have hwmem : w ∈ Finset.univ \ (Finset.image x Finset.univ) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by
            intro hmem
            obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
            exact hnot i hi⟩
        rw [hcompl] at hwmem
        exact hadj'.ne (Finset.mem_singleton.mp hwmem).symm
    rw [hTeq, degOf, Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_contra hcon
  push_neg at hcon
  have hdisj : Disjoint (Finset.univ.filter (fun i => y ≠ x (i + 1) ∧
        (G (σ i)).Adj (x i) y))
      (Finset.univ.filter (fun i => (G m).Adj (x (i + 1)) y)) :=
    Finset.disjoint_left.mpr (fun a ha1 ha2 => hcon a (Finset.mem_filter.mp ha1).2
      (Finset.mem_filter.mp ha2).2)
  have hcardle := Finset.card_le_card (Finset.subset_univ
    ((Finset.univ.filter (fun i => y ≠ x (i + 1) ∧ (G (σ i)).Adj (x i) y)) ∪
      (Finset.univ.filter (fun i => (G m).Adj (x (i + 1)) y))))
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hcardle
  have hd := hdeg m y
  omega

theorem cycle_exists_common {V : Type*} [Fintype V] [DecidableEq V] {ℓ s n : ℕ} [NeZero ℓ]
    {G : Fin s → SimpleGraph V} {x : Fin ℓ → V} {σ : Fin ℓ → Fin s}
    (hC : CycleTrans G x σ) (hdeg : MinDegHalf (n := n) G)
    {a b : Fin s} (v : V) (hsuba : ∀ w, (G a).Adj v w → w ∈ Set.range x)
    (hsubb : ∀ w, (G b).Adj v w → w ∈ Set.range x) (hℓ : ℓ < n) :
    ∃ j, (G a).Adj v (x (j + 1)) ∧ (G b).Adj v (x j) := by
  classical
  obtain ⟨hxInj, hσInj, hadjC⟩ := hC
  have hcard1 : (Finset.univ.filter (fun j => (G a).Adj v (x (j + 1)))).card =
      degOf G a v := by
    rw [card_filter_cycle_succ hxInj (fun w => (G a).Adj v w)]
    have hTeq : (Finset.image x Finset.univ).filter (fun w => (G a).Adj v w) =
        Finset.univ.filter (fun w => (G a).Adj v w) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨-, hadj'⟩
        exact hadj'
      · intro hadj'
        obtain ⟨j, hj⟩ := hsuba w hadj'
        exact ⟨⟨j, hj⟩, hadj'⟩
    rw [hTeq, degOf, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcard2 : (Finset.univ.filter (fun j => (G b).Adj v (x j))).card =
      degOf G b v := by
    have hbij : (Finset.univ.filter (fun j => (G b).Adj v (x j))).card =
        ((Finset.image x Finset.univ).filter (fun w => (G b).Adj v w)).card := by
      apply Finset.card_bij (fun j : Fin ℓ => fun _ => x j)
      · intro j hj
        have hmem : x j ∈ Finset.image x Finset.univ :=
          Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
        exact Finset.mem_filter.mpr ⟨hmem, (Finset.mem_filter.mp hj).2⟩
      · intro a₁ _ a₂ _ hab
        exact hxInj hab
      · intro w hw
        have hw2 := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
        obtain ⟨j, -, hxj⟩ := Finset.mem_image.mp hw2.1
        refine ⟨j, Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, by rw [hxj]; exact hw2.2⟩), hxj⟩
    rw [hbij]
    have hTeq : (Finset.image x Finset.univ).filter (fun w => (G b).Adj v w) =
        Finset.univ.filter (fun w => (G b).Adj v w) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨-, hadj'⟩
        exact hadj'
      · intro hadj'
        obtain ⟨j, hj⟩ := hsubb w hadj'
        exact ⟨⟨j, hj⟩, hadj'⟩
    rw [hTeq, degOf, Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_contra hcon
  push_neg at hcon
  have hdisj : Disjoint (Finset.univ.filter (fun j => (G a).Adj v (x (j + 1))))
      (Finset.univ.filter (fun j => (G b).Adj v (x j))) :=
    Finset.disjoint_left.mpr (fun a1 ha1 ha2 => hcon a1 (Finset.mem_filter.mp ha1).2
      (Finset.mem_filter.mp ha2).2)
  have hcardle := Finset.card_le_card (Finset.subset_univ
    ((Finset.univ.filter (fun j => (G a).Adj v (x (j + 1)))) ∪
      (Finset.univ.filter (fun j => (G b).Adj v (x j)))))
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hcardle
  have hda := hdeg a v
  have hdb := hdeg b v
  omega

theorem arith_step2 {n A Am dy : ℤ} (hA : (n - 1) * (n - 2) ≤ 2 * A)
    (hdy : 2 * dy ≤ n - 2) (hAm : Am = A - dy) : (n - 1) * (n - 3) < 2 * Am := by
  rw [hAm]
  nlinarith

theorem arith_Jbound {n j Am : ℤ} (hn : 1 ≤ n) (hj : j ≤ n - 1)
    (hsum : ⌊(n : ℝ) / 2 - 1⌋ * j + ⌊(n : ℝ) / 2 - 2⌋ * ((n - 1) - j) ≥ Am)
    (h2 : (n - 1) * (n - 3) < 2 * Am) : n - 1 < 2 * j := by
  have hf1 : ⌊(n : ℝ) / 2 - 1⌋ = ⌊(n : ℝ) / 2⌋ - 1 := by
    rw [show ((n : ℝ) / 2 - 1) = (n : ℝ) / 2 - 1 from rfl, Int.floor_sub_one]
  have hf2 : ⌊(n : ℝ) / 2 - 2⌋ = ⌊(n : ℝ) / 2⌋ - 2 := by
    have hcast : ((n : ℝ) / 2 - 2) = (n : ℝ) / 2 - (((2 : ℤ)) : ℝ) := by norm_num
    rw [hcast, Int.floor_sub_intCast]
  rw [hf1, hf2] at hsum
  have hexp : (⌊(n : ℝ) / 2⌋ - 1) * j + (⌊(n : ℝ) / 2⌋ - 2) * ((n - 1) - j) =
      (⌊(n : ℝ) / 2⌋ - 2) * (n - 1) + j := by ring
  rw [hexp] at hsum
  have hfZ : 2 * ⌊(n : ℝ) / 2⌋ ≤ n := by
    have hfR : (⌊(n : ℝ) / 2⌋ : ℝ) ≤ (n : ℝ) / 2 := Int.floor_le _
    have h2 : (2 : ℝ) * (⌊(n : ℝ) / 2⌋ : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast h2
  have hmul : (n - 1) * 1 ≤ (n - 1) * (n + 1 - 2 * ⌊(n : ℝ) / 2⌋) :=
    mul_le_mul_of_nonneg_left (by omega) (by omega)
  nlinarith


/-- Theorem 1: a rainbow Hamiltonian cycle transversal under the Dirac
minimum degree condition. -/
def claim_1 : Prop :=
  ∀ (n : ℕ) [NeZero n] (V : Type*) [Fintype V] [DecidableEq V],
    Fintype.card V = n → ∀ (G : Fin n → SimpleGraph V), 3 ≤ n →
    MinDegHalf (n := n) G →
    ∃ x : Fin n → V, ∃ σ : Fin n → Fin n,
      CycleTrans G x σ ∧ Function.Bijective x ∧ Function.Bijective σ

/-- Theorem 2: a rainbow perfect matching transversal. -/
def claim_2 : Prop :=
  ∀ (ℓ : ℕ) (V : Type*) [Fintype V] [DecidableEq V],
    Fintype.card V = 2 * ℓ + 2 → ∀ (G : Fin (ℓ + 1) → SimpleGraph V),
    MinDegHalf (n := 2 * ℓ + 2) G → ∃ p κ, PerfectTrans G p κ

theorem prove_claim_2 : claim_2 :=
  fun ℓ V _ _ hcard G hdeg => theorem2_bound hdeg hcard

/-- Claim 1 in the proof of Theorem 1, in the range and under the
contradiction assumption used in the proof: there is no Hamiltonian
G-transversal. -/
def claim_3 : Prop :=
  ∀ (ℓ : ℕ) [NeZero ℓ] (V : Type*) [Fintype V] [DecidableEq V],
    Fintype.card V = ℓ + 1 → ∀ (G : Fin (ℓ + 1) → SimpleGraph V), 4 ≤ ℓ →
    MinDegHalf (n := ℓ + 1) G →
    (∀ (x : Fin (ℓ + 1) → V) (σ : Fin (ℓ + 1) → Fin (ℓ + 1)),
      CycleTrans G x σ ∧ Function.Bijective x ∧ Function.Bijective σ → False) →
    ∃ x : Fin ℓ → V, ∃ σ : Fin ℓ → Fin (ℓ + 1), CycleTrans G x σ

/-- Claim 1 in the proof of Theorem 2, with its ambient hypotheses. -/
def claim_4 : Prop :=
  ∀ (ℓ : ℕ) (V : Type*) [Fintype V] [DecidableEq V],
    Fintype.card V = 2 * ℓ + 2 → ∀ (G : Fin (ℓ + 1) → SimpleGraph V),
    MinDegHalf (n := 2 * ℓ + 2) G →
    (∀ p' κ', PerfectTrans G p' κ' → False) →
    ∀ (p : V → V) (κ : V → Fin (ℓ + 1)),
    MatchTrans G p κ → coveredCard p = 2 * ℓ →
    ∀ x, p x = x → (indegM G p κ x : ℤ) ≤ ℓ - 1

theorem prove_claim_4 : claim_4 :=
  fun ℓ V _ _ hcard G hdeg hamb p κ hm hc x hx =>
    claim4_bound hm hdeg hc hcard hamb hx

/-- Claim 2 in the proof of Theorem 2, with its ambient hypotheses. -/
def claim_5 : Prop :=
  ∀ (ℓ : ℕ) (V : Type*) [Fintype V] [DecidableEq V],
    Fintype.card V = 2 * ℓ + 2 → ∀ (G : Fin (ℓ + 1) → SimpleGraph V),
    MinDegHalf (n := 2 * ℓ + 2) G →
    (∀ p' κ', PerfectTrans G p' κ' → False) →
    ∀ (p : V → V) (κ : V → Fin (ℓ + 1)),
    MatchTrans G p κ → coveredCard p = 2 * ℓ →
    ∀ x, (indegM G p κ x : ℤ) ≤ ℓ

theorem prove_claim_5 : claim_5 :=
  fun ℓ V _ _ hcard G hdeg hamb p κ hm hc x =>
    claim5_bound hm hdeg hc hcard hamb x

/-- Claim 3 in the proof of Theorem 2, with its ambient hypotheses. -/
def claim_6 : Prop :=
  ∀ (ℓ : ℕ) (V : Type*) [Fintype V] [DecidableEq V],
    Fintype.card V = 2 * ℓ + 2 → ∀ (G : Fin (ℓ + 1) → SimpleGraph V),
    MinDegHalf (n := 2 * ℓ + 2) G →
    (∀ p' κ', PerfectTrans G p' κ' → False) →
    ∀ (p : V → V) (κ : V → Fin (ℓ + 1)),
    MatchTrans G p κ → coveredCard p = 2 * ℓ →
    ℓ + 1 ≤ ((Finset.univ.filter (fun x => p x ≠ x)).filter
      (fun x => (ℓ : ℤ) - 1 ≤ indegM G p κ x)).card

theorem prove_claim_6 : claim_6 :=
  fun ℓ V _ _ hcard G hdeg hamb p κ hm hc =>
    claim6_bound hm hdeg hc hcard hamb

/-- Claim 4 in the proof of Theorem 2, with its ambient hypotheses. -/
def claim_7 : Prop :=
  ∀ (ℓ : ℕ) (V : Type*) [Fintype V] [DecidableEq V],
    Fintype.card V = 2 * ℓ + 2 → ∀ (G : Fin (ℓ + 1) → SimpleGraph V),
    MinDegHalf (n := 2 * ℓ + 2) G →
    (∀ p' κ', PerfectTrans G p' κ' → False) →
    ∀ (p : V → V) (κ : V → Fin (ℓ + 1)),
    MatchTrans G p κ → coveredCard p = 2 * ℓ →
    ∀ (x y z z' : V) (m k : Fin (ℓ + 1)),
    p x ≠ x → p x = y → p y = x → p z = z → p z' = z' → z ≠ z' →
    (∀ w, p w ≠ w → κ w ≠ m) → κ x = k → (G m).Adj y z →
    (ℓ : ℤ) - 1 ≤ indegM G p κ x →
    (((ℓ : ℤ) - 1 ≤ (Nat.card {u // pairOn (pairOff p x y) y z u ≠ u ∧
      x ≠ pairOn (pairOff p x y) y z u ∧ (G (colOn κ y z m u)).Adj u x ∧
      u ≠ x ∧ u ≠ z ∧ u ≠ z'} : ℤ)) ∧
    (ℓ + 1 ≤ Nat.card {w // (G k).Adj z' w ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z'}))

theorem prove_claim_7 : claim_7 :=
  fun ℓ V _ _ hcard G hdeg hamb p κ hm hc x y z z' m k hx hxy hyx hz hz' hzz'
    hmiss hkx hmAdj hindeg_x =>
    claim7_bound hm hdeg hc hcard hamb hx hxy hyx hz hz' hzz' hmiss hkx
      hmAdj hindeg_x

/-- Step: adding one outside edge to a maximal-size matching transversal
gives a perfect matching transversal. -/
def claim_8 : Prop :=
  ∀ {ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : Fin (ℓ + 1) → SimpleGraph V} {p : V → V} {κ : V → Fin (ℓ + 1)},
    MatchTrans G p κ → coveredCard p = 2 * ℓ → Fintype.card V = 2 * ℓ + 2 →
    ∀ {m : Fin (ℓ + 1)}, (∀ w, p w ≠ w → κ w ≠ m) →
    ∀ {x x' : V}, p x = x → p x' = x' → x ≠ x' → (G m).Adj x x' →
    ∃ p' κ', PerfectTrans G p' κ'

theorem prove_claim_8 : claim_8 := perfect_of_add_edge

/-- Step: replacing one matching edge and adding an outside edge gives a
perfect matching transversal. -/
def claim_9 : Prop :=
  ∀ {ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : Fin (ℓ + 1) → SimpleGraph V} {p : V → V} {κ : V → Fin (ℓ + 1)},
    MatchTrans G p κ → coveredCard p = 2 * ℓ → Fintype.card V = 2 * ℓ + 2 →
    ∀ {m : Fin (ℓ + 1)}, (∀ w, p w ≠ w → κ w ≠ m) →
    ∀ {y x x' : V}, p y ≠ y → p x = x → p x' = x' → x ≠ x' →
    (G (κ y)).Adj y x → (G m).Adj x' (p y) →
    ∃ p' κ', PerfectTrans G p' κ'

theorem prove_claim_9 : claim_9 := perfect_of_replace_add

/-- Step: outdegree at least l in the auxiliary digraph. -/
def claim_10 : Prop :=
  ∀ {ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : Fin (ℓ + 1) → SimpleGraph V} {p : V → V} {κ : V → Fin (ℓ + 1)},
    MatchTrans G p κ → MinDegHalf (n := 2 * ℓ + 2) G →
    ∀ {u : V}, p u ≠ u → ℓ ≤ outdegM G p κ u

theorem prove_claim_10 : claim_10 := outdegM_ge

/-- Step: the auxiliary digraph has at least two l squared arcs. -/
def claim_11 : Prop :=
  ∀ {ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : Fin (ℓ + 1) → SimpleGraph V} {p : V → V} {κ : V → Fin (ℓ + 1)},
    MatchTrans G p κ → MinDegHalf (n := 2 * ℓ + 2) G → coveredCard p = 2 * ℓ →
    2 * ℓ * ℓ ≤ arcCardM G p κ

theorem prove_claim_11 : claim_11 := arcCardM_ge

/-- Step: the counting argument behind Claim 3 of the proof of
Theorem 2. -/
def claim_12 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {ℓ : ℕ} (d : V → ℕ) (S : Finset V),
    Fintype.card V = 2 * ℓ + 2 → S.card = 2 * ℓ →
    (∀ x ∉ S, (d x : ℤ) ≤ ℓ - 1) → (∀ x, (d x : ℤ) ≤ ℓ) →
    (2 : ℤ) * ℓ * ℓ ≤ ∑ x, (d x : ℤ) →
    ℓ + 1 ≤ (S.filter (fun x => (ℓ : ℤ) - 1 ≤ d x)).card

theorem prove_claim_12 : claim_12 := counting_high

/-- Step: part (a) of Claim 4 in the proof of Theorem 2. -/
def claim_13 : Prop :=
  ∀ {ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : Fin (ℓ + 1) → SimpleGraph V} {p : V → V} {κ : V → Fin (ℓ + 1)},
    MatchTrans G p κ →
    ∀ {x y z z' : V} {m k : Fin (ℓ + 1)},
    p x ≠ x → p x = y → p y = x → p z = z → p z' = z' →
    (∀ w, p w ≠ w → κ w ≠ m) → κ x = k → (G m).Adj y z →
    (ℓ : ℤ) - 1 ≤ indegM G p κ x →
    (ℓ : ℤ) - 1 ≤ (Nat.card {u // pairOn (pairOff p x y) y z u ≠ u ∧
      x ≠ pairOn (pairOff p x y) y z u ∧ (G (colOn κ y z m u)).Adj u x ∧
      u ≠ x ∧ u ≠ z ∧ u ≠ z'} : ℤ)

theorem prove_claim_13 : claim_13 := claim4a_bound

/-- Step: part (b) of Claim 4 in the proof of Theorem 2. -/
def claim_14 : Prop :=
  ∀ {ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : Fin (ℓ + 1) → SimpleGraph V} {p : V → V} {κ : V → Fin (ℓ + 1)},
    MatchTrans G p κ → MinDegHalf (n := 2 * ℓ + 2) G →
    coveredCard p = 2 * ℓ → Fintype.card V = 2 * ℓ + 2 →
    (∀ p' κ', PerfectTrans G p' κ' → False) →
    ∀ {x y z z' : V} {m k : Fin (ℓ + 1)},
    p x ≠ x → p x = y → p y = x → p z = z → p z' = z' → z ≠ z' →
    (∀ w, p w ≠ w → κ w ≠ m) → κ x = k → (G m).Adj y z →
    (ℓ : ℤ) - 1 ≤ indegM G p κ x →
    ℓ + 1 ≤ Nat.card {w // (G k).Adj z' w ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z'}

theorem prove_claim_14 : claim_14 := claim4b_bound

/-- Step: the two properties of the edge found in the proof of Claim 1
of Theorem 2. -/
def claim_15 : Prop :=
  ∀ {ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : Fin (ℓ + 1) → SimpleGraph V} {p : V → V} {κ : V → Fin (ℓ + 1)},
    MatchTrans G p κ → MinDegHalf (n := 2 * ℓ + 2) G →
    coveredCard p = 2 * ℓ → Fintype.card V = 2 * ℓ + 2 →
    (∀ p' κ', PerfectTrans G p' κ' → False) →
    ∀ {x x' : V}, p x = x → p x' = x' → x ≠ x' →
    (∀ t, p t = t → t = x ∨ t = x') →
    ∀ {m : Fin (ℓ + 1)}, (∀ w, p w ≠ w → κ w ≠ m) →
    ℓ ≤ indegM G p κ x →
    ∃ y, p y ≠ y ∧ x ≠ p y ∧ (G (κ y)).Adj y x ∧ (G m).Adj x' (p y)

theorem prove_claim_15 : claim_15 := exists_arc_and_adj

/-- Step: the one-edge swap with indegree at least l plus one, from the
proof of Claim 2 of Theorem 2. -/
def claim_16 : Prop :=
  ∀ {ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : Fin (ℓ + 1) → SimpleGraph V} {p : V → V} {κ : V → Fin (ℓ + 1)},
    MatchTrans G p κ →
    ∀ {x y : V}, p x ≠ x → p x = y → p y = x →
    ∀ {m i : Fin (ℓ + 1)}, (∀ w, p w ≠ w → κ w ≠ m) → (i = m ∨ i = κ x) →
    ∀ {z : V}, p z = z → (G i).Adj y z → ℓ + 1 ≤ indegM G p κ x →
    ∃ p' κ', MatchTrans G p' κ' ∧ coveredCard p' = coveredCard p ∧ p' x = x ∧
      ℓ + 1 ≤ indegM G p' κ' x

theorem prove_claim_16 : claim_16 := exists_swap1

/-- Step: the two-edge swap with indegree dropping by at most one, from
the proof of Claim 2 of Theorem 2. -/
def claim_17 : Prop :=
  ∀ {ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : Fin (ℓ + 1) → SimpleGraph V} {p : V → V} {κ : V → Fin (ℓ + 1)},
    MatchTrans G p κ →
    ∀ {x y u z : V} {m k : Fin (ℓ + 1)},
    p x ≠ x → p x = y → p y = x → p u ≠ u → u ≠ x → u ≠ y → p z = z →
    (∀ w, p w ≠ w → κ w ≠ m) → κ x = k →
    (G k).Adj y u → (G m).Adj (p u) z →
    ∃ p' κ', MatchTrans G p' κ' ∧ coveredCard p' = coveredCard p ∧ p' x = x ∧
      (indegM G p κ x : ℤ) ≤ indegM G p' κ' x + 1

theorem prove_claim_17 : claim_17 := exists_swap2

/-- Step: a matching transversal covering at least two l vertices
exists. -/
def claim_18 : Prop :=
  ∀ {ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : Fin (ℓ + 1) → SimpleGraph V},
    MinDegHalf (n := 2 * ℓ + 2) G → Fintype.card V = 2 * ℓ + 2 →
    ∃ p κ, MatchTrans G p κ ∧ 2 * ℓ ≤ coveredCard p

theorem prove_claim_18 : claim_18 := exists_matching_covered_ge

/-- Step: the setup for Claim 4 in the proof of Theorem 2 exists. -/
def claim_19 : Prop :=
  ∀ {ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : Fin (ℓ + 1) → SimpleGraph V} {p : V → V} {κ : V → Fin (ℓ + 1)},
    MatchTrans G p κ → MinDegHalf (n := 2 * ℓ + 2) G →
    coveredCard p = 2 * ℓ → Fintype.card V = 2 * ℓ + 2 →
    (∀ p' κ', PerfectTrans G p' κ' → False) →
    ∃ x y z z' m k, p x = y ∧ p y = x ∧ p x ≠ x ∧ κ x = k ∧ p z = z ∧
      p z' = z' ∧ z ≠ z' ∧ (∀ t, p t = t → t = z ∨ t = z') ∧
      (∀ w, p w ≠ w → κ w ≠ m) ∧ (G m).Adj y z ∧
      (ℓ : ℤ) - 1 ≤ indegM G p κ x

theorem prove_claim_19 : claim_19 := exists_claim4_setup

/-- Step: the weight replacement increases the covered vertex count by
two. -/
def claim_20 : Prop :=
  ∀ {ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : Fin (ℓ + 1) → SimpleGraph V} {p : V → V} {κ : V → Fin (ℓ + 1)},
    MatchTrans G p κ →
    ∀ {x x' a b : V} {m1 m2 : Fin (ℓ + 1)},
    p x = x → p x' = x' → x ≠ x' → a ≠ b → p a = b →
    (∀ w, p w ≠ w → κ w ≠ m1) → (∀ w, p w ≠ w → κ w ≠ m2) → m1 ≠ m2 →
    (G m1).Adj x a → (G m2).Adj x' b →
    ∃ p' κ', MatchTrans G p' κ' ∧ coveredCard p' = coveredCard p + 2

theorem prove_claim_20 : claim_20 := exists_bigger_of_pattern

/-- Step: the arc count bound for the cycle digraph in the proof of
Theorem 1, with the printed parameters: |V| = n, the cycle has length
n - 1 and there are n graphs, where n = ℓ + 1. -/
def claim_21 : Prop :=
  ∀ (ℓ : ℕ) [NeZero ℓ] (V : Type*) [Fintype V] [DecidableEq V],
    Fintype.card V = ℓ + 1 → 4 ≤ ℓ →
    ∀ (G : Fin (ℓ + 1) → SimpleGraph V) (x : Fin ℓ → V)
      (σ : Fin ℓ → Fin (ℓ + 1)),
    CycleTrans G x σ → MinDegHalf (n := ℓ + 1) G →
    (ℓ : ℤ) * ((ℓ : ℤ) - 1) ≤ 2 * (arcCardC G x σ : ℤ)

theorem prove_claim_21 : claim_21 := by
  intro ℓ _ V _ _ _ _ G x σ hC hdeg
  have h := arcCardC_ge (n := ℓ + 1) hC hdeg
  have hcast : ((ℓ + 1 : ℕ) : ℤ) - 2 = (ℓ : ℤ) - 1 := by push_cast; ring
  rw [hcast] at h
  exact h

/-- Step: the pigeonhole step forcing the indegree of the outside
vertex in the cycle digraph to be at most the threshold. -/
def claim_22 : Prop :=
  ∀ {ℓ s : ℕ} [NeZero ℓ] {V : Type*} [Fintype V] [DecidableEq V]
    {G : Fin s → SimpleGraph V} {x : Fin ℓ → V} {σ : Fin ℓ → Fin s},
    CycleTrans G x σ → MinDegHalf (n := ℓ + 1) G →
    Fintype.card V = ℓ + 1 →
    ∀ {m : Fin s}, (∀ i, σ i ≠ m) → ∀ {y : V}, y ∉ Set.range x →
    ((ℓ + 1 : ℕ) : ℤ) - 2 < 2 * (indegC G x σ y : ℤ) →
    ∃ i, (y ≠ x (i + 1) ∧ (G (σ i)).Adj (x i) y) ∧ (G m).Adj (x (i + 1)) y

theorem prove_claim_22 : claim_22 := cycle_indeg_pigeonhole

/-- Step: inequality (2) in the proof of Theorem 1. -/
def claim_23 : Prop :=
  ∀ {n A Am dy : ℤ}, (n - 1) * (n - 2) ≤ 2 * A → 2 * dy ≤ n - 2 →
    Am = A - dy → (n - 1) * (n - 3) < 2 * Am

theorem prove_claim_23 : claim_23 := arith_step2

/-- Step: the lower bound for the set J in the proof of Theorem 1, as
printed: the middle term is |A(D)| (not |A(D-y)|). The printed
inequality is kept verbatim here and left open: inequality (2) bounds
|A(D-y)| from below and the left-hand side is the indegree-cap sum for
|A(D-y)|, so the printed step does not follow from those inputs
(|A(D)| = |A(D-y)| + in-degree of the outside vertex). The lemma is open
with this card point; the earlier intended-form arithmetic version is
not claimed here. -/
def claim_24 : Prop :=
  ∀ (ℓ : ℕ) [NeZero ℓ] (V : Type*) [Fintype V] [DecidableEq V],
    Fintype.card V = ℓ + 1 → 4 ≤ ℓ →
    ∀ (G : Fin (ℓ + 1) → SimpleGraph V) (x : Fin ℓ → V)
      (σ : Fin ℓ → Fin (ℓ + 1)),
    CycleTrans G x σ →
    ∀ {y : V}, y ∉ Set.range x →
    (∀ i, 2 * (indegC G x σ (x i) : ℤ) ≤ (ℓ : ℤ) - 1) →
    (ℓ : ℤ) * ((ℓ : ℤ) - 2) <
      2 * ((arcCardC G x σ : ℤ) - (indegC G x σ y : ℤ)) →
    ⌊((ℓ + 1 : ℕ) : ℝ) / 2 - 1⌋ *
        (Nat.card {i : Fin ℓ // (indegC G x σ (x i) : ℤ) =
          ⌊((ℓ + 1 : ℕ) : ℝ) / 2 - 1⌋} : ℤ) +
      ⌊((ℓ + 1 : ℕ) : ℝ) / 2 - 2⌋ *
        ((ℓ : ℤ) -
          (Nat.card {i : Fin ℓ // (indegC G x σ (x i) : ℤ) =
            ⌊((ℓ + 1 : ℕ) : ℝ) / 2 - 1⌋} : ℤ)) ≥ (arcCardC G x σ : ℤ) ∧
    (ℓ : ℤ) * ((ℓ : ℤ) - 2) < 2 * (arcCardC G x σ : ℤ)

/-- Step: the common index from two large neighbor sets in the proof
of Claim 1 for Theorem 1, in its printed setting: the cycle has
length ℓ in [3, n-2], v is outside the cycle, and a, b are the two
colors missed by the cycle coloring. -/
def claim_25 : Prop :=
  ∀ (ℓ n : ℕ) [NeZero ℓ] (V : Type*) [Fintype V] [DecidableEq V],
    Fintype.card V = n → 3 ≤ ℓ → ℓ + 2 ≤ n →
    ∀ (G : Fin n → SimpleGraph V) (x : Fin ℓ → V) (σ : Fin ℓ → Fin n),
    CycleTrans G x σ → MinDegHalf (n := n) G →
    ∀ {a b : Fin n}, a ≠ b → (∀ i, σ i ≠ a) → (∀ i, σ i ≠ b) →
    ∀ {v : V}, v ∉ Set.range x →
    (∀ w, (G a).Adj v w → w ∈ Set.range x) →
    (∀ w, (G b).Adj v w → w ∈ Set.range x) →
    ∃ j, (G a).Adj v (x (j + 1)) ∧ (G b).Adj v (x j)

theorem prove_claim_25 : claim_25 := by
  intro ℓ n _ V _ _ _ _ hℓn G x σ hC hdeg a b _ _ _ v _ hsuba hsubb
  exact cycle_exists_common hC hdeg v hsuba hsubb (by omega)

end Audit.A2897

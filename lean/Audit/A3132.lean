import Mathlib

set_option autoImplicit false

namespace Audit.A3132

/-! ### Shared definitions for 1307.6490v1 -/

def permPartition {n : ℕ} (σ : Equiv.Perm (Fin n)) : Nat.Partition n where
  parts := σ.cycleType + Multiset.replicate (n - σ.support.card) 1
  parts_pos := by
    intro k hk
    rcases Multiset.mem_add.mp hk with hk | hk
    · exact zero_lt_one.trans (Equiv.Perm.one_lt_of_mem_cycleType hk)
    · rw [Multiset.eq_of_mem_replicate hk]
      exact zero_lt_one
  parts_sum := by
    rw [Multiset.sum_add, Equiv.Perm.sum_cycleType, Multiset.sum_replicate,
      smul_eq_mul, mul_one, add_tsub_cancel_of_le]
    simpa [Fintype.card_fin] using σ.support.card_le_univ

def symP (n : ℕ) (p : Nat.Partition n) : ℕ :=
  ∏ i ∈ Finset.Icc 1 n, i ^ (p.parts.count i) * (p.parts.count i).factorial

def gDelta {G : Type*} [One G] [DecidableEq G] (g : G) : ℚ :=
  if g = 1 then 1 else 0

def doubleCosetSetoid (G : Type) [Group G] (H₁ H₂ : Subgroup G) : Setoid G where
  r g₁ g₂ := ∃ h₁ ∈ H₁, ∃ h₂ ∈ H₂, g₂ = h₁ * g₁ * h₂
  iseqv :=
    { refl := fun g => ⟨1, H₁.one_mem, 1, H₂.one_mem, by simp⟩
      symm := fun ⟨h₁, hh₁, h₂, hh₂, hg⟩ =>
        ⟨h₁⁻¹, H₁.inv_mem hh₁, h₂⁻¹, H₂.inv_mem hh₂, by
          rw [hg]
          group⟩
      trans := fun ⟨h₁, hh₁, h₂, hh₂, hg₁⟩ ⟨k₁, hk₁, k₂, hk₂, hg₂⟩ =>
        ⟨k₁ * h₁, H₁.mul_mem hk₁ hh₁, h₂ * k₂, H₂.mul_mem hh₂ hk₂, by
          rw [hg₂, hg₁]
          group⟩ }

def diagSubgroup (d n : ℕ) : Subgroup (Fin d → Equiv.Perm (Fin n)) where
  carrier := {f | ∃ g : Equiv.Perm (Fin n), ∀ i : Fin d, f i = g}
  mul_mem' := fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ => ⟨g₁ * g₂, fun i => by simp [hg₁ i, hg₂ i]⟩
  one_mem' := ⟨1, fun _ => rfl⟩
  inv_mem' := fun ⟨g, hg⟩ => ⟨g⁻¹, fun i => by simp [hg i]⟩

noncomputable def Z_colored (d n : ℕ) : ℕ :=
  Nat.card (Quotient (doubleCosetSetoid (Fin d → Equiv.Perm (Fin n))
    (diagSubgroup d n) (diagSubgroup d n)))

def TripleOne (n : ℕ) : Type :=
  {t : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n) // t.1 * t.2.1 * t.2.2 = 1}

def conjTripleSetoid (n : ℕ) : Setoid (TripleOne n) where
  r t₁ t₂ :=
    ∃ γ : Equiv.Perm (Fin n),
      t₂.1.1 = γ * t₁.1.1 * γ⁻¹ ∧
      t₂.1.2.1 = γ * t₁.1.2.1 * γ⁻¹ ∧
      t₂.1.2.2 = γ * t₁.1.2.2 * γ⁻¹
  iseqv :=
    { refl := fun _ => ⟨1, by simp, by simp, by simp⟩
      symm := fun ⟨γ, h1, h2, h3⟩ =>
        ⟨γ⁻¹, by rw [h1]; group, by rw [h2]; group, by rw [h3]; group⟩
      trans := fun ⟨γ₁, h1, h2, h3⟩ ⟨γ₂, k1, k2, k3⟩ =>
        ⟨γ₂ * γ₁, by rw [k1, h1]; group, by rw [k2, h2]; group, by rw [k3, h3]; group⟩ }

def Z_sc (d n : ℕ) : ℚ :=
  (1 / (((d.factorial : ℚ) ^ 2) * ((n.factorial : ℚ) ^ 2))) *
    ∑ γ₁ : Equiv.Perm (Fin n), ∑ γ₂ : Equiv.Perm (Fin n),
      ∑ σ : Fin d → Equiv.Perm (Fin n),
        ∑ α : Equiv.Perm (Fin d), ∑ β : Equiv.Perm (Fin d),
          ∏ k : Fin d, gDelta (γ₁ * σ (α k) * γ₂ * (σ (β k))⁻¹)

def diagEmbed (d n : ℕ) : Equiv.Perm (Fin n) →* Equiv.Perm (Fin d × Fin n) where
  toFun g := Equiv.prodCongr (Equiv.refl (Fin d)) g
  map_one' := by
    ext ⟨k, i⟩ <;> rfl
  map_mul' g₁ g₂ := by
    ext ⟨k, i⟩ <;> rfl

def numCycles {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (permPartition σ).parts.card

noncomputable def omega (n : ℕ) (N : ℚ) : MonoidAlgebra ℚ (Equiv.Perm (Fin n)) :=
  ∑ σ : Equiv.Perm (Fin n),
    MonoidAlgebra.single σ (N ^ ((numCycles σ : ℤ) - (n : ℤ)))

def algDelta {n : ℕ} (x : MonoidAlgebra ℚ (Equiv.Perm (Fin n))) : ℚ :=
  x.coeff 1

noncomputable def corr2pt (n : ℕ) (N₁ N₂ N₃ : ℚ)
    (σ₁ σ₂ σ₃ τ₁ τ₂ τ₃ : Equiv.Perm (Fin n)) : ℚ :=
  ∑ μ₁ : Equiv.Perm (Fin n), ∑ μ₂ : Equiv.Perm (Fin n),
    N₁ ^ n * N₂ ^ n * N₃ ^ n *
    algDelta (MonoidAlgebra.single (μ₁ * σ₁ * μ₂ * τ₁⁻¹) 1 * omega n N₁) *
    algDelta (MonoidAlgebra.single (μ₁ * σ₂ * μ₂ * τ₂⁻¹) 1 * omega n N₂) *
    algDelta (MonoidAlgebra.single (μ₁ * σ₃ * μ₂ * τ₃⁻¹) 1 * omega n N₃)

def colorC1 {n : ℕ} (t : TripleOne n) : TripleOne n :=
  ⟨(t.1.2.1, t.1.1, t.1.1⁻¹ * t.1.2.1⁻¹), by group⟩

def colorC2 {n : ℕ} (t : TripleOne n) : TripleOne n :=
  ⟨(t.1.1⁻¹, t.1.1⁻¹ * t.1.2.1, t.1.2.1⁻¹ * t.1.1 ^ 2), by group⟩

def braidB1 {n : ℕ} (t : TripleOne n) : TripleOne n :=
  ⟨(t.1.2.1, t.1.2.1⁻¹ * t.1.1 * t.1.2.1, t.1.2.2), by
    have h := t.2
    calc
      t.1.2.1 * (t.1.2.1⁻¹ * t.1.1 * t.1.2.1) * t.1.2.2
          = t.1.1 * t.1.2.1 * t.1.2.2 := by group
      _ = 1 := h⟩

def braidB2 {n : ℕ} (t : TripleOne n) : TripleOne n :=
  ⟨(t.1.1, t.1.2.2, t.1.2.2⁻¹ * t.1.2.1 * t.1.2.2), by
    have h := t.2
    calc
      t.1.1 * t.1.2.2 * (t.1.2.2⁻¹ * t.1.2.1 * t.1.2.2)
          = t.1.1 * t.1.2.1 * t.1.2.2 := by group
      _ = 1 := h⟩

def Zpow (k n : ℕ) (p : Nat.Partition n) : ℕ :=
  (Finset.univ.filter (fun γ : Equiv.Perm (Fin n) => permPartition (γ ^ k) = p)).card

/-! ### Formalized Claims -/

/-- Proposition 1 (Appendix A, Conjugacy class). -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (α α' : Equiv.Perm (Fin n)),
    permPartition α = permPartition α' ↔ ∃ σ : Equiv.Perm (Fin n), α' = σ * α * σ⁻¹

/-- Proposition 2 (Appendix A, Burnside lemma). -/
def claim_2 : Prop :=
  ∀ (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X],
    (Nat.card (MulAction.orbitRel.Quotient G X) : ℚ) =
      (1 / (Fintype.card G : ℚ)) * ∑ g : G, (Nat.card (MulAction.fixedBy X g) : ℚ)

/-- Proposition 3 (Appendix A, Size of conjugacy classes). -/
def claim_3 : Prop :=
  ∀ (n : ℕ) (p : Nat.Partition n),
    let Tp : Finset (Equiv.Perm (Fin n)) :=
      Finset.univ.filter (fun σ => permPartition σ = p)
    ((Tp.card : ℚ) = (n.factorial : ℚ) / (symP n p : ℚ)) ∧
    (∀ α ∈ Tp, (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ * α = α * σ)).card = symP n p)

open Classical in
/-- Section 3.2, Double coset counting formula (Eqs. hgh2 & doubcosdelta). -/
def claim_4 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (H₁ H₂ : Subgroup G),
    ((Nat.card (Quotient (doubleCosetSetoid G H₁ H₂)) : ℚ) =
      (1 / ((Nat.card H₁ : ℚ) * (Nat.card H₂ : ℚ))) *
        ∑ h₁ : H₁, ∑ h₂ : H₂, ∑ g : G, gDelta ((h₁ : G) * g * (h₂ : G) * g⁻¹)) ∧
    ((Nat.card (Quotient (doubleCosetSetoid G H₁ H₂)) : ℚ) =
      (1 / ((Nat.card H₁ : ℚ) * (Nat.card H₂ : ℚ))) *
        ∑ C : ConjClasses G,
          (Nat.card {h : H₁ // ConjClasses.mk (h : G) = C} : ℚ) *
          (Nat.card {h : H₂ // ConjClasses.mk (h : G) = C} : ℚ) *
          ((Fintype.card G : ℚ) / (Nat.card {g : G // ConjClasses.mk g = C} : ℚ)))

/-- Section 3.2 & 3.4, Colored tensor invariant counting Z_d(n) (Eqs. sol3 & ncopdtens). -/
def claim_5 : Prop :=
  ∀ (d n : ℕ), 2 ≤ d →
    Z_colored d n = ∑ p : Nat.Partition n, (symP n p) ^ (d - 2)

/-- Section 4.2 & 4.3, Double coset to conjugation equivalence for d = 3 (Eqs. gam1, gam2, triplesequivs). -/
def claim_6 : Prop :=
  ∀ n : ℕ,
    ((Z_colored 3 n : ℚ) =
      (1 / ((n.factorial : ℚ) ^ 2)) *
        ∑ γ₁ : Equiv.Perm (Fin n), ∑ γ₂ : Equiv.Perm (Fin n),
          ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n), ∑ σ₃ : Equiv.Perm (Fin n),
            gDelta (γ₁ * σ₁ * γ₂ * σ₁⁻¹) * gDelta (γ₁ * σ₂ * γ₂ * σ₂⁻¹) *
              gDelta (γ₁ * σ₃ * γ₂ * σ₃⁻¹)) ∧
    ((Z_colored 3 n : ℚ) =
      (1 / (n.factorial : ℚ)) *
        ∑ γ : Equiv.Perm (Fin n), ∑ τ₁ : Equiv.Perm (Fin n), ∑ τ₂ : Equiv.Perm (Fin n),
          gDelta (γ * τ₁ * γ⁻¹ * τ₁⁻¹) * gDelta (γ * τ₂ * γ⁻¹ * τ₂⁻¹)) ∧
    ((Z_colored 3 n : ℚ) =
      (1 / (n.factorial : ℚ)) *
        ∑ γ : Equiv.Perm (Fin n),
          ∑ τ₀ : Equiv.Perm (Fin n), ∑ τ₁ : Equiv.Perm (Fin n), ∑ τ₂ : Equiv.Perm (Fin n),
            gDelta (γ * τ₀ * γ⁻¹ * τ₀⁻¹) * gDelta (γ * τ₁ * γ⁻¹ * τ₁⁻¹) *
              gDelta (γ * τ₂ * γ⁻¹ * τ₂⁻¹) * gDelta (τ₀ * τ₁ * τ₂)) ∧
    (Z_colored 3 n = Nat.card (Quotient (conjTripleSetoid n)))

/-- Section 5.1, Color-symmetrized d = 3 delta-function decomposition (lines 1207-1212). -/
def claim_7 : Prop :=
  ∀ n : ℕ,
    Z_sc 3 n =
      (1 / (6 * (n.factorial : ℚ))) *
        ∑ γ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n), ∑ σ₃ : Equiv.Perm (Fin n),
          gDelta (γ⁻¹ * σ₂ * γ * σ₂⁻¹) * gDelta (γ⁻¹ * σ₃ * γ * σ₃⁻¹) +
      (1 / (2 * (n.factorial : ℚ))) *
        ∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
          gDelta (γ ^ 2 * σ * (γ ^ 2)⁻¹ * σ⁻¹) +
      (1 / (3 * (n.factorial : ℚ))) *
        ∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
          gDelta (γ ^ 3 * σ ^ 3)

/-- Section 5.1, Printed Eq. s1s2s3 (lines 1217-1221). -/
def claim_8 : Prop :=
  ∀ n : ℕ,
    Z_sc 3 n =
      (1 / (6 * (n.factorial : ℚ))) * (∑ p : Nat.Partition n, (symP n p : ℚ)) +
      (1 / (2 * (n.factorial : ℚ))) *
        ∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
          gDelta (γ ^ 2 * σ * (γ ^ 2)⁻¹ * σ⁻¹) +
      (1 / (3 * (n.factorial : ℚ))) *
        ∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
          gDelta (γ ^ 3 * σ ^ 3)

/-- Section 5.2, Color-symmetrized d = 4 delta-function decomposition (Eq. z4scdeltas). -/
def claim_9 : Prop :=
  ∀ n : ℕ,
    Z_sc 4 n =
      (1 / (24 * (n.factorial : ℚ))) *
        ∑ γ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
          ∑ σ₃ : Equiv.Perm (Fin n), ∑ σ₄ : Equiv.Perm (Fin n),
          gDelta (γ⁻¹ * σ₂ * γ * σ₂⁻¹) * gDelta (γ⁻¹ * σ₃ * γ * σ₃⁻¹) *
            gDelta (γ⁻¹ * σ₄ * γ * σ₄⁻¹) +
      (1 / (4 * (n.factorial : ℚ))) *
        ∑ γ : Equiv.Perm (Fin n), ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
          gDelta (γ * σ₁ * γ⁻¹ * σ₁⁻¹) * gDelta (γ ^ 2 * σ₂ * (γ ^ 2)⁻¹ * σ₂⁻¹) +
      (1 / (3 * (n.factorial : ℚ))) *
        ∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
          gDelta (γ ^ 3 * σ * (γ ^ 3)⁻¹ * σ⁻¹) +
      (1 / (8 * (n.factorial : ℚ))) *
        ∑ γ : Equiv.Perm (Fin n), ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
          gDelta (σ₁ ^ 2 * γ ^ 2) * gDelta (γ ^ 2 * σ₂ * (γ ^ 2)⁻¹ * σ₂⁻¹) +
      (1 / (4 * (n.factorial : ℚ))) *
        ∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
          gDelta (σ ^ 4 * γ ^ 4)

/-- Section 5.2 & Appendix B, Partition formula for S^(4)_{[2,1^2]}(n) (Eqs. Eff-forms-d4 & s4212). -/
def claim_10 : Prop :=
  ∀ n : ℕ,
    (1 / (n.factorial : ℚ)) *
      ∑ γ : Equiv.Perm (Fin n), ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
        gDelta (γ * σ₁ * γ⁻¹ * σ₁⁻¹) * gDelta (γ ^ 2 * σ₂ * (γ ^ 2)⁻¹ * σ₂⁻¹) =
    ∑ p : Nat.Partition n,
      (((∏ j ∈ Finset.Icc 1 (n / 2),
          (2 * j) ^ (2 * p.parts.count (4 * j)) * (2 * p.parts.count (4 * j)).factorial) *
        (∏ j ∈ Finset.Icc 0 (n / 2),
          (2 * j + 1) ^ (p.parts.count (2 * j + 1) + 2 * p.parts.count (4 * j + 2)) *
          (p.parts.count (2 * j + 1) + 2 * p.parts.count (4 * j + 2)).factorial) : ℕ) : ℚ)

/-- Section 6.1, Non-colored general tensor invariant counting (lines 1481-1497). -/
def claim_11 : Prop :=
  ∀ (d n : ℕ), 2 ≤ d →
    (Nat.card (Quotient (doubleCosetSetoid (Equiv.Perm (Fin d × Fin n))
      (diagEmbed d n).range (diagEmbed d n).range)) : ℚ) =
    ∑ p : Nat.Partition n,
      ∏ i ∈ Finset.Icc 1 n,
        ((i : ℚ) ^ ((d - 2) * p.parts.count i) * ((d * p.parts.count i).factorial : ℚ)) /
          (((p.parts.count i).factorial : ℚ) ^ 2)

/-- Section 7, Printed simplified 2-point correlator identity (lines 1702-1709). -/
def claim_12 : Prop :=
  ∀ (n N₁ N₂ N₃ : ℕ), 1 ≤ n → n < N₁ → n < N₂ → n < N₃ →
    ∀ (σ₁ σ₂ σ₃ τ₁ τ₂ τ₃ : Equiv.Perm (Fin n)),
      let α₂ := σ₁⁻¹ * σ₂
      let α₃ := σ₁⁻¹ * σ₃
      let β₂ := τ₁⁻¹ * τ₂
      let β₃ := τ₁⁻¹ * τ₃
      corr2pt n (N₁ : ℚ) (N₂ : ℚ) (N₃ : ℚ) σ₁ σ₂ σ₃ τ₁ τ₂ τ₃ =
      (n.factorial : ℚ) * ∑ μ : Equiv.Perm (Fin n),
        algDelta (MonoidAlgebra.single (β₂⁻¹ * μ⁻¹ * α₂ * μ) 1 *
          omega n (N₁ : ℚ) * omega n (N₂ : ℚ)) *
        algDelta (MonoidAlgebra.single (β₃⁻¹ * μ⁻¹ * α₃ * μ) 1 *
          omega n (N₁ : ℚ) * omega n (N₃ : ℚ))

/-- Section 7, Centrality of Omega_a and double-coset invariance of corr2pt (lines 1676-1689). -/
def claim_13 : Prop :=
  (∀ (n : ℕ) (N : ℚ) (g : Equiv.Perm (Fin n)),
    MonoidAlgebra.single g 1 * omega n N = omega n N * MonoidAlgebra.single g 1) ∧
  (∀ (n : ℕ) (N₁ N₂ N₃ : ℚ) (σ₁ σ₂ σ₃ τ₁ τ₂ τ₃ γ₁ γ₂ γ₁' γ₂' : Equiv.Perm (Fin n)),
    corr2pt n N₁ N₂ N₃
      (γ₁ * σ₁ * γ₂) (γ₁ * σ₂ * γ₂) (γ₁ * σ₃ * γ₂)
      (γ₁' * τ₁ * γ₂') (γ₁' * τ₂ * γ₂') (γ₁' * τ₃ * γ₂') =
    corr2pt n N₁ N₂ N₃ σ₁ σ₂ σ₃ τ₁ τ₂ τ₃)

/-- Section 8.2.1, Color-symmetrization S_3 action (C_1, C_2) on permutation triples (lines 1789-1807). -/
def claim_14 : Prop :=
  ∀ (n : ℕ) (t : TripleOne n),
    colorC1 (colorC1 t) = t ∧
    colorC2 (colorC2 t) = t ∧
    colorC1 (colorC2 (colorC1 t)) = colorC2 (colorC1 (colorC2 t))

/-- Section 8.2.1, Printed braid generators (B_1, B_2) relations on permutation triples (lines 1815-1822). -/
def claim_15 : Prop :=
  ∀ (n : ℕ) (t : TripleOne n),
    braidB1 (braidB1 t) = t ∧
    braidB2 (braidB2 t) = t ∧
    braidB1 (braidB2 (braidB1 t)) = braidB2 (braidB1 (braidB2 t))

/-- Appendix B, Printed identity for S^(3)_{[2,1]} (Eqs. (B.1) & S2nKeyFormula, missing 1/n!). -/
def claim_16 : Prop :=
  ∀ n : ℕ,
    (∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
      gDelta (γ ^ 2 * σ * (γ ^ 2)⁻¹ * σ⁻¹)) =
    (1 / (n.factorial : ℚ)) *
      ∑ p : Nat.Partition n, (Zpow 2 n p : ℚ) * (symP n p : ℚ)

/-- Appendix B, Partition-sum identities for S^(3)_{[3]}, S^(4)_{[3,1]}, S^(4)_{[2^2]} (Eqs. B.10, B.12, s431, s422). -/
def claim_17 : Prop :=
  ∀ n : ℕ,
    ((1 / (n.factorial : ℚ)) *
      ∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
        gDelta (γ ^ 3 * σ ^ 3) =
      (1 / ((n.factorial : ℚ) ^ 2)) * ∑ p : Nat.Partition n, ((Zpow 3 n p : ℚ) ^ 2) * (symP n p : ℚ)) ∧
    ((1 / (n.factorial : ℚ)) *
      ∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
        gDelta (γ ^ 3 * σ * (γ ^ 3)⁻¹ * σ⁻¹) =
      (1 / (n.factorial : ℚ)) * ∑ p : Nat.Partition n, (Zpow 3 n p : ℚ) * (symP n p : ℚ)) ∧
    ((1 / (n.factorial : ℚ)) *
      ∑ γ : Equiv.Perm (Fin n), ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
        gDelta (σ₁ ^ 2 * γ ^ 2) * gDelta (γ ^ 2 * σ₂ * (γ ^ 2)⁻¹ * σ₂⁻¹) =
      (1 / ((n.factorial : ℚ) ^ 2)) *
        ∑ p : Nat.Partition n, ((Zpow 2 n p : ℚ) ^ 2) * ((symP n p : ℚ) ^ 2))

/-! ### Helper Lemmas -/

private lemma gDelta_eq_one_iff {G : Type*} [One G] [DecidableEq G] (g : G) :
    gDelta g = 1 ↔ g = 1 := by
  unfold gDelta
  split_ifs with h
  · simp [h]
  · simp [h]

private lemma gDelta_inv {G : Type*} [Group G] [DecidableEq G] (g : G) :
    gDelta g⁻¹ = gDelta g := by
  unfold gDelta
  simp [inv_eq_one]

private lemma gDelta_mul_comm {G : Type*} [Group G] [DecidableEq G] (a b : G) :
    gDelta (a * b) = gDelta (b * a) := by
  unfold gDelta
  have h : a * b = 1 ↔ b * a = 1 := by
    constructor <;> intro h1
    · have : b = a⁻¹ := eq_inv_of_mul_eq_one_right h1
      rw [this, inv_mul_cancel]
    · have : a = b⁻¹ := eq_inv_of_mul_eq_one_right h1
      rw [this, inv_mul_cancel]
  simp [h]

private lemma gDelta_conj {G : Type*} [Group G] [DecidableEq G] (g x : G) :
    gDelta (g * x * g⁻¹) = gDelta x := by
  rw [gDelta_mul_comm, inv_mul_cancel_left]

private lemma sum_gDelta_eq_card {G : Type*} [One G] [DecidableEq G] {ι : Type*}
    (s : Finset ι) (f : ι → G) :
    ∑ i ∈ s, gDelta (f i) = ((s.filter (fun i => f i = 1)).card : ℚ) := by
  simp [gDelta, Finset.sum_boole]

private lemma permPartition_eq_iff_cycleType_eq {n : ℕ} (α α' : Equiv.Perm (Fin n)) :
    permPartition α = permPartition α' ↔ α.cycleType = α'.cycleType := by
  constructor
  · intro h
    have hparts : (permPartition α).parts = (permPartition α').parts := congrArg Nat.Partition.parts h
    have hf : ∀ σ : Equiv.Perm (Fin n),
        ((permPartition σ).parts.filter fun k => 2 ≤ k) = σ.cycleType := fun σ => by
      simp only [permPartition, Multiset.filter_add,
        Multiset.filter_eq_self.2 (fun _ hk => Equiv.Perm.two_le_of_mem_cycleType hk)]
      have hnil : (Multiset.replicate (n - σ.support.card) 1).filter (fun k => 2 ≤ k) = 0 :=
        Multiset.filter_eq_nil.2 fun a ha => by
          rw [Multiset.eq_of_mem_replicate ha]
          omega
      rw [hnil, add_zero]
    rw [← hf α, ← hf α', hparts]
  · intro h
    ext
    simp only [permPartition, ← Equiv.Perm.sum_cycleType, h]

private lemma permPartition_conj {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permPartition (τ * σ * τ⁻¹) = permPartition σ := by
  rw [permPartition_eq_iff_cycleType_eq]
  exact Equiv.Perm.cycleType_conj

private lemma permPartition_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permPartition σ⁻¹ = permPartition σ := by
  rw [permPartition_eq_iff_cycleType_eq]
  exact Equiv.Perm.cycleType_inv σ

private lemma symP_pos (n : ℕ) (p : Nat.Partition n) : 0 < symP n p := by
  unfold symP
  apply Finset.prod_pos
  intro i hi
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.factorial_pos _)

private lemma multiset_prod_eq_prod_Icc {n : ℕ} (m : Multiset ℕ)
    (hge : ∀ a ∈ m, 2 ≤ a) (hle : m.sum ≤ n) :
    m.prod = ∏ i ∈ Finset.Icc 2 n, i ^ (m.count i) := by
  have hsub : m.toFinset ⊆ Finset.Icc 2 n := by
    intro a ha
    rw [Multiset.mem_toFinset] at ha
    exact Finset.mem_Icc.mpr ⟨hge a ha, (Multiset.le_sum_of_mem ha).trans hle⟩
  exact Finset.prod_multiset_count_of_subset m (Finset.Icc 2 n) hsub

private lemma multiset_count_fact_prod_eq_Icc {n : ℕ} (m : Multiset ℕ)
    (hge : ∀ a ∈ m, 2 ≤ a) (hle : m.sum ≤ n) :
    (∏ a ∈ m.toFinset, (m.count a).factorial) =
      ∏ i ∈ Finset.Icc 2 n, (m.count i).factorial := by
  have hsub : m.toFinset ⊆ Finset.Icc 2 n := by
    intro a ha
    rw [Multiset.mem_toFinset] at ha
    exact Finset.mem_Icc.mpr ⟨hge a ha, (Multiset.le_sum_of_mem ha).trans hle⟩
  rw [← Finset.prod_subset hsub]
  intro i _ hi
  rw [Multiset.mem_toFinset] at hi
  rw [Multiset.count_eq_zero.mpr hi, Nat.factorial_zero]

private lemma symP_eq_centralizer_formula {n : ℕ} (p : Nat.Partition n) :
    let m : Multiset ℕ := p.parts.filter (fun k => 2 ≤ k)
    symP n p = (n - m.sum).factorial * m.prod * ∏ a ∈ m.toFinset, (m.count a).factorial := by
  intro m
  have hm_ge : ∀ a ∈ m, 2 ≤ a := fun a ha => (Multiset.mem_filter.mp ha).2
  have hsplit : p.parts = m + p.parts.filter (fun k => ¬ 2 ≤ k) :=
    (Multiset.filter_add_not (fun k => 2 ≤ k) p.parts).symm
  have hm_le : m.sum ≤ n := by
    have hs := congrArg Multiset.sum hsplit
    rw [p.parts_sum, Multiset.sum_add] at hs
    omega
  have hcount_ge2 : ∀ i : ℕ, 2 ≤ i → p.parts.count i = m.count i := fun i hi => by
    rw [Multiset.count_filter_of_pos hi]
  have hcount1 : p.parts.count 1 = n - m.sum := by
    have heq1 : ∀ a ∈ p.parts.filter (fun k => ¬ 2 ≤ k), a = 1 := fun a ha => by
      have ha1 := p.parts_pos (Multiset.mem_filter.mp ha).1
      have ha2 := (Multiset.mem_filter.mp ha).2
      omega
    have hrep := Multiset.eq_replicate_card.mpr heq1
    have hcnt : (p.parts.filter (fun k => ¬ 2 ≤ k)).card = p.parts.count 1 := by
      have hc := congrArg (Multiset.count 1) hrep
      rw [Multiset.count_replicate_self, Multiset.count_filter, if_pos (by omega : ¬ 2 ≤ 1)] at hc
      exact hc.symm
    have hone : p.parts.filter (fun k => ¬ 2 ≤ k) = Multiset.replicate (p.parts.count 1) 1 := by
      rw [← hcnt]
      exact hrep
    have hsum : n = m.sum + p.parts.count 1 := by
      have := congrArg Multiset.sum hsplit
      rw [p.parts_sum, Multiset.sum_add, hone, Multiset.sum_replicate, smul_eq_mul, mul_one] at this
      exact this
    omega
  by_cases hn0 : n = 0
  · subst hn0
    have hp0 : p.parts = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun a ha => by
      have h1 := p.parts_pos ha
      have h2 := (Multiset.le_sum_of_mem ha).trans_eq p.parts_sum
      omega
    have hm0 : m = 0 := by simp [m, hp0]
    simp [symP, hm0]
  · have hn1 : 1 ≤ n := by omega
    have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : 1 ∉ Finset.Icc 2 n := by simp
    unfold symP
    rw [hIcc, Finset.prod_insert hnotmem, one_pow, one_mul, hcount1]
    have hprod2 :
        ∏ i ∈ Finset.Icc 2 n, i ^ p.parts.count i * (p.parts.count i).factorial =
        (∏ i ∈ Finset.Icc 2 n, i ^ m.count i) * ∏ i ∈ Finset.Icc 2 n, (m.count i).factorial := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i hi => by
        rw [hcount_ge2 i (Finset.mem_Icc.mp hi).1]
    rw [hprod2, ← multiset_prod_eq_prod_Icc m hm_ge hm_le,
      ← multiset_count_fact_prod_eq_Icc m hm_ge hm_le, mul_assoc]

private lemma filter_ge2_permPartition {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permPartition σ).parts.filter (fun k => 2 ≤ k) = σ.cycleType := by
  simp only [permPartition, Multiset.filter_add,
    Multiset.filter_eq_self.2 (fun _ hk => Equiv.Perm.two_le_of_mem_cycleType hk)]
  have hnil : (Multiset.replicate (n - σ.support.card) 1).filter (fun k => 2 ≤ k) = 0 :=
    Multiset.filter_eq_nil.2 fun a ha => by
      rw [Multiset.eq_of_mem_replicate ha]
      omega
  rw [hnil, add_zero]

private lemma permPartition_eq_iff_cycleType_eq_filter {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : Nat.Partition n) :
    permPartition σ = p ↔ σ.cycleType = p.parts.filter (fun k => 2 ≤ k) := by
  constructor
  · rintro rfl
    exact (filter_ge2_permPartition σ).symm
  · intro h
    ext
    have hsplit : p.parts = p.parts.filter (fun k => 2 ≤ k) + p.parts.filter (fun k => ¬ 2 ≤ k) :=
      (Multiset.filter_add_not (fun k => 2 ≤ k) p.parts).symm
    have hone : p.parts.filter (fun k => ¬ 2 ≤ k) =
        Multiset.replicate (n - (p.parts.filter (fun k => 2 ≤ k)).sum) 1 := by
      have hall : ∀ a ∈ p.parts.filter (fun k => ¬ 2 ≤ k), a = 1 := fun a ha => by
        have ha1 := p.parts_pos (Multiset.mem_filter.mp ha).1
        have ha2 := (Multiset.mem_filter.mp ha).2
        omega
      have hrep := Multiset.eq_replicate_card.mpr hall
      have hsum : n = (p.parts.filter (fun k => 2 ≤ k)).sum +
          (p.parts.filter (fun k => ¬ 2 ≤ k)).card := by
        have hs := congrArg Multiset.sum hsplit
        rw [p.parts_sum, Multiset.sum_add] at hs
        conv_rhs at hs => rw [hrep]
        simpa [Multiset.sum_replicate] using hs
      have hcard : (p.parts.filter (fun k => ¬ 2 ≤ k)).card =
          n - (p.parts.filter (fun k => 2 ≤ k)).sum := by omega
      rw [hrep, hcard]
    rw [hsplit, hone, ← h, Equiv.Perm.sum_cycleType]
    rfl

private lemma card_permPartition_mul_symP (n : ℕ) (p : Nat.Partition n) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permPartition σ = p)).card * symP n p =
      n.factorial := by
  let m : Multiset ℕ := p.parts.filter (fun k => 2 ≤ k)
  have hm_ge : ∀ a ∈ m, 2 ≤ a := fun a ha => (Multiset.mem_filter.mp ha).2
  have hm_le : m.sum ≤ n := by
    have hs := congrArg Multiset.sum (Multiset.filter_add_not (fun k => 2 ≤ k) p.parts).symm
    rw [p.parts_sum, Multiset.sum_add] at hs
    change n = m.sum + _ at hs
    omega
  have hfilt : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permPartition σ = p) =
      Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = m) := by
    ext σ
    simp [permPartition_eq_iff_cycleType_eq_filter, m]
  rw [hfilt, symP_eq_centralizer_formula p]
  have h := Equiv.Perm.card_of_cycleType_mul_eq (Fin n) m
  simp only [Fintype.card_fin] at h
  rw [if_pos ⟨hm_le, hm_ge⟩] at h
  exact h

private lemma card_centralizer_eq_symP {n : ℕ} (α : Equiv.Perm (Fin n)) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ * α = α * σ)).card =
      symP n (permPartition α) := by
  classical
  have hcent := Equiv.Perm.nat_card_centralizer α
  rw [symP_eq_centralizer_formula (permPartition α), filter_ge2_permPartition α]
  simp only [Fintype.card_fin] at hcent
  rw [← hcent, Nat.card_eq_fintype_card]
  have heq : Fintype.card (Subgroup.centralizer ({α} : Set (Equiv.Perm (Fin n)))) =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ * α = α * σ)).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext σ
    simp [Subgroup.mem_centralizer_iff, eq_comm]
  exact heq.symm

private lemma sum_gDelta_comm_eq_symP {n : ℕ} (γ : Equiv.Perm (Fin n)) :
    ∑ σ : Equiv.Perm (Fin n), gDelta (γ * σ * γ⁻¹ * σ⁻¹) = (symP n (permPartition γ) : ℚ) := by
  rw [sum_gDelta_eq_card]
  have hfilt : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => γ * σ * γ⁻¹ * σ⁻¹ = 1) =
      Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ * γ = γ * σ) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro h
    · have h1 : γ * σ = σ * γ := by
        calc γ * σ = (γ * σ * γ⁻¹ * σ⁻¹) * (σ * γ) := by group
          _ = 1 * (σ * γ) := by rw [h]
          _ = σ * γ := one_mul _
      exact h1.symm
    · calc γ * σ * γ⁻¹ * σ⁻¹ = (σ * γ) * γ⁻¹ * σ⁻¹ := by rw [h]
        _ = 1 := by group
  rw [hfilt, card_centralizer_eq_symP]

private lemma sum_gDelta_comm_inv_eq_symP {n : ℕ} (γ : Equiv.Perm (Fin n)) :
    ∑ σ : Equiv.Perm (Fin n), gDelta (γ⁻¹ * σ * γ * σ⁻¹) = (symP n (permPartition γ) : ℚ) := by
  have h := sum_gDelta_comm_eq_symP γ⁻¹
  simpa [permPartition_inv] using h

/-! ### Proofs and Refutations of Claims 1 to 16 -/

theorem prove_claim_1 : claim_1 := by
  intro n α α'
  rw [permPartition_eq_iff_cycleType_eq, ← Equiv.Perm.isConj_iff_cycleType_eq, isConj_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, hσ.symm⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, hσ.symm⟩

theorem prove_claim_2 : claim_2 := by
  intro G X _ _ _ _
  classical
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  have hGpos : (0 : ℚ) < (Fintype.card G : ℚ) := by
    have : 0 < Fintype.card G := Fintype.card_pos
    exact_mod_cast this
  have hq : (∑ g : G, (Fintype.card (MulAction.fixedBy X g) : ℚ)) =
      (Fintype.card (MulAction.orbitRel.Quotient G X) : ℚ) * (Fintype.card G : ℚ) := by
    exact_mod_cast h
  have hcard1 : Nat.card (MulAction.orbitRel.Quotient G X) =
      Fintype.card (MulAction.orbitRel.Quotient G X) := Nat.card_eq_fintype_card
  have hcard2 : ∀ g : G, Nat.card (MulAction.fixedBy X g) =
      Fintype.card (MulAction.fixedBy X g) := fun g => Nat.card_eq_fintype_card
  simp_rw [hcard1, hcard2]
  rw [hq]
  field_simp [hGpos.ne']

theorem prove_claim_3 : claim_3 := by
  intro n p
  constructor
  · have h := card_permPartition_mul_symP n p
    have hpos : (0 : ℚ) < (symP n p : ℚ) := by exact_mod_cast symP_pos n p
    have hq : ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permPartition σ = p)).card : ℚ) *
        (symP n p : ℚ) = (n.factorial : ℚ) := by exact_mod_cast h
    exact (eq_div_iff hpos.ne').mpr hq
  · intro α hα
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
    rw [card_centralizer_eq_symP, hα]

private def doubleCosetAction (G : Type) [Group G] (H₁ H₂ : Subgroup G) :
    MulAction (H₁ × H₂) G where
  smul h g := (h.1 : G) * g * (h.2 : G)⁻¹
  one_smul g := by
    change (1 : G) * g * (1 : G)⁻¹ = g
    simp
  mul_smul h k g := by
    change ((h.1 : G) * (k.1 : G)) * g * ((h.2 : G) * (k.2 : G))⁻¹ =
      (h.1 : G) * ((k.1 : G) * g * (k.2 : G)⁻¹) * (h.2 : G)⁻¹
    group

theorem prove_claim_4 : claim_4 := by
  intro G _ _ _ H₁ H₂
  classical
  letI : MulAction (H₁ × H₂) G := doubleCosetAction G H₁ H₂
  have hrel : ∀ g₁ g₂ : G, (doubleCosetSetoid G H₁ H₂).r g₁ g₂ ↔
      (MulAction.orbitRel (H₁ × H₂) G).r g₁ g₂ := fun g₁ g₂ => by
    constructor
    · rintro ⟨h₁, hh₁, h₂, hh₂, rfl⟩
      refine ⟨⟨⟨h₁⁻¹, H₁.inv_mem hh₁⟩, ⟨h₂, hh₂⟩⟩, ?_⟩
      change h₁⁻¹ * (h₁ * g₁ * h₂) * h₂⁻¹ = g₁
      group
    · rintro ⟨⟨⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩, hg⟩
      change h₁ * g₂ * h₂⁻¹ = g₁ at hg
      refine ⟨h₁⁻¹, H₁.inv_mem hh₁, h₂, hh₂, ?_⟩
      calc g₂ = h₁⁻¹ * (h₁ * g₂ * h₂⁻¹) * h₂ := by group
        _ = h₁⁻¹ * g₁ * h₂ := by rw [hg]
  have hequiv : Quotient (doubleCosetSetoid G H₁ H₂) ≃
      MulAction.orbitRel.Quotient (H₁ × H₂) G :=
    { toFun := Quotient.lift (fun g => Quotient.mk _ g) (fun _ _ h => Quotient.sound ((hrel _ _).mp h))
      invFun := Quotient.lift (fun g => Quotient.mk _ g) (fun _ _ h => Quotient.sound ((hrel _ _).mpr h))
      left_inv := fun q => Quotient.inductionOn q fun _ => rfl
      right_inv := fun q => Quotient.inductionOn q fun _ => rfl }
  have hburn := prove_claim_2 (H₁ × H₂) G
  have hcard_q : Nat.card (Quotient (doubleCosetSetoid G H₁ H₂)) =
      Nat.card (MulAction.orbitRel.Quotient (H₁ × H₂) G) := Nat.card_congr hequiv
  have hcard_prod : (Fintype.card (H₁ × H₂) : ℚ) = (Nat.card H₁ : ℚ) * (Nat.card H₂ : ℚ) := by
    simp [Fintype.card_prod, Nat.card_eq_fintype_card]
  have hpart1 : (Nat.card (Quotient (doubleCosetSetoid G H₁ H₂)) : ℚ) =
      (1 / ((Nat.card H₁ : ℚ) * (Nat.card H₂ : ℚ))) *
        ∑ h₁ : H₁, ∑ h₂ : H₂, ∑ g : G, gDelta ((h₁ : G) * g * (h₂ : G) * g⁻¹) := by
    rw [hcard_q, hburn, hcard_prod]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [← Equiv.sum_comp (Equiv.inv H₂)]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, sum_gDelta_eq_card]
    congr 1
    congr 1
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, MulAction.mem_fixedBy, Equiv.inv_apply]
    change (h₁ : G) * g * (h₂⁻¹ : H₂).1⁻¹ = g ↔ (h₁ : G) * g * (h₂ : G) * g⁻¹ = 1
    simp only [Subgroup.coe_inv, inv_inv]
    constructor <;> intro h
    · rw [h, mul_inv_cancel]
    · calc (h₁ : G) * g * (h₂ : G) = ((h₁ : G) * g * (h₂ : G) * g⁻¹) * g := by group
        _ = 1 * g := by rw [h]
        _ = g := one_mul g
  refine ⟨hpart1, ?_⟩
  rw [hpart1]
  congr 1
  have hinner : ∀ (h₁ : H₁) (h₂ : H₂),
      ∑ g : G, gDelta ((h₁ : G) * g * (h₂ : G) * g⁻¹) =
        if ConjClasses.mk (h₁ : G) = ConjClasses.mk (h₂⁻¹ : G) then
          (Fintype.card G : ℚ) / (Nat.card {g : G // ConjClasses.mk g = ConjClasses.mk (h₁ : G)} : ℚ)
        else 0 := by
    intro h₁ h₂
    rw [sum_gDelta_eq_card]
    have hcond : ∀ g : G, (h₁ : G) * g * (h₂ : G) * g⁻¹ = 1 ↔ g * (h₂⁻¹ : G) * g⁻¹ = (h₁ : G) := fun g => by
      constructor <;> intro h
      · calc g * (h₂ : G)⁻¹ * g⁻¹ = ((h₁ : G) * g * (h₂ : G) * g⁻¹)⁻¹ * (h₁ : G) := by group
          _ = 1⁻¹ * (h₁ : G) := by rw [h]
          _ = (h₁ : G) := by simp
      · rw [← h]
        group
    split_ifs with hconj
    · have hisc : IsConj (h₂⁻¹ : G) (h₁ : G) := by
        have := ConjClasses.mk_eq_mk_iff_isConj.mp hconj.symm
        exact this
      obtain ⟨g₀, hg₀⟩ := isConj_iff.mp hisc
      have hbij : (Finset.univ.filter (fun g : G => (h₁ : G) * g * (h₂ : G) * g⁻¹ = 1)).card =
          (Finset.univ.filter (fun g : G => g * (h₁ : G) * g⁻¹ = (h₁ : G))).card := by
        apply Finset.card_bij (fun g _ => g * g₀⁻¹)
        · intro g hg
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
          have hg' := (hcond g).mp hg
          calc (g * g₀⁻¹) * (h₁ : G) * (g * g₀⁻¹)⁻¹
              = g * (g₀⁻¹ * (g₀ * (h₂ : G)⁻¹ * g₀⁻¹) * g₀) * g⁻¹ := by rw [← hg₀]; group
            _ = g * (h₂ : G)⁻¹ * g⁻¹ := by group
            _ = (h₁ : G) := hg'
        · intro a _ b _ hab
          exact mul_right_cancel hab
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          refine ⟨y * g₀, ?_, by group⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hcond]
          calc (y * g₀) * (h₂ : G)⁻¹ * (y * g₀)⁻¹
              = y * (g₀ * (h₂ : G)⁻¹ * g₀⁻¹) * y⁻¹ := by group
            _ = y * (h₁ : G) * y⁻¹ := by rw [hg₀]
            _ = (h₁ : G) := hy
      rw [hbij]
      have horbstab := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) (h₁ : G)
      have horb_eq : Fintype.card (MulAction.orbit (ConjAct G) (h₁ : G)) =
          Nat.card {g : G // ConjClasses.mk g = ConjClasses.mk (h₁ : G)} := by
        rw [Nat.card_eq_fintype_card]
        refine Fintype.card_congr (Equiv.subtypeEquivRight fun g => ?_)
        simp only [ConjAct.mem_orbit_conjAct, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm]
      have hstab_eq : Fintype.card (MulAction.stabilizer (ConjAct G) (h₁ : G)) =
          (Finset.univ.filter (fun g : G => g * (h₁ : G) * g⁻¹ = (h₁ : G))).card := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun x => ⟨ConjAct.ofConjAct x.1, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hx := x.2
              rw [MulAction.mem_stabilizer_iff, ConjAct.smul_def] at hx
              exact hx⟩
            invFun := fun y => ⟨ConjAct.toConjAct y.1, by
              rw [MulAction.mem_stabilizer_iff, ConjAct.smul_def]
              exact (Finset.mem_filter.mp y.2).2⟩
            left_inv := fun x => by ext; simp
            right_inv := fun y => by ext; simp }
      rw [horb_eq, hstab_eq, ConjAct.card] at horbstab
      have horb_pos : (0 : ℚ) < (Nat.card {g : G // ConjClasses.mk g = ConjClasses.mk (h₁ : G)} : ℚ) := by
        have hne : Nonempty {g : G // ConjClasses.mk g = ConjClasses.mk (h₁ : G)} := ⟨⟨h₁, rfl⟩⟩
        have : 0 < Nat.card {g : G // ConjClasses.mk g = ConjClasses.mk (h₁ : G)} := Nat.card_pos
        exact_mod_cast this
      have horbstab_q : (Nat.card {g : G // ConjClasses.mk g = ConjClasses.mk (h₁ : G)} : ℚ) *
          ((Finset.univ.filter (fun g : G => g * (h₁ : G) * g⁻¹ = (h₁ : G))).card : ℚ) =
          (Fintype.card G : ℚ) := by exact_mod_cast horbstab
      exact (eq_div_iff horb_pos.ne').mpr (by linarith)
    · have hempty : Finset.univ.filter (fun g : G => (h₁ : G) * g * (h₂ : G) * g⁻¹ = 1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro g _ hg
        have hg' := (hcond g).mp hg
        apply hconj
        rw [ConjClasses.mk_eq_mk_iff_isConj]
        exact (isConj_iff.mpr ⟨g, hg'⟩).symm
      rw [hempty, Finset.card_empty, Nat.cast_zero]
  simp_rw [hinner]
  have hsum_split :
      (∑ h₁ : H₁, ∑ h₂ : H₂,
        if ConjClasses.mk (h₁ : G) = ConjClasses.mk (h₂⁻¹ : G) then
          (Fintype.card G : ℚ) / (Nat.card {g : G // ConjClasses.mk g = ConjClasses.mk (h₁ : G)} : ℚ)
        else 0) =
      ∑ C : ConjClasses G,
        ∑ h₁ : H₁, if ConjClasses.mk (h₁ : G) = C then
          ∑ h₂ : H₂, if ConjClasses.mk (h₂⁻¹ : G) = C then
            (Fintype.card G : ℚ) / (Nat.card {g : G // ConjClasses.mk g = C} : ℚ)
          else 0
        else 0 := by
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.sum_ite_eq Finset.univ (ConjClasses.mk (h₁ : G))]
    simp only [Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    by_cases h : ConjClasses.mk (h₁ : G) = ConjClasses.mk (h₂⁻¹ : G)
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hsum_split]
  refine Finset.sum_congr rfl fun C _ => ?_
  have h2sum :
      (∑ h₂ : H₂, if ConjClasses.mk (h₂⁻¹ : G) = C then
        (Fintype.card G : ℚ) / (Nat.card {g : G // ConjClasses.mk g = C} : ℚ)
      else 0) =
      (Nat.card {h : H₂ // ConjClasses.mk (h : G) = C} : ℚ) *
        ((Fintype.card G : ℚ) / (Nat.card {g : G // ConjClasses.mk g = C} : ℚ)) := by
    rw [← Equiv.sum_comp (Equiv.inv H₂)]
    simp only [Equiv.inv_apply, Subgroup.coe_inv, inv_inv, Finset.sum_ite, Finset.sum_const,
      mul_zero, add_zero, nsmul_eq_mul]
    congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [h2sum]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, ← mul_assoc]
  congr 2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem prove_claim_5 : claim_5 := by
  intro d n hd
  classical
  have h4 := (prove_claim_4 (Fin d → Equiv.Perm (Fin n)) (diagSubgroup d n) (diagSubgroup d n)).1
  have hcard_diag : Nat.card (diagSubgroup d n) = n.factorial := by
    have heq : diagSubgroup d n ≃ Equiv.Perm (Fin n) :=
      { toFun := fun f => f.1 ⟨0, by omega⟩
        invFun := fun g => ⟨fun _ => g, ⟨g, fun _ => rfl⟩⟩
        left_inv := fun f => by
          ext i
          rcases f.2 with ⟨g, hg⟩
          simp [hg]
        right_inv := fun _ => rfl }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hsum_diag :
      (∑ h₁ : diagSubgroup d n, ∑ h₂ : diagSubgroup d n,
        ∑ σ : Fin d → Equiv.Perm (Fin n),
          gDelta ((h₁ : Fin d → Equiv.Perm (Fin n)) * σ * (h₂ : Fin d → Equiv.Perm (Fin n)) * σ⁻¹)) =
      ∑ γ₁ : Equiv.Perm (Fin n), ∑ γ₂ : Equiv.Perm (Fin n),
        ∏ _k : Fin d, ∑ σ : Equiv.Perm (Fin n), gDelta (γ₁ * σ * γ₂ * σ⁻¹) := by
    let e : Equiv.Perm (Fin n) ≃ diagSubgroup d n :=
      { toFun := fun g => ⟨fun _ => g, ⟨g, fun _ => rfl⟩⟩
        invFun := fun f => f.1 ⟨0, by omega⟩
        left_inv := fun _ => rfl
        right_inv := fun f => by
          ext i
          rcases f.2 with ⟨g, hg⟩
          simp [hg] }
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun γ₁ _ => ?_
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun γ₂ _ => ?_
    have hprod : ∀ σ : Fin d → Equiv.Perm (Fin n),
        gDelta ((e γ₁ : Fin d → Equiv.Perm (Fin n)) * σ * (e γ₂ : Fin d → Equiv.Perm (Fin n)) * σ⁻¹) =
        ∏ k : Fin d, gDelta (γ₁ * σ k * γ₂ * (σ k)⁻¹) := fun σ => by
      unfold gDelta
      by_cases hall : ∀ k : Fin d, γ₁ * σ k * γ₂ * (σ k)⁻¹ = 1
      · have heq1 : (e γ₁ : Fin d → Equiv.Perm (Fin n)) * σ * (e γ₂ : Fin d → Equiv.Perm (Fin n)) * σ⁻¹ = 1 :=
          funext hall
        rw [if_pos heq1]
        exact (Finset.prod_eq_one fun k _ => if_pos (hall k)).symm
      · have hne1 : (e γ₁ : Fin d → Equiv.Perm (Fin n)) * σ * (e γ₂ : Fin d → Equiv.Perm (Fin n)) * σ⁻¹ ≠ 1 := by
          intro h1
          apply hall
          intro k
          have hk := congrFun h1 k
          exact hk
        rw [if_neg hne1]
        push Not at hall
        rcases hall with ⟨k₀, hk₀⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ k₀) (if_neg hk₀)).symm
    simp_rw [hprod]
    rw [Fintype.prod_sum]
  have hsingle : ∀ γ₁ γ₂ : Equiv.Perm (Fin n),
      ∑ σ : Equiv.Perm (Fin n), gDelta (γ₁ * σ * γ₂ * σ⁻¹) =
        if permPartition γ₁ = permPartition γ₂ then (symP n (permPartition γ₁) : ℚ) else 0 := by
    intro γ₁ γ₂
    by_cases hp : permPartition γ₁ = permPartition γ₂
    · rw [if_pos hp]
      have hconj : ∃ τ : Equiv.Perm (Fin n), γ₂⁻¹ = τ * γ₁ * τ⁻¹ := by
        rw [← prove_claim_1, permPartition_inv, hp]
      rcases hconj with ⟨τ, hτ⟩
      rw [← Equiv.sum_comp (Equiv.mulRight τ⁻¹)]
      have hrew : ∀ σ : Equiv.Perm (Fin n),
          gDelta (γ₁ * (σ * τ⁻¹) * γ₂ * (σ * τ⁻¹)⁻¹) = gDelta (γ₁ * σ * γ₁⁻¹ * σ⁻¹) := fun σ => by
        have hγ₂ : γ₂ = τ * γ₁⁻¹ * τ⁻¹ := by
          have := congrArg Inv.inv hτ
          simpa [mul_assoc] using this
        rw [hγ₂]
        have heq : γ₁ * (σ * τ⁻¹) * (τ * γ₁⁻¹ * τ⁻¹) * (σ * τ⁻¹)⁻¹ = γ₁ * σ * γ₁⁻¹ * σ⁻¹ := by group
        rw [heq]
      simp_rw [Equiv.coe_mulRight, hrew]
      exact sum_gDelta_comm_eq_symP γ₁
    · rw [if_neg hp]
      apply Finset.sum_eq_zero
      intro σ _
      unfold gDelta
      rw [if_neg]
      intro h1
      apply hp
      have hγ₂' : γ₂ = σ⁻¹ * γ₁⁻¹ * σ := by
        calc γ₂ = σ⁻¹ * γ₁⁻¹ * (γ₁ * σ * γ₂ * σ⁻¹) * σ := by group
          _ = σ⁻¹ * γ₁⁻¹ * 1 * σ := by rw [h1]
          _ = σ⁻¹ * γ₁⁻¹ * σ := by group
      rw [hγ₂']
      have hcj := permPartition_conj γ₁⁻¹ σ⁻¹
      rw [inv_inv, permPartition_inv] at hcj
      exact hcj.symm
  have hZ : (Z_colored d n : ℚ) = ∑ p : Nat.Partition n, ((symP n p : ℚ) ^ (d - 2)) := by
    unfold Z_colored
    rw [h4, hcard_diag, hsum_diag]
    simp_rw [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow_ite : ∀ γ₁ γ₂ : Equiv.Perm (Fin n),
        (if permPartition γ₁ = permPartition γ₂ then (symP n (permPartition γ₁) : ℚ) else 0) ^ d =
        if permPartition γ₁ = permPartition γ₂ then (symP n (permPartition γ₁) : ℚ) ^ d else 0 := fun γ₁ γ₂ => by
      split_ifs
      · rfl
      · exact zero_pow (by omega)
    simp_rw [hpow_ite]
    have hsum_part :
        (∑ γ₁ : Equiv.Perm (Fin n), ∑ γ₂ : Equiv.Perm (Fin n),
          if permPartition γ₁ = permPartition γ₂ then (symP n (permPartition γ₁) : ℚ) ^ d else 0) =
        ∑ p : Nat.Partition n,
          ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permPartition σ = p)).card : ℚ) ^ 2 *
            (symP n p : ℚ) ^ d := by
      have hgrp : ∀ f : Equiv.Perm (Fin n) → ℚ,
          ∑ γ : Equiv.Perm (Fin n), f γ =
          ∑ p : Nat.Partition n, ∑ γ ∈ Finset.univ.filter (fun σ => permPartition σ = p), f γ := fun f => by
        rw [← Finset.sum_fiberwise_of_maps_to (g := permPartition) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      rw [hgrp]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hinner : ∀ γ₁ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permPartition σ = p),
          (∑ γ₂ : Equiv.Perm (Fin n),
            if permPartition γ₁ = permPartition γ₂ then (symP n (permPartition γ₁) : ℚ) ^ d else 0) =
          ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permPartition σ = p)).card : ℚ) *
            (symP n p : ℚ) ^ d := fun γ₁ hγ₁ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ₁
        rw [hγ₁]
        simp only [eq_comm (a := p), Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
          mul_zero, add_zero, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]
    rw [hsum_part, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hc := (prove_claim_3 n p).1
    have hfact_ne : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hsym_ne : (symP n p : ℚ) ≠ 0 := by exact_mod_cast (symP_pos n p).ne'
    have hd_split : d = (d - 2) + 2 := by omega
    rw [hc]
    conv_lhs => rw [hd_split, pow_add]
    field_simp [hfact_ne, hsym_ne]
  exact_mod_cast hZ

theorem prove_claim_6 : claim_6 := by
  intro n
  classical
  have h4 := (prove_claim_4 (Fin 3 → Equiv.Perm (Fin n)) (diagSubgroup 3 n) (diagSubgroup 3 n)).1
  have hcard_diag : Nat.card (diagSubgroup 3 n) = n.factorial := by
    have heq : diagSubgroup 3 n ≃ Equiv.Perm (Fin n) :=
      { toFun := fun f => f.1 0
        invFun := fun g => ⟨fun _ => g, ⟨g, fun _ => rfl⟩⟩
        left_inv := fun f => by ext i; rcases f.2 with ⟨g, hg⟩; simp [hg]
        right_inv := fun _ => rfl }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hp1 : (Z_colored 3 n : ℚ) =
      (1 / ((n.factorial : ℚ) ^ 2)) *
        ∑ γ₁ : Equiv.Perm (Fin n), ∑ γ₂ : Equiv.Perm (Fin n),
          ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n), ∑ σ₃ : Equiv.Perm (Fin n),
            gDelta (γ₁ * σ₁ * γ₂ * σ₁⁻¹) * gDelta (γ₁ * σ₂ * γ₂ * σ₂⁻¹) *
              gDelta (γ₁ * σ₃ * γ₂ * σ₃⁻¹) := by
    unfold Z_colored
    rw [h4, hcard_diag, ← sq]
    congr 1
    let e : Equiv.Perm (Fin n) ≃ diagSubgroup 3 n :=
      { toFun := fun g => ⟨fun _ => g, ⟨g, fun _ => rfl⟩⟩
        invFun := fun f => f.1 0
        left_inv := fun _ => rfl
        right_inv := fun f => by ext i; rcases f.2 with ⟨g, hg⟩; simp [hg] }
    let e3 : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ≃
        (Fin 3 → Equiv.Perm (Fin n)) :=
      { toFun := fun t i => match i with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2
        invFun := fun f => (f 0, f 1, f 2)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun f => by ext i; fin_cases i <;> rfl }
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun γ₁ _ => ?_
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun γ₂ _ => ?_
    rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ₁ _ => Finset.sum_congr rfl fun σ₂ _ =>
      Finset.sum_congr rfl fun σ₃ _ => ?_
    unfold gDelta
    have hiff : (e γ₁ : Fin 3 → Equiv.Perm (Fin n)) * e3 (σ₁, σ₂, σ₃) *
        (e γ₂ : Fin 3 → Equiv.Perm (Fin n)) * (e3 (σ₁, σ₂, σ₃))⁻¹ = 1 ↔
        γ₁ * σ₁ * γ₂ * σ₁⁻¹ = 1 ∧ γ₁ * σ₂ * γ₂ * σ₂⁻¹ = 1 ∧ γ₁ * σ₃ * γ₂ * σ₃⁻¹ = 1 := by
      constructor
      · intro h
        exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
      · rintro ⟨h0, h1, h2⟩
        funext i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
    split_ifs with h h1 h2 h3 <;> simp_all
  have hp2 : (Z_colored 3 n : ℚ) =
      (1 / (n.factorial : ℚ)) *
        ∑ γ : Equiv.Perm (Fin n), ∑ τ₁ : Equiv.Perm (Fin n), ∑ τ₂ : Equiv.Perm (Fin n),
          gDelta (γ * τ₁ * γ⁻¹ * τ₁⁻¹) * gDelta (γ * τ₂ * γ⁻¹ * τ₂⁻¹) := by
    rw [hp1]
    have hfact_ne : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hsum :
        (∑ γ₁ : Equiv.Perm (Fin n), ∑ γ₂ : Equiv.Perm (Fin n),
          ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n), ∑ σ₃ : Equiv.Perm (Fin n),
            gDelta (γ₁ * σ₁ * γ₂ * σ₁⁻¹) * gDelta (γ₁ * σ₂ * γ₂ * σ₂⁻¹) *
              gDelta (γ₁ * σ₃ * γ₂ * σ₃⁻¹)) =
        (n.factorial : ℚ) *
          ∑ γ : Equiv.Perm (Fin n), ∑ τ₁ : Equiv.Perm (Fin n), ∑ τ₂ : Equiv.Perm (Fin n),
            gDelta (γ * τ₁ * γ⁻¹ * τ₁⁻¹) * gDelta (γ * τ₂ * γ⁻¹ * τ₂⁻¹) := by
      rw [Finset.sum_comm]
      calc
        (∑ γ₂ : Equiv.Perm (Fin n), ∑ γ₁ : Equiv.Perm (Fin n),
          ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n), ∑ σ₃ : Equiv.Perm (Fin n),
            gDelta (γ₁ * σ₁ * γ₂ * σ₁⁻¹) * gDelta (γ₁ * σ₂ * γ₂ * σ₂⁻¹) *
              gDelta (γ₁ * σ₃ * γ₂ * σ₃⁻¹))
            = ∑ γ₂ : Equiv.Perm (Fin n), ∑ σ₁ : Equiv.Perm (Fin n),
                ∑ γ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n), ∑ σ₃ : Equiv.Perm (Fin n),
                  gDelta (γ₁ * σ₁ * γ₂ * σ₁⁻¹) * gDelta (γ₁ * σ₂ * γ₂ * σ₂⁻¹) *
                    gDelta (γ₁ * σ₃ * γ₂ * σ₃⁻¹) := by
              refine Finset.sum_congr rfl fun γ₂ _ => Finset.sum_comm
        _ = ∑ γ₂ : Equiv.Perm (Fin n), ∑ σ₁ : Equiv.Perm (Fin n),
              ∑ τ₁ : Equiv.Perm (Fin n), ∑ τ₂ : Equiv.Perm (Fin n),
                gDelta (γ₂ * τ₁ * γ₂⁻¹ * τ₁⁻¹) * gDelta (γ₂ * τ₂ * γ₂⁻¹ * τ₂⁻¹) := by
              refine Finset.sum_congr rfl fun γ₂ _ => Finset.sum_congr rfl fun σ₁ _ => ?_
              have hγ₁ : ∀ γ₁ : Equiv.Perm (Fin n),
                  (∑ σ₂ : Equiv.Perm (Fin n), ∑ σ₃ : Equiv.Perm (Fin n),
                    gDelta (γ₁ * σ₁ * γ₂ * σ₁⁻¹) * gDelta (γ₁ * σ₂ * γ₂ * σ₂⁻¹) *
                      gDelta (γ₁ * σ₃ * γ₂ * σ₃⁻¹)) =
                  if γ₁ = σ₁ * γ₂⁻¹ * σ₁⁻¹ then
                    ∑ τ₁ : Equiv.Perm (Fin n), ∑ τ₂ : Equiv.Perm (Fin n),
                      gDelta (γ₂ * τ₁ * γ₂⁻¹ * τ₁⁻¹) * gDelta (γ₂ * τ₂ * γ₂⁻¹ * τ₂⁻¹)
                  else 0 := fun γ₁ => by
                by_cases h : γ₁ = σ₁ * γ₂⁻¹ * σ₁⁻¹
                · subst h
                  rw [if_pos rfl]
                  rw [← Equiv.sum_comp (Equiv.mulLeft σ₁)]
                  refine Finset.sum_congr rfl fun τ₁ _ => ?_
                  rw [← Equiv.sum_comp (Equiv.mulLeft σ₁)]
                  refine Finset.sum_congr rfl fun τ₂ _ => ?_
                  have h0 : σ₁ * γ₂⁻¹ * σ₁⁻¹ * σ₁ * γ₂ * σ₁⁻¹ = 1 := by group
                  have h1 : gDelta (σ₁ * γ₂⁻¹ * σ₁⁻¹ * (σ₁ * τ₁) * γ₂ * (σ₁ * τ₁)⁻¹) =
                      gDelta (γ₂ * τ₁ * γ₂⁻¹ * τ₁⁻¹) := by
                    have heq : σ₁ * γ₂⁻¹ * σ₁⁻¹ * (σ₁ * τ₁) * γ₂ * (σ₁ * τ₁)⁻¹ =
                        σ₁ * (γ₂⁻¹ * τ₁ * γ₂ * τ₁⁻¹) * σ₁⁻¹ := by group
                    rw [heq, gDelta_conj]
                    unfold gDelta
                    have hiff : γ₂⁻¹ * τ₁ * γ₂ * τ₁⁻¹ = 1 ↔ γ₂ * τ₁ * γ₂⁻¹ * τ₁⁻¹ = 1 := by
                      constructor <;> intro h
                      · have hcomm : τ₁ * γ₂ = γ₂ * τ₁ := by
                          calc τ₁ * γ₂ = γ₂ * (γ₂⁻¹ * τ₁ * γ₂ * τ₁⁻¹) * τ₁ := by group
                            _ = γ₂ * 1 * τ₁ := by rw [h]
                            _ = γ₂ * τ₁ := by simp
                        calc γ₂ * τ₁ * γ₂⁻¹ * τ₁⁻¹ = (τ₁ * γ₂) * γ₂⁻¹ * τ₁⁻¹ := by rw [← hcomm]
                          _ = 1 := by group
                      · have hcomm : γ₂ * τ₁ = τ₁ * γ₂ := by
                          calc γ₂ * τ₁ = (γ₂ * τ₁ * γ₂⁻¹ * τ₁⁻¹) * (τ₁ * γ₂) := by group
                            _ = 1 * (τ₁ * γ₂) := by rw [h]
                            _ = τ₁ * γ₂ := one_mul _
                        calc γ₂⁻¹ * τ₁ * γ₂ * τ₁⁻¹ = γ₂⁻¹ * (γ₂ * τ₁) * τ₁⁻¹ := by rw [← mul_assoc γ₂⁻¹, mul_assoc γ₂⁻¹ τ₁ γ₂, ← hcomm]; group
                          _ = 1 := by group
                    simp [hiff]
                  have h2 : gDelta (σ₁ * γ₂⁻¹ * σ₁⁻¹ * (σ₁ * τ₂) * γ₂ * (σ₁ * τ₂)⁻¹) =
                      gDelta (γ₂ * τ₂ * γ₂⁻¹ * τ₂⁻¹) := by
                    have heq : σ₁ * γ₂⁻¹ * σ₁⁻¹ * (σ₁ * τ₂) * γ₂ * (σ₁ * τ₂)⁻¹ =
                        σ₁ * (γ₂⁻¹ * τ₂ * γ₂ * τ₂⁻¹) * σ₁⁻¹ := by group
                    rw [heq, gDelta_conj]
                    unfold gDelta
                    have hiff : γ₂⁻¹ * τ₂ * γ₂ * τ₂⁻¹ = 1 ↔ γ₂ * τ₂ * γ₂⁻¹ * τ₂⁻¹ = 1 := by
                      constructor <;> intro h
                      · have hcomm : τ₂ * γ₂ = γ₂ * τ₂ := by
                          calc τ₂ * γ₂ = γ₂ * (γ₂⁻¹ * τ₂ * γ₂ * τ₂⁻¹) * τ₂ := by group
                            _ = γ₂ * 1 * τ₂ := by rw [h]
                            _ = γ₂ * τ₂ := by simp
                        calc γ₂ * τ₂ * γ₂⁻¹ * τ₂⁻¹ = (τ₂ * γ₂) * γ₂⁻¹ * τ₂⁻¹ := by rw [← hcomm]
                          _ = 1 := by group
                      · have hcomm : γ₂ * τ₂ = τ₂ * γ₂ := by
                          calc γ₂ * τ₂ = (γ₂ * τ₂ * γ₂⁻¹ * τ₂⁻¹) * (τ₂ * γ₂) := by group
                            _ = 1 * (τ₂ * γ₂) := by rw [h]
                            _ = τ₂ * γ₂ := one_mul _
                        calc γ₂⁻¹ * τ₂ * γ₂ * τ₂⁻¹ = γ₂⁻¹ * (γ₂ * τ₂) * τ₂⁻¹ := by rw [← mul_assoc γ₂⁻¹, mul_assoc γ₂⁻¹ τ₂ γ₂, ← hcomm]; group
                          _ = 1 := by group
                    simp [hiff]
                  simp only [Equiv.coe_mulLeft, h1, h2]
                  rw [show gDelta (σ₁ * γ₂⁻¹ * σ₁⁻¹ * σ₁ * γ₂ * σ₁⁻¹) = 1 by simp [gDelta, h0], one_mul]
                · rw [if_neg h]
                  apply Finset.sum_eq_zero
                  intro σ₂ _
                  apply Finset.sum_eq_zero
                  intro σ₃ _
                  have hne : γ₁ * σ₁ * γ₂ * σ₁⁻¹ ≠ 1 := by
                    intro h1
                    apply h
                    calc γ₁ = (γ₁ * σ₁ * γ₂ * σ₁⁻¹) * (σ₁ * γ₂⁻¹ * σ₁⁻¹) := by group
                      _ = 1 * (σ₁ * γ₂⁻¹ * σ₁⁻¹) := by rw [h1]
                      _ = σ₁ * γ₂⁻¹ * σ₁⁻¹ := one_mul _
                  simp [gDelta, hne]
              simp_rw [hγ₁]
              simp
        _ = (n.factorial : ℚ) *
              ∑ γ : Equiv.Perm (Fin n), ∑ τ₁ : Equiv.Perm (Fin n), ∑ τ₂ : Equiv.Perm (Fin n),
                gDelta (γ * τ₁ * γ⁻¹ * τ₁⁻¹) * gDelta (γ * τ₂ * γ⁻¹ * τ₂⁻¹) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun γ _ => ?_
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum]
    field_simp [hfact_ne]
  have hp3 : (Z_colored 3 n : ℚ) =
      (1 / (n.factorial : ℚ)) *
        ∑ γ : Equiv.Perm (Fin n),
          ∑ τ₀ : Equiv.Perm (Fin n), ∑ τ₁ : Equiv.Perm (Fin n), ∑ τ₂ : Equiv.Perm (Fin n),
            gDelta (γ * τ₀ * γ⁻¹ * τ₀⁻¹) * gDelta (γ * τ₁ * γ⁻¹ * τ₁⁻¹) *
              gDelta (γ * τ₂ * γ⁻¹ * τ₂⁻¹) * gDelta (τ₀ * τ₁ * τ₂) := by
    rw [hp2]
    congr 1
    refine Finset.sum_congr rfl fun γ _ => ?_
    calc
      (∑ τ₁ : Equiv.Perm (Fin n), ∑ τ₂ : Equiv.Perm (Fin n),
        gDelta (γ * τ₁ * γ⁻¹ * τ₁⁻¹) * gDelta (γ * τ₂ * γ⁻¹ * τ₂⁻¹))
          = ∑ τ₁ : Equiv.Perm (Fin n), ∑ τ₂ : Equiv.Perm (Fin n),
              ∑ τ₀ : Equiv.Perm (Fin n),
                gDelta (γ * τ₀ * γ⁻¹ * τ₀⁻¹) * gDelta (γ * τ₁ * γ⁻¹ * τ₁⁻¹) *
                  gDelta (γ * τ₂ * γ⁻¹ * τ₂⁻¹) * gDelta (τ₀ * τ₁ * τ₂) := by
            refine Finset.sum_congr rfl fun τ₁ _ => Finset.sum_congr rfl fun τ₂ _ => ?_
            have hτ₀ : ∀ τ₀ : Equiv.Perm (Fin n),
                gDelta (γ * τ₀ * γ⁻¹ * τ₀⁻¹) * gDelta (γ * τ₁ * γ⁻¹ * τ₁⁻¹) *
                  gDelta (γ * τ₂ * γ⁻¹ * τ₂⁻¹) * gDelta (τ₀ * τ₁ * τ₂) =
                if τ₀ = (τ₁ * τ₂)⁻¹ then
                  gDelta (γ * τ₁ * γ⁻¹ * τ₁⁻¹) * gDelta (γ * τ₂ * γ⁻¹ * τ₂⁻¹)
                else 0 := fun τ₀ => by
              by_cases h : τ₀ = (τ₁ * τ₂)⁻¹
              · subst h
                rw [if_pos rfl]
                have hprod1 : (τ₁ * τ₂)⁻¹ * τ₁ * τ₂ = 1 := by group
                have hd1 : gDelta ((τ₁ * τ₂)⁻¹ * τ₁ * τ₂) = 1 := by simp [gDelta, hprod1]
                rw [hd1, mul_one]
                by_cases hc1 : γ * τ₁ * γ⁻¹ * τ₁⁻¹ = 1
                · by_cases hc2 : γ * τ₂ * γ⁻¹ * τ₂⁻¹ = 1
                  · have hγ1 : γ * τ₁ * γ⁻¹ = τ₁ := by
                      calc γ * τ₁ * γ⁻¹ = (γ * τ₁ * γ⁻¹ * τ₁⁻¹) * τ₁ := by group
                        _ = 1 * τ₁ := by rw [hc1]
                        _ = τ₁ := one_mul _
                    have hγ2 : γ * τ₂ * γ⁻¹ = τ₂ := by
                      calc γ * τ₂ * γ⁻¹ = (γ * τ₂ * γ⁻¹ * τ₂⁻¹) * τ₂ := by group
                        _ = 1 * τ₂ := by rw [hc2]
                        _ = τ₂ := one_mul _
                    have hc0 : γ * (τ₁ * τ₂)⁻¹ * γ⁻¹ * ((τ₁ * τ₂)⁻¹)⁻¹ = 1 := by
                      have hγ12 : γ * (τ₁ * τ₂) * γ⁻¹ = τ₁ * τ₂ := by
                        calc γ * (τ₁ * τ₂) * γ⁻¹ = (γ * τ₁ * γ⁻¹) * (γ * τ₂ * γ⁻¹) := by group
                          _ = τ₁ * τ₂ := by rw [hγ1, hγ2]
                      have hγ12i : γ * (τ₁ * τ₂)⁻¹ * γ⁻¹ = (τ₁ * τ₂)⁻¹ := by
                        have := congrArg Inv.inv hγ12
                        simpa [mul_assoc] using this
                      rw [hγ12i, mul_inv_cancel]
                    simp only [gDelta, hc0, hc1, hc2, ↓reduceIte, mul_one]
                  · simp only [gDelta, hc2, ↓reduceIte, mul_zero]
                · simp only [gDelta, hc1, ↓reduceIte, mul_zero, zero_mul]
              · rw [if_neg h]
                have hne : τ₀ * τ₁ * τ₂ ≠ 1 := by
                  intro h1
                  apply h
                  calc τ₀ = (τ₀ * τ₁ * τ₂) * (τ₁ * τ₂)⁻¹ := by group
                    _ = 1 * (τ₁ * τ₂)⁻¹ := by rw [h1]
                    _ = (τ₁ * τ₂)⁻¹ := one_mul _
                simp only [gDelta, hne, ↓reduceIte, mul_zero]
            simp_rw [hτ₀]
            simp
      _ = ∑ τ₁ : Equiv.Perm (Fin n), ∑ τ₀ : Equiv.Perm (Fin n), ∑ τ₂ : Equiv.Perm (Fin n),
            gDelta (γ * τ₀ * γ⁻¹ * τ₀⁻¹) * gDelta (γ * τ₁ * γ⁻¹ * τ₁⁻¹) *
              gDelta (γ * τ₂ * γ⁻¹ * τ₂⁻¹) * gDelta (τ₀ * τ₁ * τ₂) := by
            refine Finset.sum_congr rfl fun τ₁ _ => Finset.sum_comm
      _ = ∑ τ₀ : Equiv.Perm (Fin n), ∑ τ₁ : Equiv.Perm (Fin n), ∑ τ₂ : Equiv.Perm (Fin n),
            gDelta (γ * τ₀ * γ⁻¹ * τ₀⁻¹) * gDelta (γ * τ₁ * γ⁻¹ * τ₁⁻¹) *
              gDelta (γ * τ₂ * γ⁻¹ * τ₂⁻¹) * gDelta (τ₀ * τ₁ * τ₂) := Finset.sum_comm
  have hp4 : Z_colored 3 n = Nat.card (Quotient (conjTripleSetoid n)) := by
    let T := {t : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n) // t.1 * t.2.1 * t.2.2 = 1}
    have hTeq : TripleOne n = T := rfl
    let act : MulAction (Equiv.Perm (Fin n)) T :=
      { smul := fun γ t =>
          ⟨(γ * t.1.1 * γ⁻¹, γ * t.1.2.1 * γ⁻¹, γ * t.1.2.2 * γ⁻¹), by
            calc γ * t.1.1 * γ⁻¹ * (γ * t.1.2.1 * γ⁻¹) * (γ * t.1.2.2 * γ⁻¹)
                = γ * (t.1.1 * t.1.2.1 * t.1.2.2) * γ⁻¹ := by group
              _ = γ * 1 * γ⁻¹ := by rw [t.2]
              _ = 1 := by group⟩
        one_smul := fun t => by
          apply Subtype.ext
          change (1 * t.1.1 * 1⁻¹, 1 * t.1.2.1 * 1⁻¹, 1 * t.1.2.2 * 1⁻¹) = t.1
          simp
        mul_smul := fun γ₁ γ₂ t => by
          apply Subtype.ext
          change ((γ₁ * γ₂) * t.1.1 * (γ₁ * γ₂)⁻¹, (γ₁ * γ₂) * t.1.2.1 * (γ₁ * γ₂)⁻¹,
            (γ₁ * γ₂) * t.1.2.2 * (γ₁ * γ₂)⁻¹) =
            (γ₁ * (γ₂ * t.1.1 * γ₂⁻¹) * γ₁⁻¹, γ₁ * (γ₂ * t.1.2.1 * γ₂⁻¹) * γ₁⁻¹,
            γ₁ * (γ₂ * t.1.2.2 * γ₂⁻¹) * γ₁⁻¹)
          refine Prod.ext (by group) (Prod.ext (by group) (by group)) }
    letI : MulAction (Equiv.Perm (Fin n)) T := act
    have hrel : ∀ t₁ t₂ : T,
        (conjTripleSetoid n).r t₁ t₂ ↔ (MulAction.orbitRel (Equiv.Perm (Fin n)) T).r t₁ t₂ :=
      fun t₁ t₂ => by
        constructor
        · rintro ⟨γ, h1, h2, h3⟩
          refine ⟨γ⁻¹, Subtype.ext ?_⟩
          change (γ⁻¹ * t₂.1.1 * (γ⁻¹)⁻¹, γ⁻¹ * t₂.1.2.1 * (γ⁻¹)⁻¹, γ⁻¹ * t₂.1.2.2 * (γ⁻¹)⁻¹) = t₁.1
          refine Prod.ext (by rw [h1]; group) (Prod.ext (by rw [h2]; group) (by rw [h3]; group))
        · rintro ⟨γ, hγ⟩
          refine ⟨γ⁻¹, ?_, ?_, ?_⟩
          · have h1 : γ * t₂.1.1 * γ⁻¹ = t₁.1.1 := congrArg (fun x => x.1.1) hγ
            rw [← h1]; group
          · have h2 : γ * t₂.1.2.1 * γ⁻¹ = t₁.1.2.1 := congrArg (fun x => x.1.2.1) hγ
            rw [← h2]; group
          · have h3 : γ * t₂.1.2.2 * γ⁻¹ = t₁.1.2.2 := congrArg (fun x => x.1.2.2) hγ
            rw [← h3]; group
    have heq : Quotient (conjTripleSetoid n) ≃
        MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) T :=
      { toFun := Quotient.lift (fun t => Quotient.mk _ t) (fun _ _ h => Quotient.sound ((hrel _ _).mp h))
        invFun := Quotient.lift (fun t => Quotient.mk _ t) (fun _ _ h => Quotient.sound ((hrel _ _).mpr h))
        left_inv := fun q => Quotient.inductionOn q fun _ => rfl
        right_inv := fun q => Quotient.inductionOn q fun _ => rfl }
    have hburn := prove_claim_2 (Equiv.Perm (Fin n)) T
    have hq : (Z_colored 3 n : ℚ) = (Nat.card (Quotient (conjTripleSetoid n)) : ℚ) := by
      rw [Nat.card_congr heq, hburn, hp3]
      simp only [Fintype.card_perm, Fintype.card_fin]
      congr 1
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hcard_eq :
          ((Finset.univ.filter (fun t : T => t ∈ MulAction.fixedBy T γ)).card : ℚ) =
          ∑ τ₀ : Equiv.Perm (Fin n), ∑ τ₁ : Equiv.Perm (Fin n), ∑ τ₂ : Equiv.Perm (Fin n),
            gDelta (γ * τ₀ * γ⁻¹ * τ₀⁻¹) * gDelta (γ * τ₁ * γ⁻¹ * τ₁⁻¹) *
              gDelta (γ * τ₂ * γ⁻¹ * τ₂⁻¹) * gDelta (τ₀ * τ₁ * τ₂) := by
        have hsub :
            (Finset.univ.filter (fun t : T => t ∈ MulAction.fixedBy T γ)).card =
            (Finset.univ.filter (fun t : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
              γ * t.1 * γ⁻¹ * t.1⁻¹ = 1 ∧ γ * t.2.1 * γ⁻¹ * t.2.1⁻¹ = 1 ∧
              γ * t.2.2 * γ⁻¹ * t.2.2⁻¹ = 1 ∧ t.1 * t.2.1 * t.2.2 = 1)).card := by
          apply Finset.card_bij (fun t _ => t.1)
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, MulAction.mem_fixedBy] at ht ⊢
            have h1 : γ * t.1.1 * γ⁻¹ = t.1.1 := congrArg (fun x => x.1.1) ht
            have h2 : γ * t.1.2.1 * γ⁻¹ = t.1.2.1 := congrArg (fun x => x.1.2.1) ht
            have h3 : γ * t.1.2.2 * γ⁻¹ = t.1.2.2 := congrArg (fun x => x.1.2.2) ht
            exact ⟨by rw [h1, mul_inv_cancel], by rw [h2, mul_inv_cancel], by rw [h3, mul_inv_cancel], t.2⟩
          · intro a _ b _ hab
            exact Subtype.ext hab
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            refine ⟨⟨y, hy.2.2.2⟩, ?_, rfl⟩
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [MulAction.mem_fixedBy]
            apply Subtype.ext
            change (γ * y.1 * γ⁻¹, γ * y.2.1 * γ⁻¹, γ * y.2.2 * γ⁻¹) = y
            refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · calc γ * y.1 * γ⁻¹ = (γ * y.1 * γ⁻¹ * y.1⁻¹) * y.1 := by group
                _ = 1 * y.1 := by rw [hy.1]
                _ = y.1 := one_mul _
            · calc γ * y.2.1 * γ⁻¹ = (γ * y.2.1 * γ⁻¹ * y.2.1⁻¹) * y.2.1 := by group
                _ = 1 * y.2.1 := by rw [hy.2.1]
                _ = y.2.1 := one_mul _
            · calc γ * y.2.2 * γ⁻¹ = (γ * y.2.2 * γ⁻¹ * y.2.2⁻¹) * y.2.2 := by group
                _ = 1 * y.2.2 := by rw [hy.2.2.1]
                _ = y.2.2 := one_mul _
        rw [hsub]
        have hgd4 : ∀ a b c d : Equiv.Perm (Fin n),
            gDelta a * gDelta b * gDelta c * gDelta d =
            if (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1) then (1 : ℚ) else 0 := fun a b c d => by
          by_cases ha : a = 1 <;> by_cases hb : b = 1 <;> by_cases hc : c = 1 <;> by_cases hd : d = 1 <;>
            simp [gDelta, ha, hb, hc, hd]
        have hsum_prod :
            (∑ τ₀ : Equiv.Perm (Fin n), ∑ τ₁ : Equiv.Perm (Fin n), ∑ τ₂ : Equiv.Perm (Fin n),
              gDelta (γ * τ₀ * γ⁻¹ * τ₀⁻¹) * gDelta (γ * τ₁ * γ⁻¹ * τ₁⁻¹) *
                gDelta (γ * τ₂ * γ⁻¹ * τ₂⁻¹) * gDelta (τ₀ * τ₁ * τ₂)) =
            ∑ t : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
              if (γ * t.1 * γ⁻¹ * t.1⁻¹ = 1 ∧ γ * t.2.1 * γ⁻¹ * t.2.1⁻¹ = 1 ∧
                  γ * t.2.2 * γ⁻¹ * t.2.2⁻¹ = 1 ∧ t.1 * t.2.1 * t.2.2 = 1) then (1 : ℚ) else 0 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun τ₀ _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun τ₁ _ => Finset.sum_congr rfl fun τ₂ _ => hgd4 _ _ _ _
        rw [hsum_prod, Finset.sum_boole]
      exact hcard_eq.symm
    exact_mod_cast hq
  exact ⟨hp1, hp2, hp3, hp4⟩

/-! ### Cycle-factorization helpers for Claims 7, 8, 9 -/

private def betaTerm (d n : ℕ) (β : Equiv.Perm (Fin d)) : ℚ :=
  ∑ γ₁ : Equiv.Perm (Fin n), ∑ γ₂ : Equiv.Perm (Fin n),
    ∑ σ : Fin d → Equiv.Perm (Fin n),
      ∏ k : Fin d, gDelta (γ₁ * σ k * γ₂ * (σ (β k))⁻¹)

private lemma Z_sc_eq_sum_betaTerm (d n : ℕ) :
    Z_sc d n = (1 / ((d.factorial : ℚ) * ((n.factorial : ℚ) ^ 2))) *
      ∑ β : Equiv.Perm (Fin d), betaTerm d n β := by
  unfold Z_sc betaTerm
  have hdf : (d.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  have hnf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hre :
      (∑ γ₁ : Equiv.Perm (Fin n), ∑ γ₂ : Equiv.Perm (Fin n),
        ∑ σ : Fin d → Equiv.Perm (Fin n),
          ∑ α : Equiv.Perm (Fin d), ∑ β : Equiv.Perm (Fin d),
            ∏ k : Fin d, gDelta (γ₁ * σ (α k) * γ₂ * (σ (β k))⁻¹)) =
      (d.factorial : ℚ) *
        ∑ β : Equiv.Perm (Fin d), ∑ γ₁ : Equiv.Perm (Fin n), ∑ γ₂ : Equiv.Perm (Fin n),
          ∑ σ : Fin d → Equiv.Perm (Fin n),
            ∏ k : Fin d, gDelta (γ₁ * σ k * γ₂ * (σ (β k))⁻¹) := by
    have hinner : ∀ γ₁ γ₂ : Equiv.Perm (Fin n),
        (∑ σ : Fin d → Equiv.Perm (Fin n),
          ∑ α : Equiv.Perm (Fin d), ∑ β : Equiv.Perm (Fin d),
            ∏ k : Fin d, gDelta (γ₁ * σ (α k) * γ₂ * (σ (β k))⁻¹)) =
        (d.factorial : ℚ) *
          ∑ β : Equiv.Perm (Fin d), ∑ σ : Fin d → Equiv.Perm (Fin n),
            ∏ k : Fin d, gDelta (γ₁ * σ k * γ₂ * (σ (β k))⁻¹) := fun γ₁ γ₂ => by
      rw [Finset.sum_comm]
      have hα : ∀ α : Equiv.Perm (Fin d),
          (∑ σ : Fin d → Equiv.Perm (Fin n), ∑ β : Equiv.Perm (Fin d),
            ∏ k : Fin d, gDelta (γ₁ * σ (α k) * γ₂ * (σ (β k))⁻¹)) =
          ∑ β : Equiv.Perm (Fin d), ∑ σ : Fin d → Equiv.Perm (Fin n),
            ∏ k : Fin d, gDelta (γ₁ * σ k * γ₂ * (σ (β k))⁻¹) := fun α => by
        rw [Finset.sum_comm]
        rw [← Equiv.sum_comp (Equiv.mulLeft α)]
        refine Finset.sum_congr rfl fun β _ => ?_
        let eσ : (Fin d → Equiv.Perm (Fin n)) ≃ (Fin d → Equiv.Perm (Fin n)) :=
          Equiv.arrowCongr α (Equiv.refl _)
        rw [← Equiv.sum_comp eσ]
        refine Finset.sum_congr rfl fun σ _ => ?_
        refine Finset.prod_congr rfl fun k _ => ?_
        simp [eσ]
      simp_rw [hα]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hinner, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    calc
      (∑ γ₂ : Equiv.Perm (Fin n), ∑ γ₁ : Equiv.Perm (Fin n), ∑ β : Equiv.Perm (Fin d),
        ∑ σ : Fin d → Equiv.Perm (Fin n), ∏ k : Fin d, gDelta (γ₁ * σ k * γ₂ * (σ (β k))⁻¹))
          = ∑ γ₂ : Equiv.Perm (Fin n), ∑ β : Equiv.Perm (Fin d), ∑ γ₁ : Equiv.Perm (Fin n),
              ∑ σ : Fin d → Equiv.Perm (Fin n), ∏ k : Fin d, gDelta (γ₁ * σ k * γ₂ * (σ (β k))⁻¹) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ β : Equiv.Perm (Fin d), ∑ γ₂ : Equiv.Perm (Fin n), ∑ γ₁ : Equiv.Perm (Fin n),
            ∑ σ : Fin d → Equiv.Perm (Fin n), ∏ k : Fin d, gDelta (γ₁ * σ k * γ₂ * (σ (β k))⁻¹) :=
            Finset.sum_comm
      _ = ∑ β : Equiv.Perm (Fin d), ∑ γ₁ : Equiv.Perm (Fin n), ∑ γ₂ : Equiv.Perm (Fin n),
            ∑ σ : Fin d → Equiv.Perm (Fin n), ∏ k : Fin d, gDelta (γ₁ * σ k * γ₂ * (σ (β k))⁻¹) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hre]
  field_simp [hdf, hnf]

private lemma betaTerm_conj (d n : ℕ) (ρ β : Equiv.Perm (Fin d)) :
    betaTerm d n (ρ * β * ρ⁻¹) = betaTerm d n β := by
  unfold betaTerm
  refine Finset.sum_congr rfl fun γ₁ _ => Finset.sum_congr rfl fun γ₂ _ => ?_
  let eσ : (Fin d → Equiv.Perm (Fin n)) ≃ (Fin d → Equiv.Perm (Fin n)) :=
    Equiv.arrowCongr ρ (Equiv.refl _)
  rw [← Equiv.sum_comp eσ]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Equiv.prod_comp ρ]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp [eσ]

private lemma cycleSum_two {n : ℕ} (γ₁ γ₂ : Equiv.Perm (Fin n)) :
    (∑ s₁ : Equiv.Perm (Fin n), ∑ s₂ : Equiv.Perm (Fin n),
      gDelta (γ₁ * s₁ * γ₂ * s₂⁻¹) * gDelta (γ₁ * s₂ * γ₂ * s₁⁻¹)) =
    ∑ s : Equiv.Perm (Fin n), gDelta (γ₁ ^ 2 * s * γ₂ ^ 2 * s⁻¹) := by
  refine Finset.sum_congr rfl fun s₁ _ => ?_
  have hs₂ : ∀ s₂ : Equiv.Perm (Fin n),
      gDelta (γ₁ * s₁ * γ₂ * s₂⁻¹) * gDelta (γ₁ * s₂ * γ₂ * s₁⁻¹) =
      if s₂ = γ₁ * s₁ * γ₂ then gDelta (γ₁ ^ 2 * s₁ * γ₂ ^ 2 * s₁⁻¹) else 0 := fun s₂ => by
    by_cases h : s₂ = γ₁ * s₁ * γ₂
    · subst h
      rw [if_pos rfl]
      have h1 : γ₁ * s₁ * γ₂ * (γ₁ * s₁ * γ₂)⁻¹ = 1 := mul_inv_cancel _
      have h2 : γ₁ * (γ₁ * s₁ * γ₂) * γ₂ * s₁⁻¹ = γ₁ ^ 2 * s₁ * γ₂ ^ 2 * s₁⁻¹ := by
        simp [sq, mul_assoc]
      simp [gDelta, h1, h2]
    · rw [if_neg h]
      have hne : γ₁ * s₁ * γ₂ * s₂⁻¹ ≠ 1 := by
        intro h1
        apply h
        exact (eq_of_mul_inv_eq_one h1).symm
      simp [gDelta, hne]
  simp_rw [hs₂]
  simp

private lemma cycleSum_three {n : ℕ} (γ₁ γ₂ : Equiv.Perm (Fin n)) :
    (∑ s₁ : Equiv.Perm (Fin n), ∑ s₂ : Equiv.Perm (Fin n), ∑ s₃ : Equiv.Perm (Fin n),
      gDelta (γ₁ * s₁ * γ₂ * s₂⁻¹) * gDelta (γ₁ * s₂ * γ₂ * s₃⁻¹) * gDelta (γ₁ * s₃ * γ₂ * s₁⁻¹)) =
    ∑ s : Equiv.Perm (Fin n), gDelta (γ₁ ^ 3 * s * γ₂ ^ 3 * s⁻¹) := by
  refine Finset.sum_congr rfl fun s₁ _ => ?_
  have hs₂ : ∀ s₂ : Equiv.Perm (Fin n),
      (∑ s₃ : Equiv.Perm (Fin n),
        gDelta (γ₁ * s₁ * γ₂ * s₂⁻¹) * gDelta (γ₁ * s₂ * γ₂ * s₃⁻¹) * gDelta (γ₁ * s₃ * γ₂ * s₁⁻¹)) =
      if s₂ = γ₁ * s₁ * γ₂ then gDelta (γ₁ ^ 3 * s₁ * γ₂ ^ 3 * s₁⁻¹) else 0 := fun s₂ => by
    by_cases h2 : s₂ = γ₁ * s₁ * γ₂
    · subst h2
      rw [if_pos rfl]
      have hs₃ : ∀ s₃ : Equiv.Perm (Fin n),
          gDelta (γ₁ * s₁ * γ₂ * (γ₁ * s₁ * γ₂)⁻¹) *
            gDelta (γ₁ * (γ₁ * s₁ * γ₂) * γ₂ * s₃⁻¹) * gDelta (γ₁ * s₃ * γ₂ * s₁⁻¹) =
          if s₃ = γ₁ * (γ₁ * s₁ * γ₂) * γ₂ then gDelta (γ₁ ^ 3 * s₁ * γ₂ ^ 3 * s₁⁻¹) else 0 := fun s₃ => by
        by_cases h3 : s₃ = γ₁ * (γ₁ * s₁ * γ₂) * γ₂
        · subst h3
          rw [if_pos rfl]
          have ha : γ₁ * s₁ * γ₂ * (γ₁ * s₁ * γ₂)⁻¹ = 1 := mul_inv_cancel _
          have hb : γ₁ * (γ₁ * s₁ * γ₂) * γ₂ * (γ₁ * (γ₁ * s₁ * γ₂) * γ₂)⁻¹ = 1 := mul_inv_cancel _
          have hc : γ₁ * (γ₁ * (γ₁ * s₁ * γ₂) * γ₂) * γ₂ * s₁⁻¹ = γ₁ ^ 3 * s₁ * γ₂ ^ 3 * s₁⁻¹ := by
            simp [pow_succ, mul_assoc]
          simp only [gDelta, ha, hb, hc, ↓reduceIte, one_mul]
        · rw [if_neg h3]
          have hne : γ₁ * (γ₁ * s₁ * γ₂) * γ₂ * s₃⁻¹ ≠ 1 := by
            intro h1
            apply h3
            exact (eq_of_mul_inv_eq_one h1).symm
          simp [gDelta, hne]
      simp_rw [hs₃]
      simp
    · rw [if_neg h2]
      apply Finset.sum_eq_zero
      intro s₃ _
      have hne : γ₁ * s₁ * γ₂ * s₂⁻¹ ≠ 1 := by
        intro h1
        apply h2
        exact (eq_of_mul_inv_eq_one h1).symm
      simp [gDelta, hne]
  simp_rw [hs₂]
  simp

private lemma cycleSum_four {n : ℕ} (γ₁ γ₂ : Equiv.Perm (Fin n)) :
    (∑ s₁ : Equiv.Perm (Fin n), ∑ s₂ : Equiv.Perm (Fin n),
      ∑ s₃ : Equiv.Perm (Fin n), ∑ s₄ : Equiv.Perm (Fin n),
        gDelta (γ₁ * s₁ * γ₂ * s₂⁻¹) * gDelta (γ₁ * s₂ * γ₂ * s₃⁻¹) *
        gDelta (γ₁ * s₃ * γ₂ * s₄⁻¹) * gDelta (γ₁ * s₄ * γ₂ * s₁⁻¹)) =
    ∑ s : Equiv.Perm (Fin n), gDelta (γ₁ ^ 4 * s * γ₂ ^ 4 * s⁻¹) := by
  refine Finset.sum_congr rfl fun s₁ _ => ?_
  have hs₂ : ∀ s₂ : Equiv.Perm (Fin n),
      (∑ s₃ : Equiv.Perm (Fin n), ∑ s₄ : Equiv.Perm (Fin n),
        gDelta (γ₁ * s₁ * γ₂ * s₂⁻¹) * gDelta (γ₁ * s₂ * γ₂ * s₃⁻¹) *
        gDelta (γ₁ * s₃ * γ₂ * s₄⁻¹) * gDelta (γ₁ * s₄ * γ₂ * s₁⁻¹)) =
      if s₂ = γ₁ * s₁ * γ₂ then gDelta (γ₁ ^ 4 * s₁ * γ₂ ^ 4 * s₁⁻¹) else 0 := fun s₂ => by
    by_cases h2 : s₂ = γ₁ * s₁ * γ₂
    · subst h2
      rw [if_pos rfl]
      have hs₃ : ∀ s₃ : Equiv.Perm (Fin n),
          (∑ s₄ : Equiv.Perm (Fin n),
            gDelta (γ₁ * s₁ * γ₂ * (γ₁ * s₁ * γ₂)⁻¹) *
            gDelta (γ₁ * (γ₁ * s₁ * γ₂) * γ₂ * s₃⁻¹) *
            gDelta (γ₁ * s₃ * γ₂ * s₄⁻¹) * gDelta (γ₁ * s₄ * γ₂ * s₁⁻¹)) =
          if s₃ = γ₁ * (γ₁ * s₁ * γ₂) * γ₂ then gDelta (γ₁ ^ 4 * s₁ * γ₂ ^ 4 * s₁⁻¹) else 0 := fun s₃ => by
        by_cases h3 : s₃ = γ₁ * (γ₁ * s₁ * γ₂) * γ₂
        · subst h3
          rw [if_pos rfl]
          have hs₄ : ∀ s₄ : Equiv.Perm (Fin n),
              gDelta (γ₁ * s₁ * γ₂ * (γ₁ * s₁ * γ₂)⁻¹) *
              gDelta (γ₁ * (γ₁ * s₁ * γ₂) * γ₂ * (γ₁ * (γ₁ * s₁ * γ₂) * γ₂)⁻¹) *
              gDelta (γ₁ * (γ₁ * (γ₁ * s₁ * γ₂) * γ₂) * γ₂ * s₄⁻¹) * gDelta (γ₁ * s₄ * γ₂ * s₁⁻¹) =
              if s₄ = γ₁ * (γ₁ * (γ₁ * s₁ * γ₂) * γ₂) * γ₂ then
                gDelta (γ₁ ^ 4 * s₁ * γ₂ ^ 4 * s₁⁻¹)
              else 0 := fun s₄ => by
            by_cases h4 : s₄ = γ₁ * (γ₁ * (γ₁ * s₁ * γ₂) * γ₂) * γ₂
            · subst h4
              rw [if_pos rfl]
              have ha : γ₁ * s₁ * γ₂ * (γ₁ * s₁ * γ₂)⁻¹ = 1 := mul_inv_cancel _
              have hb : γ₁ * (γ₁ * s₁ * γ₂) * γ₂ * (γ₁ * (γ₁ * s₁ * γ₂) * γ₂)⁻¹ = 1 := mul_inv_cancel _
              have hc : γ₁ * (γ₁ * (γ₁ * s₁ * γ₂) * γ₂) * γ₂ *
                  (γ₁ * (γ₁ * (γ₁ * s₁ * γ₂) * γ₂) * γ₂)⁻¹ = 1 := mul_inv_cancel _
              have hd : γ₁ * (γ₁ * (γ₁ * (γ₁ * s₁ * γ₂) * γ₂) * γ₂) * γ₂ * s₁⁻¹ =
                  γ₁ ^ 4 * s₁ * γ₂ ^ 4 * s₁⁻¹ := by
                simp [pow_succ, mul_assoc]
              simp only [gDelta, ha, hb, hc, hd, ↓reduceIte, one_mul]
            · rw [if_neg h4]
              have hne : γ₁ * (γ₁ * (γ₁ * s₁ * γ₂) * γ₂) * γ₂ * s₄⁻¹ ≠ 1 := by
                intro h1
                apply h4
                exact (eq_of_mul_inv_eq_one h1).symm
              simp [gDelta, hne]
          simp_rw [hs₄]
          simp
        · rw [if_neg h3]
          apply Finset.sum_eq_zero
          intro s₄ _
          have hne : γ₁ * (γ₁ * s₁ * γ₂) * γ₂ * s₃⁻¹ ≠ 1 := by
            intro h1
            apply h3
            exact (eq_of_mul_inv_eq_one h1).symm
          simp [gDelta, hne]
      simp_rw [hs₃]
      simp
    · rw [if_neg h2]
      apply Finset.sum_eq_zero
      intro s₃ _
      apply Finset.sum_eq_zero
      intro s₄ _
      have hne : γ₁ * s₁ * γ₂ * s₂⁻¹ ≠ 1 := by
        intro h1
        apply h2
        exact (eq_of_mul_inv_eq_one h1).symm
      simp [gDelta, hne]
  simp_rw [hs₂]
  simp

private lemma elim_gamma1_single {n : ℕ} (k : ℕ) :
    (∑ γ₁ : Equiv.Perm (Fin n), ∑ γ₂ : Equiv.Perm (Fin n),
      ∑ s : Equiv.Perm (Fin n), gDelta (γ₁ ^ k * s * γ₂ ^ k * s⁻¹)) =
    (n.factorial : ℚ) * ∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
      gDelta (γ ^ k * σ ^ k) := by
  calc
    (∑ γ₁ : Equiv.Perm (Fin n), ∑ γ₂ : Equiv.Perm (Fin n),
      ∑ s : Equiv.Perm (Fin n), gDelta (γ₁ ^ k * s * γ₂ ^ k * s⁻¹))
        = ∑ γ₁ : Equiv.Perm (Fin n), ∑ s : Equiv.Perm (Fin n), ∑ γ₂ : Equiv.Perm (Fin n),
            gDelta (γ₁ ^ k * s * γ₂ ^ k * s⁻¹) := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ γ₁ : Equiv.Perm (Fin n), ∑ s : Equiv.Perm (Fin n), ∑ γ₂ : Equiv.Perm (Fin n),
          gDelta (γ₁ ^ k * γ₂ ^ k) := by
          refine Finset.sum_congr rfl fun γ₁ _ => Finset.sum_congr rfl fun s _ => ?_
          rw [← Equiv.sum_comp (MulAut.conj s⁻¹).toEquiv]
          refine Finset.sum_congr rfl fun γ₂ _ => ?_
          change gDelta (γ₁ ^ k * s * (s⁻¹ * γ₂ * s) ^ k * s⁻¹) = gDelta (γ₁ ^ k * γ₂ ^ k)
          have hcp : (s⁻¹ * γ₂ * s) ^ k = s⁻¹ * γ₂ ^ k * s := by
            simpa only [inv_inv] using (conj_pow (a := s⁻¹) (b := γ₂) (i := k))
          rw [hcp]
          congr 1
          group
    _ = ∑ γ₁ : Equiv.Perm (Fin n), (n.factorial : ℚ) * ∑ γ₂ : Equiv.Perm (Fin n),
          gDelta (γ₁ ^ k * γ₂ ^ k) := by
          refine Finset.sum_congr rfl fun γ₁ _ => ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    _ = (n.factorial : ℚ) * ∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
          gDelta (γ ^ k * σ ^ k) := by
          rw [Finset.mul_sum]

private lemma elim_gamma1_with_one {n : ℕ} (F : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℚ)
    (hconj : ∀ s γ₁ γ₂ : Equiv.Perm (Fin n), F (s * γ₁ * s⁻¹) γ₂ = F γ₁ γ₂) :
    (∑ γ₁ : Equiv.Perm (Fin n), ∑ γ₂ : Equiv.Perm (Fin n),
      (∑ s : Equiv.Perm (Fin n), gDelta (γ₁ * s * γ₂ * s⁻¹)) * F γ₁ γ₂) =
    (n.factorial : ℚ) * ∑ γ : Equiv.Perm (Fin n), F γ⁻¹ γ := by
  calc
    (∑ γ₁ : Equiv.Perm (Fin n), ∑ γ₂ : Equiv.Perm (Fin n),
      (∑ s : Equiv.Perm (Fin n), gDelta (γ₁ * s * γ₂ * s⁻¹)) * F γ₁ γ₂)
        = ∑ γ₂ : Equiv.Perm (Fin n), ∑ s : Equiv.Perm (Fin n), ∑ γ₁ : Equiv.Perm (Fin n),
            gDelta (γ₁ * s * γ₂ * s⁻¹) * F γ₁ γ₂ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun γ₂ _ => ?_
          simp_rw [Finset.sum_mul]
          exact Finset.sum_comm
    _ = ∑ γ₂ : Equiv.Perm (Fin n), ∑ s : Equiv.Perm (Fin n), F (s * γ₂⁻¹ * s⁻¹) γ₂ := by
          refine Finset.sum_congr rfl fun γ₂ _ => Finset.sum_congr rfl fun s _ => ?_
          have hγ₁ : ∀ γ₁ : Equiv.Perm (Fin n),
              gDelta (γ₁ * s * γ₂ * s⁻¹) * F γ₁ γ₂ =
              if γ₁ = s * γ₂⁻¹ * s⁻¹ then F (s * γ₂⁻¹ * s⁻¹) γ₂ else 0 := fun γ₁ => by
            by_cases h : γ₁ = s * γ₂⁻¹ * s⁻¹
            · subst h
              rw [if_pos rfl]
              have h1 : s * γ₂⁻¹ * s⁻¹ * s * γ₂ * s⁻¹ = 1 := by group
              simp [gDelta, h1]
            · rw [if_neg h]
              have hne : γ₁ * s * γ₂ * s⁻¹ ≠ 1 := by
                intro h1
                apply h
                calc γ₁ = (γ₁ * s * γ₂ * s⁻¹) * (s * γ₂⁻¹ * s⁻¹) := by group
                  _ = 1 * (s * γ₂⁻¹ * s⁻¹) := by rw [h1]
                  _ = s * γ₂⁻¹ * s⁻¹ := one_mul _
              simp [gDelta, hne]
          simp_rw [hγ₁]
          simp
    _ = ∑ γ₂ : Equiv.Perm (Fin n), (n.factorial : ℚ) * F γ₂⁻¹ γ₂ := by
          refine Finset.sum_congr rfl fun γ₂ _ => ?_
          simp_rw [hconj _ γ₂⁻¹ γ₂]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    _ = (n.factorial : ℚ) * ∑ γ : Equiv.Perm (Fin n), F γ⁻¹ γ := by
          rw [Finset.mul_sum]

private lemma sum_gDelta_pow_conj_inv {n : ℕ} (k : ℕ) (s γ₁ γ₂ : Equiv.Perm (Fin n)) :
    (∑ σ : Equiv.Perm (Fin n), gDelta ((s * γ₁ * s⁻¹) ^ k * σ * γ₂ ^ k * σ⁻¹)) =
    ∑ σ : Equiv.Perm (Fin n), gDelta (γ₁ ^ k * σ * γ₂ ^ k * σ⁻¹) := by
  rw [conj_pow, ← Equiv.sum_comp (Equiv.mulLeft s)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have heq : s * γ₁ ^ k * s⁻¹ * (s * σ) * γ₂ ^ k * (s * σ)⁻¹ =
      s * (γ₁ ^ k * σ * γ₂ ^ k * σ⁻¹) * s⁻¹ := by group
  rw [Equiv.coe_mulLeft, heq, gDelta_conj]

private lemma sum_gDelta_pow_neg_comm {n : ℕ} (k : ℕ) (γ : Equiv.Perm (Fin n)) :
    (∑ σ : Equiv.Perm (Fin n), gDelta ((γ⁻¹) ^ k * σ * γ ^ k * σ⁻¹)) =
    ∑ σ : Equiv.Perm (Fin n), gDelta (γ ^ k * σ * (γ ^ k)⁻¹ * σ⁻¹) := by
  rw [inv_pow]
  have h := sum_gDelta_comm_inv_eq_symP (γ ^ k)
  have h2 := sum_gDelta_comm_eq_symP (γ ^ k)
  rw [h, h2]

theorem prove_claim_7 : claim_7 := by
  intro n
  rw [Z_sc_eq_sum_betaTerm]
  have hfact : (3 : ℕ).factorial = 6 := rfl
  have hnf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  -- Evaluate betaTerm on the 3 conjugacy class representatives in S_3
  let β1 : Equiv.Perm (Fin 3) := 1
  let β2 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let β3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hS3 :
      (∑ β : Equiv.Perm (Fin 3), betaTerm 3 n β) =
      betaTerm 3 n β1 + 3 * betaTerm 3 n β2 + 2 * betaTerm 3 n β3 := by
    have hconj_eq : ∀ β : Equiv.Perm (Fin 3),
        (β = β1 → betaTerm 3 n β = betaTerm 3 n β1) ∧
        (IsConj β β2 → betaTerm 3 n β = betaTerm 3 n β2) ∧
        (IsConj β β3 → betaTerm 3 n β = betaTerm 3 n β3) := fun β =>
      ⟨fun h => by rw [h],
       fun h => by rcases isConj_iff.mp h with ⟨ρ, hρ⟩; rw [← hρ, betaTerm_conj],
       fun h => by rcases isConj_iff.mp h with ⟨ρ, hρ⟩; rw [← hρ, betaTerm_conj]⟩
    have hpart : ∀ β : Equiv.Perm (Fin 3),
        β = β1 ∨ IsConj β β2 ∨ IsConj β β3 := by
      intro β
      have hc : β.cycleType = 0 ∨ β.cycleType = {2} ∨ β.cycleType = {3} := by
        have hs : β.cycleType.sum ≤ 3 := by simpa using β.sum_cycleType_le
        have hg : ∀ a ∈ β.cycleType, 2 ≤ a := fun _ ha => Equiv.Perm.two_le_of_mem_cycleType ha
        by_cases h0 : β.cycleType = 0
        · exact Or.inl h0
        · obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h0
          have ha2 : 2 ≤ a := hg a ha
          have ha3 : a ≤ 3 := (Multiset.le_sum_of_mem ha).trans hs
          have herase : β.cycleType.erase a = 0 := by
            by_contra hne
            obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hne
            have hb2 : 2 ≤ b := hg b (Multiset.mem_of_mem_erase hb)
            have hsum : a + b ≤ β.cycleType.sum := by
              rw [← Multiset.cons_erase ha, Multiset.sum_cons]
              exact Nat.add_le_add_left (Multiset.le_sum_of_mem hb) a
            omega
          have heq : β.cycleType = {a} := by
            rw [← Multiset.cons_erase ha, herase, Multiset.cons_zero]
          have : a = 2 ∨ a = 3 := by omega
          rcases this with rfl | rfl
          · exact Or.inr (Or.inl heq)
          · exact Or.inr (Or.inr heq)
      rcases hc with h0 | h2 | h3
      · left; exact Equiv.Perm.cycleType_eq_zero.mp h0
      · right; left
        rw [Equiv.Perm.isConj_iff_cycleType_eq, h2]
        have hβ2 : β2.cycleType = {2} := (Equiv.Perm.isSwap_iff_cycleType).mp ⟨0, 1, by decide, rfl⟩
        exact hβ2.symm
      · right; right
        rw [Equiv.Perm.isConj_iff_cycleType_eq, h3]
        have hβ3 : β3.cycleType = {3} := by
          have : Equiv.Perm.IsThreeCycle (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2) :=
            Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
          have h3eq : β3 = Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 := rfl
          have hcard : β3.support.card = 3 := by decide
          exact (card_support_eq_three_iff.mp hcard).cycleType.symm
        exact hβ3.symm
    have h1_c : (Finset.univ.filter (fun β : Equiv.Perm (Fin 3) => β = β1)).card = 1 := by decide
    have h2_c : (Finset.univ.filter (fun β : Equiv.Perm (Fin 3) => β.cycleType = {2})).card = 3 := by
      have h := Equiv.Perm.card_of_cycleType_mul_eq (Fin 3) {2}
      simp only [Fintype.card_fin] at h
      norm_num at h
      omega
    have h3_c : (Finset.univ.filter (fun β : Equiv.Perm (Fin 3) => β.cycleType = {3})).card = 2 := by
      have h := Equiv.Perm.card_of_cycleType_mul_eq (Fin 3) {3}
      simp only [Fintype.card_fin] at h
      norm_num at h
      omega
    have hsplit : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
        (Finset.univ.filter fun β => β = β1) ∪
        ((Finset.univ.filter fun β => β.cycleType = {2}) ∪
         (Finset.univ.filter fun β => β.cycleType = {3})) := by
      ext β
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      rcases hpart β with h | h | h
      · exact Or.inl h
      · right; left
        rw [Equiv.Perm.isConj_iff_cycleType_eq] at h
        have hβ2 : β2.cycleType = {2} := (Equiv.Perm.isSwap_iff_cycleType).mp ⟨0, 1, by decide, rfl⟩
        rw [h, hβ2]
      · right; right
        rw [Equiv.Perm.isConj_iff_cycleType_eq] at h
        have hcard : β3.support.card = 3 := by decide
        rw [h, (card_support_eq_three_iff.mp hcard).cycleType]
    have hd1 : Disjoint (Finset.univ.filter fun β : Equiv.Perm (Fin 3) => β = β1)
        ((Finset.univ.filter fun β => β.cycleType = {2}) ∪
         (Finset.univ.filter fun β => β.cycleType = {3})) := by
      rw [Finset.disjoint_left]
      intro β hβ hβ'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hβ hβ'
      subst hβ
      rcases hβ' with h | h <;> simp [β1] at h
    have hd2 : Disjoint (Finset.univ.filter fun β : Equiv.Perm (Fin 3) => β.cycleType = {2})
        (Finset.univ.filter fun β : Equiv.Perm (Fin 3) => β.cycleType = {3}) := by
      rw [Finset.disjoint_left]
      intro β hβ hβ'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ hβ'
      rw [hβ] at hβ'
      simp at hβ'
    conv_lhs => rw [hsplit]
    rw [Finset.sum_union hd1, Finset.sum_union hd2]
    have hs1 : ∑ β ∈ Finset.univ.filter (fun β : Equiv.Perm (Fin 3) => β = β1), betaTerm 3 n β =
        betaTerm 3 n β1 := by
      have : Finset.univ.filter (fun β : Equiv.Perm (Fin 3) => β = β1) = {β1} := by ext; simp
      rw [this, Finset.sum_singleton]
    have hs2 : ∑ β ∈ Finset.univ.filter (fun β : Equiv.Perm (Fin 3) => β.cycleType = {2}), betaTerm 3 n β =
        3 * betaTerm 3 n β2 := by
      have hβ2 : β2.cycleType = {2} := (Equiv.Perm.isSwap_iff_cycleType).mp ⟨0, 1, by decide, rfl⟩
      rw [Finset.sum_congr rfl fun β hβ => (hconj_eq β).2.1 (Equiv.Perm.isConj_iff_cycleType_eq.mpr
        (by rw [(Finset.mem_filter.mp hβ).2, hβ2])), Finset.sum_const, h2_c, nsmul_eq_mul]
      norm_num
    have hs3 : ∑ β ∈ Finset.univ.filter (fun β : Equiv.Perm (Fin 3) => β.cycleType = {3}), betaTerm 3 n β =
        2 * betaTerm 3 n β3 := by
      have hcard : β3.support.card = 3 := by decide
      have hβ3 : β3.cycleType = {3} := (card_support_eq_three_iff.mp hcard).cycleType
      rw [Finset.sum_congr rfl fun β hβ => (hconj_eq β).2.2 (Equiv.Perm.isConj_iff_cycleType_eq.mpr
        (by rw [(Finset.mem_filter.mp hβ).2, hβ3])), Finset.sum_const, h3_c, nsmul_eq_mul]
      norm_num
    rw [hs1, hs2, hs3]
    ring
  -- Now evaluate betaTerm 3 n on β1, β2, β3
  let e3 : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ≃
      (Fin 3 → Equiv.Perm (Fin n)) :=
    { toFun := fun t i => match i with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2
      invFun := fun f => (f 0, f 1, f 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun f => by ext i; fin_cases i <;> rfl }
  have hT1 : betaTerm 3 n β1 = (n.factorial : ℚ) *
      ∑ γ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n), ∑ σ₃ : Equiv.Perm (Fin n),
        gDelta (γ⁻¹ * σ₂ * γ * σ₂⁻¹) * gDelta (γ⁻¹ * σ₃ * γ * σ₃⁻¹) := by
    have hstep : betaTerm 3 n β1 =
        ∑ γ₁ : Equiv.Perm (Fin n), ∑ γ₂ : Equiv.Perm (Fin n),
          (∑ s₁ : Equiv.Perm (Fin n), gDelta (γ₁ * s₁ * γ₂ * s₁⁻¹)) *
          ((∑ s₂ : Equiv.Perm (Fin n), gDelta (γ₁ * s₂ * γ₂ * s₂⁻¹)) *
           (∑ s₃ : Equiv.Perm (Fin n), gDelta (γ₁ * s₃ * γ₂ * s₃⁻¹))) := by
      unfold betaTerm
      refine Finset.sum_congr rfl fun γ₁ _ => Finset.sum_congr rfl fun γ₂ _ => ?_
      rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fin.prod_univ_three]
      simp only [e3, β1, Equiv.Perm.coe_one, id_eq, Equiv.coe_fn_mk]
      simp_rw [← Finset.mul_sum]
      simp_rw [← Finset.sum_mul]
      simp_rw [← Finset.mul_sum]
      simp_rw [← Finset.sum_mul]
      ring
    rw [hstep, elim_gamma1_with_one]
    · congr 1
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ₂ _ => ?_
      rw [Finset.mul_sum]
    · intro s γ₁ γ₂
      have h1 := sum_gDelta_pow_conj_inv 1 s γ₁ γ₂
      simp only [pow_one] at h1
      rw [h1]
  have hT2 : betaTerm 3 n β2 = (n.factorial : ℚ) *
      ∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
        gDelta (γ ^ 2 * σ * (γ ^ 2)⁻¹ * σ⁻¹) := by
    have hstep : betaTerm 3 n β2 =
        ∑ γ₁ : Equiv.Perm (Fin n), ∑ γ₂ : Equiv.Perm (Fin n),
          (∑ s₃ : Equiv.Perm (Fin n), gDelta (γ₁ * s₃ * γ₂ * s₃⁻¹)) *
          (∑ s : Equiv.Perm (Fin n), gDelta (γ₁ ^ 2 * s * γ₂ ^ 2 * s⁻¹)) := by
      unfold betaTerm
      refine Finset.sum_congr rfl fun γ₁ _ => Finset.sum_congr rfl fun γ₂ _ => ?_
      rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fin.prod_univ_three]
      have hβ20 : β2 0 = 1 := by decide
      have hβ21 : β2 1 = 0 := by decide
      have hβ22 : β2 2 = 2 := by decide
      simp only [e3, hβ20, hβ21, hβ22, Equiv.coe_fn_mk]
      have hre :
          (∑ s₁ : Equiv.Perm (Fin n), ∑ s₂ : Equiv.Perm (Fin n), ∑ s₃ : Equiv.Perm (Fin n),
            gDelta (γ₁ * s₁ * γ₂ * s₂⁻¹) * gDelta (γ₁ * s₂ * γ₂ * s₁⁻¹) * gDelta (γ₁ * s₃ * γ₂ * s₃⁻¹)) =
          (∑ s₃ : Equiv.Perm (Fin n), gDelta (γ₁ * s₃ * γ₂ * s₃⁻¹)) *
          (∑ s₁ : Equiv.Perm (Fin n), ∑ s₂ : Equiv.Perm (Fin n),
            gDelta (γ₁ * s₁ * γ₂ * s₂⁻¹) * gDelta (γ₁ * s₂ * γ₂ * s₁⁻¹)) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        ring
      rw [hre, cycleSum_two]
    rw [hstep, elim_gamma1_with_one]
    · congr 1
      refine Finset.sum_congr rfl fun γ _ => sum_gDelta_pow_neg_comm 2 γ
    · intro s γ₁ γ₂
      exact sum_gDelta_pow_conj_inv 2 s γ₁ γ₂
  have hT3 : betaTerm 3 n β3 = (n.factorial : ℚ) *
      ∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n), gDelta (γ ^ 3 * σ ^ 3) := by
    have hstep : betaTerm 3 n β3 =
        ∑ γ₁ : Equiv.Perm (Fin n), ∑ γ₂ : Equiv.Perm (Fin n),
          ∑ s : Equiv.Perm (Fin n), gDelta (γ₁ ^ 3 * s * γ₂ ^ 3 * s⁻¹) := by
      unfold betaTerm
      refine Finset.sum_congr rfl fun γ₁ _ => Finset.sum_congr rfl fun γ₂ _ => ?_
      rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fin.prod_univ_three]
      have hβ30 : β3 0 = 1 := by decide
      have hβ31 : β3 1 = 2 := by decide
      have hβ32 : β3 2 = 0 := by decide
      simp only [e3, hβ30, hβ31, hβ32, Equiv.coe_fn_mk]
      exact cycleSum_three γ₁ γ₂
    rw [hstep]
    exact elim_gamma1_single 3
  rw [hS3, hT1, hT2, hT3, hfact]
  field_simp [hnf]
  ring

theorem refute_claim_8 : ¬ claim_8 := by
  intro h
  have h2 := h 2
  have h7 := prove_claim_7 2
  rw [h7] at h2
  -- Cancel the common second and third summands to expose the discrepancy in the first term
  have hfirst :
      (1 / (6 * ((2 : ℕ).factorial : ℚ))) *
        ∑ γ : Equiv.Perm (Fin 2), ∑ σ₂ : Equiv.Perm (Fin 2), ∑ σ₃ : Equiv.Perm (Fin 2),
          gDelta (γ⁻¹ * σ₂ * γ * σ₂⁻¹) * gDelta (γ⁻¹ * σ₃ * γ * σ₃⁻¹) =
      (1 / (6 * ((2 : ℕ).factorial : ℚ))) * (∑ p : Nat.Partition 2, (symP 2 p : ℚ)) := by
    linarith
  have hS2 : ∀ f : Equiv.Perm (Fin 2) → ℚ,
      ∑ g : Equiv.Perm (Fin 2), f g = f 1 + f (Equiv.swap 0 1) := fun f => by
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
  have hsum_lhs :
      ∑ γ : Equiv.Perm (Fin 2), ∑ σ₂ : Equiv.Perm (Fin 2), ∑ σ₃ : Equiv.Perm (Fin 2),
        gDelta (γ⁻¹ * σ₂ * γ * σ₂⁻¹) * gDelta (γ⁻¹ * σ₃ * γ * σ₃⁻¹) = 8 := by
    rw [hS2]; simp_rw [hS2]
    have h1 : ∀ a b : Equiv.Perm (Fin 2), a⁻¹ * b * a * b⁻¹ = 1 := by decide
    simp [gDelta, h1]
    norm_num
  have hsum_rhs : ∑ p : Nat.Partition 2, (symP 2 p : ℚ) = 4 := by
    have hZ := prove_claim_5 3 2 (by omega)
    have h6 := (prove_claim_6 2).2.1
    have h6val :
        (1 / ((2 : ℕ).factorial : ℚ)) *
          ∑ γ : Equiv.Perm (Fin 2), ∑ τ₁ : Equiv.Perm (Fin 2), ∑ τ₂ : Equiv.Perm (Fin 2),
            gDelta (γ * τ₁ * γ⁻¹ * τ₁⁻¹) * gDelta (γ * τ₂ * γ⁻¹ * τ₂⁻¹) = 4 := by
      rw [hS2]; simp_rw [hS2]
      have h1 : ∀ a b : Equiv.Perm (Fin 2), a * b * a⁻¹ * b⁻¹ = 1 := by decide
      simp [gDelta, h1]
      norm_num
    rw [h6val] at h6
    have hZ4 : Z_colored 3 2 = 4 := by exact_mod_cast h6
    rw [hZ4] at hZ
    simp only [Nat.reduceSub, pow_one] at hZ
    exact_mod_cast hZ.symm
  rw [hsum_lhs, hsum_rhs] at hfirst
  norm_num at hfirst

theorem prove_claim_9 : claim_9 := by
  intro n
  rw [Z_sc_eq_sum_betaTerm]
  have hfact : (4 : ℕ).factorial = 24 := rfl
  have hnf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  let β1 : Equiv.Perm (Fin 4) := 1
  let β2 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let β3 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
  let β4 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  let β5 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
  have hS4 :
      (∑ β : Equiv.Perm (Fin 4), betaTerm 4 n β) =
      betaTerm 4 n β1 + 6 * betaTerm 4 n β2 + 8 * betaTerm 4 n β3 +
        3 * betaTerm 4 n β4 + 6 * betaTerm 4 n β5 := by
    have hct : ∀ β : Equiv.Perm (Fin 4),
        β.cycleType = 0 ∨ β.cycleType = {2} ∨ β.cycleType = {3} ∨
          β.cycleType = {2, 2} ∨ β.cycleType = {4} := by
      intro β
      have hs : β.cycleType.sum ≤ 4 := by simpa using β.sum_cycleType_le
      have hg : ∀ a ∈ β.cycleType, 2 ≤ a := fun _ ha => Equiv.Perm.two_le_of_mem_cycleType ha
      by_cases h0 : β.cycleType = 0
      · exact Or.inl h0
      · obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h0
        have ha2 : 2 ≤ a := hg a ha
        have ha4 : a ≤ 4 := (Multiset.le_sum_of_mem ha).trans hs
        by_cases h1 : β.cycleType.erase a = 0
        · have heq : β.cycleType = {a} := by
            rw [← Multiset.cons_erase ha, h1, Multiset.cons_zero]
          have : a = 2 ∨ a = 3 ∨ a = 4 := by omega
          rcases this with rfl | rfl | rfl
          · exact Or.inr (Or.inl heq)
          · exact Or.inr (Or.inr (Or.inl heq))
          · exact Or.inr (Or.inr (Or.inr (Or.inr heq)))
        · obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero h1
          have hb2 : 2 ≤ b := hg b (Multiset.mem_of_mem_erase hb)
          have hsum_ab : a + b + ((β.cycleType.erase a).erase b).sum = β.cycleType.sum := by
            conv_rhs => rw [← Multiset.cons_erase ha, Multiset.sum_cons, ← Multiset.cons_erase hb, Multiset.sum_cons]
            omega
          have ha_eq : a = 2 := by omega
          have hb_eq : b = 2 := by omega
          have hrest0 : (β.cycleType.erase a).erase b = 0 := by
            by_contra hne
            obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hne
            have hc2 : 2 ≤ c := hg c (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hc))
            have hcs : c ≤ ((β.cycleType.erase a).erase b).sum := Multiset.le_sum_of_mem hc
            omega
          have heq : β.cycleType = {2, 2} := by
            rw [← Multiset.cons_erase ha, ← Multiset.cons_erase hb, hrest0, ha_eq, hb_eq]
            rfl
          exact Or.inr (Or.inr (Or.inr (Or.inl heq)))
    have hβ1c : β1.cycleType = 0 := Equiv.Perm.cycleType_one
    have hβ2c : β2.cycleType = {2} := (Equiv.Perm.isSwap_iff_cycleType).mp ⟨0, 1, by decide, rfl⟩
    have hβ3c : β3.cycleType = {3} := by
      have hcard : β3.support.card = 3 := by decide
      exact (card_support_eq_three_iff.mp hcard).cycleType
    have hβ4c : β4.cycleType = {2, 2} :=
      Equiv.Perm.cycleType_swap_mul_swap_of_nodup (by decide)
    have hβ5c : β5.cycleType = {4} := by
      have hne0 : β5.cycleType ≠ 0 := by
        intro h0
        have := Equiv.Perm.cycleType_eq_zero.mp h0
        exact absurd this (by decide)
      have h4 : β5 ^ 4 = 1 := by decide
      have h2 : β5 ^ 2 ≠ 1 := by decide
      have hdvd : orderOf β5 ∣ 4 := orderOf_dvd_of_pow_eq_one h4
      rcases hct β5 with h | h | h | h | h
      · exact absurd h hne0
      · have hord2 : orderOf β5 = 2 := by rw [← Equiv.Perm.lcm_cycleType, h]; decide
        have hpow := pow_orderOf_eq_one β5
        rw [hord2] at hpow
        exact absurd hpow h2
      · have hord3 : orderOf β5 = 3 := by rw [← Equiv.Perm.lcm_cycleType, h]; decide
        rw [hord3] at hdvd
        norm_num at hdvd
      · have hord2 : orderOf β5 = 2 := by rw [← Equiv.Perm.lcm_cycleType, h]; decide
        have hpow := pow_orderOf_eq_one β5
        rw [hord2] at hpow
        exact absurd hpow h2
      · exact h
    have hcard0 : (Finset.univ.filter (fun β : Equiv.Perm (Fin 4) => β.cycleType = 0)).card = 1 := by
      have h1 : Finset.univ.filter (fun β : Equiv.Perm (Fin 4) => β.cycleType = 0) = {1} := by
        ext β; simp [Equiv.Perm.cycleType_eq_zero]
      rw [h1, Finset.card_singleton]
    have hcard2 : (Finset.univ.filter (fun β : Equiv.Perm (Fin 4) => β.cycleType = {2})).card = 6 := by
      have h := Equiv.Perm.card_of_cycleType_mul_eq (Fin 4) {2}
      simp only [Fintype.card_fin] at h; norm_num at h; omega
    have hcard3 : (Finset.univ.filter (fun β : Equiv.Perm (Fin 4) => β.cycleType = {3})).card = 8 := by
      have h := Equiv.Perm.card_of_cycleType_mul_eq (Fin 4) {3}
      simp only [Fintype.card_fin] at h; norm_num at h; omega
    have hcard4 : (Finset.univ.filter (fun β : Equiv.Perm (Fin 4) => β.cycleType = {4})).card = 6 := by
      have h := Equiv.Perm.card_of_cycleType_mul_eq (Fin 4) {4}
      simp only [Fintype.card_fin] at h; norm_num at h; omega
    have hcard22 : (Finset.univ.filter (fun β : Equiv.Perm (Fin 4) => β.cycleType = {2, 2})).card = 3 := by
      let ms0 : Finset (Multiset ℕ) := {0, {2}, {3}, {2, 2}, {4}}
      have htot : (∑ m ∈ ms0,
          (Finset.univ.filter (fun β : Equiv.Perm (Fin 4) => β.cycleType = m)).card) = 24 := by
        have h1 : ∀ m : Multiset ℕ,
            (Finset.univ.filter (fun β : Equiv.Perm (Fin 4) => β.cycleType = m)).card =
            ∑ _β ∈ Finset.univ.filter (fun β : Equiv.Perm (Fin 4) => β.cycleType = m), (1 : ℕ) := by
          intro m; simp
        simp_rw [h1]
        rw [Finset.sum_fiberwise_of_maps_to (g := Equiv.Perm.cycleType) (t := ms0)]
        · simp [Fintype.card_perm, Fintype.card_fin]; decide
        · intro β _
          simp only [ms0, Finset.mem_insert, Finset.mem_singleton]
          exact hct β
      simp only [ms0] at htot
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at htot
      omega
    have hcard_ct : ∀ m : Multiset ℕ,
        (Finset.univ.filter (fun β : Equiv.Perm (Fin 4) => β.cycleType = m)).card =
        if m = 0 then 1 else if m = {2} then 6 else if m = {3} then 8
        else if m = {2, 2} then 3 else if m = {4} then 6 else 0 := by
      intro m
      split_ifs with h0 h2 h3 h22 h4
      · subst h0; exact hcard0
      · subst h2; exact hcard2
      · subst h3; exact hcard3
      · subst h22; exact hcard22
      · subst h4; exact hcard4
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro β _ hm
        rcases hct β with c | c | c | c | c <;> simp_all
    have hval : ∀ (m : Multiset ℕ) (r : Equiv.Perm (Fin 4)), r.cycleType = m →
        ∑ β ∈ Finset.univ.filter (fun β : Equiv.Perm (Fin 4) => β.cycleType = m), betaTerm 4 n β =
        ((Finset.univ.filter (fun β : Equiv.Perm (Fin 4) => β.cycleType = m)).card : ℚ) *
          betaTerm 4 n r := fun m r hr => by
      have heq : ∀ β ∈ Finset.univ.filter (fun β : Equiv.Perm (Fin 4) => β.cycleType = m),
          betaTerm 4 n β = betaTerm 4 n r := fun β hβ => by
        have hconj : IsConj β r :=
          Equiv.Perm.isConj_iff_cycleType_eq.mpr ((Finset.mem_filter.mp hβ).2.trans hr.symm)
        rcases isConj_iff.mp hconj with ⟨ρ, hρ⟩
        rw [← hρ, betaTerm_conj]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
    let ms : Finset (Multiset ℕ) := {0, {2}, {3}, {2, 2}, {4}}
    have hfib : (∑ β : Equiv.Perm (Fin 4), betaTerm 4 n β) =
        ∑ m ∈ ms, ∑ β ∈ Finset.univ.filter (fun β : Equiv.Perm (Fin 4) => β.cycleType = m),
          betaTerm 4 n β := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Equiv.Perm.cycleType) (t := ms)]
      intro β _
      simp only [ms, Finset.mem_insert, Finset.mem_singleton]
      exact hct β
    rw [hfib]
    have hms_sum :
        (∑ m ∈ ms, ∑ β ∈ Finset.univ.filter (fun β : Equiv.Perm (Fin 4) => β.cycleType = m),
          betaTerm 4 n β) =
        (∑ β ∈ Finset.univ.filter (fun β : Equiv.Perm (Fin 4) => β.cycleType = 0), betaTerm 4 n β) +
        (∑ β ∈ Finset.univ.filter (fun β : Equiv.Perm (Fin 4) => β.cycleType = {2}), betaTerm 4 n β) +
        (∑ β ∈ Finset.univ.filter (fun β : Equiv.Perm (Fin 4) => β.cycleType = {3}), betaTerm 4 n β) +
        (∑ β ∈ Finset.univ.filter (fun β : Equiv.Perm (Fin 4) => β.cycleType = {2, 2}), betaTerm 4 n β) +
        (∑ β ∈ Finset.univ.filter (fun β : Equiv.Perm (Fin 4) => β.cycleType = {4}), betaTerm 4 n β) := by
      simp only [ms]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    rw [hms_sum, hval 0 β1 hβ1c, hval {2} β2 hβ2c, hval {3} β3 hβ3c,
      hval {2, 2} β4 hβ4c, hval {4} β5 hβ5c]
    rw [hcard_ct 0, hcard_ct {2}, hcard_ct {3}, hcard_ct {2, 2}, hcard_ct {4}]
    simp only [↓reduceIte, show ({2} : Multiset ℕ) ≠ 0 by decide,
      show ({3} : Multiset ℕ) ≠ 0 by decide, show ({3} : Multiset ℕ) ≠ {2} by decide,
      show ({2, 2} : Multiset ℕ) ≠ 0 by decide, show ({2, 2} : Multiset ℕ) ≠ {2} by decide,
      show ({2, 2} : Multiset ℕ) ≠ {3} by decide, show ({4} : Multiset ℕ) ≠ 0 by decide,
      show ({4} : Multiset ℕ) ≠ {2} by decide, show ({4} : Multiset ℕ) ≠ {3} by decide,
      show ({4} : Multiset ℕ) ≠ {2, 2} by decide]
    norm_num
  -- Evaluate betaTerm 4 n on the 5 representatives
  let e4 : (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) × (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) ≃
      (Fin 4 → Equiv.Perm (Fin n)) :=
    { toFun := fun t i => match i with | 0 => t.1.1 | 1 => t.1.2 | 2 => t.2.1 | 3 => t.2.2
      invFun := fun f => ((f 0, f 1), (f 2, f 3))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun f => by ext i; fin_cases i <;> rfl }
  have hT1 : betaTerm 4 n β1 = (n.factorial : ℚ) *
      ∑ γ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
        ∑ σ₃ : Equiv.Perm (Fin n), ∑ σ₄ : Equiv.Perm (Fin n),
          gDelta (γ⁻¹ * σ₂ * γ * σ₂⁻¹) * gDelta (γ⁻¹ * σ₃ * γ * σ₃⁻¹) *
            gDelta (γ⁻¹ * σ₄ * γ * σ₄⁻¹) := by
    have hstep : betaTerm 4 n β1 =
        ∑ γ₁ : Equiv.Perm (Fin n), ∑ γ₂ : Equiv.Perm (Fin n),
          (∑ s₁ : Equiv.Perm (Fin n), gDelta (γ₁ * s₁ * γ₂ * s₁⁻¹)) *
          ((∑ s₂ : Equiv.Perm (Fin n), gDelta (γ₁ * s₂ * γ₂ * s₂⁻¹)) *
           (∑ s₃ : Equiv.Perm (Fin n), gDelta (γ₁ * s₃ * γ₂ * s₃⁻¹)) *
           (∑ s₄ : Equiv.Perm (Fin n), gDelta (γ₁ * s₄ * γ₂ * s₄⁻¹))) := by
      unfold betaTerm
      refine Finset.sum_congr rfl fun γ₁ _ => Finset.sum_congr rfl fun γ₂ _ => ?_
      rw [← Equiv.sum_comp e4, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fin.prod_univ_four]
      simp only [e4, β1, Equiv.Perm.coe_one, id_eq, Equiv.coe_fn_mk]
      simp_rw [← Finset.mul_sum]
      simp_rw [← Finset.sum_mul]
      simp_rw [← Finset.mul_sum]
      simp_rw [← Finset.sum_mul]
      simp_rw [← Finset.mul_sum]
      simp_rw [← Finset.sum_mul]
      ring
    rw [hstep, elim_gamma1_with_one]
    · congr 1
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ₂ _ => ?_
      conv_lhs => arg 1; rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ₃ _ => ?_
      rw [Finset.mul_sum]
    · intro s γ₁ γ₂
      have h1 := sum_gDelta_pow_conj_inv 1 s γ₁ γ₂
      simp only [pow_one] at h1
      rw [h1]
  have hT2 : betaTerm 4 n β2 = (n.factorial : ℚ) *
      ∑ γ : Equiv.Perm (Fin n), ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
        gDelta (γ * σ₁ * γ⁻¹ * σ₁⁻¹) * gDelta (γ ^ 2 * σ₂ * (γ ^ 2)⁻¹ * σ₂⁻¹) := by
    have hstep : betaTerm 4 n β2 =
        ∑ γ₁ : Equiv.Perm (Fin n), ∑ γ₂ : Equiv.Perm (Fin n),
          (∑ s₄ : Equiv.Perm (Fin n), gDelta (γ₁ * s₄ * γ₂ * s₄⁻¹)) *
          ((∑ s₃ : Equiv.Perm (Fin n), gDelta (γ₁ * s₃ * γ₂ * s₃⁻¹)) *
           (∑ s : Equiv.Perm (Fin n), gDelta (γ₁ ^ 2 * s * γ₂ ^ 2 * s⁻¹))) := by
      unfold betaTerm
      refine Finset.sum_congr rfl fun γ₁ _ => Finset.sum_congr rfl fun γ₂ _ => ?_
      rw [← Equiv.sum_comp e4, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fin.prod_univ_four]
      have h0 : β2 0 = 1 := by decide
      have h1 : β2 1 = 0 := by decide
      have h2 : β2 2 = 2 := by decide
      have h3 : β2 3 = 3 := by decide
      simp only [e4, h0, h1, h2, h3, Equiv.coe_fn_mk]
      have hre :
          (∑ s₁ : Equiv.Perm (Fin n), ∑ s₂ : Equiv.Perm (Fin n),
            ∑ s₃ : Equiv.Perm (Fin n), ∑ s₄ : Equiv.Perm (Fin n),
              gDelta (γ₁ * s₁ * γ₂ * s₂⁻¹) * gDelta (γ₁ * s₂ * γ₂ * s₁⁻¹) *
              gDelta (γ₁ * s₃ * γ₂ * s₃⁻¹) * gDelta (γ₁ * s₄ * γ₂ * s₄⁻¹)) =
          (∑ s₄ : Equiv.Perm (Fin n), gDelta (γ₁ * s₄ * γ₂ * s₄⁻¹)) *
          ((∑ s₃ : Equiv.Perm (Fin n), gDelta (γ₁ * s₃ * γ₂ * s₃⁻¹)) *
           (∑ s₁ : Equiv.Perm (Fin n), ∑ s₂ : Equiv.Perm (Fin n),
             gDelta (γ₁ * s₁ * γ₂ * s₂⁻¹) * gDelta (γ₁ * s₂ * γ₂ * s₁⁻¹))) := by
        simp_rw [← Finset.mul_sum]
        simp_rw [← Finset.sum_mul]
        simp_rw [← Finset.mul_sum]
        simp_rw [← Finset.sum_mul]
        ring
      rw [hre, cycleSum_two]
    rw [hstep, elim_gamma1_with_one]
    · congr 1
      refine Finset.sum_congr rfl fun γ _ => ?_
      have h1 : (∑ σ₁ : Equiv.Perm (Fin n), gDelta (γ⁻¹ * σ₁ * γ * σ₁⁻¹)) =
          ∑ σ₁ : Equiv.Perm (Fin n), gDelta (γ * σ₁ * γ⁻¹ * σ₁⁻¹) := by
        rw [sum_gDelta_comm_inv_eq_symP, sum_gDelta_comm_eq_symP]
      rw [h1, sum_gDelta_pow_neg_comm 2 γ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ₁ _ => Finset.mul_sum _ _ _
    · intro s γ₁ γ₂
      have h1 := sum_gDelta_pow_conj_inv 1 s γ₁ γ₂
      simp only [pow_one] at h1
      rw [h1, sum_gDelta_pow_conj_inv 2 s γ₁ γ₂]
  have hT3 : betaTerm 4 n β3 = (n.factorial : ℚ) *
      ∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
        gDelta (γ ^ 3 * σ * (γ ^ 3)⁻¹ * σ⁻¹) := by
    have hstep : betaTerm 4 n β3 =
        ∑ γ₁ : Equiv.Perm (Fin n), ∑ γ₂ : Equiv.Perm (Fin n),
          (∑ s₄ : Equiv.Perm (Fin n), gDelta (γ₁ * s₄ * γ₂ * s₄⁻¹)) *
          (∑ s : Equiv.Perm (Fin n), gDelta (γ₁ ^ 3 * s * γ₂ ^ 3 * s⁻¹)) := by
      unfold betaTerm
      refine Finset.sum_congr rfl fun γ₁ _ => Finset.sum_congr rfl fun γ₂ _ => ?_
      rw [← Equiv.sum_comp e4, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fin.prod_univ_four]
      have h0 : β3 0 = 1 := by decide
      have h1 : β3 1 = 2 := by decide
      have h2 : β3 2 = 0 := by decide
      have h3 : β3 3 = 3 := by decide
      simp only [e4, h0, h1, h2, h3, Equiv.coe_fn_mk]
      have hre :
          (∑ s₁ : Equiv.Perm (Fin n), ∑ s₂ : Equiv.Perm (Fin n),
            ∑ s₃ : Equiv.Perm (Fin n), ∑ s₄ : Equiv.Perm (Fin n),
              gDelta (γ₁ * s₁ * γ₂ * s₂⁻¹) * gDelta (γ₁ * s₂ * γ₂ * s₃⁻¹) *
              gDelta (γ₁ * s₃ * γ₂ * s₁⁻¹) * gDelta (γ₁ * s₄ * γ₂ * s₄⁻¹)) =
          (∑ s₄ : Equiv.Perm (Fin n), gDelta (γ₁ * s₄ * γ₂ * s₄⁻¹)) *
          (∑ s₁ : Equiv.Perm (Fin n), ∑ s₂ : Equiv.Perm (Fin n), ∑ s₃ : Equiv.Perm (Fin n),
            gDelta (γ₁ * s₁ * γ₂ * s₂⁻¹) * gDelta (γ₁ * s₂ * γ₂ * s₃⁻¹) *
            gDelta (γ₁ * s₃ * γ₂ * s₁⁻¹)) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        ring
      rw [hre, cycleSum_three]
    rw [hstep, elim_gamma1_with_one]
    · congr 1
      refine Finset.sum_congr rfl fun γ _ => sum_gDelta_pow_neg_comm 3 γ
    · intro s γ₁ γ₂
      exact sum_gDelta_pow_conj_inv 3 s γ₁ γ₂
  have hT4 : betaTerm 4 n β4 = (n.factorial : ℚ) *
      ∑ γ : Equiv.Perm (Fin n), ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
        gDelta (σ₁ ^ 2 * γ ^ 2) * gDelta (γ ^ 2 * σ₂ * (γ ^ 2)⁻¹ * σ₂⁻¹) := by
    have hstep : betaTerm 4 n β4 =
        ∑ γ₁ : Equiv.Perm (Fin n), ∑ γ₂ : Equiv.Perm (Fin n),
          (∑ s : Equiv.Perm (Fin n), gDelta (γ₁ ^ 2 * s * γ₂ ^ 2 * s⁻¹)) *
          (∑ t : Equiv.Perm (Fin n), gDelta (γ₁ ^ 2 * t * γ₂ ^ 2 * t⁻¹)) := by
      unfold betaTerm
      refine Finset.sum_congr rfl fun γ₁ _ => Finset.sum_congr rfl fun γ₂ _ => ?_
      rw [← Equiv.sum_comp e4, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fin.prod_univ_four]
      have h0 : β4 0 = 1 := by decide
      have h1 : β4 1 = 0 := by decide
      have h2 : β4 2 = 3 := by decide
      have h3 : β4 3 = 2 := by decide
      simp only [e4, h0, h1, h2, h3, Equiv.coe_fn_mk]
      have hre :
          (∑ s₁ : Equiv.Perm (Fin n), ∑ s₂ : Equiv.Perm (Fin n),
            ∑ s₃ : Equiv.Perm (Fin n), ∑ s₄ : Equiv.Perm (Fin n),
              gDelta (γ₁ * s₁ * γ₂ * s₂⁻¹) * gDelta (γ₁ * s₂ * γ₂ * s₁⁻¹) *
              gDelta (γ₁ * s₃ * γ₂ * s₄⁻¹) * gDelta (γ₁ * s₄ * γ₂ * s₃⁻¹)) =
          (∑ s₁ : Equiv.Perm (Fin n), ∑ s₂ : Equiv.Perm (Fin n),
            gDelta (γ₁ * s₁ * γ₂ * s₂⁻¹) * gDelta (γ₁ * s₂ * γ₂ * s₁⁻¹)) *
          (∑ s₃ : Equiv.Perm (Fin n), ∑ s₄ : Equiv.Perm (Fin n),
            gDelta (γ₁ * s₃ * γ₂ * s₄⁻¹) * gDelta (γ₁ * s₄ * γ₂ * s₃⁻¹)) := by
        have hassoc : ∀ s₁ s₂ s₃ s₄ : Equiv.Perm (Fin n),
            gDelta (γ₁ * s₁ * γ₂ * s₂⁻¹) * gDelta (γ₁ * s₂ * γ₂ * s₁⁻¹) *
            gDelta (γ₁ * s₃ * γ₂ * s₄⁻¹) * gDelta (γ₁ * s₄ * γ₂ * s₃⁻¹) =
            (gDelta (γ₁ * s₁ * γ₂ * s₂⁻¹) * gDelta (γ₁ * s₂ * γ₂ * s₁⁻¹)) *
            (gDelta (γ₁ * s₃ * γ₂ * s₄⁻¹) * gDelta (γ₁ * s₄ * γ₂ * s₃⁻¹)) := fun _ _ _ _ => by ring
        simp_rw [hassoc, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hre, cycleSum_two]
    rw [hstep]
    calc
      (∑ γ₁ : Equiv.Perm (Fin n), ∑ γ₂ : Equiv.Perm (Fin n),
        (∑ s : Equiv.Perm (Fin n), gDelta (γ₁ ^ 2 * s * γ₂ ^ 2 * s⁻¹)) *
        (∑ t : Equiv.Perm (Fin n), gDelta (γ₁ ^ 2 * t * γ₂ ^ 2 * t⁻¹)))
          = ∑ γ₂ : Equiv.Perm (Fin n), ∑ s : Equiv.Perm (Fin n), ∑ γ₁ : Equiv.Perm (Fin n),
              gDelta (γ₁ ^ 2 * s * γ₂ ^ 2 * s⁻¹) *
              (∑ t : Equiv.Perm (Fin n), gDelta (γ₁ ^ 2 * t * γ₂ ^ 2 * t⁻¹)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun γ₂ _ => ?_
            simp_rw [Finset.sum_mul]
            exact Finset.sum_comm
      _ = ∑ γ₂ : Equiv.Perm (Fin n), ∑ s : Equiv.Perm (Fin n), ∑ σ₁ : Equiv.Perm (Fin n),
            gDelta (σ₁ ^ 2 * γ₂ ^ 2) *
            (∑ σ₂ : Equiv.Perm (Fin n), gDelta (γ₂ ^ 2 * σ₂ * (γ₂ ^ 2)⁻¹ * σ₂⁻¹)) := by
            refine Finset.sum_congr rfl fun γ₂ _ => Finset.sum_congr rfl fun s _ => ?_
            rw [← Equiv.sum_comp (MulAut.conj s).toEquiv]
            refine Finset.sum_congr rfl fun σ₁ _ => ?_
            change gDelta ((s * σ₁ * s⁻¹) ^ 2 * s * γ₂ ^ 2 * s⁻¹) *
                (∑ t : Equiv.Perm (Fin n), gDelta ((s * σ₁ * s⁻¹) ^ 2 * t * γ₂ ^ 2 * t⁻¹)) = _
            have hd1 : gDelta ((s * σ₁ * s⁻¹) ^ 2 * s * γ₂ ^ 2 * s⁻¹) = gDelta (σ₁ ^ 2 * γ₂ ^ 2) := by
              rw [conj_pow]
              have heq : s * σ₁ ^ 2 * s⁻¹ * s * γ₂ ^ 2 * s⁻¹ = s * (σ₁ ^ 2 * γ₂ ^ 2) * s⁻¹ := by group
              rw [heq, gDelta_conj]
            rw [hd1]
            by_cases h0 : σ₁ ^ 2 * γ₂ ^ 2 = 1
            · rw [show gDelta (σ₁ ^ 2 * γ₂ ^ 2) = 1 by simp [gDelta, h0], one_mul, one_mul]
              have hinv : σ₁ ^ 2 = (γ₂ ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left h0
              rw [sum_gDelta_pow_conj_inv 2 s σ₁ γ₂, hinv, ← inv_pow]
              exact sum_gDelta_pow_neg_comm 2 γ₂
            · simp [gDelta, h0]
      _ = (n.factorial : ℚ) * ∑ γ : Equiv.Perm (Fin n), ∑ σ₁ : Equiv.Perm (Fin n),
            ∑ σ₂ : Equiv.Perm (Fin n),
              gDelta (σ₁ ^ 2 * γ ^ 2) * gDelta (γ ^ 2 * σ₂ * (γ ^ 2)⁻¹ * σ₂⁻¹) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun γ _ => ?_
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
            congr 1
            refine Finset.sum_congr rfl fun σ₁ _ => Finset.mul_sum _ _ _
  have hT5 : betaTerm 4 n β5 = (n.factorial : ℚ) *
      ∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n), gDelta (σ ^ 4 * γ ^ 4) := by
    have hstep : betaTerm 4 n β5 =
        ∑ γ₁ : Equiv.Perm (Fin n), ∑ γ₂ : Equiv.Perm (Fin n),
          ∑ s : Equiv.Perm (Fin n), gDelta (γ₁ ^ 4 * s * γ₂ ^ 4 * s⁻¹) := by
      unfold betaTerm
      refine Finset.sum_congr rfl fun γ₁ _ => Finset.sum_congr rfl fun γ₂ _ => ?_
      rw [← Equiv.sum_comp e4, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fin.prod_univ_four]
      have h0 : β5 0 = 1 := by decide
      have h1 : β5 1 = 2 := by decide
      have h2 : β5 2 = 3 := by decide
      have h3 : β5 3 = 0 := by decide
      simp only [e4, h0, h1, h2, h3, Equiv.coe_fn_mk]
      exact cycleSum_four γ₁ γ₂
    rw [hstep, elim_gamma1_single 4]
    congr 1
    rw [Finset.sum_comm]
  rw [hS4, hT1, hT2, hT3, hT4, hT5, hfact]
  field_simp [hnf]
  ring

/-! ### Cycle type of square helper for Claim 10 -/

private lemma cycleType_sq_of_isCycle {α : Type*} [Fintype α] [DecidableEq α]
    {c : Equiv.Perm α} (hc : c.IsCycle) :
    (c ^ 2).cycleType =
      if Odd c.support.card then {c.support.card}
      else if c.support.card = 2 then 0
      else {c.support.card / 2, c.support.card / 2} := by
  have hord : orderOf c = c.support.card := hc.orderOf
  have hge2 : 2 ≤ c.support.card := Equiv.Perm.IsCycle.two_le_card_support hc
  split_ifs with hodd h2
  · have hcop : Nat.Coprime 2 (orderOf c) := by
      rw [hord]
      exact Nat.coprime_two_left.mpr hodd
    have hcyc2 : (c ^ 2).IsCycle := hc.pow_iff.mpr hcop
    rw [hcyc2.cycleType, Equiv.Perm.support_pow_coprime hcop]
  · have hc2 : c ^ 2 = 1 := by
      rw [← h2, ← hord, pow_orderOf_eq_one]
    rw [hc2, Equiv.Perm.cycleType_one]
  · have heven : Even c.support.card := Nat.not_odd_iff_even.mp hodd
    rcases heven with ⟨k, hk⟩
    have hk2 : 2 ≤ k := by omega
    have hL : c.support.card = 2 * k := by omega
    have hhalf : c.support.card / 2 = k := by omega
    rw [hhalf]
    obtain ⟨x, hx⟩ := hc.nonempty_support
    have hcx : c x ∈ c.support := Equiv.Perm.apply_mem_support.mpr hx
    have hpow_inj : ∀ i j : ℕ, i < 2 * k → j < 2 * k → (c ^ i) x = (c ^ j) x → i = j := by
      have hfix_zero : ∀ m : ℕ, m < 2 * k → (c ^ m) x = x → m = 0 := by
        intro m hm hmx
        by_contra hm0
        have hcm : c ^ m = 1 := by
          ext y
          by_cases hy : y ∈ c.support
          · obtain ⟨r, hr⟩ := hc.exists_pow_eq (Equiv.Perm.mem_support.mp hx) (Equiv.Perm.mem_support.mp hy)
            rw [← hr, ← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply, hmx]
            rfl
          · have hcy : c y = y := Equiv.Perm.notMem_support.mp hy
            have hpow_fix : ∀ t : ℕ, (c ^ t) y = y := fun t => by
              induction t with
              | zero => rfl
              | succ t ih => rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, ih, hcy]
            exact hpow_fix m
        have hdvd : orderOf c ∣ m := orderOf_dvd_of_pow_eq_one hcm
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd
        omega
      intro i j hi hj hij
      rcases le_total i j with hle | hle
      · have hdiff : (c ^ (j - i)) x = x := by
          have : (c ^ i) ((c ^ (j - i)) x) = (c ^ i) x := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hle, hij]
          exact (c ^ i).injective this
        have := hfix_zero (j - i) (by omega) hdiff
        omega
      · have hdiff : (c ^ (i - j)) x = x := by
          have : (c ^ j) ((c ^ (i - j)) x) = (c ^ j) x := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hle, hij.symm]
          exact (c ^ j).injective this
        have := hfix_zero (i - j) (by omega) hdiff
        omega
    have hsupp_eq : c.support = (Finset.range (2 * k)).image (fun i => (c ^ i) x) := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨i, hi⟩ := hc.exists_pow_eq (Equiv.Perm.mem_support.mp hx) (Equiv.Perm.mem_support.mp hy)
        refine Finset.mem_image.mpr ⟨i % (2 * k), Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
        rw [← hL, ← hord, pow_mod_orderOf, hi]
      · rw [Finset.card_image_of_injOn]
        · rw [Finset.card_range, hL]
        · intro i hi j hj hij
          exact hpow_inj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
    let c₁ : Equiv.Perm α := (c ^ 2).cycleOf x
    let c₂ : Equiv.Perm α := (c ^ 2).cycleOf (c x)
    have hmem_even : ∀ y : α, y ∈ c₁.support ↔ ∃ j < k, y = (c ^ (2 * j)) x := by
      intro y
      have hne_x : (c ^ 2) x ≠ x := by
        intro h
        have := hpow_inj 2 0 (by omega) (by omega) (by simpa using h)
        omega
      rw [Equiv.Perm.mem_support_cycleOf_iff]
      constructor
      · rintro ⟨hsc, _⟩
        obtain ⟨j, _, _, hj⟩ := hsc.exists_pow_eq
        refine ⟨j % k, Nat.mod_lt _ (by omega), ?_⟩
        rw [← hj]
        have h2k : (c ^ 2) ^ k = 1 := by
          rw [← pow_mul, ← hL, ← hord, pow_orderOf_eq_one]
        have hord2 : orderOf (c ^ 2) ∣ k := orderOf_dvd_of_pow_eq_one h2k
        have hmod : j % k ≡ j [MOD orderOf (c ^ 2)] := (Nat.mod_modEq j k).of_dvd hord2
        have hp := (pow_eq_pow_iff_modEq (x := c ^ 2)).mpr hmod
        rw [← hp, ← pow_mul]
      · rintro ⟨j, hj, rfl⟩
        refine ⟨⟨(j : ℤ), by rw [zpow_natCast, ← pow_mul]⟩, Equiv.Perm.mem_support.mpr hne_x⟩
    have hmem_odd : ∀ y : α, y ∈ c₂.support ↔ ∃ j < k, y = (c ^ (2 * j + 1)) x := by
      intro y
      have hne_cx : (c ^ 2) (c x) ≠ c x := by
        intro h
        have h' : (c ^ 3) x = (c ^ 1) x := by simpa [pow_succ, pow_one, mul_assoc] using h
        have := hpow_inj 3 1 (by omega) (by omega) h'
        omega
      rw [Equiv.Perm.mem_support_cycleOf_iff]
      constructor
      · rintro ⟨hsc, _⟩
        obtain ⟨j, _, _, hj⟩ := hsc.exists_pow_eq
        refine ⟨j % k, Nat.mod_lt _ (by omega), ?_⟩
        rw [← hj]
        have h2k : (c ^ 2) ^ k = 1 := by
          rw [← pow_mul, ← hL, ← hord, pow_orderOf_eq_one]
        have hord2 : orderOf (c ^ 2) ∣ k := orderOf_dvd_of_pow_eq_one h2k
        have hmod : j % k ≡ j [MOD orderOf (c ^ 2)] := (Nat.mod_modEq j k).of_dvd hord2
        have hp := (pow_eq_pow_iff_modEq (x := c ^ 2)).mpr hmod
        rw [← hp, ← pow_mul, pow_succ, Equiv.Perm.coe_mul, Function.comp_apply]
      · rintro ⟨j, hj, rfl⟩
        refine ⟨⟨(j : ℤ), ?_⟩, Equiv.Perm.mem_support.mpr hne_cx⟩
        rw [zpow_natCast, ← pow_mul, pow_succ, Equiv.Perm.coe_mul, Function.comp_apply]
    have hc₁_cyc : c₁.IsCycle := by
      apply Equiv.Perm.isCycle_cycleOf
      intro h
      have := hpow_inj 2 0 (by omega) (by omega) (by simpa using h)
      omega
    have hc₂_cyc : c₂.IsCycle := by
      apply Equiv.Perm.isCycle_cycleOf
      intro h
      have h' : (c ^ 3) x = (c ^ 1) x := by simpa [pow_succ, pow_one, mul_assoc] using h
      have := hpow_inj 3 1 (by omega) (by omega) h'
      omega
    have hdisj : c₁.Disjoint c₂ := by
      rw [Equiv.Perm.disjoint_iff_disjoint_support, Finset.disjoint_left]
      intro y hy1 hy2
      rcases (hmem_even y).mp hy1 with ⟨j1, hj1, rfl⟩
      rcases (hmem_odd _).mp hy2 with ⟨j2, hj2, hEq⟩
      have := hpow_inj (2 * j1) (2 * j2 + 1) (by omega) (by omega) hEq
      omega
    have hprod : c₁ * c₂ = c ^ 2 := by
      ext y
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      by_cases hy : y ∈ c.support
      · rw [hsupp_eq, Finset.mem_image] at hy
        rcases hy with ⟨i, hi, rfl⟩
        rw [Finset.mem_range] at hi
        rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · have hy2 : (c ^ (j + j)) x ∉ c₂.support := by
            rw [hmem_odd]
            rintro ⟨j2, hj2, hEq⟩
            have := hpow_inj (j + j) (2 * j2 + 1) (by omega) (by omega) hEq
            omega
          have hy1 : (c ^ (j + j)) x ∈ c₁.support :=
            (hmem_even _).mpr ⟨j, by omega, by ring_nf⟩
          rw [Equiv.Perm.notMem_support.mp hy2]
          exact Equiv.Perm.SameCycle.cycleOf_apply
            ((Equiv.Perm.mem_support_cycleOf_iff.mp hy1).1)
        · have hy2 : (c ^ (2 * j + 1)) x ∈ c₂.support :=
            (hmem_odd _).mpr ⟨j, by omega, rfl⟩
          have hc2y : c₂ ((c ^ (2 * j + 1)) x) = (c ^ 2) ((c ^ (2 * j + 1)) x) :=
            Equiv.Perm.SameCycle.cycleOf_apply
              ((Equiv.Perm.mem_support_cycleOf_iff.mp hy2).1)
          rw [hc2y]
          have hnot1 : (c ^ 2) ((c ^ (2 * j + 1)) x) ∉ c₁.support := by
            intro h1
            have h2mem : (c ^ 2) ((c ^ (2 * j + 1)) x) ∈ c₂.support :=
              hc2y ▸ Equiv.Perm.apply_mem_support.mpr hy2
            exact Finset.disjoint_left.mp (Equiv.Perm.disjoint_iff_disjoint_support.mp hdisj) h1 h2mem
          exact Equiv.Perm.notMem_support.mp hnot1
      · have hfix : c y = y := Equiv.Perm.notMem_support.mp hy
        have hfix2 : (c ^ 2) y = y := by simp [sq, hfix]
        have hn1 : y ∉ c₁.support := fun h1 =>
          hy (by rcases (hmem_even y).mp h1 with ⟨j, hj, rfl⟩; rw [hsupp_eq]; exact Finset.mem_image.mpr ⟨2 * j, Finset.mem_range.mpr (by omega), rfl⟩)
        have hn2 : y ∉ c₂.support := fun h2 =>
          hy (by rcases (hmem_odd y).mp h2 with ⟨j, hj, rfl⟩; rw [hsupp_eq]; exact Finset.mem_image.mpr ⟨2 * j + 1, Finset.mem_range.mpr (by omega), rfl⟩)
        rw [Equiv.Perm.notMem_support.mp hn2, Equiv.Perm.notMem_support.mp hn1, hfix2]
    have hcard1 : c₁.support.card = k := by
      have hset : c₁.support = (Finset.range k).image (fun j => (c ^ (2 * j)) x) := by
        ext y
        simp only [hmem_even, Finset.mem_image, Finset.mem_range]
        exact exists_congr fun j => and_congr_right fun _ => eq_comm
      rw [hset, Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb hab
      have := hpow_inj (2 * a) (2 * b) (by have := Finset.mem_range.mp ha; omega)
        (by have := Finset.mem_range.mp hb; omega) hab
      omega
    have hcard2 : c₂.support.card = k := by
      have hset : c₂.support = (Finset.range k).image (fun j => (c ^ (2 * j + 1)) x) := by
        ext y
        simp only [hmem_odd, Finset.mem_image, Finset.mem_range]
        exact exists_congr fun j => and_congr_right fun _ => eq_comm
      rw [hset, Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb hab
      have := hpow_inj (2 * a + 1) (2 * b + 1) (by have := Finset.mem_range.mp ha; omega)
        (by have := Finset.mem_range.mp hb; omega) hab
      omega
    rw [← hprod, hdisj.cycleType_mul, hc₁_cyc.cycleType, hc₂_cyc.cycleType, hcard1, hcard2]
    rfl

private lemma cycleType_sq_count {n : ℕ} (γ : Equiv.Perm (Fin n)) :
    ∀ k : ℕ, 1 ≤ k →
      (permPartition (γ ^ 2)).parts.count k =
        if Odd k then
          (permPartition γ).parts.count k + 2 * (permPartition γ).parts.count (2 * k)
        else
          2 * (permPartition γ).parts.count (2 * k) := by
  -- First prove for cycleType count when k ≥ 2 by cycle_induction_on
  have hct_ge2 : ∀ (σ : Equiv.Perm (Fin n)) (k : ℕ), 2 ≤ k →
      (σ ^ 2).cycleType.count k =
        if Odd k then σ.cycleType.count k + 2 * σ.cycleType.count (2 * k)
        else 2 * σ.cycleType.count (2 * k) := by
    intro σ
    induction σ using Equiv.Perm.cycle_induction_on with
    | base_one =>
      intro k _
      simp
    | base_cycles c hc =>
      intro k hk
      rw [cycleType_sq_of_isCycle hc, hc.cycleType]
      have hc2 : 2 ≤ c.support.card := hc.two_le_card_support
      by_cases hodd : Odd c.support.card
      · rw [if_pos hodd]
        have hne2k : 2 * k ≠ c.support.card := by
          intro h; rw [← h] at hodd; exact Nat.not_odd_iff_even.mpr ⟨k, by omega⟩ hodd
        by_cases hk_odd : Odd k
        · rw [if_pos hk_odd]
          simp [Multiset.count_singleton, hne2k]
        · rw [if_neg hk_odd]
          have hne_k : k ≠ c.support.card := by
            intro h; rw [← h] at hodd; exact hk_odd hodd
          simp [Multiset.count_singleton, hne_k, hne2k]
      · rw [if_neg hodd]
        by_cases h2 : c.support.card = 2
        · rw [if_pos h2, h2]
          by_cases hk_odd : Odd k
          · rw [if_pos hk_odd]
            have hne_k : k ≠ 2 := by
              intro h; rw [h] at hk_odd; exact absurd hk_odd (by decide)
            simp [Multiset.count_singleton, hne_k, show 2 * k ≠ 2 by omega]
          · rw [if_neg hk_odd]
            simp [Multiset.count_singleton, show 2 * k ≠ 2 by omega]
        · rw [if_neg h2]
          have heven : Even c.support.card := Nat.not_odd_iff_even.mp hodd
          rcases heven with ⟨m, hm⟩
          have hm2 : c.support.card / 2 = m := by omega
          have hiff : k = m ↔ 2 * k = c.support.card := by omega
          by_cases hk_odd : Odd k
          · rw [if_pos hk_odd]
            have hne_k : k ≠ c.support.card := by
              intro h; rw [h] at hk_odd; exact hodd hk_odd
            simp [hm2, Multiset.count_cons, Multiset.count_singleton, hne_k, hiff]
            split_ifs <;> omega
          · rw [if_neg hk_odd]
            simp [hm2, Multiset.count_cons, Multiset.count_singleton, hiff]
            split_ifs <;> omega
    | induction_disjoint c τ hd _ ihc ihτ =>
      intro k hk
      have hmul : (c * τ) ^ 2 = c ^ 2 * τ ^ 2 := by
        rw [sq, sq, sq]
        have hcomm : c * τ = τ * c := hd.commute
        calc c * τ * (c * τ) = c * (τ * c) * τ := by group
          _ = c * (c * τ) * τ := by rw [← hcomm]
          _ = c * c * (τ * τ) := by group
      have hdisj2 : (c ^ 2).Disjoint (τ ^ 2) := by
        have := hd.pow_disjoint_pow (m := 2) (n := 2)
        exact this
      rw [hmul, hdisj2.cycleType_mul, hd.cycleType_mul, Multiset.count_add, Multiset.count_add,
        Multiset.count_add, ihc k hk, ihτ k hk]
      split_ifs <;> omega
  have hcount_ge2 : ∀ (σ : Equiv.Perm (Fin n)) (k : ℕ), 2 ≤ k →
      (permPartition σ).parts.count k = σ.cycleType.count k := fun σ k hk => by
    simp only [permPartition, Multiset.count_add, Multiset.count_replicate]
    have : 1 ≠ k := by omega
    simp [this]
  have hcount_1 : ∀ σ : Equiv.Perm (Fin n),
      (permPartition σ).parts.count 1 = n - σ.cycleType.sum := fun σ => by
    simp only [permPartition, Multiset.count_add, Multiset.count_replicate_self,
      ← Equiv.Perm.sum_cycleType]
    have h0 : σ.cycleType.count 1 = 0 := Multiset.count_eq_zero.mpr fun h => by
      have := Equiv.Perm.two_le_of_mem_cycleType h
      omega
    rw [h0, zero_add]
  intro k hk
  by_cases hk1 : k = 1
  · subst hk1
    simp only [odd_one, ↓reduceIte, mul_one]
    rw [hcount_1, hcount_1, hcount_ge2 γ 2 (le_refl 2)]
    -- Prove γ.cycleType.sum = (γ ^ 2).cycleType.sum + 2 * γ.cycleType.count 2 by cycle_induction_on
    have hsum2 : ∀ σ : Equiv.Perm (Fin n),
        σ.cycleType.sum = (σ ^ 2).cycleType.sum + 2 * σ.cycleType.count 2 := by
      intro σ
      induction σ using Equiv.Perm.cycle_induction_on with
      | base_one => simp
      | base_cycles c hc =>
        rw [cycleType_sq_of_isCycle hc, hc.cycleType]
        have hc2 : 2 ≤ c.support.card := hc.two_le_card_support
        split_ifs with hodd h2
        · have hne : 2 ≠ c.support.card := by
            intro h; rw [← h] at hodd; exact absurd hodd (by decide)
          simp [Multiset.count_singleton, hne]
        · simp [h2]
        · have heven : Even c.support.card := Nat.not_odd_iff_even.mp hodd
          rcases heven with ⟨m, hm⟩
          have hm2 : c.support.card / 2 = m := by omega
          simp [hm2, Ne.symm h2]
          omega
      | induction_disjoint c τ hd _ ihc ihτ =>
        have hmul : (c * τ) ^ 2 = c ^ 2 * τ ^ 2 := by
          rw [sq, sq, sq]
          have hcomm : c * τ = τ * c := hd.commute
          calc c * τ * (c * τ) = c * (τ * c) * τ := by group
            _ = c * (c * τ) * τ := by rw [← hcomm]
            _ = c * c * (τ * τ) := by group
        have hdisj2 : (c ^ 2).Disjoint (τ ^ 2) := hd.pow_disjoint_pow (m := 2) (n := 2)
        rw [hmul, hdisj2.cycleType_mul, hd.cycleType_mul, Multiset.sum_add, Multiset.sum_add,
          Multiset.count_add, ihc, ihτ]
        omega
    have hle : γ.cycleType.sum ≤ n := by simpa using γ.sum_cycleType_le
    have hs := hsum2 γ
    omega
  · have hk2 : 2 ≤ k := by omega
    rw [hcount_ge2 (γ ^ 2) k hk2, hcount_ge2 γ k hk2, hcount_ge2 γ (2 * k) (by omega)]
    exact hct_ge2 γ k hk2

theorem prove_claim_10 : claim_10 := by
  intro n
  have hfact_ne : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hinner' : ∀ γ : Equiv.Perm (Fin n),
      (∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
        gDelta (γ * σ₁ * γ⁻¹ * σ₁⁻¹) * gDelta (γ ^ 2 * σ₂ * (γ ^ 2)⁻¹ * σ₂⁻¹)) =
      (symP n (permPartition γ) : ℚ) * (symP n (permPartition (γ ^ 2)) : ℚ) := fun γ => by
    simp_rw [← Finset.mul_sum, sum_gDelta_comm_eq_symP (γ ^ 2), ← Finset.sum_mul,
      sum_gDelta_comm_eq_symP γ]
  simp_rw [hinner']
  have hsq_symP : ∀ γ : Equiv.Perm (Fin n),
      symP n (permPartition (γ ^ 2)) =
      (∏ j ∈ Finset.Icc 1 (n / 2),
        (2 * j) ^ (2 * (permPartition γ).parts.count (4 * j)) *
        (2 * (permPartition γ).parts.count (4 * j)).factorial) *
      (∏ j ∈ Finset.Icc 0 (n / 2),
        (2 * j + 1) ^ ((permPartition γ).parts.count (2 * j + 1) +
          2 * (permPartition γ).parts.count (4 * j + 2)) *
        ((permPartition γ).parts.count (2 * j + 1) +
          2 * (permPartition γ).parts.count (4 * j + 2)).factorial) := by
    intro γ
    let f : ℕ → ℕ := fun k =>
      k ^ ((permPartition (γ ^ 2)).parts.count k) * ((permPartition (γ ^ 2)).parts.count k).factorial
    have hzero : ∀ k : ℕ, n < k → f k = 1 := fun k hk => by
      have hcnt : (permPartition (γ ^ 2)).parts.count k = 0 :=
        Multiset.count_eq_zero.mpr fun hmem => by
          have hle := (Multiset.le_sum_of_mem hmem).trans_eq (permPartition (γ ^ 2)).parts_sum
          omega
      simp [f, hcnt]
    have hsplit : symP n (permPartition (γ ^ 2)) =
        (∏ k ∈ (Finset.Icc 1 n).filter (fun k => Even k), f k) *
        (∏ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ Even k), f k) := by
      unfold symP
      exact (Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 n) (fun k => Even k) f).symm
    have heven_prod :
        (∏ k ∈ (Finset.Icc 1 n).filter (fun k => Even k), f k) =
        ∏ j ∈ Finset.Icc 1 (n / 2),
          (2 * j) ^ (2 * (permPartition γ).parts.count (4 * j)) *
          (2 * (permPartition γ).parts.count (4 * j)).factorial := by
      rw [Finset.prod_bij (fun k _ => k / 2)]
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        rcases hk.2 with ⟨j, hj⟩
        omega
      · intro a ha b hb hab
        simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb
        rcases ha.2 with ⟨ja, hja⟩
        rcases hb.2 with ⟨jb, hjb⟩
        omega
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        refine ⟨2 * j, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, ⟨j, by omega⟩⟩
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk
        rcases hk.2 with ⟨j, hj⟩
        have hkj : k = 2 * j := by omega
        have hkdiv : k / 2 = j := by omega
        rw [hkdiv, hkj]
        have hcnt := cycleType_sq_count γ (2 * j) (by omega)
        have hnotodd : ¬ Odd (2 * j) := Nat.not_odd_iff_even.mpr ⟨j, by omega⟩
        simp only [f, hcnt, hnotodd, ↓reduceIte, show 2 * (2 * j) = 4 * j by omega]
    have hodd_prod :
        (∏ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ Even k), f k) =
        ∏ j ∈ Finset.Icc 0 (n / 2),
          (2 * j + 1) ^ ((permPartition γ).parts.count (2 * j + 1) +
            2 * (permPartition γ).parts.count (4 * j + 2)) *
          ((permPartition γ).parts.count (2 * j + 1) +
            2 * (permPartition γ).parts.count (4 * j + 2)).factorial := by
      have hsub : ((Finset.Icc 1 n).filter (fun k => ¬ Even k)) =
          ((Finset.Icc 0 (n / 2)).image (fun j => 2 * j + 1)).filter (fun k => k ≤ n) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨hk1, hkn⟩, hne⟩
          rcases Nat.not_even_iff_odd.mp hne with ⟨j, rfl⟩
          exact ⟨⟨j, ⟨by omega, by omega⟩, rfl⟩, hkn⟩
        · rintro ⟨⟨j, ⟨_, _⟩, rfl⟩, hkn⟩
          exact ⟨⟨by omega, hkn⟩, Nat.not_even_iff_odd.mpr ⟨j, rfl⟩⟩
      have hpad :
          (∏ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ Even k), f k) =
          ∏ k ∈ (Finset.Icc 0 (n / 2)).image (fun j => 2 * j + 1), f k := by
        rw [hsub]
        apply Finset.prod_subset (Finset.filter_subset _ _)
        intro k hk hnot
        simp only [Finset.mem_filter, hk, true_and, not_le] at hnot
        exact hzero k hnot
      rw [hpad, Finset.prod_image (fun a _ b _ hab => by omega)]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hcnt := cycleType_sq_count γ (2 * j + 1) (by omega)
      have hoddj : Odd (2 * j + 1) := ⟨j, rfl⟩
      simp only [f, hcnt, hoddj, ↓reduceIte, show 2 * (2 * j + 1) = 4 * j + 2 by omega]
    rw [hsplit, heven_prod, hodd_prod]
  simp_rw [hsq_symP]
  rw [← Finset.sum_fiberwise_of_maps_to (g := permPartition) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hconst : ∀ γ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permPartition σ = p),
      (symP n (permPartition γ) : ℚ) *
        (((∏ j ∈ Finset.Icc 1 (n / 2),
          (2 * j) ^ (2 * (permPartition γ).parts.count (4 * j)) *
          (2 * (permPartition γ).parts.count (4 * j)).factorial) *
        (∏ j ∈ Finset.Icc 0 (n / 2),
          (2 * j + 1) ^ ((permPartition γ).parts.count (2 * j + 1) +
            2 * (permPartition γ).parts.count (4 * j + 2)) *
          ((permPartition γ).parts.count (2 * j + 1) +
            2 * (permPartition γ).parts.count (4 * j + 2)).factorial) : ℕ) : ℚ) =
      (symP n p : ℚ) *
        (((∏ j ∈ Finset.Icc 1 (n / 2),
          (2 * j) ^ (2 * p.parts.count (4 * j)) *
          (2 * p.parts.count (4 * j)).factorial) *
        (∏ j ∈ Finset.Icc 0 (n / 2),
          (2 * j + 1) ^ (p.parts.count (2 * j + 1) +
            2 * p.parts.count (4 * j + 2)) *
          (p.parts.count (2 * j + 1) +
            2 * p.parts.count (4 * j + 2)).factorial) : ℕ) : ℚ) := fun γ hγ => by
    rw [(Finset.mem_filter.mp hγ).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard_mul : ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permPartition σ = p)).card : ℚ) *
      (symP n p : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast card_permPartition_mul_symP n p
  let A : ℚ :=
    (((∏ j ∈ Finset.Icc 1 (n / 2),
      (2 * j) ^ (2 * p.parts.count (4 * j)) *
      (2 * p.parts.count (4 * j)).factorial) *
    (∏ j ∈ Finset.Icc 0 (n / 2),
      (2 * j + 1) ^ (p.parts.count (2 * j + 1) +
        2 * p.parts.count (4 * j + 2)) *
      (p.parts.count (2 * j + 1) +
        2 * p.parts.count (4 * j + 2)).factorial) : ℕ) : ℚ)
  change 1 / (n.factorial : ℚ) *
    (((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permPartition σ = p)).card : ℚ) *
      ((symP n p : ℚ) * A)) = A
  calc
    1 / (n.factorial : ℚ) *
      (((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permPartition σ = p)).card : ℚ) *
        ((symP n p : ℚ) * A))
        = (1 / (n.factorial : ℚ)) *
            ((((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permPartition σ = p)).card : ℚ) *
              (symP n p : ℚ)) * A) := by ring
    _ = (1 / (n.factorial : ℚ)) * ((n.factorial : ℚ) * A) := by rw [hcard_mul]
    _ = A := by field_simp [hfact_ne]

/-! ### Cycle type of diagonal embedding helper for Claim 11 -/

private lemma diagEmbed_injective (d n : ℕ) (hd : 0 < d) :
    Function.Injective (diagEmbed d n) := by
  intro g₁ g₂ h
  apply Equiv.ext
  intro i
  have hi := congrArg (fun f : Equiv.Perm (Fin d × Fin n) => (f (⟨0, hd⟩, i)).2) h
  exact hi

private lemma cycleType_diagEmbed (d n : ℕ) (g : Equiv.Perm (Fin n)) :
    (diagEmbed d n g).cycleType = d • g.cycleType := by
  -- Express diagEmbed d n g as disjoint product over k : Fin d of single-fiber permutations
  let fiberEquiv (k : Fin d) : Fin n ≃ {x : Fin d × Fin n // x.1 = k} :=
    { toFun := fun i => ⟨(k, i), rfl⟩
      invFun := fun x => x.1.2
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨k', i⟩, hk⟩ => by cases hk; rfl }
  let fiberPerm (k : Fin d) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin d × Fin n) :=
    σ.extendDomain (fiberEquiv k)
  have hfiber_apply : ∀ k : Fin d, ∀ σ : Equiv.Perm (Fin n), ∀ x : Fin d × Fin n,
      fiberPerm k σ x = if x.1 = k then (k, σ x.2) else x := fun k σ ⟨k', i⟩ => by
    by_cases h : k' = k
    · subst h
      simp only [fiberPerm, ↓reduceIte]
      rw [Equiv.Perm.extendDomain_apply_subtype]
      · rfl
      · rfl
    · simp only [fiberPerm, h, ↓reduceIte]
      exact Equiv.Perm.extendDomain_apply_not_subtype _ _ h
  have hdisj : Set.Pairwise (Finset.univ : Finset (Fin d))
      (fun k₁ k₂ => (fiberPerm k₁ g).Disjoint (fiberPerm k₂ g)) := by
    intro k₁ _ k₂ _ hne ⟨k', i⟩
    by_cases h1 : k' = k₁
    · right
      rw [hfiber_apply, if_neg (by rw [h1]; exact hne)]
    · left
      rw [hfiber_apply, if_neg h1]
  have hprod : (Finset.univ : Finset (Fin d)).noncommProd (fun k => fiberPerm k g)
      (hdisj.imp fun _ _ => Equiv.Perm.Disjoint.commute) = diagEmbed d n g := by
    have hsub : ∀ (s : Finset (Fin d)) (hs : (s : Set (Fin d)).Pairwise fun k₁ k₂ =>
        Commute (fiberPerm k₁ g) (fiberPerm k₂ g)) (x : Fin d × Fin n),
        s.noncommProd (fun k => fiberPerm k g) hs x =
          if x.1 ∈ s then (x.1, g x.2) else x := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _ x; simp
      | insert a s ha ih =>
        intro hs x
        rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Equiv.Perm.coe_mul, Function.comp_apply,
          ih (hs.mono (by simp)), hfiber_apply]
        by_cases hxs : x.1 ∈ s
        · have hne : x.1 ≠ a := fun heq => ha (heq ▸ hxs)
          simp [hxs, hne]
        · by_cases hxa : x.1 = a
          · subst hxa
            simp [hxs]
          · simp [hxs, hxa]
    ext ⟨k, i⟩
    · simp [hsub, diagEmbed]
    · simp [hsub, diagEmbed]
  rw [← hprod, Equiv.Perm.Disjoint.cycleType_noncommProd hdisj]
  have hct_each : ∀ k : Fin d, (fiberPerm k g).cycleType = g.cycleType := fun k =>
    Equiv.Perm.cycleType_extendDomain _
  simp_rw [hct_each]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

private lemma card_centralizer_diagEmbed (d n : ℕ) (g : Equiv.Perm (Fin n)) :
    Nat.card (Subgroup.centralizer ({diagEmbed d n g} : Set (Equiv.Perm (Fin d × Fin n)))) =
      ∏ i ∈ Finset.Icc 1 n, i ^ (d * (permPartition g).parts.count i) *
        (d * (permPartition g).parts.count i).factorial := by
  rw [Equiv.Perm.nat_card_centralizer, cycleType_diagEmbed, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  have hsum : (d • g.cycleType).sum = d * g.cycleType.sum := by
    simp [Multiset.sum_nsmul]
  have hprod : (d • g.cycleType).prod = g.cycleType.prod ^ d := by
    simp [Multiset.prod_nsmul]
  have hle : g.cycleType.sum ≤ n := by simpa using g.sum_cycleType_le
  have hsub : d * n - d * g.cycleType.sum = d * (n - g.cycleType.sum) := (Nat.mul_sub d n _).symm
  have hcount_ge2 : ∀ i : ℕ, 2 ≤ i → (permPartition g).parts.count i = g.cycleType.count i :=
    fun i hi => by
      simp only [permPartition, Multiset.count_add, Multiset.count_replicate]
      have : 1 ≠ i := by omega
      simp [this]
  have hcount_1 : (permPartition g).parts.count 1 = n - g.cycleType.sum := by
    simp only [permPartition, Multiset.count_add, Multiset.count_replicate_self,
      ← Equiv.Perm.sum_cycleType]
    have h0 : g.cycleType.count 1 = 0 := Multiset.count_eq_zero.mpr fun h => by
      have := Equiv.Perm.two_le_of_mem_cycleType h
      omega
    rw [h0, zero_add]
  by_cases hn0 : n = 0
  · subst hn0
    have hct0 : g.cycleType = 0 := by
      by_contra hne
      obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
      have ha2 : 2 ≤ a := Equiv.Perm.two_le_of_mem_cycleType ha
      have ha_le : a ≤ g.cycleType.sum := Multiset.le_sum_of_mem ha
      omega
    simp [hct0]
  · have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), one_pow, one_mul, hcount_1, hsum, hsub, hprod]
    rw [Finset.prod_mul_distrib]
    have hp1 : (∏ i ∈ Finset.Icc 2 n, i ^ (d * (permPartition g).parts.count i)) =
        g.cycleType.prod ^ d := by
      rw [multiset_prod_eq_prod_Icc g.cycleType (fun _ h => Equiv.Perm.two_le_of_mem_cycleType h) hle,
        ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [hcount_ge2 i (Finset.mem_Icc.mp hi).1, ← pow_mul, mul_comm]
    have hp2 : (∏ i ∈ Finset.Icc 2 n, (d * (permPartition g).parts.count i).factorial) =
        ∏ m ∈ (d • g.cycleType).toFinset, ((d • g.cycleType).count m).factorial := by
      by_cases hd0 : d = 0
      · subst hd0; simp
      · have hto : (d • g.cycleType).toFinset = g.cycleType.toFinset := by
          ext a
          simp [Multiset.mem_toFinset, hd0]
        rw [hto]
        have hsub2 : g.cycleType.toFinset ⊆ Finset.Icc 2 n := by
          intro a ha
          rw [Multiset.mem_toFinset] at ha
          exact Finset.mem_Icc.mpr
            ⟨Equiv.Perm.two_le_of_mem_cycleType ha, (Multiset.le_sum_of_mem ha).trans hle⟩
        symm
        calc
          (∏ m ∈ g.cycleType.toFinset, ((d • g.cycleType).count m).factorial)
              = ∏ m ∈ g.cycleType.toFinset, (d * (permPartition g).parts.count m).factorial := by
                refine Finset.prod_congr rfl fun i hi => ?_
                rw [Multiset.count_nsmul,
                  hcount_ge2 i (Equiv.Perm.two_le_of_mem_cycleType (Multiset.mem_toFinset.mp hi))]
          _ = ∏ i ∈ Finset.Icc 2 n, (d * (permPartition g).parts.count i).factorial := by
                refine Finset.prod_subset hsub2 fun i hi hnot => ?_
                rw [Multiset.mem_toFinset] at hnot
                rw [hcount_ge2 i (Finset.mem_Icc.mp hi).1, Multiset.count_eq_zero.mpr hnot,
                  mul_zero, Nat.factorial_zero]
    rw [hp1, hp2, mul_assoc]

theorem prove_claim_11 : claim_11 := by
  intro d n hd
  classical
  let G := Equiv.Perm (Fin d × Fin n)
  let H := (diagEmbed d n).range
  have h4 := (prove_claim_4 G H H).2
  have hinj : Function.Injective (diagEmbed d n) := diagEmbed_injective d n (by omega)
  have hcardH : Nat.card H = n.factorial := by
    have heq : Equiv.Perm (Fin n) ≃ H := Equiv.ofBijective (fun g => ⟨diagEmbed d n g, ⟨g, rfl⟩⟩)
      ⟨fun a b hab => hinj (congrArg Subtype.val hab),
       fun ⟨_, g, hg⟩ => ⟨g, Subtype.ext hg⟩⟩
    rw [← Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rw [h4, hcardH]
  have hfib_conj : ∀ (g₁ g₂ : Equiv.Perm (Fin n)),
      ConjClasses.mk (diagEmbed d n g₁) = ConjClasses.mk (diagEmbed d n g₂) ↔
      permPartition g₁ = permPartition g₂ := by
    intro g₁ g₂
    rw [ConjClasses.mk_eq_mk_iff_isConj, Equiv.Perm.isConj_iff_cycleType_eq,
      cycleType_diagEmbed, cycleType_diagEmbed, permPartition_eq_iff_cycleType_eq]
    constructor
    · intro h
      ext a
      have ha := congrArg (Multiset.count a) h
      simp only [Multiset.count_nsmul] at ha
      exact mul_left_cancel₀ (by omega : d ≠ 0) ha
    · intro h
      rw [h]
  -- Map partitions p : Nat.Partition n into ConjClasses G via choosing a rep g with permPartition g = p
  have hex_rep : ∀ p : Nat.Partition n, ∃ g : Equiv.Perm (Fin n), permPartition g = p := by
    intro p
    let m := p.parts.filter (fun k => 2 ≤ k)
    have hle : m.sum ≤ Fintype.card (Fin n) := by
      rw [Fintype.card_fin, ← p.parts_sum, ← Multiset.filter_add_not (fun k => 2 ≤ k) p.parts,
        Multiset.sum_add]
      exact Nat.le_add_right _ _
    have hge : ∀ a ∈ m, 2 ≤ a := fun _ ha => (Multiset.mem_filter.mp ha).2
    obtain ⟨g, hg⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin n)).mpr ⟨hle, hge⟩
    exact ⟨g, (permPartition_eq_iff_cycleType_eq_filter g p).mpr hg⟩
  choose rep hrep using hex_rep
  let mapC : Nat.Partition n → ConjClasses G := fun p => ConjClasses.mk (diagEmbed d n (rep p))
  have hmapC_inj : Function.Injective mapC := by
    intro p₁ p₂ h
    have := (hfib_conj (rep p₁) (rep p₂)).mp h
    rw [hrep p₁, hrep p₂] at this
    exact this
  have hzero_out : ∀ C : ConjClasses G, C ∉ Finset.univ.image mapC →
      (Nat.card {h : H // ConjClasses.mk (h : G) = C} : ℚ) *
      (Nat.card {h : H // ConjClasses.mk (h : G) = C} : ℚ) *
      ((Fintype.card G : ℚ) / (Nat.card {g : G // ConjClasses.mk g = C} : ℚ)) = 0 := by
    intro C hC
    have hempty : IsEmpty {h : H // ConjClasses.mk (h : G) = C} := by
      refine ⟨fun ⟨⟨x, g, hg⟩, hx⟩ => ?_⟩
      apply hC
      refine Finset.mem_image.mpr ⟨permPartition g, Finset.mem_univ _, ?_⟩
      have hx' : ConjClasses.mk x = C := hx
      change ConjClasses.mk (diagEmbed d n (rep (permPartition g))) = C
      rw [← hx', ← hg, hfib_conj, hrep]
    have hcard0 : Nat.card {h : H // ConjClasses.mk (h : G) = C} = 0 :=
      Nat.card_eq_zero.mpr (Or.inl hempty)
    simp [hcard0]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mapC)) (fun C _ hC => hzero_out C hC),
    Finset.sum_image (fun a _ b _ hab => hmapC_inj hab), Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hZH : Nat.card {h : H // ConjClasses.mk (h : G) = mapC p} =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permPartition σ = p)).card := by
    have heq : {h : H // ConjClasses.mk (h : G) = mapC p} ≃
        {σ : Equiv.Perm (Fin n) // permPartition σ = p} :=
      { toFun := fun ⟨⟨x, hx⟩, hC⟩ =>
          ⟨hx.choose, by
            have h1 : ConjClasses.mk (diagEmbed d n hx.choose) = mapC p := by
              rw [hx.choose_spec]; exact hC
            have h2 := (hfib_conj hx.choose (rep p)).mp h1
            rwa [hrep] at h2⟩
        invFun := fun ⟨σ, hσ⟩ =>
          ⟨⟨diagEmbed d n σ, ⟨σ, rfl⟩⟩, by
            change ConjClasses.mk (diagEmbed d n σ) = ConjClasses.mk (diagEmbed d n (rep p))
            rw [hfib_conj, hσ, hrep]⟩
        left_inv := fun ⟨⟨x, hx⟩, hC⟩ => Subtype.ext (Subtype.ext hx.choose_spec)
        right_inv := fun ⟨σ, hσ⟩ =>
          Subtype.ext (hinj (Exists.choose_spec (⟨σ, rfl⟩ : ∃ g, diagEmbed d n g = diagEmbed d n σ))) }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hSymC : (Fintype.card G : ℚ) / (Nat.card {g : G // ConjClasses.mk g = mapC p} : ℚ) =
      ((∏ i ∈ Finset.Icc 1 n, i ^ (d * p.parts.count i) * (d * p.parts.count i).factorial : ℕ) : ℚ) := by
    have horbstab := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) (diagEmbed d n (rep p))
    have horb_eq : Fintype.card (MulAction.orbit (ConjAct G) (diagEmbed d n (rep p))) =
        Nat.card {g : G // ConjClasses.mk g = mapC p} := by
      rw [Nat.card_eq_fintype_card]
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun g => ?_)
      have h1 : g ∈ MulAction.orbit (ConjAct G) (diagEmbed d n (rep p)) ↔
          IsConj (diagEmbed d n (rep p)) g := by
        rw [MulAction.mem_orbit_iff]
        constructor
        · rintro ⟨a, rfl⟩
          exact isConj_iff.mpr ⟨ConjAct.ofConjAct a, by simp [ConjAct.smul_def]⟩
        · intro h
          rcases isConj_iff.mp h with ⟨a, rfl⟩
          exact ⟨ConjAct.toConjAct a, by simp [ConjAct.smul_def]⟩
      rw [h1, isConj_comm]
      exact (ConjClasses.mk_eq_mk_iff_isConj).symm
    have hstab_eq : Fintype.card (MulAction.stabilizer (ConjAct G) (diagEmbed d n (rep p))) =
        Nat.card (Subgroup.centralizer ({diagEmbed d n (rep p)} : Set G)) := by
      rw [Subgroup.nat_card_centralizer_nat_card_stabilizer, Nat.card_eq_fintype_card]
    rw [horb_eq, hstab_eq, ConjAct.card, card_centralizer_diagEmbed, hrep p] at horbstab
    have horb_pos : (0 : ℚ) < (Nat.card {g : G // ConjClasses.mk g = mapC p} : ℚ) := by
      have hne : Nonempty {g : G // ConjClasses.mk g = mapC p} := ⟨⟨diagEmbed d n (rep p), rfl⟩⟩
      have : 0 < Nat.card {g : G // ConjClasses.mk g = mapC p} := Nat.card_pos
      exact_mod_cast this
    have hq : (Nat.card {g : G // ConjClasses.mk g = mapC p} : ℚ) *
        ((∏ i ∈ Finset.Icc 1 n, i ^ (d * p.parts.count i) * (d * p.parts.count i).factorial : ℕ) : ℚ) =
        (Fintype.card G : ℚ) := by exact_mod_cast horbstab
    exact (div_eq_iff horb_pos.ne').mpr (by linarith)
  rw [hZH, hSymC, (prove_claim_3 n p).1]
  have hfact_ne : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hsym_ne : (symP n p : ℚ) ≠ 0 := by exact_mod_cast (symP_pos n p).ne'
  have hsimp :
      1 / ((n.factorial : ℚ) * (n.factorial : ℚ)) *
        ((n.factorial : ℚ) / (symP n p : ℚ) * ((n.factorial : ℚ) / (symP n p : ℚ)) *
          ((∏ i ∈ Finset.Icc 1 n, i ^ (d * p.parts.count i) * (d * p.parts.count i).factorial : ℕ) : ℚ)) =
      ((∏ i ∈ Finset.Icc 1 n, i ^ (d * p.parts.count i) * (d * p.parts.count i).factorial : ℕ) : ℚ) /
        ((symP n p : ℚ) ^ 2) := by
    field_simp [hfact_ne, hsym_ne]
  rw [hsimp]
  unfold symP
  push_cast
  rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi_ne : (i : ℚ) ≠ 0 := by
    have : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    exact_mod_cast (by omega : i ≠ 0)
  have hpf_ne : ((p.parts.count i).factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  have hexp : d * p.parts.count i = (d - 2) * p.parts.count i + 2 * p.parts.count i := by
    have : d = (d - 2) + 2 := by omega
    calc d * p.parts.count i = ((d - 2) + 2) * p.parts.count i := by rw [← this]
      _ = (d - 2) * p.parts.count i + 2 * p.parts.count i := by ring
  rw [hexp, pow_add, mul_pow, ← pow_mul, mul_comm (p.parts.count i) 2]
  field_simp [hi_ne, hpf_ne]

/-! ### Correlator helpers for Claims 12 and 13 -/

private lemma algDelta_single_mul_omega {n : ℕ} (N : ℚ) (g : Equiv.Perm (Fin n)) :
    algDelta (MonoidAlgebra.single g 1 * omega n N) =
      N ^ ((numCycles g : ℤ) - (n : ℤ)) := by
  unfold algDelta omega
  rw [Finset.mul_sum]
  have hsum_coeff : ∀ (s : Finset (Equiv.Perm (Fin n)))
      (f : Equiv.Perm (Fin n) → MonoidAlgebra ℚ (Equiv.Perm (Fin n))),
      (∑ i ∈ s, f i).coeff 1 = ∑ i ∈ s, (f i).coeff 1 := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum_coeff]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (MonoidAlgebra.single g (1 : ℚ) *
        MonoidAlgebra.single σ (N ^ ((numCycles σ : ℤ) - (n : ℤ)))).coeff 1 =
      if σ = g⁻¹ then N ^ ((numCycles g : ℤ) - (n : ℤ)) else 0 := fun σ => by
    rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_single]
    by_cases h : g * σ = 1
    · have hσ : σ = g⁻¹ := eq_inv_of_mul_eq_one_right h
      simp [h, hσ, numCycles, permPartition_inv]
    · have hne : σ ≠ g⁻¹ := fun hσ => h (by rw [hσ, mul_inv_cancel])
      simp [h, hne, Ne.symm h]
  simp_rw [hterm]
  simp

private lemma algDelta_single_mul_omega_mul_omega {n : ℕ} (N₁ N₂ : ℚ) (g : Equiv.Perm (Fin n)) :
    algDelta (MonoidAlgebra.single g 1 * omega n N₁ * omega n N₂) =
      ∑ σ : Equiv.Perm (Fin n),
        N₁ ^ ((numCycles σ : ℤ) - (n : ℤ)) *
        N₂ ^ ((numCycles (g * σ) : ℤ) - (n : ℤ)) := by
  unfold algDelta omega
  have hsum_coeff : ∀ (s : Finset (Equiv.Perm (Fin n)))
      (f : Equiv.Perm (Fin n) → MonoidAlgebra ℚ (Equiv.Perm (Fin n))),
      (∑ i ∈ s, f i).coeff 1 = ∑ i ∈ s, (f i).coeff 1 := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have h1 : MonoidAlgebra.single g (1 : ℚ) *
      (∑ σ : Equiv.Perm (Fin n), MonoidAlgebra.single σ (N₁ ^ ((numCycles σ : ℤ) - (n : ℤ)))) =
      ∑ σ : Equiv.Perm (Fin n),
        MonoidAlgebra.single g (1 : ℚ) *
          MonoidAlgebra.single σ (N₁ ^ ((numCycles σ : ℤ) - (n : ℤ))) := Finset.mul_sum _ _ _
  rw [h1, Finset.sum_mul, hsum_coeff]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum, hsum_coeff]
  have hterm : ∀ τ : Equiv.Perm (Fin n),
      (MonoidAlgebra.single g (1 : ℚ) *
        MonoidAlgebra.single σ (N₁ ^ ((numCycles σ : ℤ) - (n : ℤ))) *
        MonoidAlgebra.single τ (N₂ ^ ((numCycles τ : ℤ) - (n : ℤ)))).coeff 1 =
      if τ = (g * σ)⁻¹ then
        N₁ ^ ((numCycles σ : ℤ) - (n : ℤ)) * N₂ ^ ((numCycles (g * σ) : ℤ) - (n : ℤ))
      else 0 := fun τ => by
    rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.coeff_single_apply]
    by_cases h : g * σ * τ = 1
    · have hτ : τ = (g * σ)⁻¹ := eq_inv_of_mul_eq_one_right h
      rw [if_pos h, if_pos hτ, hτ]
      unfold numCycles
      rw [permPartition_inv]
    · have hne : τ ≠ (g * σ)⁻¹ := fun hτ => h (by rw [hτ, mul_inv_cancel])
      rw [if_neg h, if_neg hne]
  simp_rw [hterm]
  simp

theorem refute_claim_12 : ¬ claim_12 := by
  intro h
  have hspec := h 2 3 3 3 (by omega) (by omega) (by omega) (by omega) 1 1 1 1 1 1
  simp only [inv_one, mul_one, one_mul, Nat.cast_ofNat] at hspec
  have hnc1 : numCycles (1 : Equiv.Perm (Fin 2)) = 2 := by decide
  have hnc2 : numCycles (Equiv.swap (0 : Fin 2) 1) = 1 := by decide
  have hS2 : ∀ f : Equiv.Perm (Fin 2) → ℚ,
      ∑ g : Equiv.Perm (Fin 2), f g = f 1 + f (Equiv.swap 0 1) := fun f => by
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
  have hLHS : corr2pt 2 3 3 3 1 1 1 1 1 1 = 1512 := by
    unfold corr2pt
    simp only [mul_one, inv_one, algDelta_single_mul_omega]
    rw [hS2]
    simp_rw [hS2]
    have hsw2 : Equiv.swap (0 : Fin 2) 1 * Equiv.swap 0 1 = 1 := Equiv.swap_mul_self _ _
    simp only [one_mul, mul_one, hsw2, hnc1, hnc2]
    norm_num
  have hRHS :
      ((2 : ℕ).factorial : ℚ) * ∑ μ : Equiv.Perm (Fin 2),
        algDelta (MonoidAlgebra.single (1 * μ⁻¹ * 1 * μ) 1 * omega 2 3 * omega 2 3) *
        algDelta (MonoidAlgebra.single (1 * μ⁻¹ * 1 * μ) 1 * omega 2 3 * omega 2 3) = 400 / 81 := by
    simp only [one_mul, mul_one, inv_mul_cancel, algDelta_single_mul_omega_mul_omega]
    rw [hS2]
    simp_rw [hS2]
    simp only [hnc1, hnc2]
    norm_num
  rw [hLHS] at hspec
  have hRHS' :
      ((2 : ℕ).factorial : ℚ) * ∑ μ : Equiv.Perm (Fin 2),
        algDelta (MonoidAlgebra.single (μ⁻¹ * μ) 1 * omega 2 3 * omega 2 3) *
        algDelta (MonoidAlgebra.single (μ⁻¹ * μ) 1 * omega 2 3 * omega 2 3) = 400 / 81 := by
    simpa only [one_mul, mul_one] using hRHS
  rw [hRHS'] at hspec
  norm_num at hspec

theorem prove_claim_13 : claim_13 := by
  constructor
  · intro n N g
    unfold omega
    rw [Finset.mul_sum, Finset.sum_mul]
    rw [← Equiv.sum_comp (MulAut.conj g⁻¹).toEquiv]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change MonoidAlgebra.single g (1 : ℚ) *
        MonoidAlgebra.single (g⁻¹ * σ * g) (N ^ ((numCycles (g⁻¹ * σ * g) : ℤ) - (n : ℤ))) =
      MonoidAlgebra.single σ (N ^ ((numCycles σ : ℤ) - (n : ℤ))) * MonoidAlgebra.single g (1 : ℚ)
    simp only [MonoidAlgebra.single_mul_single, one_mul, mul_one]
    have h1 : g * (g⁻¹ * σ * g) = σ * g := by group
    have h2 : numCycles (g⁻¹ * σ * g) = numCycles σ := by
      unfold numCycles
      have hp : permPartition (g⁻¹ * σ * g) = permPartition σ := by
        simpa using permPartition_conj σ g⁻¹
      rw [hp]
    rw [h1, h2]
  · intro n N₁ N₂ N₃ σ₁ σ₂ σ₃ τ₁ τ₂ τ₃ γ₁ γ₂ γ₁' γ₂'
    unfold corr2pt
    simp only [algDelta_single_mul_omega]
    rw [← Equiv.sum_comp (Equiv.mulLeft γ₁'), ← Equiv.sum_comp (Equiv.mulRight γ₁⁻¹)]
    refine Finset.sum_congr rfl fun μ₁ _ => ?_
    rw [← Equiv.sum_comp (Equiv.mulLeft γ₂⁻¹), ← Equiv.sum_comp (Equiv.mulRight γ₂')]
    refine Finset.sum_congr rfl fun μ₂ _ => ?_
    simp only [Equiv.coe_mulLeft, Equiv.coe_mulRight]
    have hnc : ∀ σ τ : Equiv.Perm (Fin n),
        numCycles (γ₁' * (μ₁ * γ₁⁻¹) * (γ₁ * σ * γ₂) * (γ₂⁻¹ * (μ₂ * γ₂')) * (γ₁' * τ * γ₂')⁻¹) =
        numCycles (μ₁ * σ * μ₂ * τ⁻¹) := fun σ τ => by
      have heq : γ₁' * (μ₁ * γ₁⁻¹) * (γ₁ * σ * γ₂) * (γ₂⁻¹ * (μ₂ * γ₂')) * (γ₁' * τ * γ₂')⁻¹ =
          γ₁' * (μ₁ * σ * μ₂ * τ⁻¹) * (γ₁')⁻¹ := by group
      rw [heq]
      unfold numCycles
      rw [permPartition_conj]
    rw [hnc σ₁ τ₁, hnc σ₂ τ₂, hnc σ₃ τ₃]

theorem prove_claim_14 : claim_14 := by
  intro n ⟨⟨τ₁, τ₂, τ₃⟩, h⟩
  have hτ₃ : τ₃ = τ₂⁻¹ * τ₁⁻¹ := by
    calc τ₃ = τ₂⁻¹ * τ₁⁻¹ * (τ₁ * τ₂ * τ₃) := by group
      _ = τ₂⁻¹ * τ₁⁻¹ * 1 := by rw [h]
      _ = τ₂⁻¹ * τ₁⁻¹ := mul_one _
  refine ⟨?_, ?_, ?_⟩
  · apply Subtype.ext
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [colorC1, hτ₃]
  · apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [colorC2, hτ₃] <;> group
  · apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [colorC1, colorC2, sq] <;> group

theorem refute_claim_15 : ¬ claim_15 := by
  intro h
  let τ₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let τ₃ : Equiv.Perm (Fin 3) := (τ₁ * τ₂)⁻¹
  let t : TripleOne 3 := ⟨(τ₁, τ₂, τ₃), by change τ₁ * τ₂ * τ₃ = 1; dsimp [τ₃]; group⟩
  have h1 := (h 3 t).1
  have hfst : (braidB1 (braidB1 t)).1.1 = t.1.1 := congrArg (fun x => x.1.1) h1
  have hne : (braidB1 (braidB1 t)).1.1 ≠ t.1.1 := by decide
  exact hne hfst

/-! ### Partition-sum identities helper for Claim 16 -/

private lemma card_pow_eq_const_on_conj {n : ℕ} (k : ℕ) (α β : Equiv.Perm (Fin n))
    (h : permPartition α = permPartition β) :
    (Finset.univ.filter (fun γ : Equiv.Perm (Fin n) => γ ^ k = α)).card =
    (Finset.univ.filter (fun γ : Equiv.Perm (Fin n) => γ ^ k = β)).card := by
  obtain ⟨τ, hτ⟩ := (prove_claim_1 n α β).mp h
  apply Finset.card_bij (fun γ _ => τ * γ * τ⁻¹)
  · intro γ hγ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
    rw [conj_pow, hγ, hτ]
  · intro a _ b _ hab
    have := congrArg (fun x => τ⁻¹ * x * τ) hab
    simpa [mul_assoc] using this
  · intro γ hγ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
    refine ⟨τ⁻¹ * γ * τ, ?_, by group⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hpow : (τ⁻¹ * γ * τ) ^ k = τ⁻¹ * γ ^ k * τ := by
      simpa only [inv_inv] using (conj_pow (a := τ⁻¹) (b := γ) (i := k))
    rw [hpow, hγ, hτ]
    group

private lemma card_pow_eq_div_Tp {n : ℕ} (k : ℕ) (p : Nat.Partition n)
    (α : Equiv.Perm (Fin n)) (hα : permPartition α = p) :
    ((Finset.univ.filter (fun γ : Equiv.Perm (Fin n) => γ ^ k = α)).card : ℚ) =
      (Zpow k n p : ℚ) * (symP n p : ℚ) / (n.factorial : ℚ) := by
  let Tp := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permPartition σ = p)
  have hsum : (Zpow k n p : ℚ) =
      ∑ σ ∈ Tp, ((Finset.univ.filter (fun γ : Equiv.Perm (Fin n) => γ ^ k = σ)).card : ℚ) := by
    unfold Zpow
    have hnat : (Finset.univ.filter (fun γ : Equiv.Perm (Fin n) => permPartition (γ ^ k) = p)).card =
        ∑ σ ∈ Tp, (Finset.univ.filter (fun γ : Equiv.Perm (Fin n) => γ ^ k = σ)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext γ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Tp]
        constructor
        · intro h; exact ⟨γ ^ k, h, rfl⟩
        · rintro ⟨σ, hσ, hγ⟩; rw [hγ, hσ]
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro γ ha hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact hab (ha.symm.trans hb)
    exact_mod_cast hnat
  have hconst : ∀ σ ∈ Tp,
      ((Finset.univ.filter (fun γ : Equiv.Perm (Fin n) => γ ^ k = σ)).card : ℚ) =
      ((Finset.univ.filter (fun γ : Equiv.Perm (Fin n) => γ ^ k = α)).card : ℚ) := fun σ hσ => by
    exact_mod_cast card_pow_eq_const_on_conj k σ α ((Finset.mem_filter.mp hσ).2.trans hα.symm)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul] at hsum
  have hTp := (prove_claim_3 n p).1
  have hfact_ne : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hsym_ne : (symP n p : ℚ) ≠ 0 := by exact_mod_cast (symP_pos n p).ne'
  rw [show (Tp.card : ℚ) = (n.factorial : ℚ) / (symP n p : ℚ) from hTp] at hsum
  field_simp [hfact_ne, hsym_ne] at hsum ⊢
  linarith

private lemma sum_comm_pow_eq_Zpow {n : ℕ} (k : ℕ) :
    (1 / (n.factorial : ℚ)) *
      ∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
        gDelta (γ ^ k * σ * (γ ^ k)⁻¹ * σ⁻¹) =
    (1 / (n.factorial : ℚ)) * ∑ p : Nat.Partition n, (Zpow k n p : ℚ) * (symP n p : ℚ) := by
  congr 1
  simp_rw [sum_gDelta_comm_eq_symP]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun γ : Equiv.Perm (Fin n) => permPartition (γ ^ k))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hconst : ∀ γ ∈ Finset.univ.filter (fun γ : Equiv.Perm (Fin n) => permPartition (γ ^ k) = p),
      (symP n (permPartition (γ ^ k)) : ℚ) = (symP n p : ℚ) := fun γ hγ => by
    rw [(Finset.mem_filter.mp hγ).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rfl

private lemma sum_pow_mul_pow_eq_Zpow {n : ℕ} (k : ℕ) :
    (1 / (n.factorial : ℚ)) *
      ∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n), gDelta (γ ^ k * σ ^ k) =
    (1 / ((n.factorial : ℚ) ^ 2)) *
      ∑ p : Nat.Partition n, ((Zpow k n p : ℚ) ^ 2) * (symP n p : ℚ) := by
  have hsplit :
      (∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n), gDelta (γ ^ k * σ ^ k)) =
      ∑ α : Equiv.Perm (Fin n),
        ((Finset.univ.filter (fun γ : Equiv.Perm (Fin n) => γ ^ k = α)).card : ℚ) *
        ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ ^ k = α⁻¹)).card : ℚ) := by
    have hrew : ∀ γ σ : Equiv.Perm (Fin n),
        gDelta (γ ^ k * σ ^ k) =
        ∑ α : Equiv.Perm (Fin n), (if γ ^ k = α then (1 : ℚ) else 0) *
          (if σ ^ k = α⁻¹ then (1 : ℚ) else 0) := fun γ σ => by
      rw [Finset.sum_eq_single (γ ^ k)]
      · simp only [↓reduceIte, one_mul, gDelta]
        by_cases h : γ ^ k * σ ^ k = 1
        · rw [if_pos h, if_pos (eq_inv_of_mul_eq_one_right h)]
        · rw [if_neg h, if_neg (fun h' => h (by rw [h', mul_inv_cancel]))]
      · intro α _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hrew]
    calc
      (∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n), ∑ α : Equiv.Perm (Fin n),
        (if γ ^ k = α then (1 : ℚ) else 0) * (if σ ^ k = α⁻¹ then (1 : ℚ) else 0))
          = ∑ γ : Equiv.Perm (Fin n), ∑ α : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
              (if γ ^ k = α then (1 : ℚ) else 0) * (if σ ^ k = α⁻¹ then (1 : ℚ) else 0) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ α : Equiv.Perm (Fin n), ∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
            (if γ ^ k = α then (1 : ℚ) else 0) * (if σ ^ k = α⁻¹ then (1 : ℚ) else 0) :=
            Finset.sum_comm
      _ = ∑ α : Equiv.Perm (Fin n),
            ((Finset.univ.filter (fun γ : Equiv.Perm (Fin n) => γ ^ k = α)).card : ℚ) *
            ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ ^ k = α⁻¹)).card : ℚ) := by
            refine Finset.sum_congr rfl fun α _ => ?_
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_boole]
  rw [hsplit]
  rw [← Finset.sum_fiberwise_of_maps_to (g := permPartition) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hconst : ∀ α ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permPartition σ = p),
      ((Finset.univ.filter (fun γ : Equiv.Perm (Fin n) => γ ^ k = α)).card : ℚ) *
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ ^ k = α⁻¹)).card : ℚ) =
      ((Zpow k n p : ℚ) * (symP n p : ℚ) / (n.factorial : ℚ)) ^ 2 := fun α hα => by
    have hαp : permPartition α = p := (Finset.mem_filter.mp hα).2
    rw [card_pow_eq_div_Tp k p α hαp,
      card_pow_eq_div_Tp k p α⁻¹ (by rw [permPartition_inv, hαp]), sq]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, (prove_claim_3 n p).1]
  have hfact_ne : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hsym_ne : (symP n p : ℚ) ≠ 0 := by exact_mod_cast (symP_pos n p).ne'
  field_simp [hfact_ne, hsym_ne]

theorem refute_claim_16 : ¬ claim_16 := by
  intro h16
  have h2 := h16 2
  have htrue := sum_comm_pow_eq_Zpow (n := 2) 2
  have heq : (∑ γ : Equiv.Perm (Fin 2), ∑ σ : Equiv.Perm (Fin 2),
      gDelta (γ ^ 2 * σ * (γ ^ 2)⁻¹ * σ⁻¹)) =
      (1 / ((2 : ℕ).factorial : ℚ)) *
        (∑ γ : Equiv.Perm (Fin 2), ∑ σ : Equiv.Perm (Fin 2),
          gDelta (γ ^ 2 * σ * (γ ^ 2)⁻¹ * σ⁻¹)) :=
    h2.trans htrue.symm
  have hzero : (∑ γ : Equiv.Perm (Fin 2), ∑ σ : Equiv.Perm (Fin 2),
      gDelta (γ ^ 2 * σ * (γ ^ 2)⁻¹ * σ⁻¹)) = 0 := by
    have hfact : ((2 : ℕ).factorial : ℚ) = 2 := by norm_num
    rw [hfact] at heq
    linarith
  have hnonneg : ∀ γ σ : Equiv.Perm (Fin 2), 0 ≤ gDelta (γ ^ 2 * σ * (γ ^ 2)⁻¹ * σ⁻¹) := by
    intro γ σ
    unfold gDelta
    split_ifs <;> norm_num
  have hinner_ge : (1 : ℚ) ≤ ∑ σ : Equiv.Perm (Fin 2),
      gDelta ((1 : Equiv.Perm (Fin 2)) ^ 2 * σ * ((1 : Equiv.Perm (Fin 2)) ^ 2)⁻¹ * σ⁻¹) := by
    have hle := Finset.single_le_sum
      (f := fun σ : Equiv.Perm (Fin 2) =>
        gDelta ((1 : Equiv.Perm (Fin 2)) ^ 2 * σ * ((1 : Equiv.Perm (Fin 2)) ^ 2)⁻¹ * σ⁻¹))
      (fun σ _ => hnonneg 1 σ) (Finset.mem_univ (1 : Equiv.Perm (Fin 2)))
    simpa [gDelta] using hle
  have hge : (1 : ℚ) ≤ ∑ γ : Equiv.Perm (Fin 2), ∑ σ : Equiv.Perm (Fin 2),
      gDelta (γ ^ 2 * σ * (γ ^ 2)⁻¹ * σ⁻¹) := by
    have hle := Finset.single_le_sum
      (f := fun γ : Equiv.Perm (Fin 2) =>
        ∑ σ : Equiv.Perm (Fin 2), gDelta (γ ^ 2 * σ * (γ ^ 2)⁻¹ * σ⁻¹))
      (fun γ _ => Finset.sum_nonneg fun σ _ => hnonneg γ σ)
      (Finset.mem_univ (1 : Equiv.Perm (Fin 2)))
    exact hinner_ge.trans hle
  linarith

theorem prove_claim_17 : claim_17 := by
  intro n
  refine ⟨sum_pow_mul_pow_eq_Zpow 3, sum_comm_pow_eq_Zpow 3, ?_⟩
  -- Third identity: S^{(4)}_{[2^2]}(n)
  have hinner : ∀ γ σ₁ : Equiv.Perm (Fin n),
      (∑ σ₂ : Equiv.Perm (Fin n),
        gDelta (σ₁ ^ 2 * γ ^ 2) * gDelta (γ ^ 2 * σ₂ * (γ ^ 2)⁻¹ * σ₂⁻¹)) =
      gDelta (σ₁ ^ 2 * γ ^ 2) * (symP n (permPartition (γ ^ 2)) : ℚ) := fun γ σ₁ => by
    rw [← Finset.mul_sum, sum_gDelta_comm_eq_symP]
  simp_rw [hinner]
  have hsplit :
      (∑ γ : Equiv.Perm (Fin n), ∑ σ₁ : Equiv.Perm (Fin n),
        gDelta (σ₁ ^ 2 * γ ^ 2) * (symP n (permPartition (γ ^ 2)) : ℚ)) =
      ∑ α : Equiv.Perm (Fin n),
        ((Finset.univ.filter (fun γ : Equiv.Perm (Fin n) => γ ^ 2 = α)).card : ℚ) *
        ((Finset.univ.filter (fun σ₁ : Equiv.Perm (Fin n) => σ₁ ^ 2 = α⁻¹)).card : ℚ) *
        (symP n (permPartition α) : ℚ) := by
    have hrew : ∀ γ σ₁ : Equiv.Perm (Fin n),
        gDelta (σ₁ ^ 2 * γ ^ 2) * (symP n (permPartition (γ ^ 2)) : ℚ) =
        ∑ α : Equiv.Perm (Fin n), (if γ ^ 2 = α then (1 : ℚ) else 0) *
          (if σ₁ ^ 2 = α⁻¹ then (1 : ℚ) else 0) * (symP n (permPartition α) : ℚ) := fun γ σ₁ => by
      rw [Finset.sum_eq_single (γ ^ 2)]
      · simp only [↓reduceIte, one_mul, gDelta]
        by_cases h : σ₁ ^ 2 * γ ^ 2 = 1
        · rw [if_pos h, if_pos (eq_inv_of_mul_eq_one_left h), one_mul]
        · rw [if_neg h, if_neg (fun h' => h (by rw [h', inv_mul_cancel])), zero_mul]
      · intro α _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hrew]
    calc
      (∑ γ : Equiv.Perm (Fin n), ∑ σ₁ : Equiv.Perm (Fin n), ∑ α : Equiv.Perm (Fin n),
        (if γ ^ 2 = α then (1 : ℚ) else 0) * (if σ₁ ^ 2 = α⁻¹ then (1 : ℚ) else 0) *
          (symP n (permPartition α) : ℚ))
          = ∑ γ : Equiv.Perm (Fin n), ∑ α : Equiv.Perm (Fin n), ∑ σ₁ : Equiv.Perm (Fin n),
              (if γ ^ 2 = α then (1 : ℚ) else 0) * (if σ₁ ^ 2 = α⁻¹ then (1 : ℚ) else 0) *
                (symP n (permPartition α) : ℚ) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ α : Equiv.Perm (Fin n), ∑ γ : Equiv.Perm (Fin n), ∑ σ₁ : Equiv.Perm (Fin n),
            (if γ ^ 2 = α then (1 : ℚ) else 0) * (if σ₁ ^ 2 = α⁻¹ then (1 : ℚ) else 0) *
              (symP n (permPartition α) : ℚ) := Finset.sum_comm
      _ = ∑ α : Equiv.Perm (Fin n),
            ((Finset.univ.filter (fun γ : Equiv.Perm (Fin n) => γ ^ 2 = α)).card : ℚ) *
            ((Finset.univ.filter (fun σ₁ : Equiv.Perm (Fin n) => σ₁ ^ 2 = α⁻¹)).card : ℚ) *
            (symP n (permPartition α) : ℚ) := by
            refine Finset.sum_congr rfl fun α _ => ?_
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_boole]
            rw [← Finset.sum_mul, Finset.sum_boole]
  rw [hsplit]
  rw [← Finset.sum_fiberwise_of_maps_to (g := permPartition) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hconst : ∀ α ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permPartition σ = p),
      ((Finset.univ.filter (fun γ : Equiv.Perm (Fin n) => γ ^ 2 = α)).card : ℚ) *
      ((Finset.univ.filter (fun σ₁ : Equiv.Perm (Fin n) => σ₁ ^ 2 = α⁻¹)).card : ℚ) *
      (symP n (permPartition α) : ℚ) =
      ((Zpow 2 n p : ℚ) * (symP n p : ℚ) / (n.factorial : ℚ)) ^ 2 * (symP n p : ℚ) := fun α hα => by
    have hαp : permPartition α = p := (Finset.mem_filter.mp hα).2
    rw [card_pow_eq_div_Tp 2 p α hαp,
      card_pow_eq_div_Tp 2 p α⁻¹ (by rw [permPartition_inv, hαp]), hαp, sq]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, (prove_claim_3 n p).1]
  have hfact_ne : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hsym_ne : (symP n p : ℚ) ≠ 0 := by exact_mod_cast (symP_pos n p).ne'
  field_simp [hfact_ne, hsym_ne]

end Audit.A3132

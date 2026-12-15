import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3132s4

def deltaG {G : Type} [Group G] [DecidableEq G] (x : G) : ℚ :=
  if x = 1 then 1 else 0

def doubleCosetSetoid {G : Type} [Group G] (H1 H2 : Subgroup G) : Setoid G where
  r a b := ∃ h1 ∈ H1, ∃ h2 ∈ H2, h1 * a * h2 = b
  iseqv :=
    ⟨fun a => ⟨1, H1.one_mem, 1, H2.one_mem, by simp⟩,
     fun {a b} h => by
       obtain ⟨h1, hh1, h2, hh2, he⟩ := h
       exact ⟨h1⁻¹, H1.inv_mem hh1, h2⁻¹, H2.inv_mem hh2, by rw [← he]; simp [mul_assoc]⟩,
     fun {a b c} h1 h2 => by
       obtain ⟨k1, hk1, k2, hk2, he2⟩ := h2
       obtain ⟨h1', hh1', h2', hh2', he1⟩ := h1
       exact ⟨k1 * h1', H1.mul_mem hk1 hh1', h2' * k2, H2.mul_mem hh2' hk2,
         by rw [← he2, ← he1]; simp [mul_assoc]⟩⟩

def conjSetoid {G : Type} [Group G] : Setoid G where
  r a b := ∃ c : G, c * a * c⁻¹ = b
  iseqv :=
    ⟨fun a => ⟨1, by simp⟩,
     fun {a b} h => by
       obtain ⟨c, hc⟩ := h
       exact ⟨c⁻¹, by rw [← hc]; simp [mul_assoc]⟩,
     fun {a b c} h1 h2 => by
       obtain ⟨c2, hc2⟩ := h2
       obtain ⟨c1, hc1⟩ := h1
       exact ⟨c2 * c1, by rw [← hc2, ← hc1]; simp [mul_assoc]⟩⟩

noncomputable def zCount {G : Type} [Group G] (H : Subgroup G) (r : G) : ℕ :=
  Nat.card {h : G // h ∈ H ∧ ∃ c : G, c * h * c⁻¹ = r}

noncomputable def symCount {G : Type} [Group G] (r : G) : ℕ :=
  Nat.card {g : G // g * r = r * g}

noncomputable def classFinset {G : Type} [Group G] [Fintype G] : Finset (Quotient (conjSetoid (G := G))) :=
  @Finset.image G (Quotient (conjSetoid (G := G))) (Classical.decEq _)
    (fun g => Quotient.mk (conjSetoid (G := G)) g) Finset.univ

noncomputable def inTerm {G : Type} [Group G] [DecidableEq G] (H1 H2 : Subgroup G) (h1 h2 g : G) : ℚ :=
  @ite ℚ (h1 ∈ H1 ∧ h2 ∈ H2) (Classical.propDecidable _)
    (deltaG (h1 * g * h2 * g⁻¹)) 0

def claim_1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (H1 H2 : Subgroup G),
    ((Nat.card (Quotient (doubleCosetSetoid H1 H2)) : ℚ) =
        (1 / ((Nat.card H1 : ℚ) * (Nat.card H2 : ℚ))) *
          ∑ C ∈ classFinset (G := G),
            (zCount H1 (Quotient.out C) : ℚ) * (zCount H2 (Quotient.out C) : ℚ) *
              (symCount (Quotient.out C) : ℚ)) ∧
    ((Nat.card (Quotient (doubleCosetSetoid H1 H2)) : ℚ) =
        (1 / ((Nat.card H1 : ℚ) * (Nat.card H2 : ℚ))) *
          ∑ h1 : G, ∑ h2 : G, ∑ g : G,
            inTerm H1 H2 h1 h2 g)

end Audit.A3132s4

import Mathlib

set_option autoImplicit false

namespace Audit.A3047

open Finset
open scoped TensorProduct

-- ============================================================================
-- Definitions for Lemma 3.1 (claim_1)
-- ============================================================================

noncomputable def swapMap (K V : Type) [Field K] [AddCommGroup V] [Module K V] :
    (V ⊗[K] V) →ₗ[K] (V ⊗[K] V) :=
  (TensorProduct.comm K V V).toLinearMap

noncomputable def c0Elem {K V : Type} [Field K] [AddCommGroup V] [Module K V] {m : ℕ}
    (b : Module.Basis (Fin m) K V) (bbar : Fin m → V) : V ⊗[K] V :=
  ∑ i : Fin m, (b i) ⊗ₜ[K] (bbar i)

noncomputable def checkC {K V : Type} [Field K] [AddCommGroup V] [Module K V] {m : ℕ}
    (b : Module.Basis (Fin m) K V) (bbar : Fin m → V) : K →ₗ[K] (V ⊗[K] V) :=
  LinearMap.toSpanSingleton K (V ⊗[K] V) (c0Elem b bbar)

noncomputable def hatC {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (B : V →ₗ[K] V →ₗ[K] K) : (V ⊗[K] V) →ₗ[K] K :=
  TensorProduct.lift B

noncomputable def swapLeft (K V : Type) [Field K] [AddCommGroup V] [Module K V] :
    ((V ⊗[K] V) ⊗[K] V) →ₗ[K] ((V ⊗[K] V) ⊗[K] V) :=
  TensorProduct.map (swapMap K V) LinearMap.id

noncomputable def swapRight (K V : Type) [Field K] [AddCommGroup V] [Module K V] :
    ((V ⊗[K] V) ⊗[K] V) →ₗ[K] ((V ⊗[K] V) ⊗[K] V) :=
  (TensorProduct.assoc K V V V).symm.toLinearMap.comp
    ((TensorProduct.map LinearMap.id (swapMap K V)).comp
      (TensorProduct.assoc K V V V).toLinearMap)

noncomputable def hatCLeft {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (B : V →ₗ[K] V →ₗ[K] K) : ((V ⊗[K] V) ⊗[K] V) →ₗ[K] V :=
  (TensorProduct.lid K V).toLinearMap.comp (TensorProduct.map (hatC B) LinearMap.id)

noncomputable def hatCRight {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (B : V →ₗ[K] V →ₗ[K] K) : ((V ⊗[K] V) ⊗[K] V) →ₗ[K] V :=
  (TensorProduct.rid K V).toLinearMap.comp
    ((TensorProduct.map LinearMap.id (hatC B)).comp
      (TensorProduct.assoc K V V V).toLinearMap)

noncomputable def checkCLeft {K V : Type} [Field K] [AddCommGroup V] [Module K V] {m : ℕ}
    (b : Module.Basis (Fin m) K V) (bbar : Fin m → V) : V →ₗ[K] ((V ⊗[K] V) ⊗[K] V) :=
  (TensorProduct.map (checkC b bbar) LinearMap.id).comp
    (TensorProduct.lid K V).symm.toLinearMap

noncomputable def checkCRight {K V : Type} [Field K] [AddCommGroup V] [Module K V] {m : ℕ}
    (b : Module.Basis (Fin m) K V) (bbar : Fin m → V) : V →ₗ[K] ((V ⊗[K] V) ⊗[K] V) :=
  (TensorProduct.assoc K V V V).symm.toLinearMap.comp
    ((TensorProduct.map LinearMap.id (checkC b bbar)).comp
      (TensorProduct.rid K V).symm.toLinearMap)

/-- Lemma 3.1 -/
def claim_1 : Prop :=
  ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    (m : ℕ) (b : Module.Basis (Fin m) K V) (bbar : Fin m → V)
    (B : V →ₗ[K] V →ₗ[K] K) (ε : K),
    (ε = 1 ∨ ε = -1) →
    (∀ v w : V, B v w = ε * B w v) →
    (∀ i j : Fin m, B (bbar i) (b j) = if i = j then 1 else 0) →
    -- (1) c_0 in (V ⊗ V)^G and P(c_0) = ε c_0
    ((∀ g : V ≃ₗ[K] V, (∀ v w : V, B (g v) (g w) = B v w) →
        TensorProduct.map g.toLinearMap g.toLinearMap (c0Elem b bbar) = c0Elem b bbar) ∧
     swapMap K V (c0Elem b bbar) = ε • c0Elem b bbar) ∧
    -- (2) G-equivariance of P, checkC, hatC and relations (3.2)-(3.6)
    ((∀ g : V ≃ₗ[K] V, (∀ v w : V, B (g v) (g w) = B v w) →
        (swapMap K V).comp (TensorProduct.map g.toLinearMap g.toLinearMap) =
          (TensorProduct.map g.toLinearMap g.toLinearMap).comp (swapMap K V) ∧
        (TensorProduct.map g.toLinearMap g.toLinearMap).comp (checkC b bbar) = checkC b bbar ∧
        (hatC B).comp (TensorProduct.map g.toLinearMap g.toLinearMap) = hatC B) ∧
     (swapMap K V).comp (swapMap K V) = LinearMap.id ∧
     (swapLeft K V).comp ((swapRight K V).comp (swapLeft K V)) =
       (swapRight K V).comp ((swapLeft K V).comp (swapRight K V)) ∧
     (swapMap K V).comp (checkC b bbar) = ε • checkC b bbar ∧
     (hatC B).comp (swapMap K V) = ε • hatC B ∧
     (hatC B).comp (checkC b bbar) = (ε * (m : K)) • LinearMap.id ∧
     (hatCLeft B).comp (checkCRight b bbar) = LinearMap.id ∧
     (hatCRight B).comp (checkCLeft b bbar) = LinearMap.id ∧
     (hatCLeft B).comp (swapRight K V) = (hatCRight B).comp (swapLeft K V) ∧
     (swapLeft K V).comp (checkCRight b bbar) = (swapRight K V).comp (checkCLeft b bbar))

-- ============================================================================
-- Definitions for Lemma 4.4 (claim_2)
-- ============================================================================

noncomputable def gammaIdML {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (B : V →ₗ[K] V →ₗ[K] K) (r : ℕ) :
    MultilinearMap (RingHom.id K) (fun _ : Fin (2 * r) => V) K where
  toFun v := ∏ i : Fin r, B (v ⟨2 * i.val, by omega⟩) (v ⟨2 * i.val + 1, by omega⟩)
  map_update_add' := by
    intro _ v j x y
    let i₀ : Fin r := ⟨j.val / 2, by omega⟩
    have hsplit : ∀ w : V,
        (∏ i : Fin r,
          B (Function.update v j w ⟨2 * i.val, by omega⟩)
            (Function.update v j w ⟨2 * i.val + 1, by omega⟩)) =
        B (Function.update v j w ⟨2 * i₀.val, by omega⟩)
          (Function.update v j w ⟨2 * i₀.val + 1, by omega⟩) *
        ∏ i ∈ Finset.univ.erase i₀, B (v ⟨2 * i.val, by omega⟩) (v ⟨2 * i.val + 1, by omega⟩) := by
      intro w
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      congr 1
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      have hne1 : (⟨2 * i.val, by omega⟩ : Fin (2 * r)) ≠ j := by
        intro heq
        have : 2 * i.val = j.val := congrArg Fin.val heq
        exact hne (Fin.ext (by dsimp only [i₀]; omega))
      have hne2 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * r)) ≠ j := by
        intro heq
        have : 2 * i.val + 1 = j.val := congrArg Fin.val heq
        exact hne (Fin.ext (by dsimp only [i₀]; omega))
      rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
    rw [hsplit (x + y), hsplit x, hsplit y, ← add_mul]
    congr 1
    by_cases hpar : j.val % 2 = 0
    · have hj1 : (⟨2 * i₀.val, by omega⟩ : Fin (2 * r)) = j := Fin.ext (by dsimp only [i₀]; omega)
      have hj2 : (⟨2 * i₀.val + 1, by omega⟩ : Fin (2 * r)) ≠ j := by
        intro h; have := congrArg Fin.val h; dsimp only [i₀] at this; omega
      simp only [hj1, Function.update_self, Function.update_of_ne hj2, map_add, LinearMap.add_apply]
    · have hj1 : (⟨2 * i₀.val, by omega⟩ : Fin (2 * r)) ≠ j := by
        intro h; have := congrArg Fin.val h; dsimp only [i₀] at this; omega
      have hj2 : (⟨2 * i₀.val + 1, by omega⟩ : Fin (2 * r)) = j := Fin.ext (by dsimp only [i₀]; omega)
      simp only [hj2, Function.update_self, Function.update_of_ne hj1, map_add]
  map_update_smul' := by
    intro _ v j c x
    let i₀ : Fin r := ⟨j.val / 2, by omega⟩
    have hsplit : ∀ w : V,
        (∏ i : Fin r,
          B (Function.update v j w ⟨2 * i.val, by omega⟩)
            (Function.update v j w ⟨2 * i.val + 1, by omega⟩)) =
        B (Function.update v j w ⟨2 * i₀.val, by omega⟩)
          (Function.update v j w ⟨2 * i₀.val + 1, by omega⟩) *
        ∏ i ∈ Finset.univ.erase i₀, B (v ⟨2 * i.val, by omega⟩) (v ⟨2 * i.val + 1, by omega⟩) := by
      intro w
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      congr 1
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      have hne1 : (⟨2 * i.val, by omega⟩ : Fin (2 * r)) ≠ j := by
        intro heq
        have : 2 * i.val = j.val := congrArg Fin.val heq
        exact hne (Fin.ext (by dsimp only [i₀]; omega))
      have hne2 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * r)) ≠ j := by
        intro heq
        have : 2 * i.val + 1 = j.val := congrArg Fin.val heq
        exact hne (Fin.ext (by dsimp only [i₀]; omega))
      rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
    rw [hsplit (c • x), hsplit x, RingHom.id_apply, smul_eq_mul, ← mul_assoc]
    congr 1
    by_cases hpar : j.val % 2 = 0
    · have hj1 : (⟨2 * i₀.val, by omega⟩ : Fin (2 * r)) = j := Fin.ext (by dsimp only [i₀]; omega)
      have hj2 : (⟨2 * i₀.val + 1, by omega⟩ : Fin (2 * r)) ≠ j := by
        intro h; have := congrArg Fin.val h; dsimp only [i₀] at this; omega
      simp only [hj1, Function.update_self, Function.update_of_ne hj2, map_smul,
        LinearMap.smul_apply, smul_eq_mul]
    · have hj1 : (⟨2 * i₀.val, by omega⟩ : Fin (2 * r)) ≠ j := by
        intro h; have := congrArg Fin.val h; dsimp only [i₀] at this; omega
      have hj2 : (⟨2 * i₀.val + 1, by omega⟩ : Fin (2 * r)) = j := Fin.ext (by dsimp only [i₀]; omega)
      simp only [hj2, Function.update_self, Function.update_of_ne hj1, map_smul, smul_eq_mul]

noncomputable def gammaML {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (B : V →ₗ[K] V →ₗ[K] K) {r : ℕ} (α : Equiv.Perm (Fin (2 * r))) :
    MultilinearMap (RingHom.id K) (fun _ : Fin (2 * r) => V) K :=
  (gammaIdML B r).domDomCongr α

noncomputable def gammaLin {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (B : V →ₗ[K] V →ₗ[K] K) {r : ℕ} (α : Equiv.Perm (Fin (2 * r))) :
    (⨂[K] _ : Fin (2 * r), V) →ₗ[K] K :=
  PiTensorProduct.lift (gammaML B α)

noncomputable def permAct {K V : Type} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}
    (π : Equiv.Perm (Fin n)) (f : (⨂[K] _ : Fin n, V) →ₗ[K] K) :
    (⨂[K] _ : Fin n, V) →ₗ[K] K :=
  f.comp (PiTensorProduct.lift ((PiTensorProduct.tprod K).domDomCongr π))

def symSubgroup {n : ℕ} (S : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ x : Fin n, x ∉ S → π x = x)

/-- Lemma 4.4 -/
def claim_2 : Prop :=
  ∀ (K V : Type) [Field K] [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (B : V →ₗ[K] V →ₗ[K] K) (r : ℕ) (S : Finset (Fin (2 * r)))
    (α : Equiv.Perm (Fin (2 * r))),
    S.card = Module.finrank K V + 1 →
    (∑ π ∈ symSubgroup S, (Equiv.Perm.sign π : ℤ) • permAct π (gammaLin B α) = 0) ∧
    (∑ π ∈ symSubgroup S, (Equiv.Perm.sign π : ℤ) • gammaLin B (α * π) = 0)

-- ============================================================================
-- Definitions for Brauer diagrams and Brauer algebra B_r(δ) (Lemma 7.1, claim_3)
-- ============================================================================

structure BrauerDiag (r : ℕ) where
  toPerm : Equiv.Perm (Fin r ⊕ Fin r)
  involution : ∀ x, toPerm (toPerm x) = x
  no_fixed : ∀ x, toPerm x ≠ x

private lemma brauerDiag_ext {r : ℕ} {d₁ d₂ : BrauerDiag r}
    (h : d₁.toPerm = d₂.toPerm) : d₁ = d₂ := by
  cases d₁; cases d₂; congr

instance instDecidableEqBrauerDiag (r : ℕ) : DecidableEq (BrauerDiag r) := fun d₁ d₂ =>
  decidable_of_iff (d₁.toPerm = d₂.toPerm) ⟨brauerDiag_ext, congrArg BrauerDiag.toPerm⟩

noncomputable instance instFintypeBrauerDiag (r : ℕ) : Fintype (BrauerDiag r) := by
  classical
  exact Fintype.ofEquiv
    { σ : Equiv.Perm (Fin r ⊕ Fin r) // (∀ x, σ (σ x) = x) ∧ (∀ x, σ x ≠ x) }
    { toFun := fun s => ⟨s.1, s.2.1, s.2.2⟩
      invFun := fun d => ⟨d.toPerm, d.involution, d.no_fixed⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

def idDiag (r : ℕ) : BrauerDiag r where
  toPerm := Equiv.sumComm (Fin r) (Fin r)
  involution := fun x => by cases x <;> rfl
  no_fixed := fun x => by cases x <;> simp

-- Half-edge contraction for two involutions α (fixed-point-free) and β on a finite type H
def invRel {H : Type} (α β : Equiv.Perm H) : H → H → Prop :=
  Relation.EqvGen (fun x y => y = α x ∨ y = β x)

private lemma invRel_alpha {H : Type} (α β : Equiv.Perm H) (x : H) :
    invRel α β x (α x) :=
  Relation.EqvGen.rel x (α x) (Or.inl rfl)

private lemma invRel_beta {H : Type} (α β : Equiv.Perm H) (x : H) :
    invRel α β x (β x) :=
  Relation.EqvGen.rel x (β x) (Or.inr rfl)

private lemma invRel_refl {H : Type} (α β : Equiv.Perm H) (x : H) :
    invRel α β x x :=
  Relation.EqvGen.refl x

private lemma invRel_symm {H : Type} {α β : Equiv.Perm H} {x y : H}
    (h : invRel α β x y) : invRel α β y x :=
  Relation.EqvGen.symm x y h

private lemma invRel_trans {H : Type} {α β : Equiv.Perm H} {x y z : H}
    (h₁ : invRel α β x y) (h₂ : invRel α β y z) : invRel α β x z :=
  Relation.EqvGen.trans x y z h₁ h₂

private lemma perm_conj_zpow {H : Type} (β φ : Equiv.Perm H)
    (hβ2 : ∀ x, β (β x) = x) (hconj : ∀ x, β (φ x) = φ⁻¹ (β x)) :
    ∀ (k : ℤ) (x : H), β ((φ ^ k) x) = (φ ^ (-k)) (β x) := by
  have hβ_inv : β⁻¹ = β := inv_eq_of_mul_eq_one_right (Equiv.ext hβ2)
  have hconj_eq : β * φ * β⁻¹ = φ⁻¹ := by
    apply Equiv.ext; intro x
    simp only [Equiv.Perm.mul_apply, hβ_inv]
    rw [hconj, hβ2]
  intro k x
  have hz : β * φ ^ k * β⁻¹ = (φ⁻¹) ^ k := by
    rw [← conj_zpow, hconj_eq]
  have hx := congrArg (fun p : Equiv.Perm H => p (β x)) hz
  simp only [Equiv.Perm.mul_apply, hβ_inv, hβ2, inv_zpow] at hx
  rwa [← zpow_neg] at hx

private lemma exists_unique_partner {H : Type} [Fintype H]
    (α β : Equiv.Perm H)
    (hα2 : ∀ x, α (α x) = x) (hαf : ∀ x, α x ≠ x) (hβ2 : ∀ x, β (β x) = x)
    (b : {x : H // β x = x}) :
    ∃! b' : {x : H // β x = x}, b' ≠ b ∧ invRel α β b.val b'.val := by
  classical
  let φ : Equiv.Perm H := β * α
  have hα_inv : α⁻¹ = α := inv_eq_of_mul_eq_one_right (Equiv.ext hα2)
  have hβ_inv : β⁻¹ = β := inv_eq_of_mul_eq_one_right (Equiv.ext hβ2)
  have hφ_inv : φ⁻¹ = α * β := by
    simp only [φ, mul_inv_rev, hα_inv, hβ_inv]
  have hconj : ∀ x, β (φ x) = φ⁻¹ (β x) := fun x => by
    simp only [φ, hφ_inv, Equiv.Perm.mul_apply, hβ2]
  have hβ_zpow : ∀ (k : ℤ) (x : H), β ((φ ^ k) x) = (φ ^ (-k)) (β x) :=
    perm_conj_zpow β φ hβ2 hconj
  have hα_zpow : ∀ (k : ℤ) (x : H), α ((φ ^ k) x) = (φ ^ (-(k + 1))) (β x) := fun k x => by
    have h1 : α ((φ ^ k) x) = β (φ ((φ ^ k) x)) := by
      simp only [φ, Equiv.Perm.mul_apply, hβ2]
    rw [h1]
    have h2 : φ ((φ ^ k) x) = (φ ^ (k + 1)) x := by
      rw [add_comm, zpow_add, zpow_one]; rfl
    rw [h2, hβ_zpow]
  -- Equivalence class of b under invRel α β equals the ⟨φ⟩-orbit of b
  have horbit_iff : ∀ y : H, invRel α β b.val y ↔ ∃ k : ℤ, y = (φ ^ k) b.val := by
    intro y
    constructor
    · intro hrel
      have hclosed : ∀ x y : H, invRel α β x y →
          ((∃ k : ℤ, x = (φ ^ k) b.val) ↔ (∃ k : ℤ, y = (φ ^ k) b.val)) := by
        intro x y hxy
        induction hxy with
        | rel u v huv =>
          rcases huv with rfl | rfl
          · constructor
            · rintro ⟨k, rfl⟩
              refine ⟨-(k + 1), ?_⟩
              rw [hα_zpow, b.property]
            · rintro ⟨k, hk⟩
              refine ⟨-(k + 1), ?_⟩
              have := congrArg α hk
              rw [hα2, hα_zpow, b.property] at this
              exact this
          · constructor
            · rintro ⟨k, rfl⟩
              refine ⟨-k, ?_⟩
              rw [hβ_zpow, b.property]
            · rintro ⟨k, hk⟩
              refine ⟨-k, ?_⟩
              have := congrArg β hk
              rw [hβ2, hβ_zpow, b.property] at this
              exact this
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      exact (hclosed b.val y hrel).mp ⟨0, by simp⟩
    · rintro ⟨k, rfl⟩
      have hstep : ∀ x : H, invRel α β x (φ x) := fun x =>
        invRel_trans (invRel_alpha α β x) (invRel_beta α β (α x))
      have hstep_inv : ∀ x : H, invRel α β x (φ⁻¹ x) := fun x => by
        rw [hφ_inv]
        exact invRel_trans (invRel_beta α β x) (invRel_alpha α β (β x))
      induction k using Int.induction_on with
      | zero => simp [invRel_refl]
      | succ n ih =>
        have : (φ ^ ((n : ℤ) + 1)) b.val = φ ((φ ^ (n : ℤ)) b.val) := by
          rw [add_comm, zpow_add, zpow_one]; rfl
        rw [this]
        exact invRel_trans ih (hstep _)
      | pred n ih =>
        have : (φ ^ (-(n : ℤ) - 1)) b.val = φ⁻¹ ((φ ^ (-(n : ℤ))) b.val) := by
          have hsub : -(n : ℤ) - 1 = (-1 : ℤ) + -(n : ℤ) := by ring
          rw [hsub, zpow_add, Equiv.Perm.mul_apply, zpow_neg_one]
        rw [this]
        exact invRel_trans ih (hstep_inv _)
  -- Minimal positive period L of b under φ
  have hex_pos : ∃ L : ℕ, 0 < L ∧ (φ ^ (L : ℤ)) b.val = b.val := by
    refine ⟨orderOf φ, orderOf_pos φ, ?_⟩
    rw [zpow_natCast, pow_orderOf_eq_one, Equiv.Perm.one_apply]
  let L : ℕ := Nat.find hex_pos
  have hL_pos : 0 < L := (Nat.find_spec hex_pos).1
  have hL_eq : (φ ^ (L : ℤ)) b.val = b.val := (Nat.find_spec hex_pos).2
  have hL_min : ∀ j : ℕ, 0 < j → j < L → (φ ^ (j : ℤ)) b.val ≠ b.val := fun j hj0 hjL =>
    fun heq => Nat.find_min hex_pos hjL ⟨hj0, heq⟩
  have hL_dvd : ∀ k : ℤ, (φ ^ k) b.val = b.val ↔ (L : ℤ) ∣ k := by
    intro k
    constructor
    · intro hk
      let q : ℤ := k / (L : ℤ)
      let r : ℤ := k % (L : ℤ)
      have hr0 : 0 ≤ r := Int.emod_nonneg k (by omega)
      have hrL : r < (L : ℤ) := Int.emod_lt_of_pos k (by omega)
      have hdiv : (L : ℤ) * q + r = k := Int.mul_ediv_add_emod k (L : ℤ)
      have hpow_q : ∀ m : ℤ, (φ ^ ((L : ℤ) * m)) b.val = b.val := by
        intro m
        induction m using Int.induction_on with
        | zero => simp
        | succ n ih =>
          rw [mul_add, mul_one, add_comm, zpow_add, Equiv.Perm.mul_apply, ih, hL_eq]
        | pred n ih =>
          have hinvL : (φ ^ (-(L : ℤ))) b.val = b.val := by
            have := congrArg (fun x => (φ ^ (-(L : ℤ))) x) hL_eq
            simpa [← Equiv.Perm.mul_apply, ← zpow_add] using this.symm
          have heq : (L : ℤ) * (-(n : ℤ) - 1) = -(L : ℤ) + (L : ℤ) * (-(n : ℤ)) := by ring
          rw [heq, zpow_add, Equiv.Perm.mul_apply, ih, hinvL]
      have hpow_r : (φ ^ r) b.val = b.val := by
        rw [← hdiv, add_comm, zpow_add, Equiv.Perm.mul_apply, hpow_q q] at hk
        exact hk
      have hr_zero : r = 0 := by
        by_contra hr_ne
        have hr_pos : 0 < r.toNat := by omega
        have hr_lt : r.toNat < L := by omega
        have hr_eq : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
        rw [← hr_eq] at hpow_r
        exact hL_min r.toNat hr_pos hr_lt hpow_r
      exact Int.dvd_of_emod_eq_zero hr_zero
    · rintro ⟨m, rfl⟩
      induction m using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [mul_add, mul_one, add_comm, zpow_add, Equiv.Perm.mul_apply, ih, hL_eq]
      | pred n ih =>
        have hinvL : (φ ^ (-(L : ℤ))) b.val = b.val := by
          have := congrArg (fun x => (φ ^ (-(L : ℤ))) x) hL_eq
          simpa [← Equiv.Perm.mul_apply, ← zpow_add] using this.symm
        have heq : (L : ℤ) * (-(n : ℤ) - 1) = -(L : ℤ) + (L : ℤ) * (-(n : ℤ)) := by ring
        rw [heq, zpow_add, Equiv.Perm.mul_apply, ih, hinvL]
  have hL_even : L % 2 = 0 := by
    by_contra hodd
    have hL_form : L = 2 * (L / 2) + 1 := by omega
    let m : ℕ := L / 2
    have hfix : α ((φ ^ (m : ℤ)) b.val) = (φ ^ (m : ℤ)) b.val := by
      rw [hα_zpow, b.property]
      have hdiff : ((m : ℤ) - (-(m + 1 : ℤ))) = (L : ℤ) := by omega
      have hstep : (φ ^ ((L : ℤ) + (-(m + 1 : ℤ)))) b.val = (φ ^ (-(m + 1 : ℤ))) b.val := by
        rw [add_comm, zpow_add, Equiv.Perm.mul_apply, hL_eq]
      have heq2 : (L : ℤ) + (-(m + 1 : ℤ)) = (m : ℤ) := by omega
      rw [heq2] at hstep
      exact hstep.symm
    exact hαf ((φ ^ (m : ℤ)) b.val) hfix
  let h : ℕ := L / 2
  have hh_pos : 0 < h := by omega
  have hh_lt : h < L := by omega
  have hL_eq_2h : L = 2 * h := by omega
  have hb'_fix : β ((φ ^ (h : ℤ)) b.val) = (φ ^ (h : ℤ)) b.val := by
    rw [hβ_zpow, b.property]
    have hstep : (φ ^ ((L : ℤ) + (-(h : ℤ)))) b.val = (φ ^ (-(h : ℤ))) b.val := by
      rw [add_comm, zpow_add, Equiv.Perm.mul_apply, hL_eq]
    have heq2 : (L : ℤ) + (-(h : ℤ)) = (h : ℤ) := by omega
    rw [heq2] at hstep
    exact hstep.symm
  let b' : {x : H // β x = x} := ⟨(φ ^ (h : ℤ)) b.val, hb'_fix⟩
  refine ⟨b', ⟨?_, ?_⟩, ?_⟩
  · intro heq
    have hval : (φ ^ (h : ℤ)) b.val = b.val := congrArg Subtype.val heq
    exact hL_min h hh_pos hh_lt hval
  · exact (horbit_iff b'.val).mpr ⟨(h : ℤ), rfl⟩
  · rintro y ⟨hy_ne, hy_rel⟩
    obtain ⟨k, hk⟩ := (horbit_iff y.val).mp hy_rel
    let r : ℤ := k % (L : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg k (by omega)
    have hrL : r < (L : ℤ) := Int.emod_lt_of_pos k (by omega)
    have hy_r : y.val = (φ ^ r) b.val := by
      have hdiv : r + (L : ℤ) * (k / (L : ℤ)) = k := by
        linarith [Int.mul_ediv_add_emod k (L : ℤ)]
      rw [hk, ← hdiv, zpow_add, Equiv.Perm.mul_apply,
        (hL_dvd ((L : ℤ) * (k / (L : ℤ)))).mpr (dvd_mul_right _ _)]
    have hβy : (φ ^ r) b.val = (φ ^ (-r)) b.val := by
      calc (φ ^ r) b.val = y.val := hy_r.symm
        _ = β y.val := y.property.symm
        _ = β ((φ ^ r) b.val) := by rw [hy_r]
        _ = (φ ^ (-r)) (β b.val) := hβ_zpow r b.val
        _ = (φ ^ (-r)) b.val := by rw [b.property]
    have h2r : (φ ^ (2 * r)) b.val = b.val := by
      have h1 := congrArg (fun x => (φ ^ r) x) hβy
      simp only [← Equiv.Perm.mul_apply, ← zpow_add] at h1
      have ha1 : r + r = 2 * r := by ring
      have ha2 : r + -r = 0 := by ring
      rw [ha1, ha2, zpow_zero, Equiv.Perm.one_apply] at h1
      exact h1
    have hdvd : (L : ℤ) ∣ 2 * r := (hL_dvd (2 * r)).mp h2r
    obtain ⟨t, ht⟩ := hdvd
    have hr_ne0 : r ≠ 0 := by
      intro hr0'
      apply hy_ne
      apply Subtype.ext
      rw [hy_r, hr0', zpow_zero, Equiv.Perm.one_apply]
    have hr_pos_z : (0 : ℤ) < r := by omega
    have hL_pos_z : (0 : ℤ) < (L : ℤ) := by omega
    have hL_2h_z : (L : ℤ) = 2 * (h : ℤ) := by exact_mod_cast hL_eq_2h
    have ht1 : t = 1 := by nlinarith
    have hr_eq_h : r = (h : ℤ) := by nlinarith
    apply Subtype.ext
    rw [hy_r, hr_eq_h]

noncomputable def contractPerm {H : Type} [Fintype H]
    (α β : Equiv.Perm H)
    (hα2 : ∀ x, α (α x) = x) (hαf : ∀ x, α x ≠ x) (hβ2 : ∀ x, β (β x) = x) :
    Equiv.Perm {x : H // β x = x} := by
  classical
  let f : {x : H // β x = x} → {x : H // β x = x} :=
    fun b => Classical.choose (exists_unique_partner α β hα2 hαf hβ2 b)
  have hf_spec : ∀ b, f b ≠ b ∧ invRel α β b.val (f b).val :=
    fun b => (Classical.choose_spec (exists_unique_partner α β hα2 hαf hβ2 b)).1
  have hf_uniq : ∀ b y, y ≠ b ∧ invRel α β b.val y.val → y = f b :=
    fun b y hy => (Classical.choose_spec (exists_unique_partner α β hα2 hαf hβ2 b)).2 y hy
  have hf_invol : ∀ b, f (f b) = b := fun b => by
    symm
    exact hf_uniq (f b) b ⟨(hf_spec b).1.symm, invRel_symm (hf_spec b).2⟩
  exact
    { toFun := f
      invFun := f
      left_inv := hf_invol
      right_inv := hf_invol }

private lemma contractPerm_spec {H : Type} [Fintype H]
    (α β : Equiv.Perm H)
    (hα2 : ∀ x, α (α x) = x) (hαf : ∀ x, α x ≠ x) (hβ2 : ∀ x, β (β x) = x)
    (b : {x : H // β x = x}) :
    contractPerm α β hα2 hαf hβ2 b ≠ b ∧
    invRel α β b.val (contractPerm α β hα2 hαf hβ2 b).val :=
  (Classical.choose_spec (exists_unique_partner α β hα2 hαf hβ2 b)).1

private lemma contractPerm_eq_iff {H : Type} [Fintype H]
    (α β : Equiv.Perm H)
    (hα2 : ∀ x, α (α x) = x) (hαf : ∀ x, α x ≠ x) (hβ2 : ∀ x, β (β x) = x)
    (b y : {x : H // β x = x}) :
    contractPerm α β hα2 hαf hβ2 b = y ↔ y ≠ b ∧ invRel α β b.val y.val := by
  constructor
  · rintro rfl; exact contractPerm_spec α β hα2 hαf hβ2 b
  · intro hy
    exact ((Classical.choose_spec (exists_unique_partner α β hα2 hαf hβ2 b)).2 y hy).symm

private lemma contractPerm_invol {H : Type} [Fintype H]
    (α β : Equiv.Perm H)
    (hα2 : ∀ x, α (α x) = x) (hαf : ∀ x, α x ≠ x) (hβ2 : ∀ x, β (β x) = x)
    (b : {x : H // β x = x}) :
    contractPerm α β hα2 hαf hβ2 (contractPerm α β hα2 hαf hβ2 b) = b := by
  have h := contractPerm_spec α β hα2 hαf hβ2 b
  exact (contractPerm_eq_iff α β hα2 hαf hβ2 _ _).mpr ⟨h.1.symm, invRel_symm h.2⟩

def invSetoid {H : Type} (α β : Equiv.Perm H) : Setoid H where
  r := invRel α β
  iseqv := ⟨invRel_refl α β, fun h => invRel_symm h, fun h1 h2 => invRel_trans h1 h2⟩

private lemma invRel_mono {H H' : Type} (f : H → H') {α β : Equiv.Perm H}
    {α' β' : Equiv.Perm H'} (hα : ∀ x, invRel α' β' (f x) (f (α x)))
    (hβ : ∀ x, invRel α' β' (f x) (f (β x))) {x y : H} (h : invRel α β x y) :
    invRel α' β' (f x) (f y) := by
  induction h with
  | rel u v huv =>
    rcases huv with rfl | rfl
    · exact hα u
    · exact hβ u
  | refl _ => exact invRel_refl _ _ _
  | symm _ _ _ ih => exact invRel_symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact invRel_trans ih1 ih2

noncomputable def loopCount {H : Type} (α β : Equiv.Perm H) : ℕ :=
  Nat.card {c : Quotient (invSetoid α β) //
    ∀ x : H, Quotient.mk (invSetoid α β) x = c → β x ≠ x}

private lemma quot_eq_iff_invRel {H : Type} (α β : Equiv.Perm H) (x y : H) :
    Quotient.mk (invSetoid α β) x = Quotient.mk (invSetoid α β) y ↔ invRel α β x y :=
  Quotient.eq

-- Two-step contraction theorem (proves associativity of diagram composition)
private lemma contract_two_step {H : Type} [Fintype H] [DecidableEq H]
    (α β₁ β₂ : Equiv.Perm H)
    (hα2 : ∀ x, α (α x) = x) (hαf : ∀ x, α x ≠ x)
    (hβ₁2 : ∀ x, β₁ (β₁ x) = x) (hβ₂2 : ∀ x, β₂ (β₂ x) = x)
    (hdisj : ∀ x, β₁ x ≠ x → β₂ x = x) :
    let H₁ := {x : H // β₁ x = x}
    let α₁ : Equiv.Perm H₁ := contractPerm α β₁ hα2 hαf hβ₁2
    have hdisj' : ∀ x, β₂ x ≠ x → β₁ x = x := fun x hx => by
      by_contra h1; exact hx (hdisj x h1)
    have hcomm : β₁ * β₂ = β₂ * β₁ := by
      apply Equiv.ext; intro x
      simp only [Equiv.Perm.mul_apply]
      by_cases h1 : β₁ x = x
      · by_cases h2 : β₂ x = x
        · rw [h1, h2, h1]
        · rw [h1, hdisj' (β₂ x) (by intro h; rw [hβ₂2] at h; exact h2 h.symm)]
      · rw [hdisj x h1, hdisj (β₁ x) (by intro h; rw [hβ₁2] at h; exact h1 h.symm)]
    have hβ₁₂2 : ∀ x, (β₁ * β₂) ((β₁ * β₂) x) = x := fun x => by
      have hsq : (β₁ * β₂) * (β₁ * β₂) = 1 := by
        calc (β₁ * β₂) * (β₁ * β₂) = β₁ * (β₂ * β₁) * β₂ := by group
          _ = β₁ * (β₁ * β₂) * β₂ := by rw [← hcomm]
          _ = (β₁ * β₁) * (β₂ * β₂) := by group
          _ = 1 := by
            have h1 : β₁ * β₁ = 1 := Equiv.ext hβ₁2
            have h2 : β₂ * β₂ = 1 := Equiv.ext hβ₂2
            rw [h1, h2, mul_one]
      simpa [Equiv.Perm.mul_apply] using congrArg (fun p : Equiv.Perm H => p x) hsq
    let β₂' : Equiv.Perm H₁ :=
      { toFun := fun x => ⟨β₂ x.val, by
          have := congrArg (fun p : Equiv.Perm H => p x.val) hcomm
          simp only [Equiv.Perm.mul_apply] at this
          rw [this, x.property]⟩
        invFun := fun x => ⟨β₂ x.val, by
          have := congrArg (fun p : Equiv.Perm H => p x.val) hcomm
          simp only [Equiv.Perm.mul_apply] at this
          rw [this, x.property]⟩
        left_inv := fun x => Subtype.ext (hβ₂2 x.val)
        right_inv := fun x => Subtype.ext (hβ₂2 x.val) }
    have hα₁2 : ∀ x : H₁, α₁ (α₁ x) = x := contractPerm_invol α β₁ hα2 hαf hβ₁2
    have hα₁f : ∀ x : H₁, α₁ x ≠ x := fun x => (contractPerm_spec α β₁ hα2 hαf hβ₁2 x).1
    have hβ₂'2 : ∀ x : H₁, β₂' (β₂' x) = x := fun x => Subtype.ext (hβ₂2 x.val)
    (∀ (x : {u : H₁ // β₂' u = u}),
      (contractPerm α₁ β₂' hα₁2 hα₁f hβ₂'2 x).val.val =
      (contractPerm α (β₁ * β₂) hα2 hαf hβ₁₂2
        ⟨x.val.val, by
          simp only [Equiv.Perm.mul_apply]
          have h2 : β₂ x.val.val = x.val.val := congrArg Subtype.val x.property
          rw [h2, x.val.property]⟩).val) ∧
    loopCount α β₁ + loopCount α₁ β₂' = loopCount α (β₁ * β₂) := by
  classical
  intro H₁ α₁ hdisj' hcomm hβ₁₂2 β₂' hα₁2 hα₁f hβ₂'2
  -- Show invRel α (β₁ * β₂) equals the relation generated by α, β₁, β₂
  have hrel_step_β₁ : ∀ x : H, invRel α (β₁ * β₂) x (β₁ x) := fun x => by
    by_cases h1 : β₁ x = x
    · rw [h1]; exact invRel_refl _ _ _
    · have heq : (β₁ * β₂) x = β₁ x := by simp only [Equiv.Perm.mul_apply, hdisj x h1]
      rw [← heq]; exact invRel_beta _ _ _
  have hrel_step_β₂ : ∀ x : H, invRel α (β₁ * β₂) x (β₂ x) := fun x => by
    by_cases h2 : β₂ x = x
    · rw [h2]; exact invRel_refl _ _ _
    · have heq : (β₁ * β₂) x = β₂ x := by
        simp only [Equiv.Perm.mul_apply]
        exact hdisj' (β₂ x) (by intro h; rw [hβ₂2] at h; exact h2 h.symm)
      rw [← heq]; exact invRel_beta _ _ _
  have hrel1_imp : ∀ {x y : H}, invRel α β₁ x y → invRel α (β₁ * β₂) x y := by
    intro x y hxy
    induction hxy with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · exact invRel_alpha _ _ _
      · exact hrel_step_β₁ u
    | refl _ => exact invRel_refl _ _ _
    | symm _ _ _ ih => exact invRel_symm ih
    | trans _ _ _ _ _ ih1 ih2 => exact invRel_trans ih1 ih2
  -- Restriction lemma: for x, y in H₁, invRel α₁ β₂' x y ↔ invRel α (β₁ * β₂) x.val y.val
  have hrestrict : ∀ x y : H₁, invRel α₁ β₂' x y ↔ invRel α (β₁ * β₂) x.val y.val := by
    intro x y
    constructor
    · intro hxy
      induction hxy with
      | rel u v huv =>
        rcases huv with rfl | rfl
        · exact hrel1_imp (contractPerm_spec α β₁ hα2 hαf hβ₁2 u).2
        · exact hrel_step_β₂ u.val
      | refl _ => exact invRel_refl _ _ _
      | symm _ _ _ ih => exact invRel_symm ih
      | trans _ _ _ _ _ ih1 ih2 => exact invRel_trans ih1 ih2
    · intro hxy
      let P : H → Prop := fun z => ∃ u : H₁, invRel α β₁ z u.val ∧ invRel α₁ β₂' x u
      have hP_inv : ∀ u v : H, invRel α (β₁ * β₂) u v → (P u ↔ P v) := by
        intro u v huv
        have hP_α : ∀ w : H, P w → P (α w) := by
          rintro w ⟨t, hwt, hxt⟩
          exact ⟨t, invRel_trans (invRel_symm (invRel_alpha α β₁ w)) hwt, hxt⟩
        have hP_β₁ : ∀ w : H, P w → P (β₁ w) := by
          rintro w ⟨t, hwt, hxt⟩
          exact ⟨t, invRel_trans (invRel_symm (invRel_beta α β₁ w)) hwt, hxt⟩
        have hP_β₂ : ∀ w : H, P w → P (β₂ w) := by
          rintro w ⟨t, hwt, hxt⟩
          by_cases hw1 : β₁ w = w
          · let w₁ : H₁ := ⟨w, hw1⟩
            have hrel_wt : invRel α₁ β₂' w₁ t := by
              by_cases heq : t = w₁
              · rw [heq]; exact invRel_refl _ _ _
              · have hα₁w : α₁ w₁ = t :=
                  (contractPerm_eq_iff α β₁ hα2 hαf hβ₁2 w₁ t).mpr ⟨heq, hwt⟩
                rw [← hα₁w]; exact invRel_alpha _ _ _
            have hxw : invRel α₁ β₂' x w₁ := invRel_trans hxt (invRel_symm hrel_wt)
            exact ⟨β₂' w₁, invRel_refl _ _ _, invRel_trans hxw (invRel_beta _ _ _)⟩
          · rw [hdisj w hw1]
            exact ⟨t, hwt, hxt⟩
        have hP_β₁₂ : ∀ w : H, P w → P ((β₁ * β₂) w) := fun w hw => by
          simp only [Equiv.Perm.mul_apply]
          exact hP_β₁ (β₂ w) (hP_β₂ w hw)
        induction huv with
        | rel a b hab =>
          rcases hab with rfl | rfl
          · exact ⟨hP_α a, fun h => by have h' := hP_α (α a) h; rwa [hα2 a] at h'⟩
          · exact ⟨hP_β₁₂ a, fun h => by have h' := hP_β₁₂ ((β₁ * β₂) a) h; rwa [hβ₁₂2 a] at h'⟩
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      have hPx : P x.val := ⟨x, invRel_refl _ _ _, invRel_refl _ _ _⟩
      obtain ⟨u, hyu, hxu⟩ := (hP_inv x.val y.val hxy).mp hPx
      have huy : invRel α₁ β₂' u y := by
        by_cases heq : u = y
        · rw [heq]; exact invRel_refl _ _ _
        · have hα₁y : α₁ y = u :=
            (contractPerm_eq_iff α β₁ hα2 hαf hβ₁2 y u).mpr ⟨heq, hyu⟩
          rw [← hα₁y]; exact invRel_symm (invRel_alpha _ _ _)
      exact invRel_trans hxu huy
  -- Part 1: Boundary contraction equality
  have hpart1 : ∀ (x : {u : H₁ // β₂' u = u}),
      (contractPerm α₁ β₂' hα₁2 hα₁f hβ₂'2 x).val.val =
      (contractPerm α (β₁ * β₂) hα2 hαf hβ₁₂2
        ⟨x.val.val, by
          simp only [Equiv.Perm.mul_apply]
          have h2 : β₂ x.val.val = x.val.val := congrArg Subtype.val x.property
          rw [h2, x.val.property]⟩).val := by
    intro x
    let bx : {z : H // (β₁ * β₂) z = z} :=
      ⟨x.val.val, by
        simp only [Equiv.Perm.mul_apply]
        have h2 : β₂ x.val.val = x.val.val := congrArg Subtype.val x.property
        rw [h2, x.val.property]⟩
    let y := contractPerm α₁ β₂' hα₁2 hα₁f hβ₂'2 x
    have hy_spec := contractPerm_spec α₁ β₂' hα₁2 hα₁f hβ₂'2 x
    let by_ : {z : H // (β₁ * β₂) z = z} :=
      ⟨y.val.val, by
        simp only [Equiv.Perm.mul_apply]
        have h2 : β₂ y.val.val = y.val.val := congrArg Subtype.val y.property
        rw [h2, y.val.property]⟩
    have hne : by_ ≠ bx := fun h => by
      have hval : y.val.val = x.val.val :=
        congrArg (fun z : {z : H // (β₁ * β₂) z = z} => z.val) h
      exact hy_spec.1 (Subtype.ext (Subtype.ext hval))
    have hrel : invRel α (β₁ * β₂) bx.val by_.val := (hrestrict x.val y.val).mp hy_spec.2
    have heq := (contractPerm_eq_iff α (β₁ * β₂) hα2 hαf hβ₁₂2 bx by_).mpr ⟨hne, hrel⟩
    exact (congrArg Subtype.val heq).symm
  -- Part 2: Loop count additivity
  have hfix12 : ∀ z : H, (β₁ * β₂) z = z ↔ β₁ z = z ∧ β₂ z = z := fun z => by
    constructor
    · intro h
      by_cases h1 : β₁ z = z
      · refine ⟨h1, ?_⟩
        have hc := congrArg (fun p : Equiv.Perm H => p z) hcomm
        simp only [Equiv.Perm.mul_apply] at h hc
        have : β₂ (β₁ z) = z := by rw [← hc, h]
        rw [h1] at this; exact this
      · have h2 : β₂ z = z := hdisj z h1
        simp only [Equiv.Perm.mul_apply, h2] at h
        exact absurd h h1
    · rintro ⟨h1, h2⟩
      simp only [Equiv.Perm.mul_apply, h2, h1]
  have hpart2 : loopCount α β₁ + loopCount α₁ β₂' = loopCount α (β₁ * β₂) := by
    unfold loopCount
    let : Fintype (Quotient (invSetoid α β₁)) := Quotient.fintype (invSetoid α β₁)
    let : Fintype (Quotient (invSetoid α₁ β₂')) := Quotient.fintype (invSetoid α₁ β₂')
    let : Fintype (Quotient (invSetoid α (β₁ * β₂))) := Quotient.fintype (invSetoid α (β₁ * β₂))
    let L₁ := {c : Quotient (invSetoid α β₁) //
      ∀ x : H, Quotient.mk (invSetoid α β₁) x = c → β₁ x ≠ x}
    let L₂ := {c : Quotient (invSetoid α₁ β₂') //
      ∀ x : H₁, Quotient.mk (invSetoid α₁ β₂') x = c → β₂' x ≠ x}
    let L₁₂ := {c : Quotient (invSetoid α (β₁ * β₂)) //
      ∀ x : H, Quotient.mk (invSetoid α (β₁ * β₂)) x = c → (β₁ * β₂) x ≠ x}
    -- Pure β₁-loops are closed under β₂ hence equal their invRel α (β₁ * β₂)-class
    have hpure_eq : ∀ z : H, (∀ w : H, invRel α β₁ z w → β₁ w ≠ w) →
        ∀ w : H, invRel α (β₁ * β₂) z w ↔ invRel α β₁ z w := by
      intro z hz w
      constructor
      · intro hzw
        have hclosed : ∀ u v : H, invRel α (β₁ * β₂) u v →
            (invRel α β₁ z u ↔ invRel α β₁ z v) := by
          intro u v huv
          have hstep_b12 : ∀ a : H, invRel α β₁ z a → invRel α β₁ z ((β₁ * β₂) a) := fun a hza => by
            have ha1 : β₁ a ≠ a := hz a hza
            have ha2 : β₂ a = a := hdisj a ha1
            simp only [Equiv.Perm.mul_apply, ha2]
            exact invRel_trans hza (invRel_beta α β₁ a)
          induction huv with
          | rel a b hab =>
            rcases hab with rfl | rfl
            · exact ⟨fun h => invRel_trans h (invRel_alpha _ _ _),
                fun h => by have h' := invRel_trans h (invRel_alpha _ _ _); rwa [hα2 a] at h'⟩
            · exact ⟨hstep_b12 a, fun h => by have h' := hstep_b12 ((β₁ * β₂) a) h; rwa [hβ₁₂2 a] at h'⟩
          | refl _ => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        exact (hclosed z w hzw).mp (invRel_refl _ _ _)
      · exact hrel1_imp
    -- Map L₁ ⊕ L₂ ≃ L₁₂
    let map1 : L₁ → L₁₂ := fun c =>
      let q : Quotient (invSetoid α (β₁ * β₂)) :=
        Quotient.lift (fun x => Quotient.mk (invSetoid α (β₁ * β₂)) x)
          (fun _ _ h => Quotient.sound (hrel1_imp h)) c.val
      ⟨q, by
        intro x hx
        rcases Quotient.exists_rep c.val with ⟨z, hz⟩
        have hz_pure : ∀ w, invRel α β₁ z w → β₁ w ≠ w := fun w hzw =>
          c.property w (by rw [← hz]; exact (quot_eq_iff_invRel α β₁ w z).mpr (invRel_symm hzw))
        have hq : q = Quotient.mk (invSetoid α (β₁ * β₂)) z := by
          dsimp only [q]; rw [← hz]; rfl
        rw [hq] at hx
        have hzx : invRel α (β₁ * β₂) z x := invRel_symm ((quot_eq_iff_invRel _ _ _ _).mp hx)
        have hzx1 : invRel α β₁ z x := (hpure_eq z hz_pure x).mp hzx
        intro hfix
        exact hz_pure x hzx1 ((hfix12 x).mp hfix).1⟩
    let map2 : L₂ → L₁₂ := fun c =>
      let q : Quotient (invSetoid α (β₁ * β₂)) :=
        Quotient.lift (fun x : H₁ => Quotient.mk (invSetoid α (β₁ * β₂)) x.val)
          (fun _ _ h => Quotient.sound ((hrestrict _ _).mp h)) c.val
      ⟨q, by
        intro x hx
        rcases Quotient.exists_rep c.val with ⟨z, hz⟩
        have hq : q = Quotient.mk (invSetoid α (β₁ * β₂)) z.val := by
          dsimp only [q]; rw [← hz]; rfl
        rw [hq] at hx
        intro hfix
        have ⟨hx1, hx2⟩ := (hfix12 x).mp hfix
        let x₁ : H₁ := ⟨x, hx1⟩
        have hzx : invRel α₁ β₂' z x₁ :=
          (hrestrict z x₁).mpr (invRel_symm ((quot_eq_iff_invRel _ _ _ _).mp hx))
        have hne : β₂' x₁ ≠ x₁ :=
          c.property x₁ (by rw [← hz]; exact (quot_eq_iff_invRel _ _ _ _).mpr (invRel_symm hzx))
        exact hne (Subtype.ext hx2)⟩
    have hbij : Function.Bijective (Sum.elim map1 map2 : L₁ ⊕ L₂ → L₁₂) := by
      constructor
      · intro a b hab
        cases a with
        | inl c₁ =>
          cases b with
          | inl d₁ =>
            rcases Quotient.exists_rep c₁.val with ⟨z₁, hz₁⟩
            rcases Quotient.exists_rep d₁.val with ⟨z₂, hz₂⟩
            have hq : Quotient.mk (invSetoid α (β₁ * β₂)) z₁ =
                Quotient.mk (invSetoid α (β₁ * β₂)) z₂ := by
              have hval := congrArg Subtype.val hab
              dsimp only [Sum.elim, map1] at hval
              rw [← hz₁, ← hz₂] at hval
              exact hval
            have hz₁_pure : ∀ w, invRel α β₁ z₁ w → β₁ w ≠ w := fun w hw =>
              c₁.property w (by rw [← hz₁]; exact (quot_eq_iff_invRel _ _ _ _).mpr (invRel_symm hw))
            have hrel1 : invRel α β₁ z₁ z₂ :=
              (hpure_eq z₁ hz₁_pure z₂).mp ((quot_eq_iff_invRel _ _ _ _).mp hq)
            congr 1; apply Subtype.ext
            rw [← hz₁, ← hz₂]; exact Quotient.sound hrel1
          | inr d₂ =>
            exfalso
            rcases Quotient.exists_rep c₁.val with ⟨z₁, hz₁⟩
            rcases Quotient.exists_rep d₂.val with ⟨z₂, hz₂⟩
            have hq : Quotient.mk (invSetoid α (β₁ * β₂)) z₁ =
                Quotient.mk (invSetoid α (β₁ * β₂)) z₂.val := by
              have hval := congrArg Subtype.val hab
              dsimp only [Sum.elim, map1, map2] at hval
              rw [← hz₁, ← hz₂] at hval
              exact hval
            have hz₁_pure : ∀ w, invRel α β₁ z₁ w → β₁ w ≠ w := fun w hw =>
              c₁.property w (by rw [← hz₁]; exact (quot_eq_iff_invRel _ _ _ _).mpr (invRel_symm hw))
            have hrel1 : invRel α β₁ z₁ z₂.val :=
              (hpure_eq z₁ hz₁_pure z₂.val).mp ((quot_eq_iff_invRel _ _ _ _).mp hq)
            exact hz₁_pure z₂.val hrel1 z₂.property
        | inr c₂ =>
          cases b with
          | inl d₁ =>
            exfalso
            rcases Quotient.exists_rep c₂.val with ⟨z₁, hz₁⟩
            rcases Quotient.exists_rep d₁.val with ⟨z₂, hz₂⟩
            have hq : Quotient.mk (invSetoid α (β₁ * β₂)) z₁.val =
                Quotient.mk (invSetoid α (β₁ * β₂)) z₂ := by
              have hval := congrArg Subtype.val hab
              dsimp only [Sum.elim, map1, map2] at hval
              rw [← hz₁, ← hz₂] at hval
              exact hval
            have hz₂_pure : ∀ w, invRel α β₁ z₂ w → β₁ w ≠ w := fun w hw =>
              d₁.property w (by rw [← hz₂]; exact (quot_eq_iff_invRel _ _ _ _).mpr (invRel_symm hw))
            have hrel1 : invRel α β₁ z₂ z₁.val :=
              (hpure_eq z₂ hz₂_pure z₁.val).mp (invRel_symm ((quot_eq_iff_invRel _ _ _ _).mp hq))
            exact hz₂_pure z₁.val hrel1 z₁.property
          | inr d₂ =>
            rcases Quotient.exists_rep c₂.val with ⟨z₁, hz₁⟩
            rcases Quotient.exists_rep d₂.val with ⟨z₂, hz₂⟩
            have hq : Quotient.mk (invSetoid α (β₁ * β₂)) z₁.val =
                Quotient.mk (invSetoid α (β₁ * β₂)) z₂.val := by
              have hval := congrArg Subtype.val hab
              dsimp only [Sum.elim, map2] at hval
              rw [← hz₁, ← hz₂] at hval
              exact hval
            have hrel2 : invRel α₁ β₂' z₁ z₂ :=
              (hrestrict z₁ z₂).mpr ((quot_eq_iff_invRel _ _ _ _).mp hq)
            congr 1; apply Subtype.ext
            rw [← hz₁, ← hz₂]; exact Quotient.sound hrel2
      · intro c
        rcases Quotient.exists_rep c.val with ⟨z, hz⟩
        by_cases hex : ∃ u : H₁, invRel α (β₁ * β₂) z u.val
        · obtain ⟨u, hzu⟩ := hex
          refine ⟨Sum.inr ⟨Quotient.mk (invSetoid α₁ β₂') u, ?_⟩, ?_⟩
          · intro x hx heq
            have hux : invRel α₁ β₂' u x := invRel_symm ((quot_eq_iff_invRel _ _ _ _).mp hx)
            have hzx : invRel α (β₁ * β₂) z x.val := invRel_trans hzu ((hrestrict u x).mp hux)
            have hfix : (β₁ * β₂) x.val = x.val :=
              (hfix12 x.val).mpr ⟨x.property, congrArg Subtype.val heq⟩
            exact c.property x.val (by rw [← hz]; exact (quot_eq_iff_invRel _ _ _ _).mpr (invRel_symm hzx)) hfix
          · apply Subtype.ext
            dsimp only [Sum.elim, map2]
            rw [← hz]; exact Quotient.sound (invRel_symm hzu)
        · push Not at hex
          refine ⟨Sum.inl ⟨Quotient.mk (invSetoid α β₁) z, ?_⟩, ?_⟩
          · intro x hx hfix1
            have hzx1 : invRel α β₁ z x := invRel_symm ((quot_eq_iff_invRel _ _ _ _).mp hx)
            exact hex ⟨x, hfix1⟩ (hrel1_imp hzx1)
          · apply Subtype.ext
            dsimp only [Sum.elim, map1]
            exact hz
    have hcard := Nat.card_congr (Equiv.ofBijective _ hbij)
    rw [Nat.card_sum] at hcard
    exact hcard
  exact ⟨hpart1, hpart2⟩

-- Transport of contraction along an equivalence H ≃ H'
private lemma invRel_map_iff {H H' : Type} (e : H ≃ H') (α β : Equiv.Perm H) (x y : H) :
    invRel (e.permCongr α) (e.permCongr β) (e x) (e y) ↔ invRel α β x y := by
  constructor
  · intro h
    have hback : ∀ u v : H', invRel (e.permCongr α) (e.permCongr β) u v →
        invRel α β (e.symm u) (e.symm v) := by
      intro u v huv
      induction huv with
      | rel a b hab =>
        rcases hab with rfl | rfl
        · simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
          exact invRel_alpha α β (e.symm a)
        · simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
          exact invRel_beta α β (e.symm a)
      | refl _ => exact invRel_refl _ _ _
      | symm _ _ _ ih => exact invRel_symm ih
      | trans _ _ _ _ _ ih1 ih2 => exact invRel_trans ih1 ih2
    simpa using hback (e x) (e y) h
  · intro h
    induction h with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · have : e (α a) = (e.permCongr α) (e a) := by simp [Equiv.permCongr_apply]
        rw [this]; exact invRel_alpha _ _ _
      · have : e (β a) = (e.permCongr β) (e a) := by simp [Equiv.permCongr_apply]
        rw [this]; exact invRel_beta _ _ _
    | refl _ => exact invRel_refl _ _ _
    | symm _ _ _ ih => exact invRel_symm ih
    | trans _ _ _ _ _ ih1 ih2 => exact invRel_trans ih1 ih2

private lemma loopCount_congr {H H' : Type} [Fintype H] [Fintype H']
    (e : H ≃ H') (α β : Equiv.Perm H) :
    loopCount (e.permCongr α) (e.permCongr β) = loopCount α β := by
  classical
  unfold loopCount
  refine Nat.card_congr
    { toFun := fun c =>
        ⟨Quotient.lift (fun x => Quotient.mk (invSetoid α β) (e.symm x))
          (fun a b hab => by
            have hab' : invRel (e.permCongr α) (e.permCongr β) a b := hab
            exact Quotient.sound ((invRel_map_iff e α β (e.symm a) (e.symm b)).mp (by simpa using hab')))
          c.val, by
          intro x hx hfix
          rcases Quotient.exists_rep c.val with ⟨z, hz⟩
          have hz' : Quotient.mk (invSetoid α β) x = Quotient.mk (invSetoid α β) (e.symm z) := by
            rw [hx, ← hz]; rfl
          have hrel : invRel (e.permCongr α) (e.permCongr β) (e x) z := by
            have := (invRel_map_iff e α β x (e.symm z)).mpr ((quot_eq_iff_invRel _ _ _ _).mp hz')
            simpa using this
          exact c.property (e x) (by rw [← hz]; exact Quotient.sound hrel)
            (by simp [Equiv.permCongr_apply, hfix])⟩
      invFun := fun c =>
        ⟨Quotient.lift (fun x => Quotient.mk (invSetoid (e.permCongr α) (e.permCongr β)) (e x))
          (fun a b hab => Quotient.sound ((invRel_map_iff e α β a b).mpr hab))
          c.val, by
          intro x hx hfix
          rcases Quotient.exists_rep c.val with ⟨z, hz⟩
          have hz' : Quotient.mk (invSetoid (e.permCongr α) (e.permCongr β)) x =
              Quotient.mk (invSetoid (e.permCongr α) (e.permCongr β)) (e z) := by
            rw [hx, ← hz]; rfl
          have hrel : invRel α β (e.symm x) z :=
            (invRel_map_iff e α β (e.symm x) z).mp (by simpa using (quot_eq_iff_invRel _ _ _ _).mp hz')
          have hfix' : β (e.symm x) = e.symm x := by
            have := congrArg e.symm hfix
            simpa [Equiv.permCongr_apply] using this
          exact c.property (e.symm x) (by rw [← hz]; exact Quotient.sound hrel) hfix'⟩
      left_inv := fun ⟨q, hq⟩ => by
        apply Subtype.ext
        revert hq
        refine Quotient.inductionOn q (fun z _ => ?_)
        show Quotient.mk (invSetoid (e.permCongr α) (e.permCongr β)) (e (e.symm z)) =
          Quotient.mk (invSetoid (e.permCongr α) (e.permCongr β)) z
        rw [Equiv.apply_symm_apply]
      right_inv := fun ⟨q, hq⟩ => by
        apply Subtype.ext
        revert hq
        refine Quotient.inductionOn q (fun z _ => ?_)
        show Quotient.mk (invSetoid α β) (e.symm (e z)) = Quotient.mk (invSetoid α β) z
        rw [Equiv.symm_apply_apply] }

-- Diagram composition via half-edge contraction on Bool × (Fin r ⊕ Fin r)
-- false = upper diagram d₁, true = lower diagram d₂
-- Glue (false, inr i) <-> (true, inl i); outer boundary = {(false, inl i), (true, inr i)}
private def alpha2 {r : ℕ} (d₁ d₂ : BrauerDiag r) : Equiv.Perm (Bool × (Fin r ⊕ Fin r)) where
  toFun p := (p.1, if p.1 then d₂.toPerm p.2 else d₁.toPerm p.2)
  invFun p := (p.1, if p.1 then d₂.toPerm p.2 else d₁.toPerm p.2)
  left_inv p := by rcases p with ⟨b, x⟩; cases b <;> simp [d₁.involution, d₂.involution]
  right_inv p := by rcases p with ⟨b, x⟩; cases b <;> simp [d₁.involution, d₂.involution]

private def beta2 (r : ℕ) : Equiv.Perm (Bool × (Fin r ⊕ Fin r)) where
  toFun p :=
    match p with
    | (false, Sum.inr i) => (true, Sum.inl i)
    | (true, Sum.inl i) => (false, Sum.inr i)
    | q => q
  invFun p :=
    match p with
    | (false, Sum.inr i) => (true, Sum.inl i)
    | (true, Sum.inl i) => (false, Sum.inr i)
    | q => q
  left_inv p := by rcases p with ⟨_ | _, _ | _⟩ <;> rfl
  right_inv p := by rcases p with ⟨_ | _, _ | _⟩ <;> rfl

private lemma alpha2_invol {r : ℕ} (d₁ d₂ : BrauerDiag r) (p : Bool × (Fin r ⊕ Fin r)) :
    alpha2 d₁ d₂ (alpha2 d₁ d₂ p) = p := by
  rcases p with ⟨_ | _, x⟩ <;> simp [alpha2, d₁.involution, d₂.involution]

private lemma alpha2_nofix {r : ℕ} (d₁ d₂ : BrauerDiag r) (p : Bool × (Fin r ⊕ Fin r)) :
    alpha2 d₁ d₂ p ≠ p := by
  rcases p with ⟨_ | _, x⟩ <;> simp [alpha2, d₁.no_fixed, d₂.no_fixed]

private lemma beta2_invol (r : ℕ) (p : Bool × (Fin r ⊕ Fin r)) :
    beta2 r (beta2 r p) = p := by
  rcases p with ⟨_ | _, _ | _⟩ <;> rfl

private def bdry2Equiv (r : ℕ) :
    {p : Bool × (Fin r ⊕ Fin r) // beta2 r p = p} ≃ (Fin r ⊕ Fin r) where
  toFun p := p.val.2
  invFun x :=
    match x with
    | Sum.inl i => ⟨(false, Sum.inl i), rfl⟩
    | Sum.inr i => ⟨(true, Sum.inr i), rfl⟩
  left_inv p := by
    rcases p with ⟨⟨b, x⟩, hb⟩
    cases b <;> cases x
    · rfl
    · exfalso; exact Bool.noConfusion (congrArg Prod.fst hb)
    · exfalso; exact Bool.noConfusion (congrArg Prod.fst hb)
    · rfl
  right_inv x := by cases x <;> rfl

noncomputable def composeDiag {r : ℕ} (d₁ d₂ : BrauerDiag r) : BrauerDiag r × ℕ :=
  let σ := (bdry2Equiv r).permCongr
    (contractPerm (alpha2 d₁ d₂) (beta2 r) (alpha2_invol d₁ d₂) (alpha2_nofix d₁ d₂) (beta2_invol r))
  (⟨σ,
    fun x => by
      simp only [σ, Equiv.permCongr_apply, Equiv.symm_apply_apply]
      rw [contractPerm_invol]; exact (bdry2Equiv r).apply_symm_apply x,
    fun x h => by
      simp only [σ, Equiv.permCongr_apply] at h
      have h0 : (bdry2Equiv r) (contractPerm (alpha2 d₁ d₂) (beta2 r)
          (alpha2_invol d₁ d₂) (alpha2_nofix d₁ d₂) (beta2_invol r) ((bdry2Equiv r).symm x)) =
          (bdry2Equiv r) ((bdry2Equiv r).symm x) := by
        rw [Equiv.apply_symm_apply]; exact h
      have h' := (bdry2Equiv r).injective h0
      exact (contractPerm_spec (alpha2 d₁ d₂) (beta2 r)
        (alpha2_invol d₁ d₂) (alpha2_nofix d₁ d₂) (beta2_invol r) _).1 h'⟩,
   loopCount (alpha2 d₁ d₂) (beta2 r))

private lemma composeDiag_id_left {r : ℕ} (d : BrauerDiag r) :
    composeDiag (idDiag r) d = (d, 0) := by
  have hrel_step : ∀ i : Fin r,
      invRel (alpha2 (idDiag r) d) (beta2 r) (false, Sum.inl i) (true, Sum.inl i) := fun i =>
    invRel_trans (invRel_alpha _ _ (false, Sum.inl i)) (invRel_beta _ _ (false, Sum.inr i))
  have hrel_pair : ∀ x : Fin r ⊕ Fin r,
      invRel (alpha2 (idDiag r) d) (beta2 r)
        ((bdry2Equiv r).symm x).val ((bdry2Equiv r).symm (d.toPerm x)).val := by
    intro x
    cases x with
    | inl i =>
      have h1 := hrel_step i
      have h2 : invRel (alpha2 (idDiag r) d) (beta2 r) (true, Sum.inl i) (true, d.toPerm (Sum.inl i)) :=
        invRel_alpha _ _ (true, Sum.inl i)
      cases hdi : d.toPerm (Sum.inl i) with
      | inl j =>
        rw [hdi] at h2
        exact invRel_trans (invRel_trans h1 h2) (invRel_symm (hrel_step j))
      | inr j =>
        rw [hdi] at h2
        exact invRel_trans h1 h2
    | inr i =>
      have h2 : invRel (alpha2 (idDiag r) d) (beta2 r) (true, Sum.inr i) (true, d.toPerm (Sum.inr i)) :=
        invRel_alpha _ _ (true, Sum.inr i)
      cases hdi : d.toPerm (Sum.inr i) with
      | inl j =>
        rw [hdi] at h2
        exact invRel_trans h2 (invRel_symm (hrel_step j))
      | inr j =>
        rw [hdi] at h2
        exact h2
  refine Prod.ext (brauerDiag_ext ?_) ?_
  · ext x
    dsimp only [composeDiag, Equiv.permCongr_apply]
    have hne : (bdry2Equiv r).symm (d.toPerm x) ≠ (bdry2Equiv r).symm x :=
      fun h => d.no_fixed x ((bdry2Equiv r).symm.injective h)
    have hcp := (contractPerm_eq_iff (alpha2 (idDiag r) d) (beta2 r)
      (alpha2_invol _ _) (alpha2_nofix _ _) (beta2_invol r)
      ((bdry2Equiv r).symm x) ((bdry2Equiv r).symm (d.toPerm x))).mpr ⟨hne, hrel_pair x⟩
    rw [hcp, Equiv.apply_symm_apply]
  · unfold composeDiag loopCount
    apply Nat.card_eq_zero.mpr; left
    refine ⟨fun ⟨c, hc⟩ => ?_⟩
    rcases Quotient.exists_rep c with ⟨⟨b, x⟩, rfl⟩
    cases b
    · cases x with
      | inl i => exact hc (false, Sum.inl i) rfl rfl
      | inr i =>
        exact hc (false, Sum.inl i) (Quotient.sound (invRel_alpha _ _ (false, Sum.inl i))) rfl
    · cases x with
      | inl i =>
        exact hc (false, Sum.inl i) (Quotient.sound (hrel_step i)) rfl
      | inr i => exact hc (true, Sum.inr i) rfl rfl

private lemma composeDiag_id_right {r : ℕ} (d : BrauerDiag r) :
    composeDiag d (idDiag r) = (d, 0) := by
  have hrel_step : ∀ i : Fin r,
      invRel (alpha2 d (idDiag r)) (beta2 r) (false, Sum.inr i) (true, Sum.inr i) := fun i =>
    invRel_trans (invRel_beta _ _ (false, Sum.inr i)) (invRel_alpha _ _ (true, Sum.inl i))
  have hrel_pair : ∀ x : Fin r ⊕ Fin r,
      invRel (alpha2 d (idDiag r)) (beta2 r)
        ((bdry2Equiv r).symm x).val ((bdry2Equiv r).symm (d.toPerm x)).val := by
    intro x
    cases x with
    | inl i =>
      have h2 : invRel (alpha2 d (idDiag r)) (beta2 r) (false, Sum.inl i) (false, d.toPerm (Sum.inl i)) :=
        invRel_alpha _ _ (false, Sum.inl i)
      cases hdi : d.toPerm (Sum.inl i) with
      | inl j => rw [hdi] at h2; exact h2
      | inr j => rw [hdi] at h2; exact invRel_trans h2 (hrel_step j)
    | inr i =>
      have h1 := invRel_symm (hrel_step i)
      have h2 : invRel (alpha2 d (idDiag r)) (beta2 r) (false, Sum.inr i) (false, d.toPerm (Sum.inr i)) :=
        invRel_alpha _ _ (false, Sum.inr i)
      cases hdi : d.toPerm (Sum.inr i) with
      | inl j => rw [hdi] at h2; exact invRel_trans h1 h2
      | inr j => rw [hdi] at h2; exact invRel_trans (invRel_trans h1 h2) (hrel_step j)
  refine Prod.ext (brauerDiag_ext ?_) ?_
  · ext x
    dsimp only [composeDiag, Equiv.permCongr_apply]
    have hne : (bdry2Equiv r).symm (d.toPerm x) ≠ (bdry2Equiv r).symm x :=
      fun h => d.no_fixed x ((bdry2Equiv r).symm.injective h)
    have hcp := (contractPerm_eq_iff (alpha2 d (idDiag r)) (beta2 r)
      (alpha2_invol _ _) (alpha2_nofix _ _) (beta2_invol r)
      ((bdry2Equiv r).symm x) ((bdry2Equiv r).symm (d.toPerm x))).mpr ⟨hne, hrel_pair x⟩
    rw [hcp, Equiv.apply_symm_apply]
  · unfold composeDiag loopCount
    apply Nat.card_eq_zero.mpr; left
    refine ⟨fun ⟨c, hc⟩ => ?_⟩
    rcases Quotient.exists_rep c with ⟨⟨b, x⟩, rfl⟩
    cases b
    · cases x with
      | inl i => exact hc (false, Sum.inl i) rfl rfl
      | inr i => exact hc (true, Sum.inr i) (Quotient.sound (invRel_symm (hrel_step i))) rfl
    · cases x with
      | inl i =>
        exact hc (true, Sum.inr i)
          (Quotient.sound (invRel_symm (invRel_alpha _ _ (true, Sum.inl i)))) rfl
      | inr i => exact hc (true, Sum.inr i) rfl rfl

-- Three-layer half-edge setup for associativity of composeDiag
private def alpha3 {r : ℕ} (d₁ d₂ d₃ : BrauerDiag r) :
    Equiv.Perm (Fin 3 × (Fin r ⊕ Fin r)) where
  toFun p :=
    match p.1 with
    | ⟨0, _⟩ => (⟨0, by omega⟩, d₁.toPerm p.2)
    | ⟨1, _⟩ => (⟨1, by omega⟩, d₂.toPerm p.2)
    | ⟨2, _⟩ => (⟨2, by omega⟩, d₃.toPerm p.2)
  invFun p :=
    match p.1 with
    | ⟨0, _⟩ => (⟨0, by omega⟩, d₁.toPerm p.2)
    | ⟨1, _⟩ => (⟨1, by omega⟩, d₂.toPerm p.2)
    | ⟨2, _⟩ => (⟨2, by omega⟩, d₃.toPerm p.2)
  left_inv p := by
    rcases p with ⟨⟨k, hk⟩, x⟩
    match k, hk with
    | 0, _ => simp [d₁.involution]
    | 1, _ => simp [d₂.involution]
    | 2, _ => simp [d₃.involution]
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, x⟩
    match k, hk with
    | 0, _ => simp [d₁.involution]
    | 1, _ => simp [d₂.involution]
    | 2, _ => simp [d₃.involution]

private def beta3a (r : ℕ) : Equiv.Perm (Fin 3 × (Fin r ⊕ Fin r)) where
  toFun p :=
    match p with
    | (⟨0, _⟩, Sum.inr i) => (⟨1, by omega⟩, Sum.inl i)
    | (⟨1, _⟩, Sum.inl i) => (⟨0, by omega⟩, Sum.inr i)
    | q => q
  invFun p :=
    match p with
    | (⟨0, _⟩, Sum.inr i) => (⟨1, by omega⟩, Sum.inl i)
    | (⟨1, _⟩, Sum.inl i) => (⟨0, by omega⟩, Sum.inr i)
    | q => q
  left_inv p := by
    rcases p with ⟨⟨k, hk⟩, x⟩
    match k, hk, x with
    | 0, _, Sum.inl _ => rfl
    | 0, _, Sum.inr _ => rfl
    | 1, _, Sum.inl _ => rfl
    | 1, _, Sum.inr _ => rfl
    | 2, _, _ => rfl
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, x⟩
    match k, hk, x with
    | 0, _, Sum.inl _ => rfl
    | 0, _, Sum.inr _ => rfl
    | 1, _, Sum.inl _ => rfl
    | 1, _, Sum.inr _ => rfl
    | 2, _, _ => rfl

private def beta3b (r : ℕ) : Equiv.Perm (Fin 3 × (Fin r ⊕ Fin r)) where
  toFun p :=
    match p with
    | (⟨1, _⟩, Sum.inr i) => (⟨2, by omega⟩, Sum.inl i)
    | (⟨2, _⟩, Sum.inl i) => (⟨1, by omega⟩, Sum.inr i)
    | q => q
  invFun p :=
    match p with
    | (⟨1, _⟩, Sum.inr i) => (⟨2, by omega⟩, Sum.inl i)
    | (⟨2, _⟩, Sum.inl i) => (⟨1, by omega⟩, Sum.inr i)
    | q => q
  left_inv p := by
    rcases p with ⟨⟨k, hk⟩, x⟩
    match k, hk, x with
    | 0, _, _ => rfl
    | 1, _, Sum.inl _ => rfl
    | 1, _, Sum.inr _ => rfl
    | 2, _, Sum.inl _ => rfl
    | 2, _, Sum.inr _ => rfl
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, x⟩
    match k, hk, x with
    | 0, _, _ => rfl
    | 1, _, Sum.inl _ => rfl
    | 1, _, Sum.inr _ => rfl
    | 2, _, Sum.inl _ => rfl
    | 2, _, Sum.inr _ => rfl

private lemma alpha3_invol {r : ℕ} (d₁ d₂ d₃ : BrauerDiag r)
    (p : Fin 3 × (Fin r ⊕ Fin r)) : alpha3 d₁ d₂ d₃ (alpha3 d₁ d₂ d₃ p) = p := by
  rcases p with ⟨⟨k, hk⟩, x⟩
  match k, hk with
  | 0, _ => simp [alpha3, d₁.involution]
  | 1, _ => simp [alpha3, d₂.involution]
  | 2, _ => simp [alpha3, d₃.involution]

private lemma alpha3_nofix {r : ℕ} (d₁ d₂ d₃ : BrauerDiag r)
    (p : Fin 3 × (Fin r ⊕ Fin r)) : alpha3 d₁ d₂ d₃ p ≠ p := by
  rcases p with ⟨⟨k, hk⟩, x⟩
  match k, hk with
  | 0, _ => simp [alpha3, d₁.no_fixed]
  | 1, _ => simp [alpha3, d₂.no_fixed]
  | 2, _ => simp [alpha3, d₃.no_fixed]

private lemma beta3a_invol (r : ℕ) (p : Fin 3 × (Fin r ⊕ Fin r)) :
    beta3a r (beta3a r p) = p := by
  rcases p with ⟨⟨k, hk⟩, x⟩
  match k, hk, x with
  | 0, _, Sum.inl _ => rfl
  | 0, _, Sum.inr _ => rfl
  | 1, _, Sum.inl _ => rfl
  | 1, _, Sum.inr _ => rfl
  | 2, _, _ => rfl

private lemma beta3b_invol (r : ℕ) (p : Fin 3 × (Fin r ⊕ Fin r)) :
    beta3b r (beta3b r p) = p := by
  rcases p with ⟨⟨k, hk⟩, x⟩
  match k, hk, x with
  | 0, _, _ => rfl
  | 1, _, Sum.inl _ => rfl
  | 1, _, Sum.inr _ => rfl
  | 2, _, Sum.inl _ => rfl
  | 2, _, Sum.inr _ => rfl

private lemma beta3_disj (r : ℕ) (p : Fin 3 × (Fin r ⊕ Fin r)) :
    beta3a r p ≠ p → beta3b r p = p := by
  rcases p with ⟨⟨k, hk⟩, x⟩
  match k, hk, x with
  | 0, _, Sum.inl _ => intro h; exact absurd rfl h
  | 0, _, Sum.inr _ => intro _; rfl
  | 1, _, Sum.inl _ => intro _; rfl
  | 1, _, Sum.inr _ => intro h; exact absurd rfl h
  | 2, _, _ => intro h; exact absurd rfl h

private lemma beta3_comm (r : ℕ) : beta3a r * beta3b r = beta3b r * beta3a r := by
  apply Equiv.ext
  rintro ⟨⟨k, hk⟩, x⟩
  match k, hk, x with
  | 0, _, Sum.inl _ => rfl
  | 0, _, Sum.inr _ => rfl
  | 1, _, Sum.inl _ => rfl
  | 1, _, Sum.inr _ => rfl
  | 2, _, Sum.inl _ => rfl
  | 2, _, Sum.inr _ => rfl

-- Helper: loopCount of disjoint sum where second summand is fixed by β equals loopCount on first
private lemma loopCount_add_fixed {H₁ H₂ : Type} [Fintype H₁] [Fintype H₂]
    (α₁ : Equiv.Perm H₁) (β₁ : Equiv.Perm H₁) (α₂ : Equiv.Perm H₂) :
    let α : Equiv.Perm (H₁ ⊕ H₂) := Equiv.Perm.sumCongr α₁ α₂
    let β : Equiv.Perm (H₁ ⊕ H₂) := Equiv.Perm.sumCongr β₁ (1 : Equiv.Perm H₂)
    loopCount α β = loopCount α₁ β₁ := by
  classical
  intro α β
  have hrel_inl : ∀ x y : H₁, invRel α β (Sum.inl x) (Sum.inl y) ↔ invRel α₁ β₁ x y := by
    intro x y
    constructor
    · intro h
      have hback : ∀ u v : H₁ ⊕ H₂, invRel α β u v →
          match u, v with
          | Sum.inl a, Sum.inl b => invRel α₁ β₁ a b
          | Sum.inl _, Sum.inr _ => False
          | Sum.inr _, Sum.inl _ => False
          | Sum.inr _, Sum.inr _ => True := by
        intro u v huv
        induction huv with
        | rel a b hab =>
          rcases hab with rfl | rfl
          · cases a with
            | inl a => exact invRel_alpha α₁ β₁ a
            | inr a => trivial
          · cases a with
            | inl a => exact invRel_beta α₁ β₁ a
            | inr a => trivial
        | refl a => cases a with | inl a => exact invRel_refl _ _ _ | inr _ => trivial
        | symm a b _ ih =>
          cases a <;> cases b <;> first | exact invRel_symm ih | exact ih | trivial
        | trans a b c _ _ ih1 ih2 =>
          cases a <;> cases b <;> cases c <;>
            first | exact invRel_trans ih1 ih2 | exact False.elim ih1 | exact False.elim ih2 | trivial
      exact hback (Sum.inl x) (Sum.inl y) h
    · intro h
      induction h with
      | rel a b hab =>
        rcases hab with rfl | rfl
        · exact invRel_alpha α β (Sum.inl a)
        · exact invRel_beta α β (Sum.inl a)
      | refl _ => exact invRel_refl _ _ _
      | symm _ _ _ ih => exact invRel_symm ih
      | trans _ _ _ _ _ ih1 ih2 => exact invRel_trans ih1 ih2
  have hno_cross : ∀ (x : H₁) (y : H₂), ¬ invRel α β (Sum.inl x) (Sum.inr y) := by
    intro x y h
    have hback : ∀ u v : H₁ ⊕ H₂, invRel α β u v → (u.isLeft ↔ v.isLeft) := by
      intro u v huv
      induction huv with
      | rel a b hab => rcases hab with rfl | rfl <;> cases a <;> rfl
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    have := (hback (Sum.inl x) (Sum.inr y) h).mp rfl
    exact Bool.noConfusion this
  unfold loopCount
  let f : {c : Quotient (invSetoid α₁ β₁) //
      ∀ x : H₁, Quotient.mk (invSetoid α₁ β₁) x = c → β₁ x ≠ x} →
      {c : Quotient (invSetoid α β) //
      ∀ u : H₁ ⊕ H₂, Quotient.mk (invSetoid α β) u = c → β u ≠ u} := fun c =>
    ⟨Quotient.lift (fun x : H₁ => Quotient.mk (invSetoid α β) (Sum.inl x))
      (fun _ _ h => Quotient.sound ((hrel_inl _ _).mpr h)) c.val, by
      intro u hu hfix
      rcases Quotient.exists_rep c.val with ⟨z, hz⟩
      have hu' : Quotient.mk (invSetoid α β) u = Quotient.mk (invSetoid α β) (Sum.inl z) := by
        rw [hu, ← hz]; rfl
      have hrel := invRel_symm ((quot_eq_iff_invRel _ _ _ _).mp hu')
      cases u with
      | inl x =>
        have hx1 := (hrel_inl z x).mp hrel
        have hfx : β₁ x = x := Sum.inl.inj hfix
        exact c.property x (by rw [← hz]; exact Quotient.sound (invRel_symm hx1)) hfx
      | inr y => exact hno_cross z y hrel⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro c₁ c₂ heq
      rcases Quotient.exists_rep c₁.val with ⟨z₁, hz₁⟩
      rcases Quotient.exists_rep c₂.val with ⟨z₂, hz₂⟩
      have hq : Quotient.mk (invSetoid α β) (Sum.inl z₁) =
          Quotient.mk (invSetoid α β) (Sum.inl z₂) := by
        have hval := congrArg Subtype.val heq
        dsimp only [f] at hval
        rw [← hz₁, ← hz₂] at hval; exact hval
      apply Subtype.ext; rw [← hz₁, ← hz₂]
      exact Quotient.sound ((hrel_inl z₁ z₂).mp ((quot_eq_iff_invRel _ _ _ _).mp hq))
    · intro c
      rcases Quotient.exists_rep c.val with ⟨u, hu⟩
      cases u with
      | inl z =>
        refine ⟨⟨Quotient.mk (invSetoid α₁ β₁) z, ?_⟩, ?_⟩
        · intro x hx hfx
          have hrel := (hrel_inl x z).mpr ((quot_eq_iff_invRel _ _ _ _).mp hx)
          exact c.property (Sum.inl x) (by rw [← hu]; exact Quotient.sound hrel)
            (by simp [β, hfx])
        · apply Subtype.ext; exact hu
      | inr y =>
        exfalso
        exact c.property (Sum.inr y) hu (by simp [β])
  exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm

private lemma composeDiag_assoc {r : ℕ} (d₁ d₂ d₃ : BrauerDiag r) :
    let p₁₂ := composeDiag d₁ d₂
    let p₂₃ := composeDiag d₂ d₃
    let lhs := composeDiag p₁₂.1 d₃
    let rhs := composeDiag d₁ p₂₃.1
    lhs.1 = rhs.1 ∧ p₁₂.2 + lhs.2 = p₂₃.2 + rhs.2 := by
  classical
  intro p₁₂ p₂₃ lhs rhs
  let α := alpha3 d₁ d₂ d₃
  let βa := beta3a r
  let βb := beta3b r
  have hα2 := alpha3_invol d₁ d₂ d₃
  have hαf := alpha3_nofix d₁ d₂ d₃
  have hβa2 := beta3a_invol r
  have hβb2 := beta3b_invol r
  have hdisj := beta3_disj r
  have hdisj_rev : ∀ p, βb p ≠ p → βa p = p := fun p hp => by
    by_contra h1; exact hp (hdisj p h1)
  have hstepA := contract_two_step α βa βb hα2 hαf hβa2 hβb2 hdisj
  have hstepB := contract_two_step α βb βa hα2 hαf hβb2 hβa2 hdisj_rev
  -- Identify (Fin 3 × (Fin r ⊕ Fin r), α, βa) with (Bool × (Fin r ⊕ Fin r)) ⊕ (Fin r ⊕ Fin r)
  let eA : (Bool × (Fin r ⊕ Fin r)) ⊕ (Fin r ⊕ Fin r) ≃ Fin 3 × (Fin r ⊕ Fin r) :=
    { toFun := fun s =>
        match s with
        | Sum.inl (false, x) => (⟨0, by omega⟩, x)
        | Sum.inl (true, x) => (⟨1, by omega⟩, x)
        | Sum.inr x => (⟨2, by omega⟩, x)
      invFun := fun p =>
        match p.1 with
        | ⟨0, _⟩ => Sum.inl (false, p.2)
        | ⟨1, _⟩ => Sum.inl (true, p.2)
        | ⟨2, _⟩ => Sum.inr p.2
      left_inv := fun s => by rcases s with ⟨_ | _, _⟩ | _ <;> rfl
      right_inv := fun p => by
        rcases p with ⟨⟨k, hk⟩, x⟩
        match k, hk with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl }
  have heA_α : eA.permCongr (Equiv.Perm.sumCongr (alpha2 d₁ d₂) d₃.toPerm) = α := by
    apply Equiv.ext; rintro ⟨⟨k, hk⟩, x⟩
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
  have heA_β : eA.permCongr (Equiv.Perm.sumCongr (beta2 r) (1 : Equiv.Perm (Fin r ⊕ Fin r))) = βa := by
    apply Equiv.ext; rintro ⟨⟨k, hk⟩, x⟩
    match k, hk, x with
    | 0, _, Sum.inl _ => rfl
    | 0, _, Sum.inr _ => rfl
    | 1, _, Sum.inl _ => rfl
    | 1, _, Sum.inr _ => rfl
    | 2, _, Sum.inl _ => rfl
    | 2, _, Sum.inr _ => rfl
  have hloopA1 : loopCount α βa = p₁₂.2 := by
    rw [← heA_α, ← heA_β, loopCount_congr, loopCount_add_fixed]
    rfl
  -- Identify Fix(βa) with Bool × (Fin r ⊕ Fin r) so (α₁, βb') = (alpha2 p₁₂.1 d₃, beta2 r)
  let eA2 : Bool × (Fin r ⊕ Fin r) ≃ {p : Fin 3 × (Fin r ⊕ Fin r) // βa p = p} :=
    { toFun := fun q =>
        match q with
        | (false, Sum.inl i) => ⟨(⟨0, by omega⟩, Sum.inl i), rfl⟩
        | (false, Sum.inr i) => ⟨(⟨1, by omega⟩, Sum.inr i), rfl⟩
        | (true, x) => ⟨(⟨2, by omega⟩, x), rfl⟩
      invFun := fun p =>
        match p.val with
        | (⟨0, _⟩, Sum.inl i) => (false, Sum.inl i)
        | (⟨1, _⟩, Sum.inr i) => (false, Sum.inr i)
        | (⟨2, _⟩, x) => (true, x)
        | (⟨0, _⟩, Sum.inr i) => (false, Sum.inr i)
        | (⟨1, _⟩, Sum.inl i) => (false, Sum.inl i)
      left_inv := fun q => by rcases q with ⟨_ | _, _ | _⟩ <;> rfl
      right_inv := fun p => by
        rcases p with ⟨⟨⟨k, hk⟩, x⟩, hp⟩
        match k, hk, x with
        | 0, _, Sum.inl _ => rfl
        | 0, _, Sum.inr _ =>
          exfalso; have h1 := congrArg (fun q => q.1.val) hp; exact Nat.noConfusion h1
        | 1, _, Sum.inl _ =>
          exfalso; have h1 := congrArg (fun q => q.1.val) hp; exact Nat.noConfusion h1
        | 1, _, Sum.inr _ => rfl
        | 2, _, Sum.inl _ => rfl
        | 2, _, Sum.inr _ => rfl }
  have heA2_α : eA2.permCongr (alpha2 p₁₂.1 d₃) = contractPerm α βa hα2 hαf hβa2 := by
    apply Equiv.ext; intro p
    have hq := eA2.apply_symm_apply p
    set q := eA2.symm p with hq_def
    have hp : p = eA2 q := hq.symm
    rw [hp]
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    symm
    rw [contractPerm_eq_iff]
    rcases q with ⟨b, x⟩
    cases b
    · -- false: corresponds to p₁₂.1 = composeDiag d₁ d₂
      have hne : eA2 (false, p₁₂.1.toPerm x) ≠ eA2 (false, x) :=
        fun h => p₁₂.1.no_fixed x (congrArg Prod.snd (eA2.injective h))
      refine ⟨hne, ?_⟩
      have hcp := (contractPerm_eq_iff (alpha2 d₁ d₂) (beta2 r)
        (alpha2_invol d₁ d₂) (alpha2_nofix d₁ d₂) (beta2_invol r)
        ((bdry2Equiv r).symm x) ((bdry2Equiv r).symm (p₁₂.1.toPerm x))).mp (by
          dsimp only [p₁₂, composeDiag, Equiv.permCongr_apply]
          rw [Equiv.symm_apply_apply])
      have hrel_sum : invRel (Equiv.Perm.sumCongr (alpha2 d₁ d₂) d₃.toPerm)
          (Equiv.Perm.sumCongr (beta2 r) 1)
          (Sum.inl ((bdry2Equiv r).symm x).val)
          (Sum.inl ((bdry2Equiv r).symm (p₁₂.1.toPerm x)).val) :=
        invRel_mono Sum.inl (fun u => invRel_alpha _ _ (Sum.inl u))
          (fun u => invRel_beta _ _ (Sum.inl u)) hcp.2
      have hmap := (invRel_map_iff eA _ _ _ _).mpr hrel_sum
      rw [heA_α, heA_β] at hmap
      have heq_src : eA (Sum.inl ((bdry2Equiv r).symm x).val) = (eA2 (false, x)).val := by
        cases x <;> rfl
      have heq_dst : eA (Sum.inl ((bdry2Equiv r).symm (p₁₂.1.toPerm x)).val) =
          (eA2 (false, p₁₂.1.toPerm x)).val := by
        cases p₁₂.1.toPerm x <;> rfl
      rw [heq_src, heq_dst] at hmap
      exact hmap
    · -- true: corresponds to d₃
      have hne : eA2 (true, d₃.toPerm x) ≠ eA2 (true, x) :=
        fun h => d₃.no_fixed x (congrArg Prod.snd (eA2.injective h))
      refine ⟨hne, ?_⟩
      exact invRel_alpha α βa (⟨2, by omega⟩, x)
  have heA2_β : ∀ q, (eA2.permCongr (beta2 r) q).val = βb q.val := by
    intro q
    have hq := eA2.apply_symm_apply q
    set z := eA2.symm q
    rw [← hq, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rcases z with ⟨_ | _, _ | _⟩ <;> rfl
  -- Symmetrically for B: (d₂, d₃) first, then d₁
  let eB : (Bool × (Fin r ⊕ Fin r)) ⊕ (Fin r ⊕ Fin r) ≃ Fin 3 × (Fin r ⊕ Fin r) :=
    { toFun := fun s =>
        match s with
        | Sum.inl (false, x) => (⟨1, by omega⟩, x)
        | Sum.inl (true, x) => (⟨2, by omega⟩, x)
        | Sum.inr x => (⟨0, by omega⟩, x)
      invFun := fun p =>
        match p.1 with
        | ⟨0, _⟩ => Sum.inr p.2
        | ⟨1, _⟩ => Sum.inl (false, p.2)
        | ⟨2, _⟩ => Sum.inl (true, p.2)
      left_inv := fun s => by rcases s with ⟨_ | _, _⟩ | _ <;> rfl
      right_inv := fun p => by
        rcases p with ⟨⟨k, hk⟩, x⟩
        match k, hk with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl }
  have heB_α : eB.permCongr (Equiv.Perm.sumCongr (alpha2 d₂ d₃) d₁.toPerm) = α := by
    apply Equiv.ext; rintro ⟨⟨k, hk⟩, x⟩
    match k, hk with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
  have heB_β : eB.permCongr (Equiv.Perm.sumCongr (beta2 r) (1 : Equiv.Perm (Fin r ⊕ Fin r))) = βb := by
    apply Equiv.ext; rintro ⟨⟨k, hk⟩, x⟩
    match k, hk, x with
    | 0, _, Sum.inl _ => rfl
    | 0, _, Sum.inr _ => rfl
    | 1, _, Sum.inl _ => rfl
    | 1, _, Sum.inr _ => rfl
    | 2, _, Sum.inl _ => rfl
    | 2, _, Sum.inr _ => rfl
  have hloopB1 : loopCount α βb = p₂₃.2 := by
    rw [← heB_α, ← heB_β, loopCount_congr, loopCount_add_fixed]
    rfl
  let eB2 : Bool × (Fin r ⊕ Fin r) ≃ {p : Fin 3 × (Fin r ⊕ Fin r) // βb p = p} :=
    { toFun := fun q =>
        match q with
        | (false, x) => ⟨(⟨0, by omega⟩, x), rfl⟩
        | (true, Sum.inl i) => ⟨(⟨1, by omega⟩, Sum.inl i), rfl⟩
        | (true, Sum.inr i) => ⟨(⟨2, by omega⟩, Sum.inr i), rfl⟩
      invFun := fun p =>
        match p.val with
        | (⟨0, _⟩, x) => (false, x)
        | (⟨1, _⟩, Sum.inl i) => (true, Sum.inl i)
        | (⟨2, _⟩, Sum.inr i) => (true, Sum.inr i)
        | (⟨1, _⟩, Sum.inr i) => (true, Sum.inr i)
        | (⟨2, _⟩, Sum.inl i) => (true, Sum.inl i)
      left_inv := fun q => by rcases q with ⟨_ | _, _ | _⟩ <;> rfl
      right_inv := fun p => by
        rcases p with ⟨⟨⟨k, hk⟩, x⟩, hp⟩
        match k, hk, x with
        | 0, _, Sum.inl _ => rfl
        | 0, _, Sum.inr _ => rfl
        | 1, _, Sum.inl _ => rfl
        | 1, _, Sum.inr _ =>
          exfalso; have h1 := congrArg (fun q => q.1.val) hp; change 2 = 1 at h1; omega
        | 2, _, Sum.inl _ =>
          exfalso; have h1 := congrArg (fun q => q.1.val) hp; change 1 = 2 at h1; omega
        | 2, _, Sum.inr _ => rfl }
  have heB2_α : eB2.permCongr (alpha2 d₁ p₂₃.1) = contractPerm α βb hα2 hαf hβb2 := by
    apply Equiv.ext; intro p
    have hq := eB2.apply_symm_apply p
    set q := eB2.symm p
    rw [← hq]
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    symm
    rw [contractPerm_eq_iff]
    rcases q with ⟨b, x⟩
    cases b
    · have hne : eB2 (false, d₁.toPerm x) ≠ eB2 (false, x) :=
        fun h => d₁.no_fixed x (congrArg Prod.snd (eB2.injective h))
      exact ⟨hne, invRel_alpha α βb (⟨0, by omega⟩, x)⟩
    · have hne : eB2 (true, p₂₃.1.toPerm x) ≠ eB2 (true, x) :=
        fun h => p₂₃.1.no_fixed x (congrArg Prod.snd (eB2.injective h))
      refine ⟨hne, ?_⟩
      have hcp := (contractPerm_eq_iff (alpha2 d₂ d₃) (beta2 r)
        (alpha2_invol d₂ d₃) (alpha2_nofix d₂ d₃) (beta2_invol r)
        ((bdry2Equiv r).symm x) ((bdry2Equiv r).symm (p₂₃.1.toPerm x))).mp (by
          dsimp only [p₂₃, composeDiag, Equiv.permCongr_apply]
          rw [Equiv.symm_apply_apply])
      have hrel_sum : invRel (Equiv.Perm.sumCongr (alpha2 d₂ d₃) d₁.toPerm)
          (Equiv.Perm.sumCongr (beta2 r) 1)
          (Sum.inl ((bdry2Equiv r).symm x).val)
          (Sum.inl ((bdry2Equiv r).symm (p₂₃.1.toPerm x)).val) :=
        invRel_mono Sum.inl (fun u => invRel_alpha _ _ (Sum.inl u))
          (fun u => invRel_beta _ _ (Sum.inl u)) hcp.2
      have hmap := (invRel_map_iff eB _ _ _ _).mpr hrel_sum
      rw [heB_α, heB_β] at hmap
      have heq_src : eB (Sum.inl ((bdry2Equiv r).symm x).val) = (eB2 (true, x)).val := by
        cases x <;> rfl
      have heq_dst : eB (Sum.inl ((bdry2Equiv r).symm (p₂₃.1.toPerm x)).val) =
          (eB2 (true, p₂₃.1.toPerm x)).val := by
        cases p₂₃.1.toPerm x <;> rfl
      rw [heq_src, heq_dst] at hmap
      exact hmap
  have heB2_β : ∀ q, (eB2.permCongr (beta2 r) q).val = βa q.val := by
    intro q
    have hq := eB2.apply_symm_apply q
    set z := eB2.symm q
    rw [← hq, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rcases z with ⟨_ | _, _ | _⟩ <;> rfl
  -- Extract the second-step restricted β permutations from hstepA and hstepB
  have hβb'_eq : eA2.permCongr (beta2 r) =
      { toFun := fun x => ⟨βb x.val, by
          have := congrArg (fun p : Equiv.Perm _ => p x.val) (beta3_comm r)
          simp only [Equiv.Perm.mul_apply] at this; rw [this, x.property]⟩
        invFun := fun x => ⟨βb x.val, by
          have := congrArg (fun p : Equiv.Perm _ => p x.val) (beta3_comm r)
          simp only [Equiv.Perm.mul_apply] at this; rw [this, x.property]⟩
        left_inv := fun x => Subtype.ext (hβb2 x.val)
        right_inv := fun x => Subtype.ext (hβb2 x.val) } := by
    apply Equiv.ext; intro q; exact Subtype.ext (heA2_β q)
  have hβa'_eq : eB2.permCongr (beta2 r) =
      { toFun := fun x => ⟨βa x.val, by
          have := congrArg (fun p : Equiv.Perm _ => p x.val) (beta3_comm r).symm
          simp only [Equiv.Perm.mul_apply] at this; rw [this, x.property]⟩
        invFun := fun x => ⟨βa x.val, by
          have := congrArg (fun p : Equiv.Perm _ => p x.val) (beta3_comm r).symm
          simp only [Equiv.Perm.mul_apply] at this; rw [this, x.property]⟩
        left_inv := fun x => Subtype.ext (hβa2 x.val)
        right_inv := fun x => Subtype.ext (hβa2 x.val) } := by
    apply Equiv.ext; intro q; exact Subtype.ext (heB2_β q)
  -- Loop count equality
  have hloopA2 : loopCount (contractPerm α βa hα2 hαf hβa2) (eA2.permCongr (beta2 r)) = lhs.2 := by
    rw [← heA2_α, loopCount_congr]; rfl
  have hloopB2 : loopCount (contractPerm α βb hα2 hαf hβb2) (eB2.permCongr (beta2 r)) = rhs.2 := by
    rw [← heB2_α, loopCount_congr]; rfl
  have hloops : p₁₂.2 + lhs.2 = p₂₃.2 + rhs.2 := by
    rw [← hloopA1, ← hloopA2, hβb'_eq, hstepA.2, ← hloopB1, ← hloopB2, hβa'_eq, hstepB.2,
      beta3_comm r]
  -- Diagram equality
  have hdiag : lhs.1 = rhs.1 := by
    apply brauerDiag_ext
    ext x
    have hrel_lhs : invRel α (βa * βb)
        (eA2 ((bdry2Equiv r).symm x).val).val
        (eA2 ((bdry2Equiv r).symm (lhs.1.toPerm x)).val).val := by
      have hcp := (contractPerm_eq_iff (alpha2 p₁₂.1 d₃) (beta2 r)
        (alpha2_invol _ _) (alpha2_nofix _ _) (beta2_invol r)
        ((bdry2Equiv r).symm x) ((bdry2Equiv r).symm (lhs.1.toPerm x))).mp (by
          dsimp only [lhs, composeDiag, Equiv.permCongr_apply]
          rw [Equiv.symm_apply_apply])
      have hrelA2 := (invRel_map_iff eA2 (alpha2 p₁₂.1 d₃) (beta2 r)
        ((bdry2Equiv r).symm x).val ((bdry2Equiv r).symm (lhs.1.toPerm x)).val).mpr hcp.2
      rw [heA2_α, hβb'_eq] at hrelA2
      -- Map invRel α₁ βb' to invRel α (βa * βb)
      have hstep : ∀ u v : {p : Fin 3 × (Fin r ⊕ Fin r) // βa p = p},
          invRel (contractPerm α βa hα2 hαf hβa2)
            { toFun := fun z => ⟨βb z.val, by
                have := congrArg (fun p : Equiv.Perm _ => p z.val) (beta3_comm r)
                simp only [Equiv.Perm.mul_apply] at this; rw [this, z.property]⟩
              invFun := fun z => ⟨βb z.val, by
                have := congrArg (fun p : Equiv.Perm _ => p z.val) (beta3_comm r)
                simp only [Equiv.Perm.mul_apply] at this; rw [this, z.property]⟩
              left_inv := fun z => Subtype.ext (hβb2 z.val)
              right_inv := fun z => Subtype.ext (hβb2 z.val) } u v →
          invRel α (βa * βb) u.val v.val := by
        intro u v huv
        induction huv with
        | rel a b hab =>
          rcases hab with rfl | rfl
          · exact invRel_mono id (fun c => invRel_alpha _ _ c)
              (fun c => by
                by_cases hca : βa c = c
                · rw [hca]; exact invRel_refl _ _ _
                · have heq : (βa * βb) c = βa c := by
                    rw [Equiv.Perm.mul_apply, hdisj c hca]
                  rw [← heq]; exact invRel_beta _ _ _)
              (contractPerm_spec α βa hα2 hαf hβa2 a).2
          · by_cases hcb : βb a.val = a.val
            · dsimp only [Equiv.coe_fn_mk]; rw [hcb]; exact invRel_refl _ _ _
            · have heq : (βa * βb) a.val = βb a.val := by
                simp only [Equiv.Perm.mul_apply]
                exact hdisj_rev (βb a.val) (by intro h; rw [hβb2] at h; exact hcb h.symm)
              dsimp only [Equiv.coe_fn_mk]; rw [← heq]; exact invRel_beta _ _ _
        | refl _ => exact invRel_refl _ _ _
        | symm _ _ _ ih => exact invRel_symm ih
        | trans _ _ _ _ _ ih1 ih2 => exact invRel_trans ih1 ih2
      exact hstep _ _ hrelA2
    have hrel_rhs : invRel α (βa * βb)
        (eB2 ((bdry2Equiv r).symm x).val).val
        (eB2 ((bdry2Equiv r).symm (rhs.1.toPerm x)).val).val := by
      have hcp := (contractPerm_eq_iff (alpha2 d₁ p₂₃.1) (beta2 r)
        (alpha2_invol _ _) (alpha2_nofix _ _) (beta2_invol r)
        ((bdry2Equiv r).symm x) ((bdry2Equiv r).symm (rhs.1.toPerm x))).mp (by
          dsimp only [rhs, composeDiag, Equiv.permCongr_apply]
          rw [Equiv.symm_apply_apply])
      have hrelB2 := (invRel_map_iff eB2 (alpha2 d₁ p₂₃.1) (beta2 r)
        ((bdry2Equiv r).symm x).val ((bdry2Equiv r).symm (rhs.1.toPerm x)).val).mpr hcp.2
      rw [heB2_α, hβa'_eq] at hrelB2
      rw [beta3_comm r]
      have hstep : ∀ u v : {p : Fin 3 × (Fin r ⊕ Fin r) // βb p = p},
          invRel (contractPerm α βb hα2 hαf hβb2)
            { toFun := fun z => ⟨βa z.val, by
                have := congrArg (fun p : Equiv.Perm _ => p z.val) (beta3_comm r).symm
                simp only [Equiv.Perm.mul_apply] at this; rw [this, z.property]⟩
              invFun := fun z => ⟨βa z.val, by
                have := congrArg (fun p : Equiv.Perm _ => p z.val) (beta3_comm r).symm
                simp only [Equiv.Perm.mul_apply] at this; rw [this, z.property]⟩
              left_inv := fun z => Subtype.ext (hβa2 z.val)
              right_inv := fun z => Subtype.ext (hβa2 z.val) } u v →
          invRel α (βb * βa) u.val v.val := by
        intro u v huv
        induction huv with
        | rel a b hab =>
          rcases hab with rfl | rfl
          · exact invRel_mono id (fun c => invRel_alpha _ _ c)
              (fun c => by
                by_cases hcb : βb c = c
                · rw [hcb]; exact invRel_refl _ _ _
                · have heq : (βb * βa) c = βb c := by simp [Equiv.Perm.mul_apply, hdisj_rev c hcb]
                  rw [← heq]; exact invRel_beta _ _ _)
              (contractPerm_spec α βb hα2 hαf hβb2 a).2
          · by_cases hca : βa a.val = a.val
            · dsimp only [Equiv.coe_fn_mk]; rw [hca]; exact invRel_refl _ _ _
            · have heq : (βb * βa) a.val = βa a.val := by
                simp only [Equiv.Perm.mul_apply]
                exact hdisj (βa a.val) (by intro h; rw [hβa2] at h; exact hca h.symm)
              dsimp only [Equiv.coe_fn_mk]; rw [← heq]; exact invRel_beta _ _ _
        | refl _ => exact invRel_refl _ _ _
        | symm _ _ _ ih => exact invRel_symm ih
        | trans _ _ _ _ _ ih1 ih2 => exact invRel_trans ih1 ih2
      exact hstep _ _ hrelB2
    have hpt_eq : ∀ y : Fin r ⊕ Fin r,
        (eA2 ((bdry2Equiv r).symm y).val).val = (eB2 ((bdry2Equiv r).symm y).val).val := by
      intro y; cases y <;> rfl
    have hpt_fix : ∀ y : Fin r ⊕ Fin r,
        (βa * βb) (eA2 ((bdry2Equiv r).symm y).val).val =
        (eA2 ((bdry2Equiv r).symm y).val).val := by
      intro y; cases y <;> rfl
    have hβab2 : ∀ z, (βa * βb) ((βa * βb) z) = z := by
      intro z
      have hsq : (βa * βb) * (βa * βb) = 1 := by
        calc (βa * βb) * (βa * βb) = βa * (βb * βa) * βb := by group
          _ = βa * (βa * βb) * βb := by rw [← beta3_comm r]
          _ = (βa * βa) * (βb * βb) := by group
          _ = 1 := by
            have h1 : βa * βa = 1 := Equiv.ext hβa2
            have h2 : βb * βb = 1 := Equiv.ext hβb2
            rw [h1, h2, mul_one]
      simpa [Equiv.Perm.mul_apply] using congrArg (fun p : Equiv.Perm _ => p z) hsq
    let bx : {z // (βa * βb) z = z} := ⟨(eA2 ((bdry2Equiv r).symm x).val).val, hpt_fix x⟩
    let bl : {z // (βa * βb) z = z} :=
      ⟨(eA2 ((bdry2Equiv r).symm (lhs.1.toPerm x)).val).val, hpt_fix (lhs.1.toPerm x)⟩
    let br : {z // (βa * βb) z = z} :=
      ⟨(eA2 ((bdry2Equiv r).symm (rhs.1.toPerm x)).val).val, hpt_fix (rhs.1.toPerm x)⟩
    have hpt_inj : ∀ y₁ y₂ : Fin r ⊕ Fin r,
        (eA2 ((bdry2Equiv r).symm y₁).val).val = (eA2 ((bdry2Equiv r).symm y₂).val).val → y₁ = y₂ := by
      intro y₁ y₂ h
      have h1 := (bdry2Equiv r).symm.injective (Subtype.ext (eA2.injective (Subtype.ext h)))
      exact h1
    have hbl : contractPerm α (βa * βb) hα2 hαf hβab2 bx = bl :=
      (contractPerm_eq_iff α (βa * βb) hα2 hαf hβab2 bx bl).mpr
        ⟨fun h => lhs.1.no_fixed x (hpt_inj _ _ (congrArg (fun z : {z // (βa * βb) z = z} => z.val) h)),
          hrel_lhs⟩
    have hbr : contractPerm α (βa * βb) hα2 hαf hβab2 bx = br :=
      (contractPerm_eq_iff α (βa * βb) hα2 hαf hβab2 bx br).mpr
        ⟨fun h => rhs.1.no_fixed x (hpt_inj _ _ (congrArg (fun z : {z // (βa * βb) z = z} => z.val) h)),
          by rw [← hpt_eq x, ← hpt_eq (rhs.1.toPerm x)] at hrel_rhs; exact hrel_rhs⟩
    exact hpt_inj _ _ (congrArg (fun z : {z // (βa * βb) z = z} => z.val) (hbl.symm.trans hbr))
  exact ⟨hdiag, hloops⟩

-- Brauer algebra B_r(δ) over any commutative ring K
structure BrauerAlgebra (K : Type) [CommRing K] (r : ℕ) (δ : K) where
  coeff : BrauerDiag r → K

private lemma brauerAlg_ext {K : Type} [CommRing K] {r : ℕ} {δ : K}
    {x y : BrauerAlgebra K r δ} (h : ∀ d, x.coeff d = y.coeff d) : x = y := by
  cases x; cases y; congr 1; funext d; exact h d

instance instAddCommGroupBA {K : Type} [CommRing K] {r : ℕ} {δ : K} :
    AddCommGroup (BrauerAlgebra K r δ) where
  add x y := ⟨fun d => x.coeff d + y.coeff d⟩
  zero := ⟨fun _ => 0⟩
  neg x := ⟨fun d => -x.coeff d⟩
  sub x y := ⟨fun d => x.coeff d - y.coeff d⟩
  nsmul m x := ⟨fun d => (m : K) * x.coeff d⟩
  zsmul m x := ⟨fun d => (m : K) * x.coeff d⟩
  add_assoc x y z := brauerAlg_ext (fun d => add_assoc _ _ _)
  zero_add x := brauerAlg_ext (fun d => zero_add _)
  add_zero x := brauerAlg_ext (fun d => add_zero _)
  nsmul_zero x := brauerAlg_ext (fun d => by change ((0 : ℕ) : K) * x.coeff d = 0; simp)
  nsmul_succ m x := brauerAlg_ext (fun d => by
    change ((m.succ : ℕ) : K) * x.coeff d = (m : K) * x.coeff d + x.coeff d
    push_cast; ring)
  zsmul_zero' x := brauerAlg_ext (fun d => by change ((0 : ℤ) : K) * x.coeff d = 0; simp)
  zsmul_succ' m x := brauerAlg_ext (fun d => by
    change ((Int.ofNat m.succ : ℤ) : K) * x.coeff d =
      (Int.ofNat m : ℤ) * x.coeff d + x.coeff d
    simp only [Int.ofNat_eq_natCast]; push_cast; ring)
  zsmul_neg' m x := brauerAlg_ext (fun d => by
    change ((Int.negSucc m : ℤ) : K) * x.coeff d =
      -(((Int.ofNat m.succ : ℤ) : K) * x.coeff d)
    simp only [Int.ofNat_eq_natCast, Int.cast_negSucc]; push_cast; ring)
  neg_add_cancel x := brauerAlg_ext (fun d => neg_add_cancel _)
  add_comm x y := brauerAlg_ext (fun d => add_comm _ _)
  sub_eq_add_neg x y := brauerAlg_ext (fun d => sub_eq_add_neg _ _)

instance instModuleBA {K : Type} [CommRing K] {r : ℕ} {δ : K} :
    Module K (BrauerAlgebra K r δ) where
  smul c x := ⟨fun d => c * x.coeff d⟩
  one_smul x := brauerAlg_ext (fun d => one_mul _)
  mul_smul c₁ c₂ x := brauerAlg_ext (fun d => mul_assoc _ _ _)
  smul_zero c := brauerAlg_ext (fun d => mul_zero _)
  smul_add c x y := brauerAlg_ext (fun d => mul_add _ _ _)
  add_smul c₁ c₂ x := brauerAlg_ext (fun d => add_mul _ _ _)
  zero_smul x := brauerAlg_ext (fun d => zero_mul _)

noncomputable instance instRingBA {K : Type} [CommRing K] {r : ℕ} {δ : K} :
    Ring (BrauerAlgebra K r δ) := by
  classical
  exact
    { mul := fun x y => ⟨fun d =>
        ∑ d₁ : BrauerDiag r, ∑ d₂ : BrauerDiag r,
          if (composeDiag d₁ d₂).1 = d then δ ^ (composeDiag d₁ d₂).2 * x.coeff d₁ * y.coeff d₂ else 0⟩
      one := ⟨fun d => if d = idDiag r then 1 else 0⟩
      left_distrib := fun x y z => by
        apply brauerAlg_ext; intro d
        change ∑ d₁, ∑ d₂, (if (composeDiag d₁ d₂).1 = d then
            δ ^ (composeDiag d₁ d₂).2 * x.coeff d₁ * (y.coeff d₂ + z.coeff d₂) else 0) =
          (∑ d₁, ∑ d₂, if (composeDiag d₁ d₂).1 = d then
            δ ^ (composeDiag d₁ d₂).2 * x.coeff d₁ * y.coeff d₂ else 0) +
          (∑ d₁, ∑ d₂, if (composeDiag d₁ d₂).1 = d then
            δ ^ (composeDiag d₁ d₂).2 * x.coeff d₁ * z.coeff d₂ else 0)
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun d₁ _ => Finset.sum_congr rfl (fun d₂ _ => ?_))
        split_ifs <;> ring
      right_distrib := fun x y z => by
        apply brauerAlg_ext; intro d
        change ∑ d₁, ∑ d₂, (if (composeDiag d₁ d₂).1 = d then
            δ ^ (composeDiag d₁ d₂).2 * (x.coeff d₁ + y.coeff d₁) * z.coeff d₂ else 0) =
          (∑ d₁, ∑ d₂, if (composeDiag d₁ d₂).1 = d then
            δ ^ (composeDiag d₁ d₂).2 * x.coeff d₁ * z.coeff d₂ else 0) +
          (∑ d₁, ∑ d₂, if (composeDiag d₁ d₂).1 = d then
            δ ^ (composeDiag d₁ d₂).2 * y.coeff d₁ * z.coeff d₂ else 0)
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun d₁ _ => Finset.sum_congr rfl (fun d₂ _ => ?_))
        split_ifs <;> ring
      zero_mul := fun x => by
        apply brauerAlg_ext; intro d
        change ∑ d₁, ∑ d₂, (if (composeDiag d₁ d₂).1 = d then
            δ ^ (composeDiag d₁ d₂).2 * 0 * x.coeff d₂ else 0) = 0
        simp
      mul_zero := fun x => by
        apply brauerAlg_ext; intro d
        change ∑ d₁, ∑ d₂, (if (composeDiag d₁ d₂).1 = d then
            δ ^ (composeDiag d₁ d₂).2 * x.coeff d₁ * 0 else 0) = 0
        simp
      one_mul := fun x => by
        apply brauerAlg_ext; intro d
        change ∑ d₁, ∑ d₂, (if (composeDiag d₁ d₂).1 = d then
            δ ^ (composeDiag d₁ d₂).2 * (if d₁ = idDiag r then 1 else 0) * x.coeff d₂ else 0) =
          x.coeff d
        rw [Finset.sum_eq_single (idDiag r)]
        · rw [Finset.sum_eq_single d]
          · simp [composeDiag_id_left]
          · intro d₂ _ hne; simp [composeDiag_id_left, hne]
          · intro hd; exact absurd (Finset.mem_univ d) hd
        · intro d₁ _ hne; simp [hne]
        · intro h1; exact absurd (Finset.mem_univ (idDiag r)) h1
      mul_one := fun x => by
        apply brauerAlg_ext; intro d
        change ∑ d₁, ∑ d₂, (if (composeDiag d₁ d₂).1 = d then
            δ ^ (composeDiag d₁ d₂).2 * x.coeff d₁ * (if d₂ = idDiag r then 1 else 0) else 0) =
          x.coeff d
        rw [Finset.sum_eq_single d]
        · rw [Finset.sum_eq_single (idDiag r)]
          · simp [composeDiag_id_right]
          · intro d₂ _ hne; simp [hne]
          · intro h1; exact absurd (Finset.mem_univ (idDiag r)) h1
        · intro d₁ _ hne
          rw [Finset.sum_eq_single (idDiag r)]
          · simp [composeDiag_id_right, hne]
          · intro d₂ _ hne2; simp [hne2]
          · intro h1; exact absurd (Finset.mem_univ (idDiag r)) h1
        · intro hd; exact absurd (Finset.mem_univ d) hd
      mul_assoc := fun x y z => by
        apply brauerAlg_ext; intro d
        change ∑ u, ∑ d₃, (if (composeDiag u d₃).1 = d then
            δ ^ (composeDiag u d₃).2 *
              (∑ d₁, ∑ d₂, if (composeDiag d₁ d₂).1 = u then
                δ ^ (composeDiag d₁ d₂).2 * x.coeff d₁ * y.coeff d₂ else 0) * z.coeff d₃ else 0) =
          ∑ d₁, ∑ v, (if (composeDiag d₁ v).1 = d then
            δ ^ (composeDiag d₁ v).2 * x.coeff d₁ *
              (∑ d₂, ∑ d₃, if (composeDiag d₂ d₃).1 = v then
                δ ^ (composeDiag d₂ d₃).2 * y.coeff d₂ * z.coeff d₃ else 0) else 0)
        -- Expand both sides as triple sums over (d₁, d₂, d₃)
        have hlhs : ∀ (f : BrauerDiag r → BrauerDiag r → BrauerDiag r → K),
            (∑ u, ∑ d₃, if (composeDiag u d₃).1 = d then
              ∑ d₁, ∑ d₂, if (composeDiag d₁ d₂).1 = u then f d₁ d₂ d₃ else 0 else 0) =
            ∑ d₁, ∑ d₂, ∑ d₃,
              if (composeDiag (composeDiag d₁ d₂).1 d₃).1 = d then f d₁ d₂ d₃ else 0 := by
          intro f
          calc ∑ u, ∑ d₃, (if (composeDiag u d₃).1 = d then
                ∑ d₁, ∑ d₂, if (composeDiag d₁ d₂).1 = u then f d₁ d₂ d₃ else 0 else 0)
              = ∑ u, ∑ d₃, ∑ d₁, ∑ d₂,
                  if (composeDiag u d₃).1 = d ∧ (composeDiag d₁ d₂).1 = u then f d₁ d₂ d₃ else 0 := by
                refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun d₃ _ => ?_))
                by_cases h : (composeDiag u d₃).1 = d <;> simp [h]
            _ = ∑ d₃, ∑ u, ∑ d₁, ∑ d₂,
                  if (composeDiag u d₃).1 = d ∧ (composeDiag d₁ d₂).1 = u then f d₁ d₂ d₃ else 0 := by
                rw [Finset.sum_comm]
            _ = ∑ d₃, ∑ d₁, ∑ u, ∑ d₂,
                  if (composeDiag u d₃).1 = d ∧ (composeDiag d₁ d₂).1 = u then f d₁ d₂ d₃ else 0 := by
                refine Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
            _ = ∑ d₁, ∑ d₃, ∑ d₂, ∑ u,
                  if (composeDiag u d₃).1 = d ∧ (composeDiag d₁ d₂).1 = u then f d₁ d₂ d₃ else 0 := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
            _ = ∑ d₁, ∑ d₂, ∑ d₃, ∑ u,
                  if (composeDiag u d₃).1 = d ∧ (composeDiag d₁ d₂).1 = u then f d₁ d₂ d₃ else 0 := by
                refine Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
            _ = ∑ d₁, ∑ d₂, ∑ d₃,
                  if (composeDiag (composeDiag d₁ d₂).1 d₃).1 = d then f d₁ d₂ d₃ else 0 := by
                refine Finset.sum_congr rfl (fun d₁ _ => Finset.sum_congr rfl (fun d₂ _ =>
                  Finset.sum_congr rfl (fun d₃ _ => ?_)))
                rw [Finset.sum_eq_single (composeDiag d₁ d₂).1]
                · simp
                · intro u _ hu; simp [hu.symm]
                · intro hu; exact absurd (Finset.mem_univ _) hu
        have hrhs : ∀ (g : BrauerDiag r → BrauerDiag r → BrauerDiag r → K),
            (∑ d₁, ∑ v, if (composeDiag d₁ v).1 = d then
              ∑ d₂, ∑ d₃, if (composeDiag d₂ d₃).1 = v then g d₁ d₂ d₃ else 0 else 0) =
            ∑ d₁, ∑ d₂, ∑ d₃,
              if (composeDiag d₁ (composeDiag d₂ d₃).1).1 = d then g d₁ d₂ d₃ else 0 := by
          intro g
          calc ∑ d₁, ∑ v, (if (composeDiag d₁ v).1 = d then
                ∑ d₂, ∑ d₃, if (composeDiag d₂ d₃).1 = v then g d₁ d₂ d₃ else 0 else 0)
              = ∑ d₁, ∑ v, ∑ d₂, ∑ d₃,
                  if (composeDiag d₁ v).1 = d ∧ (composeDiag d₂ d₃).1 = v then g d₁ d₂ d₃ else 0 := by
                refine Finset.sum_congr rfl (fun d₁ _ => Finset.sum_congr rfl (fun v _ => ?_))
                by_cases h : (composeDiag d₁ v).1 = d <;> simp [h]
            _ = ∑ d₁, ∑ d₂, ∑ d₃, ∑ v,
                  if (composeDiag d₁ v).1 = d ∧ (composeDiag d₂ d₃).1 = v then g d₁ d₂ d₃ else 0 := by
                refine Finset.sum_congr rfl (fun d₁ _ => ?_)
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun d₂ _ => ?_)
                rw [Finset.sum_comm]
            _ = ∑ d₁, ∑ d₂, ∑ d₃,
                  if (composeDiag d₁ (composeDiag d₂ d₃).1).1 = d then g d₁ d₂ d₃ else 0 := by
                refine Finset.sum_congr rfl (fun d₁ _ => Finset.sum_congr rfl (fun d₂ _ =>
                  Finset.sum_congr rfl (fun d₃ _ => ?_)))
                rw [Finset.sum_eq_single (composeDiag d₂ d₃).1]
                · simp
                · intro v _ hv; simp [hv.symm]
                · intro hv; exact absurd (Finset.mem_univ _) hv
        have hL_eq : (∑ u, ∑ d₃, if (composeDiag u d₃).1 = d then
              δ ^ (composeDiag u d₃).2 *
                (∑ d₁, ∑ d₂, if (composeDiag d₁ d₂).1 = u then
                  δ ^ (composeDiag d₁ d₂).2 * x.coeff d₁ * y.coeff d₂ else 0) * z.coeff d₃ else 0) =
            ∑ d₁, ∑ d₂, ∑ d₃, if (composeDiag (composeDiag d₁ d₂).1 d₃).1 = d then
              δ ^ ((composeDiag d₁ d₂).2 + (composeDiag (composeDiag d₁ d₂).1 d₃).2) *
                x.coeff d₁ * y.coeff d₂ * z.coeff d₃ else 0 := by
          rw [← hlhs]
          refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun d₃ _ => ?_))
          by_cases h : (composeDiag u d₃).1 = d
          · simp only [h, ite_true, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun d₁ _ => Finset.sum_congr rfl (fun d₂ _ => ?_))
            by_cases h2 : (composeDiag d₁ d₂).1 = u
            · simp only [h2, ite_true, pow_add]; ring
            · simp [h2]
          · simp [h]
        have hR_eq : (∑ d₁, ∑ v, if (composeDiag d₁ v).1 = d then
              δ ^ (composeDiag d₁ v).2 * x.coeff d₁ *
                (∑ d₂, ∑ d₃, if (composeDiag d₂ d₃).1 = v then
                  δ ^ (composeDiag d₂ d₃).2 * y.coeff d₂ * z.coeff d₃ else 0) else 0) =
            ∑ d₁, ∑ d₂, ∑ d₃, if (composeDiag d₁ (composeDiag d₂ d₃).1).1 = d then
              δ ^ ((composeDiag d₂ d₃).2 + (composeDiag d₁ (composeDiag d₂ d₃).1).2) *
                x.coeff d₁ * y.coeff d₂ * z.coeff d₃ else 0 := by
          rw [← hrhs]
          refine Finset.sum_congr rfl (fun d₁ _ => Finset.sum_congr rfl (fun v _ => ?_))
          by_cases h : (composeDiag d₁ v).1 = d
          · simp only [h, ite_true, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun d₂ _ => Finset.sum_congr rfl (fun d₃ _ => ?_))
            by_cases h2 : (composeDiag d₂ d₃).1 = v
            · simp only [h2, ite_true, pow_add]; ring
            · simp [h2]
          · simp [h]
        rw [hL_eq, hR_eq]
        refine Finset.sum_congr rfl (fun d₁ _ => Finset.sum_congr rfl (fun d₂ _ =>
          Finset.sum_congr rfl (fun d₃ _ => ?_)))
        obtain ⟨hd_eq, hl_eq⟩ := composeDiag_assoc d₁ d₂ d₃
        rw [hd_eq, hl_eq] }

/-- Lemma 7.1 (as printed: over ℤ) -/
def claim_3 : Prop :=
  ∀ (n r : ℕ), 0 < n → 0 < r →
    (IsSemisimpleRing (BrauerAlgebra ℤ r (n : ℤ)) ↔ r ≤ n + 1) ∧
    (IsSemisimpleRing (BrauerAlgebra ℤ r (-2 * (n : ℤ))) ↔ r ≤ n + 1)

-- ============================================================================
-- Proof of claim_1 (Lemma 3.1)
-- ============================================================================

theorem prove_claim_1 : claim_1 := by
  intro K V _ _ _ m b bbar B ε hε hB_sym hB_dual
  haveI : FiniteDimensional K V := Module.Finite.of_basis b
  -- Expansion of any vector v in basis b
  have hexp_b : ∀ v : V, v = ∑ i : Fin m, B (bbar i) v • b i := fun v => by
    conv_lhs => rw [← b.sum_repr v]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 1
    have hv := b.sum_repr v
    calc b.repr v i
        = ∑ j : Fin m, b.repr v j * (if i = j then (1 : K) else 0) := by simp
      _ = ∑ j : Fin m, b.repr v j * B (bbar i) (b j) := by
          refine Finset.sum_congr rfl (fun j _ => by rw [hB_dual])
      _ = B (bbar i) (∑ j : Fin m, b.repr v j • b j) := by
          simp only [map_sum, map_smul, smul_eq_mul]
      _ = B (bbar i) v := by rw [hv]
  -- bbar is also a basis of V
  have hbbar_linind : LinearIndependent K bbar := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h0 : B (∑ i : Fin m, c i • bbar i) (b j) = 0 := by rw [hc, map_zero, LinearMap.zero_apply]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, hB_dual] at h0
    simpa using h0
  have hspan : ⊤ ≤ Submodule.span K (Set.range bbar) := by
    rw [top_le_iff]
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hbbar_linind, Module.finrank_eq_card_basis b]
  let bb : Module.Basis (Fin m) K V := Module.Basis.mk hbbar_linind hspan
  have hbb_apply : ∀ i : Fin m, bb i = bbar i := fun i => by
    simp [bb]
  have hexp_bbar : ∀ v : V, v = ∑ i : Fin m, B v (b i) • bbar i := fun v => by
    conv_lhs => rw [← bb.sum_repr v]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hbb_apply]
    congr 1
    have hv := bb.sum_repr v
    calc bb.repr v i
        = ∑ j : Fin m, bb.repr v j * (if j = i then (1 : K) else 0) := by simp
      _ = ∑ j : Fin m, bb.repr v j * B (bb j) (b i) := by
          refine Finset.sum_congr rfl (fun j _ => by rw [hbb_apply, hB_dual])
      _ = B (∑ j : Fin m, bb.repr v j • bb j) (b i) := by
          simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
            smul_eq_mul]
      _ = B v (b i) := by rw [hv]
  -- (1a) c_0 is G-invariant
  have hc0_inv : ∀ g : V ≃ₗ[K] V, (∀ v w : V, B (g v) (g w) = B v w) →
      TensorProduct.map g.toLinearMap g.toLinearMap (c0Elem b bbar) = c0Elem b bbar := by
    intro g hg
    unfold c0Elem
    rw [map_sum]
    have hterm : ∀ i : Fin m,
        TensorProduct.map g.toLinearMap g.toLinearMap ((b i) ⊗ₜ[K] (bbar i)) =
        ∑ j : Fin m, (b j) ⊗ₜ[K] (B (bbar j) (g (b i)) • g (bbar i)) := by
      intro i
      rw [TensorProduct.map_tmul]
      simp only [LinearEquiv.coe_coe]
      conv_lhs => rw [hexp_b (g (b i))]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [TensorProduct.smul_tmul]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← TensorProduct.tmul_sum]
    congr 1
    have hsum : ∑ i : Fin m, B (bbar j) (g (b i)) • g (bbar i) = bbar j := by
      have h1 : ∀ i : Fin m, B (bbar j) (g (b i)) = B (g.symm (bbar j)) (b i) := fun i => by
        have := hg (g.symm (bbar j)) (b i)
        rw [g.apply_symm_apply] at this
        exact this
      simp_rw [h1]
      calc ∑ i : Fin m, B (g.symm (bbar j)) (b i) • g (bbar i)
          = g (∑ i : Fin m, B (g.symm (bbar j)) (b i) • bbar i) := by
              simp only [map_sum, map_smul]
        _ = g (g.symm (bbar j)) := by rw [← hexp_bbar (g.symm (bbar j))]
        _ = bbar j := g.apply_symm_apply _
    exact hsum
  -- (1b) P(c_0) = ε • c_0
  have hPc0 : swapMap K V (c0Elem b bbar) = ε • c0Elem b bbar := by
    unfold swapMap c0Elem
    rw [map_sum]
    have hterm : ∀ i : Fin m,
        (TensorProduct.comm K V V).toLinearMap ((b i) ⊗ₜ[K] (bbar i)) =
        ∑ j : Fin m, (b j) ⊗ₜ[K] (B (bbar j) (bbar i) • b i) := by
      intro i
      simp only [LinearEquiv.coe_coe, TensorProduct.comm_tmul]
      conv_lhs => rw [hexp_b (bbar i)]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [TensorProduct.smul_tmul]
    simp_rw [hterm]
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← TensorProduct.tmul_sum, ← TensorProduct.tmul_smul]
    congr 1
    have h1 : ∀ i : Fin m, B (bbar j) (bbar i) = ε * B (bbar i) (bbar j) :=
      fun i => hB_sym (bbar j) (bbar i)
    simp_rw [h1, mul_smul, ← Finset.smul_sum, ← hexp_b (bbar j)]
  refine ⟨⟨hc0_inv, hPc0⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- G-equivariance of P, checkC, hatC
    intro g hg
    refine ⟨?_, ?_, ?_⟩
    · apply TensorProduct.ext'; intro v w
      simp [swapMap]
    · apply LinearMap.ext_ring
      simp [checkC, hc0_inv g hg]
    · apply TensorProduct.ext'; intro v w
      simp [hatC, hg]
  · -- P^2 = id
    apply TensorProduct.ext'; intro v w
    simp [swapMap]
  · -- Braid relation
    apply TensorProduct.ext'; intro uv w
    induction uv using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [swapLeft, swapRight, swapMap]
    | add x y hx hy => simp [TensorProduct.add_tmul, map_add, hx, hy]
  · -- P ∘ checkC = ε • checkC
    apply LinearMap.ext_ring
    simp [checkC, hPc0]
  · -- hatC ∘ P = ε • hatC
    apply TensorProduct.ext'; intro v w
    simp [hatC, swapMap, hB_sym w v]
  · -- hatC ∘ checkC = (ε * m) • id
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      checkC, LinearMap.toSpanSingleton_apply, one_smul, c0Elem, map_sum, hatC,
      TensorProduct.lift.tmul, smul_eq_mul, mul_one]
    have hterm : ∀ i : Fin m, B (b i) (bbar i) = ε := fun i => by
      rw [hB_sym (b i) (bbar i), hB_dual i i, if_pos rfl, mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · -- (hatC ⊗ id) ∘ (id ⊗ checkC) = id
    ext v
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hatCLeft, checkCRight,
      LinearEquiv.coe_coe, TensorProduct.rid_symm_apply, TensorProduct.map_tmul,
      checkC, LinearMap.toSpanSingleton_apply, one_smul, c0Elem, TensorProduct.tmul_sum,
      map_sum, TensorProduct.assoc_symm_tmul, hatC, TensorProduct.lift.tmul,
      TensorProduct.lid_tmul]
    exact (hexp_bbar v).symm
  · -- (id ⊗ hatC) ∘ (checkC ⊗ id) = id
    ext v
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hatCRight, checkCLeft,
      LinearEquiv.coe_coe, TensorProduct.lid_symm_apply, TensorProduct.map_tmul,
      checkC, LinearMap.toSpanSingleton_apply, one_smul, c0Elem, TensorProduct.sum_tmul,
      map_sum, TensorProduct.assoc_tmul, hatC, TensorProduct.lift.tmul,
      TensorProduct.rid_tmul]
    exact (hexp_b v).symm
  · -- (hatC ⊗ id) ∘ (id ⊗ P) = (id ⊗ hatC) ∘ (P ⊗ id)
    apply TensorProduct.ext'; intro uv w
    induction uv using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [hatCLeft, hatCRight, swapLeft, swapRight, swapMap, hatC]
    | add x y hx hy => simp [TensorProduct.add_tmul, map_add, hx, hy]
  · -- (P ⊗ id) ∘ (id ⊗ checkC) = (id ⊗ P) ∘ (checkC ⊗ id)
    ext v
    simp only [LinearMap.comp_apply, swapLeft, swapRight, checkCLeft, checkCRight,
      LinearEquiv.coe_coe, TensorProduct.rid_symm_apply, TensorProduct.lid_symm_apply,
      TensorProduct.map_tmul, LinearMap.id_apply, checkC, LinearMap.toSpanSingleton_apply,
      one_smul, c0Elem, TensorProduct.tmul_sum, TensorProduct.sum_tmul, map_sum,
      TensorProduct.assoc_symm_tmul, TensorProduct.assoc_tmul, swapMap, TensorProduct.comm_tmul]

-- ============================================================================
-- Proof of claim_2 (Lemma 4.4)
-- ============================================================================

private lemma alt_sum_multilinear_eq_zero {K V : Type} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {n : ℕ}
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin n => V) K)
    (S : Finset (Fin n)) (hS : Module.finrank K V < S.card) (v : Fin n → V) :
    ∑ π ∈ symSubgroup S, (Equiv.Perm.sign π : ℤ) • f (v ∘ π) = 0 := by
  classical
  -- The vectors {v s | s ∈ S} are linearly dependent because |S| > dim V
  have hnot_li : ¬ LinearIndependent K (fun s : S => v s.val) := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_coe] at hle
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot_li
  obtain ⟨c, hc_sum, ⟨s₀, hs₀⟩⟩ := hnot_li
  -- Express v s₀ as a linear combination of {v s | s ∈ S, s ≠ s₀}
  have hvs0 : v s₀.val =
      ∑ s ∈ Finset.univ.erase s₀, (-(c s₀)⁻¹ * c s) • v s.val := by
    have h1 : c s₀ • v s₀.val + ∑ s ∈ Finset.univ.erase s₀, c s • v s.val = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun s : S => c s • v s.val) (Finset.mem_univ s₀)]
      exact hc_sum
    have h2 : c s₀ • v s₀.val = -(∑ s ∈ Finset.univ.erase s₀, c s • v s.val) :=
      eq_neg_of_add_eq_zero_left h1
    have h3 := congrArg ((c s₀)⁻¹ • ·) h2
    rw [inv_smul_smul₀ hs₀, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at h3
    rw [h3]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [smul_smul, neg_mul, neg_smul]
  -- Define alternating sum functional g(w) = ∑_{π ∈ Sym(S)} sign(π) f(w ∘ π)
  let g : (Fin n → V) → K := fun w =>
    ∑ π ∈ symSubgroup S, (Equiv.Perm.sign π : ℤ) • f (w ∘ π)
  -- For any s ≠ s₀ in S, g vanishes on Function.update v s₀.val (v s.val)
  have hg_dup : ∀ s : S, s ≠ s₀ → g (Function.update v s₀.val (v s.val)) = 0 := by
    intro s hs_ne
    let w : Fin n → V := Function.update v s₀.val (v s.val)
    let τ : Equiv.Perm (Fin n) := Equiv.swap s₀.val s.val
    have hτ_mem : τ ∈ symSubgroup S := by
      simp only [symSubgroup, Finset.mem_filter, Finset.mem_univ, true_and]
      intro x hx
      have h1 : x ≠ s₀.val := fun h => hx (h ▸ s₀.property)
      have h2 : x ≠ s.val := fun h => hx (h ▸ s.property)
      exact Equiv.swap_apply_of_ne_of_ne h1 h2
    have hτ_sign : Equiv.Perm.sign τ = -1 :=
      Equiv.Perm.sign_swap (fun h => hs_ne (Subtype.ext h.symm))
    have hw_τ : w ∘ τ = w := by
      funext x
      dsimp only [Function.comp_apply, τ, w]
      by_cases h1 : x = s₀.val
      · subst h1
        rw [Equiv.swap_apply_left, Function.update_self,
          Function.update_of_ne (fun h => hs_ne (Subtype.ext h))]
      · by_cases h2 : x = s.val
        · subst h2
          rw [Equiv.swap_apply_right, Function.update_self,
            Function.update_of_ne (fun h => hs_ne (Subtype.ext h))]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hsym_mul : ∀ π : Equiv.Perm (Fin n), π ∈ symSubgroup S ↔ τ * π ∈ symSubgroup S := by
      intro π
      simp only [symSubgroup, Finset.mem_filter, Finset.mem_univ, true_and]
      have hτ_fix : ∀ x, x ∉ S → τ x = x := by
        intro x hx
        exact (Finset.mem_filter.mp hτ_mem).2 x hx
      constructor
      · intro hπ x hx
        simp only [Equiv.Perm.mul_apply, hπ x hx, hτ_fix x hx]
      · intro hτπ x hx
        have h1 := hτπ x hx
        simp only [Equiv.Perm.mul_apply] at h1
        have h2 := congrArg τ h1
        simp only [τ, Equiv.swap_apply_self] at h2
        rw [hτ_fix x hx] at h2
        exact h2
    have hgw_neg : g w = -g w := by
      change ∑ π ∈ symSubgroup S, (Equiv.Perm.sign π : ℤ) • f (w ∘ π) =
        -(∑ π ∈ symSubgroup S, (Equiv.Perm.sign π : ℤ) • f (w ∘ π))
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun π _ => τ * π) (fun π hπ => (hsym_mul π).mp hπ)
        (fun π₁ _ π₂ _ h => mul_left_cancel h)
        (fun σ hσ => ⟨τ * σ, (hsym_mul (τ * σ)).mpr (by
          have hτ2 : τ * τ = 1 := Equiv.swap_mul_self _ _
          rw [← mul_assoc, hτ2, one_mul]; exact hσ), by
          have hτ2 : τ * τ = 1 := Equiv.swap_mul_self _ _
          rw [← mul_assoc, hτ2, one_mul]⟩) ?_
      intro π _
      have hcomp : w ∘ (τ * π) = w ∘ π := by
        funext x
        have := congrFun hw_τ (π x)
        simpa [Function.comp_apply, Equiv.Perm.mul_apply] using this
      rw [hcomp, map_mul, hτ_sign]
      simp only [Units.val_mul, Units.val_neg, neg_one_mul, neg_smul, neg_neg]
    have h2 : (2 : K) * g w = 0 := by
      calc (2 : K) * g w = g w + g w := by ring
        _ = -g w + g w := by nth_rw 1 [hgw_neg]
        _ = 0 := neg_add_cancel _
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  -- Expand v = Function.update v s₀.val (∑ s ≠ s₀, d s • v s.val)
  have hv_upd : v = Function.update v s₀.val
      (∑ s ∈ Finset.univ.erase s₀, (-(c s₀)⁻¹ * c s) • v s.val) := by
    rw [← hvs0, Function.update_eq_self]
  -- Linearity of f(Function.update v s₀.val x ∘ π) in x
  have hf_upd_sum : ∀ (π : Equiv.Perm (Fin n)) (t : Finset S) (u : S → V),
      f (Function.update v s₀.val (∑ s ∈ t, u s) ∘ π) =
      ∑ s ∈ t, f (Function.update v s₀.val (u s) ∘ π) := by
    intro π t u
    have hcomp_upd : ∀ x : V,
        Function.update v s₀.val x ∘ π = Function.update (v ∘ π) (π.symm s₀.val) x := by
      intro x; funext j
      by_cases hj : j = π.symm s₀.val
      · subst hj; simp
      · have hj' : π j ≠ s₀.val := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
        simp [hj, hj']
    simp_rw [hcomp_upd]
    induction t using Finset.cons_induction with
    | empty => simp [f.map_update_zero]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, f.map_update_add, ih]
  have hf_upd_smul : ∀ (π : Equiv.Perm (Fin n)) (a : K) (x : V),
      f (Function.update v s₀.val (a • x) ∘ π) =
      a * f (Function.update v s₀.val x ∘ π) := by
    intro π a x
    have hcomp_upd : ∀ y : V,
        Function.update v s₀.val y ∘ π = Function.update (v ∘ π) (π.symm s₀.val) y := by
      intro y; funext j
      by_cases hj : j = π.symm s₀.val
      · subst hj; simp
      · have hj' : π j ≠ s₀.val := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
        simp [hj, hj']
    rw [hcomp_upd, hcomp_upd, f.map_update_smul, RingHom.id_apply, smul_eq_mul]
  change g v = 0
  rw [hv_upd]
  dsimp only [g]
  simp_rw [hf_upd_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun s hs => ?_)
  have hs_ne : s ≠ s₀ := Finset.ne_of_mem_erase hs
  have hfactor : ∑ π ∈ symSubgroup S,
      (Equiv.Perm.sign π : ℤ) • f (Function.update v s₀.val ((-(c s₀)⁻¹ * c s) • v s.val) ∘ π) =
      (-(c s₀)⁻¹ * c s) * g (Function.update v s₀.val (v s.val)) := by
    dsimp only [g]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun π _ => ?_)
    rw [hf_upd_smul, zsmul_eq_mul, zsmul_eq_mul]
    ring
  rw [hfactor, hg_dup s hs_ne, mul_zero]

theorem prove_claim_2 : claim_2 := by
  classical
  intro K V _ _ _ _ _ B r S α hS
  have hlt : Module.finrank K V < S.card := by omega
  constructor
  · apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, permAct, LinearMap.comp_apply, PiTensorProduct.lift.tprod,
      MultilinearMap.domDomCongr_apply, gammaLin]
    have harg : ∀ π : Equiv.Perm (Fin (2 * r)),
        (gammaML B α) (fun i => v (π i)) = (gammaML B α) (v ∘ π) := fun _ => rfl
    simp_rw [harg]
    exact alt_sum_multilinear_eq_zero (gammaML B α) S hlt v
  · apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, gammaLin, PiTensorProduct.lift.tprod]
    let S' : Finset (Fin (2 * r)) := S.image α
    have hS' : Module.finrank K V < S'.card := by
      rw [Finset.card_image_of_injective S α.injective]; exact hlt
    have hbij : ∑ π ∈ symSubgroup S, (Equiv.Perm.sign π : ℤ) • gammaML B (α * π) v =
        ∑ τ ∈ symSubgroup S', (Equiv.Perm.sign τ : ℤ) • gammaML B α (v ∘ τ) := by
      refine Finset.sum_bij (fun π _ => α * π * α⁻¹) ?_ ?_ ?_ ?_
      · intro π hπ
        simp only [symSubgroup, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
        intro x hx
        have hx' : α⁻¹ x ∉ S := fun h => hx (Finset.mem_image.mpr ⟨α⁻¹ x, h, by
          change α (α.symm x) = x; exact α.apply_symm_apply x⟩)
        simp only [Equiv.Perm.mul_apply, hπ (α⁻¹ x) hx']
        change α (α.symm x) = x
        exact α.apply_symm_apply x
      · intro π₁ _ π₂ _ h
        exact mul_left_cancel (mul_right_cancel h)
      · intro τ hτ
        refine ⟨α⁻¹ * τ * α, ?_, by group⟩
        simp only [symSubgroup, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        intro x hx
        have hx' : α x ∉ S' := by
          intro h; obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h
          exact hx (α.injective hyx ▸ hy)
        simp only [Equiv.Perm.mul_apply, hτ (α x) hx']
        change α.symm (α x) = x
        exact α.symm_apply_apply x
      · intro π _
        have hsign : Equiv.Perm.sign (α * π * α⁻¹) = Equiv.Perm.sign π := by
          rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
        rw [hsign]
        congr 1
        simp only [gammaML, MultilinearMap.domDomCongr_apply, Function.comp_apply,
          Equiv.Perm.mul_apply]
        congr 1; funext i
        congr 1
        change α (π i) = α (π (α.symm (α i)))
        rw [α.symm_apply_apply]
    rw [hbij]
    exact alt_sum_multilinear_eq_zero (gammaML B α) S' hS' v

-- ============================================================================
-- Refutation of claim_3 (Lemma 7.1 as printed over ℤ)
-- ============================================================================

private lemma brauerDiag_one_unique (d : BrauerDiag 1) : d = idDiag 1 := by
  apply brauerDiag_ext
  ext x
  cases x with
  | inl i =>
    fin_cases i
    cases h : d.toPerm (Sum.inl 0) with
    | inl j =>
      fin_cases j
      exact absurd h (d.no_fixed (Sum.inl 0))
    | inr j =>
      fin_cases j
      exact h
  | inr i =>
    fin_cases i
    cases h : d.toPerm (Sum.inr 0) with
    | inl j =>
      fin_cases j
      exact h
    | inr j =>
      fin_cases j
      exact absurd h (d.no_fixed (Sum.inr 0))

private noncomputable def brauerAlgOneEquiv (K : Type) [CommRing K] (δ : K) :
    BrauerAlgebra K 1 δ ≃+* K where
  toFun x := x.coeff (idDiag 1)
  invFun c := ⟨fun _ => c⟩
  left_inv x := brauerAlg_ext (fun d => by rw [brauerDiag_one_unique d])
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' x y := by
    classical
    change ∑ d₁ : BrauerDiag 1, ∑ d₂ : BrauerDiag 1,
        (if (composeDiag d₁ d₂).1 = idDiag 1 then
          δ ^ (composeDiag d₁ d₂).2 * x.coeff d₁ * y.coeff d₂ else 0) =
      x.coeff (idDiag 1) * y.coeff (idDiag 1)
    rw [Finset.sum_eq_single (idDiag 1)]
    · rw [Finset.sum_eq_single (idDiag 1)]
      · simp [composeDiag_id_left]
      · intro d₂ _ hne; exact absurd (brauerDiag_one_unique d₂) hne
      · intro h1; exact absurd (Finset.mem_univ (idDiag 1)) h1
    · intro d₁ _ hne; exact absurd (brauerDiag_one_unique d₁) hne
    · intro h1; exact absurd (Finset.mem_univ (idDiag 1)) h1

theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  have h11 := (h 1 1 (by omega) (by omega)).1
  have hss_ba : IsSemisimpleRing (BrauerAlgebra ℤ 1 (1 : ℤ)) := h11.mpr (by omega)
  let e : BrauerAlgebra ℤ 1 (1 : ℤ) ≃+* ℤ := brauerAlgOneEquiv ℤ (1 : ℤ)
  -- Pull back the ideal 2ℤ to BrauerAlgebra ℤ 1 1 and use semisimplicity to get a complement
  let I : Ideal (BrauerAlgebra ℤ 1 (1 : ℤ)) := Ideal.comap e.toRingHom (Ideal.span {(2 : ℤ)})
  obtain ⟨J, hIJ⟩ := exists_isCompl I
  have hJ_bot : J = ⊥ := by
    rw [eq_bot_iff]
    intro x hxJ
    have h2xI : ((2 : ℤ) : BrauerAlgebra ℤ 1 (1 : ℤ)) * x ∈ I := by
      change e (((2 : ℤ) : BrauerAlgebra ℤ 1 (1 : ℤ)) * x) ∈ Ideal.span {(2 : ℤ)}
      rw [map_mul, map_intCast, Ideal.mem_span_singleton]
      exact dvd_mul_right 2 (e x)
    have h2xJ : ((2 : ℤ) : BrauerAlgebra ℤ 1 (1 : ℤ)) * x ∈ J := J.mul_mem_left _ hxJ
    have h2x0 : ((2 : ℤ) : BrauerAlgebra ℤ 1 (1 : ℤ)) * x = 0 := by
      have hmem : ((2 : ℤ) : BrauerAlgebra ℤ 1 (1 : ℤ)) * x ∈ I ⊓ J := ⟨h2xI, h2xJ⟩
      rw [hIJ.disjoint.eq_bot] at hmem
      exact hmem
    have he0 : (2 : ℤ) * e x = 0 := by
      have h' := congrArg e h2x0
      rw [map_mul, map_intCast, map_zero] at h'
      exact h'
    have hex0 : e x = 0 := by omega
    exact e.injective (by simpa using hex0)
  have hI_top : I = ⊤ := by
    rw [← sup_bot_eq I, ← hJ_bot]
    exact hIJ.codisjoint.eq_top
  have h1I : (1 : BrauerAlgebra ℤ 1 (1 : ℤ)) ∈ I := hI_top ▸ Submodule.mem_top
  have h2dvd1 : (2 : ℤ) ∣ (1 : ℤ) := by
    have : e 1 ∈ Ideal.span {(2 : ℤ)} := h1I
    rw [map_one, Ideal.mem_span_singleton] at this
    exact this
  omega

end Audit.A3047

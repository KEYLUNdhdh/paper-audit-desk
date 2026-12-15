import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3416s4

noncomputable def lemmaS1 {pr : ℕ} [Fact pr.Prime] {K : Type*} [Field K] [Algebra (ZMod pr) K]
    (s : ℕ) (Fi : IntermediateField (ZMod pr) K) (β αi : K) (pi : ℕ) : Submodule Fi K :=
  Submodule.span Fi {x : K | ∃ u q : ℕ, u < s ∧ q < (pi - 1) / s ∧ x = β ^ u * αi ^ (u + q * s)}

noncomputable def lemmaS2 {pr : ℕ} [Fact pr.Prime] {K : Type*} [Field K] [Algebra (ZMod pr) K]
    (s : ℕ) (Fi : IntermediateField (ZMod pr) K) (β αi : K) (pi : ℕ) : Submodule Fi K :=
  Submodule.span Fi {∑ t ∈ Finset.range s, β ^ t * αi ^ (pi - 1)}

noncomputable def lemmaS {pr : ℕ} [Fact pr.Prime] {K : Type*} [Field K] [Algebra (ZMod pr) K]
    (s : ℕ) (Fi : IntermediateField (ZMod pr) K) (β αi : K) (pi : ℕ) : Submodule Fi K :=
  lemmaS1 s Fi β αi pi ⊔ lemmaS2 s Fi β αi pi

noncomputable def lemmaScaledSum {pr : ℕ} [Fact pr.Prime] {K : Type*} [Field K] [Algebra (ZMod pr) K]
    (s : ℕ) (Fi : IntermediateField (ZMod pr) K) (β αi : K) (pi : ℕ) : Submodule Fi K :=
  ⨆ (j : ℕ) (_ : j < s), (lemmaS s Fi β αi pi).map (LinearMap.mul Fi K (αi ^ j))

def claim_1 : Prop :=
  ∀ {pr n k d s : ℕ} [Fact pr.Prime] {K : Type*} [Field K] [Algebra (ZMod pr) K]
    [FiniteDimensional (ZMod pr) K]
    (pseq : ℕ → ℕ) (α : Fin n → K) (i : Fin n) (β : K)
    (𝔽 Fi : IntermediateField (ZMod pr) K),
    s = d - k + 1 →
    k < d →
    d < n →
    0 < s →
    (∀ j : ℕ, Nat.Prime (pseq j) ∧ pseq j % s = 1 % s) →
    StrictMono pseq →
    (∀ j q : ℕ, Nat.Prime q → q % s = 1 % s → q < pseq j → ∃ t : ℕ, t < j ∧ pseq t = q) →
    (∀ j : Fin n, Module.finrank (ZMod pr) (IntermediateField.adjoin (ZMod pr) {α j}) = pseq j.val) →
    𝔽 = IntermediateField.adjoin (ZMod pr) (Set.range α) →
    Fi = IntermediateField.adjoin (ZMod pr) ((fun j : Fin n => α j) '' {j : Fin n | j ≠ i}) →
    Fi ≤ 𝔽 →
    IntermediateField.adjoin 𝔽 {β} = ⊤ →
    Module.finrank (ZMod pr) 𝔽 = ∏ j : Fin n, pseq j.val →
    Module.finrank (ZMod pr) Fi = ∏ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i), pseq j.val →
    Module.finrank 𝔽 K = s →
    Module.finrank Fi K = s * pseq i.val →
    Module.finrank Fi (lemmaS s Fi β (α i) (pseq i.val)) = pseq i.val ∧
      lemmaScaledSum s Fi β (α i) (pseq i.val) = ⊤

end Audit.A3416s4

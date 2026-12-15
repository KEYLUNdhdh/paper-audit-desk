import Mathlib
import Audit.A3749

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3884

open Audit.A3749

theorem prove_claim_3 : Audit.A3749.claim_3 := by
  intro q _ B hBne n hn hsurj
  classical
  obtain ⟨ξ, hξ⟩ := hsurj
  have hprime : Nat.Prime q := Fact.out
  haveI : NeZero q := ⟨hprime.pos.ne'⟩
  -- membership helpers for auditSub / auditMul / auditEnlarge
  have mem_sub : ∀ {x y : ZMod q}, x ∈ B → y ∈ B → x - y ∈ auditSub B B :=
    fun hx hy => Finset.mem_image.mpr ⟨(_, _), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
  have mem_mul : ∀ {a d : ZMod q}, a ∈ B → d ∈ auditSub B B →
      a * d ∈ auditMul B (auditSub B B) :=
    fun ha hd => Finset.mem_image.mpr ⟨(_, _), Finset.mem_product.mpr ⟨ha, hd⟩, rfl⟩
  have mem_enlarge : ∀ {u v : ZMod q},
      u ∈ auditMul B (auditSub B B) → v ∈ auditMul B (auditSub B B) →
      u + v ∈ auditEnlarge B :=
    fun hu hv => Finset.mem_image.mpr ⟨(_, _), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩
  -- the surjection map cannot be injective
  set f : (Fin (n + 1) → {x // x ∈ B}) → ZMod q :=
    fun a => ∑ i, (a i).val * ξ i with hfdef
  have hfsurj : Function.Surjective f := fun y => hξ y
  have hnotinj : ¬ Function.Injective f := by
    intro hinj
    have hle1 := Fintype.card_le_of_injective f hinj
    have hle2 := Fintype.card_le_of_surjective f hfsurj
    have hcarddom : Fintype.card (Fin (n + 1) → {x // x ∈ B}) = B.card ^ (n + 1) := by
      rw [Fintype.card_pi]
      simp [Finset.prod_const, Finset.card_univ]
    have hcardcod : Fintype.card (ZMod q) = q := ZMod.card q
    have heq : B.card ^ (n + 1) = q := by
      have hcc : Fintype.card (Fin (n + 1) → {x // x ∈ B}) = Fintype.card (ZMod q) :=
        le_antisymm hle1 hle2
      rw [hcarddom, hcardcod] at hcc
      exact hcc
    have hdvd : B.card ∣ q := by
      have h := dvd_pow_self B.card (show n + 1 ≠ 0 by omega)
      rwa [heq] at h
    rcases (hprime.eq_one_or_self_of_dvd _ hdvd) with h1 | h1
    · rw [h1] at heq
      simp at heq
      have := hprime.two_le
      omega
    · rw [h1] at heq
      have hq2 : 2 ≤ q := hprime.two_le
      have hge : q ^ 2 ≤ q ^ (n + 1) :=
        pow_le_pow_right₀ (by omega) (by omega)
      have hqq : q < q ^ 2 := by
        have hlt : q * 1 < q * q := mul_lt_mul_of_pos_left (by omega) (by omega)
        simpa [pow_two] using hlt
      omega
  obtain ⟨u₁, u₂, hfu, hne⟩ : ∃ a b, f a = f b ∧ a ≠ b := by
    by_contra hcon
    apply hnotinj
    intro a b hab
    by_contra hne
    exact hcon ⟨a, b, hab, hne⟩
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne
  set d : Fin (n + 1) → ZMod q := fun i => (u₁ i).val - (u₂ i).val with hddef
  have hdj₀ : d j₀ ≠ 0 := by
    have hval : (u₁ j₀).val ≠ (u₂ j₀).val := fun h => hj₀ (Subtype.ext h)
    exact sub_ne_zero.mpr hval
  have hrel : ∑ i, d i * ξ i = 0 := by
    have hfu' : (∑ i, (u₁ i).val * ξ i) = ∑ i, (u₂ i).val * ξ i := hfu
    have hsum : (∑ i, d i * ξ i)
        = (∑ i, (u₁ i).val * ξ i) - ∑ i, (u₂ i).val * ξ i := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp [hddef, sub_mul]
    rw [hsum, hfu']
    simp
  -- split the relations at j₀
  have hrel' : ∑ j : Fin n, d (j₀.succAbove j) * ξ (j₀.succAbove j)
      = - d j₀ * ξ j₀ := by
    have hs := Fin.sum_univ_succAbove (fun i => d i * ξ i) j₀
    rw [hrel] at hs
    linear_combination -hs
  refine ⟨fun j => ξ (j₀.succAbove j), fun y => ?_⟩
  obtain ⟨u, hu⟩ := hξ (y / d j₀)
  have hrep' : ∑ j : Fin n, (u (j₀.succAbove j)).val * ξ (j₀.succAbove j)
      = y / d j₀ - (u j₀).val * ξ j₀ := by
    have hs := Fin.sum_univ_succAbove (fun i => (u i).val * ξ i) j₀
    rw [hu] at hs
    linear_combination -hs
  refine ⟨fun j => ⟨(u (j₀.succAbove j)).val * d j₀
    - (u j₀).val * d (j₀.succAbove j), ?_⟩, ?_⟩
  · -- membership in the enlarged set
    have h1 : (u (j₀.succAbove j)).val * d j₀ ∈ auditMul B (auditSub B B) :=
      mem_mul (u _).2 (mem_sub (u₁ j₀).2 (u₂ j₀).2)
    have h2 : (u j₀).val * ((u₂ (j₀.succAbove j)).val - (u₁ (j₀.succAbove j)).val)
        ∈ auditMul B (auditSub B B) :=
      mem_mul (u j₀).2 (mem_sub (u₂ _).2 (u₁ _).2)
    have heq : (u (j₀.succAbove j)).val * d j₀ - (u j₀).val * d (j₀.succAbove j)
        = (u (j₀.succAbove j)).val * d j₀
          + (u j₀).val * ((u₂ (j₀.succAbove j)).val - (u₁ (j₀.succAbove j)).val) := by
      simp only [hddef]
      ring
    rw [heq]
    exact mem_enlarge h1 h2
  · show (∑ j : Fin n, ((u (j₀.succAbove j)).val * d j₀
        - (u j₀).val * d (j₀.succAbove j)) * ξ (j₀.succAbove j)) = y
    calc (∑ j : Fin n, ((u (j₀.succAbove j)).val * d j₀
          - (u j₀).val * d (j₀.succAbove j)) * ξ (j₀.succAbove j))
        = d j₀ * (∑ j : Fin n, (u (j₀.succAbove j)).val * ξ (j₀.succAbove j))
          - (u j₀).val * (∑ j : Fin n, d (j₀.succAbove j) * ξ (j₀.succAbove j)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = y := by
          rw [hrep', hrel']
          field_simp
          ring

end Sub.S3884

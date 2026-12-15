import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3834

open scoped BigOperators
open Filter


abbrev gtPrimeMod := {N : ℕ // Nat.Prime N}

instance gtNeZero (N : gtPrimeMod) : NeZero N.val := ⟨N.property.ne_zero⟩

instance gtPrimeFact (N : gtPrimeMod) : Fact (Nat.Prime N.val) := ⟨N.property⟩

abbrev gtMod (N : gtPrimeMod) := ZMod N.val

def gtPrimeLimit : Filter gtPrimeMod := Filter.comap Subtype.val atTop

noncomputable def gtAvg (α : Type) [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card α : ℝ)

abbrev gtWeights := (N : gtPrimeMod) → gtMod N → ℝ

def gtMeasure (ν : gtWeights) : Prop :=
  (∀ N x, 0 ≤ ν N x) ∧ Tendsto (fun N => gtAvg (gtMod N) (ν N)) gtPrimeLimit (nhds 1)

def gtLF (ν : gtWeights) (M T L : ℕ) : Prop :=
  ∀ m t : ℕ, m ≤ M → t ≤ T → ∀ a : Fin m → Fin t → ℚ,
    (∀ i j, (a i j).num.natAbs ≤ L ∧ (a i j).den ≤ L) →
    (∀ i, ∃ j, a i j ≠ 0) →
    (∀ i i', i ≠ i' → ∀ q : ℚ, ∃ j, a i j ≠ q * a i' j) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in gtPrimeLimit, N.val > L ∧
      ∀ b : Fin m → gtMod N,
        |(gtAvg (Fin t → gtMod N) fun x => ∏ i,
          ν N ((∑ j, (((a i j).num : gtMod N) / ((a i j).den : gtMod N)) * x j) + b i)) - 1| < ε

def gtCorr (ν : gtWeights) (M : ℕ) : Prop :=
  ∀ m : ℕ, 1 < m → m ≤ M → ∃ τ : gtWeights,
    (∀ N x, 0 ≤ τ N x) ∧
    (∀ q : ℝ, 1 ≤ q → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ N in gtPrimeLimit, (gtAvg (gtMod N) fun x => (τ N x) ^ q) ≤ C) ∧
    (∀ᶠ N in gtPrimeLimit, ∀ h : Fin m → gtMod N,
      (gtAvg (gtMod N) fun x => ∏ i, ν N (x + h i)) ≤
        ∑ ij ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun ij => ij.1 < ij.2),
          τ N (h ij.1 - h ij.2))

def gtPseudorandom (ν : gtWeights) (k : ℕ) : Prop :=
  gtMeasure ν ∧ gtLF ν (k * 2 ^ (k - 1)) (3 * k - 4) k ∧ gtCorr ν (2 ^ (k - 1))

def gtHalfPseudorandom : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ ν : gtWeights, gtPseudorandom ν k →
    gtPseudorandom (fun N x => (ν N x + 1) / 2) k

noncomputable def gtCubePoint (N : gtPrimeMod) {d : ℕ} (x : gtMod N)
    (h : Fin d → gtMod N) (ω : Fin d → Bool) : gtMod N :=
  x + ∑ j, if ω j then h j else 0

noncomputable def gtGowers (N : gtPrimeMod) (d : ℕ) (f : gtMod N → ℝ) : ℝ :=
  (gtAvg (gtMod N × (Fin d → gtMod N)) fun xh =>
    ∏ ω : Fin d → Bool, f (gtCubePoint N xh.1 xh.2 ω)) ^ (1 / (2 : ℝ) ^ d)

def gtGowersUniformity : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ ν : gtWeights, gtPseudorandom ν k →
    ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 →
      Tendsto (fun N => gtGowers N d (fun x => ν N x - 1)) gtPrimeLimit (nhds 0)

noncomputable def gtDual (N : gtPrimeMod) (d : ℕ) (F : gtMod N → ℝ) (x : gtMod N) : ℝ := by
  classical
  exact gtAvg (Fin d → gtMod N) fun h =>
    ∏ ω ∈ (Finset.univ : Finset (Fin d → Bool)).erase (fun _ => false), F (gtCubePoint N x h ω)

noncomputable def gtInner (N : gtPrimeMod) (F G : gtMod N → ℝ) : ℝ :=
  gtAvg (gtMod N) fun x => F x * G x

noncomputable def gtDualNorm (N : gtPrimeMod) (d : ℕ) (G : gtMod N → ℝ) : ℝ :=
  sSup {r | ∃ f : gtMod N → ℝ, gtGowers N d f ≤ 1 ∧ r = |gtInner N f G|}

def gtDualEstimates : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ ν : gtWeights, gtPseudorandom ν k →
    (∀ N F, gtInner N F (gtDual N (k - 1) F) = gtGowers N (k - 1) F ^ (2 ^ (k - 1) : ℕ) ∧
      gtDualNorm N (k - 1) (gtDual N (k - 1) F) = gtGowers N (k - 1) F ^ (2 ^ (k - 1) - 1 : ℕ)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N in gtPrimeLimit, ∀ (F : gtMod N → ℝ),
      (∀ x, |F x| ≤ ν N x + 1) → ∀ x, |gtDual N (k - 1) F x| ≤ (2 : ℝ) ^ (2 ^ (k - 1) - 1 : ℕ) + ε)

noncomputable def gtW (w : ℕ) : ℕ := ∏ p ∈ (Finset.range (w + 1)).filter Nat.Prime, p

def gtPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun ij => ij.1 < ij.2

def gtDeltaPrefix {m : ℕ} (s : ℕ) (h : Fin m → ℤ) : ℕ :=
  ∏ ij ∈ (Finset.univ.filter fun ij : Fin m × Fin m => ij.1 < ij.2 ∧ ij.2.val < s),
    (h ij.1 - h ij.2).natAbs

def gtDelta {m : ℕ} (h : Fin m → ℤ) : ℕ := gtDeltaPrefix m h

theorem gtDelta_eq {m : ℕ} (h : Fin m → ℤ) :
    gtDelta h = ∏ ij ∈ gtPairs m, (h ij.1 - h ij.2).natAbs := by
  simp [gtDelta, gtDeltaPrefix, gtPairs]


noncomputable def gtAvgFinset {α : Type} (S : Finset α) (F : α → ℝ) : ℝ :=
  (∑ x ∈ S, F x) / (S.card : ℝ)

noncomputable def gtDualRange (k : ℕ) : ℝ := (2 : ℝ) ^ (2 ^ (k - 1) : ℕ)

noncomputable def gtDualInterval (k : ℕ) : Set ℝ := Set.Icc (-gtDualRange k) (gtDualRange k)

noncomputable def gtClip (k : ℕ) (t : ℝ) : gtDualInterval k := by
  have h0 : 0 ≤ gtDualRange k := by unfold gtDualRange; positivity
  have h : -gtDualRange k ≤ gtDualRange k := by linarith
  exact ⟨max (-gtDualRange k) (min t (gtDualRange k)), le_max_left _ _, max_le h (min_le_right _ _)⟩

def gtUniformDualTests (k K : ℕ) (ν : gtWeights)
    (E : Set (ContinuousMap (Fin K → gtDualInterval k) ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N in gtPrimeLimit, ∀ F : Fin K → gtMod N → ℝ,
    (∀ j x, |F j x| ≤ ν N x + 1) →
    (∀ j x, gtDual N (k - 1) (F j) x ∈ gtDualInterval k) ∧
    ∀ Φ ∈ E, |gtInner N (fun x => ν N x - 1) (fun x =>
      Φ (fun j => gtClip k (gtDual N (k - 1) (F j) x)))| < ε

def gtProp62 : Prop :=
  ∀ (k K : ℕ), 3 ≤ k → 1 ≤ K → ∀ ν : gtWeights, gtPseudorandom ν k →
    (∀ Φ : ContinuousMap (Fin K → gtDualInterval k) ℝ, gtUniformDualTests k K ν {Φ}) ∧
    ∀ E : Set (ContinuousMap (Fin K → gtDualInterval k) ℝ), IsCompact E → gtUniformDualTests k K ν E

noncomputable def gtCondAvg (N : gtPrimeMod) (B : Setoid (gtMod N))
    (F : gtMod N → ℝ) (x : gtMod N) : ℝ := by
  classical
  exact gtAvgFinset (Finset.univ.filter fun y => B.r x y) F

def gtMeasurable (N : gtPrimeMod) (B : Setoid (gtMod N)) (S : Set (gtMod N)) : Prop :=
  ∀ x y, B.r x y → (x ∈ S ↔ y ∈ S)

noncomputable def gtIndic (N : gtPrimeMod) (S : Set (gtMod N)) (x : gtMod N) : ℝ := by
  classical
  exact if x ∈ S then 1 else 0

noncomputable def gtCommonZeros (p : gtPrimeMod) {m : ℕ} {α : Type} [Fintype α]
    (θ : Fin m → α → gtMod p) (X : Finset (Fin m)) : Finset α := by
  classical
  exact Finset.univ.filter (fun x => ∀ i ∈ X, θ i x = 0)

noncomputable def gtOmega (p : gtPrimeMod) {m : ℕ} {α : Type} [Fintype α]
    (θ : Fin m → α → gtMod p) (X : Finset (Fin m)) : ℝ :=
  (gtCommonZeros p θ X).card / (Fintype.card α : ℝ)

noncomputable def gtEulerFactor (p : gtPrimeMod) {m : ℕ}
    (ω : Finset (Fin m) → ℝ) (z z' : Fin m → ℂ) : ℂ :=
  ∑ X ∈ (Finset.univ : Finset (Fin m)).powerset, ∑ Y ∈ (Finset.univ : Finset (Fin m)).powerset,
    (-1 : ℂ) ^ (X.card + Y.card) * (ω (X ∪ Y) : ℂ) /
      (p.val : ℂ) ^ ((∑ j ∈ X, z j) + ∑ j ∈ Y, z' j)

noncomputable def gtLocalShifts (p : gtPrimeMod) {m : ℕ} (w : ℕ)
    (h : Fin m → ℤ) (i : Fin m) (x : gtMod p) : gtMod p :=
  (gtW w : gtMod p) * (x + (h i : gtMod p)) + 1

def claim_1 : Prop :=
  ∀ (m s w : ℕ), 1 ≤ m → s ≤ m → ∀ h : Fin m → ℤ,
    ∀ p : gtPrimeMod, let ω := gtOmega p (gtLocalShifts p w h)
      (p.val ≤ w → (∀ X : Finset (Fin m), X.Nonempty → ω X = 0) ∧
        ∀ z z', gtEulerFactor p ω z z' = 1) ∧
      (w < p.val → ∀ X : Finset (Fin m),
        (X.card = 1 → ω X = (p.val : ℝ)⁻¹) ∧
        (2 ≤ X.card → ω X ≤ (p.val : ℝ)⁻¹ ∧ (¬ p.val ∣ gtDeltaPrefix s h → ω X = 0)))

set_option maxHeartbeats 2000000 in
theorem refute_claim_1 : ¬ claim_1 := by
  classical
  intro H
  let p : gtPrimeMod := ⟨2, Nat.prime_two⟩
  have hz := ((H 2 1 1 (by omega) (by omega) (fun _ => 0) p).2
    (by decide) Finset.univ).2 (by decide)
  have hd : ¬ p.val ∣ gtDeltaPrefix 1 (fun _ : Fin 2 => 0) := by
    have hf : (Finset.univ.filter fun ij : Fin 2 × Fin 2 =>
        ij.1 < ij.2 ∧ ij.2.val < 1) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro ij hij
      have ht := (Finset.mem_filter.mp hij).2
      have hlt : ij.1.val < ij.2.val := ht.1
      omega
    unfold gtDeltaPrefix
    rw [hf]
    norm_num [p]
  have he := hz.2 hd
  have hn : gtOmega p (gtLocalShifts p 1 (fun _ : Fin 2 => 0)) Finset.univ ≠ 0 := by
    unfold gtOmega
    apply div_ne_zero
    · exact_mod_cast (show (gtCommonZeros p (gtLocalShifts p 1 (fun _ : Fin 2 => 0)) Finset.univ).card ≠ 0 from
        Nat.ne_of_gt (Finset.card_pos.mpr ⟨1, by
          simp [gtCommonZeros, gtLocalShifts, gtW, p]
          decide⟩))
    · norm_num [gtMod, ZMod.card, p]
  exact hn he


def claim_2 : Prop :=
  ∀ (m w : ℕ), 1 ≤ m → ∀ h : Fin m → ℤ,
    ∀ p : gtPrimeMod, let ω := gtOmega p (gtLocalShifts p w h)
      (p.val ≤ w → (∀ X : Finset (Fin m), X.Nonempty → ω X = 0) ∧
        ∀ z z', gtEulerFactor p ω z z' = 1) ∧
      (w < p.val → ∀ X : Finset (Fin m),
        (X.card = 1 → ω X = (p.val : ℝ)⁻¹) ∧
        (2 ≤ X.card → ω X ≤ (p.val : ℝ)⁻¹ ∧ (¬ p.val ∣ gtDelta h → ω X = 0)))

set_option maxHeartbeats 2000000 in
theorem gtW_cast_large (p : gtPrimeMod) (w : ℕ) (hp : w < p.val) :
    (gtW w : gtMod p) ≠ 0 := by
  have h : ∀ (S : Finset ℕ), (∀ t ∈ S, t.Prime ∧ t ≤ w) →
      ¬p.val ∣ ∏ t ∈ S, t := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [p.property.not_dvd_one]
    | insert a S ha ih =>
      intro hsa hdiv
      rw [Finset.prod_insert ha] at hdiv
      rcases p.property.dvd_mul.mp hdiv with hA | hS
      · have hAp := hsa a (Finset.mem_insert_self _ _)
        have hEq := (Nat.prime_dvd_prime_iff_eq p.property hAp.1).mp hA
        omega
      · exact ih (fun t ht => hsa t (Finset.mem_insert_of_mem ht)) hS
  intro hz
  have hd := (ZMod.natCast_eq_zero_iff (gtW w) p.val).mp hz
  apply h _ _ hd
  intro t ht
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ht
  exact ⟨h2, Nat.le_of_lt_succ (Finset.mem_range.mp h1)⟩

set_option maxHeartbeats 2000000 in
theorem gtW_cast_small (p : gtPrimeMod) (w : ℕ) (hp : p.val ≤ w) : (gtW w : gtMod p) = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  apply Finset.dvd_prod_of_mem (fun t : ℕ => t)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), p.property⟩

set_option maxHeartbeats 2000000 in
theorem gtEuler_of_zero (p : gtPrimeMod) {m : ℕ} (ω : Finset (Fin m) → ℝ)
    (h0 : ω ∅ = 1) (hX : ∀ X : Finset (Fin m), X.Nonempty → ω X = 0)
    (z z' : Fin m → ℂ) : gtEulerFactor p ω z z' = 1 := by
  classical
  unfold gtEulerFactor
  rw [Finset.sum_eq_single (∅ : Finset (Fin m))]
  · rw [Finset.sum_eq_single (∅ : Finset (Fin m))]
    · simp [h0]
    · intro Y _ hY
      simp [hX Y (Finset.nonempty_iff_ne_empty.mpr hY)]
    · simp
  · intro X _ hne
    apply Finset.sum_eq_zero
    intro Y _
    have h : (X ∪ Y).Nonempty := (Finset.nonempty_iff_ne_empty.mpr hne).mono Finset.subset_union_left
    simp [hX _ h]
  · simp

set_option maxHeartbeats 2000000 in
theorem prove_claim_2 : claim_2 := by
  classical
  intro m w _ h p
  dsimp only
  constructor
  · intro hp
    have hW := gtW_cast_small p w hp
    have hX (X : Finset (Fin m)) (hX : X.Nonempty) : gtOmega p (gtLocalShifts p w h) X = 0 := by
      obtain ⟨i, hi⟩ := hX
      have hn : gtCommonZeros p (gtLocalShifts p w h) X = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have H := (Finset.mem_filter.mp hx).2 i hi
        simp [gtLocalShifts, hW] at H
      simp [gtOmega, hn]
    refine ⟨hX, fun z z' => gtEuler_of_zero p _ ?_ hX z z'⟩
    have hn : gtCommonZeros p (gtLocalShifts p w h) ∅ = Finset.univ := by
      simp [gtCommonZeros]
    have hp0 : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
    simp [gtOmega, hn, gtMod, ZMod.card, hp0]
  · intro hp X
    have hW := gtW_cast_large p w hp
    let s := gtCommonZeros p (gtLocalShifts p w h) X
    let a : Fin m → gtMod p := fun i => -(gtW w : gtMod p)⁻¹ - (h i : gtMod p)
    have hroot (i : Fin m) (x : gtMod p) : gtLocalShifts p w h i x = 0 ↔ x = a i := by
      unfold gtLocalShifts
      have h1 : (gtW w : gtMod p) * (gtW w : gtMod p)⁻¹ = 1 := mul_inv_cancel₀ hW
      constructor
      · intro hz
        have he : (gtW w : gtMod p) * (x + (h i : gtMod p)) = -1 := by linear_combination hz
        apply (mul_left_cancel₀ hW)
        dsimp [a]
        calc
          (gtW w : gtMod p) * x = -1 - (gtW w : gtMod p) * (h i : gtMod p) := by linear_combination he
          _ = (gtW w : gtMod p) * (-(gtW w : gtMod p)⁻¹ - (h i : gtMod p)) := by linear_combination h1
      · intro hz
        rw [hz]
        dsimp [a]
        linear_combination -h1
    have hsub (i : Fin m) (hi : i ∈ X) : s ⊆ {a i} := by
      intro x hx
      exact Finset.mem_singleton.mpr ((hroot i x).1 ((Finset.mem_filter.mp hx).2 i hi))
    have hVal : gtOmega p (gtLocalShifts p w h) X = (s.card : ℝ) / (p.val : ℝ) := by
      simp [gtOmega, s, gtMod, ZMod.card]
    rw [hVal]
    constructor
    · intro hCard
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hCard
      have hS : s = {a i} := by
        ext x
        simp [s, gtCommonZeros, hroot i x]
      simp [hS, one_div]
    · intro hCard
      have hpos : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
      obtain ⟨i, hi, j, hj, hne⟩ := Finset.one_lt_card.mp (show 1 < X.card by omega)
      have hcard : s.card ≤ 1 := by simpa using Finset.card_le_card (hsub i hi)
      refine ⟨?_, ?_⟩
      · rw [← one_div]
        apply div_le_div_of_nonneg_right _ hpos.le
        exact_mod_cast hcard
      · intro hpΔ
        have hS : s = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro x hx
          have hi' := Finset.mem_singleton.mp (hsub i hi hx)
          have hj' := Finset.mem_singleton.mp (hsub j hj hx)
          have he : (h i : gtMod p) = (h j : gtMod p) := by
            have H : a i = a j := hi'.symm.trans hj'
            dsimp [a] at H
            linear_combination -H
          apply hpΔ
          have hfactor (i j : Fin m) (hij : i < j) (he : (h i : gtMod p) = (h j : gtMod p)) :
              p.val ∣ gtDelta h := by
            rw [gtDelta_eq]
            have H : ((h i - h j : ℤ) : gtMod p) = 0 := by push_cast; simp [he]
            have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp H
            have hnat : p.val ∣ (h i - h j).natAbs := by
              simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
            exact hnat.trans (Finset.dvd_prod_of_mem (fun z : Fin m × Fin m => (h z.1 - h z.2).natAbs)
              (show (i, j) ∈ gtPairs m by simp [gtPairs, hij]))
          rcases lt_or_gt_of_ne hne with hij | hji
          · exact hfactor i j hij he
          · exact hfactor j i hji he.symm
        simp [hS]

set_option maxHeartbeats 2000000 in
theorem gtAvg_equiv {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → ℝ) : gtAvg α (fun x => f (e x)) = gtAvg β f := by
  unfold gtAvg
  rw [Fintype.card_congr e, e.sum_comp f]

set_option maxHeartbeats 2000000 in
theorem gtCubeSubset_limit (k d : ℕ) (hk : 3 ≤ k) (hd : d ≤ k - 1)
    (ν : gtWeights) (hLF : gtLF ν (k * 2 ^ (k - 1)) (3 * k - 4) k)
    (S : Finset (Fin d → Bool)) :
    Tendsto (fun N => gtAvg (gtMod N × (Fin d → gtMod N)) fun xh =>
      ∏ ω ∈ S, ν N (gtCubePoint N xh.1 xh.2 ω)) gtPrimeLimit (nhds 1) := by
  classical
  let e : Fin S.card ≃ ↥S := S.equivFin.symm
  let a : Fin S.card → Fin (d + 1) → ℚ := fun i =>
    Fin.cons 1 fun j => if (e i).val j then 1 else 0
  have hcard : S.card ≤ k * 2 ^ (k - 1) := by
    have hs : S.card ≤ 2 ^ d := by
      simpa using S.card_le_univ
    exact hs.trans ((Nat.pow_le_pow_right (by decide : 0 < 2) hd).trans (by
      have h1 : 1 ≤ k := by omega
      simpa using Nat.mul_le_mul_right (2 ^ (k - 1)) h1))
  have ha (i : Fin S.card) (j : Fin (d + 1)) :
      (a i j).num.natAbs ≤ k ∧ (a i j).den ≤ k := by
    have h1 : 1 ≤ k := by omega
    cases j using Fin.cases with
    | zero => simpa [a] using And.intro h1 h1
    | succ j =>
      simp only [a, Fin.cons_succ]
      split_ifs
      · exact ⟨h1, h1⟩
      · exact ⟨Nat.zero_le k, h1⟩
  have hrow (i : Fin S.card) : ∃ j, a i j ≠ 0 := ⟨0, by simp [a]⟩
  have hsep (i i' : Fin S.card) (hi : i ≠ i') (q : ℚ) : ∃ j, a i j ≠ q * a i' j := by
    by_contra! he
    have hq : q = 1 := by
      have h := he 0
      simp only [a, Fin.cons_zero, mul_one] at h
      exact h.symm
    apply hi
    apply e.injective
    apply Subtype.ext
    funext j
    have H := he j.succ
    rw [hq, one_mul] at H
    change (if (e i).val j then (1 : ℚ) else 0) = (if (e i').val j then 1 else 0) at H
    cases h₁ : (e i).val j <;> cases h₂ : (e i').val j <;> simp [h₁, h₂] at H ⊢
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hLF S.card (d + 1) hcard (by omega) a ha hrow hsep ε hε] with N hN
  have hF (x : Fin (d + 1) → gtMod N) :
      (∏ i, ν N ((∑ j, (((a i j).num : gtMod N) / ((a i j).den : gtMod N)) * x j) + 0)) =
        ∏ ω ∈ S, ν N (gtCubePoint N (x 0) (Fin.tail x) ω) := by
    calc
      _ = ∏ i, ν N (gtCubePoint N (x 0) (Fin.tail x) (e i).val) := by
        apply Finset.prod_congr rfl
        intro i hi
        congr 1
        rw [Fin.sum_univ_succ]
        simp only [gtCubePoint, a, add_zero, Fin.cons_zero, Fin.cons_succ, Rat.num_one, Rat.den_one,
          Int.cast_one, Nat.cast_one, div_one, one_mul, Fin.tail]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        cases (e i).val j <;> simp
      _ = ∏ s : ↥S, ν N (gtCubePoint N (x 0) (Fin.tail x) s.val) :=
        e.prod_comp (fun s : ↥S => ν N (gtCubePoint N (x 0) (Fin.tail x) s.val))
      _ = _ := Finset.prod_coe_sort S (fun ω : Fin d → Bool => ν N (gtCubePoint N (x 0) (Fin.tail x) ω))
  let e' : (gtMod N × (Fin d → gtMod N)) ≃ (Fin (d + 1) → gtMod N) :=
    { toFun := fun z => Fin.cons z.1 z.2
      invFun := fun x => (x 0, Fin.tail x)
      left_inv := fun z => by simp
      right_inv := fun x => Fin.cons_self_tail x }
  have hAvg : (gtAvg (Fin (d + 1) → gtMod N) fun x =>
      ∏ ω ∈ S, ν N (gtCubePoint N (x 0) (Fin.tail x) ω)) =
      gtAvg (gtMod N × (Fin d → gtMod N)) (fun xh => ∏ ω ∈ S, ν N (gtCubePoint N xh.1 xh.2 ω)) := by
    simpa [e'] using (gtAvg_equiv e' (fun x =>
      ∏ ω ∈ S, ν N (gtCubePoint N (x 0) (Fin.tail x) ω))).symm
  have hL := hN.2 (fun _ => 0)
  simp only [hF] at hL
  rw [hAvg] at hL
  simpa only [Real.dist_eq] using hL

set_option maxHeartbeats 2000000 in
theorem gt_prove_GowersUniformity : gtGowersUniformity := by
  classical
  intro k hk ν hν d _ hd
  let U : Finset (Fin d → Bool) := Finset.univ
  let c : Finset (Fin d → Bool) → ℝ := fun S => (-1 : ℝ) ^ S.card
  let f : Finset (Fin d → Bool) → gtPrimeMod → ℝ := fun S N =>
    gtAvg (gtMod N × (Fin d → gtMod N)) fun xh =>
      ∏ ω ∈ U \ S, ν N (gtCubePoint N xh.1 xh.2 ω)
  have hc : ∑ S ∈ U.powerset, c S = 0 := by
    have he := Finset.prod_sub (fun _ : Fin d → Bool => (1 : ℝ)) (fun _ => 1) U
    have hU : U.Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
    simpa [c, hU.ne_empty] using he.symm
  have hf : Tendsto (fun N => ∑ S ∈ U.powerset, c S * f S N) gtPrimeLimit (nhds 0) := by
    rw [← hc]
    generalize U.powerset = V
    induction V using Finset.induction_on with
    | empty => simpa using (tendsto_const_nhds : Tendsto (fun _ : gtPrimeMod => (0 : ℝ)) gtPrimeLimit (nhds 0))
    | insert S V hS ih =>
      have hOne : Tendsto (fun N => c S * f S N) gtPrimeLimit (nhds (c S)) := by
        simpa [f, Function.comp_def] using (gtCubeSubset_limit k d hk hd ν hν.2.1 (U \ S)).const_mul (c S)
      simpa only [Finset.sum_insert hS] using hOne.add ih
  have hExpand (N : gtPrimeMod) :
      gtAvg (gtMod N × (Fin d → gtMod N)) (fun xh =>
        ∏ ω : Fin d → Bool, (ν N (gtCubePoint N xh.1 xh.2 ω) - 1)) =
      ∑ S ∈ U.powerset, c S * f S N := by
    have hp (xh : gtMod N × (Fin d → gtMod N)) :
        (∏ ω : Fin d → Bool, (ν N (gtCubePoint N xh.1 xh.2 ω) - 1)) =
        ∑ S ∈ U.powerset, c S * ∏ ω ∈ U \ S, ν N (gtCubePoint N xh.1 xh.2 ω) := by
      simpa [U, c] using Finset.prod_sub (fun ω => ν N (gtCubePoint N xh.1 xh.2 ω)) (fun _ => 1) U
    simp only [f, gtAvg, hp]
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro S _
    rw [← Finset.mul_sum, mul_div_assoc]
  have hr : 0 < 1 / (2 : ℝ) ^ d := by positivity
  have hh := (Real.continuousAt_rpow_const 0 (1 / (2 : ℝ) ^ d) (Or.inr hr.le)).tendsto.comp hf
  simpa [Function.comp_def, Real.zero_rpow hr.ne', gtGowers, hExpand] using hh

set_option maxHeartbeats 2000000 in
theorem gtAvg_mono {α : Type} [Fintype α] {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    gtAvg α f ≤ gtAvg α g := by
  unfold gtAvg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

set_option maxHeartbeats 2000000 in
theorem gtAvg_const {α : Type} [Fintype α] [Nonempty α] (c : ℝ) :
    gtAvg α (fun _ => c) = c := by
  unfold gtAvg
  simp [Fintype.card_ne_zero, mul_comm]

set_option maxHeartbeats 2000000 in
theorem gtAvg_add {α : Type} [Fintype α] (f g : α → ℝ) :
    gtAvg α (fun x => f x + g x) = gtAvg α f + gtAvg α g := by
  simp [gtAvg, Finset.sum_add_distrib, add_div]

set_option maxHeartbeats 2000000 in
theorem gtAvg_div {α : Type} [Fintype α] (f : α → ℝ) (c : ℝ) :
    gtAvg α (fun x => f x / c) = gtAvg α f / c := by
  simp [gtAvg, ← Finset.sum_div, div_div, mul_comm]

set_option maxHeartbeats 2000000 in
theorem gtAvg_mul {α : Type} [Fintype α] (f : α → ℝ) (c : ℝ) :
    gtAvg α (fun x => c * f x) = c * gtAvg α f := by
  simp [gtAvg, ← Finset.mul_sum, mul_div_assoc]

set_option maxHeartbeats 2000000 in
theorem gtAvg_sum {α β : Type} [Fintype α] (S : Finset β) (f : β → α → ℝ) :
    gtAvg α (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, gtAvg α (f i) := by
  simp only [gtAvg, ← Finset.sum_div]
  rw [Finset.sum_comm]

set_option maxHeartbeats 2000000 in
theorem gtAvg_half_prod {α : Type} [Fintype α] {m : ℕ} (f : α → Fin m → ℝ) :
    (gtAvg α fun x => ∏ i, (f x i + 1) / 2) =
      (∑ S ∈ (Finset.univ : Finset (Fin m)).powerset, gtAvg α (fun x => ∏ i ∈ S, f x i)) / (2 : ℝ) ^ m := by
  classical
  have hl (x : α) : (∏ i, (f x i + 1) / 2) =
      (∑ S ∈ (Finset.univ : Finset (Fin m)).powerset, ∏ i ∈ S, f x i) / (2 : ℝ) ^ m := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_add_one]
  simp only [hl]
  rw [gtAvg_div, gtAvg_sum]

set_option maxHeartbeats 2000000 in
theorem gtMeasure_half {ν : gtWeights} (hν : gtMeasure ν) :
    gtMeasure (fun N x => (ν N x + 1) / 2) := by
  refine ⟨fun N x => by linarith [hν.1 N x], ?_⟩
  have h := (hν.2.add_const 1).div_const 2
  norm_num only [show ((1 : ℝ) + 1) / 2 = 1 by norm_num] at h
  simpa only [gtAvg_div, gtAvg_add, gtAvg_const] using h

noncomputable def gtAffine (N : gtPrimeMod) {t : ℕ} (a : Fin t → ℚ)
    (b : gtMod N) (x : Fin t → gtMod N) : gtMod N :=
  (∑ j, ((a j).num : gtMod N) / ((a j).den : gtMod N) * x j) + b

set_option maxHeartbeats 2000000 in
theorem gtLF_all_subsets {ν : gtWeights} {M T L m t : ℕ} (hν : gtLF ν M T L)
    (hm : m ≤ M) (ht : t ≤ T) (a : Fin m → Fin t → ℚ)
    (hB : ∀ i j, (a i j).num.natAbs ≤ L ∧ (a i j).den ≤ L)
    (hN : ∀ i, ∃ j, a i j ≠ 0)
    (hI : ∀ i i', i ≠ i' → ∀ q : ℚ, ∃ j, a i j ≠ q * a i' j)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in gtPrimeLimit, ∀ S : Finset (Fin m), N.val > L ∧
      ∀ b : Fin m → gtMod N, |(gtAvg (Fin t → gtMod N) fun x =>
        ∏ i ∈ S, ν N (gtAffine N (a i) (b i) x)) - 1| < ε := by
  classical
  refine Filter.eventually_all.mpr ?_
  intro S
  let e : Fin S.card ≃ ↥S := S.equivFin.symm
  have hm' := S.card_le_univ.trans (show Fintype.card (Fin m) ≤ M by simpa using hm)
  have h := hν S.card t hm' ht (fun i => a (e i).val) (fun i j => hB _ j)
    (fun i => hN _) (fun i i' hij q => hI _ _ (fun h => hij (e.injective (Subtype.ext h))) q) ε hε
  filter_upwards [h] with N hN'
  refine ⟨hN'.1, fun b => ?_⟩
  have hp (x : Fin t → gtMod N) :
      (∏ i : Fin S.card, ν N (gtAffine N (a (e i).val) (b (e i).val) x)) =
        ∏ i ∈ S, ν N (gtAffine N (a i) (b i) x) := by
    rw [e.prod_comp (fun s : ↥S => ν N (gtAffine N (a s.val) (b s.val) x))]
    exact Finset.prod_coe_sort S (fun i => ν N (gtAffine N (a i) (b i) x))
  have hA := hN'.2 (fun i => b (e i).val)
  change |(gtAvg (Fin t → gtMod N) (fun x => ∏ i : Fin S.card,
    ν N (gtAffine N (a (e i).val) (b (e i).val) x))) - 1| < ε at hA
  simpa only [hp] using hA

set_option maxHeartbeats 2000000 in
theorem gtLF_half {ν : gtWeights} {M T L : ℕ} (hν : gtLF ν M T L) :
    gtLF (fun N x => (ν N x + 1) / 2) M T L := by
  classical
  intro m t hm ht a hB hN hI ε hε
  have he := gtLF_all_subsets hν hm ht a hB hN hI (ε / 2) (by positivity)
  filter_upwards [he] with N h
  refine ⟨(h ∅).1, fun b => ?_⟩
  let g : (Fin t → gtMod N) → Fin m → ℝ := fun x i => ν N (gtAffine N (a i) (b i) x)
  change |(gtAvg (Fin t → gtMod N) fun x => ∏ i, (g x i + 1) / 2) - 1| < ε
  rw [gtAvg_half_prod]
  let U := (Finset.univ : Finset (Fin m)).powerset
  let A : Finset (Fin m) → ℝ := fun s => gtAvg (Fin t → gtMod N) fun x => ∏ i ∈ s, g x i
  change |(∑ S ∈ U, A S) / (2 : ℝ) ^ m - 1| < ε
  have hcard : (U.card : ℝ) = (2 : ℝ) ^ m := by simp [U]
  have hp : 0 < (2 : ℝ) ^ m := by positivity
  have hb (S : Finset (Fin m)) : |A S - 1| < ε / 2 := (h S).2 b
  have hupper : (∑ S ∈ U, A S) ≤ (2 : ℝ)^m * (1 + ε / 2) := by
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun S _ => by linarith [(abs_lt.mp (hb S)).2]
  have hlower : (2 : ℝ)^m * (1 - ε / 2) ≤ (∑ S ∈ U, A S) := by
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun S _ => by linarith [(abs_lt.mp (hb S)).1]
  have hu := (div_le_iff₀ hp).2 (by simpa [mul_comm] using hupper)
  have hl : 1 - ε / 2 ≤ (∑ S ∈ U, A S) / (2 : ℝ)^m :=
    (le_div_iff₀ hp).2 (by simpa [mul_comm] using hlower)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

set_option maxHeartbeats 2000000 in
theorem gtRpow_add_sum_le {ι : Type} [Fintype ι] (a : ℝ) (ha : 0 ≤ a)
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (q : ℝ) (hq : 0 ≤ q) :
    (a + ∑ i, f i) ^ q ≤ (1 + (Fintype.card ι : ℝ)) ^ q * (a ^ q + ∑ i, f i ^ q) := by
  classical
  let S : Finset ℝ := insert a (Finset.univ.image f)
  have he : S.Nonempty := ⟨a, Finset.mem_insert_self _ _⟩
  let C := S.max' he
  have haC : a ≤ C := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hfC (i : ι) : f i ≤ C := Finset.le_max' _ _
    (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  have hC : 0 ≤ C := ha.trans haC
  have hsum : a + ∑ i, f i ≤ (1 + (Fintype.card ι : ℝ)) * C := by
    have h0 : ∑ i, f i ≤ ∑ _i : ι, C := Finset.sum_le_sum fun i _ => hfC i
    have H : ∑ i, f i ≤ (Fintype.card ι : ℝ) * C := by simpa [nsmul_eq_mul] using h0
    rw [add_mul, one_mul]
    exact add_le_add haC H
  have hdom : C ^ q ≤ a ^ q + ∑ i, f i ^ q := by
    have H : C ∈ S := Finset.max'_mem _ _
    rcases Finset.mem_insert.mp H with H | H
    · have hs : 0 ≤ ∑ i, f i ^ q := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hf i) _
      rw [H]
      linarith
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp H
      rw [← hi]
      have hs := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => Real.rpow_nonneg (hf j) q)
        (Finset.mem_univ i)
      linarith [Real.rpow_nonneg ha q]
  have hbase : 0 ≤ (1 + (Fintype.card ι : ℝ)) := by positivity
  calc
    _ ≤ ((1 + (Fintype.card ι : ℝ)) * C) ^ q := by
      apply Real.rpow_le_rpow _ hsum hq
      exact add_nonneg ha (Finset.sum_nonneg fun i _ => hf i)
    _ = (1 + (Fintype.card ι : ℝ)) ^ q * C ^ q := Real.mul_rpow hbase hC
    _ ≤ _ := mul_le_mul_of_nonneg_left hdom (Real.rpow_nonneg hbase _)

set_option maxHeartbeats 2000000 in
theorem gtAvg_add_family_rpow {α ι : Type} [Fintype α] [Nonempty α] [Fintype ι]
    (a q : ℝ) (ha : 0 ≤ a) (hq : 0 ≤ q) (f : ι → α → ℝ) (hf : ∀ i x, 0 ≤ f i x) :
    (gtAvg α fun x => (a + ∑ i, f i x) ^ q) ≤
      (1 + (Fintype.card ι : ℝ)) ^ q * (a ^ q + ∑ i, gtAvg α (fun x => f i x ^ q)) := by
  calc
    _ ≤ gtAvg α (fun x => (1 + (Fintype.card ι : ℝ)) ^ q * (a ^ q + ∑ i, f i x ^ q)) :=
      gtAvg_mono fun x => gtRpow_add_sum_le a ha (fun i => f i x) (fun i => hf i x) q hq
    _ = _ := by rw [gtAvg_mul, gtAvg_add, gtAvg_const, gtAvg_sum]


set_option maxHeartbeats 2000000 in
theorem gtCorr_half {ν : gtWeights} {M : ℕ} (hν : gtMeasure ν) (hC : gtCorr ν M) :
    gtCorr (fun N x => (ν N x + 1) / 2) M := by
  classical
  intro m hm hmM
  let J := {j : Fin (m + 1) // 1 < j.val}
  have hJ (j : J) : j.val.val ≤ m := by have H := j.val.isLt; omega
  have hExist (j : J) := hC j.val.val j.property ((hJ j).trans hmM)
  choose τ hτ using hExist
  let τ' : gtWeights := fun N x => 2 + ∑ j : J, τ j N x
  have hτ' (N : gtPrimeMod) (x : gtMod N) : 2 ≤ τ' N x := by
    have H : 0 ≤ ∑ j : J, τ j N x := Finset.sum_nonneg fun j _ => (hτ j).1 N x
    dsimp [τ']
    linarith
  refine ⟨τ', fun N x => by linarith [hτ' N x], ?_, ?_⟩
  · intro q hq
    have hMoment (j : J) := (hτ j).2.1 q hq
    choose C hC' using hMoment
    have hS : 0 ≤ ∑ j : J, C j := Finset.sum_nonneg fun j _ => (hC' j).1.le
    have hpos : 0 < (2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) _
    refine ⟨(1 + (Fintype.card J : ℝ)) ^ q * ((2 : ℝ) ^ q + ∑ j : J, C j), by positivity, ?_⟩
    have hAll : ∀ᶠ N in gtPrimeLimit, ∀ j : J,
        (gtAvg (gtMod N) fun x => τ j N x ^ q) ≤ C j :=
      Filter.eventually_all.mpr fun j => (hC' j).2
    filter_upwards [hAll] with N hAll'
    apply (gtAvg_add_family_rpow 2 q (by norm_num) (by linarith) (fun j : J => τ j N)
      (fun j x => (hτ j).1 N x)).trans
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.sum_le_sum fun j _ => hAll' j))
      (by positivity)
  · have hAll : ∀ᶠ N in gtPrimeLimit, ∀ j : J, ∀ h : Fin j.val.val → gtMod N,
        (gtAvg (gtMod N) fun x => ∏ i, ν N (x + h i)) ≤
          ∑ ij ∈ gtPairs j.val.val, τ j N (h ij.1 - h ij.2) :=
      Filter.eventually_all.mpr fun j => (hτ j).2.2
    have hOne : ∀ᶠ N in gtPrimeLimit, gtAvg (gtMod N) (ν N) ≤ 2 := by
      filter_upwards [Metric.tendsto_nhds.mp hν.2 1 (by norm_num)] with N hN
      have H := (abs_lt.mp (show |gtAvg (gtMod N) (ν N) - 1| < 1 by
        simpa only [Real.dist_eq] using hN)).2
      linarith
    filter_upwards [hAll, hOne] with N hAll' hOne'
    intro h
    let D := ∑ ij ∈ gtPairs m, τ' N (h ij.1 - h ij.2)
    change (gtAvg (gtMod N) fun x => ∏ i, (ν N (x + h i) + 1) / 2) ≤ D
    have hD2 : (2 : ℝ) ≤ D := by
      let i : Fin m := ⟨0, by omega⟩
      let j : Fin m := ⟨1, by omega⟩
      have hh : (i, j) ∈ gtPairs m := by simp [gtPairs, i, j]
      have H : τ' N (h i - h j) ≤ D := Finset.single_le_sum
        (f := fun ij => τ' N (h ij.1 - h ij.2))
        (fun ij (_ : ij ∈ gtPairs m) => by linarith only [hτ' N (h ij.1 - h ij.2)]) hh
      exact (hτ' N _).trans H
    have hSub (S : Finset (Fin m)) : (gtAvg (gtMod N) fun x => ∏ i ∈ S, ν N (x + h i)) ≤ D := by
      by_cases hS : 1 < S.card
      · have hm' : S.card ≤ m := by simpa using S.card_le_univ
        let j : J := ⟨⟨S.card, by omega⟩, hS⟩
        let e : Fin S.card ≃o ↥S := S.orderIsoOfFin rfl
        let emb : (Fin S.card × Fin S.card) ↪ (Fin m × Fin m) :=
          (S.orderEmbOfFin rfl).toEmbedding.prodMap (S.orderEmbOfFin rfl).toEmbedding
        let v : Fin S.card → gtMod N := fun i => h (e i).val
        have hs (x : gtMod N) : (∏ i ∈ S, ν N (x + h i)) = ∏ i, ν N (x + v i) := by
          rw [← Finset.prod_coe_sort S (fun i => ν N (x + h i))]
          exact (e.toEquiv.prod_comp (fun i : ↥S => ν N (x + h i.val))).symm
        simp only [hs]
        apply (hAll' j v).trans
        have hmap : (gtPairs S.card).map emb ⊆ gtPairs m := by
          intro ij hij
          obtain ⟨ab, hab, rfl⟩ := Finset.mem_map.mp hij
          have H : ab.1 < ab.2 := (Finset.mem_filter.mp hab).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (S.orderEmbOfFin rfl).strictMono H⟩
        calc
          _ ≤ ∑ ij ∈ gtPairs S.card, τ' N (v ij.1 - v ij.2) := by
            apply Finset.sum_le_sum
            intro ij _
            have H := Finset.single_le_sum
              (fun l (_ : l ∈ Finset.univ) => (hτ l).1 N (v ij.1 - v ij.2)) (Finset.mem_univ j)
            dsimp [τ']
            linarith
          _ = ∑ ij ∈ (gtPairs S.card).map emb, τ' N (h ij.1 - h ij.2) := by
            rw [Finset.sum_map]
            rfl
          _ ≤ D := Finset.sum_le_sum_of_subset_of_nonneg hmap (fun ij _ _ => by
            linarith [hτ' N (h ij.1 - h ij.2)])
      · have hm' : S.card = 0 ∨ S.card = 1 := by omega
        rcases hm' with hm' | hm'
        · rw [Finset.card_eq_zero.mp hm']
          simpa [gtAvg_const] using (by linarith : (1 : ℝ) ≤ D)
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hm'
          simp only [Finset.prod_singleton]
          change (gtAvg (gtMod N) fun x => ν N ((Equiv.addRight (h i)) x)) ≤ D
          rw [gtAvg_equiv (Equiv.addRight (h i)) (ν N)]
          exact hOne'.trans hD2
    rw [gtAvg_half_prod, div_le_iff₀ (by positivity : 0 < (2 : ℝ)^m)]
    calc
      _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin m)).powerset, D := Finset.sum_le_sum fun S _ => hSub S
      _ = _ := by simp [nsmul_eq_mul, mul_comm]

set_option maxHeartbeats 2000000 in
theorem gt_prove_HalfPseudorandom : gtHalfPseudorandom := by
  intro k hk ν hν
  exact ⟨gtMeasure_half hν.1, gtLF_half hν.2.1, gtCorr_half hν.1 hν.2.2⟩

noncomputable def gtLin {t : ℕ} {F : Type} [CommSemiring F]
    (a x : Fin t → F) : F := ∑ j, a j * x j

set_option maxHeartbeats 2000000 in
theorem gtLin_sub {F : Type} [CommRing F] {t : ℕ} (a x y : Fin t → F) :
    (∑ j, a j * (x j - y j)) = gtLin a x - gtLin a y := by
  simp [gtLin, mul_sub, Finset.sum_sub_distrib]

set_option maxHeartbeats 2000000 in
theorem gtSum_one_support {F : Type} [AddCommMonoid F] {t : ℕ}
    (f : Fin t → F) (j : Fin t) (h : ∀ i ≠ j, f i = 0) : (∑ i, f i) = f j := by
  exact Finset.sum_eq_single j (fun i _ hi => h i hi) (by simp)

set_option maxHeartbeats 2000000 in
theorem gtLin_update {F : Type} [CommRing F] {t : ℕ} (a x : Fin t → F) (j : Fin t) (z : F) :
    gtLin a (Function.update x j z) = gtLin a x + a j * (z - x j) := by
  have h := gtLin_sub a (Function.update x j z) x
  rw [gtSum_one_support _ j (fun i hi => by simp [Function.update_of_ne hi])] at h
  simp only [Function.update_self] at h
  linear_combination -h

set_option maxHeartbeats 2000000 in
theorem gtAvg_prod {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    gtAvg (α × β) f = gtAvg α (fun a => gtAvg β (fun b => f (a,b))) := by
  have h : (∑ a, (∑ b, f (a,b)) / (Fintype.card β : ℝ)) =
      (∑ a, ∑ b, f (a,b)) / (Fintype.card β : ℝ) := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  simp only [gtAvg, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, h, div_div]
  rw [mul_comm (Fintype.card α : ℝ) (Fintype.card β : ℝ)]

set_option maxHeartbeats 2000000 in
theorem gtAvg_nonneg {α : Type} [Fintype α] (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) : 0 ≤ gtAvg α f :=
  div_nonneg (Finset.sum_nonneg fun a _ => hf a) (by positivity)

set_option maxHeartbeats 2000000 in
theorem gtAvg_CS {α : Type} [Fintype α] (f g : α → ℝ) :
    (gtAvg α fun a => f a * g a)^2 ≤ (gtAvg α fun a => f a ^ 2) * (gtAvg α fun a => g a ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α) f g
  unfold gtAvg
  rw [div_pow, div_mul_div_comm, ← pow_two]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

def gtConsEquiv (α : Type) (d : ℕ) : (α × (Fin d → α)) ≃ (Fin (d + 1) → α) where
  toFun z := Fin.cons z.1 z.2
  invFun b := (b 0, Fin.tail b)
  left_inv _ := by simp
  right_inv := Fin.cons_self_tail

def gt72Join {α : Type} (B D : Setoid α) : Setoid α :=
  ⟨fun x y => B.r x y ∧ D.r x y,
    ⟨fun x => ⟨B.iseqv.refl x, D.iseqv.refl x⟩,
      fun h => ⟨B.iseqv.symm h.1, D.iseqv.symm h.2⟩,
      fun h h' => ⟨B.iseqv.trans h.1 h'.1, D.iseqv.trans h.2 h'.2⟩⟩⟩

def gt72Atom {α : Type} (B : Setoid α) (x : α) : Set α := {y | B.r x y}

noncomputable def gt72AtomCount {α : Type} [Fintype α] (B : Setoid α) : ℕ := by
  classical
  exact (Finset.univ.image (gt72Atom B)).card

def gt72Spec (N : gtPrimeMod) (k : ℕ) (ν : gtWeights) (C ε η : ℝ)
    (E : Set (ContinuousMap (gtDualInterval k) ℝ))
    (G : gtMod N → gtDualInterval k) (B : Setoid (gtMod N)) : Prop :=
  (∀ (D : Setoid (gtMod N)) x,
    |(G x : ℝ) - gtCondAvg N (gt72Join D B) (fun y => G y) x| ≤ ε) ∧
  (gt72AtomCount B : ℝ) ≤ C / ε ∧
  ∀ x : gtMod N, ∃ Ψ : ContinuousMap (gtDualInterval k) ℝ,
    Ψ ∈ E ∧ (∀ z, 0 ≤ Ψ z ∧ Ψ z ≤ 1) ∧
    (gtAvg (gtMod N) fun y => |gtIndic N (gt72Atom B x) y - Ψ (G y)| * (ν N y + 1)) ≤ C * η

def gt73Join {α ι : Type} (B : ι → Setoid α) : Setoid α :=
  ⟨fun x y => ∀ j, (B j).r x y,
    ⟨fun x j => (B j).iseqv.refl x,
      fun h j => (B j).iseqv.symm (h j),
      fun h h' j => (B j).iseqv.trans (h j) (h' j)⟩⟩

set_option maxHeartbeats 2000000 in
theorem gt73AtomCountJoin {α ι : Type} [Fintype α] [Fintype ι] (B : ι → Setoid α) :
    gt72AtomCount (gt73Join B) ≤ ∏ j, gt72AtomCount (B j) := by
  classical
  let S (j : ι) : Finset (Set α) := Finset.univ.image (gt72Atom (B j))
  let decode (A : ι → Set α) : Set α := {y | ∀ j, y ∈ A j}
  have hsub : (Finset.univ.image (gt72Atom (gt73Join B))) ⊆ (Fintype.piFinset S).image decode := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_image.2 ⟨fun j => gt72Atom (B j) y, Fintype.mem_piFinset.2 ?_, rfl⟩
    exact fun j => Finset.mem_image.2 ⟨y,hy,rfl⟩
  unfold gt72AtomCount
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [S, Fintype.card_piFinset]))

set_option maxHeartbeats 2000000 in
theorem gt73Atom_eq {α : Type} {B : Setoid α} {x y : α} (h : B.r x y) :
    gt72Atom B x = gt72Atom B y := by
  ext z
  exact ⟨fun H => B.iseqv.trans (B.iseqv.symm h) H, fun H => B.iseqv.trans h H⟩

set_option maxHeartbeats 2000000 in
theorem gt73AbsAvg {α : Type} [Fintype α] (f : α → ℝ) :
    |gtAvg α f| ≤ gtAvg α (fun x => |f x|) := by
  unfold gtAvg
  rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Fintype.card α)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

set_option maxHeartbeats 2000000 in
theorem gt73ProdApprox {ι : Type} (S : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) :
    |(∏ j ∈ S, f j) - (∏ j ∈ S, g j)| ≤ ∑ j ∈ S, |f j-g j| := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    let F := ∏ j ∈ S, f j
    let G := ∏ j ∈ S, g j
    have hF0 : 0 ≤ F := Finset.prod_nonneg (fun j _ => (hf j).1)
    have hF1 : F ≤ 1 := Finset.prod_le_one₀ (fun j _ => (hf j).1) (fun j _ => (hf j).2)
    have hT : f i * F - g i * G = (f i - g i)*F + g i*(F-G) := by ring
    change |f i * F - g i * G| ≤ _
    rw [hT]
    calc
      _ ≤ |(f i - g i)*F| + |g i*(F-G)| := abs_add_le _ _
      _ = |f i - g i| * F + g i * |F-G| := by rw [abs_mul, abs_mul, abs_of_nonneg hF0, abs_of_nonneg (hg i).1]
      _ ≤ |f i - g i| + ∑ j ∈ S, |f j-g j| := by
        apply add_le_add
        · exact mul_le_of_le_one_right (abs_nonneg _) hF1
        · exact (mul_le_of_le_one_left (abs_nonneg _) (hg i).2).trans ih

set_option maxHeartbeats 2000000 in
theorem gt73IndicJoin (N : gtPrimeMod) {ι : Type} [Fintype ι] (B : ι → Setoid (gtMod N)) (x y : gtMod N) :
    gtIndic N (gt72Atom (gt73Join B) x) y = ∏ j, gtIndic N (gt72Atom (B j) x) y := by
  classical
  by_cases h : ∀ j, (B j).r x y
  · have hyes : y ∈ gt72Atom (gt73Join B) x := h
    unfold gtIndic
    rw [ite_eq_left hyes]
    symm
    apply Finset.prod_eq_one
    intro i hi
    exact ite_eq_left (show y ∈ gt72Atom (B i) x from h i)
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have hno : y ∉ gt72Atom (gt73Join B) x := fun H => hi (H i)
    unfold gtIndic
    rw [ite_eq_right hno]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (show y ∉ gt72Atom (B i) x from hi))

set_option maxHeartbeats 2000000 in
theorem gt73IndicBounds (N : gtPrimeMod) (S : Set (gtMod N)) (y : gtMod N) :
    0 ≤ gtIndic N S y ∧ gtIndic N S y ≤ 1 := by
  classical unfold gtIndic; split_ifs <;> norm_num

set_option maxHeartbeats 2000000 in
theorem gt73CondAvgRatio (N : gtPrimeMod) (B : Setoid (gtMod N)) (f : gtMod N → ℝ) (x : gtMod N) :
    gtCondAvg N B f x = (gtAvg (gtMod N) fun y => f y * gtIndic N (gt72Atom B x) y) /
      (gtAvg (gtMod N) fun y => gtIndic N (gt72Atom B x) y) := by
  classical
  let S : Finset (gtMod N) := Finset.univ.filter (B.r x)
  have hsum (g : gtMod N → ℝ) : (∑ y, g y * gtIndic N (gt72Atom B x) y) = ∑ y ∈ S, g y := by
    rw [show S = Finset.univ.filter (B.r x) from rfl, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y hy
    by_cases h : B.r x y
    · have hh : y ∈ gt72Atom B x := h
      have H : gtIndic N (gt72Atom B x) y = 1 := ite_eq_left hh
      rw [H, ite_eq_left h, mul_one]
    · have hh : y ∉ gt72Atom B x := h
      have H : gtIndic N (gt72Atom B x) y = 0 := ite_eq_right hh
      rw [H, ite_eq_right h, mul_zero]
  have hf := hsum f
  have hc : (∑ y, gtIndic N (gt72Atom B x) y) = S.card := by
    simpa only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] using hsum (fun _ => 1)
  have hp : (Fintype.card (gtMod N) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (gtMod N) ≠ 0)
  unfold gtAvg
  rw [hf,hc]
  change (∑ y ∈ S, f y) / (S.card : ℝ) = _
  exact (div_div_div_cancel_right₀ hp _ _).symm

noncomputable def gt73CompEval (k K : ℕ) (j : Fin K) : ContinuousMap (Fin K → gtDualInterval k) (gtDualInterval k) :=
  ⟨fun x => x j, continuous_apply j⟩

noncomputable def gt73ProdCMap (k K : ℕ) (f : Fin K → ContinuousMap (gtDualInterval k) ℝ) :
    ContinuousMap (Fin K → gtDualInterval k) ℝ :=
  ∏ j, (f j).comp (gt73CompEval k K j)

set_option maxHeartbeats 2000000 in
theorem gt73ProdCMap_apply (k K : ℕ) (f : Fin K → ContinuousMap (gtDualInterval k) ℝ)
    (x : Fin K → gtDualInterval k) : gt73ProdCMap k K f x = ∏ j, f j (x j) := by
  simp [gt73ProdCMap, gt73CompEval, ContinuousMap.prod_apply]

set_option maxHeartbeats 2000000 in
theorem gt73ProdCompact (k K : ℕ) (E : Set (ContinuousMap (gtDualInterval k) ℝ)) (hE : IsCompact E) :
    IsCompact (gt73ProdCMap k K '' Set.pi Set.univ (fun _ => E)) := by
  let _ : CompactSpace (gtDualInterval k) := isCompact_iff_compactSpace.mp (by unfold gtDualInterval; exact isCompact_Icc)
  apply (isCompact_univ_pi fun _ => hE).image
  unfold gt73ProdCMap
  apply continuous_finsetProd _
  intro j hj
  exact (ContinuousMap.continuous_precomp (gt73CompEval k K j)).comp (continuous_apply j)

set_option maxHeartbeats 2000000 in
theorem gt73Clip (k : ℕ) (u : ℝ) (h : u ∈ gtDualInterval k) : (gtClip k u : ℝ) = u := by
  change -gtDualRange k ≤ u ∧ u ≤ gtDualRange k at h
  change max (-gtDualRange k) (min u (gtDualRange k)) = u
  rw [min_eq_left h.2,max_eq_right h.1]

set_option maxHeartbeats 2000000 in
theorem gt73SmallAtomUnion (N : gtPrimeMod) (B : Setoid (gtMod N)) (w : gtMod N → ℝ)
    (hw : ∀ y, 0 ≤ w y) (β : ℝ) (hβ : 0 ≤ β) :
    let Ω : Set (gtMod N) := {x | (gtAvg (gtMod N) fun y => w y * gtIndic N (gt72Atom B x) y) ≤ β}
    gtMeasurable N B Ω ∧ (gtAvg (gtMod N) fun y => w y * gtIndic N Ω y) ≤ gt72AtomCount B * β := by
  classical
  let U : Finset (Set (gtMod N)) := Finset.univ.image (gt72Atom B)
  let A : Finset (Set (gtMod N)) := U.filter (fun S => (gtAvg (gtMod N) fun y => w y * gtIndic N S y) ≤ β)
  let Ω : Set (gtMod N) := {x | (gtAvg (gtMod N) fun y => w y * gtIndic N (gt72Atom B x) y) ≤ β}
  change gtMeasurable N B Ω ∧ _
  refine ⟨?_, ?_⟩
  · intro x y h
    change (gtAvg (gtMod N) fun z => w z * gtIndic N (gt72Atom B x) z) ≤ β ↔
      (gtAvg (gtMod N) fun z => w z * gtIndic N (gt72Atom B y) z) ≤ β
    rw [gt73Atom_eq h]
  · have hpoint (y : gtMod N) : w y * gtIndic N Ω y ≤ ∑ S ∈ A, w y * gtIndic N S y := by
      have hnn (S : Set (gtMod N)) : 0 ≤ w y * gtIndic N S y := mul_nonneg (hw y) (gt73IndicBounds N S y).1
      classical
      by_cases hy : y ∈ Ω
      · have hy' : gt72Atom B y ∈ A := Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩, hy⟩
        have H := Finset.single_le_sum (fun S hS => hnn S) hy'
        have hb : y ∈ gt72Atom B y := B.iseqv.refl _
        change w y * (if y ∈ Ω then 1 else 0) ≤ _
        rw [ite_eq_left hy]
        have hc : gtIndic N (gt72Atom B y) y = 1 := ite_eq_left hb
        simpa only [hc] using H
      · change w y * (if y ∈ Ω then 1 else 0) ≤ _
        rw [ite_eq_right hy, mul_zero]
        exact Finset.sum_nonneg fun S _ => hnn S
    apply (gtAvg_mono hpoint).trans
    rw [gtAvg_sum]
    calc
      _ ≤ ∑ S ∈ A, β := Finset.sum_le_sum fun S hS => (Finset.mem_filter.mp hS).2
      _ = (A.card : ℝ) * β := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ U)) hβ

def gtProp73 : Prop :=
  ∀ (k K : ℕ), 3 ≤ k → 1 ≤ K → ∀ (C ε : ℝ), 0 < C → 0 < ε → ε < 1 →
    ∃ η₀ C' : ℝ, 0 < η₀ ∧ η₀ ≤ 1 / 2 ∧ 0 < C' ∧
      ∀ η : ℝ, 0 < η → η < η₀ →
        ∀ E : Set (ContinuousMap (gtDualInterval k) ℝ), IsCompact E →
        ∀ ν : gtWeights, gtPseudorandom ν k → ∀ᶠ N in gtPrimeLimit,
          ∀ (F : Fin K → gtMod N → ℝ), (∀ j x, |F j x| ≤ ν N x + 1) →
            ∀ (B : Fin K → Setoid (gtMod N)),
              (∀ j, gt72Spec N k ν C ε η E (fun x => gtClip k (gtDual N (k - 1) (F j) x)) (B j)) →
                let D := gt73Join B
                (∀ j x, |gtDual N (k - 1) (F j) x -
                  gtCondAvg N D (gtDual N (k - 1) (F j)) x| ≤ ε) ∧
                ∃ Ω : Set (gtMod N), gtMeasurable N D Ω ∧
                  (gtAvg (gtMod N) fun x => (ν N x + 1) * gtIndic N Ω x) ≤ C' * Real.sqrt η ∧
                  (∀ x, |(1 - gtIndic N Ω x) * gtCondAvg N D (fun y => ν N y - 1) x| ≤ C' * Real.sqrt η)

set_option maxHeartbeats 2000000 in
theorem gt73MaybeEmptyCondBound (N : gtPrimeMod) (D : Setoid (gtMod N))
    (ν : gtMod N → ℝ) (η A C' : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (hA : 0 < A) (hC' : 2 ≤ C')
    (hcorr : ∀ x, |(gtAvg (gtMod N) fun y => (ν y - 1) * gtIndic N (gt72Atom D x) y)| ≤ A * η) :
    let Ω : Set (gtMod N) := {x | (gtAvg (gtMod N) fun y =>
      (ν y + 1) * gtIndic N (gt72Atom D x) y) ≤ 2 * A * Real.sqrt η}
    ∀ x : gtMod N, |(1 - gtIndic N Ω x) * gtCondAvg N D (fun y => ν y - 1) x| ≤ C' * Real.sqrt η := by
  classical
  let Ω : Set (gtMod N) := {x | (gtAvg (gtMod N) fun y =>
      (ν y + 1) * gtIndic N (gt72Atom D x) y) ≤ 2 * A * Real.sqrt η}
  change ∀ x : gtMod N, |(1 - gtIndic N Ω x) * gtCondAvg N D (fun y => ν y - 1) x| ≤ C' * Real.sqrt η
  intro x
  have hs0 : 0 < Real.sqrt η := Real.sqrt_pos.2 hη
  have hs1 : Real.sqrt η ≤ 1 := (Real.sqrt_le_one).2 hη1
  have hsq : Real.sqrt η * Real.sqrt η = η := Real.mul_self_sqrt hη.le
  have hηs : η ≤ Real.sqrt η := by
    calc
      η = Real.sqrt η * Real.sqrt η := hsq.symm
      _ ≤ Real.sqrt η := mul_le_of_le_one_right hs0.le hs1
  by_cases hx : x ∈ Ω
  · have H : gtIndic N Ω x = 1 := ite_eq_left hx
    rw [H, sub_self, zero_mul, abs_zero]
    positivity
  · have H : gtIndic N Ω x = 0 := ite_eq_right hx
    rw [H, sub_zero, one_mul, gt73CondAvgRatio]
    let r := gtAvg (gtMod N) (fun y => (ν y - 1) * gtIndic N (gt72Atom D x) y)
    let p := gtAvg (gtMod N) (fun y => gtIndic N (gt72Atom D x) y)
    change |r / p| ≤ C' * Real.sqrt η
    have hm : 2 * A * Real.sqrt η < (gtAvg (gtMod N) fun y => (ν y + 1) * gtIndic N (gt72Atom D x) y) := lt_of_not_ge hx
    have hmass : (gtAvg (gtMod N) fun y => (ν y + 1) * gtIndic N (gt72Atom D x) y) = r + 2*p := by
      have hpw (y : gtMod N) : (ν y + 1)*gtIndic N (gt72Atom D x) y =
          (ν y - 1)*gtIndic N (gt72Atom D x) y + 2*gtIndic N (gt72Atom D x) y := by ring
      simp only [hpw]
      rw [gtAvg_add, gtAvg_mul]
    rw [hmass] at hm
    have hbound : |r| ≤ A * η := hcorr x
    have hrs : r ≤ A * Real.sqrt η :=
      (le_abs_self r).trans (hbound.trans (mul_le_mul_of_nonneg_left hηs hA.le))
    have hp : A * Real.sqrt η / 2 ≤ p := by linarith
    have hp0 : 0 < p := (by positivity : 0 < A * Real.sqrt η / 2).trans_le hp
    rw [abs_div, abs_of_pos hp0]
    apply (div_le_iff₀ hp0).2
    calc
      _ ≤ A * η := hbound
      _ = A * (Real.sqrt η * Real.sqrt η) := congrArg (fun t => A*t) hsq.symm
      _ = (2 * Real.sqrt η) * (A * Real.sqrt η / 2) := by ring
      _ ≤ (2 * Real.sqrt η) * p := mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' hs0.le) hp0.le


set_option maxHeartbeats 2000000 in
theorem gt73_of_uniform_dual_tests (h62 : gtProp62) : gtProp73 := by
  classical
  intro k K hk hK C ε hC hε hε1
  let A := 1 + (K : ℝ) * C
  let U := (C / ε)^K
  let C' := 2 + U*(2*A)
  have hA : 0 < A := by dsimp [A]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hC' : 2 ≤ C' := by dsimp [C']; have H := mul_nonneg hU (by positivity : 0 ≤ 2*A); linarith
  refine ⟨1 / 2, C', by norm_num, le_rfl, by linarith, ?_⟩
  intro η hη hη0 E hE ν hν
  let E' := gt73ProdCMap k K '' Set.pi Set.univ (fun _ => E)
  have hE' : IsCompact E' := gt73ProdCompact k K E hE
  have hev := (h62 k K hk hK ν hν).2 E' hE' η hη
  filter_upwards [hev] with N hN
  intro F hF B hB
  obtain ⟨hRange, hTest⟩ := hN F hF
  let D := gt73Join B
  let H (j : Fin K) (x : gtMod N) := gtDual N (k - 1) (F j) x
  let G (j : Fin K) (x : gtMod N) := gtClip k (H j x)
  let w (x : gtMod N) := ν N x + 1
  have hw (x : gtMod N) : 0 ≤ w x := by dsimp [w]; linarith [hν.1.1 N x]
  have hG (j : Fin K) (x : gtMod N) : (G j x : ℝ) = H j x := gt73Clip k _ (hRange j x)
  have hnear (j : Fin K) (x : gtMod N) : |H j x - gtCondAvg N D (H j) x| ≤ ε := by
    have hDj : gt72Join D (B j) = D := by
      apply Setoid.ext
      intro y z
      change (D.r y z ∧ (B j).r y z) ↔ D.r y z
      exact ⟨And.left, fun h => ⟨h,h j⟩⟩
    have HH := (hB j).1 D x
    change |(G j x : ℝ) - gtCondAvg N (gt72Join D (B j)) (fun y => (G j y : ℝ)) x| ≤ ε at HH
    simpa only [hDj,hG] using HH
  have hcount : (gt72AtomCount D : ℝ) ≤ U := by
    have HH := gt73AtomCountJoin B
    have HH' : (gt72AtomCount D : ℝ) ≤ ∏ j, (gt72AtomCount (B j) : ℝ) := by exact_mod_cast HH
    apply HH'.trans
    calc
      _ ≤ ∏ _j : Fin K, C / ε := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => (hB j).2.1)
      _ = U := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, U]
  have hCorr (x : gtMod N) :
      |(gtAvg (gtMod N) fun y => (ν N y - 1)*gtIndic N (gt72Atom D x) y)| ≤ A * η := by
    have hspec (j : Fin K) := (hB j).2.2 x
    choose ψ hψ using hspec
    let Ψ := gt73ProdCMap k K ψ
    have hmem : Ψ ∈ E' := ⟨ψ, fun j _ => (hψ j).1, rfl⟩
    let p (y : gtMod N) := Ψ (fun j => G j y)
    let a (y : gtMod N) := gtIndic N (gt72Atom D x) y
    have htest : |(gtAvg (gtMod N) fun y => (ν N y - 1)*p y)| < η := hTest Ψ hmem
    have hpoint (y : gtMod N) : |a y-p y| * w y ≤
        ∑ j, |gtIndic N (gt72Atom (B j) x) y - ψ j (G j y)| * w y := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (hw y)
      dsimp [a,p]
      rw [gt73IndicJoin, gt73ProdCMap_apply]
      exact gt73ProdApprox _ _ _ (fun j => gt73IndicBounds N _ y) (fun j => (hψ j).2.1 (G j y))
    have herr : (gtAvg (gtMod N) fun y => |a y-p y| * w y) ≤ (K : ℝ) * (C*η) := by
      apply (gtAvg_mono hpoint).trans
      rw [gtAvg_sum]
      calc
        _ ≤ ∑ _j : Fin K, C*η := Finset.sum_le_sum fun j _ => (hψ j).2.2
        _ = _ := by simp [nsmul_eq_mul]
    have hres : |(gtAvg (gtMod N) fun y => (ν N y - 1)*(a y-p y))| ≤ (K : ℝ) * (C*η) := by
      apply (gt73AbsAvg _).trans
      apply (gtAvg_mono ?_).trans herr
      intro y
      rw [abs_mul,mul_comm]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      dsimp [w]
      exact abs_le.2 ⟨by linarith [hν.1.1 N y], by linarith⟩
    have Hsum (y : gtMod N) : (ν N y - 1)*a y = (ν N y-1)*(a y - p y)+(ν N y-1)*p y := by ring
    change |(gtAvg (gtMod N) fun y => (ν N y - 1)*a y)| ≤ _
    simp only [Hsum]
    rw [gtAvg_add]
    apply (abs_add_le _ _).trans ((add_le_add hres htest.le).trans ?_)
    dsimp [A]
    ring_nf
    exact le_rfl
  let Ω : Set (gtMod N) := {x | (gtAvg (gtMod N) fun y => w y * gtIndic N (gt72Atom D x) y) ≤ 2*A*Real.sqrt η}
  obtain ⟨hMeas,hMass⟩ := gt73SmallAtomUnion N D w hw (2*A*Real.sqrt η) (by positivity)
  have hη1 : η ≤ 1 := by linarith
  refine ⟨hnear, Ω, hMeas, ?_, gt73MaybeEmptyCondBound N D (ν N) η A C' hη hη1 hA hC' hCorr⟩
  refine hMass.trans ((mul_le_mul_of_nonneg_right hcount (by positivity)).trans ?_)
  dsimp [C']
  nlinarith [Real.sqrt_nonneg η]

set_option maxHeartbeats 2000000 in
theorem gtAvg_affine_uniform (N : gtPrimeMod) {t : ℕ} (a : Fin t → gtMod N) (c : gtMod N)
    (j : Fin t) (hj : a j ≠ 0) (f : gtMod N → ℝ) :
    (gtAvg (Fin t → gtMod N) fun x => f (gtLin a x + c)) = gtAvg (gtMod N) f := by
  classical
  let θ := fun x : Fin t → gtMod N => gtLin a x + c
  let fix := fun y : Fin t → gtMod N => Function.update y j (y j + (y j - θ y) / a j)
  have hfix (y : Fin t → gtMod N) : θ (fix y) = y j := by
    dsimp only [θ, fix]
    rw [gtLin_update]
    field_simp
    ring
  let E : (Fin t → gtMod N) ≃ (Fin t → gtMod N) := {
    toFun x := Function.update x j (θ x)
    invFun := fix
    left_inv x := by
      have H : θ (Function.update x j (θ x)) = θ x + a j * (θ x - x j) := by
        dsimp only [θ]
        rw [gtLin_update]
        ring
      funext i
      by_cases hi : i = j
      · subst i
        dsimp [fix]
        rw [Function.update_self, Function.update_self, H]
        field_simp
        ring
      · simp [fix, Function.update_of_ne hi]
    right_inv y := by
      funext i
      by_cases hi : i = j
      · subst i
        simpa only [Function.update_self] using hfix y
      · simp [fix, Function.update_of_ne hi] }
  have hEq := gtAvg_equiv E (fun y => f (y j))
  simp only [E, Equiv.coe_fn_mk, Function.update_self] at hEq
  rw [hEq, ← gtAvg_equiv (Equiv.funSplitAt j (gtMod N)).symm]
  have hf (z : gtMod N × ({i : Fin t // i ≠ j} → gtMod N)) :
      f ((Equiv.funSplitAt j (gtMod N)).symm z j) = f z.1 := by
    exact congrArg f (congrArg Prod.fst ((Equiv.funSplitAt j (gtMod N)).apply_symm_apply z))
  simp only [hf]
  rw [gtAvg_prod (fun z : gtMod N × ({i : Fin t // i ≠ j} → gtMod N) => f z.1)]
  simp only [gtAvg_const]

set_option maxHeartbeats 2000000 in
theorem gtAvg_pow_family {α : Type} [Fintype α] (f : α → ℝ) (d : ℕ) :
    (gtAvg (Fin d → α) fun x => ∏ i, f (x i)) = (gtAvg α f)^d := by
  classical
  induction d with
  | zero => simp [gtAvg_const]
  | succ d ih =>
    rw [← gtAvg_equiv (gtConsEquiv α d)]
    have hf (z : α × (Fin d → α)) : (∏ i, f (gtConsEquiv α d z i)) = f z.1 * ∏ j, f (z.2 j) := by
      rw [Fin.prod_univ_succ]
      rfl
    simp only [hf]
    rw [gtAvg_prod (fun z : α × (Fin d → α) => f z.1 * ∏ j, f (z.2 j))]
    simp_rw [gtAvg_mul, ih, mul_comm (f _) ((gtAvg α f)^d)]
    rw [gtAvg_mul, pow_succ]

noncomputable def gt73CubeMass (N : gtPrimeMod) (d : ℕ) (f : gtMod N → ℝ) : ℝ :=
  gtAvg (gtMod N × (Fin d → gtMod N)) fun xh => ∏ ω : Fin d → Bool,
    f (gtCubePoint N xh.1 xh.2 ω)

set_option maxHeartbeats 2000000 in
theorem gt73AvgProd {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    gtAvg (α × β) f = gtAvg α (fun x => gtAvg β (fun y => f (x,y))) := by
  simp only [gtAvg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div]
  rw [mul_comm (Fintype.card α : ℝ) (Fintype.card β : ℝ)]

set_option maxHeartbeats 2000000 in
theorem gt73AvgSq {α : Type} [Fintype α] (f : α → ℝ) :
    (gtAvg (α × α) fun xy => f xy.1 * f xy.2) = gtAvg α f ^ 2 := by
  rw [gt73AvgProd]
  have h (x : α) : (gtAvg α fun y => f x * f y) = f x * gtAvg α f := gtAvg_mul f _
  simp only [h, pow_two]
  simpa only [mul_comm (gtAvg α f)] using gtAvg_mul f (gtAvg α f)

set_option maxHeartbeats 2000000 in
theorem gt73CubeSplit (N : gtPrimeMod) (d : ℕ) (f : gtMod N → ℝ) (x : gtMod N)
    (h : Fin (d+1) → gtMod N) :
    (∏ ω : Fin (d+1) → Bool, f (gtCubePoint N x h ω)) =
      (∏ ω : Fin d → Bool, f (gtCubePoint N x (Fin.tail h) ω)) *
      (∏ ω : Fin d → Bool, f (gtCubePoint N (x+h 0) (Fin.tail h) ω)) := by
  classical
  let e : Bool × (Fin d → Bool) ≃ (Fin (d+1) → Bool) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun ω => (ω 0,Fin.tail ω)
      left_inv := by rintro ⟨b,ω⟩; simp
      right_inv := by intro ω; exact Fin.cons_self_tail ω }
  have hl (b : Bool) (ω : Fin d → Bool) :
      gtCubePoint N x h (Fin.cons b ω) = gtCubePoint N (x + if b then h 0 else 0) (Fin.tail h) ω := by
    unfold gtCubePoint
    rw [Fin.sum_univ_succ]
    simp only [Fin.tail, Fin.cons_zero, Fin.cons_succ]
    rw [add_assoc]
  rw [← e.prod_comp (fun ω => f (gtCubePoint N x h ω)), Fintype.prod_prod_type]
  simp [e, hl, mul_comm]

set_option maxHeartbeats 2000000 in
theorem gt73CubeMass_succ (N : gtPrimeMod) (d : ℕ) (f : gtMod N → ℝ) :
    gt73CubeMass N (d+1) f = (gtAvg (Fin d → gtMod N) fun h =>
      (gtAvg (gtMod N) fun x => ∏ ω : Fin d → Bool, f (gtCubePoint N x h ω)) ^ 2) := by
  classical
  let F := gtMod N
  let H := Fin d → F
  let g (h : H) (x : F) := ∏ ω : Fin d → Bool, f (gtCubePoint N x h ω)
  let e : F × (Fin (d+1) → F) ≃ H × (F × F) :=
    { toFun := fun p => (Fin.tail p.2, p.1, p.1 + p.2 0)
      invFun := fun hxy => (hxy.2.1,Fin.cons (hxy.2.2 - hxy.2.1) hxy.1)
      left_inv := by rintro ⟨x,h⟩; simp [add_sub_cancel_left, Fin.cons_self_tail]
      right_inv := by rintro ⟨h,x,y⟩; simp }
  have hcomp (p : F × (Fin (d+1) → F)) :
      (∏ ω : Fin (d+1) → Bool, f (gtCubePoint N p.1 p.2 ω)) = g (e p).1 (e p).2.1 * g (e p).1 (e p).2.2 :=
    gt73CubeSplit N d f p.1 p.2
  unfold gt73CubeMass
  simp only [hcomp]
  rw [gtAvg_equiv e (fun hxy : H × (F × F) => g hxy.1 hxy.2.1 * g hxy.1 hxy.2.2), gt73AvgProd]
  have hh (h : H) : (gtAvg (F × F) fun xy => g h xy.1 * g h xy.2) = gtAvg F (g h)^2 := gt73AvgSq (g h)
  simp only [hh]
  rfl

set_option maxHeartbeats 2000000 in
theorem gt73GowersNonneg (N : gtPrimeMod) (d : ℕ) (hd : 1 ≤ d) (f : gtMod N → ℝ) :
    0 ≤ gt73CubeMass N d f := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [gt73CubeMass_succ]
  unfold gtAvg
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

set_option maxHeartbeats 2000000 in
theorem gt73CubeMass_scale (N : gtPrimeMod) (d : ℕ) (c : ℝ) (f : gtMod N → ℝ) :
    gt73CubeMass N d (fun x => c*f x) = c^(2^d : ℕ) * gt73CubeMass N d f := by
  classical
  unfold gt73CubeMass
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  rw [gtAvg_mul]

set_option maxHeartbeats 2000000 in
theorem gt73Gowers_scale (N : gtPrimeMod) (d : ℕ) (hd : 1 ≤ d) (c : ℝ) (hc : 0 ≤ c) (f : gtMod N → ℝ) :
    gtGowers N d (fun x => c*f x) = c*gtGowers N d f := by
  change gt73CubeMass N d (fun x => c*f x) ^ (1/(2:ℝ)^d) = c * (gt73CubeMass N d f ^ (1/(2:ℝ)^d))
  rw [gt73CubeMass_scale, Real.mul_rpow (by positivity) (gt73GowersNonneg N d hd f)]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc]
  simp [div_eq_mul_inv]

set_option maxHeartbeats 2000000 in
theorem gt73AvgOneTerm {α : Type} [Fintype α] [Nonempty α] {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) (x : α) : f x / Fintype.card α ≤ gtAvg α f := by
  unfold gtAvg
  exact div_le_div_of_nonneg_right (Finset.single_le_sum (fun y _ => hf y) (Finset.mem_univ x)) (by positivity)

set_option maxHeartbeats 2000000 in
theorem gt73CubeMass_pointwise (N : gtPrimeMod) (d : ℕ) (hd : 1 ≤ d) (f : gtMod N → ℝ) (x : gtMod N) :
    ((|f x|^(2^d : ℕ) / (N.val : ℝ))^2) / (N.val : ℝ)^d ≤ gt73CubeMass N (d+1) f := by
  rw [gt73CubeMass_succ]
  let F := gtMod N
  let H := Fin d → F
  have hpow (y : F) : f y^(2^d : ℕ) = |f y|^(2^d : ℕ) := by
    have h0 : Even (2^d : ℕ) := even_two.pow_of_ne_zero (by omega)
    exact (h0.pow_abs _).symm
  have hcard : (Fintype.card F : ℝ) = N.val := by simp [F,gtMod,ZMod.card]
  have hn : (0 : ℝ) < N.val := by exact_mod_cast N.property.pos
  have hX : |f x|^(2^d : ℕ) / (N.val : ℝ) ≤ gtAvg F (fun y => f y^(2^d : ℕ)) := by
    rw [← hcard, ← hpow]
    exact gt73AvgOneTerm (fun y => by rw [hpow]; positivity) x
  let P (h : H) := (gtAvg F fun y => ∏ ω : Fin d → Bool, f (gtCubePoint N y h ω)) ^ 2
  have hp0 : P (fun _ => 0) = (gtAvg F fun y => f y^(2^d : ℕ))^2 := by
    dsimp [P]
    simp [gtCubePoint, Finset.prod_const]
  have hcardH : (Fintype.card H : ℝ) = (N.val : ℝ)^d := by simp [H,F,gtMod,ZMod.card]
  change ((|f x|^(2^d : ℕ) / (N.val : ℝ))^2) / (N.val : ℝ)^d ≤ gtAvg H P
  apply (div_le_div_of_nonneg_right (c := (N.val : ℝ)^d) ?_ (by positivity)).trans
    (by rw [← hcardH]; exact gt73AvgOneTerm (fun z => sq_nonneg _) (fun _ => 0))
  change (|f x|^(2^d : ℕ) / (N.val : ℝ))^2 ≤ P (fun _ => 0)
  rw [hp0]
  exact pow_le_pow_left₀ (by positivity) hX 2

set_option maxHeartbeats 2000000 in
theorem gt73Gowers_eq_zero_iff (N : gtPrimeMod) (d : ℕ) (hd : 2 ≤ d) (f : gtMod N → ℝ) :
    gtGowers N d f = 0 ↔ f = 0 := by
  have hN : (0 : ℝ) < N.val := by exact_mod_cast N.property.pos
  constructor
  · intro h
    have hnonneg := gt73GowersNonneg N d (by omega) f
    have hn : gt73CubeMass N d f = 0 := by
      by_contra hm
      have hp := Real.rpow_pos_of_pos (lt_of_le_of_ne hnonneg (Ne.symm hm)) (1/(2:ℝ)^d)
      change gt73CubeMass N d f ^ (1/(2:ℝ)^d) = 0 at h
      linarith
    funext x
    obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have H := gt73CubeMass_pointwise N e (by omega) f x
    rw [hn] at H
    by_contra hf
    change f x ≠ 0 at hf
    have HH : 0 < ( (|f x|^(2^e:ℕ)/(N.val:ℝ))^2 ) / (N.val:ℝ)^e := by positivity
    linarith
  · rintro rfl
    have hh : (∏ ω : Fin d → Bool, (0 : ℝ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (fun _ => false)) rfl
    simp [gtGowers,gtAvg,hh]

set_option maxHeartbeats 2000000 in
theorem gt73Gowers_unit_bound (N : gtPrimeMod) (d : ℕ) (hd : 2 ≤ d) (f : gtMod N → ℝ)
    (hf : gtGowers N d f ≤ 1) (x : gtMod N) :
    |f x| ≤ 1 + (N.val : ℝ)*((N.val : ℝ)^(d-1)+1) := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  let n : ℝ := N.val
  have hn : 0 < n := by dsimp [n]; exact_mod_cast N.property.pos
  have hy : gt73CubeMass N (e+1) f ≤ 1 := by
    by_contra! h
    exact (not_lt_of_ge hf) (Real.one_lt_rpow h (by positivity))
  let a := |f x|^(2^e : ℕ)
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hs : (a/n)^2 ≤ n^e := by
    have h := (gt73CubeMass_pointwise N e (by omega) f x).trans hy
    have H := (div_le_iff₀ (show 0 < n^e by positivity)).1 h
    simpa only [one_mul] using H
  have hs' : a / n ≤ n^e + 1 := by
    nlinarith only [hs,sq_nonneg (a/n-1),show 0 ≤ n^e by positivity]
  have ha : a ≤ n*(n^e+1) := by simpa only [mul_comm] using (div_le_iff₀ hn).1 hs'
  change |f x| ≤ 1 + n*(n^e+1)
  by_cases h : |f x| ≤ 1
  · have hn' : 0 ≤ n*(n^e+1) := by positivity
    exact h.trans (by linarith)
  · have H : |f x| ≤ a := le_self_pow₀ (by linarith) (by positivity)
    linarith [H,ha]

set_option maxHeartbeats 2000000 in
theorem gt73DualSetBdd (N : gtPrimeMod) (d : ℕ) (hd : 2 ≤ d) (G : gtMod N → ℝ) :
    BddAbove {r | ∃ f : gtMod N → ℝ, gtGowers N d f ≤ 1 ∧ r = |gtInner N f G|} := by
  let C := 1 + (N.val : ℝ)*((N.val : ℝ)^(d-1)+1)
  refine ⟨C * gtAvg (gtMod N) (fun y => |G y|), ?_⟩
  rintro y ⟨f,hf,rfl⟩
  unfold gtInner
  apply (gt73AbsAvg _).trans
  have hh : (gtAvg (gtMod N) fun y => C * |G y|) = C * gtAvg (gtMod N) (fun y => |G y|) := gtAvg_mul _ C
  rw [← hh]
  apply gtAvg_mono
  intro x
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (gt73Gowers_unit_bound N d hd f hf x) (abs_nonneg _)

set_option maxHeartbeats 2000000 in
theorem gt73GowersPairing (N : gtPrimeMod) (d : ℕ) (hd : 2 ≤ d) (f G : gtMod N → ℝ) :
    |gtInner N f G| ≤ gtGowers N d f * gtDualNorm N d G := by
  let u := gtGowers N d f
  have hu : 0 ≤ u := Real.rpow_nonneg (gt73GowersNonneg N d (by omega) f) _
  by_cases h : u = 0
  · have hf : f = 0 := (gt73Gowers_eq_zero_iff N d hd f).1 h
    change |gtInner N f G| ≤ u * _
    rw [hf,h]
    simp [gtInner,gtAvg]
  · have hu' : 0 < u := lt_of_le_of_ne hu (Ne.symm h)
    let fs (x : gtMod N) := u⁻¹ * f x
    have hn : gtGowers N d fs ≤ 1 := by
      rw [show fs = (fun x => u⁻¹ * f x) from rfl, gt73Gowers_scale N d (by omega) _ (by positivity)]
      change u⁻¹ * u ≤ 1
      rw [inv_mul_cancel₀ h]
    have H : |gtInner N fs G| ≤ gtDualNorm N d G :=
      le_csSup (gt73DualSetBdd N d hd G) ⟨fs,hn,rfl⟩
    have HH : gtInner N fs G = u⁻¹ * gtInner N f G := by
      unfold gtInner
      simpa only [fs,mul_assoc] using gtAvg_mul (fun x => f x * G x) u⁻¹
    rw [HH, abs_mul, abs_of_nonneg (by positivity : 0 ≤ u⁻¹), ← div_eq_inv_mul] at H
    exact (by simpa only [mul_comm] using (div_le_iff₀ hu').1 H)

noncomputable def gt61Point (N : gtPrimeMod) {ι : Type} [Fintype ι]
    (x : gtMod N) (h : ι → gtMod N) (ω : ι → Bool) : gtMod N :=
  x + ∑ i, if ω i then h i else 0

noncomputable def gt61Cube (N : gtPrimeMod) {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : (ι → Bool) → gtMod N → ℝ) : ℝ :=
  gtAvg (gtMod N × (ι → gtMod N)) fun xh => ∏ ω, F ω (gt61Point N xh.1 xh.2 ω)

def gt61Mirror (N : gtPrimeMod) {ι : Type} [DecidableEq ι]
    (F : (ι → Bool) → gtMod N → ℝ) (i : ι) (b : Bool) : (ι → Bool) → gtMod N → ℝ :=
  fun ω => F (Function.update ω i b)

set_option maxHeartbeats 2000000 in
theorem gt61SumSplit {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (i : ι) (f : ι → M) : (∑ j, f j) = f i + ∑ j : {j // j ≠ i}, f j := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.erase i : Finset ι) (fun _ => by simp) f]
  rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ i)]

noncomputable def gt61Slice (N : gtPrimeMod) {ι : Type} [Fintype ι] [DecidableEq ι]
    (i : ι) (F : (ι → Bool) → gtMod N → ℝ) (b : Bool) (h : {j // j ≠ i} → gtMod N)
    (x : gtMod N) : ℝ :=
  ∏ ω : {j // j ≠ i} → Bool, F ((Equiv.funSplitAt i Bool).symm (b,ω)) (gt61Point N x h ω)

def gt61SplitArgs (N : gtPrimeMod) {ι : Type} [DecidableEq ι] (i : ι) :
    gtMod N × (ι → gtMod N) ≃ ({j // j ≠ i} → gtMod N) × (gtMod N × gtMod N) where
  toFun z := (fun j => z.2 j, z.1, z.1 + z.2 i)
  invFun v := (v.2.1, (Equiv.funSplitAt i (gtMod N)).symm (v.2.2 - v.2.1,v.1))
  left_inv z := by
    apply Prod.ext
    · rfl
    · change (Equiv.funSplitAt i (gtMod N)).symm (z.1 + z.2 i - z.1,fun j => z.2 j) = z.2
      rw [add_sub_cancel_left]
      exact (Equiv.funSplitAt i (gtMod N)).symm_apply_apply _
  right_inv v := by
    let h := (Equiv.funSplitAt i (gtMod N)).symm (v.2.2-v.2.1,v.1)
    have H : (h i, fun j : {j : ι // j ≠ i} => h j) = (v.2.2-v.2.1,v.1) :=
      (Equiv.funSplitAt i (gtMod N)).apply_symm_apply _
    apply Prod.ext (congrArg Prod.snd H)
    apply Prod.ext
    · rfl
    · change v.2.1 + h i = v.2.2
      have H' : h i = v.2.2-v.2.1 := congrArg Prod.fst H
      rw [H']
      abel

set_option maxHeartbeats 2000000 in
theorem gt61PointSplit (N : gtPrimeMod) {ι : Type} [Fintype ι] [DecidableEq ι]
    (i : ι) (x t : gtMod N) (h : {j // j ≠ i} → gtMod N) (b : Bool) (ω : {j // j ≠ i} → Bool) :
    gt61Point N x ((Equiv.funSplitAt i (gtMod N)).symm (t,h)) ((Equiv.funSplitAt i Bool).symm (b,ω)) =
      gt61Point N (x + if b then t else 0) h ω := by
  let h' := (Equiv.funSplitAt i (gtMod N)).symm (t,h)
  let ω' := (Equiv.funSplitAt i Bool).symm (b,ω)
  have H : (h' i,fun j : {j : ι // j ≠ i} => h' j) = (t,h) :=
    (Equiv.funSplitAt i (gtMod N)).apply_symm_apply _
  have O : (ω' i,fun j : {j : ι // j ≠ i} => ω' j) = (b,ω) := (Equiv.funSplitAt i Bool).apply_symm_apply _
  have HH (j : {j : ι // j ≠ i}) : h' j = h j := congrFun (congrArg Prod.snd H) j
  have OO (j : {j : ι // j ≠ i}) : ω' j = ω j := congrFun (congrArg Prod.snd O) j
  have H0 : h' i = t := congrArg Prod.fst H
  have O0 : ω' i = b := congrArg Prod.fst O
  change x + (∑ j, if ω' j then h' j else 0) = (x+ (if b then t else 0)) + ∑ j, if ω j then h j else 0
  rw [gt61SumSplit i, H0, O0]
  simp only [HH,OO,add_assoc]

set_option maxHeartbeats 2000000 in
theorem gt61SliceAvg (N : gtPrimeMod) {ι : Type} [Fintype ι] [DecidableEq ι]
    (i : ι) (F : (ι → Bool) → gtMod N → ℝ) :
    gt61Cube N F = gtAvg ({j // j ≠ i} → gtMod N) (fun h =>
      (gtAvg (gtMod N) (gt61Slice N i F false h)) * (gtAvg (gtMod N) (gt61Slice N i F true h))) := by
  classical
  let X := gtMod N
  let H := {j // j ≠ i} → X
  let e := gt61SplitArgs N i
  have Harg (z : H × (X × X)) :
      (∏ σ, F σ (gt61Point N (e.symm z).1 (e.symm z).2 σ)) =
        (gt61Slice N i F false z.1 z.2.1) * (gt61Slice N i F true z.1 z.2.2) := by
    rw [← (Equiv.funSplitAt i Bool).symm.prod_comp (fun σ => F σ (gt61Point N (e.symm z).1 (e.symm z).2 σ)),
      Fintype.prod_prod_type]
    have hp (b : Bool) (ω : {j // j ≠ i} → Bool) :
        gt61Point N (e.symm z).1 (e.symm z).2 ((Equiv.funSplitAt i Bool).symm (b,ω)) =
          gt61Point N (if b then z.2.2 else z.2.1) z.1 ω := by
      dsimp only [e,gt61SplitArgs,Equiv.coe_fn_symm_mk]
      rw [gt61PointSplit]
      cases b <;> simp
    simp [hp, gt61Slice, mul_comm]
  unfold gt61Cube
  rw [← gtAvg_equiv e.symm]
  simp only [Harg]
  rw [gtAvg_prod (fun z : H × (X × X) => gt61Slice N i F false z.1 z.2.1 * gt61Slice N i F true z.1 z.2.2)]
  have hs (h : H) : (gtAvg (X × X) fun xy => gt61Slice N i F false h xy.1 * gt61Slice N i F true h xy.2) =
      gtAvg X (gt61Slice N i F false h) * gtAvg X (gt61Slice N i F true h) := by
    rw [gtAvg_prod]
    simp_rw [gtAvg_mul, mul_comm (gt61Slice N i F false h _), gtAvg_mul]
    rw [mul_comm]
  simp only [hs]
  rfl

set_option maxHeartbeats 2000000 in
theorem gt61MirrorSlice (N : gtPrimeMod) {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : (ι → Bool) → gtMod N → ℝ) (i : ι) (b c : Bool) (h : {j // j ≠ i} → gtMod N) :
    gt61Slice N i (gt61Mirror N F i b) c h = gt61Slice N i F b h := by
  funext x
  unfold gt61Slice gt61Mirror
  apply Finset.prod_congr rfl
  intro ω hω
  congr 2
  let e := Equiv.funSplitAt i Bool
  change Function.update (e.symm (c,ω)) i b = e.symm (b,ω)
  apply e.injective
  rw [e.apply_symm_apply]
  apply Prod.ext
  · change Function.update (e.symm (c,ω)) i b i = b
    exact Function.update_self _ _ _
  · funext j
    change Function.update (e.symm (c,ω)) i b j = ω j
    rw [Function.update_of_ne j.property]
    exact congrFun (congrArg Prod.snd (e.apply_symm_apply (c,ω))) _

set_option maxHeartbeats 2000000 in
theorem gt61Cube_mirror_CS (N : gtPrimeMod) {ι : Type} [Fintype ι] [DecidableEq ι]
    (i : ι) (F : (ι → Bool) → gtMod N → ℝ) :
    |gt61Cube N F| ^ 2 ≤ gt61Cube N (gt61Mirror N F i false) * gt61Cube N (gt61Mirror N F i true) := by
  rw [sq_abs, gt61SliceAvg N i F, gt61SliceAvg N i (gt61Mirror N F i false), gt61SliceAvg N i (gt61Mirror N F i true)]
  simp only [gt61MirrorSlice, ← pow_two]
  exact gtAvg_CS _ _

noncomputable def gt61Family (N : gtPrimeMod) {ι : Type} [DecidableEq ι] (S : Finset ι)
    (g f : gtMod N → ℝ) : (ι → Bool) → gtMod N → ℝ := by
  classical
  exact fun ω => if ∀ j, j ∉ S → ω j = false then g else f

set_option maxHeartbeats 2000000 in
theorem gt61Family_at_zero (N : gtPrimeMod) {ι : Type} [DecidableEq ι] (g f : gtMod N → ℝ) :
    gt61Family N (∅ : Finset ι) g f (fun _ => false) = g := by
  simp [gt61Family]

set_option maxHeartbeats 2000000 in
theorem gt61Family_ne_zero (N : gtPrimeMod) {ι : Type} [DecidableEq ι]
    (g f : gtMod N → ℝ) (ω : ι → Bool) (hω : ω ≠ fun _ => false) : gt61Family N ∅ g f ω = f := by
  classical
  have H : ¬ ∀ j, j ∉ (∅ : Finset ι) → ω j = false := by
    intro h
    apply hω
    funext j
    exact h j (by simp)
  simp only [gt61Family,H,ite_false]

set_option maxHeartbeats 2000000 in
theorem gt61Family_all (N : gtPrimeMod) {ι : Type} [Fintype ι] [DecidableEq ι] (g f : gtMod N → ℝ) :
    gt61Family N (Finset.univ : Finset ι) g f = fun _ => g := by
  funext ω
  have H : ∀ j : ι, j ∉ (Finset.univ : Finset ι) → ω j = false := by simp
  unfold gt61Family
  exact ite_eq_left H

set_option maxHeartbeats 2000000 in
theorem gt61MirrorFamily_false (N : gtPrimeMod) {ι : Type} [DecidableEq ι] (S : Finset ι) (i : ι)
    (g f : gtMod N → ℝ) : gt61Mirror N (gt61Family N S g f) i false = gt61Family N (insert i S) g f := by
  classical
  funext ω
  unfold gt61Mirror gt61Family
  have H : (∀ j, j ∉ S → Function.update ω i false j = false) ↔ (∀ j, j ∉ insert i S → ω j = false) := by
    constructor
    · intro h j hj
      have ⟨hne,hS⟩ : j ≠ i ∧ j ∉ S := by simpa only [Finset.mem_insert, not_or] using hj
      simpa only [Function.update_of_ne hne] using h j hS
    · intro h j hj
      by_cases he : j = i
      · subst j; exact Function.update_self _ _ _
      · rw [Function.update_of_ne he]
        exact h j (by simpa only [Finset.mem_insert, not_or] using And.intro he hj)
  simp only [H]

set_option maxHeartbeats 2000000 in
theorem gt61MirrorFamily_true (N : gtPrimeMod) {ι : Type} [DecidableEq ι] {S : Finset ι} {i : ι} (hi : i ∉ S)
    (g f : gtMod N → ℝ) : gt61Mirror N (gt61Family N S g f) i true = fun _ => f := by
  classical
  funext ω
  have H : ¬ (∀ j, j ∉ S → Function.update ω i true j = false) := by
    intro h
    simpa only [Function.update_self, Bool.true_eq_false] using h i hi
  simp only [gt61Mirror,gt61Family,H,ite_false]

set_option maxHeartbeats 2000000 in
theorem gt61IterateCS (N : gtPrimeMod) {ι : Type} [Fintype ι] [DecidableEq ι]
    (g f : gtMod N → ℝ) (hB : 0 ≤ gt61Cube N (fun _ : ι → Bool => f)) (S : Finset ι) :
    |gt61Cube N (gt61Family N (∅ : Finset ι) g f)| ^ (2^S.card : ℕ) ≤
      |gt61Cube N (gt61Family N S g f)| * (gt61Cube N (fun _ : ι → Bool => f)) ^ (2^S.card - 1 : ℕ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    let A := |gt61Cube N (gt61Family N (∅ : Finset ι) g f)|
    let B := gt61Cube N (fun _ : ι → Bool => f)
    let C := |gt61Cube N (gt61Family N S g f)|
    let D := |gt61Cube N (gt61Family N (insert i S) g f)|
    let p := 2^S.card
    have hp : 1 ≤ p := one_le_pow₀ (by norm_num)
    have H : C^2 ≤ D*B := by
      have hh := gt61Cube_mirror_CS N i (gt61Family N S g f)
      rw [gt61MirrorFamily_false,gt61MirrorFamily_true N hi] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hB)
    rw [Finset.card_insert_of_notMem hi,pow_succ]
    change A ^ (p*2) ≤ D * B ^ (p*2-1)
    calc
      _ = (A^p)^2 := pow_mul _ _ _
      _ ≤ (C*B^(p-1))^2 := pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) _) ih _
      _ = C^2 * B^((p-1)*2) := by rw [mul_pow,pow_mul]
      _ ≤ D*B * B^((p-1)*2) := mul_le_mul_of_nonneg_right H (pow_nonneg hB _)
      _ = _ := by
        have heq : (p-1)*2 + 1 = p*2-1 := by omega
        rw [mul_assoc, ← pow_succ', heq]

set_option maxHeartbeats 2000000 in
theorem gt61InnerCube (N : gtPrimeMod) (d : ℕ) (g f : gtMod N → ℝ) :
    gtInner N g (gtDual N d f) = gt61Cube N (gt61Family N (∅ : Finset (Fin d)) g f) := by
  classical
  let z : Fin d → Bool := fun _ => false
  have hp (x : gtMod N) (h : Fin d → gtMod N) :
      (∏ ω, gt61Family N (∅ : Finset (Fin d)) g f ω (gt61Point N x h ω)) =
        g x * ∏ ω ∈ Finset.univ.erase z, f (gtCubePoint N x h ω) := by
    let ψ (ω : Fin d → Bool) := gt61Family N (∅ : Finset (Fin d)) g f ω (gt61Point N x h ω)
    change (∏ ω, ψ ω) = _
    rw [← Finset.mul_prod_erase Finset.univ ψ (Finset.mem_univ z)]
    congr 1
    · simp [ψ,gt61Family_at_zero, z, gt61Point]
    · apply Finset.prod_congr rfl
      intro ω hω
      have H := (Finset.mem_erase.mp hω).1
      dsimp [ψ]
      rw [gt61Family_ne_zero N g f ω H]
      rfl
  unfold gtInner gt61Cube
  simp only [hp]
  rw [gtAvg_prod (fun xh : gtMod N × (Fin d → gtMod N) => g xh.1 * ∏ ω ∈ Finset.univ.erase z,
    f (gtCubePoint N xh.1 xh.2 ω))]
  simp only [gtAvg_mul, gtDual, z]

set_option maxHeartbeats 2000000 in
theorem gt61Mass_eq_power (N : gtPrimeMod) (d : ℕ) (hd : 1 ≤ d) (f : gtMod N → ℝ) :
    gt73CubeMass N d f = gtGowers N d f ^ (2^d : ℕ) := by
  symm
  change (gt73CubeMass N d f ^ (1/(2:ℝ)^d))^(2^d : ℕ) = _
  rw [← Real.rpow_natCast, ← Real.rpow_mul (gt73GowersNonneg N d hd f)]
  have H : (1/(2:ℝ)^d) * ((2^d : ℕ) : ℝ) = 1 := by push_cast; field_simp
  rw [H,Real.rpow_one]

set_option maxHeartbeats 2000000 in
theorem gt61InnerSelf (N : gtPrimeMod) (d : ℕ) (hd : 1 ≤ d) (f : gtMod N → ℝ) :
    gtInner N f (gtDual N d f) = gtGowers N d f ^ (2^d : ℕ) := by
  rw [gt61InnerCube]
  have h : gt61Family N (∅ : Finset (Fin d)) f f = fun _ => f := by
    funext ω; simp only [gt61Family, ite_self]
  rw [h]
  exact gt61Mass_eq_power N d hd f

set_option maxHeartbeats 2000000 in
theorem gt61SpecialCS (N : gtPrimeMod) (d : ℕ) (hd : 1 ≤ d) (g f : gtMod N → ℝ) :
    |gtInner N g (gtDual N d f)| ≤ gtGowers N d g * gtGowers N d f^(2^d-1 : ℕ) := by
  have hB := gt73GowersNonneg N d hd f
  have H := gt61IterateCS N g f hB (Finset.univ : Finset (Fin d))
  rw [gt61Family_all] at H
  simp only [← gt61InnerCube, Finset.card_univ,Fintype.card_fin] at H
  change |gtInner N g (gtDual N d f)|^(2^d : ℕ) ≤ |gt73CubeMass N d g| * (gt73CubeMass N d f)^(2^d-1 : ℕ) at H
  rw [abs_of_nonneg (gt73GowersNonneg N d hd g), gt61Mass_eq_power N d hd g, gt61Mass_eq_power N d hd f] at H
  rw [← pow_mul, Nat.mul_comm (2^d) (2^d-1), pow_mul, ← mul_pow] at H
  have hh (F : gtMod N → ℝ) : 0 ≤ gtGowers N d F := Real.rpow_nonneg (gt73GowersNonneg N d hd F) _
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (mul_nonneg (hh g) (pow_nonneg (hh f) _)) (by positivity)).mp H

set_option maxHeartbeats 2000000 in
theorem gt61DualSelf (N : gtPrimeMod) (d : ℕ) (hd : 2 ≤ d) (f : gtMod N → ℝ) :
    gtDualNorm N d (gtDual N d f) = gtGowers N d f ^ (2^d-1 : ℕ) := by
  let u := gtGowers N d f
  let n : ℕ := 2^d
  let G := gtDual N d f
  let V : Set ℝ := {r | ∃ g : gtMod N → ℝ, gtGowers N d g ≤ 1 ∧ r = |gtInner N g G|}
  have hu : 0 ≤ u := Real.rpow_nonneg (gt73GowersNonneg N d (by omega) f) _
  have hn : 2 ≤ n := by
    dsimp [n]
    exact (show (2:ℕ) ≤ 2^1 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hn' : 0 < n-1 := by omega
  have hz : (0 : ℝ) ∈ V := by
    refine ⟨0, ?_, ?_⟩
    · rw [(gt73Gowers_eq_zero_iff N d hd 0).mpr rfl]; norm_num
    · simp [gtInner,gtAvg]
  change sSup V = u^(n-1)
  apply le_antisymm
  · apply csSup_le ⟨0,hz⟩
    intro r hr
    obtain ⟨g,hg,rfl⟩ := hr
    exact (gt61SpecialCS N d (by omega) g f).trans (mul_le_of_le_one_left (pow_nonneg hu _) hg)
  · have hV : BddAbove V := gt73DualSetBdd N d hd G
    by_cases h : u = 0
    · rw [h,zero_pow hn'.ne']
      exact le_csSup hV hz
    · let g (x : gtMod N) := u⁻¹ * f x
      have hgp : gtGowers N d g = 1 := by
        rw [show g = (fun x => u⁻¹*f x) from rfl, gt73Gowers_scale N d (by omega) _ (inv_nonneg.mpr hu)]
        exact inv_mul_cancel₀ h
      have hscale : gtInner N g G = u⁻¹ * gtInner N f G := by
        unfold gtInner
        simpa only [g,mul_assoc] using gtAvg_mul (fun x => f x * G x) u⁻¹
      have hpow : u^n = u * u^(n-1) := by
        have H : n-1+1=n := by omega
        rw [← pow_succ',H]
      have hr : u^(n-1) = |gtInner N g G| := by
        rw [hscale,show gtInner N f G = u^n from gt61InnerSelf N d (by omega) f, hpow,
          ← mul_assoc,inv_mul_cancel₀ h,one_mul,abs_of_nonneg (pow_nonneg hu _)]
      exact le_csSup hV ⟨g,hgp.le,hr⟩

abbrev gt61ZeroFree (d : ℕ) : Type := {ω : Fin d → Bool // ω ≠ fun _ => false}

noncomputable def gt61Coeff (d : ℕ) (ω : gt61ZeroFree d) (j : Fin d) : ℚ := if ω.val j then 1 else 0

set_option maxHeartbeats 2000000 in
theorem gt61Coeff_ne (d : ℕ) (ω : gt61ZeroFree d) : ∃ j, gt61Coeff d ω j = 1 := by
  have H : ∃ j, ω.val j = true := by
    by_contra! h
    apply ω.property
    funext j
    exact Bool.eq_false_iff.mpr (h j)
  obtain ⟨j,hj⟩ := H
  exact ⟨j,by simp [gt61Coeff,hj]⟩

set_option maxHeartbeats 2000000 in
theorem gt61Coeff_nonparallel (d : ℕ) (ω ω' : gt61ZeroFree d) (hn : ω ≠ ω') (q : ℚ) :
    ∃ j, gt61Coeff d ω j ≠ q*gt61Coeff d ω' j := by
  by_contra! H
  obtain ⟨j,hj⟩ := gt61Coeff_ne d ω
  have H' := H j
  rw [hj] at H'
  have hp : ω'.val j = true := by
    cases he : ω'.val j
    · simp [gt61Coeff,he] at H'
    · rfl
  have hq : q = 1 := by simpa only [gt61Coeff,hp,ite_true,mul_one,eq_comm] using H'
  apply hn
  apply Subtype.ext
  funext t
  have ht := H t
  rw [hq,one_mul] at ht
  change (if ω.val t then (1 : ℚ) else 0) = (if ω'.val t then (1 : ℚ) else 0) at ht
  cases h : ω.val t <;> cases h' : ω'.val t <;> simp [h,h'] at ht ⊢


set_option maxHeartbeats 2000000 in
theorem gt61DualLFAvg (k : ℕ) (hk : 3 ≤ k) (ν : gtWeights) (hν : gtPseudorandom ν k)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N in gtPrimeLimit, ∀ x,
      |gtDual N (k-1) (ν N) x - 1| < ε := by
  classical
  let d := k-1
  let I := gt61ZeroFree d
  let _ : Fintype I := by dsimp [I,gt61ZeroFree]; infer_instance
  let m := Fintype.card I
  let e : Fin m ≃ I := (Fintype.equivFin I).symm
  let A : Fin m → Fin d → ℚ := fun i => gt61Coeff d (e i)
  have hm0 : m ≤ 2^d := by
    change Fintype.card {ω : Fin d → Bool // ω ≠ fun _ => false} ≤ 2^d
    simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using
      (Fintype.card_le_of_injective (Subtype.val : {ω : Fin d → Bool // ω ≠ fun _ => false} → Fin d → Bool)
        Subtype.val_injective)
  have hm : m ≤ k*2^(k-1) := hm0.trans (by dsimp [d]; exact Nat.le_mul_of_pos_left _ (by omega))
  have ht : d ≤ 3*k-4 := by dsimp [d]; omega
  have hA (i : Fin m) (j : Fin d) : (A i j).num.natAbs ≤ k ∧ (A i j).den ≤ k := by
    cases h : (e i).val j <;> simp [A,gt61Coeff,h] <;> omega
  have hrow (i : Fin m) : ∃ j, A i j ≠ 0 := by
    obtain ⟨j,hj⟩ := gt61Coeff_ne d (e i)
    exact ⟨j,by simp [A,hj]⟩
  have hpar (i i' : Fin m) (hi : i ≠ i') (q : ℚ) : ∃ j, A i j ≠ q*A i' j :=
    gt61Coeff_nonparallel d (e i) (e i') (fun h => hi (e.injective h)) q
  filter_upwards [hν.2.1 m d hm ht A hA hrow hpar ε hε] with N hN
  intro x
  have H := hN.2 (fun _ => x)
  have hs (h : Fin d → gtMod N) :
      (∏ i, ν N ((∑ j, (((A i j).num : gtMod N) / ((A i j).den : gtMod N)) * h j) + x)) =
        ∏ ω ∈ (Finset.univ : Finset (Fin d → Bool)).erase (fun _ => false), ν N (gtCubePoint N x h ω) := by
    rw [Finset.prod_subtype (p := fun ω : Fin d → Bool => ω ≠ fun _ => false) _ (fun _ => by simp),
      ← e.prod_comp (fun ω : I => ν N (gtCubePoint N x h ω.val))]
    apply Finset.prod_congr rfl
    intro i hi
    congr 1
    unfold gtCubePoint
    rw [add_comm x]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    cases he : (e i).val j <;> simp [A,gt61Coeff,he]
  simpa only [hs,gtDual,d] using H

set_option maxHeartbeats 2000000 in
theorem gt61DualAbsBound (k : ℕ) (hk : 3 ≤ k) (ν : gtWeights) (hν : gtPseudorandom ν k)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in gtPrimeLimit, ∀ (F : gtMod N → ℝ), (∀ x, |F x| ≤ ν N x + 1) → ∀ x,
      |gtDual N (k-1) F x| ≤ (2 : ℝ)^(2^(k-1)-1 : ℕ) + ε := by
  classical
  let d := k-1
  let c := (2:ℝ)^(2^d-1 : ℕ)
  have hc : 0 < c := by dsimp [c]; positivity
  let ν' : gtWeights := fun N x => (ν N x + 1)/2
  have hp : gtPseudorandom ν' k := gt_prove_HalfPseudorandom k hk ν hν
  filter_upwards [gt61DualLFAvg k hk ν' hp (ε/c) (by positivity)] with N hN
  intro F hF x
  let S : Finset (Fin d → Bool) := Finset.univ.erase (fun _ => false)
  have hSc : S.card = 2^d-1 := by
    rw [show S = Finset.univ.erase (fun _ : Fin d => false) from rfl, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  have hpnt (h : Fin d → gtMod N) : |∏ ω ∈ S, F (gtCubePoint N x h ω)| ≤
      c * ∏ ω ∈ S, ν' N (gtCubePoint N x h ω) := by
    have H (ω : Fin d → Bool) : |F (gtCubePoint N x h ω)| ≤ 2 * ν' N (gtCubePoint N x h ω) := by
      dsimp [ν']
      linarith [hF (gtCubePoint N x h ω)]
    calc
      _ = ∏ ω ∈ S, |F (gtCubePoint N x h ω)| := Finset.abs_prod _ _
      _ ≤ ∏ ω ∈ S, 2 * ν' N (gtCubePoint N x h ω) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => H j)
      _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const,hSc]
  have H := (abs_lt.mp (hN x)).2
  have hh : gtDual N d (ν' N) x ≤ 1+ε/c := by
    change gtDual N d (ν' N) x - 1 < ε/c at H
    linarith
  change |gtAvg (Fin d → gtMod N) (fun h => ∏ ω ∈ S, F (gtCubePoint N x h ω))| ≤ c + ε
  apply (gt73AbsAvg _).trans ((gtAvg_mono hpnt).trans ?_)
  rw [gtAvg_mul]
  calc
    _ = c*gtDual N d (ν' N) x := rfl
    _ ≤ c*(1+ε/c) := mul_le_mul_of_nonneg_left hh hc.le
    _ = _ := by field_simp

set_option maxHeartbeats 2000000 in
theorem gt_prove_DualEstimates : gtDualEstimates := by
  intro k hk ν hν
  exact ⟨fun N f => ⟨gt61InnerSelf N _ (by omega) f, gt61DualSelf N _ (by omega) f⟩,
    fun ε hε => gt61DualAbsBound k hk ν hν ε hε⟩

noncomputable def gt61Freeze (N : gtPrimeMod) {ι : Type} [DecidableEq ι]
    (F : (ι → Bool) → gtMod N → ℝ) (S T : Finset ι) : (ι → Bool) → gtMod N → ℝ :=
  fun ω => F (fun j => if j ∈ S then decide (j ∈ T) else ω j)

set_option maxHeartbeats 2000000 in
theorem gt61Freeze_mirror (N : gtPrimeMod) {ι : Type} [DecidableEq ι]
    (F : (ι → Bool) → gtMod N → ℝ) {S T : Finset ι} {i : ι} (hi : i ∉ S) (hT : T ⊆ S) (b : Bool) :
    gt61Freeze N (gt61Mirror N F i b) S T = gt61Freeze N F (insert i S) (if b then insert i T else T) := by
  funext ω
  unfold gt61Freeze gt61Mirror
  congr 1
  funext j
  by_cases hji : j = i
  · subst j
    have hTi : i ∉ T := fun h => hi (hT h)
    cases b <;> simp [hTi]
  · cases b <;> simp [Finset.mem_insert,hji]

set_option maxHeartbeats 2000000 in
theorem gt61GeneralIterate (N : gtPrimeMod) {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (F : (ι → Bool) → gtMod N → ℝ) :
    |gt61Cube N F| ^ (2^S.card : ℕ) ≤ ∏ T ∈ S.powerset, |gt61Cube N (gt61Freeze N F S T)| := by
  classical
  induction S using Finset.induction_on generalizing F with
  | empty =>
    have h : gt61Freeze N F (∅ : Finset ι) ∅ = F := by
      funext ω
      unfold gt61Freeze
      congr 1
    simp [h]
  | insert i S hi ih =>
    let F0 := gt61Mirror N F i false
    let F1 := gt61Mirror N F i true
    let V := |gt61Cube N F|
    let V0 := |gt61Cube N F0|
    let V1 := |gt61Cube N F1|
    let P := 2 ^ S.card
    have hCS : V^2 ≤ V0*V1 := by
      have H := gt61Cube_mirror_CS N i F
      apply H.trans
      change gt61Cube N F0 * gt61Cube N F1 ≤ |gt61Cube N F0| * |gt61Cube N F1|
      rw [← abs_mul]
      exact le_abs_self _
    have hp0 : V0^P ≤ ∏ T ∈ S.powerset, |gt61Cube N (gt61Freeze N F (insert i S) T)| := by
      apply (ih F0).trans
      apply le_of_eq
      apply Finset.prod_congr rfl
      intro T hT
      have h := gt61Freeze_mirror N F hi (Finset.mem_powerset.mp hT) false
      change |gt61Cube N (gt61Freeze N F0 S T)| = _
      rw [h]
      rfl
    have hp1 : V1^P ≤ ∏ T ∈ S.powerset, |gt61Cube N (gt61Freeze N F (insert i S) (insert i T))| := by
      apply (ih F1).trans
      apply le_of_eq
      apply Finset.prod_congr rfl
      intro T hT
      have h := gt61Freeze_mirror N F hi (Finset.mem_powerset.mp hT) true
      change |gt61Cube N (gt61Freeze N F1 S T)| = _
      rw [h]
      rfl
    rw [Finset.card_insert_of_notMem hi, pow_succ, Nat.mul_comm _ 2, pow_mul]
    change (V^2)^P ≤ _
    calc
      _ ≤ (V0*V1)^P := pow_le_pow_left₀ (sq_nonneg _) hCS _
      _ = V0^P * V1^P := mul_pow _ _ _
      _ ≤ (∏ T ∈ S.powerset, |gt61Cube N (gt61Freeze N F (insert i S) T)|) *
          (∏ T ∈ S.powerset, |gt61Cube N (gt61Freeze N F (insert i S) (insert i T))|) :=
        mul_le_mul hp0 hp1 (pow_nonneg (abs_nonneg _) _) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
      _ = _ := (Finset.prod_powerset_insert hi (fun T => |gt61Cube N (gt61Freeze N F (insert i S) T)|)).symm

def gt61BitsFinset (ι : Type) [Fintype ι] [DecidableEq ι] : (ι → Bool) ≃ Finset ι where
  toFun ω := Finset.univ.filter fun j => ω j
  invFun T j := decide (j ∈ T)
  left_inv ω := by funext j; cases h : ω j <;> simp [h]
  right_inv T := by ext j; simp

set_option maxHeartbeats 2000000 in
theorem gt61GeneralCS (N : gtPrimeMod) (d : ℕ) (hd : 1 ≤ d) (F : (Fin d → Bool) → gtMod N → ℝ) :
    |gt61Cube N F| ≤ ∏ ω, gtGowers N d (F ω) := by
  classical
  let U : Finset (Fin d) := Finset.univ
  let e := gt61BitsFinset (Fin d)
  have h := gt61GeneralIterate N U F
  have hh : U.powerset = (Finset.univ : Finset (Finset (Fin d))) := by
    ext T
    simp [U]
  have Hfreeze (T : Finset (Fin d)) : gt61Freeze N F U T = fun _ => F (e.symm T) := by
    funext ω
    unfold gt61Freeze
    dsimp [e,gt61BitsFinset,U]
    simp only [Finset.mem_univ,ite_true]
  have H (ω : Fin d → Bool) :
      |gt61Cube N (gt61Freeze N F U (e ω))| = gtGowers N d (F ω) ^ (2^d : ℕ) := by
    rw [Hfreeze, e.symm_apply_apply]
    change |gt73CubeMass N d (F ω)| = _
    rw [abs_of_nonneg (gt73GowersNonneg N d hd _), gt61Mass_eq_power N d hd]
  rw [hh,← e.prod_comp (fun T : Finset (Fin d) => |gt61Cube N (gt61Freeze N F U T)|)] at h
  simp only [H,U,Finset.card_univ,Fintype.card_fin,Finset.prod_pow] at h
  have hnn (ω : Fin d → Bool) : 0 ≤ gtGowers N d (F ω) := Real.rpow_nonneg (gt73GowersNonneg N d hd _) _
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (Finset.prod_nonneg fun ω _ => hnn ω) (by positivity)).mp h

set_option maxHeartbeats 2000000 in
theorem gt53CubeMass_pow (N : gtPrimeMod) (d : ℕ) (hd : 1 ≤ d) (f : gtMod N → ℝ) :
    gt73CubeMass N d f = gtGowers N d f ^ (2^d : ℕ) := by
  have h0 := gt73GowersNonneg N d hd f
  change _ = (gt73CubeMass N d f ^ (1/(2:ℝ)^d)) ^ (2^d : ℕ)
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  simp only [Nat.cast_pow, Nat.cast_ofNat, div_mul_cancel₀ _ (by positivity : (2:ℝ)^d ≠ 0), Real.rpow_one]

set_option maxHeartbeats 2000000 in
theorem gt63_shift_uniform (N : gtPrimeMod) {d : ℕ} (ω ω' : Fin d → Bool)
    (hne : ω ≠ ω') (F : gtMod N → ℝ) :
    (gtAvg (Fin d → gtMod N) fun h => F (gtCubePoint N 0 h ω - gtCubePoint N 0 h ω')) =
      gtAvg (gtMod N) F := by
  let a : Fin d → gtMod N := fun j => (if ω j then 1 else 0) - (if ω' j then 1 else 0)
  obtain ⟨j, hj⟩ : ∃ j, ω j ≠ ω' j := by
    by_contra! nh
    exact hne (funext nh)
  have ha : a j ≠ 0 := by
    dsimp [a]
    cases h : ω j <;> cases h' : ω' j <;> simp_all
  have hEq (h : Fin d → gtMod N) : gtCubePoint N 0 h ω - gtCubePoint N 0 h ω' = gtLin a h + 0 := by
    simp only [gtCubePoint, zero_add, add_zero, ← Finset.sum_sub_distrib, gtLin]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [a]
    cases ω i <;> cases ω' i <;> simp
  simp only [hEq]
  exact gtAvg_affine_uniform N a 0 j ha F

set_option maxHeartbeats 2000000 in
theorem gt63_corr_moment (k : ℕ) (hk : 3 ≤ k) (ν : gtWeights) (hν : gtPseudorandom ν k)
    (r : ℕ) (hr : 1 ≤ r) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in gtPrimeLimit,
      (gtAvg (Fin (k-1) → gtMod N) fun h => (gtAvg (gtMod N) fun y =>
        ∏ ω : Fin (k-1) → Bool, ν N (gtCubePoint N y h ω))^r) ≤ C := by
  classical
  let d := k - 1
  let m := 2 ^ d
  let W := Fin d → Bool
  let P := ↥(gtPairs m)
  have hm : 1 < m := by
    have h := Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) (show 2 ≤ d by dsimp [d]; omega)
    change (2 : ℕ)^2 ≤ m at h
    omega
  have hcard : Fintype.card W = m := by simp [W, m]
  let e : Fin m ≃ W := (Fintype.equivFinOfCardEq hcard).symm
  obtain ⟨τ, hτ₀, hτM, hτC⟩ := hν.2.2 m hm (by rfl)
  have hrℝ : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ : r ≠ 0 := by omega
  obtain ⟨C₀, hC₀, hCM⟩ := hτM (r : ℝ) hrℝ
  let D := (1 + (Fintype.card P : ℝ)) ^ r
  refine ⟨D * ((Fintype.card P : ℝ) * C₀) + 1, by dsimp [D]; positivity, ?_⟩
  filter_upwards [hCM, hτC] with N hM hC
  let A : (Fin d → gtMod N) → ℝ := fun h => gtAvg (gtMod N) fun y => ∏ ω : W, ν N (gtCubePoint N y h ω)
  let F : P → (Fin d → gtMod N) → ℝ := fun ij h =>
    τ N (gtCubePoint N 0 h (e ij.val.1) - gtCubePoint N 0 h (e ij.val.2))
  have hF (ij : P) (h : Fin d → gtMod N) : 0 ≤ F ij h := hτ₀ N _
  have hA (h : Fin d → gtMod N) : 0 ≤ A h := by
    exact gtAvg_nonneg _ fun y => Finset.prod_nonneg (fun w _ => hν.1.1 N _)
  have hB (h : Fin d → gtMod N) : A h ≤ ∑ ij : P, F ij h := by
    have hc := hC (fun i : Fin m => gtCubePoint N 0 h (e i))
    change (gtAvg (gtMod N) fun y => ∏ i : Fin m, ν N (y + gtCubePoint N 0 h (e i))) ≤
      ∑ ij ∈ gtPairs m, τ N (gtCubePoint N 0 h (e ij.1) - gtCubePoint N 0 h (e ij.2)) at hc
    have hprod (y : gtMod N) : (∏ i : Fin m, ν N (y + gtCubePoint N 0 h (e i))) =
        ∏ ω : W, ν N (gtCubePoint N y h ω) := by
      simpa only [gtCubePoint, zero_add] using e.prod_comp (fun w => ν N (gtCubePoint N y h w))
    simp only [hprod] at hc
    rw [← Finset.sum_coe_sort (gtPairs m) (fun ij => τ N (gtCubePoint N 0 h (e ij.1) - gtCubePoint N 0 h (e ij.2)))] at hc
    exact hc
  have hFM (ij : P) : (gtAvg (Fin d → gtMod N) fun h => (F ij h)^r) ≤ C₀ := by
    have hij : ij.val.1 ≠ ij.val.2 := ne_of_lt (Finset.mem_filter.mp ij.property).2
    have hu := gt63_shift_uniform N (e ij.val.1) (e ij.val.2) (fun h => hij (e.injective h))
      (fun x => (τ N x)^r)
    change (gtAvg (Fin d → gtMod N) fun h => (F ij h)^r) = gtAvg (gtMod N) (fun x => (τ N x)^r) at hu
    rw [hu]
    simpa only [Real.rpow_natCast] using hM
  have H := gtAvg_add_family_rpow 0 (r : ℝ) (by norm_num) (by positivity) F hF
  simp only [zero_add, Real.rpow_natCast, zero_pow hr₀] at H
  change (gtAvg (Fin d → gtMod N) fun h => (∑ ij : P, F ij h)^r) ≤
    D * ∑ ij : P, (gtAvg (Fin d → gtMod N) fun h => (F ij h)^r) at H
  have hsum : (∑ ij : P, (gtAvg (Fin d → gtMod N) fun h => (F ij h)^r)) ≤
      (Fintype.card P : ℝ) * C₀ := by
    calc
      _ ≤ ∑ _ : P, C₀ := Finset.sum_le_sum (fun ij _ => hFM ij)
      _ = _ := by simp [nsmul_eq_mul]
  have hD : 0 ≤ D := by dsimp [D]; positivity
  change (gtAvg (Fin d → gtMod N) fun h => (A h)^r) ≤ _
  calc
    _ ≤ gtAvg (Fin d → gtMod N) (fun h => (∑ ij : P, F ij h)^r) := gtAvg_mono (fun h => pow_le_pow_left₀ (hA h) (hB h) _)
    _ ≤ D * ∑ ij : P, (gtAvg (Fin d → gtMod N) fun h => (F ij h)^r) := H
    _ ≤ D * ((Fintype.card P : ℝ) * C₀) := mul_le_mul_of_nonneg_left hsum hD
    _ ≤ _ := le_add_of_nonneg_right zero_le_one

def gt63ProductBounds : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ ν : gtWeights, gtPseudorandom ν k → ∀ m : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in gtPrimeLimit, ∀ F : Fin m → gtMod N → ℝ,
      (∀ j x, |F j x| ≤ ν N x) → ∀ g : gtMod N → ℝ, gtGowers N (k-1) g ≤ 1 →
      |gtInner N g (fun x => ∏ j, gtDual N (k-1) (F j) x)| ≤ C

set_option maxHeartbeats 2000000 in
theorem gt63_prod_le_moment_sum {I : Type} [Fintype I] (q : ℕ) (hq : Fintype.card I ≤ q)
    (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) : ∏ i, f i ≤ 1 + ∑ i, (f i)^q := by
  classical
  let S := insert (1 : ℝ) (Finset.univ.image f)
  have hS : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let M := S.max' hS
  have hM : 1 ≤ M := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hMf (i : I) : f i ≤ M := Finset.le_max' _ _
    (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  calc
    _ ≤ ∏ _i : I, M := Finset.prod_le_prod₀ (fun i _ => hf i) (fun i _ => hMf i)
    _ = M ^ Fintype.card I := by simp
    _ ≤ M ^ q := pow_le_pow_right₀ hM hq
    _ ≤ 1 + ∑ i, (f i)^q := by
      have hMmem : M ∈ S := Finset.max'_mem _ _
      rcases Finset.mem_insert.mp hMmem with h1 | him
      · rw [h1, one_pow]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => pow_nonneg (hf i) q)
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp him
        rw [← hi]
        have hle : (f i)^q ≤ ∑ j, (f j)^q := Finset.single_le_sum
          (fun j (_ : j ∈ Finset.univ) => pow_nonneg (hf j) q) (Finset.mem_univ i)
        linarith

set_option maxHeartbeats 2000000 in
theorem gt63_monomial_of_product_bounds (h : gt63ProductBounds)
    (k : ℕ) (hk : 3 ≤ k) (ν : gtWeights) (hν : gtPseudorandom ν k)
    {K : ℕ} (s : Fin K → ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in gtPrimeLimit,
      ∀ F : Fin K → gtMod N → ℝ, (∀ j x, |F j x| ≤ ν N x) →
      ∀ g : gtMod N → ℝ, gtGowers N (k-1) g ≤ 1 →
        |gtInner N g (fun x => ∏ j, (gtDual N (k-1) (F j) x) ^ s j)| ≤ C := by
  classical
  let I := (Σ j : Fin K, Fin (s j))
  let m := Fintype.card I
  let e : Fin m ≃ I := (Fintype.equivFin I).symm
  obtain ⟨C, hC, hE⟩ := h k hk ν hν m
  refine ⟨C, hC, ?_⟩
  filter_upwards [hE] with N hN
  intro F hF g hg
  let FF : Fin m → gtMod N → ℝ := fun i => F (e i).1
  have hFF (x : gtMod N) : (∏ i, gtDual N (k-1) (FF i) x) =
      ∏ j, (gtDual N (k-1) (F j) x) ^ s j := by
    change (∏ i : Fin m, gtDual N (k-1) (F (e i).1) x) = _
    rw [e.prod_comp (fun j : I => gtDual N (k-1) (F j.1) x)]
    simp only [I, Fintype.prod_sigma, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hb := hN FF (fun i x => hF (e i).1 x) g hg
  simpa only [hFF] using hb

set_option maxHeartbeats 2000000 in
theorem gt63_zero_Gowers (N : gtPrimeMod) (d : ℕ) :
    gtGowers N d (fun _ => 0) = 0 := by
  classical
  have hprod : (∏ _ω : Fin d → Bool, (0 : ℝ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (fun _ => false)) rfl
  simp only [gtGowers, hprod, gtAvg_const, Real.zero_rpow (by positivity : 1 / (2 : ℝ)^d ≠ 0)]

set_option maxHeartbeats 2000000 in
theorem gt63_eval_inner (N : gtPrimeMod) (j : ℕ) {K : ℕ}
    (P : MvPolynomial (Fin K) ℝ) (F : Fin K → gtMod N → ℝ) (g : gtMod N → ℝ) :
    gtInner N g (fun x => MvPolynomial.eval (fun i => gtDual N j (F i) x) P) =
      ∑ s ∈ P.support, P.coeff s * gtInner N g (fun x => ∏ i, (gtDual N j (F i) x) ^ s i) := by
  classical
  simp only [gtInner, MvPolynomial.eval_eq', Finset.mul_sum, gtAvg_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← gtAvg_mul]
  apply congrArg (gtAvg (gtMod N))
  funext x
  ring

set_option maxHeartbeats 2000000 in
theorem gt63_Avg_exchange {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    (gtAvg α fun x => gtAvg β fun y => f x y) = gtAvg β (fun y => gtAvg α (fun x => f x y)) := by
  rw [← gtAvg_prod (fun z : α × β => f z.1 z.2), ← gtAvg_prod (fun z : β × α => f z.2 z.1)]
  exact gtAvg_equiv (Equiv.prodComm α β) (fun z => f z.2 z.1)

set_option maxHeartbeats 2000000 in
theorem gt63_Avg_PiProduct {α : Type} [Fintype α] {m : ℕ} (g : Fin m → α → ℝ) :
    (gtAvg (Fin m → α) fun x => ∏ i, g i (x i)) = ∏ i, gtAvg α (g i) := by
  classical
  induction m with
  | zero => simp [gtAvg_const]
  | succ m ih =>
    rw [← gtAvg_equiv (gtConsEquiv α m), Fin.prod_univ_succ]
    have hh (z : α × (Fin m → α)) : (∏ i, g i (gtConsEquiv α m z i)) =
        g 0 z.1 * ∏ j : Fin m, g j.succ (z.2 j) := by
      rw [Fin.prod_univ_succ]
      rfl
    simp only [hh]
    rw [gtAvg_prod (fun z : α × (Fin m → α) => g 0 z.1 * ∏ j : Fin m, g j.succ (z.2 j))]
    simp only [gtAvg_mul, ih]
    have e (x : α) : g 0 x * (∏ j : Fin m, gtAvg α (g j.succ)) =
        (∏ j : Fin m, gtAvg α (g j.succ)) * g 0 x := mul_comm _ _
    simp only [e, gtAvg_mul]
    exact mul_comm _ _

def gt63Zero (d : ℕ) : Fin d → Bool := fun _ => false

noncomputable def gt63Dot (N : gtPrimeMod) {d : ℕ} (ω : Fin d → Bool) (h : Fin d → gtMod N) :
    gtMod N := ∑ i, if ω i then h i else 0

set_option maxHeartbeats 2000000 in
theorem gt63Dot_add (N : gtPrimeMod) {d : ℕ} (ω : Fin d → Bool) (b h : Fin d → gtMod N) :
    gt63Dot N ω (b+h) = gt63Dot N ω b + gt63Dot N ω h := by
  unfold gt63Dot
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases ω j <;> simp

noncomputable def gt63CubeAvg (N : gtPrimeMod) {d : ℕ} (g : (Fin d → Bool) → gtMod N → ℝ) : ℝ :=
  gtAvg (gtMod N × (Fin d → gtMod N)) (fun xh => ∏ ω, g ω (gtCubePoint N xh.1 xh.2 ω))

noncomputable def gt63ShiftProd (N : gtPrimeMod) {d m : ℕ} (F : Fin m → gtMod N → ℝ)
    (H : Fin m → Fin d → gtMod N) (ω : Fin d → Bool) (x : gtMod N) : ℝ :=
  ∏ j, F j (x + gt63Dot N ω (H j))

noncomputable def gt63TestCube (N : gtPrimeMod) {d m : ℕ} (F : Fin m → gtMod N → ℝ)
    (H : Fin m → Fin d → gtMod N) (g : gtMod N → ℝ) (ω : Fin d → Bool) (x : gtMod N) : ℝ :=
  if ω = gt63Zero d then g x else gt63ShiftProd N F H ω x

set_option maxHeartbeats 2000000 in
theorem gt63_shifted_dual (N : gtPrimeMod) (d : ℕ) (F : gtMod N → ℝ) (x : gtMod N)
    (h : Fin d → gtMod N) : gtDual N d F x = (gtAvg (Fin d → gtMod N) fun b =>
      ∏ ω ∈ (Finset.univ : Finset (Fin d → Bool)).erase (gt63Zero d),
        F (gtCubePoint N x h ω + gt63Dot N ω b)) := by
  unfold gtDual
  rw [← gtAvg_equiv (Equiv.addRight h)]
  apply congrArg (gtAvg (Fin d → gtMod N))
  funext b
  apply Finset.prod_congr rfl
  intro ω _
  congr 1
  change x + gt63Dot N ω (b+h) = (x+gt63Dot N ω h)+gt63Dot N ω b
  rw [gt63Dot_add]
  abel

set_option maxHeartbeats 2000000 in
theorem gt63_cube_pairing_eq (N : gtPrimeMod) (d m : ℕ) (F : Fin m → gtMod N → ℝ) (g : gtMod N → ℝ) :
    gtInner N g (fun x => ∏ j, gtDual N d (F j) x) =
      gtAvg (Fin m → Fin d → gtMod N) (fun H => gt63CubeAvg N (gt63TestCube N F H g)) := by
  classical
  let U := (Finset.univ : Finset (Fin d → Bool)).erase (gt63Zero d)
  let T := gtMod N × (Fin d → gtMod N)
  let B := Fin m → Fin d → gtMod N
  let G := fun (z : T) (j : Fin m) (b : Fin d → gtMod N) =>
    ∏ ω ∈ U, F j (gtCubePoint N z.1 z.2 ω + gt63Dot N ω b)
  have hEq (z : T) (H : B) : g z.1 * (∏ j, G z j (H j)) =
      ∏ ω : Fin d → Bool, gt63TestCube N F H g ω (gtCubePoint N z.1 z.2 ω) := by
    have hP := Finset.mul_prod_erase (Finset.univ : Finset (Fin d → Bool))
      (fun ω => gt63TestCube N F H g ω (gtCubePoint N z.1 z.2 ω)) (Finset.mem_univ (gt63Zero d))
    rw [← hP]
    have hz : gtCubePoint N z.1 z.2 (gt63Zero d) = z.1 := by simp [gtCubePoint, gt63Zero]
    simp only [gt63TestCube, ite_true, hz, G, gt63ShiftProd]
    rw [Finset.prod_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro ω hω
    rw [ite_eq_right (Finset.mem_erase.mp hω).1]
  calc
    _ = gtAvg T (fun z => g z.1 * ∏ j, gtDual N d (F j) z.1) := by
      rw [gtAvg_prod (fun z : T => g z.1 * ∏ j, gtDual N d (F j) z.1)]
      simp only [gtInner, gtAvg_const]
    _ = gtAvg T (fun z => g z.1 * ∏ j, gtAvg (Fin d → gtMod N) (G z j)) := by
      have hd (z : T) (j : Fin m) : gtDual N d (F j) z.1 = gtAvg (Fin d → gtMod N) (G z j) :=
        gt63_shifted_dual N d (F j) z.1 z.2
      simp only [hd]
    _ = gtAvg T (fun z => gtAvg B (fun H => g z.1 * ∏ j, G z j (H j))) := by
      simp only [gtAvg_mul]
      apply congrArg (gtAvg T)
      funext z
      exact congrArg (fun v => g z.1 * v) (gt63_Avg_PiProduct (G z)).symm
    _ = _ := by
      rw [gt63_Avg_exchange]
      simp only [hEq, gt63CubeAvg]
      rfl

set_option maxHeartbeats 2000000 in
theorem gt63_prod_le_moments {ι : Type} [DecidableEq ι] (S : Finset ι) (D : ℕ)
    (hD : S.card ≤ D) (g : ι → ℝ) (hg : ∀ j ∈ S, 0 ≤ g j) :
    (∏ j ∈ S, g j) ≤ 1 + ∑ j ∈ S, g j ^ D := by
  classical
  have hCD : Fintype.card ↥S ≤ D := by simpa using hD
  have H := gt63_prod_le_moment_sum D hCD (fun i : ↥S => g i.val) (fun i => hg _ i.property)
  rw [← Finset.prod_coe_sort (s := S) g, ← Finset.sum_coe_sort (s := S) (fun i => g i ^ D)]
  exact H

noncomputable def gt63CubeCorrelation (N : gtPrimeMod) {d : ℕ} (ν : gtMod N → ℝ)
    (h : Fin d → gtMod N) : ℝ := gtAvg (gtMod N) fun y => ∏ w : Fin d → Bool, ν (gtCubePoint N y h w)

set_option maxHeartbeats 2000000 in
theorem gt63_moment_at_vertex (N : gtPrimeMod) (d m : ℕ) (ν : gtMod N → ℝ) (hν : ∀ x, 0 ≤ ν x)
    (F : Fin m → gtMod N → ℝ) (hF : ∀ j x, |F j x| ≤ ν x)
    (ω : Fin d → Bool) (hω : ω ≠ gt63Zero d) :
    (gtAvg (Fin m → Fin d → gtMod N) (fun H => gt73CubeMass N d (gt63ShiftProd N F H ω))) ≤
      gtAvg (Fin d → gtMod N) (fun h => (gt63CubeCorrelation N ν h)^m) := by
  classical
  let T := gtMod N × (Fin d → gtMod N)
  let B := Fin m → Fin d → gtMod N
  let L := fun (z : T) (b : Fin d → gtMod N) =>
    ∏ w : Fin d → Bool, ν (gtCubePoint N z.1 z.2 w + gt63Dot N ω b)
  have hp (z : T) (H : B) :
      (∏ w : Fin d → Bool, gt63ShiftProd N F H ω (gtCubePoint N z.1 z.2 w)) ≤ ∏ j, L z (H j) := by
    calc
      _ ≤ |∏ w : Fin d → Bool, gt63ShiftProd N F H ω (gtCubePoint N z.1 z.2 w)| := le_abs_self _
      _ = ∏ w : Fin d → Bool, ∏ j, |F j (gtCubePoint N z.1 z.2 w + gt63Dot N ω (H j))| := by
        simp only [gt63ShiftProd, Finset.abs_prod]
      _ ≤ ∏ w : Fin d → Bool, ∏ j, ν (gtCubePoint N z.1 z.2 w + gt63Dot N ω (H j)) := by
        apply Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg (fun _ _ => abs_nonneg _))
        intro w _
        exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => hF _ _)
      _ = _ := by unfold L; rw [Finset.prod_comm]
  have hl (z : T) : gtAvg (Fin d → gtMod N) (L z) = gt63CubeCorrelation N ν z.2 := by
    let R := fun u : gtMod N => ∏ w : Fin d → Bool, ν (gtCubePoint N (z.1+u) z.2 w)
    have he (b : Fin d → gtMod N) : L z b = R (gt63Dot N ω b) := by
      unfold L R
      apply Finset.prod_congr rfl
      intro w _
      congr 1
      simp only [gtCubePoint]
      abel
    rw [show L z = (fun b => R (gt63Dot N ω b)) from funext he]
    have huv := gt63_shift_uniform N ω (gt63Zero d) hω R
    have hz (b : Fin d → gtMod N) : gtCubePoint N 0 b ω - gtCubePoint N 0 b (gt63Zero d) = gt63Dot N ω b := by
      simp [gt63Dot, gtCubePoint, gt63Zero]
    simp only [hz] at huv
    rw [huv]
    exact gtAvg_equiv (Equiv.addLeft z.1) (fun x => ∏ w : Fin d → Bool, ν (gtCubePoint N x z.2 w))
  calc
    _ = gtAvg T (fun z => gtAvg B (fun H => ∏ w : Fin d → Bool,
      gt63ShiftProd N F H ω (gtCubePoint N z.1 z.2 w))) := by
        unfold gt73CubeMass
        exact gt63_Avg_exchange (fun (H : B) (z : T) => ∏ w : Fin d → Bool,
          gt63ShiftProd N F H ω (gtCubePoint N z.1 z.2 w))
    _ ≤ gtAvg T (fun z => gtAvg B (fun H => ∏ j, L z (H j))) :=
        gtAvg_mono fun z => gtAvg_mono fun H => hp z H
    _ = gtAvg T (fun z => (gt63CubeCorrelation N ν z.2)^m) := by
        simp only [B, gtAvg_pow_family, hl]
    _ = _ := by
        rw [gtAvg_prod (fun z : T => (gt63CubeCorrelation N ν z.2)^m)]
        simp only [gtAvg_const]

set_option maxHeartbeats 2000000 in
theorem gt63_corr_moment_all (k : ℕ) (hk : 3 ≤ k) (ν : gtWeights) (hν : gtPseudorandom ν k)
    (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in gtPrimeLimit,
      (gtAvg (Fin (k-1) → gtMod N) fun h => (gt63CubeCorrelation N (ν N) h)^m) ≤ C := by
  cases m with
  | zero => exact ⟨1,by norm_num,Filter.Eventually.of_forall fun N => by simp [gtAvg_const]⟩
  | succ r => exact gt63_corr_moment k hk ν hν (r+1) (by omega)

set_option maxHeartbeats 2000000 in
theorem gt63_product_bounds : gt63ProductBounds := by
  classical
  intro k hk ν hν m
  let d := k-1
  have hd : 1 ≤ d := by dsimp [d]; omega
  let D := 2^d
  let Ω := Fin d → Bool
  let U : Finset Ω := Finset.univ.erase (gt63Zero d)
  have hcard : U.card ≤ D := by simpa [Ω,D] using U.card_le_univ
  obtain ⟨C,hC,h⟩ := gt63_corr_moment_all k hk ν hν m
  refine ⟨1 + (U.card : ℝ)*C,by positivity,?_⟩
  filter_upwards [h] with N hN
  intro F hF g hg
  let B := Fin m → Fin d → gtMod N
  let Q : B → Ω → ℝ := fun H ω => gtGowers N d (gt63ShiftProd N F H ω)
  have hQ (H : B) (ω : Ω) : 0 ≤ Q H ω := Real.rpow_nonneg (gt73GowersNonneg N d hd _) _
  have hm (ω : Ω) (hω : ω ∈ U) : (gtAvg B fun H => Q H ω ^ D) ≤ C := by
    have he (H : B) : Q H ω ^ D = gt73CubeMass N d (gt63ShiftProd N F H ω) :=
      (gt53CubeMass_pow N d hd _).symm
    rw [show (fun H => Q H ω ^ D) = (fun H => gt73CubeMass N d (gt63ShiftProd N F H ω)) from funext he]
    exact (gt63_moment_at_vertex N d m (ν N) (hν.1.1 N) F hF ω (Finset.mem_erase.mp hω).1).trans hN
  have hp (H : B) : |gt63CubeAvg N (gt63TestCube N F H g)| ≤ 1 + ∑ ω ∈ U, (Q H ω)^D := by
    have HCS : |gt63CubeAvg N (gt63TestCube N F H g)| ≤ ∏ ω : Ω, gtGowers N d (gt63TestCube N F H g ω) :=
      gt61GeneralCS N d hd _
    have he := Finset.mul_prod_erase (Finset.univ : Finset Ω)
      (fun ω => gtGowers N d (gt63TestCube N F H g ω)) (Finset.mem_univ (gt63Zero d))
    rw [← he] at HCS
    have h0 : gt63TestCube N F H g (gt63Zero d) = g := by
      funext x
      simp [gt63TestCube]
    have hq (ω : Ω) (hω : ω ∈ U) : gtGowers N d (gt63TestCube N F H g ω) = Q H ω := by
      have H := (Finset.mem_erase.mp hω).1
      apply congrArg (gtGowers N d)
      funext x
      simp [gt63TestCube, H]
    rw [h0, Finset.prod_congr rfl hq] at HCS
    refine HCS.trans ?_
    refine (mul_le_mul_of_nonneg_right hg (Finset.prod_nonneg fun i _ => hQ H i)).trans ?_
    rw [one_mul]
    exact gt63_prod_le_moments U D hcard (Q H) (fun i _ => hQ H i)
  rw [gt63_cube_pairing_eq]
  calc
    _ ≤ gtAvg B (fun H => |gt63CubeAvg N (gt63TestCube N F H g)|) := gt73AbsAvg _
    _ ≤ gtAvg B (fun H => 1 + ∑ ω ∈ U, Q H ω ^ D) := gtAvg_mono hp
    _ = 1 + ∑ ω ∈ U, gtAvg B (fun H => Q H ω ^ D) := by rw [gtAvg_add, gtAvg_const, gtAvg_sum]
    _ ≤ 1 + (U.card : ℝ)*C := by
      apply add_le_add le_rfl
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hm

noncomputable def gt62Projection (k K : ℕ) (j : Fin K) : ContinuousMap (Fin K → gtDualInterval k) ℝ :=
  ⟨fun x => (x j : ℝ), continuous_subtype_val.comp (continuous_apply j)⟩

noncomputable def gt62PolyMap (k K : ℕ) :
    MvPolynomial (Fin K) ℝ →ₐ[ℝ] ContinuousMap (Fin K → gtDualInterval k) ℝ :=
  MvPolynomial.aeval (gt62Projection k K)

set_option maxHeartbeats 2000000 in
theorem gt62PolyMap_apply (k K : ℕ) (P : MvPolynomial (Fin K) ℝ) (x : Fin K → gtDualInterval k) :
    gt62PolyMap k K P x = MvPolynomial.eval (fun j => (x j : ℝ)) P := by
  let ev := ContinuousMap.evalAlgHom ℝ ℝ x
  have h := MvPolynomial.comp_aeval_apply (f := gt62Projection k K) ev P
  exact h

set_option maxHeartbeats 2000000 in
theorem gt62PolyApprox (k K : ℕ) (Φ : ContinuousMap (Fin K → gtDualInterval k) ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : MvPolynomial (Fin K) ℝ, ∀ x, |Φ x - MvPolynomial.eval (fun j => (x j : ℝ)) P| < ε := by
  classical
  let _ : CompactSpace (gtDualInterval k) := isCompact_iff_compactSpace.mp (by unfold gtDualInterval; exact isCompact_Icc)
  let E := (gt62PolyMap k K).range
  have Hsep : E.SeparatesPoints := by
    intro x y hxy
    have H : ∃ j : Fin K, x j ≠ y j := by
      by_contra! H
      exact hxy (funext H)
    obtain ⟨j,hj⟩ := H
    refine ⟨gt62Projection k K j, ?_, ?_⟩
    · exact ⟨gt62Projection k K j, ⟨MvPolynomial.X j, by simp [gt62PolyMap]⟩, rfl⟩
    · exact fun h => hj (Subtype.ext h)
  have hDense := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints E Hsep
  have hMem : Φ ∈ closure (E : Set (ContinuousMap (Fin K → gtDualInterval k) ℝ)) := by
    change Φ ∈ E.topologicalClosure
    rw [hDense]
    trivial
  obtain ⟨Ψ,hΨ,hd⟩ := Metric.mem_closure_iff.mp hMem ε hε
  obtain ⟨P,rfl⟩ := hΨ
  refine ⟨P,fun x => ?_⟩
  rw [← gt62PolyMap_apply]
  rw [dist_eq_norm] at hd
  have hh := (Φ-gt62PolyMap k K P).norm_coe_le_norm x
  exact (by simpa only [ContinuousMap.sub_apply,Real.norm_eq_abs] using hh.trans_lt hd)

set_option maxHeartbeats 2000000 in
theorem gt62TestNear (N : gtPrimeMod) (ν : gtMod N → ℝ) (hν : ∀ x, 0 ≤ ν x)
    (hMean : gtAvg (gtMod N) ν ≤ 2) (a b : gtMod N → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hclose : ∀ x, |a x - b x| ≤ η) :
    |gtInner N (fun x => ν x - 1) a| ≤ |gtInner N (fun x => ν x - 1) b| + 3*η := by
  let u := gtInner N (fun x => ν x-1) a
  let v := gtInner N (fun x => ν x-1) b
  change |u| ≤ |v| + 3*η
  have hDiff : u-v = gtAvg (gtMod N) (fun x => (ν x-1)*(a x-b x)) := by
    simp [u,v,gtInner,gtAvg,mul_sub,Finset.sum_sub_distrib,sub_div]
  have hPoint (x : gtMod N) : |(ν x-1)*(a x-b x)| ≤ η*(ν x+1) := by
    rw [abs_mul, mul_comm |ν x-1|]
    have HH : |ν x-1| ≤ ν x+1 := abs_le.mpr ⟨by linarith [hν x], by linarith⟩
    exact mul_le_mul (hclose x) HH (abs_nonneg _) hη
  have hb : |u-v| ≤ 3*η := by
    rw [hDiff]
    apply (gt73AbsAvg _).trans ((gtAvg_mono hPoint).trans ?_)
    rw [gtAvg_mul,gtAvg_add,gtAvg_const]
    have H := mul_le_mul_of_nonneg_left (add_le_add_right hMean 1) hη
    linarith
  calc
    |u| = |v+(u-v)| := by rw [show v+(u-v)=u by ring]
    _ ≤ |v| + |u-v| := abs_add_le _ _
    _ ≤ _ := add_le_add le_rfl hb

set_option maxHeartbeats 2000000 in
theorem gt62Dual_scale (N : gtPrimeMod) (d : ℕ) (c : ℝ) (f : gtMod N → ℝ) (x : gtMod N) :
    gtDual N d (fun y => c*f y) x = c ^ (2^d-1 : ℕ) * gtDual N d f x := by
  classical
  let S := (Finset.univ : Finset (Fin d → Bool)).erase (fun _ => false)
  have hSc : S.card = 2^d - 1 := by
    rw [show S = Finset.univ.erase (fun _ : Fin d => false) from rfl, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  have hp (h : Fin d → gtMod N) :
      (∏ ω ∈ S, c*f (gtCubePoint N x h ω)) = c ^ (2^d-1 : ℕ) * ∏ ω ∈ S, f (gtCubePoint N x h ω) := by
    rw [Finset.prod_mul_distrib,Finset.prod_const,hSc]
  change (gtAvg (Fin d → gtMod N) fun h => ∏ ω ∈ S, c*f (gtCubePoint N x h ω)) = _
  simp only [hp,gtAvg_mul]
  rfl

set_option maxHeartbeats 2000000 in
theorem gt62PolyRescale {K : ℕ} (c : ℝ) (P : MvPolynomial (Fin K) ℝ) (x : Fin K → ℝ) :
    MvPolynomial.eval x (MvPolynomial.bind₁ (fun j => MvPolynomial.C c * MvPolynomial.X j) P) =
      MvPolynomial.eval (fun j => c*x j) P := by
  simp only [← MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_bind₁, map_mul,MvPolynomial.aeval_C,
    MvPolynomial.aeval_X,Algebra.algebraMap_self_apply]

set_option maxHeartbeats 2000000 in
theorem gt62PolyNorm_of_product_bounds (hProd : gt63ProductBounds)
    (k : ℕ) (hk : 3 ≤ k) (ν : gtWeights) (hν : gtPseudorandom ν k) {K : ℕ} (P : MvPolynomial (Fin K) ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in gtPrimeLimit,
      ∀ F : Fin K → gtMod N → ℝ, (∀ j x, |F j x| ≤ ν N x) →
        gtDualNorm N (k-1) (fun x => MvPolynomial.eval (fun j => gtDual N (k-1) (F j) x) P) ≤ C := by
  classical
  have hM (s : Fin K →₀ ℕ) := gt63_monomial_of_product_bounds hProd k hk ν hν s
  choose C hC hCE using hM
  let B := ∑ s ∈ P.support, |P.coeff s| * C s
  have hB : 0 ≤ B := Finset.sum_nonneg fun s _ => mul_nonneg (abs_nonneg _) (hC s).le
  refine ⟨B+1, by linarith, ?_⟩
  have hAll : ∀ᶠ N in gtPrimeLimit, ∀ s ∈ P.support, ∀ F : Fin K → gtMod N → ℝ,
      (∀ j x, |F j x| ≤ ν N x) → ∀ g : gtMod N → ℝ, gtGowers N (k-1) g ≤ 1 →
        |gtInner N g (fun x => ∏ j, (gtDual N (k-1) (F j) x) ^ s j)| ≤ C s :=
    (Filter.eventually_all_finset P.support).2 (fun s _ => hCE s)
  filter_upwards [hAll] with N hN
  intro F hF
  unfold gtDualNorm
  apply csSup_le
  · exact ⟨_, fun _ => 0, by rw [gt63_zero_Gowers]; norm_num, rfl⟩
  · intro r hr
    obtain ⟨g, hg, rfl⟩ := hr
    rw [gt63_eval_inner]
    calc
      _ ≤ ∑ s ∈ P.support, |P.coeff s * gtInner N g (fun x => ∏ j,
          (gtDual N (k-1) (F j) x) ^ s j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ B := by
        unfold B
        apply Finset.sum_le_sum
        intro s hs
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hN s hs F hF g hg) (abs_nonneg _)
      _ ≤ B+1 := by linarith

set_option maxHeartbeats 2000000 in
theorem gt62PolyTest_of_product_bounds (hProd : gt63ProductBounds)
    (k : ℕ) (hk : 3 ≤ k) (ν : gtWeights) (hν : gtPseudorandom ν k) {K : ℕ}
    (P : MvPolynomial (Fin K) ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in gtPrimeLimit, ∀ F : Fin K → gtMod N → ℝ, (∀ j x, |F j x| ≤ ν N x + 1) →
      |gtInner N (fun x => ν N x - 1) (fun x => MvPolynomial.eval (fun j => gtDual N (k-1) (F j) x) P)| < ε := by
  classical
  let ν' : gtWeights := fun N x => (ν N x + 1)/2
  have hν' : gtPseudorandom ν' k := gt_prove_HalfPseudorandom k hk ν hν
  let c : ℝ := (2:ℝ) ^ (2^(k-1)-1 : ℕ)
  let Q := MvPolynomial.bind₁ (fun j : Fin K => MvPolynomial.C c * MvPolynomial.X j) P
  obtain ⟨B,hB,hev⟩ := gt62PolyNorm_of_product_bounds hProd k hk ν' hν' Q
  have hvanish := Metric.tendsto_nhds.mp (gt_prove_GowersUniformity k hk ν hν (k-1) (by omega) le_rfl) (ε/B) (by positivity)
  filter_upwards [hev,hvanish] with N hN hU
  intro F hF
  let F' (j : Fin K) (x : gtMod N) := F j x / 2
  have hF' (j : Fin K) (x : gtMod N) : |F' j x| ≤ ν' N x := by
    dsimp [F',ν']
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (hF j x) (by norm_num)
  have hRescale (j : Fin K) (x : gtMod N) : gtDual N (k-1) (F j) x = c * gtDual N (k-1) (F' j) x := by
    have h2 : F j = fun y => 2 * F' j y := by funext y; dsimp [F']; ring
    exact (congrArg (fun f => gtDual N (k-1) f x) h2).trans (gt62Dual_scale N (k-1) 2 _ _)
  let g := fun x => ν N x-1
  let H := fun x => MvPolynomial.eval (fun j => gtDual N (k-1) (F' j) x) Q
  have heq (x : gtMod N) : MvPolynomial.eval (fun j => gtDual N (k-1) (F j) x) P = H x := by
    simp only [hRescale,H,Q,gt62PolyRescale]
  have hG : 0 ≤ gtGowers N (k-1) g := Real.rpow_nonneg (gt73GowersNonneg N (k-1) (by omega) _) _
  have hG' : gtGowers N (k-1) g < ε/B := by simpa [Real.dist_eq,abs_of_nonneg hG,g] using hU
  simp only [heq]
  apply (gt73GowersPairing N (k-1) (by omega) g H).trans_lt
  exact (mul_le_mul_of_nonneg_left (hN F' hF') hG).trans_lt ((lt_div_iff₀ hB).mp hG')

set_option maxHeartbeats 2000000 in
theorem gt62RangeEventually (k : ℕ) (hk : 3 ≤ k) (ν : gtWeights) (hν : gtPseudorandom ν k) :
    ∀ᶠ N in gtPrimeLimit, ∀ (f : gtMod N → ℝ), (∀ x, |f x| ≤ ν N x+1) →
      ∀ x, gtDual N (k-1) f x ∈ gtDualInterval k := by
  filter_upwards [gt61DualAbsBound k hk ν hν 1 (by norm_num)] with N hN
  intro f hf x
  have H := hN f hf x
  let e : ℕ := 2^(k-1)
  have he : e ≠ 0 := by dsimp [e]; positivity
  have hExp : e-1+1=e := Nat.sub_add_cancel (Nat.pos_of_ne_zero he)
  have hC : 1 ≤ (2:ℝ)^(e-1) := one_le_pow₀ (by norm_num)
  have hPow : (2:ℝ)^e = (2:ℝ)^(e-1)*2 :=
    (congrArg (fun t : ℕ => (2:ℝ)^t) hExp.symm).trans (pow_succ _ _)
  have hBound : (2:ℝ)^(e-1) + 1 ≤ (2:ℝ)^e := by
    rw [hPow]
    linarith
  exact abs_le.mp (H.trans hBound)

set_option maxHeartbeats 2000000 in
theorem gt62MeanEventually (ν : gtWeights) (hν : gtMeasure ν) :
    ∀ᶠ N in gtPrimeLimit, gtAvg (gtMod N) (ν N) ≤ 2 := by
  filter_upwards [Metric.tendsto_nhds.mp hν.2 1 (by norm_num)] with N hN
  have H : |gtAvg (gtMod N) (ν N) - 1| < 1 := by simpa only [Real.dist_eq] using hN
  linarith [(abs_lt.mp H).2]


set_option maxHeartbeats 2000000 in
theorem gt62OneTest_of_product_bounds (hProd : gt63ProductBounds) (k K : ℕ) (hk : 3 ≤ k)
    (ν : gtWeights) (hν : gtPseudorandom ν k) (Φ : ContinuousMap (Fin K → gtDualInterval k) ℝ)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N in gtPrimeLimit,
      ∀ F : Fin K → gtMod N → ℝ, (∀ j x, |F j x| ≤ ν N x + 1) →
      |gtInner N (fun x => ν N x-1) (fun x => Φ fun j => gtClip k (gtDual N (k-1) (F j) x))| < ε := by
  obtain ⟨P,hP⟩ := gt62PolyApprox k K Φ (ε/6) (by positivity)
  filter_upwards [gt62RangeEventually k hk ν hν, gt62MeanEventually ν hν.1,
    gt62PolyTest_of_product_bounds hProd k hk ν hν P (ε/2) (by positivity)] with N hN hMean hPoly
  intro F hF
  let A (x : gtMod N) := Φ (fun j => gtClip k (gtDual N (k-1) (F j) x))
  let B (x : gtMod N) := MvPolynomial.eval (fun j => gtDual N (k-1) (F j) x) P
  have hEval (x : gtMod N) (j : Fin K) : (gtClip k (gtDual N (k-1) (F j) x) : ℝ) = gtDual N (k-1) (F j) x :=
    gt73Clip k _ (hN (F j) (hF j) x)
  have hNear (x : gtMod N) : |A x - B x| ≤ ε/6 := by
    have H := hP (fun j => gtClip k (gtDual N (k-1) (F j) x))
    simpa only [A,B,hEval] using H.le
  have H := gt62TestNear N (ν N) (hν.1.1 N) hMean A B (ε/6) (by positivity) hNear
  have HH : |gtInner N (fun x => ν N x-1) B| < ε/2 := hPoly F hF
  change |gtInner N (fun x => ν N x-1) A| < ε
  linarith


set_option maxHeartbeats 2000000 in
theorem gt62CompactUniform_of_product_bounds (hProd : gt63ProductBounds) (k K : ℕ) (hk : 3 ≤ k)
    (ν : gtWeights) (hν : gtPseudorandom ν k) (E : Set (ContinuousMap (Fin K → gtDualInterval k) ℝ))
    (hE : IsCompact E) : gtUniformDualTests k K ν E := by
  classical
  let _ : CompactSpace (gtDualInterval k) := isCompact_iff_compactSpace.mp (by unfold gtDualInterval; exact isCompact_Icc)
  intro ε hε
  obtain ⟨T,hTs,hTf,hCover⟩ := hE.finite_cover_balls (by positivity : 0 < ε/6)
  have hCenters := (hTf.eventually_all).2 (fun Ψ _ => gt62OneTest_of_product_bounds hProd k K hk ν hν Ψ (ε/2) (by positivity))
  filter_upwards [gt62RangeEventually k hk ν hν, gt62MeanEventually ν hν.1, hCenters] with N hN hMean hTest
  intro F hF
  refine ⟨fun j => hN (F j) (hF j), ?_⟩
  intro Φ hΦ
  obtain ⟨Ψ,hΨ⟩ := Set.mem_iUnion.mp (hCover hΦ)
  obtain ⟨hΨT,hNorm⟩ := Set.mem_iUnion.mp hΨ
  have hNorm' : ‖Φ-Ψ‖ < ε/6 := by simpa only [Metric.mem_ball,dist_eq_norm] using hNorm
  let z (x : gtMod N) (j : Fin K) := gtClip k (gtDual N (k-1) (F j) x)
  have hNear (x : gtMod N) : |Φ (z x) - Ψ (z x)| ≤ ε/6 := by
    simpa only [ContinuousMap.sub_apply,Real.norm_eq_abs] using ((Φ-Ψ).norm_coe_le_norm (z x)).trans hNorm'.le
  have C := gt62TestNear N (ν N) (hν.1.1 N) hMean (fun x => Φ (z x)) (fun x => Ψ (z x)) (ε/6) (by positivity) hNear
  have H : |gtInner N (fun x => ν N x-1) (fun x => Ψ (z x))| < ε/2 := hTest Ψ hΨT F hF
  change |gtInner N (fun x => ν N x-1) (fun x => Φ (z x))| < ε
  linarith

set_option maxHeartbeats 2000000 in
theorem gt62_of_product_bounds (hProd : gt63ProductBounds) : gtProp62 := by
  intro k K hk hK ν hν
  refine ⟨fun Φ => gt62CompactUniform_of_product_bounds hProd k K hk ν hν {Φ} isCompact_singleton, ?_⟩
  exact gt62CompactUniform_of_product_bounds hProd k K hk ν hν

set_option maxHeartbeats 2000000 in
theorem gt_prove_UniformDualTests : gtProp62 := gt62_of_product_bounds gt63_product_bounds

set_option maxHeartbeats 2000000 in
theorem gt_prove_prop73 : gtProp73 := gt73_of_uniform_dual_tests gt_prove_UniformDualTests

noncomputable def gt72ScaleClip (k : ℕ) (a : ℝ) : ContinuousMap (gtDualInterval k) (gtDualInterval k) :=
  ⟨fun x => gtClip k (a * (x : ℝ)), by
    apply Continuous.subtype_mk
    change Continuous (fun x : gtDualInterval k => max (-gtDualRange k) (min (a * (x : ℝ)) (gtDualRange k)))
    exact continuous_const.max ((continuous_const.mul continuous_subtype_val).min continuous_const)⟩

noncomputable def gt72ScaleTests (k : ℕ) (a : ℝ)
    (E : Set (ContinuousMap (gtDualInterval k) ℝ)) : Set (ContinuousMap (gtDualInterval k) ℝ) :=
  (fun Ψ : ContinuousMap (gtDualInterval k) ℝ => Ψ.comp (gt72ScaleClip k a)) '' E

set_option maxHeartbeats 2000000 in
theorem gt72ScaleTests_compact (k : ℕ) (a : ℝ)
    (E : Set (ContinuousMap (gtDualInterval k) ℝ)) (hE : IsCompact E) :
    IsCompact (gt72ScaleTests k a E) :=
  hE.image (ContinuousMap.continuous_precomp (gt72ScaleClip k a))

set_option maxHeartbeats 2000000 in
theorem gt72_condAvg_smul (N : gtPrimeMod) (B : Setoid (gtMod N))
    (a : ℝ) (f : gtMod N → ℝ) (x : gtMod N) :
    gtCondAvg N B (fun y => a * f y) x = a * gtCondAvg N B f x := by
  unfold gtCondAvg gtAvgFinset
  rw [← Finset.mul_sum, mul_div_assoc]

set_option maxHeartbeats 2000000 in
theorem gt72Spec_scale_down (N : gtPrimeMod) (k : ℕ) (ν : gtWeights) (C ε η a : ℝ)
    (ha : 1 ≤ a)
    (E : Set (ContinuousMap (gtDualInterval k) ℝ))
    (X Y : gtMod N → gtDualInterval k) (B : Setoid (gtMod N))
    (hXY : ∀ x, (Y x : ℝ) = a * (X x : ℝ)) (h : gt72Spec N k ν C ε η E Y B) :
    gt72Spec N k ν C ε η (gt72ScaleTests k a E) X B := by
  refine ⟨?_, h.2.1, ?_⟩
  · intro D x
    have H := h.1 D x
    change |(Y x : ℝ) - gtCondAvg N (gt72Join D B) (fun y => (Y y : ℝ)) x| ≤ ε at H
    simp only [hXY, gt72_condAvg_smul, ← mul_sub, abs_mul, abs_of_nonneg (zero_le_one.trans ha)] at H
    exact (le_mul_of_one_le_left (abs_nonneg _) ha).trans H
  · intro x
    obtain ⟨Ψ, hΨ, hrange, happrox⟩ := h.2.2 x
    refine ⟨Ψ.comp (gt72ScaleClip k a), ⟨Ψ, hΨ, rfl⟩, fun z => hrange _, ?_⟩
    have he (y : gtMod N) : gt72ScaleClip k a (X y) = Y y := by
      apply Subtype.ext
      change (gtClip k (a * (X y : ℝ)) : ℝ) = (Y y : ℝ)
      rw [← hXY y, gt73Clip k _ (Y y).property]
    simp only [ContinuousMap.comp_apply, he]
    exact happrox

set_option maxHeartbeats 2000000 in
theorem gt72_dual_scaled_range (N : gtPrimeMod) (k : ℕ) (a : ℝ) (ha : 1 ≤ a)
    (f : gtMod N → ℝ) (x : gtMod N)
    (hY : gtDual N (k - 1) f x ∈ gtDualInterval k) :
    (gtDual N (k - 1) (fun y => a⁻¹ * f y) x ∈ gtDualInterval k) ∧
    gtDual N (k - 1) f x = a ^ (2 ^ (k - 1) - 1 : ℕ) *
      gtDual N (k - 1) (fun y => a⁻¹ * f y) x := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hi : 0 ≤ a⁻¹ := inv_nonneg.mpr ha0.le
  have hi1 : a⁻¹ ≤ 1 := (inv_le_one₀ ha0).2 ha
  have hR : |gtDual N (k - 1) f x| ≤ gtDualRange k := abs_le.2 hY
  rw [gt62Dual_scale]
  refine ⟨abs_le.1 ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg (pow_nonneg hi _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hi hi1)).trans hR
  · rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ ha0.ne', one_pow, one_mul]

set_option maxHeartbeats 2000000 in
theorem gt72_dual_eventually_abs_of_scaled (k : ℕ) (hk : 3 ≤ k) (ν : gtWeights)
    (hν : gtPseudorandom ν k) (a : ℝ) (ha : 1 ≤ a)
    (haq : a ^ (2 ^ (k - 1) - 1 : ℕ) ≤ 17 / 16) :
    ∀ᶠ N in gtPrimeLimit, ∀ f : gtMod N → ℝ,
      (∀ x, |f x| ≤ a * (ν N x + 1)) → ∀ x,
      |gtDual N (k - 1) f x| ≤ (9 / 8 : ℝ) * (2 : ℝ) ^ (2 ^ (k - 1) - 1 : ℕ) := by
  let q := 2 ^ (k - 1) - 1
  let R := (2 : ℝ) ^ q
  have hR : 0 < R := by dsimp [R]; positivity
  have he := (gt_prove_DualEstimates k hk ν hν).2 (R / 20) (by positivity)
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  filter_upwards [he] with N hN
  intro f hf x
  let g := fun y => a⁻¹ * f y
  have hg (y : gtMod N) : |g y| ≤ ν N y + 1 := by
    dsimp [g]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr ha0.le), ← div_eq_inv_mul]
    exact (div_le_iff₀ ha0).2 (by simpa only [mul_comm] using hf y)
  have hfg : f = (fun y => a * g y) := by
    funext y
    dsimp [g]
    rw [← mul_assoc, mul_inv_cancel₀ ha0.ne', one_mul]
  have hh : gtDual N (k - 1) f x = a ^ q * gtDual N (k - 1) g x := by
    calc
      _ = gtDual N (k - 1) (fun y => a * g y) x := congrArg (fun F => gtDual N (k - 1) F x) hfg
      _ = _ := gt62Dual_scale N _ a g x
  rw [hh, abs_mul, abs_of_nonneg (pow_nonneg ha0.le _)]
  calc
    a ^ q * |gtDual N (k - 1) g x| ≤ a ^ q * (R + R / 20) :=
      mul_le_mul_of_nonneg_left (hN g hg x) (pow_nonneg ha0.le _)
    _ ≤ (17 / 16) * (R + R / 20) := mul_le_mul_of_nonneg_right haq (by positivity)
    _ ≤ (9 / 8) * R := by linarith

set_option maxHeartbeats 2000000 in
theorem gt72_dual_bound_range (k : ℕ) (u : ℝ)
    (h : |u| ≤ (9 / 8 : ℝ) * (2 : ℝ) ^ (2 ^ (k - 1) - 1 : ℕ)) :
    u ∈ gtDualInterval k := by
  let q := 2 ^ (k - 1) - 1
  let R := (2 : ℝ) ^ q
  have hq : q + 1 = 2 ^ (k - 1) := by
    have hp : 0 < (2 : ℕ) ^ (k - 1) := by positivity
    dsimp [q]
    omega
  have hD : gtDualRange k = R * 2 := by
    unfold gtDualRange
    rw [← hq, pow_succ]
  apply abs_le.1
  rw [hD]
  have hR : 0 < R := by dsimp [R]; positivity
  change |u| ≤ (9 / 8 : ℝ) * R at h
  linarith

def gt82MeasFun (N : gtPrimeMod) (B : Setoid (gtMod N)) (g : gtMod N → ℝ) : Prop :=
  ∀ x y, B.r x y → g x = g y

def gt82Inner (N : gtPrimeMod) (B : Setoid (gtMod N)) (S : Set (gtMod N)) : Set (gtMod N) :=
  {x | ∀ y, B.r x y → y ∈ S}

set_option maxHeartbeats 2000000 in
theorem gt82Inner_subset (N : gtPrimeMod) (B : Setoid (gtMod N)) (S : Set (gtMod N)) :
    gt82Inner N B S ⊆ S := fun x hx => hx x (B.iseqv.refl x)

set_option maxHeartbeats 2000000 in
theorem gt82Inner_meas (N : gtPrimeMod) (B : Setoid (gtMod N)) (S : Set (gtMod N)) :
    gtMeasurable N B (gt82Inner N B S) := by
  intro x y hxy
  exact ⟨fun h z hyz => h z (B.iseqv.trans hxy hyz),
    fun h z hxz => h z (B.iseqv.trans (B.iseqv.symm hxy) hxz)⟩

set_option maxHeartbeats 2000000 in
theorem gt82Cond_meas (N : gtPrimeMod) (B : Setoid (gtMod N)) (f : gtMod N → ℝ) :
    gt82MeasFun N B (gtCondAvg N B f) := by
  classical
  intro x y hxy
  have hS : Finset.univ.filter (B.r x) = Finset.univ.filter (B.r y) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun H => B.iseqv.trans (B.iseqv.symm hxy) H, fun H => B.iseqv.trans hxy H⟩
  unfold gtCondAvg
  rw [hS]

set_option maxHeartbeats 2000000 in
theorem gt82Bound_off_inner (N : gtPrimeMod) (B : Setoid (gtMod N)) (Ω : Set (gtMod N))
    (u : gtMod N → ℝ) (hu : gt82MeasFun N B u) (C : ℝ) (hC : ∀ x ∉ Ω, u x ≤ C) :
    ∀ x ∉ gt82Inner N B Ω, u x ≤ C := by
  classical
  intro x hx
  have H : ¬ ∀ y, B.r x y → y ∈ Ω := hx
  push Not at H
  obtain ⟨y, hxy, hy⟩ := H
  exact (hu x y hxy).trans_le (hC y hy)

set_option maxHeartbeats 2000000 in
theorem gt82_project_test (N : gtPrimeMod) (B : Setoid (gtMod N)) (f g : gtMod N → ℝ)
    (hg : gt82MeasFun N B g) : gtInner N (gtCondAvg N B f) g = gtInner N f g := by
  classical
  let S (x : gtMod N) := Finset.univ.filter (B.r x)
  let m (x : gtMod N) : ℝ := (S x).card
  have hm (x : gtMod N) : m x ≠ 0 := by
    have hS : (S x).Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.iseqv.refl _⟩⟩
    change ((S x).card : ℝ) ≠ 0
    exact_mod_cast hS.card_ne_zero
  have hmy (x y : gtMod N) (hxy : B.r x y) : m x = m y := by
    suffices H : S x = S y by simp [m, H]
    ext z
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun H => B.iseqv.trans (B.iseqv.symm hxy) H, fun H => B.iseqv.trans hxy H⟩
  have hpoint (x : gtMod N) : gtCondAvg N B f x * g x =
      ∑ y, if B.r y x then f y * g y / m y else 0 := by
    change ((∑ y ∈ S x, f y) / m x) * g x = _
    rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
    change (∑ y ∈ Finset.univ.filter (B.r x), f y * g x / m x) = _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    by_cases H : B.r x y
    · simp only [ite_eq_left H, ite_eq_left (B.iseqv.symm H), hg _ _ H, hmy _ _ H]
    · have H' : ¬ B.r y x := fun h => H (B.iseqv.symm h)
      simp only [ite_eq_right H, ite_eq_right H']
  unfold gtInner gtAvg
  simp only [hpoint]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.sum_filter]
  change (∑ _ ∈ S y, f y * g y / m y) = f y * g y
  simp only [Finset.sum_const, nsmul_eq_mul]
  change m y * (f y * g y / m y) = f y * g y
  field_simp [hm y]

noncomputable def gt82Cut (N : gtPrimeMod) (S : Set (gtMod N)) (g : gtMod N → ℝ)
    (x : gtMod N) : ℝ := by
  classical
  exact if x ∈ S then 0 else g x

set_option maxHeartbeats 2000000 in
theorem gt82Cut_meas (N : gtPrimeMod) (B : Setoid (gtMod N)) (S : Set (gtMod N))
    (g : gtMod N → ℝ) (hS : gtMeasurable N B S) (hg : gt82MeasFun N B g) :
    gt82MeasFun N B (gt82Cut N S g) := by
  classical
  intro x y hxy
  unfold gt82Cut
  simp only [hS x y hxy, hg x y hxy]

set_option maxHeartbeats 2000000 in
theorem gt82Inner_sub_right (N : gtPrimeMod) (f g h : gtMod N → ℝ) :
    gtInner N f (fun x => g x - h x) = gtInner N f g - gtInner N f h := by
  unfold gtInner gtAvg
  simp only [mul_sub, Finset.sum_sub_distrib, sub_div]

set_option maxHeartbeats 2000000 in
theorem gt82Inner_sub_left (N : gtPrimeMod) (f g h : gtMod N → ℝ) :
    gtInner N (fun x => f x - g x) h = gtInner N f h - gtInner N g h := by
  unfold gtInner gtAvg
  simp only [sub_mul, Finset.sum_sub_distrib, sub_div]

noncomputable def gt82Energy (N : gtPrimeMod) (S : Set (gtMod N)) (g : gtMod N → ℝ) : ℝ :=
  gtAvg (gtMod N) (fun x => (gt82Cut N S g x)^2)

noncomputable def gt82Mass (N : gtPrimeMod) (S : Set (gtMod N)) (ν : gtMod N → ℝ) : ℝ :=
  gtAvg (gtMod N) (fun x => gtIndic N S x * (ν x + 1))

set_option maxHeartbeats 2000000 in
theorem gt82Energy_union_cost (N : gtPrimeMod) (S T V : Set (gtMod N)) (u ν : gtMod N → ℝ)
    (hSV : S ⊆ V) (hV : V ⊆ S ∪ T) (hν : ∀ x, 0 ≤ ν x)
    (hu₀ : ∀ x, 0 ≤ u x) (hu : ∀ x ∉ S, u x ≤ 2) :
    gt82Energy N S u ≤ gt82Energy N V u + 4 * gt82Mass N T ν := by
  classical
  unfold gt82Energy gt82Mass
  rw [← gtAvg_mul, ← gtAvg_add]
  apply gtAvg_mono
  intro x
  by_cases hS : x ∈ S
  · simp only [gt82Cut, ite_eq_left hS, ite_eq_left (hSV hS), zero_pow (by norm_num : 2 ≠ 0), zero_add]
    have hI := (gt73IndicBounds N T x).1
    have h := hν x
    positivity
  · by_cases hVx : x ∈ V
    · have hT : x ∈ T := (hV hVx).resolve_left hS
      simp only [gt82Cut, gtIndic, ite_eq_right hS, ite_eq_left hVx, ite_eq_left hT, zero_pow (by norm_num : 2 ≠ 0), zero_add, one_mul]
      nlinarith only [hu x hS, hu₀ x, hν x, sq_nonneg (u x - 2), mul_nonneg (hu₀ x) (sub_nonneg.mpr (hu x hS))]
    · simp only [gt82Cut, ite_eq_right hS, ite_eq_right hVx]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (mul_nonneg (gt73IndicBounds N T x).1 (by linarith [hν x])))

set_option maxHeartbeats 2000000 in
theorem gt82Energy_mono (N : gtPrimeMod) (S T : Set (gtMod N)) (u : gtMod N → ℝ)
    (hST : S ⊆ T) : gt82Energy N T u ≤ gt82Energy N S u := by
  classical
  unfold gt82Energy
  apply gtAvg_mono
  intro x
  by_cases hT : x ∈ T
  · simpa only [gt82Cut, ite_eq_left hT, zero_pow (by norm_num : 2 ≠ 0)] using sq_nonneg (gt82Cut N S u x)
  · have hS : x ∉ S := fun h => hT (hST h)
    simp [gt82Cut, hT, hS]

set_option maxHeartbeats 2000000 in
theorem gt82Energy_expand (N : gtPrimeMod) (S : Set (gtMod N)) (u v : gtMod N → ℝ) :
    gt82Energy N S v = gt82Energy N S u + gt82Energy N S (fun x => v x - u x) +
      2 * gtInner N (fun x => v x - u x) (gt82Cut N S u) := by
  classical
  unfold gt82Energy gtInner
  rw [← gtAvg_mul, ← gtAvg_add, ← gtAvg_add]
  congr 1
  funext x
  by_cases h : x ∈ S
  · simp [gt82Cut, h]
  · simp only [gt82Cut, ite_eq_right h]
    ring

set_option maxHeartbeats 2000000 in
theorem gt82Cond_nonneg (N : gtPrimeMod) (B : Setoid (gtMod N)) (f : gtMod N → ℝ)
    (hf : ∀ x, 0 ≤ f x) (x : gtMod N) : 0 ≤ gtCondAvg N B f x := by
  classical
  unfold gtCondAvg gtAvgFinset
  exact div_nonneg (Finset.sum_nonneg fun i _ => hf i) (by positivity)

set_option maxHeartbeats 2000000 in
theorem gt82_energy_increment_core (N : gtPrimeMod) (B D : Setoid (gtMod N))
    (hRef : ∀ x y, D.r x y → B.r x y) (Ω Γ : Set (gtMod N)) (hΓ : gtMeasurable N D Γ)
    (f ν : gtMod N → ℝ) (hf₀ : ∀ x, 0 ≤ f x) (hfν : ∀ x, f x ≤ ν x)
    (hu : ∀ x ∉ Ω, gtCondAvg N B f x ≤ 2) (hv : ∀ x ∉ Γ, gtCondAvg N D f x ≤ 2) :
    let u := gtCondAvg N B f
    let v := gtCondAvg N D f
    gt82Energy N Ω u + gt82Energy N (gt82Inner N B Ω ∪ Γ) (fun x => v x - u x) -
      12 * gt82Mass N Γ ν - 4 * gt82Mass N Ω ν ≤ gt82Energy N (Ω ∪ Γ) v := by
  classical
  let u := gtCondAvg N B f
  let v := gtCondAvg N D f
  let A := gt82Inner N B Ω
  let S₀ := A ∪ Γ
  let S := Ω ∪ Γ
  let a := gt82Cut N A u
  let g := gt82Cut N S₀ u
  let Δ := fun x => v x - u x
  have hν (x : gtMod N) : 0 ≤ ν x := (hf₀ x).trans (hfν x)
  have hA : gtMeasurable N B A := gt82Inner_meas N B Ω
  have hAO : A ⊆ Ω := gt82Inner_subset N B Ω
  have hS₀ : gtMeasurable N D S₀ := by
    intro x y H
    exact or_congr (hA x y (hRef x y H)) (hΓ x y H)
  have hSu : S₀ ⊆ S := fun _ h => h.elim (fun hh => Or.inl (hAO hh)) Or.inr
  have hvS₀ (x : gtMod N) (hx : x ∉ S₀) : v x ≤ 2 := hv x fun H => hx (Or.inr H)
  have huB : gt82MeasFun N B u := gt82Cond_meas N B f
  have huD : gt82MeasFun N D u := fun x y H => huB x y (hRef x y H)
  have hgD : gt82MeasFun N D g := gt82Cut_meas N D S₀ u hS₀ huD
  have haB : gt82MeasFun N B a := gt82Cut_meas N B A u hA huB
  have haD : gt82MeasFun N D a := fun x y H => haB x y (hRef x y H)
  have huA : ∀ x ∉ A, u x ≤ 2 := gt82Bound_off_inner N B Ω u huB 2 hu
  have hu₀ : ∀ x, 0 ≤ u x := gt82Cond_nonneg N B f hf₀
  have hv₀ : ∀ x, 0 ≤ v x := gt82Cond_nonneg N D f hf₀
  have haZero : gtInner N Δ a = 0 := by
    change gtInner N (fun x => v x - u x) a = 0
    rw [gt82Inner_sub_left, gt82_project_test N D f a haD, gt82_project_test N B f a haB, sub_self]
  have hTest : gt82MeasFun N D (fun x => g x - a x) := fun x y h => by
    change g x - a x = g y - a y
    rw [hgD x y h, haD x y h]
  have hCross : gtInner N Δ g = gtInner N (fun x => f x - u x) (fun x => g x - a x) := by
    calc
      _ = gtInner N Δ (fun x => g x - a x) := by rw [gt82Inner_sub_right, haZero, sub_zero]
      _ = _ := by
        change gtInner N (fun x => v x - u x) _ = _
        rw [gt82Inner_sub_left, gt82Inner_sub_left, gt82_project_test N D f _ hTest]
  have hCostCross : -(4 * gt82Mass N Γ ν) ≤ gtInner N Δ g := by
    rw [hCross]
    unfold gt82Mass gtInner
    rw [← neg_mul, ← gtAvg_mul]
    apply gtAvg_mono
    intro x
    have hν₁ : 0 ≤ ν x + 1 := by linarith [hν x]
    have hI := (gt73IndicBounds N Γ x).1
    by_cases hxA : x ∈ A
    · have hxS : x ∈ S₀ := Or.inl hxA
      simpa only [a, g, gt82Cut, ite_eq_left hxA, ite_eq_left hxS, sub_self, mul_zero] using
        mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-4 : ℝ) ≤ 0) (mul_nonneg hI hν₁)
    · by_cases hxΓ : x ∈ Γ
      · have hxS : x ∈ S₀ := Or.inr hxΓ
        simp only [a, g, gt82Cut, ite_eq_left hxS, ite_eq_right hxA, gtIndic, ite_eq_left hxΓ, one_mul, zero_sub, neg_mul]
        have H : u x * f x ≤ 2 * ν x := (mul_le_mul_of_nonneg_left (hfν x) (hu₀ x)).trans
          (mul_le_mul_of_nonneg_right (huA x hxA) (hν x))
        nlinarith only [H, hν x, sq_nonneg (u x)]
      · have hxS : x ∉ S₀ := fun H => H.elim hxA hxΓ
        simp [a, g, gt82Cut, hxS, hxA, hxΓ, gtIndic]
  have hOld₁ : gt82Energy N Ω u ≤ gt82Energy N A u := gt82Energy_mono N A Ω u hAO
  have hOld₂ : gt82Energy N A u ≤ gt82Energy N S₀ u + 4 * gt82Mass N Γ ν :=
    gt82Energy_union_cost N A Γ S₀ u ν (Set.subset_union_left) (by rfl) hν hu₀ huA
  have hNew : gt82Energy N S₀ v ≤ gt82Energy N S v + 4 * gt82Mass N Ω ν :=
    gt82Energy_union_cost N S₀ Ω S v ν hSu
      (fun x hx => hx.elim Or.inr (fun h => Or.inl (Or.inr h))) hν hv₀ hvS₀
  have hExpand := gt82Energy_expand N S₀ u v
  change gt82Energy N S₀ v = gt82Energy N S₀ u + gt82Energy N S₀ Δ + 2 * gtInner N Δ g at hExpand
  change gt82Energy N Ω u + gt82Energy N S₀ Δ - 12 * gt82Mass N Γ ν - 4 * gt82Mass N Ω ν ≤ gt82Energy N S v
  linarith only [hCostCross, hOld₁, hOld₂, hNew, hExpand]

set_option maxHeartbeats 2000000 in
theorem gt82Cond_abs_le_const (N : gtPrimeMod) (B : Setoid (gtMod N)) (f : gtMod N → ℝ)
    (M : ℝ) (hf : ∀ x, |f x| ≤ M) (x : gtMod N) : |gtCondAvg N B f x| ≤ M := by
  classical
  let S := Finset.univ.filter (B.r x)
  have hs : S.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.iseqv.refl _⟩⟩
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast hs.card_pos
  change |(∑ i ∈ S, f i) / (S.card : ℝ)| ≤ M
  rw [abs_div, abs_of_pos hcard]
  apply (div_le_iff₀ hcard).mpr
  calc
    |∑ i ∈ S, f i| ≤ ∑ i ∈ S, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ S, M := Finset.sum_le_sum fun i _ => hf i
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

set_option maxHeartbeats 2000000 in
theorem gt82ProjCut_test (N : gtPrimeMod) (B D : Setoid (gtMod N))
    (S : Set (gtMod N)) (hS : gtMeasurable N D S)
    (f H : gtMod N → ℝ) :
    gtInner N (gt82Cut N S (fun x => f x - gtCondAvg N B f x)) (gtCondAvg N D H) =
      gtInner N (gt82Cut N S (fun x => gtCondAvg N D f x - gtCondAvg N B f x)) (gtCondAvg N D H) := by
  classical
  let G := gtCondAvg N D H
  let T := gt82Cut N S G
  have hT : gt82MeasFun N D T := gt82Cut_meas N D S G hS (gt82Cond_meas N D H)
  have hmove (u : gtMod N → ℝ) : gtInner N (gt82Cut N S u) G = gtInner N u T := by
    unfold gtInner
    congr 1
    funext x
    by_cases hx : x ∈ S <;> simp [T, gt82Cut, hx]
  change gtInner N (gt82Cut N S _) G = gtInner N (gt82Cut N S _) G
  rw [hmove, hmove, gt82Inner_sub_left, gt82Inner_sub_left, gt82_project_test N D f T hT]

set_option maxHeartbeats 2000000 in
theorem gt82_test_corr_error (N : gtPrimeMod) (A Ω Γ : Set (gtMod N)) (hA : A ⊆ Ω)
    (u f ν H G : gtMod N → ℝ) (hf₀ : ∀ x, 0 ≤ f x) (hfν : ∀ x, f x ≤ ν x)
    (hu₀ : ∀ x, 0 ≤ u x) (hu : ∀ x ∉ A, u x ≤ 2)
    (M e : ℝ) (_hM : 0 ≤ M) (_he : 0 ≤ e)
    (hH : ∀ x, |H x| ≤ M) (hG : ∀ x, |H x - G x| ≤ e) :
    |gtInner N (gt82Cut N Ω (fun x => f x - u x)) H -
      gtInner N (gt82Cut N (A ∪ Γ) (fun x => f x - u x)) G| ≤
      2 * M * (gt82Mass N Ω ν + gt82Mass N Γ ν) +
      2 * e * gtAvg (gtMod N) (fun x => ν x + 1) := by
  classical
  let r := gt82Cut N Ω (fun x => f x - u x)
  let s := gt82Cut N (A ∪ Γ) (fun x => f x - u x)
  have hν (x : gtMod N) : 0 ≤ ν x := (hf₀ x).trans (hfν x)
  have hpos (x : gtMod N) : 0 ≤ ν x + 1 := by linarith [hν x]
  have hr (x : gtMod N) (hx : x ∉ A) : |f x - u x| ≤ 2 * (ν x + 1) :=
    abs_le.mpr ⟨by linarith [hf₀ x, hu x hx, hν x], by linarith [hfν x, hu₀ x, hν x]⟩
  have hs (x : gtMod N) : |s x| ≤ 2 * (ν x + 1) := by
    by_cases hx : x ∈ A ∪ Γ
    · simpa only [s, gt82Cut, ite_eq_left hx, abs_zero] using
        mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hpos x)
    · simpa only [s, gt82Cut, ite_eq_right hx] using hr x (fun hy => hx (Or.inl hy))
  have hdiff (x : gtMod N) : |r x - s x| ≤
      2 * ((gtIndic N Ω x + gtIndic N Γ x) * (ν x + 1)) := by
    have hnonneg : 0 ≤ 2 * ((gtIndic N Ω x + gtIndic N Γ x) * (ν x + 1)) :=
      mul_nonneg (by norm_num) (mul_nonneg (add_nonneg (gt73IndicBounds N Ω x).1 (gt73IndicBounds N Γ x).1) (hpos x))
    by_cases hx : x ∈ A
    · have hx1 := hA hx
      have hx2 : x ∈ A ∪ Γ := Or.inl hx
      simpa only [r, s, gt82Cut, ite_eq_left hx1, ite_eq_left hx2, sub_self, abs_zero] using hnonneg
    · by_cases hx1 : x ∈ Ω <;> by_cases hx2 : x ∈ Γ
      · simp [r, s, gt82Cut, gtIndic, hx1, hx2, hpos x]
      · have H : |u x - f x| ≤ 2 * (ν x + 1) := (abs_sub_comm _ _).trans_le (hr x hx)
        simpa [r, s, gt82Cut, gtIndic, hx, hx1, hx2] using H
      · simpa [r, s, gt82Cut, gtIndic, hx, hx1, hx2] using hr x hx
      · simp [r, s, gt82Cut, gtIndic, hx, hx1, hx2]
  have hpoint (x : gtMod N) : |r x * H x - s x * G x| ≤
        2 * M * (gtIndic N Ω x * (ν x + 1) + gtIndic N Γ x * (ν x + 1)) + 2 * e * (ν x + 1) := by
    rw [show r x * H x - s x * G x = (r x - s x) * H x + s x * (H x - G x) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    have hI₁ := (gt73IndicBounds N Ω x).1
    have hI₂ := (gt73IndicBounds N Γ x).1
    have H₁ := mul_le_mul (hdiff x) (hH x) (abs_nonneg _) <|
      mul_nonneg (by norm_num) (mul_nonneg (add_nonneg hI₁ hI₂) (hpos x))
    have H₂ := mul_le_mul (hs x) (hG x) (abs_nonneg _) <|
      mul_nonneg (by norm_num) (hpos x)
    refine (add_le_add H₁ H₂).trans_eq ?_
    ring
  have hAvg : gtInner N r H - gtInner N s G = gtAvg (gtMod N) (fun x => r x * H x - s x * G x) := by
    unfold gtInner gtAvg
    rw [← sub_div, ← Finset.sum_sub_distrib]
  change |gtInner N r H - gtInner N s G| ≤ _
  rw [hAvg]
  apply (gt73AbsAvg _).trans
  refine (gtAvg_mono hpoint).trans_eq ?_
  unfold gt82Mass
  rw [gtAvg_add, gtAvg_mul, gtAvg_add, gtAvg_mul]

set_option maxHeartbeats 2000000 in
theorem gt82_energy_from_dual_test (N : gtPrimeMod) (B D : Setoid (gtMod N))
    (hRef : ∀ x y, D.r x y → B.r x y) (Ω Γ : Set (gtMod N)) (hΓ : gtMeasurable N D Γ)
    (f ν H : gtMod N → ℝ) (hf₀ : ∀ x, 0 ≤ f x) (hfν : ∀ x, f x ≤ ν x)
    (hu : ∀ x ∉ Ω, gtCondAvg N B f x ≤ 2) (hv : ∀ x ∉ Γ, gtCondAvg N D f x ≤ 2)
    (M e t : ℝ) (hM : 0 < M) (he : 0 ≤ e) (ht : 0 ≤ t)
    (hH : ∀ x, |H x| ≤ M) (hG : ∀ x, |H x - gtCondAvg N D H x| ≤ e)
    (hCorr : t + (2 * M * (gt82Mass N Ω ν + gt82Mass N Γ ν) +
      2 * e * gtAvg (gtMod N) (fun x => ν x + 1)) ≤
      |gtInner N (gt82Cut N Ω (fun x => f x - gtCondAvg N B f x)) H|) :
    gt82Energy N Ω (gtCondAvg N B f) + t^2 / M^2 - 12 * gt82Mass N Γ ν - 4 * gt82Mass N Ω ν ≤
      gt82Energy N (Ω ∪ Γ) (gtCondAvg N D f) := by
  classical
  let u := gtCondAvg N B f
  let v := gtCondAvg N D f
  let A := gt82Inner N B Ω
  let S₀ := A ∪ Γ
  let G := gtCondAvg N D H
  let r := gt82Cut N Ω (fun x => f x - u x)
  let s := gt82Cut N S₀ (fun x => f x - u x)
  let Δ := gt82Cut N S₀ (fun x => v x - u x)
  have huA : ∀ x ∉ A, u x ≤ 2 := gt82Bound_off_inner N B Ω u (gt82Cond_meas N B f) _ hu
  have hA : gtMeasurable N B A := gt82Inner_meas N B Ω
  have hS₀ : gtMeasurable N D S₀ := fun x y h => or_congr (hA x y (hRef x y h)) (hΓ x y h)
  have hErr := gt82_test_corr_error N A Ω Γ (gt82Inner_subset N B Ω) u f ν H G hf₀ hfν
    (gt82Cond_nonneg N B f hf₀) huA M e hM.le he hH hG
  change |gtInner N r H - gtInner N s G| ≤ _ at hErr
  have htri := abs_add_le (gtInner N r H - gtInner N s G) (gtInner N s G)
  rw [sub_add_cancel] at htri
  have ht' : t ≤ |gtInner N s G| := by linarith only [htri, hErr, hCorr]
  rw [show gtInner N s G = gtInner N Δ G from gt82ProjCut_test N B D S₀ hS₀ f H] at ht'
  have ht2 : t^2 ≤ (gtInner N Δ G)^2 := by
    have HH := pow_le_pow_left₀ ht ht' 2
    simpa only [sq_abs] using HH
  have hGbound (x : gtMod N) : |G x| ≤ M := gt82Cond_abs_le_const N D H M hH x
  have hE : 0 ≤ gt82Energy N S₀ (fun x => v x - u x) := gtAvg_nonneg _ (fun x => sq_nonneg (Δ x))
  have hGS : (gtAvg (gtMod N) fun x => (G x)^2) ≤ M^2 := by
    rw [← gtAvg_const (α := gtMod N) (M^2)]
    exact gtAvg_mono fun x => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hGbound x) _
  have hCS : (gtInner N Δ G)^2 ≤ gt82Energy N S₀ (fun x => v x - u x) *
      (gtAvg (gtMod N) fun x => (G x)^2) := gtAvg_CS Δ G
  have hGain : t^2 / M^2 ≤ gt82Energy N S₀ (fun x => v x - u x) :=
    (div_le_iff₀ (sq_pos_of_pos hM)).2 ((ht2.trans hCS).trans (mul_le_mul_of_nonneg_left hGS hE))
  have hEnergy := gt82_energy_increment_core N B D hRef Ω Γ hΓ f ν hf₀ hfν hu hv
  linarith only [hGain, hEnergy]

set_option maxHeartbeats 2000000 in
theorem gt82_exact_increment_from_budget (N : gtPrimeMod) (B D : Setoid (gtMod N))
    (hRef : ∀ x y, D.r x y → B.r x y) (Ω Γ : Set (gtMod N)) (hΓ : gtMeasurable N D Γ)
    (f ν H : gtMod N → ℝ) (hf₀ : ∀ x, 0 ≤ f x) (hfν : ∀ x, f x ≤ ν x)
    (hu : ∀ x ∉ Ω, gtCondAvg N B f x ≤ 2) (hv : ∀ x ∉ Γ, gtCondAvg N D f x ≤ 2)
    (M₀ ε : ℝ) (hM₀ : 0 < M₀) (hε : 0 ≤ ε)
    (hH : ∀ x, |H x| ≤ (9/8) * M₀) (hG : ∀ x, |H x - gtCondAvg N D H x| ≤ 2 * ε)
    (hCorr : Real.sqrt ε ≤ |gtInner N (gt82Cut N Ω (fun x => f x - gtCondAvg N B f x)) H|)
    (hErr : 2 * ((9/8) * M₀) * (gt82Mass N Ω ν + gt82Mass N Γ ν) +
      2 * (2 * ε) * gtAvg (gtMod N) (fun x => ν x + 1) ≤ Real.sqrt ε / 8)
    (hBudget : 12 * gt82Mass N Γ ν + 4 * gt82Mass N Ω ν ≤ ε / (16 * M₀^2)) :
    gt82Energy N Ω (gtCondAvg N B f) + ε / (2 * M₀^2) ≤ gt82Energy N (Ω ∪ Γ) (gtCondAvg N D f) := by
  have hh := gt82_energy_from_dual_test N B D hRef Ω Γ hΓ f ν H hf₀ hfν hu hv
    ((9/8:ℝ) * M₀) (2 * ε) ((7/8:ℝ) * Real.sqrt ε) (by positivity) (by positivity) (by positivity)
    hH hG (by linarith only [hErr, hCorr])
  have hSq : (((7/8:ℝ) * Real.sqrt ε)^2 / (((9/8:ℝ) * M₀)^2)) = (49/81:ℝ) * (ε / M₀^2) := by
    rw [mul_pow, Real.sq_sqrt hε, mul_pow]
    field_simp
    ring
  rw [hSq] at hh
  have hS : 0 ≤ ε / M₀^2 := by positivity
  have hb : ε / (16 * M₀^2) = (1/16:ℝ) * (ε / M₀^2) := by ring
  have hc : ε / (2 * M₀^2) = (1/2:ℝ) * (ε / M₀^2) := by ring
  rw [hb] at hBudget
  rw [hc]
  linarith only [hh, hBudget, hS]

set_option maxHeartbeats 2000000 in
theorem gt82Cond_mono (N : gtPrimeMod) (B : Setoid (gtMod N)) (f g : gtMod N → ℝ)
    (h : ∀ x, f x ≤ g x) (x : gtMod N) : gtCondAvg N B f x ≤ gtCondAvg N B g x := by
  classical
  unfold gtCondAvg gtAvgFinset
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

set_option maxHeartbeats 2000000 in
theorem gt82Cond_sub_one (N : gtPrimeMod) (B : Setoid (gtMod N)) (f : gtMod N → ℝ)
    (x : gtMod N) : gtCondAvg N B (fun y => f y - 1) x = gtCondAvg N B f x - 1 := by
  classical
  let S := Finset.univ.filter (B.r x)
  have hs : S.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.iseqv.refl _⟩⟩
  have hcard : (S.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  unfold gtCondAvg gtAvgFinset
  change (∑ i ∈ S, (f i - 1)) / (S.card : ℝ) = (∑ i ∈ S, f i) / (S.card : ℝ) - 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, sub_div, div_self hcard]

set_option maxHeartbeats 2000000 in
theorem gt82_majorants (N : gtPrimeMod) (B : Setoid (gtMod N)) (Ω : Set (gtMod N))
    (f ν : gtMod N → ℝ) (hf₀ : ∀ x, 0 ≤ f x) (hfν : ∀ x, f x ≤ ν x) (β : ℝ) (hβ : 0 ≤ β)
    (hΩ : ∀ x, |(1 - gtIndic N Ω x) * gtCondAvg N B (fun y => ν y - 1) x| ≤ β) :
    (∀ x, |gt82Cut N Ω (gtCondAvg N B f) x| ≤ 1 + β) ∧
    (∀ x, |gt82Cut N Ω (fun y => f y - gtCondAvg N B f y) x| ≤ (1 + β) * (ν x + 1)) := by
  classical
  have hν₀ (x : gtMod N) : 0 ≤ ν x := (hf₀ x).trans (hfν x)
  have hfCond₀ := gt82Cond_nonneg N B f hf₀
  have hu (x : gtMod N) (hx : x ∉ Ω) : gtCondAvg N B f x ≤ 1 + β := by
    have H := hΩ x
    simp only [gtIndic, ite_eq_right hx, sub_zero, one_mul, gt82Cond_sub_one] at H
    exact (gt82Cond_mono N B f ν hfν x).trans (by linarith only [(abs_le.mp H).2])
  constructor
  · intro x
    by_cases hx : x ∈ Ω
    · simp only [gt82Cut, ite_eq_left hx, abs_zero]; linarith
    · simpa only [gt82Cut, ite_eq_right hx, abs_of_nonneg (hfCond₀ x)] using hu x hx
  · intro x
    by_cases hx : x ∈ Ω
    · simp only [gt82Cut, ite_eq_left hx, abs_zero]
      have H := hν₀ x
      positivity
    · simp only [gt82Cut, ite_eq_right hx]
      refine abs_le.mpr ⟨?_, ?_⟩ <;>
        nlinarith only [hf₀ x, hfν x, hfCond₀ x, hu x hx, hβ, hν₀ x, mul_nonneg hβ (hν₀ x)]

set_option maxHeartbeats 2000000 in
theorem gt82_near_zero (g : ℝ → ℝ) (hg : Continuous g) (b : ℝ) (hb : g 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ, 0 ≤ η → η < δ → g η ≤ b := by
  have hh : ∀ᶠ η in nhds (0:ℝ), g η < b := hg.continuousAt (gt_mem_nhds hb)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨δ, hδ, fun η hη₀ hη => ?_⟩
  exact (h (show dist η (0:ℝ) < δ by simpa [Real.dist_eq, abs_of_nonneg hη₀] using hη)).le

set_option maxHeartbeats 2000000 in
theorem gt82_budget_threshold (C D M₀ ε : ℝ) (hM₀ : 0 < M₀) (hε : 0 < ε) (q : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ, 0 ≤ η → η < δ →
      (1 + C * Real.sqrt η)^q ≤ 17/16 ∧
      C * Real.sqrt η ≤ 1 ∧ D * Real.sqrt η ≤ 1 ∧
      2 * ((9/8:ℝ) * M₀) * ((C + D) * Real.sqrt η) ≤ Real.sqrt ε / 16 ∧
      (12 * D + 4 * C) * Real.sqrt η ≤ ε / (16 * M₀^2) := by
  obtain ⟨δ₁,hδ₁,H₁⟩ := gt82_near_zero (fun η => (1+C*Real.sqrt η)^q) (by fun_prop) (17/16) (by norm_num)
  obtain ⟨δ₂,hδ₂,H₂⟩ := gt82_near_zero (fun η => C*Real.sqrt η) (by fun_prop) 1 (by norm_num)
  obtain ⟨δ₃,hδ₃,H₃⟩ := gt82_near_zero (fun η => D*Real.sqrt η) (by fun_prop) 1 (by norm_num)
  obtain ⟨δ₄,hδ₄,H₄⟩ := gt82_near_zero (fun η => 2*((9/8:ℝ)*M₀)*((C+D)*Real.sqrt η))
    (by fun_prop) (Real.sqrt ε/16) (by simpa using div_pos (Real.sqrt_pos.2 hε) (by norm_num : (0:ℝ)<16))
  obtain ⟨δ₅,hδ₅,H₅⟩ := gt82_near_zero (fun η => (12*D+4*C)*Real.sqrt η)
    (by fun_prop) (ε/(16*M₀^2)) (by simpa using div_pos hε (by positivity : (0:ℝ)<16*M₀^2))
  let δ := min δ₁ (min δ₂ (min δ₃ (min δ₄ δ₅)))
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₃ (lt_min hδ₄ hδ₅)))
  refine ⟨δ,hδ,fun η hη hηδ => ?_⟩
  have h := lt_min_iff.mp hηδ
  have h' := lt_min_iff.mp h.2
  have h'' := lt_min_iff.mp h'.2
  have h''' := lt_min_iff.mp h''.2
  exact ⟨H₁ η hη h.1,H₂ η hη h'.1,H₃ η hη h''.1,H₄ η hη h'''.1,H₅ η hη h'''.2⟩

set_option maxHeartbeats 2000000 in
theorem gt82_small_eps (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1/40000) :
    12*ε ≤ Real.sqrt ε / 16 := by
  have h₀ := Real.sqrt_nonneg ε
  have h₁ := Real.sq_sqrt hε
  have h₂ : Real.sqrt ε ≤ 1/200 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num; exact hε')
  nlinarith only [h₀, h₁, h₂, mul_nonneg h₀ (sub_nonneg.mpr h₂)]

set_option maxHeartbeats 2000000 in
theorem gt82Cut_indic (N : gtPrimeMod) (Ω : Set (gtMod N)) (f : gtMod N → ℝ) :
    gt82Cut N Ω f = fun x => (1 - gtIndic N Ω x) * f x := by
  classical
  funext x
  by_cases hx : x ∈ Ω <;> simp [gt82Cut, gtIndic, hx]

set_option maxHeartbeats 2000000 in
theorem gt82Mass_union_le (N : gtPrimeMod) (Ω Γ : Set (gtMod N)) (ν : gtMod N → ℝ)
    (hν : ∀ x, 0 ≤ ν x) :
    gt82Mass N (Ω ∪ Γ) ν ≤ gt82Mass N Ω ν + gt82Mass N Γ ν := by
  classical
  unfold gt82Mass
  rw [← gtAvg_add]
  apply gtAvg_mono
  intro x
  have hx0 : 0 ≤ ν x + 1 := by linarith only [hν x]
  by_cases hx : x ∈ Ω <;> by_cases hy : x ∈ Γ <;> simp [gtIndic, hx, hy, hx0]

set_option maxHeartbeats 2000000 in
theorem gt82_off_bound (N : gtPrimeMod) (B : Setoid (gtMod N)) (Ω : Set (gtMod N))
    (f ν : gtMod N → ℝ) (hfν : ∀ x, f x ≤ ν x) (β : ℝ) (hβ : β ≤ 1)
    (hUniform : ∀ x, |(1 - gtIndic N Ω x) * gtCondAvg N B (fun y => ν y - 1) x| ≤ β) :
    ∀ x ∉ Ω, gtCondAvg N B f x ≤ 2 := by
  classical
  intro x hx
  have hu := hUniform x
  simp only [gtIndic, ite_eq_right hx, sub_zero, one_mul, gt82Cond_sub_one] at hu
  linarith only [(abs_le.mp hu).2, hβ, gt82Cond_mono N B f ν hfν x]

set_option maxHeartbeats 2000000 in
theorem gt82_corr_of_not_uniform (k : ℕ) (hk : 3 ≤ k) (ν : gtWeights)
    (hν : gtPseudorandom ν k) (N : gtPrimeMod) (R : gtMod N → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hR : ε^(1/(2:ℝ)^k) < gtGowers N (k-1) R) :
    Real.sqrt ε ≤ |gtInner N R (gtDual N (k-1) R)| := by
  have hpow : (2:ℝ)^k = (2:ℝ)^(k-1) * 2 := by
    have h : k - 1 + 1 = k := by omega
    nth_rw 1 [← h]
    rw [pow_succ]
  have hexp : (1/(2:ℝ)^k) * ((2^(k-1) : ℕ) : ℝ) = 1/2 := by
    push_cast
    rw [hpow]
    field_simp
  have he : (ε^(1/(2:ℝ)^k))^(2^(k-1) : ℕ) = Real.sqrt ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le, hexp, Real.sqrt_eq_rpow]
  rw [(gt_prove_DualEstimates k hk ν hν).1 N R |>.1]
  exact he ▸ (pow_le_pow_left₀ (Real.rpow_nonneg hε.le _) hR.le _).trans (le_abs_self _)

def gt82IterativeFixed : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
    ∀ (k K : ℕ), 3 ≤ k → ∀ (A ε C : ℝ), 0 < A → 0 < ε → ε < ε₀ → 0 < C →
      ∃ η₀ C' : ℝ, 0 < η₀ ∧ 0 < C' ∧ C ≤ C' ∧
        ∀ η : ℝ, 0 < η → η < η₀ →
          ∀ E : Set (ContinuousMap (gtDualInterval k) ℝ), IsCompact E →
            ∀ ν : gtWeights, gtPseudorandom ν k → ∀ᶠ N in gtPrimeLimit,
              ∀ (f : gtMod N → ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ ν N x) →
                ∀ (F : Fin K → gtMod N → ℝ),
                  (∀ j x, |F j x| ≤ (1+C*Real.sqrt η)*(ν N x+1)) →
                  ∀ (B : Fin K → Setoid (gtMod N)),
                    (∀ j, gt72Spec N k ν A ε η E
                      (fun x => gtClip k (gtDual N (k-1) (F j) x)) (B j)) →
                    ∀ Ω : Set (gtMod N),
                      gtMeasurable N (gt73Join B) Ω →
                      (gtAvg (gtMod N) fun x => (ν N x+1)*gtIndic N Ω x) ≤ C*Real.sqrt η →
                      (∀ x, |(1-gtIndic N Ω x)*gtCondAvg N (gt73Join B) (fun y => ν N y-1) x| ≤
                        C*Real.sqrt η) →
                      let R := fun x => (1-gtIndic N Ω x)*(f x-gtCondAvg N (gt73Join B) f x)
                      ε^(1/(2:ℝ)^k) < gtGowers N (k-1) R →
                      (∀ x, |(1-gtIndic N Ω x)*gtCondAvg N (gt73Join B) f x| ≤ 1+C'*Real.sqrt η) ∧
                      (∀ x, |R x| ≤ (1+C'*Real.sqrt η)*(ν N x+1)) ∧
                      ∀ Bplus : Setoid (gtMod N),
                        gt72Spec N k ν A ε η E (fun x => gtClip k (gtDual N (k-1) R x)) Bplus →
                        let D := gt73Join (Fin.snoc B Bplus)
                        ∃ Ω' : Set (gtMod N), Ω ⊆ Ω' ∧
                          gtMeasurable N D Ω' ∧
                          (gtAvg (gtMod N) fun x => (ν N x+1)*gtIndic N Ω' x) ≤ C'*Real.sqrt η ∧
                          (∀ x, |(1-gtIndic N Ω' x)*gtCondAvg N D (fun y => ν N y-1) x| ≤
                            C'*Real.sqrt η) ∧
                          (gtAvg (gtMod N) fun x => ((1-gtIndic N Ω x)*gtCondAvg N (gt73Join B) f x)^2)
                            + ε/(2*((2:ℝ)^(2^(k-1)-1 : ℕ))^2) ≤
                            (gtAvg (gtMod N) fun x => ((1-gtIndic N Ω' x)*gtCondAvg N D f x)^2)

set_option maxHeartbeats 2000000 in
theorem gt82_iterative_of_73 (hUniform : gtProp73) : gt82IterativeFixed := by
  classical
  refine ⟨(1/40000 : ℝ), by norm_num, by norm_num, ?_⟩
  intro k K hk A ε C hA hε he hC
  have hε1 : ε < 1 := he.trans (by norm_num)
  obtain ⟨η1, D0, hη1, _, hD0, hUni⟩ :=
    hUniform k (K+1) hk (by omega) A ε hA hε hε1
  let q : ℕ := 2^(k-1)-1
  let M₀ : ℝ := (2:ℝ)^q
  have hM₀ : 0 < M₀ := by dsimp [M₀]; positivity
  obtain ⟨δ, hδ, hBud⟩ := gt82_budget_threshold C D0 M₀ ε hM₀ hε q
  refine ⟨min η1 δ, C+D0, lt_min hη1 hδ, by positivity, by linarith, ?_⟩
  intro η hη hηmin E hE ν hν
  obtain ⟨hη1', hηδ⟩ := lt_min_iff.mp hηmin
  let a := 1+C*Real.sqrt η
  let s := a^q
  have ha : 1 ≤ a := by dsimp [a]; linarith [mul_nonneg hC.le (Real.sqrt_nonneg η)]
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hs : 1 ≤ s := one_le_pow₀ ha
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  obtain ⟨hsa, hCa, hDa, hErrη, hCostη⟩ := hBud η hη.le hηδ
  let E' := gt72ScaleTests k s E
  have hE' : IsCompact E' := gt72ScaleTests_compact k s E hE
  have hU := hUni η hη hη1' E' hE' ν hν
  have hAbs := gt72_dual_eventually_abs_of_scaled k hk ν hν a ha hsa
  have hMean := (tendsto_order.1 hν.1.2).2 (2:ℝ) (by norm_num)
  filter_upwards [hU, hAbs, hMean] with N hUN hAbsN hMeanN
  intro f hf F hF B hB Ω hΩmeas hΩmass hΩuniform
  let R := fun x => (1-gtIndic N Ω x)*(f x-gtCondAvg N (gt73Join B) f x)
  change ε^(1/(2:ℝ)^k) < gtGowers N (k-1) R → _
  intro hR
  have hνN := hν.1.1 N
  have hRcut : gt82Cut N Ω (fun x => f x-gtCondAvg N (gt73Join B) f x) = R :=
    gt82Cut_indic N Ω _
  have hβ : 0 ≤ C*Real.sqrt η := mul_nonneg hC.le (Real.sqrt_nonneg η)
  obtain ⟨hProj, hRmajor⟩ := gt82_majorants N (gt73Join B) Ω f (ν N)
    (fun x => (hf x).1) (fun x => (hf x).2) (C*Real.sqrt η) hβ hΩuniform
  rw [gt82Cut_indic] at hProj
  rw [hRcut] at hRmajor
  have hβle : C*Real.sqrt η ≤ (C+D0)*Real.sqrt η := by
    nlinarith only [mul_nonneg hD0.le (Real.sqrt_nonneg η)]
  refine ⟨fun x => (hProj x).trans (by linarith), fun x => (hRmajor x).trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (by linarith only [hνN x])
  intro Bplus hBplus
  let Bt : Fin (K+1) → Setoid (gtMod N) := Fin.snoc B Bplus
  let D := gt73Join Bt
  let Ft : Fin (K+1) → gtMod N → ℝ := Fin.snoc F R
  let F' := fun j x => a⁻¹ * Ft j x
  have hRef : ∀ x y, D.r x y → (gt73Join B).r x y := by
    intro x y hxy j
    have h : (Bt j.castSucc).r x y := hxy j.castSucc
    have hj : Bt j.castSucc = B j :=
      Fin.snoc_castSucc (α := fun _ => Setoid (gtMod N)) Bplus B j
    rw [hj] at h
    exact h
  have hFt (j : Fin (K+1)) (x : gtMod N) : |Ft j x| ≤ a*(ν N x+1) := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [Ft, a] using hRmajor x
    · simpa [Ft, a] using hF i x
  have hBt (j : Fin (K+1)) : gt72Spec N k ν A ε η E
      (fun x => gtClip k (gtDual N (k-1) (Ft j) x)) (Bt j) := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [Ft, Bt] using hBplus
    · simpa [Ft, Bt] using hB i
  have hF' (j : Fin (K+1)) (x : gtMod N) : |F' j x| ≤ ν N x + 1 := by
    dsimp [F']
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr ha0.le), ← div_eq_inv_mul]
    exact (div_le_iff₀ ha0).2 (by simpa only [mul_comm] using hFt j x)
  have hAbsFt (j : Fin (K+1)) (x : gtMod N) :
      |gtDual N (k-1) (Ft j) x| ≤ (9/8:ℝ)*M₀ := hAbsN _ (hFt j) x
  have hRange (j : Fin (K+1)) (x : gtMod N) :=
    gt72_dual_scaled_range N k a ha (Ft j) x (gt72_dual_bound_range k _ (hAbsFt j x))
  have hB' (j : Fin (K+1)) : gt72Spec N k ν A ε η E'
      (fun x => gtClip k (gtDual N (k-1) (F' j) x)) (Bt j) := by
    refine gt72Spec_scale_down N k ν A ε η s hs E _ _ _ (fun x => ?_) (hBt j)
    rw [gt73Clip k _ (gt72_dual_bound_range k _ (hAbsFt j x)), gt73Clip k _ (hRange j x).1]
    exact (hRange j x).2
  obtain ⟨hNear, Γ, hΓ, hΓmass, hΓuni⟩ := hUN F' hF' Bt hB'
  let H := gtDual N (k-1) R
  have hH : ∀ x, |H x| ≤ (9/8:ℝ)*M₀ := hAbsN _ hRmajor
  have hHnear (x : gtMod N) : |H x - gtCondAvg N D H x| ≤ 2*ε := by
    let G := gtDual N (k-1) (F' (Fin.last K))
    have hHG : H = fun y => s*G y := by
      funext y
      simpa [H, G, Ft, F', s, q] using (hRange (Fin.last K) y).2
    have hGx : |G x - gtCondAvg N D G x| ≤ ε := hNear (Fin.last K) x
    rw [hHG, gt72_condAvg_smul, ← mul_sub, abs_mul, abs_of_nonneg hs0]
    exact (mul_le_mul_of_nonneg_left hGx hs0).trans
      (mul_le_mul_of_nonneg_right (hsa.trans (by norm_num)) hε.le)
  have hCorr := gt82_corr_of_not_uniform k hk ν hν N R ε hε hR
  have hMassΩ : gt82Mass N Ω (ν N) ≤ C*Real.sqrt η := by
    simpa only [gt82Mass, mul_comm (gtIndic N Ω _)] using hΩmass
  have hMassΓ : gt82Mass N Γ (ν N) ≤ D0*Real.sqrt η := by
    simpa only [gt82Mass, mul_comm (gtIndic N Γ _)] using hΓmass
  have hAvg : (gtAvg (gtMod N) fun x => ν N x + 1) ≤ 3 := by
    rw [gtAvg_add, gtAvg_const]
    linarith
  have hCorErr : 2*((9/8:ℝ)*M₀)*(gt82Mass N Ω (ν N)+gt82Mass N Γ (ν N)) +
      2*(2*ε)*(gtAvg (gtMod N) fun x => ν N x + 1) ≤ Real.sqrt ε/8 := by
    have hm : gt82Mass N Ω (ν N)+gt82Mass N Γ (ν N) ≤ (C+D0)*Real.sqrt η := by
      linarith only [hMassΩ, hMassΓ]
    have hb := (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*((9/8:ℝ)*M₀))).trans hErrη
    have ha' := mul_le_mul_of_nonneg_left hAvg (by positivity : 0 ≤ 2*(2*ε))
    linarith only [hb, ha', gt82_small_eps ε hε.le he.le]
  have hCost : 12*gt82Mass N Γ (ν N)+4*gt82Mass N Ω (ν N) ≤ ε/(16*M₀^2) := by
    refine le_trans ?_ hCostη
    linarith only [hMassΩ, hMassΓ]
  have hu := gt82_off_bound N (gt73Join B) Ω f (ν N) (fun x => (hf x).2) _
    hCa hΩuniform
  have hv := gt82_off_bound N D Γ f (ν N) (fun x => (hf x).2) _ hDa hΓuni
  have hEnergy := gt82_exact_increment_from_budget N (gt73Join B) D hRef Ω Γ hΓ f (ν N) H
    (fun x => (hf x).1) (fun x => (hf x).2) hu hv M₀ ε hM₀ hε.le hH hHnear
    (by rw [hRcut]; exact hCorr) hCorErr hCost
  refine ⟨Ω ∪ Γ, Set.subset_union_left, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    exact or_congr (hΩmeas x y (hRef x y hxy)) (hΓ x y hxy)
  · have hm := gt82Mass_union_le N Ω Γ (ν N) hνN
    have h := hm.trans (show gt82Mass N Ω (ν N)+gt82Mass N Γ (ν N) ≤ (C+D0)*Real.sqrt η by
      linarith only [hMassΩ, hMassΓ])
    simpa only [gt82Mass, mul_comm (gtIndic N (Ω ∪ Γ) _)] using h
  · intro x
    have h0 : 0 ≤ (C+D0)*Real.sqrt η := by positivity
    by_cases hx : x ∈ Ω ∪ Γ
    · simpa only [gtIndic, ite_eq_left hx, sub_self, zero_mul, abs_zero] using h0
    · have hy : x ∉ Γ := fun h => hx (Or.inr h)
      have H := (hΓuni x).trans (show D0*Real.sqrt η ≤ (C+D0)*Real.sqrt η by linarith only [hβ])
      simpa only [gtIndic, ite_eq_right hx, ite_eq_right hy] using H
  · simpa only [gt82Energy, gt82Cut_indic, M₀, q] using hEnergy

def claim_3 : Prop := gt82IterativeFixed

set_option maxHeartbeats 2000000 in
theorem prove_claim_3 : claim_3 := gt82_iterative_of_73 gt_prove_prop73

end Audit.A3834

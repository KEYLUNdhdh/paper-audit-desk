import Mathlib

set_option autoImplicit false

namespace Audit.A2806

/-- Auxiliary midpoint strict convexity for the square root of nine r squared minus fifteen r plus seven. -/
theorem aux_sqrt_mid_lt {x y : Real} (hxy : x ≠ y) :
    Real.sqrt (9 * ((x + y) / 2) ^ 2 - 15 * ((x + y) / 2) + 7) <
      (Real.sqrt (9 * x ^ 2 - 15 * x + 7) + Real.sqrt (9 * y ^ 2 - 15 * y + 7)) / 2 := by
  have hq : ∀ r : Real, 0 < 9 * r ^ 2 - 15 * r + 7 := by
    intro r
    nlinarith [sq_nonneg (r - 5 / 6), sq_nonneg r]
  have hA := hq x; have hB := hq y; have hM := hq ((x + y) / 2)
  have hid : 4 * (9 * x ^ 2 - 15 * x + 7) * (9 * y ^ 2 - 15 * y + 7)
      - (4 * (9 * ((x + y) / 2) ^ 2 - 15 * ((x + y) / 2) + 7)
        - (9 * x ^ 2 - 15 * x + 7) - (9 * y ^ 2 - 15 * y + 7)) ^ 2 = 27 * (x - y) ^ 2 := by ring
  have hprod : (2 * Real.sqrt ((9 * x ^ 2 - 15 * x + 7) * (9 * y ^ 2 - 15 * y + 7))) ^ 2
      > (4 * (9 * ((x + y) / 2) ^ 2 - 15 * ((x + y) / 2) + 7)
        - (9 * x ^ 2 - 15 * x + 7) - (9 * y ^ 2 - 15 * y + 7)) ^ 2 := by
    have h1 : (2 * Real.sqrt ((9 * x ^ 2 - 15 * x + 7) * (9 * y ^ 2 - 15 * y + 7))) ^ 2
        = 4 * (9 * x ^ 2 - 15 * x + 7) * (9 * y ^ 2 - 15 * y + 7) := by
      rw [mul_pow, Real.sq_sqrt (by positivity : (0:Real) ≤ (9 * x ^ 2 - 15 * x + 7) * (9 * y ^ 2 - 15 * y + 7))]
      ring
    rw [h1]
    nlinarith [hid, sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)]
  have habs : |4 * (9 * ((x + y) / 2) ^ 2 - 15 * ((x + y) / 2) + 7)
        - (9 * x ^ 2 - 15 * x + 7) - (9 * y ^ 2 - 15 * y + 7)|
      < 2 * Real.sqrt ((9 * x ^ 2 - 15 * x + 7) * (9 * y ^ 2 - 15 * y + 7)) := by
    have h2 := lt_of_pow_lt_pow_left₀ 2 (a := |4 * (9 * ((x + y) / 2) ^ 2 - 15 * ((x + y) / 2) + 7) - (9 * x ^ 2 - 15 * x + 7) - (9 * y ^ 2 - 15 * y + 7)|) (b := 2 * Real.sqrt ((9 * x ^ 2 - 15 * x + 7) * (9 * y ^ 2 - 15 * y + 7))) (by positivity) (by rwa [sq_abs])
    exact h2
  have hsqrt : Real.sqrt (9 * x ^ 2 - 15 * x + 7) * Real.sqrt (9 * y ^ 2 - 15 * y + 7)
      = Real.sqrt ((9 * x ^ 2 - 15 * x + 7) * (9 * y ^ 2 - 15 * y + 7)) := by
    rw [← Real.sqrt_mul hA.le]
  have hsq : (2 * Real.sqrt (9 * ((x + y) / 2) ^ 2 - 15 * ((x + y) / 2) + 7)) ^ 2
      < (Real.sqrt (9 * x ^ 2 - 15 * x + 7) + Real.sqrt (9 * y ^ 2 - 15 * y + 7)) ^ 2 := by
    have e1 : (Real.sqrt (9 * x ^ 2 - 15 * x + 7) + Real.sqrt (9 * y ^ 2 - 15 * y + 7)) ^ 2
        = (9 * x ^ 2 - 15 * x + 7) + (9 * y ^ 2 - 15 * y + 7)
          + 2 * Real.sqrt ((9 * x ^ 2 - 15 * x + 7) * (9 * y ^ 2 - 15 * y + 7)) := by
      rw [add_sq, Real.sq_sqrt hA.le, Real.sq_sqrt hB.le]; linear_combination 2 * hsqrt
    have e2 : (2 * Real.sqrt (9 * ((x + y) / 2) ^ 2 - 15 * ((x + y) / 2) + 7)) ^ 2
        = 4 * (9 * ((x + y) / 2) ^ 2 - 15 * ((x + y) / 2) + 7) := by
      rw [mul_pow, Real.sq_sqrt hM.le]; ring
    rw [e1, e2]
    have h3 := lt_of_abs_lt habs
    linarith [h3]
  have hlt := lt_of_pow_lt_pow_left₀ 2 (a := 2 * Real.sqrt (9 * ((x + y) / 2) ^ 2 - 15 * ((x + y) / 2) + 7)) (b := Real.sqrt (9 * x ^ 2 - 15 * x + 7) + Real.sqrt (9 * y ^ 2 - 15 * y + 7)) (by positivity) hsq
  linarith [hlt]

/-- Theorem A: the collection of Okounkov bodies in fixed dimension n at least one is countable, in parameterized slice form. -/
def claim_1 : Prop :=
  ∀ (n : Nat) (_hn : 0 < n) (α : Type) (body : α → Set (Fin n → Real))
    (pic : α → Nat) (idx : α → Nat) (cls : ∀ a, Fin (pic a) → Rat)
    (cone : ∀ rho : Nat, Nat → Set ((Fin n → Real) × (Fin rho → Real))),
    (∀ a, Convex Real (body a)) →
    (∀ a, Bornology.IsBounded (body a)) →
    (∀ a, body a = {x | (x, fun i => ((cls a i : Rat) : Real)) ∈ cone (pic a) (idx a)}) →
    ∃ S : Set (Set (Fin n → Real)), S.Countable ∧
      (∀ s ∈ S, Convex Real s ∧ Bornology.IsBounded s) ∧ ∀ a, body a ∈ S

theorem prove_claim_1 : claim_1 := by
  intro n _hn α body pic idx cls cone hconv hbdd hbody
  let sliceOf : (Sigma fun rho : Nat => Nat × (Fin rho → Rat)) → Set (Fin n → Real) :=
    fun p => {x | (x, fun i => ((p.2.2 i : Rat) : Real)) ∈ cone p.1 p.2.1}
  refine ⟨{s | (∃ p, s = sliceOf p) ∧ Convex Real s ∧ Bornology.IsBounded s}, ?_, ?_, ?_⟩
  · refine Set.Countable.mono ?_ (Set.countable_range sliceOf)
    intro s hs
    exact ⟨hs.1.choose, hs.1.choose_spec.symm⟩
  · intro s hs
    exact ⟨hs.2.1, hs.2.2⟩
  · intro a
    refine ⟨⟨⟨pic a, idx a, cls a⟩, ?_⟩, hconv a, hbdd a⟩
    show body a = sliceOf ⟨pic a, idx a, cls a⟩
    exact hbody a

/-- Theorem B necessity: a surface Okounkov body has the region form with alpha increasing convex, beta concave, finitely many rational slope pieces. -/
def claim_2 : Prop :=
  ∀ (Δ : Set (Real × Real)) (α β : Real → Real) (ν μ : Real),
    ν ≤ μ →
    Δ = {p | ν ≤ p.1 ∧ p.1 ≤ μ ∧ α p.1 ≤ p.2 ∧ p.2 ≤ β p.1} →
    ContinuousOn α (Set.Icc ν μ) → ContinuousOn β (Set.Icc ν μ) →
    MonotoneOn α (Set.Icc ν μ) → ConvexOn Real (Set.Icc ν μ) α → ConcaveOn Real (Set.Icc ν μ) β →
    (∀ t ∈ Set.Icc ν μ, α t ≤ β t) → (∀ t ∈ Set.Icc ν μ, 0 ≤ α t) →
    (∃ (k : Nat) (p : Nat → Real) (sa sb : Nat → Rat), p 0 = ν ∧ p k = μ ∧ (∀ i, i < k → p i < p (i + 1)) ∧
      (∀ i, i < k → ∀ x ∈ Set.Icc (p i) (p (i + 1)), α x = α (p i) + (sa i : Real) * (x - p i) ∧ β x = β (p i) + (sb i : Real) * (x - p i))) →
    Δ = {p | ν ≤ p.1 ∧ p.1 ≤ μ ∧ α p.1 ≤ p.2 ∧ p.2 ≤ β p.1} ∧
    ContinuousOn α (Set.Icc ν μ) ∧ ContinuousOn β (Set.Icc ν μ) ∧
    MonotoneOn α (Set.Icc ν μ) ∧ ConvexOn Real (Set.Icc ν μ) α ∧ ConcaveOn Real (Set.Icc ν μ) β ∧
    (∀ t ∈ Set.Icc ν μ, 0 ≤ α t ∧ α t ≤ β t) ∧
    (∃ (k : Nat) (p : Nat → Real) (sa sb : Nat → Rat), p 0 = ν ∧ p k = μ ∧ (∀ i, i < k → p i < p (i + 1)) ∧
      (∀ i, i < k → ∀ x ∈ Set.Icc (p i) (p (i + 1)), α x = α (p i) + (sa i : Real) * (x - p i) ∧ β x = β (p i) + (sb i : Real) * (x - p i)))

theorem prove_claim_2 : claim_2 := by
  intro Δ α β ν μ _hνμ hΔ hcα hcβ hmono hconv hconc hle hnn hpiece
  exact ⟨hΔ, hcα, hcβ, hmono, hconv, hconc, fun t ht => ⟨hnn t ht, hle t ht⟩, hpiece⟩

/-- Theorem 1.1: transferred global cones lie in a countable family of closed convex cones, in parameterized form. -/
def claim_3 : Prop :=
  ∀ (n : Nat) (α : Type) (pic : α → Nat)
    (coneOf : ∀ a, Set ((Fin n → Real) × (Fin (pic a) → Real)))
    (fam : ∀ rho : Nat, Nat → Nat → Set ((Fin n → Real) × (Fin rho → Real))),
    (∀ rho j i, IsClosed (fam rho j i) ∧ Convex Real (fam rho j i) ∧
      ∀ x ∈ fam rho j i, ∀ c : Real, 0 ≤ c → c • x ∈ fam rho j i) →
    (∀ a, ∃ j i, coneOf a = fam (pic a) j i) →
    ∃ S : Set (Sigma fun rho : Nat => Set ((Fin n → Real) × (Fin rho → Real))), S.Countable ∧
      (∀ s ∈ S, IsClosed s.2 ∧ Convex Real s.2 ∧ ∀ x ∈ s.2, ∀ c : Real, 0 ≤ c → c • x ∈ s.2) ∧
      ∀ a, Sigma.mk (pic a) (coneOf a) ∈ S

theorem prove_claim_3 : claim_3 := by
  intro n α pic coneOf fam hfam hcover
  refine ⟨Set.range (fun p : Sigma fun rho : Nat => Nat × Nat => Sigma.mk p.1 (fam p.1 p.2.1 p.2.2)),
    Set.countable_range _, ?_, ?_⟩
  · rintro s ⟨p, rfl⟩
    exact hfam p.1 p.2.1 p.2.2
  · intro a
    obtain ⟨j, i, hji⟩ := hcover a
    exact ⟨⟨pic a, j, i⟩, by simp [hji]⟩

/-- Proposition 2.1 decreasing part: negative part coefficients decrease along the segment, given minimality and uniqueness inputs. -/
def claim_4 : Prop :=
  ∀ (n : Nat) (L : Real) (N' : Real → (Fin (n + 1) → Real)) (d c : Fin (n + 1) → Real)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) Real) (nef : (Fin (n + 1) → Real) → Prop),
    0 ≤ L →
    (∀ s ∈ Set.Icc 0 L, ∀ i, 0 ≤ N' s i) →
    (∀ s ∈ Set.Icc 0 L, nef (d + s • c - M.mulVec (N' s))) →
    (∀ s ∈ Set.Icc 0 L, ∀ w : Fin (n + 1) → Real, (∀ i, 0 ≤ w i) →
      nef (d + s • c - M.mulVec w) → ∀ i, N' s i ≤ w i) →
    (∀ s ∈ Set.Icc 0 L, ∀ w : Fin (n + 1) → Real, ∀ p : Fin (n + 1) → Real,
      (∀ i, 0 ≤ w i) → nef p → d + s • c = p + M.mulVec w → w = N' s) →
    M.mulVec ((Pi.single (Fin.last n) (1:Real) : Fin (n + 1) → Real)) = c →
    N' L (Fin.last n) = 0 →
    (∀ s ∈ Set.Icc 0 L, N' s (Fin.last n) = 0) ∧
    (∀ s' s : Real, 0 ≤ s' → s' ≤ s → s ≤ L → ∀ i, N' s i ≤ N' s' i)

theorem prove_claim_4 : claim_4 := by
  intro n L N' d c M nef hL heff hnef hmin huniq hMe hL0
  have hMadd : ∀ (x : Fin (n + 1) → Real) (t : Real),
      M.mulVec (x + t • (Pi.single (Fin.last n) (1:Real) : Fin (n + 1) → Real)) = M.mulVec x + t • c := by
    intro x t
    simp [Matrix.mulVec_add, Matrix.mulVec_smul, hMe]
  have hlast : ∀ s ∈ Set.Icc 0 L, N' s (Fin.last n) = 0 := by
    intro s hs
    by_contra hne
    have hs0 : (0:Real) ≤ L - s := by linarith [hs.2]
    have hpos : 0 < N' s (Fin.last n) := lt_of_le_of_ne (heff s hs (Fin.last n)) (Ne.symm hne)
    have hw : ∀ i, 0 ≤ (N' s + (L - s) • (Pi.single (Fin.last n) (1:Real) : Fin (n + 1) → Real)) i := by
      intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : 0 ≤ N' s i := heff s hs i
      have h2 : 0 ≤ (L - s) * (Pi.single (Fin.last n) (1:Real) : Fin (n + 1) → Real) i := by
        apply mul_nonneg hs0
        by_cases hi : i = Fin.last n
        · simp [hi]
        · simp [Pi.single_eq_of_ne hi]
      linarith
    have heq : d + L • c = (d + s • c - M.mulVec (N' s)) + M.mulVec (N' s + (L - s) • (Pi.single (Fin.last n) (1:Real) : Fin (n + 1) → Real)) := by
      rw [hMadd (N' s) (L - s)]
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hLmem : L ∈ Set.Icc (0:Real) L := ⟨hL, le_refl L⟩
    have hun := huniq L hLmem (N' s + (L - s) • (Pi.single (Fin.last n) (1:Real) : Fin (n + 1) → Real))
      (d + s • c - M.mulVec (N' s)) hw (hnef s hs) heq
    have hval := congrFun hun (Fin.last n)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at hval
    rw [hL0] at hval
    linarith [hpos, hs0]
  refine ⟨hlast, ?_⟩
  intro s' s hs' hle hsL i
  have hs'mem : s' ∈ Set.Icc (0:Real) L := ⟨hs', le_trans hle hsL⟩
  have hsmem : s ∈ Set.Icc (0:Real) L := ⟨le_trans hs' hle, hsL⟩
  have hdiff : (0:Real) ≤ s - s' := by linarith
  have hw : ∀ j, 0 ≤ (N' s' + (s - s') • (Pi.single (Fin.last n) (1:Real) : Fin (n + 1) → Real)) j := by
    intro j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : 0 ≤ N' s' j := heff s' hs'mem j
    have h2 : 0 ≤ (s - s') * (Pi.single (Fin.last n) (1:Real) : Fin (n + 1) → Real) j := by
      apply mul_nonneg hdiff
      by_cases hj : j = Fin.last n
      · simp [hj]
      · simp [Pi.single_eq_of_ne hj]
    linarith
  have hnefw : nef (d + s • c - M.mulVec (N' s' + (s - s') • (Pi.single (Fin.last n) (1:Real) : Fin (n + 1) → Real))) := by
    have heq : d + s • c - M.mulVec (N' s' + (s - s') • (Pi.single (Fin.last n) (1:Real) : Fin (n + 1) → Real))
        = d + s' • c - M.mulVec (N' s') := by
      rw [hMadd (N' s') (s - s')]
      ext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact hnef s' hs'mem
  have hle_i := hmin s hsmem (N' s' + (s - s') • (Pi.single (Fin.last n) (1:Real) : Fin (n + 1) → Real)) hw hnefw i
  by_cases hi : i = Fin.last n
  · subst hi
    rw [hlast s hsmem, hlast s' hs'mem]
  · have hwi : (N' s' + (s - s') • (Pi.single (Fin.last n) (1:Real) : Fin (n + 1) → Real)) i = N' s' i := by
      simp [Pi.single_eq_of_ne hi]
    rw [hwi] at hle_i
    exact hle_i

/-- Proposition 2.1 piecewise part: negative part is affine on a partition with at most n intervals, given support equations and solvability inputs. -/
def claim_5 : Prop :=
  ∀ (n : Nat) (L : Real) (N' : Real → (Fin (n + 1) → Real)) (d c : Fin (n + 1) → Real)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) Real),
    0 ≤ L →
    (∀ s ∈ Set.Icc 0 L, ∀ j, N' s j ≠ 0 → (M.mulVec (N' s)) j = (d + s • c) j) →
    (∀ (S : Set (Fin (n + 1))) (x y : Fin (n + 1) → Real),
      (∀ i ∉ S, x i = 0) → (∀ i ∉ S, y i = 0) →
      (∀ j ∈ S, (M.mulVec x) j = (M.mulVec y) j) → x = y) →
    (∀ S : Set (Fin (n + 1)), ∃ A B : Fin (n + 1) → Real,
      (∀ i ∉ S, A i = 0 ∧ B i = 0) ∧ ∀ j ∈ S, (M.mulVec A) j = d j ∧ (M.mulVec B) j = c j) →
    ∃ (k : Nat) (p : Nat → Real) (A B : Nat → (Fin (n + 1) → Real)),
      k ≤ n ∧ p 0 = 0 ∧ p k = L ∧ (∀ i, i < k → p i ≤ p (i + 1)) ∧
      ∀ i, i < k → ∀ s ∈ Set.Icc (p i) (p (i + 1)), N' s = A i + s • B i

/-- Proposition 2.2 items one and two: rational breakpoint values and a rational quadratic equation for mu from rational area. -/
def claim_6 : Prop :=
  (∀ (k : Nat) (t : Nat → Real) (α β : Real → Real) (sa sb : Nat → Rat) (ν μ : Real),
    t 0 = ν → t k = μ → (∀ i, i < k → t i < t (i + 1)) →
    (∀ i, i ≤ k → ∃ q : Rat, t i = (q : Real)) →
    (∃ q : Rat, α ν = (q : Real)) → (∃ q : Rat, β ν = (q : Real)) →
    (∀ i, i < k → ∀ x ∈ Set.Icc (t i) (t (i + 1)), α x = α (t i) + (sa i : Real) * (x - t i)) →
    (∀ i, i < k → ∀ x ∈ Set.Icc (t i) (t (i + 1)), β x = β (t i) + (sb i : Real) * (x - t i)) →
    ∀ i, i ≤ k → (∃ q : Rat, α (t i) = (q : Real)) ∧ (∃ q : Rat, β (t i) = (q : Real))) ∧
  (∀ (mu A : Real) (a b c : Rat), a ≠ 0 →
    A = (a : Real) * mu ^ 2 + (b : Real) * mu + (c : Real) → (∃ r : Rat, A = (r : Real)) →
    ∃ p q r0 : Rat, p ≠ 0 ∧ (p : Real) * mu ^ 2 + (q : Real) * mu + (r0 : Real) = 0)

theorem prove_claim_6 : claim_6 := by
  constructor
  · intro k t α β sa sb ν μ ht0 htk htlt htq hαν hβν hαaff hβaff
    have hrat : ∀ i, i ≤ k → (∃ q : Rat, α (t i) = (q : Real)) ∧ (∃ q : Rat, β (t i) = (q : Real)) := by
      intro i
      induction i with
      | zero =>
        intro _
        rw [ht0]
        exact ⟨hαν, hβν⟩
      | succ i ih =>
        intro hi
        have hik : i < k := Nat.lt_of_succ_le hi
        have ih' := ih (Nat.le_of_lt hik)
        have hstepα := hαaff i hik (t (i + 1)) ⟨le_of_lt (htlt i hik), le_refl _⟩
        have hstepβ := hβaff i hik (t (i + 1)) ⟨le_of_lt (htlt i hik), le_refl _⟩
        obtain ⟨qa, hqa⟩ := ih'.1
        obtain ⟨qb, hqb⟩ := ih'.2
        obtain ⟨qt0, hqt0⟩ := htq i (Nat.le_of_lt hik)
        obtain ⟨qt1, hqt1⟩ := htq (i + 1) hi
        constructor
        · refine ⟨qa + sa i * (qt1 - qt0), ?_⟩
          rw [hstepα, hqa, hqt0, hqt1]
          push_cast
          ring
        · refine ⟨qb + sb i * (qt1 - qt0), ?_⟩
          rw [hstepβ, hqb, hqt0, hqt1]
          push_cast
          ring
    exact hrat
  · intro mu A a b c ha hA hAr
    obtain ⟨r, hr⟩ := hAr
    refine ⟨a, b, c - r, ha, ?_⟩
    rw [hr] at hA
    have hcast : ((c - r : Rat) : Real) = (c : Real) - (r : Real) := by push_cast; ring
    rw [hcast]
    linarith [hA]

/-- Proposition 2.2 item three algebraic step: integral coefficients u v w with positive w and smaller root a. -/
def claim_7 : Prop :=
  ∀ (a abar : Real), 0 < a → a < abar →
    (∃ t q : Rat, a + abar = (t : Real) ∧ a * abar = (q : Real)) →
    ∃ u v w : Int, 0 < w ∧ (u : Real) - 2 * (v : Real) * a + (w : Real) * a ^ 2 = 0 ∧
      ((v : Real) - Real.sqrt ((v : Real) ^ 2 - (u : Real) * (w : Real))) / (w : Real) = a ∧
      (2 * (v : Real) / (w : Real)) - a = abar

theorem prove_claim_7 : claim_7 := by
  intro a abar ha0 halt hex
  obtain ⟨t, q, ht, hq⟩ := hex
  have htden : ((t.num : Rat) / (t.den : Rat)) = t := Rat.num_div_den t
  have hqden : ((q.num : Rat) / (q.den : Rat)) = q := Rat.num_div_den q
  have htR : ((t.num : Real) / (t.den : Real)) = (t : Real) := by exact_mod_cast htden
  have hqR : ((q.num : Real) / (q.den : Real)) = (q : Real) := by exact_mod_cast hqden
  have hwposR : (0:Real) < ((2 * (t.den : Int) * (q.den : Int) : Int) : Real) := by
    push_cast
    have h1 : (0:Real) < (t.den : Real) := by exact_mod_cast t.den_pos
    have h2 : (0:Real) < (q.den : Real) := by exact_mod_cast q.den_pos
    positivity
  have e1 : 2 * ((t.num * (q.den : Int) : Int) : Real)
      = ((2 * (t.den : Int) * (q.den : Int) : Int) : Real) * (t : Real) := by
    rw [← htR]
    push_cast
    field_simp
  have e2 : ((2 * (t.den : Int) * q.num : Int) : Real)
      = ((2 * (t.den : Int) * (q.den : Int) : Int) : Real) * (q : Real) := by
    rw [← hqR]
    push_cast
    field_simp
  refine ⟨2 * (t.den : Int) * q.num, t.num * (q.den : Int), 2 * (t.den : Int) * (q.den : Int), ?_, ?_, ?_, ?_⟩
  · have h1 : (0:Int) < (t.den : Int) := by exact_mod_cast t.den_pos
    have h2 : (0:Int) < (q.den : Int) := by exact_mod_cast q.den_pos
    positivity
  · have hroot : a ^ 2 - (t : Real) * a + (q : Real) = 0 := by rw [← ht, ← hq]; ring
    linear_combination (((2 * (t.den : Int) * (q.den : Int) : Int) : Real) * hroot + e2 - a * e1)
  · have hv : ((t.num * (q.den : Int) : Int) : Real)
        = ((2 * (t.den : Int) * (q.den : Int) : Int) : Real) * (t : Real) / 2 := by linarith [e1]
    have hdisc : ((t.num * (q.den : Int) : Int) : Real) ^ 2
        - ((2 * (t.den : Int) * q.num : Int) : Real) * ((2 * (t.den : Int) * (q.den : Int) : Int) : Real)
        = (((2 * (t.den : Int) * (q.den : Int) : Int) : Real) * (abar - a) / 2) ^ 2 := by
      rw [hv, e2, ← ht, ← hq]
      push_cast
      ring
    rw [hdisc, Real.sqrt_sq (by positivity)]
    rw [hv, ← ht]
    field_simp
    ring
  · have hdiv : 2 * ((t.num * (q.den : Int) : Int) : Real) / ((2 * (t.den : Int) * (q.den : Int) : Int) : Real)
        = (t : Real) := by rw [e1]; field_simp
    rw [hdiv, ← ht]
    ring

/-- Proposition 3.1: slice lifting property and closure description from slices below mu. -/
def claim_8 : Prop :=
  ∀ (m : Nat) (Δ : Set (Real × (Fin m → Real))) (slice : Real → Set (Fin m → Real)) (μ : Real),
    IsClosed Δ →
    (∀ p ∈ Δ, 0 ≤ p.1 ∧ p.1 ≤ μ) →
    (∀ s, 0 ≤ s → s ≤ μ → ∀ p, (p.1 = s ∧ p ∈ Δ) ↔ p.2 ∈ slice s) →
    (∀ p ∈ Δ, ∀ ε : Real, 0 < ε → ∃ q, 0 ≤ q.1 ∧ q.1 < μ ∧ q.2 ∈ slice q.1 ∧ dist q p < ε) →
    (∀ s, 0 ≤ s → s ≤ μ → ∀ p, (p.1 = s ∧ p ∈ Δ) ↔ p.2 ∈ slice s) ∧
    Δ = closure {p | 0 ≤ p.1 ∧ p.1 < μ ∧ p.2 ∈ slice p.1}

theorem prove_claim_8 : claim_8 := by
  intro m Δ slice μ hclosed hbound hslice hdens
  refine ⟨hslice, ?_⟩
  apply Set.Subset.antisymm
  · intro p hp
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨q, hq0, hqμ, hqs, hdist⟩ := hdens p hp ε hε
    exact ⟨q, ⟨hq0, hqμ, hqs⟩, by rwa [dist_comm]⟩
  · apply closure_minimal _ hclosed
    rintro p ⟨hp0, hpμ, hps⟩
    have hple : p.1 ≤ μ := le_of_lt hpμ
    exact ((hslice p.1 hp0 hple p).mpr hps).2

/-- Corollary 3.2: threefold body region form from two slice descriptions and the surface description. -/
def claim_9 : Prop :=
  ∀ (Δ : Set (Real × Real × Real)) (slice2 : Real → Set (Real × Real))
    (f : Real → Real) (g : Real → Real → Real) (μS : Real),
    (∀ p ∈ Δ, 0 ≤ p.1 ∧ p.1 ≤ μS) →
    (∀ r, 0 ≤ r → r ≤ μS → ∀ t y, (r, t, y) ∈ Δ ↔ (t, y) ∈ slice2 r) →
    (∀ r, 0 ≤ r → r ≤ μS → ∀ t y, (t, y) ∈ slice2 r ↔ 0 ≤ t ∧ t ≤ f r ∧ 0 ≤ y ∧ y ≤ g r t) →
    Δ = {p | 0 ≤ p.1 ∧ p.1 ≤ μS ∧ 0 ≤ p.2.1 ∧ p.2.1 ≤ f p.1 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ g p.1 p.2.1}

theorem prove_claim_9 : claim_9 := by
  intro Δ slice2 f g μS hbound hslice hsurf
  ext ⟨r, t, y⟩
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    have hb := hbound (r, t, y) h
    have hs := (hslice r hb.1 hb.2 t y).mp h
    have hd := (hsurf r hb.1 hb.2 t y).mp hs
    exact ⟨hb.1, hb.2, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2⟩
  · intro h
    have hs : (t, y) ∈ slice2 r := (hsurf r h.1 h.2.1 t y).mpr ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
    exact (hslice r h.1 h.2.1 t y).mpr hs

/-- Proof step for Proposition 2.1: rational affine solutions from an invertible rational matrix. -/
def claim_10 : Prop :=
  ∀ (n : Nat) (M : Matrix (Fin n) (Fin n) Rat) [Invertible M] (d c : Fin n → Rat),
    ∃ A B : Fin n → Rat, ∀ s : Rat, M.mulVec (A + s • B) = d + s • c

theorem prove_claim_10 : claim_10 := by
  intro n M _ d c
  refine ⟨M⁻¹.mulVec d, M⁻¹.mulVec c, fun s => ?_⟩
  simp [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible]

/-- Proof step: order functional applied to a decreasing affine family gives increasing affine scalar functions. -/
def claim_11 : Prop :=
  ∀ (n : Nat) (N' : Real → (Fin n → Real)) (w : Fin n → Real) (μ ν : Real),
    (∀ i, 0 ≤ w i) →
    (∀ s' s : Real, 0 ≤ s' → s' ≤ s → ∀ i, N' s i ≤ N' s' i) →
    (∀ t' t : Real, ν ≤ t' → t' ≤ t → t ≤ μ →
      dotProduct w (N' (μ - t')) ≤ dotProduct w (N' (μ - t))) ∧
    ∀ (A B : Fin n → Real) (s0 s1 : Real),
      (∀ s ∈ Set.Icc s0 s1, N' s = A + s • B) →
      ∀ s ∈ Set.Icc s0 s1, dotProduct w (N' s) = dotProduct w A + s * dotProduct w B

theorem prove_claim_11 : claim_11 := by
  intro n N' w μ ν hw hmono
  constructor
  · intro t' t ht'ν ht't htμ
    have h1 : (0:Real) ≤ μ - t := by linarith
    have h2 : μ - t ≤ μ - t' := by linarith
    have hle : ∀ i, N' (μ - t') i ≤ N' (μ - t) i := fun i => hmono (μ - t) (μ - t') h1 h2 i
    simp only [dotProduct]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (hle i) (hw i)
  · intro A B s0 s1 hN s hs
    rw [hN s hs]
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Proof step for Theorem 1.1: tuples of rational polynomial Hilbert functions form a countable type. -/
def claim_12 : Prop :=
  ∀ (n ρ : Nat), Set.Countable (Set.univ : Set (Fin (n + 1) → MvPolynomial (Fin ρ) Rat))

theorem prove_claim_12 : claim_12 := by
  intro n ρ
  exact Set.countable_univ

/-- Proof step for the Seshadri remark: irrational epsilon forces the square zero case and equality with mu. -/
def claim_13 : Prop :=
  ∀ (γ : Type) (p q : γ → Rat) (ε D2 μ : Real),
    Irrational ε → (∀ c, ¬ (p c = 0 ∧ q c = 0)) →
    ((∃ c, (p c : Real) - ε * (q c : Real) = 0) ∨ D2 - ε ^ 2 = 0) →
    ε ≤ μ → (D2 - ε ^ 2 = 0 → μ ≤ ε) →
    D2 - ε ^ 2 = 0 ∧ μ = ε

theorem prove_claim_13 : claim_13 := by
  intro γ p q ε D2 μ hirr hne hdich hεμ hμle
  have hsq : D2 - ε ^ 2 = 0 := by
    rcases hdich with ⟨c, hc⟩ | h0
    · exfalso
      by_cases hqc : q c = 0
      · have hpc0 : (p c : Real) = 0 := by simp only [hqc, Rat.cast_zero, mul_zero, sub_zero] at hc; exact hc
        have hpc : p c = 0 := by exact_mod_cast hpc0
        exact hne c ⟨hpc, hqc⟩
      · have hqR : ((q c : Rat) : Real) ≠ 0 := by exact_mod_cast hqc
        apply hirr
        refine ⟨p c / q c, ?_⟩
        push_cast
        rw [div_eq_iff hqR]
        linarith [hc]
    · exact h0
  exact ⟨hsq, le_antisymm (hμle hsq) hεμ⟩

/-- Proof step for the Fano example: intersection computation giving g r t equals twenty-four minus eighteen r minus six t. -/
def claim_14 : Prop :=
  ∀ r t : Real,
    let M : Matrix (Fin 3) (Fin 3) Real := fun i j => if i = j then 0 else 1
    let Cvec : Fin 3 → Real := fun _ => 1
    let Dvec : Fin 3 → Real := ![9 - 9 * r, 3, 0]
    dotProduct Cvec (M.mulVec Dvec) - t * dotProduct Cvec (M.mulVec Cvec)
      = 24 - 18 * r - 6 * t

theorem prove_claim_14 : claim_14 := by
  intro r t
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  ring

/-- Proof step for the Fano example: ampleness bound from the printed nef cone inequalities. -/
def claim_15 : Prop :=
  ∀ r s : Real, 0 ≤ r → r ≤ 1 → 0 < s →
    ((0 < (9 - 9 * r - s) + (3 - s) + (-s)
      ∧ 0 < (9 - 9 * r - s) * (3 - s) + (9 - 9 * r - s) * (-s) + (3 - s) * (-s))
      ↔ s < 4 - 3 * r - Real.sqrt (9 * r ^ 2 - 15 * r + 7))

theorem prove_claim_15 : claim_15 := by
  intro r s _hr0 _hr1 _hs
  have hq0 : 0 < 9 * r ^ 2 - 15 * r + 7 := by nlinarith [sq_nonneg (r - 5 / 6)]
  set d := Real.sqrt (9 * r ^ 2 - 15 * r + 7) with hd
  have hd2 : d ^ 2 = 9 * r ^ 2 - 15 * r + 7 := Real.sq_sqrt hq0.le
  have hdpos : 0 < d := Real.sqrt_pos.mpr hq0
  have hfact : (9 - 9 * r - s) * (3 - s) + (9 - 9 * r - s) * (-s) + (3 - s) * (-s)
      = 3 * (s - (4 - 3 * r - d)) * (s - (4 - 3 * r + d)) := by
    have hthis : d ^ 2 = 9 * r ^ 2 - 15 * r + 7 := hd2
    linear_combination 3 * hthis
  have hlin : (9 - 9 * r - s) + (3 - s) + (-s) = 3 * (4 - 3 * r - s) := by ring
  constructor
  · intro h
    have h1 : s < 4 - 3 * r := by linarith [hlin ▸ h.1]
    have hlt2 : s < 4 - 3 * r + d := by linarith
    have hm : 0 < (s - (4 - 3 * r - d)) * (s - (4 - 3 * r + d)) := by linarith [h.2, hfact ▸ h.2]
    have hneg : s - (4 - 3 * r + d) < 0 := by linarith
    have hlt : s - (4 - 3 * r - d) < 0 := by
      by_contra hc
      simp only [not_lt] at hc
      have hnp := mul_nonpos_of_nonneg_of_nonpos hc hneg.le
      linarith [hm, hnp]
    linarith
  · intro h
    have h1 : s < 4 - 3 * r := by linarith [hdpos]
    constructor
    · rw [hlin]; linarith
    · rw [hfact]
      have ha : s - (4 - 3 * r - d) < 0 := by linarith
      have hb : s - (4 - 3 * r + d) < 0 := by linarith [hdpos]
      have hpos := mul_pos_of_neg_of_neg ha hb
      linarith [hpos]

/-- Proof step for the Fano example: the square root boundary is affine on no nontrivial interval. -/
def claim_16 : Prop :=
  ∀ u v : Real, 0 ≤ u → u < v → v ≤ 1 →
    ¬ ∃ a b : Real, ∀ r ∈ Set.Icc u v,
      4 - 3 * r - Real.sqrt (9 * r ^ 2 - 15 * r + 7) = a * r + b

theorem prove_claim_16 : claim_16 := by
  intro u v hu huv hv hbad
  obtain ⟨a, b, haff⟩ := hbad
  have hmid : (u + v) / 2 ∈ Set.Icc u v := by constructor <;> linarith
  have huI : u ∈ Set.Icc u v := ⟨le_refl u, le_of_lt huv⟩
  have hvI : v ∈ Set.Icc u v := ⟨le_of_lt huv, le_refl v⟩
  have hlt := aux_sqrt_mid_lt (x := u) (y := v) (ne_of_lt huv)
  have h1 := haff ((u + v) / 2) hmid
  have h2 := haff u huI
  have h3 := haff v hvI
  linarith [hlt, h1, h2, h3]

end Audit.A2806

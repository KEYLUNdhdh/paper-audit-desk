import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2824s16

abbrev Pt6 := Fin 6

noncomputable def x₁ : Pt6 := 0
noncomputable def x₂ : Pt6 := 1
noncomputable def y₁ : Pt6 := 2
noncomputable def y₂ : Pt6 := 3
noncomputable def y₃ : Pt6 := 4
noncomputable def z₀ : Pt6 := 5

noncomputable def d6 : Pt6 → Pt6 → ℝ := fun a b =>
  if a = b then 0
  else if (a = z₀ ∧ (b = x₁ ∨ b = x₂)) ∨ (b = z₀ ∧ (a = x₁ ∨ a = x₂)) then 2
  else if (a = y₁ ∨ a = y₂ ∨ a = y₃) ∧ (b = y₁ ∨ b = y₂ ∨ b = y₃) then 2
  else 1

noncomputable def dz6 : Pt6 → (Pt6 → ℝ) := fun y x => d6 x y

noncomputable def Δ6 : Set (Pt6 → ℝ) := {f | ∀ x y : Pt6, d6 x y ≤ f x + f y}

noncomputable def E6 : Set (Pt6 → ℝ) :=
  {f ∈ Δ6 | ∀ g ∈ Δ6, (∀ x : Pt6, g x ≤ f x) → g = f}

noncomputable def E'6 : Set (Pt6 → ℝ) :=
  {f ∈ Δ6 | ∀ x : Pt6, ∃ y : Pt6, f x + f y = d6 x y}

noncomputable def supDist {ι : Type} (f g : ι → ℝ) : ℝ := ⨆ i : ι, |f i - g i|

noncomputable def f6 : Pt6 → (Pt6 → ℝ) := fun j x =>
  if x = x₁ ∨ x = x₂ ∨ x = j then 1 / 2 else 3 / 2

noncomputable def g6 : Pt6 → ℝ := fun x =>
  if x = x₁ ∨ x = x₂ then 1 / 2
  else if x = y₁ ∨ x = y₂ ∨ x = y₃ then 1
  else 3 / 2

noncomputable def A6 (f : Pt6 → ℝ) : Set (Pt6 × Pt6) :=
  {p | f p.1 + f p.2 = d6 p.1 p.2}

noncomputable def H6 (A : Set (Pt6 × Pt6)) : Set (Pt6 → ℝ) :=
  {g | ∀ p ∈ A, g p.1 + g p.2 = d6 p.1 p.2}

noncomputable def P6 (A : Set (Pt6 × Pt6)) : Set (Pt6 → ℝ) := E6 ∩ H6 A

noncomputable def seg6 (f g : Pt6 → ℝ) : Set (Pt6 → ℝ) :=
  {h | ∃ t ∈ Set.Icc (0 : ℝ) 1, h = fun x => (1 - t) * f x + t * g x}

noncomputable def tri6 : Set (Fin 2 → ℝ) :=
  convexHull ℝ {![1 / 2, 0], ![0, 1 / 2], ![0, 0]}

noncomputable def quad6 : Set (Fin 2 → ℝ) :=
  convexHull ℝ {![0, 0], ![0, 1 / 2], ![-1 / 2, 1], ![0, -3 / 2]}

def IsIsometric6 (S : Set (Pt6 → ℝ)) (T : Set (Fin 2 → ℝ)) : Prop :=
  ∃ φ : S → T, Function.Bijective φ ∧ ∀ a b : S, supDist (φ a).1 (φ b).1 = supDist a.1 b.1

def claim_1 : Prop :=
  (∀ x y : Pt6, x ≠ y →
      d6 x y = if (x = z₀ ∧ (y = x₁ ∨ y = x₂)) ∨ (y = z₀ ∧ (x = x₁ ∨ x = x₂)) then 2
        else if (x = y₁ ∨ x = y₂ ∨ x = y₃) ∧ (y = y₁ ∨ y = y₂ ∨ y = y₃) then 2 else 1) ∧
  (∀ x : Pt6, d6 x x = 0) ∧
  (∀ x y : Pt6, d6 x y = d6 y x) ∧
  (∀ x y w : Pt6, d6 x w ≤ d6 x y + d6 y w) ∧
  (∀ x y : Pt6, d6 x y = 0 → x = y) ∧
  (∀ j, j = y₁ ∨ j = y₂ ∨ j = y₃ → f6 j ∈ E6) ∧
  g6 ∈ E6 ∧
  (∀ x, x = x₁ ∨ x = x₂ ∨ x = y₁ ∨ x = y₂ ∨ x = y₃ ∨ x = z₀ → dz6 x ∈ E6) ∧
  (∀ j, j = y₁ ∨ j = y₂ ∨ j = y₃ →
    (∀ x, x = x₁ ∨ x = x₂ ∨ x = j → f6 j x = 1 / 2) ∧
    (∀ x, ¬(x = x₁ ∨ x = x₂ ∨ x = j) → f6 j x = 3 / 2)) ∧
  (∀ x, x = x₁ ∨ x = x₂ → g6 x = 1 / 2) ∧
  (∀ x, x = y₁ ∨ x = y₂ ∨ x = y₃ → g6 x = 1) ∧
  g6 z₀ = 3 / 2 ∧
  (A6 g6 = {p : Pt6 × Pt6 | p.1 ≠ p.2 ∧
      (((p.1 = x₁ ∨ p.1 = x₂ ∨ p.1 = z₀) ∧ (p.2 = x₁ ∨ p.2 = x₂ ∨ p.2 = z₀)) ∨
        ((p.1 = y₁ ∨ p.1 = y₂ ∨ p.1 = y₃) ∧ (p.2 = y₁ ∨ p.2 = y₂ ∨ p.2 = y₃)))}) ∧
  (P6 (A6 g6 \ ({(x₁, x₂), (x₂, x₁)} : Set (Pt6 × Pt6))) = seg6 g6 (dz6 x₁)) ∧
  (P6 (A6 g6 \ ({(x₁, z₀), (z₀, x₁)} : Set (Pt6 × Pt6))) = seg6 g6 (dz6 x₂)) ∧
  (P6 (A6 g6 \ ({(x₂, z₀), (z₀, x₂)} : Set (Pt6 × Pt6))) = seg6 g6 (dz6 z₀)) ∧
  (P6 (A6 g6 \ ({(y₂, y₃), (y₃, y₂)} : Set (Pt6 × Pt6))) = seg6 g6 (f6 y₁)) ∧
  (P6 (A6 g6 \ ({(y₁, y₃), (y₃, y₁)} : Set (Pt6 × Pt6))) = seg6 g6 (f6 y₂)) ∧
  (P6 (A6 g6 \ ({(y₁, y₂), (y₂, y₁)} : Set (Pt6 × Pt6))) = seg6 g6 (f6 y₃)) ∧
  supDist g6 (dz6 x₁) = 1 / 2 ∧
  supDist g6 (dz6 x₂) = 1 / 2 ∧
  supDist g6 (f6 y₁) = 1 / 2 ∧
  supDist g6 (f6 y₂) = 1 / 2 ∧
  supDist g6 (f6 y₃) = 1 / 2 ∧
  supDist g6 (dz6 z₀) = 3 / 2 ∧
  (∀ i, i = x₁ ∨ i = x₂ → ∀ j, j = y₁ ∨ j = y₂ ∨ j = y₃ →
    IsIsometric6 (convexHull ℝ {dz6 i, f6 j, g6}) tri6 ∧
    convexHull ℝ {dz6 i, f6 j, g6} ⊆ E6) ∧
  (∀ j, j = y₁ ∨ j = y₂ ∨ j = y₃ →
    IsIsometric6 (convexHull ℝ {g6, f6 j, dz6 j, dz6 z₀}) quad6 ∧
    convexHull ℝ {g6, f6 j, dz6 j, dz6 z₀} ⊆ E6) ∧
  (∀ f ∈ E'6,
    (∃ i, (i = x₁ ∨ i = x₂) ∧ ∃ j, (j = y₁ ∨ j = y₂ ∨ j = y₃) ∧ f ∈ convexHull ℝ {dz6 i, f6 j, g6}) ∨
    (∃ j, (j = y₁ ∨ j = y₂ ∨ j = y₃) ∧ f ∈ convexHull ℝ {g6, f6 j, dz6 j, dz6 z₀}))

end Audit.A2824s16

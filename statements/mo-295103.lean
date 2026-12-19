import Mathlib

/-!
# Finite translation surfaces with Veech groups that are non-elementary Fuchsian groups of the second kind?

Source: https://mathoverflow.net/questions/295103
Credit: @qadmium
Conventions: Herrlich–Randecker, https://arxiv.org/abs/1612.06877 §1 (finite completion,
orientation-preserving affine maps), and Lehnert, https://arxiv.org/abs/1404.2110 §1.1.
X is the compact completion. The flat coordinate near x is the e(x)-th power of
a centered chart, with cone angle 2πe(x). The orbit of i is viewed in the disk.
-/

namespace OMA.S_mo_295103

open Set Filter Topology

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def actPlane (A : Mat) (z : ℂ) : ℂ :=
  ⟨A 0 0 * z.re + A 0 1 * z.im, A 1 0 * z.re + A 1 1 * z.im⟩

noncomputable def diskImage (A : Mat) : ℂ :=
  let z := (A 0 0 * Complex.I + A 0 1) / (A 1 0 * Complex.I + A 1 1)
  (z - Complex.I) / (z + Complex.I)

def limitSet (Γ : Set Mat) : Set ℂ :=
  {z | ‖z‖ = 1} ∩ closure (diskImage '' Γ)

def TranslationAtlas {X : Type} [TopologicalSpace X] (S : Set X)
    (e : X → ℕ) (c : X → OpenPartialHomeomorph X ℂ) : Prop :=
  S.Finite ∧ (Sᶜ : Set X).Nonempty ∧
  (∀ x, 0 < e x ∧ (x ∉ S → e x = 1)) ∧
  (∀ x, x ∈ (c x).source ∧ c x x = 0 ∧ ∀ y ∈ (c x).source, y ∈ S → y = x) ∧
  ∀ x y, y ∈ (c x).source → y ∉ S →
    ∀ᶠ z in 𝓝 y, (c x z) ^ e x = c y z + (c x y) ^ e x

def veech {X : Type} [TopologicalSpace X] (S : Set X)
    (c : X → OpenPartialHomeomorph X ℂ) : Set Mat :=
  {A | A.det = 1 ∧ ∃ f : X ≃ₜ X, (∀ x, f x ∈ S ↔ x ∈ S) ∧
    ∀ x ∉ S, ∀ᶠ z in 𝓝 x, c (f x) (f z) = actPlane A (c x z)}

theorem main :
    ∃ (X : Type) (_ : TopologicalSpace X),
      T2Space X ∧ CompactSpace X ∧ ConnectedSpace X ∧
      ∃ (S : Set X) (e : X → ℕ) (c : X → OpenPartialHomeomorph X ℂ),
        TranslationAtlas S e c ∧ IsDiscrete (veech S c) ∧
        (limitSet (veech S c)).Infinite ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧ z ∉ limitSet (veech S c) := by
  sorry

end OMA.S_mo_295103

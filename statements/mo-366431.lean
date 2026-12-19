import Mathlib

/-!
# Is a homotopy sphere with maximum Morse perfection actually diffeomorphic to a standard sphere?

Source: https://mathoverflow.net/questions/366431
Credit: @qadmium
Conventions: Conditions (i) and (ii) in the question. At a critical point the derivative of the coordinate differential is the Hessian as a map to the dual space. The parameter sphere has the standard smooth structure. See also Wrazidlo, arXiv:1707.08646, Definition 2.5.
-/

namespace OMA.S_mo_366431

open scoped ContDiff Manifold

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Sphere (n : ℕ) := ↥(Metric.sphere (0 : E (n + 1)) 1)

def TwoPointMorse (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
    (f : M → ℝ) : Prop :=
  ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ f ∧
  ∃ a b : M, a ≠ b ∧ ∀ y : M,
    let e := chartAt (E n) y
    let D := fderiv ℝ (f ∘ e.symm)
    (D (e y) = 0 ↔ y = a ∨ y = b) ∧
      (D (e y) = 0 → Function.Injective (fderiv ℝ D (e y)))

def FamilyDimensions (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (E n) M] :
    Set ℕ :=
  {k | ∃ p : Sphere k × M → ℝ,
    ContMDiff (𝓘(ℝ, E k).prod 𝓘(ℝ, E n)) 𝓘(ℝ, ℝ) ∞ p ∧
    (∀ x : Sphere k, TwoPointMorse n (fun y => p (x, y))) ∧
    ∀ (x : Sphere k) (y : M), p (x, y) = -p (-x, y)}

theorem main :
    ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M],
      Nonempty (ContinuousMap.HomotopyEquiv M (Sphere n)) →
      IsGreatest (FamilyDimensions n M) n →
      Nonempty (Diffeomorph 𝓘(ℝ, E n) 𝓘(ℝ, E n) M (Sphere n) ∞) := by
  sorry

end OMA.S_mo_366431

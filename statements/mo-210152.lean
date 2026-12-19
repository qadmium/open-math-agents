import Mathlib

/-!
# Can every hyperelliptic genus 3 surface be minimally immersed in flat $T^3$

Source: https://mathoverflow.net/questions/210152
Credit: @qadmium
Conventions: Bastianelli–Pirola, arXiv:1402.1653, p. 3 (periodic surfaces). The lattice can depend on the surface. Riemann–Hurwitz gives eight branch values for the double cover. Local lifts are conformal immersions and harmonic, equivalently minimal (Alarcón–Forstnerič, arXiv:1408.5315, §2).
-/

namespace OMA.S_mo_210152

open scoped Manifold ContDiff

abbrev Space := EuclideanSpace ℝ (Fin 3)

def HyperellipticThree (M : Type) [TopologicalSpace M] [ChartedSpace ℂ M] : Prop :=
  ∃ h : M → OnePoint ℂ, ∃ B : Set (OnePoint ℂ),
    B.ncard = 8 ∧
    (∀ y ∈ B, {p | h p = y}.ncard = 1) ∧
    (∀ y ∉ B, {p | h p = y}.ncard = 2) ∧
    ∀ p : M,
      let a := chartAt ℂ p
      ∃ U : Set ℂ, IsOpen U ∧ a p ∈ U ∧ U ⊆ a.target ∧
        ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧
          ((∀ z ∈ U, h (a.symm z) = (g z : OnePoint ℂ)) ∨
           (∀ z ∈ U,
             (g z = 0 ∧ h (a.symm z) = OnePoint.infty) ∨
             (g z ≠ 0 ∧ h (a.symm z) = ((g z)⁻¹ : ℂ))))

def MinimalPatch (u : ℂ → Space) (U : Set ℂ) : Prop :=
  ContDiffOn ℝ ∞ u U ∧
  ∀ z ∈ U,
    let dx := fun w => fderiv ℝ u w 1
    let dy := fun w => fderiv ℝ u w Complex.I
    0 < ‖dx z‖ ∧ ‖dx z‖ = ‖dy z‖ ∧ inner ℝ (dx z) (dy z) = 0 ∧
      fderiv ℝ dx z 1 + fderiv ℝ dy z Complex.I = 0

def PeriodicImmersion (M : Type) [TopologicalSpace M] [ChartedSpace ℂ M] : Prop :=
  ∃ b : Module.Basis (Fin 3) ℝ Space, ∃ f : M → Space,
    ∀ p : M,
      let a := chartAt ℂ p
      ∃ U : Set ℂ, IsOpen U ∧ a p ∈ U ∧ U ⊆ a.target ∧
        ∃ u : ℂ → Space, MinimalPatch u U ∧
          ∀ z ∈ U, ∃ c : Fin 3 → ℤ,
            u z - f (a.symm z) = ∑ i, (c i : ℝ) • b i

theorem main :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ConnectedSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ∞ M],
      HyperellipticThree M → PeriodicImmersion M := by
  sorry

end OMA.S_mo_210152

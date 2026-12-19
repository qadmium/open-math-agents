import Mathlib

/-!
# Lower bound for $h^0(X, \operatorname{Sym}^n \Omega_X)$

Source: https://mathoverflow.net/questions/430570
Credit: @qadmium
Conventions: Smooth compact complex surfaces. See Polizzi and Roulleau, arXiv:2212.02412, §5, Problem 1. General type means a pluricanonical map has rank two somewhere. Symmetric covectors are homogeneous polynomials on tangent vectors. Extending coefficients by zero outside charts makes linear independence intrinsic.
-/

namespace OMA.S_mo_430570

open scoped Manifold ContDiff

abbrev Plane := Fin 2 → ℂ
abbrev Coeff (n : ℕ) := Fin (n + 1) → ℂ
abbrev FieldOfCoeffs (n : ℕ) (X : Type) := X → Plane → Coeff n

noncomputable def evaluate {n : ℕ} (a : Coeff n) (v : Plane) : ℂ :=
  ∑ j : Fin (n + 1), a j * v 0 ^ j.val * v 1 ^ (n - j.val)

variable {X : Type} [TopologicalSpace X] [ChartedSpace Plane X]

noncomputable def transition (i j : X) (z : Plane) : Plane :=
  chartAt Plane j ((chartAt Plane i).symm z)

def SymmetricSection {n : ℕ} (s : FieldOfCoeffs n X) : Prop :=
  (∀ i, DifferentiableOn ℂ (s i) (chartAt Plane i).target) ∧
  (∀ i z, z ∉ (chartAt Plane i).target → s i z = 0) ∧
  ∀ i j x : X, x ∈ (chartAt Plane i).source → x ∈ (chartAt Plane j).source →
    ∀ v : Plane, evaluate (s i (chartAt Plane i x)) v =
      evaluate (s j (chartAt Plane j x)) (fderiv ℂ (transition i j) (chartAt Plane i x) v)

def Pluricanonical (m : ℕ) (s : X → Plane → ℂ) : Prop :=
  (∀ i, DifferentiableOn ℂ (s i) (chartAt Plane i).target) ∧
  ∀ i j x : X, x ∈ (chartAt Plane i).source → x ∈ (chartAt Plane j).source →
    s i (chartAt Plane i x) = s j (chartAt Plane j x) *
      LinearMap.det (fderiv ℂ (transition i j) (chartAt Plane i x)).toLinearMap ^ m

def GeneralType (X : Type) [TopologicalSpace X] [ChartedSpace Plane X] : Prop :=
  ∃ (m : ℕ) (s : X → Plane → ℂ) (t : Fin 2 → X → Plane → ℂ),
    0 < m ∧ Pluricanonical m s ∧ (∀ j, Pluricanonical m (t j)) ∧
    ∃ (i : X) (z : Plane), z ∈ (chartAt Plane i).target ∧ s i z ≠ 0 ∧
      LinearMap.det (fderiv ℂ (fun w : Plane => fun j : Fin 2 => t j i w / s i w) z).toLinearMap ≠ 0

def GloballyGenerated (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace Plane X] : Prop :=
  ∀ i x : X, x ∈ (chartAt Plane i).source → ∀ a : Coeff n,
    ∃ s : FieldOfCoeffs n X, SymmetricSection s ∧ s i (chartAt Plane i x) = a

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      [ChartedSpace Plane X] [IsManifold 𝓘(ℂ, Plane) ∞ X],
      GeneralType X → ∀ n : ℕ, GloballyGenerated n X →
        ∃ s : Fin ((n + 2) * (n + 1) / 2) → FieldOfCoeffs n X,
          (∀ i, SymmetricSection (s i)) ∧ LinearIndependent ℂ s := by
  sorry

end OMA.S_mo_430570

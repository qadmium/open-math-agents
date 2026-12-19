import Mathlib

/-!
# Are there paths of non-degenerate $2$-forms joining two symplectic structures on open $4$-manifolds?

Source: https://mathoverflow.net/questions/390272
Credit: @qadmium
Conventions: Open means noncompact without boundary. Cohomology is ordinary real de Rham cohomology. The path is continuous in the smooth topology and fixed off one common compact set, possibly larger than the one for the endpoints. Intermediate forms need not be closed. The question includes Euclidean four-space.
-/

namespace OMA.S_mo_390272

open scoped Manifold ContDiff

abbrev E := EuclideanSpace ℝ (Fin 4)
abbrev Alt (k : ℕ) := ContinuousAlternatingMap ℝ E ℝ (Fin k)
abbrev LocalForms (M : Type) (k : ℕ) := M → E → Alt k

variable {M : Type} [TopologicalSpace M] [ChartedSpace E M]

def SmoothForm {k : ℕ} (α₀ : LocalForms M k) : Prop :=
  (∀ a, ContDiffOn ℝ ∞ (α₀ a) (chartAt E a).target) ∧
  ∀ a b x : M, x ∈ (chartAt E a).source → x ∈ (chartAt E b).source →
    let transition := fun u => chartAt E b ((chartAt E a).symm u)
    α₀ a (chartAt E a x) = (α₀ b (chartAt E b x)).compContinuousLinearMap
      (fderiv ℝ transition (chartAt E a x))

def Nondegenerate (α₀ : LocalForms M 2) : Prop :=
  SmoothForm α₀ ∧ ∀ a, ∀ u ∈ (chartAt E a).target,
    ∀ v : E, (∀ w : E, α₀ a u ![v, w] = 0) → v = 0

def Symplectic (α₀ : LocalForms M 2) : Prop :=
  Nondegenerate α₀ ∧ ∀ a, ∀ u ∈ (chartAt E a).target, extDeriv (α₀ a) u = 0

def Cohomologous (α₀ α₁ : LocalForms M 2) : Prop :=
  ∃ α : LocalForms M 1, SmoothForm α ∧
    ∀ a, ∀ u ∈ (chartAt E a).target, α₁ a u - α₀ a u = extDeriv (α a) u

def AgreeOn (α₀ α₁ : LocalForms M 2) (S : Set M) : Prop :=
  ∀ a, ∀ x ∈ (chartAt E a).source, x ∈ S → α₀ a (chartAt E a x) = α₁ a (chartAt E a x)

def SmoothTopologyPath (F : unitInterval → LocalForms M 2) : Prop :=
  ∀ (a : M) (k : ℕ), ContinuousOn
    (fun z : unitInterval × E => iteratedFDeriv ℝ k (F z.1 a) z.2)
    (Set.univ ×ˢ (chartAt E a).target)

theorem main :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [SimplyConnectedSpace M] [NoncompactSpace M] [ChartedSpace E M]
      [IsManifold 𝓘(ℝ, E) ∞ M],
      ∀ α₀ α₁ : LocalForms M 2, Symplectic α₀ → Symplectic α₁ → Cohomologous α₀ α₁ →
        (∃ K : Set M, IsCompact K ∧ AgreeOn α₀ α₁ Kᶜ) →
        ∃ (F : unitInterval → LocalForms M 2) (L : Set M),
          IsCompact L ∧ AgreeOn (F 0) α₀ Set.univ ∧ AgreeOn (F 1) α₁ Set.univ ∧
          SmoothTopologyPath F ∧ ∀ t, Nondegenerate (F t) ∧ AgreeOn (F t) α₀ Lᶜ := by
  sorry

end OMA.S_mo_390272

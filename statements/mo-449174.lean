import Mathlib

/-!
# Cheeger constant and isoperimetric ratio

Source: https://mathoverflow.net/questions/449174
Credit: @qadmium
Conventions: Equation (1) of the question. Use smooth embedded separating loops,
as in arXiv:2404.13063v2, §2.1. The Cheeger quotient is minimal among all such loops.
The comparison below concerns every minimizer, with no equal-area assumption.
-/

namespace OMA.S_mo_449174

open Set MeasureTheory
open scoped ContDiff

abbrev E (d : ℕ) := Fin d → ℝ
abbrev Charts (d : ℕ) (M : Type) [TopologicalSpace M] := M → OpenPartialHomeomorph M (E d)
abbrev Tensor (d : ℕ) (M : Type) := M → E d → Matrix (Fin d) (Fin d) ℝ

variable {M : Type} [TopologicalSpace M] {d : ℕ}

noncomputable def scalar (g : Tensor d M) (a : M) (x u v : E d) : ℝ :=
  ∑ i, ∑ j, g a x i j * u i * v j

def SmoothMetric (A : Charts d M) (g : Tensor d M) : Prop :=
  (∀ a, a ∈ (A a).source) ∧
  (∀ a i j, ContDiffOn ℝ ∞ (fun z => g a z i j) (A a).target) ∧
  (∀ a z, z ∈ (A a).target → (g a z).PosDef) ∧
  ∀ a b x : M, x ∈ (A a).source → x ∈ (A b).source →
    let T := fun z => A b ((A a).symm z)
    let D := fderiv ℝ T (A a x)
    ContDiffAt ℝ ∞ T (A a x) ∧
    ∀ u v, scalar g a (A a x) u v = scalar g b (A b x) (D u) (D v)

def VolumeMeasure [MeasurableSpace M] (A : Charts d M) (g : Tensor d M)
    (μ : Measure M) : Prop :=
  ∀ a U, MeasurableSet U → U ⊆ (A a).source →
    μ.real U = ∫ z in A a '' U, Real.sqrt (g a z).det

abbrev Sphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

def StandardCharts (A : Charts 2 Sphere) : Prop :=
  ∀ a : Sphere,
    let F := fun z : E 2 => ((A a).symm z).val
    ContDiffOn ℝ ∞ F (A a).target ∧
      ∀ z ∈ (A a).target, Function.Injective (fderiv ℝ F z)

def Separating (A : Charts 2 Sphere) (γ : ℝ → Sphere) (U V : Set Sphere) : Prop :=
  Continuous γ ∧ Function.Periodic γ 1 ∧ InjOn γ (Ico 0 1) ∧
  (∀ a t, γ t ∈ (A a).source →
    ContDiffAt ℝ ∞ (fun s => A a (γ s)) t ∧ deriv (fun s => A a (γ s)) t ≠ 0) ∧
  IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧
  Disjoint U V ∧ U ∪ V = (range γ)ᶜ

noncomputable def lengthOf (A : Charts 2 Sphere) (g : Tensor 2 Sphere) (γ : ℝ → Sphere) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    let a := γ t
    let v := deriv (fun s => A a (γ s)) t
    Real.sqrt (scalar g a (A a a) v v)

theorem main :
    ∀ (A : Charts 2 Sphere) (g : Tensor 2 Sphere) (μ : Measure Sphere) [IsFiniteMeasure μ],
      StandardCharts A → SmoothMetric A g → VolumeMeasure A g μ →
      ∀ (γ₀ : ℝ → Sphere) (U₀ V₀ : Set Sphere), Separating A γ₀ U₀ V₀ →
        (∀ (γ : ℝ → Sphere) (U V : Set Sphere), Separating A γ U V →
          lengthOf A g γ₀ / min (μ.real U₀) (μ.real V₀) ≤
            lengthOf A g γ / min (μ.real U) (μ.real V)) →
        (lengthOf A g γ₀) ^ 2 / (4 * Real.pi) *
          (1 / μ.real U₀ + 1 / μ.real V₀) ≤ 1 := by
  sorry

end OMA.S_mo_449174

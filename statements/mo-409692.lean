import Mathlib

/-!
# Isotopy on embedded 3-manifolds in 4-manifolds

Source: https://mathoverflow.net/questions/409692
Credit: @qadmium
Conventions: The main question has no simple connectivity hypothesis. As clarified in comment 1073554, the intermediate images of the hypersurface may move. A smooth isotopy on the closed interval can be reparametrized to be constant near its ends, hence extended to real time.
-/

namespace OMA.S_mo_409692

open scoped ContDiff Manifold

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def OrientedCharts (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (E n) M] : Prop :=
  ∀ a b x : M, x ∈ (chartAt (E n) a).source → x ∈ (chartAt (E n) b).source →
    let T := fun y => chartAt (E n) b ((chartAt (E n) a).symm y)
    0 < LinearMap.det (fderiv ℝ T (chartAt (E n) a x)).toLinearMap

abbrev AmbientDiffeo (X : Type) [TopologicalSpace X] [ChartedSpace (E 4) X] :=
  Diffeomorph 𝓘(ℝ, E 4) 𝓘(ℝ, E 4) X X ∞

def TopologicallyTrivial {X : Type} [TopologicalSpace X] [ChartedSpace (E 4) X]
    (f : AmbientDiffeo X) : Prop :=
  ∃ H : unitInterval → X ≃ₜ X,
    H 0 = Homeomorph.refl X ∧ H 1 = f.toHomeomorph ∧
    Continuous (fun z : unitInterval × X => H z.1 z.2) ∧
    Continuous (fun z : unitInterval × X => (H z.1).symm z.2)

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
      [ChartedSpace (E 4) X] [IsManifold 𝓘(ℝ, E 4) ∞ X]
      (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [ChartedSpace (E 3) Y] [IsManifold 𝓘(ℝ, E 3) ∞ Y],
      OrientedCharts 4 X → OrientedCharts 3 Y →
      ∀ e : Y → X, Topology.IsEmbedding e → ContMDiff 𝓘(ℝ, E 3) 𝓘(ℝ, E 4) ∞ e →
        (∀ y, Function.Injective (mfderiv 𝓘(ℝ, E 3) 𝓘(ℝ, E 4) e y)) →
        ∀ f : AmbientDiffeo X, f '' Set.range e = Set.range e →
          TopologicallyTrivial f →
          ∃ F : ℝ → AmbientDiffeo X, F 0 = f ∧
            ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E 4)) 𝓘(ℝ, E 4) ∞
              (fun z : ℝ × X => F z.1 z.2) ∧
            ∀ y, F 1 (e y) = e y := by
  sorry

end OMA.S_mo_409692

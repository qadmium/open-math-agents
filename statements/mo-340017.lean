import Mathlib

/-!
# $\exists X$?(No basis for $H_2(X)$ contains spheres)

Source: https://mathoverflow.net/questions/340017
Credit: @qadmium
Conventions: The displayed question in the body and the comment by D. Ruberman refer to the smooth case of Kirby’s 1997 Problem 4.27(A), negated. An integral basis cannot consist entirely of classes of smoothly embedded spheres. Either orientation is allowed for each sphere, and different representatives need not be disjoint.
-/

namespace OMA.S_mo_340017

open AlgebraicTopology CategoryTheory
open scoped ContDiff Manifold

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev TwoSphere := ↥(Metric.sphere (0 : E 3) 1)

noncomputable abbrev H₂ : TopCat.{0} ⥤ AddCommGrpCat.{0} :=
  (singularHomologyFunctor (AddCommGrpCat.{0}) 2).obj (AddCommGrpCat.of ℤ)

def HasSphere {X : Type} [TopologicalSpace X] [ChartedSpace (E 4) X]
    (a : H₂.obj (TopCat.of X)) : Prop :=
  ∃ f : C(TwoSphere, X), Topology.IsEmbedding f ∧
    ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ, E 4) ∞ f ∧
    (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 4) f x)) ∧
    ∃ z : H₂.obj (TopCat.of TwoSphere), AddSubgroup.zmultiples z = ⊤ ∧
      (H₂.map (TopCat.ofHom f)).hom z = a

theorem main :
    ∃ (X : Type) (T : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
      (_ : SimplyConnectedSpace X) (C : ChartedSpace (E 4) X)
      (_ : IsManifold 𝓘(ℝ, E 4) ∞ X),
      ∀ r : ℕ, ∀ B : Module.Basis (Fin r) ℤ (H₂.obj (TopCat.of X)),
        ∃ i, ¬ HasSphere (B i) := by
  sorry

end OMA.S_mo_340017

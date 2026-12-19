import Mathlib

/-!
# Do homologically trivial embedded surfaces in 4-manifolds bound embedded 3-manifolds?

Source: https://mathoverflow.net/questions/436207
Credit: @qadmium
Use the revised question with trivial normal bundle, equivalently an open product tube by the tubular neighborhood theorem. F is closed since its fundamental class is in ordinary absolute homology. This class generates H₂(F; ℤ/2), so its image vanishes exactly when the induced map is zero. Use the compact spanning manifold convention (Hellsten, arXiv:2601.22152, §1.3) in a smooth ambient manifold without boundary. No orientability, ambient compactness or torsion restriction is imposed.
-/

namespace OMA.S_mo_436207

open Set AlgebraicTopology CategoryTheory
open scoped ContDiff Manifold

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def ProductTube {F X : Type} [TopologicalSpace F] [TopologicalSpace X]
    [ChartedSpace (E 2) F] [ChartedSpace (E 4) X] (i : F → X) : Prop :=
  ∃ t : F × E 2 → X, Topology.IsOpenEmbedding t ∧
    ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ t ∧
    (∀ z, Function.Bijective (mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡 4) t z)) ∧
    ∀ x, t (x, 0) = i x

def ModTwoNull {F X : Type} [TopologicalSpace F] [TopologicalSpace X] (i : C(F, X)) : Prop :=
  let H := (singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 2).obj
    (ModuleCat.of (ZMod 2) (ZMod 2))
  H.map (TopCat.ofHom i) = 0

def Spans {X : Type} [TopologicalSpace X] [ChartedSpace (E 4) X] (S : Set X) : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
    (_ : ChartedSpace (EuclideanHalfSpace 3) M) (_ : IsManifold (𝓡∂ 3) ∞ M)
    (e : M → X), Topology.IsEmbedding e ∧ ContMDiff (𝓡∂ 3) (𝓡 4) ∞ e ∧
    (∀ y, Function.Injective (mfderiv (𝓡∂ 3) (𝓡 4) e y)) ∧
    e '' {y : M | (𝓡∂ 3).IsBoundaryPoint y} = S

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [ChartedSpace (E 4) X] [IsManifold (𝓡 4) ∞ X]
      (F : Type) [TopologicalSpace F] [T2Space F] [CompactSpace F] [ConnectedSpace F]
      [ChartedSpace (E 2) F] [IsManifold (𝓡 2) ∞ F] (i : C(F, X)),
      ProductTube i → ModTwoNull i → Spans (range i) := by
  sorry

end OMA.S_mo_436207

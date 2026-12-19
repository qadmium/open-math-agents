import Mathlib

/-!
# Surgering locally flat tori in 4-manifolds

Source: https://mathoverflow.net/questions/95246
Credit: @qadmium
Conventions: topological manifolds without boundary, no orientation or framing assumed. For the normal bundle of a locally flat surface see Kasprowski–Powell–Ray–Teichner, arXiv:2201.03961, Definition 2.2 and Theorem 2.4. The zero section is the torus. The two open tube embeddings provide collars of the unit sphere bundle. Identifying the exteriors as pairs implements cutting out the unit disk bundle and reattaching it by a boundary homeomorphism. An extendible boundary change cannot change smoothability.
-/

namespace OMA.S_mo_95246

open scoped ContDiff Manifold

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Four := EuclideanSpace ℝ (Fin 4)
abbrev TwoTorus := Circle × Circle

def Smoothable (X : Type) [TopologicalSpace X] : Prop :=
  ∃ a : ChartedSpace Four X, letI := a; IsManifold 𝓘(ℝ, Four) ∞ X

def NormalTube (E : Type) [TopologicalSpace E] (r : E → ℝ) : Prop :=
  ∃ π : E → TwoTorus, Continuous π ∧ Continuous r ∧
    ∃ U : TwoTorus → Set TwoTorus, (∀ b, IsOpen (U b) ∧ b ∈ U b) ∧
      ∃ t : ∀ b, (π ⁻¹' U b) ≃ₜ (↥(U b) × Plane),
        (∀ b x, ((t b x).1 : TwoTorus) = π x.val ∧ ‖(t b x).2‖ = r x.val) ∧
        ∀ b c y, y ∈ U b → y ∈ U c →
          ∃ A : Plane ≃ₗᵢ[ℝ] Plane, ∀ x (hb : x ∈ π ⁻¹' U b) (hc : x ∈ π ⁻¹' U c),
            π x = y → (t c ⟨x, hc⟩).2 = A (t b ⟨x, hb⟩).2

def Regluing {E X Y : Type} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]
    (r : E → ℝ) (i : E → X) (j : E → Y) : Prop :=
  let EX := (i '' {e | r e < 1})ᶜ
  let EY := (j '' {e | r e < 1})ᶜ
  ∃ h : ↥EX ≃ₜ ↥EY, ∀ x : ↥EX,
    x.val ∈ i '' {e | r e = 1} ↔ (h x).val ∈ j '' {e | r e = 1}

theorem main :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y)
      (_ : T2Space X) (_ : T2Space Y)
      (_ : SecondCountableTopology X) (_ : SecondCountableTopology Y)
      (_ : ChartedSpace Four X) (_ : ChartedSpace Four Y),
      ¬ Smoothable X ∧ Smoothable Y ∧
      ∃ (E : Type) (_ : TopologicalSpace E) (r : E → ℝ),
        NormalTube E r ∧ ∃ (i : E → X) (j : E → Y),
          Topology.IsOpenEmbedding i ∧ Topology.IsOpenEmbedding j ∧ Regluing r i j := by
  sorry

end OMA.S_mo_95246

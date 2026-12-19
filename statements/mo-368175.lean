import Mathlib

/-!
# Extending smooth triangulation

Source: https://mathoverflow.net/questions/368175
Credit: @qadmium
Conventions: The manifolds are compact without boundary. A locally finite triangulation of a compact space is finite. Use the simplexwise smooth embedding convention of Zinger, arXiv:1012.3979, Section 1. The vertex injection preserves the full original parametrization, without subdivision (author comment 928888). The second clause records the sphere question separately.
-/

namespace OMA.S_mo_368175

open scoped Manifold ContDiff
open Set

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev ComplexOn (v : ℕ) := AbstractSimplicialComplex (Fin v)

def realization {v : ℕ} (K : ComplexOn v) : Set (Fin v → ℝ) :=
  {x ∈ stdSimplex ℝ (Fin v) | ∃ σ ∈ K.faces, ∀ i ∉ σ, x i = 0}

def simplex (d : ℕ) : Set (E d) :=
  {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1}

noncomputable def facePoint {v d : ℕ} (j : Fin (d + 1) ↪ Fin v) (t : E d) (i : Fin v) : ℝ :=
  (if j 0 = i then 1 - ∑ k, t k else 0) +
    ∑ k : Fin d, if j k.succ = i then t k else 0

def SmoothTriangulation (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
    {v : ℕ} (K : ComplexOn v) (h : ↥(realization K) ≃ₜ M) : Prop :=
  ∀ (d : ℕ) (j : Fin (d + 1) ↪ Fin v), Finset.univ.map j ∈ K.faces →
    ∃ (U : Set (E d)) (F : E d → M), IsOpen U ∧ simplex d ⊆ U ∧
      Topology.IsEmbedding (fun t : U => F t) ∧
      ContMDiffOn 𝓘(ℝ, E d) 𝓘(ℝ, E n) ∞ F U ∧
      (∀ t ∈ U, Function.Injective (mfderiv 𝓘(ℝ, E d) 𝓘(ℝ, E n) F t)) ∧
      ∀ t ∈ simplex d, ∃ x : ↥(realization K), x.val = facePoint j t ∧ F t = h x

def ExtendsFrom (s : ℕ) (S : Type) [TopologicalSpace S] [ChartedSpace (E s) S] : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] (e : S → M),
    Topology.IsEmbedding e → ContMDiff 𝓘(ℝ, E s) 𝓘(ℝ, E n) ∞ e →
    (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E s) 𝓘(ℝ, E n) e x)) →
    ∀ (v : ℕ) (K : ComplexOn v) (h : ↥(realization K) ≃ₜ S),
      SmoothTriangulation s K h →
      ∃ (w : ℕ) (L : ComplexOn w) (g : ↥(realization L) ≃ₜ M) (j : Fin v ↪ Fin w),
        SmoothTriangulation n L g ∧ (∀ σ ∈ K.faces, σ.map j ∈ L.faces) ∧
        ∀ x : ↥(realization K), ∃ y : ↥(realization L),
          (∀ i, y.val i = ∑ k : Fin v, if j k = i then x.val k else 0) ∧ g y = e (h x)

theorem main :
    (∀ (s : ℕ) (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S]
      [ChartedSpace (E s) S] [IsManifold 𝓘(ℝ, E s) ∞ S], ExtendsFrom s S) ∧
    (∀ s : ℕ, ExtendsFrom s ↥(Metric.sphere (0 : E (s + 1)) 1)) := by
  sorry

end OMA.S_mo_368175

import Mathlib

/-!
# Poincaré recurrence and symplectic packings

Source: https://mathoverflow.net/questions/143925
Credit: @qadmium
Conventions: The opening question, including path connectedness in revision 7. By Darboux’s theorem, use charts with the standard symplectic form and Lebesgue volume. In equal dimension symplectic embeddings are open. Any infinite packing contains a countable one, and the open or closed ball conventions agree here by reducing the common radius.
-/

namespace OMA.S_mo_143925

open Set MeasureTheory
open scoped ContDiff

abbrev Phase (n : ℕ) := EuclideanSpace ℝ (Fin n ⊕ Fin n)

noncomputable def standard {n : ℕ} (u v : Phase n) : ℝ :=
  ∑ i : Fin n, (u (Sum.inl i) * v (Sum.inr i) - u (Sum.inr i) * v (Sum.inl i))

def SymplecticOn {n : ℕ} (F : Phase n → Phase n) (U : Set (Phase n)) : Prop :=
  ContDiffOn ℝ ∞ F U ∧ ∀ x ∈ U, ∀ u v : Phase n,
    standard (fderiv ℝ F x u) (fderiv ℝ F x v) = standard u v

variable {n : ℕ} {M : Type} [TopologicalSpace M]

def DarbouxAtlas (A : Set (OpenPartialHomeomorph M (Phase n))) : Prop :=
  (∀ x : M, ∃ a ∈ A, x ∈ a.source) ∧
  ∀ a ∈ A, ∀ b ∈ A,
    SymplecticOn (b ∘ a.symm) (a.target ∩ a.symm ⁻¹' b.source)

def InfiniteVolume [MeasurableSpace M] (A : Set (OpenPartialHomeomorph M (Phase n))) : Prop :=
  ∃ μ : Measure M, μ univ = ⊤ ∧
    ∀ a ∈ A, ∀ U : Set M, MeasurableSet U → U ⊆ a.source → μ U = volume (a '' U)

def Packs (A : Set (OpenPartialHomeomorph M (Phase n))) (r : ℝ) : Prop :=
  ∃ F : ℕ → OpenPartialHomeomorph (Phase n) M,
    (∀ i, (F i).source = Metric.ball 0 r ∧
      ∀ a ∈ A, SymplecticOn (a ∘ F i) ((F i).source ∩ (F i) ⁻¹' a.source)) ∧
    Pairwise (fun i j => Disjoint (F i).target (F j).target)

theorem main :
    ∃ (n : ℕ) (_ : 0 < n) (M : Type) (T : TopologicalSpace M)
      (_ : T2Space M) (_ : SecondCountableTopology M) (_ : PathConnectedSpace M)
      (B : MeasurableSpace M) (_ : BorelSpace M)
      (A : Set (OpenPartialHomeomorph M (Phase n))),
      DarbouxAtlas A ∧ InfiniteVolume A ∧ ∀ r : ℝ, 0 < r → ¬ Packs A r := by
  sorry

end OMA.S_mo_143925

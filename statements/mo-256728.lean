import Mathlib

/-!
# Low dimensional homotopy fibration TOP(M) -> TOP(int(M))

Source: https://mathoverflow.net/questions/256728
Credit: @qadmium
Cardim, Embeddings of open manifolds, Trans. AMS 351 (1999), §2 and §3, Theorem B (doi:10.1090/S0002-9947-99-02430-7). The question and final comment ask for the homotopy fiber itself. With compact-open topology on both a map and its inverse, singular simplices are exactly Cardim’s families over simplices by local compactness. The path model ends at the identity. The boundary is connected and nonempty.
-/

namespace OMA.S_mo_256728

open scoped Manifold

abbrev Automorphisms (X : Type) [TopologicalSpace X] :=
  {h : C(X, X) × C(X, X) // Function.LeftInverse h.2 h.1 ∧ Function.RightInverse h.2 h.1}

abbrev Concordances (B : Type) [TopologicalSpace B] :=
  {h : Automorphisms (B × unitInterval) // ∀ b : B, h.val.1 (b, 0) = (b, 0)}

abbrev RestrictionFiber {M : Type} [TopologicalSpace M] (U : Set M) :=
  {z : Automorphisms M × C(unitInterval, Automorphisms U) //
    (∀ x : U, ((z.2 0).val.1 x).val = z.1.val.1 x.val) ∧
    ∀ x : U, (z.2 1).val.1 x = x}

noncomputable abbrev Realized (X : Type) [TopologicalSpace X] :=
  SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of X))

theorem main :
    ∀ (n : ℕ) [NeZero n], n < 5 →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (EuclideanHalfSpace n) M],
      let B := ModelWithCorners.boundary (I := modelWithCornersEuclideanHalfSpace n) M
      let U := ModelWithCorners.interior (I := modelWithCornersEuclideanHalfSpace n) M
      IsConnected B →
      Nonempty (ContinuousMap.HomotopyEquiv
        (Realized (Concordances B)) (Realized (RestrictionFiber U))) := by
  sorry

end OMA.S_mo_256728

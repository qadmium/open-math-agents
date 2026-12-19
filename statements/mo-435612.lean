import Mathlib

/-!
# Relative version of Browder's theorem on H-spaces

Source: https://mathoverflow.net/questions/435612
Credit: @qadmium
Conventions: Based H-spaces and H-maps as in Cutler, H-Spaces I, §1, Definitions 1 and 6. The author specifies finite generation of the entire kernel over all degrees, not degreewise finiteness. A class of π₂ is represented by a square with constant boundary.
-/

namespace OMA.S_mo_435612

open AlgebraicTopology CategoryTheory

noncomputable abbrev IntegralHomology (k : ℕ) : TopCat.{0} ⥤ AddCommGrpCat.{0} :=
  (singularHomologyFunctor (AddCommGrpCat.{0}) k).obj (AddCommGrpCat.of ℤ)

def FiniteTotalKernel {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : Prop :=
  (AddMonoidHom.ker (DirectSum.map (fun k : ℕ =>
    ((IntegralHomology k).map (TopCat.ofHom f)).hom))).FG

def IsHMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [HSpace X] [HSpace Y] (f : C(X, Y)) : Prop :=
  f HSpace.e = HSpace.e ∧
    (f.comp HSpace.hmul).HomotopicRel
      (HSpace.hmul.comp (f.prodMap f)) {(HSpace.e, HSpace.e)}

theorem main :
    ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [HSpace X] [HSpace Y]
      (f : C(X, Y)), IsHMap f → FiniteTotalKernel f →
      ∀ a : GenLoop (Fin 2) X HSpace.e,
        (f.comp a.val).HomotopicRel (ContinuousMap.const _ HSpace.e) (Cube.boundary (Fin 2)) →
          GenLoop.Homotopic a GenLoop.const := by
  sorry

end OMA.S_mo_435612

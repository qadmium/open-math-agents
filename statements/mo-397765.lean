import Mathlib

/-!
# Characteristic disks in $S^2 \times S^2$ for knots

Source: https://mathoverflow.net/questions/397765
Credit: @qadmium
Conventions: Use the two northern hemisphere charts for the puncture and the Clifford torus in its boundary. Positive coprime parameters include T(4,5); conjugating one complex coordinate gives the mirrors. A smooth proper disk is transverse at its boundary. A cap in the deleted ball gives its integral class in the closed product, independent of the cap. For the hyperbolic intersection form, characteristic is equivalent to twice an integral class (arXiv:math/0102208, Lemma 3.2; arXiv:2602.10862, §2.2).
-/

namespace OMA.S_mo_397765

open AlgebraicTopology CategoryTheory
open scoped ContDiff

abbrev Space := (ℂ × ℝ) × (ℂ × ℝ)
abbrev Sphere := {p : ℂ × ℝ // Complex.normSq p.1 + p.2 ^ 2 = 1}
abbrev ProductSphere := Sphere × Sphere

def ambient (x : ProductSphere) : Space := (x.1.val, x.2.val)

noncomputable def radiusSq (x : Space) : ℝ :=
  Complex.normSq x.1.1 + Complex.normSq x.2.1

def ClosedPuncture (x : Space) : Prop :=
  0 < x.1.2 ∧ 0 < x.2.2 ∧ radiusSq x ≤ 1 / 2

noncomputable def onTorus (p q : ℕ) (z : ℂ) : Space :=
  ((z ^ p / 2, Real.sqrt 3 / 2), (z ^ q / 2, Real.sqrt 3 / 2))

noncomputable abbrev H₂ : TopCat.{0} ⥤ AddCommGrpCat.{0} :=
  (singularHomologyFunctor (AddCommGrpCat.{0}) 2).obj (AddCommGrpCat.of ℤ)

def Characteristic (D : ℂ → Space) : Prop :=
  ∃ F : C(Sphere, ProductSphere),
    (∀ x : Sphere, 0 ≤ x.val.2 → ambient (F x) = D x.val.1) ∧
    (∀ x : Sphere, x.val.2 ≤ 0 → ClosedPuncture (ambient (F x))) ∧
    ∃ a : H₂.obj (TopCat.of Sphere), AddSubgroup.zmultiples a = ⊤ ∧
      ∃ b : H₂.obj (TopCat.of ProductSphere), (H₂.map (TopCat.ofHom F)).hom a = b + b

def Spans (p q : ℕ) (D : ℂ → Space) : Prop :=
  Set.InjOn D (Metric.closedBall 0 1) ∧
  (∀ z : ℂ, ‖z‖ ≤ 1 → D z ∈ Set.range ambient ∧ ContDiffAt ℝ ∞ D z ∧
    Function.Injective (fderiv ℝ D z)) ∧
  (∀ z : ℂ, ‖z‖ < 1 → ¬ ClosedPuncture (D z)) ∧
  D '' Metric.sphere 0 1 = onTorus p q '' Metric.sphere 0 1 ∧
  ∀ z : ℂ, ‖z‖ = 1 → fderiv ℝ (radiusSq ∘ D) z ≠ 0

theorem main :
    ∀ p q : ℕ, 0 < p → 0 < q → p.Coprime q →
      ∃ D : ℂ → Space, Spans p q D ∧ Characteristic D := by
  sorry

end OMA.S_mo_397765

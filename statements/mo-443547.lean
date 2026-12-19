import Mathlib

/-!
# Zero trace Sobolev space on Carnot group

Source: https://mathoverflow.net/questions/443547
Credit: @qadmium
The displayed hypotheses specify a Lie group in Euclidean coordinates and a bracket-generating system. No extra stratification is assumed. For C⁰ boundary use the one-sided local graph convention of Chandler-Wilde, Hewett and Moiola (arXiv:1607.01994, §1 and Lemma 3.15). The support condition is inclusion of the essential support in the closure. Real representatives suffice by taking real and imaginary parts. Weak derivatives use coordinate Lebesgue measure; on a compact neighborhood of the bounded domain its density and the Haar density are equivalent with bounded ratio in both directions.
-/

namespace OMA.S_mo_443547

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n m : ℕ}

def Coordinates (mul : E n → E n → E n) (inv : E n → E n) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry mul) ∧ ContDiff ℝ ∞ inv ∧
  (∀ x y z, mul (mul x y) z = mul x (mul y z)) ∧
  ∃ e, ∀ x, mul e x = x ∧ mul x e = x ∧ mul x (inv x) = e ∧ mul (inv x) x = e

def Generates (mul : E n → E n → E n) (h : m ≤ n) (X : Fin m → E n → E n) : Prop :=
  (∀ j, ContDiff ℝ ∞ (X j) ∧ X j 0 = EuclideanSpace.single (Fin.castLE h j) 1 ∧
    ∀ a x, fderiv ℝ (mul a) x (X j x) = X j (mul a x)) ∧
  ∀ V : Submodule ℝ (E n → E n), (∀ j, X j ∈ V) →
    (∀ A ∈ V, ∀ B ∈ V, VectorField.lieBracket ℝ A B ∈ V) →
    ∀ v : E n, ∃ Y ∈ V, Y 0 = v

def ContinuousBoundary (Ω : Set (E n)) : Prop :=
  ∀ a ∈ frontier Ω, ∃ (v : E n) (f : E n → ℝ) (r : ℝ),
    ‖v‖ = 1 ∧ Continuous f ∧ f 0 = 0 ∧ 0 < r ∧
      ∀ x ∈ Metric.ball (0 : E n) r, a + x ∈ Ω ↔ f (x - ⟪v, x⟫ • v) < ⟪v, x⟫

def Sobolev (X : Fin m → E n → E n) (u : E n → ℝ) (D : Fin m → E n → ℝ) : Prop :=
  MemLp u 2 volume ∧ ∀ j, MemLp (D j) 2 volume ∧
    ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, D j x * φ x) = -(∫ x, u x *
        LinearMap.trace ℝ (E n) (fderiv ℝ (fun y => φ y • X j y) x).toLinearMap)

def InTestClosure (Ω : Set (E n)) (X : Fin m → E n → E n)
    (u : E n → ℝ) (D : Fin m → E n → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ φ : E n → ℝ,
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
    (∫ x, (u x - φ x) ^ 2) +
      (∑ j, ∫ x, (D j x - fderiv ℝ φ x (X j x)) ^ 2) < ε

theorem main :
    ∀ (n m : ℕ) (mul : E n → E n → E n) (inv : E n → E n),
      Coordinates mul inv → ∀ (h : m ≤ n) (X : Fin m → E n → E n),
      Generates mul h X → ∀ Ω : Set (E n),
      Bornology.IsBounded Ω → IsOpen Ω → ContinuousBoundary Ω →
      ∀ (u : E n → ℝ) (D : Fin m → E n → ℝ), Sobolev X u D →
        (InTestClosure Ω X u D ↔ ∀ᵐ x ∂volume, x ∉ Ω → u x = 0) ∧
        ((∀ᵐ x ∂volume, x ∉ Ω → u x = 0) ↔
          ∀ᵐ x ∂volume, x ∉ closure Ω → u x = 0) := by
  sorry

end OMA.S_mo_443547

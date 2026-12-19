import Mathlib

/-!
# Knots with high unknotting number relative to their genus

Source: https://mathoverflow.net/questions/285532
Credit: @qadmium
Three-genus is Seifert genus. A connected orientable spanning surface has one boundary component and b₁ = 2g. Extend a collar across the boundary and use a signed normal coordinate f and a boundary defining function h; conversely these regular levels give just such a surface.
Use periodic knots in real three-space. One crossing change is one transverse double point of a level-preserving trace; conversely each transverse event is locally a crossing change (Owens–Strle, arXiv:1311.6702, introduction). Isotopies between events cost nothing.
The opening question fixes one genus before varying the bound. Include both explicit follow-up questions. The suggested pretzel family is a guess, not a restriction.
-/

namespace OMA.S_mo_285532

open scoped ContDiff
open AlgebraicTopology CategoryTheory Set

abbrev Space := Fin 3 → ℝ
abbrev Loop := ℝ → Space

def Knot (K : Loop) : Prop :=
  ContDiff ℝ ∞ K ∧ Function.Periodic K 1 ∧
    (∀ s, deriv K s ≠ 0) ∧ InjOn K (Ico 0 1)

noncomputable abbrev FirstHomology (S : Set Space) :=
  ((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of S)

def Spans (K : Loop) (g : ℕ) : Prop :=
  ∃ (U : Set Space) (f h : Space → ℝ),
    IsOpen U ∧ ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ h U ∧
    let S := {x ∈ U | f x = 0 ∧ 0 ≤ h x}
    IsCompact S ∧ _root_.IsConnected S ∧
    (∀ x ∈ S, fderiv ℝ f x ≠ 0) ∧
    {x ∈ S | h x = 0} = range K ∧
    (∀ x ∈ range K, LinearIndependent ℝ ![fderiv ℝ f x, fderiv ℝ h x]) ∧
    Module.finrank ℚ (FirstHomology S) = 2 * g

noncomputable def Round (s : ℝ) : Space :=
  ![Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0]

def OneCrossing (H : ℝ → Loop) (t : ℝ) : Prop :=
  ∃ a ∈ Ico (0 : ℝ) 1, ∃ b ∈ Ico (0 : ℝ) 1,
    a < b ∧ H t a = H t b ∧
    (∀ x ∈ Ico (0 : ℝ) 1, ∀ y ∈ Ico (0 : ℝ) 1,
      x < y → H t x = H t y → x = a ∧ y = b) ∧
    LinearIndependent ℝ ![deriv (H t) a, deriv (H t) b,
      deriv (fun r => H r a - H r b) t]

def UnknotsIn (K : Loop) (m : ℕ) : Prop :=
  ∃ (H : ℝ → Loop) (times : Finset ℝ),
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => H z.1 z.2) ∧
    H 0 = K ∧ H 1 = Round ∧ (∀ t, Function.Periodic (H t) 1) ∧
    times.card = m ∧ (↑times : Set ℝ) ⊆ Ioo 0 1 ∧
    ∀ t ∈ Icc (0 : ℝ) 1, (∀ s, deriv (H t) s ≠ 0) ∧
      (t ∈ times → OneCrossing H t) ∧
      (t ∉ times → InjOn (H t) (Ico 0 1))

def Realized (g u : ℕ) : Prop :=
  ∃ K : Loop, Knot K ∧ IsLeast {d | Spans K d} g ∧ IsLeast {m | UnknotsIn K m} u

theorem main :
    (∃ g : ℕ, ∀ B : ℕ, ∃ u, Realized g u ∧ B < u) ∧
    (∃ u, Realized 1 u ∧ 3 < u) ∧
    (∀ B : ℕ, ∃ g u, Realized g u ∧ 2 * g + B < u) := by
  sorry

end OMA.S_mo_285532

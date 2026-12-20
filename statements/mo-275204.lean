import Mathlib

/-!
# Homotopy type of spaces of functions with few critical points

Source: https://mathoverflow.net/questions/275204
Credit: @qadmium
The explicit sharpness conjecture in the final bullet. Use all smooth functions as in the question, without a Morse condition. The topology is C∞; continuous dependence of all spatial derivatives of the radial extensions is an equivalent test. The disk-extension criterion tests nullhomotopy. Compare Pardon, doi:10.1007/s00208-010-0629-9, §5, for the related retraction problem.
-/

namespace OMA.S_mo_275204

open Set Metric
open scoped ContDiff RealInnerProductSpace

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
abbrev Disk (n : ℕ) := ↥(closedBall (0 : E n) 1)

variable {n : ℕ}

noncomputable def radial (f : E n → ℝ) (x : E n) : ℝ :=
  f (‖x‖⁻¹ • x)

def SmoothFamily (F : Disk n → E n → ℝ) : Prop :=
  (∀ v, ContDiffOn ℝ ∞ (radial (F v)) {x | x ≠ 0}) ∧
    ∀ j : ℕ, ContinuousOn
      (fun z : Disk n × E n => iteratedFDeriv ℝ j (radial (F z.1)) z.2)
      {z | z.2 ≠ 0}

def CriticalPoints (f : E n → ℝ) : Set (E n) :=
  {w | w ∈ sphere 0 1 ∧ fderiv ℝ (radial f) w = 0}

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ¬ ∃ F : Disk n → E n → ℝ, SmoothFamily F ∧
        (∀ v : Disk n, v.val ∈ sphere 0 1 → ∀ w ∈ sphere 0 1, F v w = ⟪v.val, w⟫) ∧
        ∀ v, (CriticalPoints (F v)).encard ≤ ↑(2 * n + 1) := by
  sorry

end OMA.S_mo_275204

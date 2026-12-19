import Mathlib

/-!
# Quasi-invariance of $\Phi_3^4$ under translation by nonsmooth shifts

Source: https://mathoverflow.net/questions/481553
Credit: @qadmium
Hairer, https://hairer.org/Phi4.pdf, Theorem 1.1; arXiv:2602.05192, Appendix B.1.
The shifts are deterministic real distributions on the unit three-torus. Polynomial growth
and rapid decay of Fourier coefficients characterize distributions and smooth functions.
Use the field marginal of the dyadic Gibbs law in arXiv:2205.03893, (1.23)–(1.25),
(2.18), (6.7)–(6.9), with unit-period eigenvalues as in arXiv:2610.38785, (4.1)–(4.2).
The two powers integrated over the torus are the zero Fourier modes of the products.
-/

namespace OMA.S_mo_481553

open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section

abbrev Mode := Fin 3 → ℤ
abbrev Field := Mode → ℂ
abbrev Noise := Mode → ℝ

def weight (k : Mode) : ℝ :=
  1 + 4 * Real.pi ^ 2 * ∑ i, (k i : ℝ) ^ 2

def RealDistribution (h : Field) : Prop :=
  (∀ k, h (-k) = Complex.conjAe (h k)) ∧
    ∃ (m : ℕ) (C : ℝ), ∀ k, ‖h k‖ ≤ C * weight k ^ m

def Rapid (h : Field) : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, ∀ k, weight k ^ m * ‖h k‖ ≤ C

def white : Measure Noise :=
  Measure.infinitePi (fun _ : Mode => gaussianReal 0 1)

def freeField (x : Noise) : Field := fun k =>
  ((x k : ℂ) + x (-k) + Complex.I * ((x k : ℂ) - x (-k))) /
    (2 * (Real.sqrt (weight k) : ℂ))

def modes (j : ℕ) : Finset Mode :=
  Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(2 ^ j : ℤ)) (2 ^ j))

def massCorrection (s : Finset Mode) : ℝ :=
  6 * ∑ p ∈ s, ∑ q ∈ s,
    if -(p + q) ∈ s then (weight p * weight q * weight (-(p + q)))⁻¹ else 0

def potential (j : ℕ) (f : Field) : ℝ :=
  let s := modes j
  let a := fun k => if k ∈ s then f k else 0
  let c := ∑ k ∈ s, (weight k)⁻¹
  let quadratic := ∑ k ∈ s, (a k * a (-k)).re
  let quartic := ∑ k ∈ s, ∑ l ∈ s, ∑ m ∈ s,
    (a k * a l * a m * a (-(k + l + m))).re
  (quartic - 6 * c * quadratic + 3 * c ^ 2) / 4 + massCorrection s * quadratic / 2

def gibbsAverage (j : ℕ) (F : BoundedContinuousFunction Field ℝ) : ℝ :=
  let w := fun x => Real.exp (-potential j (freeField x))
  (∫ x, w x * F (freeField x) ∂white) / (∫ x, w x ∂white)

def Phi43 (μ : Measure Field) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ f ∂μ, RealDistribution f) ∧
    ∀ F : BoundedContinuousFunction Field ℝ,
      Tendsto (fun j => gibbsAverage j F) atTop (𝓝 (∫ f, F f ∂μ))

theorem main :
    ∀ μ : Measure Field, Phi43 μ →
      ∀ h : Field, RealDistribution h → h ≠ 0 → ¬ Rapid h →
        μ.MutuallySingular (Measure.map (fun f => f + h) μ) := by
  sorry

end

end OMA.S_mo_481553

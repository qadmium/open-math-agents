import Mathlib

/-!
# Extending Gromov's inequality

Source: https://mathoverflow.net/questions/449727
Credit: @qadmium
Conventions: Put n = a+1. Goodwillie–Hebda–Katz, arXiv:2407.03803, §3, Definition 3.2 and Theorem 3.3. A nonzero real top cup product detects 2-essentialness and implies orientability. Cochains are tested on continuous singular simplices. Integral cocycles detect the nonzero integral lattice modulo torsion by the universal coefficient theorem. Rational smooth cycles may be subdivided into chart-sized pieces without changing their area.
-/

namespace OMA.S_mo_449727

open Set MeasureTheory
open scoped ContDiff

abbrev E (d : ℕ) := Fin d → ℝ
abbrev Charts (d : ℕ) (M : Type) [TopologicalSpace M] := M → OpenPartialHomeomorph M (E d)
abbrev Tensor (d : ℕ) (M : Type) := M → E d → Matrix (Fin d) (Fin d) ℝ
abbrev Simplex (M : Type) (k : ℕ) := stdSimplex ℝ (Fin (k + 1)) → M

variable {M : Type} [TopologicalSpace M] {d k : ℕ}

noncomputable def delta {R : Type} [CommRing R] (c : Simplex M k → R)
    (s : Simplex M (k + 1)) : R :=
  ∑ i : Fin (k + 2), (-1 : R) ^ i.val * c (s ∘ stdSimplex.map i.succAbove)

def Cocycle {R : Type} [CommRing R] (c : Simplex M 2 → R) : Prop :=
  ∀ s : Simplex M 3, Continuous s → delta c s = 0

def TwoEssential (M : Type) [TopologicalSpace M] (a : ℕ) : Prop :=
  ∃ c : Fin (a + 1) → Simplex M 2 → ℝ, (∀ i, Cocycle (c i)) ∧
    ∀ b : Simplex M (2 * a + 1) → ℝ,
      ∃ s : Simplex M (2 * a + 2), Continuous s ∧
        (∏ i : Fin (a + 1), c i (s ∘ stdSimplex.map
          (fun j : Fin 3 => (⟨2 * i.val + j.val, by omega⟩ : Fin (2 * a + 3))))) ≠ delta b s

def IntegralNonzeroCycle {r : ℕ} (w : Fin r → ℚ) (s : Fin r → Simplex M 2) : Prop :=
  (∀ i, Continuous (s i)) ∧
  (∀ b : Simplex M 1 → ℚ, ∑ i, w i * delta b (s i) = 0) ∧
  (∀ c : Simplex M 2 → ℤ, Cocycle c → ∃ z : ℤ, ∑ i, w i * c (s i) = (z : ℚ)) ∧
  ∃ c : Simplex M 2 → ℤ, Cocycle c ∧ ∑ i, w i * c (s i) ≠ 0

noncomputable def scalar (g : Tensor d M) (a : M) (x u v : E d) : ℝ :=
  ∑ i, ∑ j, g a x i j * u i * v j

def SmoothMetric (A : Charts d M) (g : Tensor d M) : Prop :=
  (∀ a, a ∈ (A a).source) ∧
  (∀ a i j, ContDiffOn ℝ ∞ (fun z => g a z i j) (A a).target) ∧
  (∀ a z, z ∈ (A a).target → (g a z).PosDef) ∧
  ∀ a b x : M, x ∈ (A a).source → x ∈ (A b).source →
    let T := fun z => A b ((A a).symm z)
    let D := fderiv ℝ T (A a x)
    ContDiffAt ℝ ∞ T (A a x) ∧
    ∀ u v, scalar g a (A a x) u v = scalar g b (A b x) (D u) (D v)

def VolumeMeasure [MeasurableSpace M] (A : Charts d M) (g : Tensor d M)
    (μ : Measure M) : Prop :=
  ∀ a U, MeasurableSet U → U ⊆ (A a).source →
    μ.real U = ∫ z in A a '' U, Real.sqrt (g a z).det

def triangle : Set (E 2) := {z | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 ≤ 1}

noncomputable def area (g : Tensor d M) (a : M) (f : E 2 → E d) : ℝ :=
  ∫ z in triangle,
    let D := fderiv ℝ f z
    let u := D (Pi.single 0 1)
    let v := D (Pi.single 1 1)
    let h := scalar g a (f z)
    Real.sqrt (h u u * h v v - h u v ^ 2)

noncomputable def stableTwoSystole (A : Charts d M) (g : Tensor d M) : ℝ :=
  sInf {v : ℝ | ∃ (r : ℕ) (w : Fin r → ℚ) (s : Fin r → Simplex M 2)
      (a : Fin r → M) (f : Fin r → E 2 → E d),
    IntegralNonzeroCycle w s ∧
    (∀ i, (∀ z ∈ triangle, ContDiffAt ℝ ∞ (f i) z) ∧
      ∀ t : stdSimplex ℝ (Fin 3), s i t ∈ (A (a i)).source ∧
        f i ![t.val 1, t.val 2] = A (a i) (s i t)) ∧
    v = ∑ i, |(w i : ℝ)| * area g (a i) (f i)}

theorem main :
    ∀ a : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
        [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
        (A : Charts (2 * a + 2) M) (g : Tensor (2 * a + 2) M)
        (μ : Measure M) [IsFiniteMeasure μ],
        SmoothMetric A g → VolumeMeasure A g μ → TwoEssential M a →
          stableTwoSystole A g ^ (a + 1) ≤ C * μ.real univ := by
  sorry

end OMA.S_mo_449727

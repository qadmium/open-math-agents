import Mathlib

/-!
# An inequality for symplectic manifolds

Source: https://mathoverflow.net/questions/323932
Credit: @qadmium
Conventions: Use Darboux charts and Liouville volume. Embed the compatible Hermitian tangent bundle isometrically in a trivial bundle using local unitary frames and a partition of unity by squares. P is its orthogonal projection. See arXiv:1808.03522, Lemma 1.2 and the curvature formula on p. 7; arXiv:2102.08129, (2.27) for the Todd determinant. The degree n term is polarized by finite differences and alternated on the ordered real coordinate basis, dividing by n! and by 2 for each skew pair. The resulting integral is the Todd genus. Betti numbers are rational.
-/

namespace OMA.S_mo_323932

open Set MeasureTheory AlgebraicTopology CategoryTheory
open scoped ContDiff

abbrev E (n : ℕ) := Fin (2 * n) → ℝ
abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℂ
abbrev Atlas (n : ℕ) (M : Type) [TopologicalSpace M] := M → OpenPartialHomeomorph M (E n)

variable {M : Type} [TopologicalSpace M] {n r : ℕ}

def firstIndex (i : Fin n) : Fin (2 * n) := ⟨2 * i.val, by omega⟩
def secondIndex (i : Fin n) : Fin (2 * n) := ⟨2 * i.val + 1, by omega⟩

noncomputable def standardForm (u v : E n) : ℝ :=
  ∑ i : Fin n, (u (firstIndex i) * v (secondIndex i) - u (secondIndex i) * v (firstIndex i))

def Darboux (A : Atlas n M) : Prop :=
  (∀ a, a ∈ (A a).source) ∧
  ∀ a b x, x ∈ (A a).source → x ∈ (A b).source →
    let T := fun z => A b ((A a).symm z)
    let D := fderiv ℝ T (A a x)
    ContDiffAt ℝ ∞ T (A a x) ∧ ∀ u v, standardForm (D u) (D v) = standardForm u v

def CompatibleProjection (A : Atlas n M) (P : M → Mat r) : Prop :=
  ∃ L : M → E n → E n →L[ℝ] (Fin r → ℂ),
    (∀ a, ContDiffOn ℝ ∞ (L a) (A a).target ∧
      ∀ i j, ContDiffOn ℝ ∞ (fun z => P ((A a).symm z) i j) (A a).target) ∧
    (∀ a b x, x ∈ (A a).source → x ∈ (A b).source →
      let D := fderiv ℝ (fun z => A b ((A a).symm z)) (A a x)
      ∀ v, L a (A a x) v = L b (A b x) (D v)) ∧
    ∀ a x, x ∈ (A a).source →
      let j := L a (A a x)
      (P x).IsHermitian ∧ P x * P x = P x ∧
      range j = range (P x).mulVec ∧
      ∀ u v, (∑ i, star (j u i) * j v i).im = standardForm u v

noncomputable def normalizedCurvature (A : Atlas n M) (P : M → Mat r)
    (a : M) (u v : E n) : Mat r :=
  let D := fun w : E n => Matrix.of fun i j =>
    fderiv ℝ (fun z => P ((A a).symm z) i j) (A a a) w
  (Complex.I / (2 * Real.pi : ℂ)) • (P a * (D u * D v - D v * D u) * P a)

noncomputable def toddPolynomial (n : ℕ) (B : Mat r) : ℂ :=
  let Q : Matrix (Fin r) (Fin r) (PowerSeries ℂ) := Matrix.of fun i j =>
    ∑ k ∈ Finset.range (n + 1),
      PowerSeries.C (((-B) ^ k) i j / (Nat.factorial (k + 1) : ℂ)) * PowerSeries.X ^ k
  PowerSeries.coeff n (Q.det⁻¹)

noncomputable def density (A : Atlas n M) (P : M → Mat r) (a : M) : ℂ :=
  let F := normalizedCurvature A P a
  let e := fun i : Fin (2 * n) => (Pi.single i 1 : E n)
  (∑ σ : Equiv.Perm (Fin (2 * n)), ((Equiv.Perm.sign σ).val : ℂ) *
    ∑ S : Finset (Fin n), (-1 : ℂ) ^ (n - S.card) *
      toddPolynomial n (∑ i ∈ S, F (e (σ (firstIndex i))) (e (σ (secondIndex i))))) /
    (2 ^ n * (Nat.factorial n : ℂ))

noncomputable def betti (X : Type) [TopologicalSpace X] (k : ℕ) : ℕ :=
  Module.finrank ℚ
    (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X))

theorem main :
    ∃ (n : ℕ) (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
      (_ : MeasurableSpace X) (_ : BorelSpace X) (A : Atlas n X) (μ : Measure X),
      Darboux A ∧ IsFiniteMeasure μ ∧
      (∀ a U, MeasurableSet U → U ⊆ (A a).source → μ U = volume (A a '' U)) ∧
      ∃ (r : ℕ) (P : X → Mat r), CompatibleProjection A P ∧
        (∑ i ∈ Finset.range (2 * n + 1), (betti X i : ℝ)) < ‖∫ x, density A P x ∂μ‖ := by
  sorry

end OMA.S_mo_323932

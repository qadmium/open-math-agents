import Mathlib

/-!
# Is there a simply connected contact manifold, "non-exactly" fillable, cappable, such that the whole thing is symplectically aspherical?

Source: https://mathoverflow.net/questions/299811
Credit: @qadmium
Conventions: cut the closed symplectic union at h = 0. The local primitive defines
the Liouville field, transverse from the filling to the cap. Conversely compatible
Liouville collars glue to such a cut. See https://arxiv.org/abs/1111.6008, Definition 3,
and https://arxiv.org/abs/1412.3208, Lemma 2.8. The filling interior has the same
de Rham cohomology as the filling. For the sphere test (https://arxiv.org/abs/0709.1799,
(1.1)), punctured real three-space retracts smoothly to the sphere, and a closed
two-form on the sphere is exact precisely when its integral vanishes.
-/

namespace OMA.S_mo_299811

open scoped Manifold ContDiff
open Set

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Alt (n k : ℕ) := ContinuousAlternatingMap ℝ (E n) ℝ (Fin k)
abbrev LocalForms (n : ℕ) (M : Type) (k : ℕ) := M → E n → Alt n k

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]

def FormOn {k : ℕ} (A : LocalForms n M k) (U : Set M) : Prop :=
  (∀ a, ContDiffOn ℝ ∞ (A a) ((chartAt (E n) a).target ∩ (chartAt (E n) a).symm ⁻¹' U)) ∧
  ∀ a b, ∀ x ∈ U, x ∈ (chartAt (E n) a).source → x ∈ (chartAt (E n) b).source →
    let F := fun y => chartAt (E n) b ((chartAt (E n) a).symm y)
    A a (chartAt (E n) a x) =
      (A b (chartAt (E n) b x)).compContinuousLinearMap (fderiv ℝ F (chartAt (E n) a x))

def Symplectic (A : LocalForms n M 2) : Prop :=
  FormOn A univ ∧ ∀ a, ∀ y ∈ (chartAt (E n) a).target, extDeriv (A a) y = 0 ∧
    ∀ v : E n, (∀ w : E n, A a y ![v, w] = 0) → v = 0

def PrimitiveOn (A : LocalForms n M 2) (B : LocalForms n M 1) (U : Set M) : Prop :=
  FormOn B U ∧ ∀ a, ∀ x ∈ U, x ∈ (chartAt (E n) a).source →
    extDeriv (B a) (chartAt (E n) a x) = A a (chartAt (E n) a x)

def ContactCut (A : LocalForms n M 2) (h : M → ℝ) : Prop :=
  ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ h ∧
  (∃ x, h x = 0) ∧ SimplyConnectedSpace {x : M // h x = 0} ∧
  ∃ U : Set M, IsOpen U ∧ {x | h x = 0} ⊆ U ∧
    ∃ B : LocalForms n M 1, PrimitiveOn A B U ∧
      ∀ x, h x = 0 →
        let c := chartAt (E n) x
        ∃ v : E n, (∀ w : E n, A x (c x) ![v, w] = B x (c x) ![w]) ∧
          0 < fderiv ℝ (fun y => h (c.symm y)) (c x) v

def SphericallyTrivial (A : LocalForms n M 2) : Prop :=
  ∀ f : E 3 → M, ContMDiffOn 𝓘(ℝ, E 3) 𝓘(ℝ, E n) ∞ f {x | x ≠ 0} →
    ∃ B : E 3 → Alt 3 1, ContDiffOn ℝ ∞ B {x | x ≠ 0} ∧
      ∀ x, x ≠ 0 → ∀ a, f x ∈ (chartAt (E n) a).source →
        extDeriv B x = (A a (chartAt (E n) a (f x))).compContinuousLinearMap
          (fderiv ℝ (fun z => chartAt (E n) a (f z)) x)

theorem main :
    ∃ (n : ℕ) (_ : 0 < n) (M : Type) (_ : TopologicalSpace M)
      (_ : T2Space M) (_ : CompactSpace M) (_ : ConnectedSpace M)
      (_ : ChartedSpace (E (2 * n)) M) (_ : IsManifold 𝓘(ℝ, E (2 * n)) ∞ M)
      (A : LocalForms (2 * n) M 2) (h : M → ℝ),
      Symplectic A ∧ SphericallyTrivial A ∧ ContactCut A h ∧
      ¬ ∃ B : LocalForms (2 * n) M 1, PrimitiveOn A B {x | h x < 0} := by
  sorry

end OMA.S_mo_299811

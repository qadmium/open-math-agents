import Mathlib

/-!
# Symplectic invariance of Hodge numbers?

Source: https://mathoverflow.net/questions/237210
Credit: @qadmium
Conventions: In the main question the symplectic form is fixed. Use a Darboux atlas and impose integrability via local complex coordinates. On a compact Kähler manifold the (p,q) de Rham classes have dimension h^{p,q} (Popovici–Stelzig–Ugarte, arXiv:2001.02313, §1 after Definition 1.1). Type is the i(p−q) eigenspace of the sum of insertions of J. Equality is tested by every finite lower bound. The suggested first step in Remark 4 is not a connectedness hypothesis.
-/

namespace OMA.S_mo_237210

open Set
open scoped ContDiff

abbrev E (n : ℕ) := Fin (2 * n) → ℝ
abbrev Atlas (n : ℕ) (M : Type) [TopologicalSpace M] := M → OpenPartialHomeomorph M (E n)

variable {M : Type} [TopologicalSpace M] {n : ℕ}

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

abbrev Field (n : ℕ) (M : Type) := M → E n → E n →L[ℝ] E n
abbrev Form (n k : ℕ) (M : Type) := M → E n → E n [⋀^Fin k]→L[ℝ] ℂ

def ComplexStructure (A : Atlas n M) (J : Field n M) : Prop :=
  (∀ a, ContDiffOn ℝ ∞ (J a) (A a).target) ∧
  (∀ a b x, x ∈ (A a).source → x ∈ (A b).source →
    let T := fun z => A b ((A a).symm z)
    let D := fderiv ℝ T (A a x)
    ∀ v, D (J a (A a x) v) = J b (A b x) (D v)) ∧
  (∀ a z, z ∈ (A a).target →
    (∀ u, J a z (J a z u) = -u) ∧
    (∀ u v, standardForm (J a z u) (J a z v) = standardForm u v) ∧
    ∀ u : E n, u ≠ 0 → 0 < standardForm u (J a z u)) ∧
  ∀ a x, x ∈ (A a).target →
    ∃ b : OpenPartialHomeomorph (E n) (Fin n → ℂ),
      x ∈ b.source ∧ b.source ⊆ (A a).target ∧
      ContDiffOn ℝ ∞ b b.source ∧ ContDiffOn ℝ ∞ b.symm b.target ∧
      ∀ z ∈ b.source, ∀ v, fderiv ℝ b z (J a z v) = Complex.I • fderiv ℝ b z v

def SmoothForm (A : Atlas n M) {k : ℕ} (f : Form n k M) : Prop :=
  (∀ a, ContDiffOn ℝ ∞ (f a) (A a).target) ∧
  ∀ a b x, x ∈ (A a).source → x ∈ (A b).source →
    let T := fun z => A b ((A a).symm z)
    f a (A a x) = (f b (A b x)).compContinuousLinearMap (fderiv ℝ T (A a x))

def Exact (A : Atlas n M) : (k : ℕ) → Form n k M → Prop
  | 0, f => ∀ a x, x ∈ (A a).target → f a x = 0
  | k + 1, f => ∃ b : Form n k M, SmoothForm A b ∧
      ∀ a x, x ∈ (A a).target → extDeriv (b a) x = f a x

def PureClosed (A : Atlas n M) (J : Field n M) (p q : ℕ)
    (f : Form n (p + q) M) : Prop :=
  SmoothForm A f ∧ ∀ a x, x ∈ (A a).target →
    extDeriv (f a) x = 0 ∧ ∀ v : Fin (p + q) → E n,
      (∑ i, f a x (Function.update v i (J a x (v i)))) =
        ((p : ℂ) - (q : ℂ)) * Complex.I * f a x v

def HodgeAtLeast (A : Atlas n M) (J : Field n M) (p q r : ℕ) : Prop :=
  ∃ f : Fin r → Form n (p + q) M, (∀ i, PureClosed A J p q (f i)) ∧
    ∀ c : Fin r → ℂ, Exact A (p + q) (fun a x => ∑ i, c i • f i a x) → ∀ i, c i = 0

theorem main :
    ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
      (A : Atlas n X), Darboux A →
      ∀ J K : Field n X, ComplexStructure A J → ComplexStructure A K →
        ∀ p q r : ℕ, HodgeAtLeast A J p q r ↔ HodgeAtLeast A K p q r := by
  sorry

end OMA.S_mo_237210

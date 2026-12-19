import Mathlib

/-!
# Positive representatives of Chern classes

Source: https://mathoverflow.net/questions/245543
Credit: @qadmium
For nonzero Chern indices 1 ≤ p ≤ min(dim X, rank V), as in Xiao, arXiv:2007.12425, §§1.1–1.3. G i j changes fiber coordinates from i to j. Ample tests a projective embedding by sections of O(m) on the bundle of quotient lines, using homogeneous functions on nonzero covectors. Rank one gives projectivity of the base. One may refine charts to trivialize both bundles.
Use the Grassmann connection (arXiv:1808.03522, Lemma 1.2 and p. 7). Polarize the degree p determinant coefficient and alternate, dividing by p! and by 2 per skew pair. Only the de Rham class is fixed. Type (p,p) is the zero weight of the infinitesimal circle action. Test strict positivity on every complex frame in its complex orientation.
-/

namespace OMA.S_mo_245543

open Set
open scoped ContDiff

abbrev E (n : ℕ) := Fin n → ℂ
abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℂ
abbrev Atlas (n : ℕ) (X : Type) [TopologicalSpace X] :=
  X → OpenPartialHomeomorph X (E n)
abbrev Frames (r : ℕ) (X : Type) := X → X → X → Mat r
abbrev Form (n k : ℕ) (X : Type) := X → E n → E n [⋀^Fin k]→L[ℝ] ℂ

variable {n r N : ℕ} {X : Type} [TopologicalSpace X]

def ComplexAtlas (A : Atlas n X) : Prop :=
  (∀ x, x ∈ (A x).source) ∧
  ∀ i j x, x ∈ (A i).source → x ∈ (A j).source →
    DifferentiableAt ℂ (fun z => A j ((A i).symm z)) (A i x)

def BundleData (A : Atlas n X) (G : Frames r X) : Prop :=
  (∀ i x, x ∈ (A i).source → G i i x = 1) ∧
  (∀ i j k x, x ∈ (A i).source → x ∈ (A j).source → x ∈ (A k).source →
    G j k x * G i j x = G i k x) ∧
  ∀ i j x, x ∈ (A i).source → x ∈ (A j).source → ∀ s t,
    DifferentiableAt ℂ (fun z => G i j ((A i).symm z) s t) (A i x)

def Ample (A : Atlas n X) (G : Frames r X) : Prop :=
  BundleData A G ∧
  ∃ (m d : ℕ) (F : X → E n × E r → E d), 0 < m ∧
    (∀ i z, z ∈ (A i).target → ∀ u : E r,
      DifferentiableAt ℂ (F i) (z, u) ∧
      ∀ t : ℂ, F i (z, t • u) = (t ^ m) • F i (z, u)) ∧
    (∀ i j x, x ∈ (A i).source → x ∈ (A j).source → ∀ u : E r,
      F j (A j x, u) = F i (A i x, Matrix.vecMul u (G i j x))) ∧
    (∀ x y (u v : E r), u ≠ 0 → v ≠ 0 → ∀ t : ℂ, t ≠ 0 →
      F x (A x x, u) = t • F y (A y y, v) →
        x = y ∧ ∃ b : ℂ, u = b • v) ∧
    ∀ (x : X) (u : E r), u ≠ 0 → F x (A x x, u) ≠ 0 ∧
      ∀ (v : E n × E r) (a : ℂ), fderiv ℂ (F x) (A x x, u) v = a • F x (A x x, u) →
        v.1 = 0 ∧ ∃ b : ℂ, v.2 = b • u

def Projection (A : Atlas n X) (G : Frames r X) (P : X → Mat N) : Prop :=
  ∃ L : X → E n → Matrix (Fin N) (Fin r) ℂ,
    (∀ i a b, ContDiffOn ℝ ∞ (fun z => L i z a b) (A i).target) ∧
    (∀ i a b, ContDiffOn ℝ ∞ (fun z => P ((A i).symm z) a b) (A i).target) ∧
    (∀ i j x, x ∈ (A i).source → x ∈ (A j).source →
      L j (A j x) * G i j x = L i (A i x)) ∧
    ∀ x, (P x).IsHermitian ∧ P x * P x = P x ∧
      Function.Injective (L x (A x x)).mulVec ∧
      range (L x (A x x)).mulVec = range (P x).mulVec

noncomputable def curvature (A : Atlas n X) (P : X → Mat N)
    (a : X) (u v : E n) : Mat N :=
  let D := fun w : E n => Matrix.of fun i j =>
    fderiv ℝ (fun z => P ((A a).symm z) i j) (A a a) w
  (Complex.I / (2 * Real.pi : ℂ)) • (P a * (D u * D v - D v * D u) * P a)

noncomputable def chernPolynomial (p : ℕ) (B : Mat N) : ℂ :=
  let K : Matrix (Fin N) (Fin N) (PowerSeries ℂ) :=
    1 + Matrix.of (fun i j => PowerSeries.C (B i j) * PowerSeries.X)
  PowerSeries.coeff p K.det

def evenSlot {p : ℕ} (i : Fin p) : Fin (2 * p) := ⟨2 * i.val, by omega⟩
def oddSlot {p : ℕ} (i : Fin p) : Fin (2 * p) := ⟨2 * i.val + 1, by omega⟩

noncomputable def chernForm (A : Atlas n X) (P : X → Mat N) (p : ℕ) (x : X)
    (v : Fin (2 * p) → E n) : ℂ :=
  (∑ σ : Equiv.Perm (Fin (2 * p)), ((Equiv.Perm.sign σ).val : ℂ) *
    ∑ S : Finset (Fin p), (-1 : ℂ) ^ (p - S.card) *
      chernPolynomial p (∑ i ∈ S, curvature A P x (v (σ (evenSlot i))) (v (σ (oddSlot i))))) /
    (2 ^ p * (Nat.factorial p : ℂ))

def SmoothForm (A : Atlas n X) {k : ℕ} (f : Form n k X) : Prop :=
  (∀ i, ContDiffOn ℝ ∞ (f i) (A i).target) ∧
  ∀ i j x, x ∈ (A i).source → x ∈ (A j).source →
    let T := fun z => A j ((A i).symm z)
    f i (A i x) = (f j (A j x)).compContinuousLinearMap (fderiv ℝ T (A i x))

def Exact (A : Atlas n X) : (k : ℕ) → (X → (Fin k → E n) → ℂ) → Prop
  | 0, f => ∀ x v, f x v = 0
  | k + 1, f => ∃ b : Form n k X, SmoothForm A b ∧
      ∀ x v, extDeriv (b x) (A x x) v = f x v

def PositiveRepresentative (A : Atlas n X) (G : Frames r X) (p : ℕ) : Prop :=
  ∃ (d : ℕ) (P : X → Mat d) (f : Form n (2 * p) X),
    Projection A G P ∧ SmoothForm A f ∧
    Exact A (2 * p) (fun x v => f x (A x x) v - chernForm A P p x v) ∧
    ∀ x, extDeriv (f x) (A x x) = 0 ∧
      ∀ v : Fin (2 * p) → E n,
        (f x (A x x) v).im = 0 ∧
        (∑ i, f x (A x x) (Function.update v i (Complex.I • v i))) = 0 ∧
        (LinearIndependent ℂ (fun i : Fin p => v (evenSlot i)) →
          (∀ i : Fin p, v (oddSlot i) = Complex.I • v (evenSlot i)) →
          0 < (f x (A x x) v).re)

theorem main :
    ∀ (n r p : ℕ), 1 ≤ p → p ≤ min n r →
      ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
        (A : Atlas n X), ComplexAtlas A → (∃ H : Frames 1 X, Ample A H) →
        ∀ G : Frames r X, Ample A G → PositiveRepresentative A G p := by
  sorry

end OMA.S_mo_245543

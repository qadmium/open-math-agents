import Mathlib

/-!
# Base locus of vector bundles on K3 surface with positive $c_1$

Source: https://mathoverflow.net/questions/424349
Credit: @qadmium
The explicit existence question, over the complex numbers. H is the ample generator. A nowhere-zero holomorphic two-form trivializes the canonical bundle. The coordinates of a section at x are in frame x; the transition i to j acts on columns. Arbitrary point-indexed refinements suffice to trivialize any further bundle.
Use GAGA and Serre vanishing. Riemann–Roch for H^m and E(mH) encodes H² = 2rd and the third Mukai component χ(E) − r = c²d by the two eventual dimensions (Coskun–Nuer–Yoshioka, arXiv:2106.13047, §§2.1–2.2). Coprimality rules out equal slopes. It suffices to test subsheaves given by generically injective bundle maps: saturating cannot decrease slope, and saturated subsheaves of bundles on a smooth surface are reflexive, hence locally free (Stacks, Tag 0B3N).
-/

namespace OMA.S_mo_424349

open Set Filter

abbrev Plane := Fin 2 → ℂ
abbrev Atlas (X : Type) [TopologicalSpace X] := X → OpenPartialHomeomorph X Plane
abbrev Lines (X : Type) := X → X → X → ℂ
abbrev Sq (r : ℕ) := Matrix (Fin r) (Fin r) ℂ
abbrev Frames (X : Type) (r : ℕ) := X → X → X → Sq r

variable {X : Type} [TopologicalSpace X] {r : ℕ}

def Domains (A : Atlas X) (i : X) := (A i).source

def K3Charts (A : Atlas X) : Prop :=
  (∀ i, i ∈ Domains A i) ∧
  (∀ i j x, x ∈ Domains A i ∩ Domains A j →
    DifferentiableAt ℂ (fun z => A j ((A i).symm z)) (A i x)) ∧
  ∃ w : X → Plane → ℂ,
    (∀ i, DifferentiableOn ℂ (w i) (A i).target) ∧
    (∀ i x, x ∈ Domains A i → w i (A i x) ≠ 0) ∧
    ∀ i j x, x ∈ Domains A i ∩ Domains A j →
      let T := fun z => A j ((A i).symm z)
      w i (A i x) = w j (A j x) * LinearMap.det (fderiv ℂ T (A i x)).toLinearMap

def Hol (A : Atlas X) (V : Set X) (f : X → ℂ) : Prop :=
  ∀ x ∈ V, DifferentiableAt ℂ (fun z => f ((A x).symm z)) (A x x)

def Refines (A : Atlas X) (V : X → Set X) : Prop :=
  ∀ i, i ∈ V i ∧ IsOpen (V i) ∧ V i ⊆ Domains A i

def LineData (A : Atlas X) (V : X → Set X) (h : Lines X) : Prop :=
  (∀ i j, Hol A (V i ∩ V j) (h i j)) ∧
  (∀ i j x, x ∈ V i ∩ V j → h i j x ≠ 0) ∧
  ∀ i j k x, x ∈ V i ∩ V j ∩ V k → h i k x = h j k x * h i j x

def PowerOf (A : Atlas X) (V : X → Set X) (h b : Lines X) (k : ℤ) : Prop :=
  ∃ a : X → X → ℂ,
    (∀ i, Hol A (V i) (a i) ∧ ∀ x ∈ V i, a i x ≠ 0) ∧
    ∀ i j x, x ∈ V i ∩ V j → a j x * b i j x = h i j x ^ k * a i x

def Polarization (A : Atlas X) (h : Lines X) : Prop :=
  LineData A (Domains A) h ∧
  (∀ (V : X → Set X) (b : Lines X), Refines A V → LineData A V b →
    ∃ k : ℤ, PowerOf A V h b k) ∧
  ∃ (m N : ℕ) (s : Fin (N + 1) → X → ℂ), 0 < m ∧
    (∀ j i, Hol A (Domains A i) (fun x => h x i x ^ m * s j x)) ∧
    (∀ x y : X, ∀ a : ℂ, a ≠ 0 → (∀ j, s j x = a * s j y) → x = y) ∧
    ∀ x, ∃ j, s j x ≠ 0 ∧ Function.Injective (fderiv ℂ
      (fun z : Plane => fun l => s l ((A x).symm z) / s j ((A x).symm z)) (A x x))

def BundleData (A : Atlas X) (V : X → Set X) (E : Frames X r) : Prop :=
  (∀ i j a b, Hol A (V i ∩ V j) (fun x => E i j x a b)) ∧
  (∀ i j x, x ∈ V i ∩ V j → (E i j x).det ≠ 0) ∧
  ∀ i j k x, x ∈ V i ∩ V j ∩ V k → E i k x = E j k x * E i j x

def Stable (A : Atlas X) (h : Lines X) (E : Frames X r) (c : ℕ) : Prop :=
  ∀ (q : ℕ) (k : ℤ) (V : X → Set X) (F : Frames X q)
    (f : X → X → Matrix (Fin r) (Fin q) ℂ),
    0 < q → q < r → Refines A V → BundleData A V F →
    PowerOf A V h (fun i j x => (F i j x).det) k →
    (∀ i a b, Hol A (V i) (fun x => f i x a b)) →
    (∀ i j x, x ∈ V i ∩ V j → f j x * F i j x = E i j x * f i x) →
    (∃ x, Function.Injective (f x x).mulVec) →
    k * (r : ℤ) < (c : ℤ) * q

def SectionOf (A : Atlas X) (h : Lines X) (E : Frames X r) (m : ℕ)
    (s : X → Fin r → ℂ) : Prop :=
  ∀ i a, Hol A (Domains A i)
    (fun x => h x i x ^ m * ((E x i x).mulVec (s x)) a)

def SectionCount (A : Atlas X) (h : Lines X) (E : Frames X r) (m b : ℕ) : Prop :=
  ∃ s : Fin b → X → Fin r → ℂ,
    (∀ i, SectionOf A h E m (s i)) ∧ LinearIndependent ℂ s ∧
    ∀ t, SectionOf A h E m t → t ∈ Submodule.span ℂ (range s)

theorem main :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
      (_ : SimplyConnectedSpace X) (A : Atlas X) (h : Lines X)
      (r c d : ℕ) (E : Frames X r),
      0 < r ∧ 0 < c ∧ 0 < d ∧ r.Coprime c ∧
      K3Charts A ∧ Polarization A h ∧
      BundleData A (Domains A) E ∧
      PowerOf A (Domains A) h (fun i j x => (E i j x).det) c ∧ Stable A h E c ∧
      (∀ᶠ m : ℕ in atTop,
        SectionCount A h (r := 1) (fun _ _ _ => 1) m (2 + r * d * m ^ 2) ∧
        SectionCount A h E m (r + c ^ 2 * d + 2 * r * d * c * m + r ^ 2 * d * m ^ 2)) ∧
      ∀ x : X, ∃ v : Fin r → ℂ, ∀ s, SectionOf A h E 0 s → s x ≠ v := by
  sorry

end OMA.S_mo_424349

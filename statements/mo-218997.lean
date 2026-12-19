import Mathlib

/-!
# Are hypersurfaces robustly simply connected?

Source: https://mathoverflow.net/questions/218997
Credit: @qadmium
As in the author's linked MO 217598, work over ℂ, with the little-o for a fixed X and the constant depending only on d,n. D is the pushforward of ramification. Use the displayed exponent n−2. Embed Y projectively and take the graph; proper with finite fibers is finite (Stacks 02LS). Its nonempty standard affine charts are normal integral varieties, meeting pairwise. A general plane avoids the exceptional codimension-two set and meets each branch component transversely. There the coefficient is the sum of e−1, hence k minus the number of distinct fiber points (Stacks 0C1B).
-/

namespace OMA.S_mo_218997

open Set

abbrev Ix (n : ℕ) := Fin (n + 1)
abbrev Vec (n : ℕ) := Ix n → ℂ
abbrev Proj (n : ℕ) := Projectivization ℂ (Vec n)
abbrev Poly (n : ℕ) := MvPolynomial (Ix n) ℂ

def Hypersurface {n : ℕ} (F : Poly n) : Set (Proj n) :=
  {x | MvPolynomial.eval x.rep F = 0}

def SmoothOfDegree {n : ℕ} (F : Poly n) (d : ℕ) : Prop :=
  F ≠ 0 ∧ F.IsHomogeneous d ∧
    ∀ x ∈ Hypersurface F, ∃ i : Ix n, MvPolynomial.eval x.rep (MvPolynomial.pderiv i F) ≠ 0

abbrev Coords (n m : ℕ) := Ix n ⊕ Ix m

def patch {n m : ℕ} (Y : Set (Proj n × Proj m)) (i : Ix n) (j : Ix m) :
    Set (Coords n m → ℂ) :=
  {z | ∃ (x : Proj n) (y : Proj m), (x, y) ∈ Y ∧ x.rep i ≠ 0 ∧ y.rep j ≠ 0 ∧
    z = Sum.elim (fun a => x.rep a / x.rep i) (fun b => y.rep b / y.rep j)}

def AffineNormal {ι : Type} (U : Set (ι → ℂ)) : Prop :=
  (∀ z : ι → ℂ, (∀ P : MvPolynomial ι ℂ, (∀ y ∈ U, MvPolynomial.eval y P = 0) →
      MvPolynomial.eval z P = 0) → z ∈ U) ∧
    (U.Nonempty →
      let A := Algebra.adjoin ℂ (range (fun a : ι => fun y : U => y.val a))
      IsDomain A ∧ IsIntegrallyClosed A)

def NormalGraph {n m : ℕ} (Y : Set (Proj n × Proj m)) : Prop :=
  (∀ i j, AffineNormal (patch Y i j)) ∧
    ∀ i j i' j', (patch Y i j).Nonempty → (patch Y i' j').Nonempty →
      ∃ x y, (x, y) ∈ Y ∧ x.rep i ≠ 0 ∧ y.rep j ≠ 0 ∧ x.rep i' ≠ 0 ∧ y.rep j' ≠ 0

def fiber {n m : ℕ} (Y : Set (Proj n × Proj m)) (x : Proj n) : Set (Proj m) :=
  {y | (x, y) ∈ Y}

def FiniteCover {n m : ℕ} (X : Set (Proj n)) (Y : Set (Proj n × Proj m)) (k : ℕ) : Prop :=
  NormalGraph Y ∧ (∀ x, (fiber Y x).Finite ∧ ((fiber Y x).Nonempty ↔ x ∈ X)) ∧
    ∃ (e : ℕ) (P : Poly n), P.IsHomogeneous e ∧ (X \ Hypersurface P).Nonempty ∧
      ∀ x ∈ X \ Hypersurface P, (fiber Y x).ncard = k

abbrev Cuts (n : ℕ) := Fin (n - 2) × Ix n

def InPlane {n : ℕ} (A : Cuts n → ℂ) (x : Proj n) : Prop :=
  ∀ i : Fin (n - 2), ∑ j : Ix n, A (i, j) * x.rep j = 0

def BranchBound {n m : ℕ} (X : Set (Proj n)) (Y : Set (Proj n × Proj m))
    (k : ℕ) (b : ℝ) : Prop :=
  ∃ P : MvPolynomial (Cuts n) ℂ, P ≠ 0 ∧
    ∀ A : Cuts n → ℂ, MvPolynomial.eval A P ≠ 0 →
      ∃ S : Finset (Proj n),
        (∀ x, x ∈ S ↔ x ∈ X ∧ InPlane A x ∧ (fiber Y x).ncard < k) ∧
        b ≤ ∑ x ∈ S, ((k : ℝ) - ((fiber Y x).ncard : ℝ))

theorem main :
    ∀ n d : ℕ, 3 ≤ n → 0 < d → ∃ c : ℝ, 0 < c ∧
      ∀ F : Poly n, SmoothOfDegree F d →
        ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 0 < k →
          ∀ (m : ℕ) (Y : Set (Proj n × Proj m)), FiniteCover (Hypersurface F) Y k →
            BranchBound (Hypersurface F) Y k ((c - ε) * k) := by
  sorry

end OMA.S_mo_218997

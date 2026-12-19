import Mathlib

/-!
# Phantom map in homotopy and homology exists?

Source: https://mathoverflow.net/questions/407279
Credit: @qadmium
Use the finite Spanier–Whitehead category (N. P. Strickland, arXiv:2001.08196, §§2.1–2.2). A common suspension shifts degrees and represents any map by a pointed map of connected finite CW complexes. Susp is the smash product with the pointed m-sphere, with the wedge collapsed. Composing at stage m with a k-sphere tests degree k − m. Stable zero means based nullity at some later stage. For these connected representatives the positive integral homology groups are exactly the possibly nonzero reduced ones.
-/

namespace OMA.S_mo_407279

open Set Topology AlgebraicTopology

abbrev Sphere (n : ℕ) := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

variable {X Y : Type} {n : ℕ}

def wedgeRel (x : X) (s : Sphere n) (u v : X × Sphere n) : Prop :=
  (u.1 = x ∨ u.2 = s) ∧ (v.1 = x ∨ v.2 = s)

abbrev Susp (x : X) (s : Sphere n) := Quot (wedgeRel x s)

def smash (x : X) (s : Sphere n) (a : X) (b : Sphere n) : Susp x s :=
  Quot.mk (wedgeRel x s) (a, b)

variable [TopologicalSpace X] [TopologicalSpace Y]

def Induced (x : X) (y : Y) (f : C(X, Y)) (s : Sphere n)
    (F : C(Susp x s, Susp y s)) : Prop :=
  ∀ a b, F (smash x s a b) = smash y s (f a) b

def StablyNull (x : X) (y : Y) (f : C(X, Y)) : Prop :=
  ∃ (m : ℕ) (s : Sphere m) (F : C(Susp x s, Susp y s)), Induced x y f s F ∧
    F.HomotopicRel (ContinuousMap.const _ (smash y s y s)) {smash x s x s}

def ZeroOnStems (x : X) (y : Y) (f : C(X, Y)) : Prop :=
  ∀ (m : ℕ) (s : Sphere m) (F : C(Susp x s, Susp y s)), Induced x y f s F →
    ∀ (k : ℕ) (b : Sphere k) (u : C(Sphere k, Susp x s)),
      u b = smash x s x s → StablyNull b (smash y s y s) (F.comp u)

def ZeroOnIntegralHomology (f : C(X, Y)) : Prop :=
  ∀ k : ℕ, ((singularHomologyFunctor.{0} AddCommGrpCat.{0} (k + 1)).obj
    (AddCommGrpCat.of ℤ)).map (TopCat.ofHom f) = 0

theorem main :
    ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
      [PathConnectedSpace X] [PathConnectedSpace Y]
      [CWComplex (univ : Set X)] [CWComplex (univ : Set Y)],
      CWComplex.Finite (univ : Set X) → CWComplex.Finite (univ : Set Y) →
      ∀ (x : X) (y : Y) (f : C(X, Y)), f x = y →
        ZeroOnStems x y f → ZeroOnIntegralHomology f → StablyNull x y f := by
  sorry

end OMA.S_mo_407279

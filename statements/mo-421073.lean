import Mathlib

/-!
# Does quasi-coherent modules over $(X^{\text{an}},\mathcal{O}_{X^{\text{an}}})$ have enough injectives?

Source: https://mathoverflow.net/questions/421073
Credit: @qadmium
The analytification is given by a finite affine cover with regular transitions and closed overlap graphs (separatedness), as in SGA 1, XII §1. The ringed-space meaning of quasi-coherent is Stacks 01BD, cited in the discussion, and Liu, arXiv:2407.11656, Def. 1.1. Stacks 01BK permits column-finite presentations locally; the index sets need not be finite. Both monomorphisms and injectivity are internal to this full subcategory.
-/

namespace OMA.S_mo_421073

open scoped Manifold
open TopologicalSpace

abbrev Model (d : ℕ) := EuclideanSpace ℂ (Fin d)

variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Model d) X]

def Hol (d : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (Model d) X]
    (U : Opens X) (a : X → ℂ) : Prop :=
  MDifferentiableOn 𝓘(ℂ, Model d) 𝓘(ℂ, ℂ) a U

structure AnalyticModule (d : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Model d) X] where
  obj : Opens X → AddCommGrpCat.{0}
  res : ∀ {V U : Opens X}, V ≤ U → (obj U →+ obj V)
  ident : ∀ U (s : obj U), res le_rfl s = s
  trans : ∀ {U V W : Opens X} (h : V ≤ U) (k : W ≤ V) (s : obj U),
    res k (res h s) = res (k.trans h) s
  glue : ∀ (U : Opens X) (I : Type) (V : I → Opens X) (h : ∀ i, V i ≤ U),
    (∀ x ∈ U, ∃ i, x ∈ V i) → ∀ s : ∀ i, obj (V i),
    (∀ i j, res (inf_le_left (b := V j)) (s i) = res (inf_le_right (a := V i)) (s j)) →
    ∃! t : obj U, ∀ i, res (h i) t = s i
  mul : ∀ U, (X → ℂ) → (obj U →+ obj U)
  one : ∀ U (s : obj U), mul U 1 s = s
  plus : ∀ U a b, Hol d U a → Hol d U b → ∀ s, mul U (a + b) s = mul U a s + mul U b s
  times : ∀ U a b, Hol d U a → Hol d U b → ∀ s, mul U (a * b) s = mul U a (mul U b s)
  local_mul : ∀ {U V} (h : V ≤ U) a b, Hol d U a → Hol d V b → Set.EqOn a b V →
    ∀ s, res h (mul U a s) = mul V b (res h s)

def Algebraic {ι : Type} (V : Set (ι → ℂ)) : Prop :=
  ∃ P : Set (MvPolynomial ι ℂ), ∀ a, a ∈ V ↔ ∀ p ∈ P, MvPolynomial.eval a p = 0

def Analytification (d : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Model d) X] : Prop :=
  ∃ (r m : ℕ) (U : Fin r → Opens X) (z : Fin r → X → Fin m → ℂ),
    (∀ x : X, ∃ i, x ∈ U i) ∧
    (∀ i, Algebraic (z i '' (U i : Set X)) ∧
      Topology.IsEmbedding (fun x : U i => z i x) ∧
      MDifferentiableOn 𝓘(ℂ, Model d) 𝓘(ℂ, Fin m → ℂ) (z i) (U i) ∧
      ∀ x ∈ U i, Function.Injective (mfderiv 𝓘(ℂ, Model d) 𝓘(ℂ, Fin m → ℂ) (z i) x)) ∧
    (∀ i j, Algebraic ((fun x => Sum.elim (z i x) (z j x)) ''
      ((U i : Set X) ∩ (U j : Set X)))) ∧
    ∀ i j, ∀ x ∈ U i, x ∈ U j →
      ∃ (q : MvPolynomial (Fin m) ℂ) (p : Fin m → MvPolynomial (Fin m) ℂ),
        MvPolynomial.eval (z i x) q ≠ 0 ∧
        ∀ y ∈ U i, MvPolynomial.eval (z i y) q ≠ 0 →
          y ∈ U j ∧ ∀ k, z j y k * MvPolynomial.eval (z i y) q = MvPolynomial.eval (z i y) (p k)

def QuasiCoherent (F : AnalyticModule d X) : Prop :=
  ∀ x : X, ∃ U : Opens X, x ∈ U ∧ ∃ (I J : Type) (s : I → F.obj U)
      (b : J → I →₀ (X → ℂ)),
    (∀ j i, Hol d U (b j i)) ∧
    (∀ j, (b j).sum (fun i a => F.mul U a (s i)) = 0) ∧
    (∀ (V : Opens X) (h : V ≤ U) (t : F.obj V), ∀ y ∈ V,
      ∃ (W : Opens X) (e : W ≤ V), y ∈ W ∧ ∃ a : I →₀ (X → ℂ),
        (∀ i, Hol d W (a i)) ∧
        F.res e t = a.sum (fun i f => F.mul W f (F.res (e.trans h) (s i)))) ∧
    ∀ (V : Opens X) (h : V ≤ U) (a : I →₀ (X → ℂ)), (∀ i, Hol d V (a i)) →
      a.sum (fun i f => F.mul V f (F.res h (s i))) = 0 →
      ∀ y ∈ V, ∃ W : Opens X, W ≤ V ∧ y ∈ W ∧ ∃ r : J →₀ (X → ℂ),
        (∀ j, Hol d W (r j)) ∧
        ∀ i, ∀ z ∈ W, a i z = r.sum (fun j f => f z * b j i z)

abbrev QCoh (d : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Model d) X] :=
  {F : AnalyticModule d X // QuasiCoherent F}

structure Arrow (F G : QCoh d X) where
  app : ∀ U, F.val.obj U →+ G.val.obj U
  natural : ∀ {U V : Opens X} (h : V ≤ U) s, app V (F.val.res h s) = G.val.res h (app U s)
  linear : ∀ U a, Hol d U a → ∀ s, app U (F.val.mul U a s) = G.val.mul U a (app U s)

def Monic {A B : QCoh d X} (i : Arrow A B) : Prop :=
  ∀ (C : QCoh d X) (u v : Arrow C A),
    (∀ U s, i.app U (u.app U s) = i.app U (v.app U s)) → ∀ U s, u.app U s = v.app U s

def InjectiveObject (I : QCoh d X) : Prop :=
  ∀ (A B : QCoh d X) (i : Arrow A B), Monic i →
    ∀ f : Arrow A I, ∃ g : Arrow B I, ∀ U s, g.app U (i.app U s) = f.app U s

theorem main :
    ∀ (d : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
      [ChartedSpace (Model d) X] [IsManifold 𝓘(ℂ, Model d) 1 X],
      Analytification d X → ∀ F : QCoh d X,
        ∃ I : QCoh d X, InjectiveObject I ∧ ∃ i : Arrow F I, Monic i := by
  sorry

end OMA.S_mo_421073

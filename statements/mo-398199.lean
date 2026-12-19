import Mathlib

/-!
# Minimal generators of the fundamental groups of Whitehead doubled knot

Source: https://mathoverflow.net/questions/398199
Credit: @qadmium
Conventions: The core of an open tube is a tame knot; nontriviality is detected by its noncyclic knot group. A framing gives the preferred longitude exactly when the push-off dies in the abelianization. Use the Whitehead pattern presentation in Dutra, arXiv:2212.13081, §3, p.7, also arXiv:2611.15673, (2.2)–(2.3). In the gluing shown in the question, the companion meridian becomes the solid torus meridian μ, and the longitude becomes t μⁿ. Eliminate t by van Kampen. The universal quantifiers over knots and integer twists include mirrors and both choices of orientation. Generators are unrestricted.
-/

namespace OMA.S_mo_398199

open Set Topology

abbrev ThreeSphere := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

def Complement (e : C(Circle × ℂ, ThreeSphere)) : Set ThreeSphere :=
  (Set.range (fun u : Circle => e (u, 0)))ᶜ

noncomputable def turn (t : unitInterval) : Circle :=
  Circle.exp (2 * Real.pi * (t : ℝ))

def Peripheral (e : C(Circle × ℂ, ThreeSphere)) (p : ↥(Complement e))
    (m l : FundamentalGroup (↥(Complement e)) p) : Prop :=
  ∃ a b : Path p p,
    (∀ t, (a t).val = e (1, (turn t : ℂ))) ∧
    (∀ t, (b t).val = e (turn t, 1)) ∧
    m = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a) ∧
    l = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk b) ∧
    Abelianization.of l = 1

abbrev Joined (G : Type) [Group G] := Monoid.Coprod G (FreeGroup (Fin 2))

def Relators {G : Type} [Group G] (m l : G) (n : ℤ) : Set (Joined G) :=
  let x : Joined G := Monoid.Coprod.inr (FreeGroup.of (0 : Fin 2))
  let y : Joined G := Monoid.Coprod.inr (FreeGroup.of (1 : Fin 2))
  let c := y * x⁻¹ * y⁻¹
  let μ := c * x
  let t : Joined G := Monoid.Coprod.inl (l * m ^ (-n))
  {μ * (Monoid.Coprod.inl m)⁻¹,
   t * y * t⁻¹ * x⁻¹,
   t * (μ * y⁻¹) * t⁻¹ * c⁻¹}

abbrev DoubleGroup {G : Type} [Group G] (m l : G) (n : ℤ) :=
  Joined G ⧸ Subgroup.normalClosure (Relators m l n)

def GeneratedBy (G : Type) [Group G] (r : ℕ) : Prop :=
  ∃ s : Fin r → G, Subgroup.closure (range s) = ⊤

theorem main :
    ∀ (e : C(Circle × ℂ, ThreeSphere)), IsOpenEmbedding e →
      ∀ p : ↥(Complement e), ¬ IsCyclic (FundamentalGroup (↥(Complement e)) p) →
        ∀ m l : FundamentalGroup (↥(Complement e)) p, Peripheral e p m l →
          ∀ (n : ℤ) (r : ℕ), GeneratedBy (DoubleGroup m l n) r →
            GeneratedBy (FundamentalGroup (↥(Complement e)) p) r := by
  sorry

end OMA.S_mo_398199

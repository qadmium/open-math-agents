import Mathlib

/-!
# Any abelian group embeds into a Chow group

Source: https://mathoverflow.net/questions/373659
Credit: @qadmium
Conventions: Stacks Project, Tags 02RV, 02RN and 02MB. Cycles are over k; only the geometric checks use an algebraic closure. At a homogeneous prime choose a nonvanishing coordinate. The punctured cone there is a product with the multiplicative group, so its local length at the generic point above a prime cycle is unchanged. Every rational function on a projective integral subvariety is a ratio of forms of the same degree.
-/

namespace OMA.S_mo_373659

open MvPolynomial

universe u

abbrev Forms (K : Type u) [Field K] (N : ℕ) := MvPolynomial (Fin N) K

variable {K : Type u} [Field K] {N : ℕ}

def ProjectivePrime (I : Ideal (Forms K N)) : Prop :=
  I.IsPrime ∧ (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) ∧
    ∃ j : Fin N, X j ∉ I

def SmoothGeometric (I : Ideal (Forms K N)) (d : ℕ) : Prop :=
  ProjectivePrime I ∧ ringKrullDim (Forms K N ⧸ I) = ↑(d + 1) ∧
  let L := AlgebraicClosure K
  let J := I.map (MvPolynomial.map (algebraMap K L))
  J.IsPrime ∧ ∀ x : Fin N → L, x ≠ 0 → (∀ f ∈ J, eval x f = 0) →
    let gradients := (fun f : Forms L N => fun j => eval x (pderiv j f)) '' (J : Set (Forms L N))
    Module.finrank L (Submodule.span L gradients) + (d + 1) = N

def Subvariety (I : Ideal (Forms K N)) (d i : ℕ) (P : Ideal (Forms K N)) : Prop :=
  I ≤ P ∧ ProjectivePrime P ∧
    ∃ e : ℕ, e + i = d ∧ ringKrullDim (Forms K N ⧸ P) = ↑(e + 1)

abbrev Cycles (I : Ideal (Forms K N)) (d i : ℕ) :=
  {P : Ideal (Forms K N) // Subvariety I d i P} →₀ ℤ

noncomputable def cutLength {I : Ideal (Forms K N)} {d i : ℕ}
    (P : {Q : Ideal (Forms K N) // Subvariety I d i Q})
    (W : Ideal (Forms K N)) (f : Forms K N) : ℤ :=
  letI : P.val.IsPrime := P.property.2.1.1
  let R := Localization.AtPrime P.val
  let J := (W ⊔ Ideal.span {f}).map (algebraMap (Forms K N) R)
  ((Module.length R (R ⧸ J)).toNat : ℤ)

def Principal {I : Ideal (Forms K N)} {d i : ℕ} (z : Cycles I d i) : Prop :=
  0 < i ∧ ∃ W : Ideal (Forms K N), Subvariety I d (i - 1) W ∧
    ∃ (m : ℕ) (f g : Forms K N),
      f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ f ∉ W ∧ g ∉ W ∧
      ∀ P, z P = cutLength P W f - cutLength P W g

noncomputable abbrev Chow (I : Ideal (Forms K N)) (d i : ℕ) :=
  Cycles I d i ⧸ AddSubgroup.closure {z : Cycles I d i | Principal z}

theorem main :
    ∀ (G : Type u) [AddCommGroup G],
      ∃ (k : Type u) (_ : Field k) (_ : PerfectField k)
        (n d : ℕ) (I : Ideal (Forms k (n + 1))) (i : ℕ),
        SmoothGeometric I d ∧ ∃ f : G →+ Chow I d i, Function.Injective f := by
  sorry

end OMA.S_mo_373659

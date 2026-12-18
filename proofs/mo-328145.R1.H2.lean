import OMAReductions.R_mo_328145_R1

-- Step mo-328145.R1.H2: hypothesis H2 of reduction mo-328145.R1
-- Credit: @qadmium
-- H2 := ∀ (g h : GeneralLinearGroup (Fin 2) ℂ), IsUnipotent g → IsUnipotent h →     ((g : Matrix (Fin 2) (Fin 2) ℂ) ≠ !![1, (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1; 0, 1] ∨      (h : Matrix (Fin 2) (Fin 2) ℂ) ≠ !![1, (h : Matrix (Fin 2) (Fin 2) ℂ) 0 1; 0, 1]) →     Nonempty (SpringerFiber 2 h ≃ₜ SpringerFiber 2 g) → IsConj h g

open Matrix
open OMA.S_mo_328145

namespace OMA

abbrev M := Matrix (Fin 2) (Fin 2) ℂ
abbrev G := GeneralLinearGroup (Fin 2) ℂ

noncomputable def jordan : G :=
  GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by simp [det_fin_two])

lemma square_zero {A : M} (h : IsNilpotent A) : A * A = 0 := by
  have hc := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h
  rw [isNilpotent_iff_eq_zero, sub_eq_zero, Fintype.card_fin] at hc
  have e := A.aeval_self_charpoly
  rw [hc, map_pow, Polynomial.aeval_X, pow_two] at e
  exact e

lemma jordan_basis {A : M} (hn : A ≠ 0) (hs : A * A = 0) :
    ∃ P : M, P.det ≠ 0 ∧ A * P = P * !![0, 1; 0, 0] := by
  have z (i j : Fin 2) : A i 0 * A 0 j + A i 1 * A 1 j = 0 := by
    simpa [mul_apply, Fin.sum_univ_two] using congrArg (fun B : M => B i j) hs
  by_cases h : A 1 0 = 0
  · have hb : A 0 1 ≠ 0 := by
      intro hb
      have a : A 0 0 = 0 := by simpa [hb] using z 0 0
      have d : A 1 1 = 0 := by simpa [hb] using z 1 1
      apply hn
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h, hb, a, d]
    refine ⟨!![A 0 1, 0; A 1 1, 1], by simpa [det_fin_two] using hb, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, z]
  · refine ⟨!![A 0 0, 1; A 1 0, 0], by simpa [det_fin_two] using h, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, z]

lemma normal_form {g : G} (hg : IsUnipotent g) (hn : g ≠ 1) :
    ∃ x : G, g * x = x * jordan := by
  have ne : (g : M) - 1 ≠ 0 := fun h => hn (Units.ext (sub_eq_zero.mp h))
  obtain ⟨P, hp, e⟩ := jordan_basis ne (square_zero hg)
  refine ⟨GeneralLinearGroup.mkOfDetNeZero P hp, Units.ext ?_⟩
  rw [Units.val_mul, Units.val_mul, GeneralLinearGroup.val_mkOfDetNeZero]
  rw [sub_mul, one_mul, sub_eq_iff_eq_add] at e
  rw [e, show (jordan : M) = !![0, 1; 0, 0] + 1 by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jordan, one_apply], mul_add, mul_one]

lemma stable_coset {z b : G} (hb : b ∈ upperB 2) (he : jordan * z = z * b) :
    z ∈ upperB 2 := by
  have b10 : (b : M) 1 0 = 0 := hb (by decide : id (0 : Fin 2) < id 1)
  have ent (i : Fin 2) := congrArg (fun g : G => (g : M) i 0) he
  have e0 : (z : M) 0 0 + (z : M) 1 0 = (z : M) 0 0 * (b : M) 0 0 := by
    simpa [jordan, mul_apply, Fin.sum_univ_two, b10] using ent 0
  have e1 : (z : M) 1 0 = (z : M) 1 0 * (b : M) 0 0 := by
    simpa [jordan, mul_apply, Fin.sum_univ_two, b10] using ent 1
  have h : (z : M) 1 0 = 0 := by
    by_contra hn
    have hb0 : (b : M) 0 0 = 1 := mul_left_cancel₀ hn (e1.symm.trans (mul_one _).symm)
    rw [hb0, mul_one] at e0
    exact hn (add_eq_left.mp e0)
  change BlockTriangular (z : M) id
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact h | simp at hij

lemma one_flag {g x : G} (e : g * x = x * jordan) :
    Subsingleton (SpringerFiber 2 g) := by
  have fixed (p : SpringerFiber 2 g) : (x : G ⧸ upperB 2) = p.val := by
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective p.val
    have hb := p.property y hy
    rw [← hy, QuotientGroup.eq]
    apply stable_coset hb
    have eq : jordan * x⁻¹ = x⁻¹ * g := by
      rw [mul_inv_eq_iff_eq_mul, mul_assoc, e, inv_mul_cancel_left]
    rw [← mul_assoc, eq]
    group
  exact ⟨fun p q => Subtype.ext ((fixed p).symm.trans (fixed q))⟩

lemma many_flags : ¬ Subsingleton (SpringerFiber 2 1) := by
  let y : G := GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, 1] (by simp [det_fin_two])
  have all (x : G) : (x : G ⧸ upperB 2) ∈ SpringerFiber 2 1 := by
    intro w _
    simp
  intro h
  have eq : ((1 : G) : G ⧸ upperB 2) = (y : G ⧸ upperB 2) :=
    congrArg Subtype.val (h.elim (⟨_, all 1⟩ : SpringerFiber 2 1) ⟨_, all y⟩)
  rw [QuotientGroup.eq, inv_one, one_mul] at eq
  have h10 : (y : M) 1 0 = 0 := eq (by decide : id (0 : Fin 2) < id 1)
  simp [y] at h10

lemma conj_jordan {g : G} (hg : IsUnipotent g) (hn : g ≠ 1) :
    IsConj jordan g ∧ Subsingleton (SpringerFiber 2 g) := by
  obtain ⟨x, e⟩ := normal_form hg hn
  exact ⟨isConj_iff.mpr ⟨x, mul_inv_eq_iff_eq_mul.mpr e.symm⟩, one_flag e⟩

end OMA

theorem OMA.solution : OMA.R_mo_328145_R1.H2 := by
  intro g h hg hh _ e
  obtain ⟨e⟩ := e
  by_cases h1 : h = 1
  · subst h
    by_cases g1 : g = 1
    · subst g
      exact IsConj.refl _
    have := (OMA.conj_jordan hg g1).2
    exact False.elim (OMA.many_flags e.injective.subsingleton)
  by_cases g1 : g = 1
  · subst g
    have := (OMA.conj_jordan hh h1).2
    exact False.elim (OMA.many_flags e.symm.injective.subsingleton)
  exact (OMA.conj_jordan hh h1).1.symm.trans (OMA.conj_jordan hg g1).1

import OMAReductions.R_mo_21125_R1_H1_R1

-- Step mo-21125.R1.H1.R1.H2: hypothesis H2 of reduction mo-21125.R1.H1.R1
-- Credit: @qadmium
-- H2 := ∀ (p : ℕ) [Fact p.Prime] (χ : DirichletCharacter ℂ p), Odd p → χ.Odd →   χ.IsPrimitive → (∑ a ∈ range (p/2+1), χ (a:ZMod p)) ≠ 0

open Complex
open scoped Topology BigOperators
open Filter Set

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b704163d1dd9f1cdb8830c05fa14021a6f52f9ef/proofs/mo-202158.lean#L10-L38 (via LTS Wiki)
private lemma rpow_pair_bound {a s : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hs : s ∈ Icc (1 : ℝ) 2) (n : ℕ) (hn : n ≠ 0) :
    ‖((n : ℝ) + a) ^ (-s) - ((n : ℝ) + 1 - a) ^ (-s)‖ ≤ 2 * (n : ℝ) ^ (-2 : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  let f : ℝ → ℝ := fun x => x ^ (-s)
  let f' : ℝ → ℝ := fun x => (-s) * x ^ ((-s) - 1)
  have hd (x : ℝ) (hx : x ∈ Icc (n : ℝ) (n + 1)) : HasDerivAt f (f' x) x := by
    simpa [f, f', mul_comm] using Real.hasDerivAt_rpow_const (p := -s) (Or.inl (by linarith [hx.1] : x ≠ 0))
  have hb (x : ℝ) (hx : x ∈ Icc (n : ℝ) (n + 1)) :
      ‖f' x‖ ≤ 2 * (n : ℝ) ^ (-2 : ℝ) := by
    dsimp [f']
    rw [abs_mul, abs_neg, abs_of_nonneg (by linarith [hs.1]),
      abs_of_nonneg (Real.rpow_nonneg (by linarith [hx.1]) _)]
    apply mul_le_mul hs.2 _ (Real.rpow_nonneg (by linarith [hx.1]) _) (by norm_num)
    calc
      x ^ (-s - 1) ≤ x ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (hn'.trans hx.1) (by linarith [hs.1])
      _ ≤ (n : ℝ) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hx.1 (by norm_num)
  have hx : (n : ℝ) + a ∈ Icc (n : ℝ) (n + 1) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hy : (n : ℝ) + 1 - a ∈ Icc (n : ℝ) (n + 1) := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hb' (x : ℝ) (hx : x ∈ Icc (n : ℝ) (n + 1)) :
      ‖deriv f x‖ ≤ 2 * (n : ℝ) ^ (-2 : ℝ) := by
    rw [(hd x hx).deriv]
    exact hb x hx
  refine ((convex_Icc ..).norm_image_sub_le_of_norm_deriv_le (fun x hx => (hd x hx).differentiableAt)
    hb' hy hx).trans ?_
  apply mul_le_of_le_one_right (by positivity)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [ha.1, ha.2]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b704163d1dd9f1cdb8830c05fa14021a6f52f9ef/proofs/mo-202158.lean#L40-L130 (via LTS Wiki)
private lemma hurwitz_odd_one {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) 1 =
      (Real.pi : ℂ) * Complex.cot (Real.pi * (a : ℂ)) / 2 := by
  have hpos (n : ℕ) : 0 < (n : ℝ) + a := by have := ha.1; positivity
  have hpos' (n : ℕ) : 0 < (n : ℝ) + 1 - a := by linarith [ha.2, Nat.cast_nonneg (α := ℝ) n]
  let F (s : ℝ) (n : ℕ) : ℂ :=
    (((n : ℝ) + a) ^ (-s) - ((n : ℝ) + 1 - a) ^ (-s) : ℝ)
  have hF (s : ℝ) (n : ℕ) :
      F s n = 1 / ((n : ℂ) + (a : ℂ)) ^ (s : ℂ) -
        1 / ((n : ℂ) + 1 - (a : ℂ)) ^ (s : ℂ) := by
    simp only [F, Complex.ofReal_sub, Complex.ofReal_cpow (hpos _).le,
      Complex.ofReal_cpow (hpos' _).le, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one, Complex.ofReal_neg, Complex.cpow_neg, one_div]
  have hc (n : ℕ) : ContinuousAt (fun s => F s n) 1 := by
    apply Complex.continuous_ofReal.continuousAt.comp
    exact ((Real.continuous_const_rpow (hpos _).ne').comp continuous_neg).continuousAt.sub
      ((Real.continuous_const_rpow (hpos' _).ne').comp continuous_neg).continuousAt
  let l := 𝓝[>] (1 : ℝ)
  have hs : ∀ᶠ s in l, s ∈ Ioc (1 : ℝ) 2 := Ioc_mem_nhdsGT (by norm_num)
  let bound (n : ℕ) : ℝ := if n = 0 then ‖F 1 0‖ + 1 else 2 * (n : ℝ) ^ (-2 : ℝ)
  have hsum : Summable bound := by
    apply (summable_nat_add_iff 1).mp
    simpa [bound] using
      (summable_nat_add_iff 1).mpr (((Real.summable_nat_rpow).mpr (by norm_num : (-2 : ℝ) < -1)).mul_left 2)
  have hb0 : ∀ᶠ s in l, ‖F s 0‖ < ‖F 1 0‖ + 1 :=
    ((hc 0).norm.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by linarith))
  have hb' (s : ℝ) (hs : s ∈ Icc (1 : ℝ) 2) (n : ℕ) (hn : n ≠ 0) :
      ‖F s n‖ ≤ bound n := by
    rw [show ‖F s n‖ = _ from Complex.norm_real _]
    simpa only [bound, if_neg hn] using rpow_pair_bound ha hs n hn
  have hlim : Tendsto (fun s => ∑' n, F s n) l (𝓝 (∑' n, F 1 n)) := by
    apply tendsto_tsum_of_dominated_convergence hsum (fun n => (hc n).tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [hs, hb0] with s hs h0 n
    by_cases hn : n = 0
    · simpa [bound, hn] using h0.le
    · exact hb' s ⟨hs.1.le, hs.2⟩ n hn
  have hlim' : Tendsto (fun s : ℝ => 2 * HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) (s : ℂ))
      l (𝓝 (2 * HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) 1)) := by
    have hh := (HurwitzZeta.differentiable_hurwitzZetaOdd (a : UnitAddCircle) 1).continuousAt
    exact tendsto_const_nhds.mul <| hh.tendsto.comp <|
      Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have heq : (fun s => ∑' n, F s n) =ᶠ[l]
      (fun s : ℝ => 2 * HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) (s : ℂ)) := by
    filter_upwards [hs] with s hs
    have hh := HurwitzZeta.hasSum_nat_hurwitzZetaOdd_of_mem_Icc ⟨ha.1.le, ha.2.le⟩
      (s := (s : ℂ)) (by simpa using hs.1)
    simpa only [hF, mul_div_cancel₀ _ (two_ne_zero : (2 : ℂ) ≠ 0)] using
      (hh.mul_left (2 : ℂ)).tsum_eq
  have htotal := tendsto_nhds_unique (hlim.congr' heq) hlim'
  have hz : (a : ℂ) ∈ integerComplement := by
    intro h
    obtain ⟨k, hk⟩ := h
    have hka : (k : ℝ) = a := by exact_mod_cast hk
    have hk1 : (0 : ℤ) < k := by exact_mod_cast (hka ▸ ha.1)
    have hk2 : k < (1 : ℤ) := by exact_mod_cast (hka ▸ ha.2)
    omega
  have hsplit : (∑' n : ℕ, F 1 n) =
      1 / (a : ℂ) + ∑' n : ℕ, (1 / ((a : ℂ) - (n + 1)) + 1 / ((a : ℂ) + (n + 1))) := by
    have hp : Summable fun n : ℕ => 1 / ((a : ℂ) - (n + 1)) + 1 / ((a : ℂ) + (n + 1)) := by
      simpa only [cotTerm, one_div] using summable_cotTerm hz
    let g (n : ℕ) : ℂ := 1 / ((a : ℂ) + n)
    have hg : Tendsto g atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ => a + (n : ℝ)) atTop atTop :=
        tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop
      have hh := Complex.continuous_ofReal.continuousAt.tendsto.comp ht.inv_tendsto_atTop
      simpa [g, Function.comp_def, one_div] using hh
    have hF' (n : ℕ) : F 1 n =
        (1 / ((a : ℂ) - (n + 1)) + 1 / ((a : ℂ) + (n + 1))) + (g n - g (n + 1)) := by
      rw [hF, Complex.ofReal_one, Complex.cpow_one, Complex.cpow_one]
      have he : ((a : ℂ) - (n + 1)) = -((n : ℂ) + 1 - (a : ℂ)) := by ring
      simp only [g, Nat.cast_add, Nat.cast_one, he, div_neg]
      abel_nf
    have hFsum : Summable (F 1) := hsum.of_norm_bounded (by
      intro n
      by_cases hn : n = 0
      · subst n
        simp [bound]
      · exact hb' 1 (by norm_num) n hn)
    apply HasSum.tsum_eq
    apply (hFsum.hasSum_iff_tendsto_nat).mpr
    have hh := hp.hasSum.tendsto_sum_nat.add ((tendsto_const_nhds (x := g 0)).sub hg)
    convert hh using 1
    · ext n
      simp only [hF', Finset.sum_add_distrib]
      congr 1
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    · simp [g, add_comm]
  rw [hsplit, ← cot_series_rep' hz] at htotal
  linear_combination - htotal / 2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b704163d1dd9f1cdb8830c05fa14021a6f52f9ef/proofs/mo-202158.lean#L133-L133 (via LTS Wiki)
private noncomputable def cotRatio (z : ℂ) : ℂ := (z + 1) / (Complex.I * (1 - z))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b704163d1dd9f1cdb8830c05fa14021a6f52f9ef/proofs/mo-202158.lean#L135-L153 (via LTS Wiki)
private lemma sum_units_eq {N : ℕ} [NeZero N] (f : ZMod N → ℂ)
    (hf : ∀ x, ¬ IsUnit x → f x = 0) : ∑ u : (ZMod N)ˣ, f u = ∑ x, f x := by
  classical
  calc
    _ = ∑ x ∈ (Finset.univ.filter IsUnit : Finset (ZMod N)), f x := by
      apply Finset.sum_bij (fun (u : (ZMod N)ˣ) _ => (u : ZMod N))
      · intro u _
        simp [u.isUnit]
      · intro u _ v _ hv
        exact Units.ext hv
      · intro x hx
        have hu := (Finset.mem_filter.mp hx).2
        exact ⟨hu.unit, Finset.mem_univ _, hu.unit_spec⟩
      · intros
        rfl
    _ = _ := by
      apply Finset.sum_filter_of_ne
      intro x _ hx
      exact not_not.mp (not_imp_not.mpr (hf x) hx)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b704163d1dd9f1cdb8830c05fa14021a6f52f9ef/proofs/mo-202158.lean#L156-L192 (via LTS Wiki)
private lemma odd_ratio_sum_std_ne_zero {N : ℕ} [NeZero N] (hN : 1 < N)
    (ψ : DirichletCharacter ℂ N) (hψ : ψ.Odd) :
    (∑ u : (ZMod N)ˣ, ψ u * cotRatio (ZMod.stdAddChar (u : ZMod N))) ≠ 0 := by
  classical
  have hn : ψ ≠ 1 := by
    intro he
    have h : ψ (-1) = -1 := hψ
    rw [he, MulChar.one_apply (isUnit_one.neg : IsUnit (-1 : ZMod N))] at h
    norm_num at h
  have hnonzero := ψ.LFunction_apply_one_ne_zero hn
  rw [DirichletCharacter.LFunction, ZMod.LFunction_def_odd hψ.to_fun] at hnonzero
  rw [sum_units_eq (fun x => ψ x * cotRatio (ZMod.stdAddChar x))
    (fun x hx => by rw [MulChar.map_nonunit _ hx, zero_mul])]
  intro h
  apply hnonzero
  have hs :
      (∑ j : ZMod N, ψ j * HurwitzZeta.hurwitzZetaOdd (ZMod.toAddCircle j) 1) =
        ((Real.pi : ℂ) / 2) * ∑ j : ZMod N, ψ j * cotRatio (ZMod.stdAddChar j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hu : IsUnit j
    · have hj : j ≠ 0 := by
        have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
        exact hu.ne_zero
      have hval : 0 < j.val := Nat.pos_of_ne_zero (by simpa [ZMod.val_eq_zero] using hj)
      have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hx : (j.val : ℝ) / N ∈ Ioo (0 : ℝ) 1 :=
        ⟨div_pos (by exact_mod_cast hval) hN',
        (div_lt_one hN').mpr (by exact_mod_cast ZMod.val_lt j)⟩
      rw [ZMod.toAddCircle_apply, hurwitz_odd_one hx, Complex.cot_pi_eq_exp_ratio,
        ZMod.stdAddChar_apply, ZMod.toCircle_apply]
      push_cast
      unfold cotRatio
      ring_nf
    · rw [MulChar.map_nonunit _ hu, zero_mul, zero_mul, mul_zero]
  simp [hs, h]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b704163d1dd9f1cdb8830c05fa14021a6f52f9ef/reductions/ERH.extended_riemann_hypothesis.R2.H2.R2.H1.R1.H3.R1.lean#L39-L42 (via LTS Wiki)
private lemma primitive_inv {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : χ⁻¹.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def] at hχ ⊢
  rw [DirichletCharacter.conductor_inv, hχ]

open Finset

private lemma folding {p : ℕ} (h : Odd p) {z : ℂ} (hz : z ^ p = 1)
    (h1 : z ≠ 1) (h2 : z ^ 2 ≠ 1) :
    cotRatio z - 2 * cotRatio (z ^ 2) =
      I * (2 * (∑ a ∈ range (p / 2 + 1), (z ^ 2) ^ a) - 1) := by
  have hm : 2 * (p / 2 + 1) = p + 1 := by
    have := Nat.odd_iff.mp h
    omega
  rw [geom_sum_eq h2, ← pow_mul, hm, pow_succ z p, hz, one_mul]
  have ha : 1 - z ≠ 0 := sub_ne_zero.mpr h1.symm
  have hb : 1 - z ^ 2 ≠ 0 := sub_ne_zero.mpr h2.symm
  have hc : z ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr h2
  unfold cotRatio
  field_simp
  ring_nf
  simp [Complex.I_sq]
  ring

private lemma odd_ne_trivial {p : ℕ} {ψ : DirichletCharacter ℂ p}
    (ho : ψ.Odd) : ψ ≠ 1 := by
  intro h
  have hv : ψ (-1) = -1 := ho
  rw [h, MulChar.one_apply (isUnit_one.neg : IsUnit (-1 : ZMod p))] at hv
  norm_num at hv

private lemma transform_square {p : ℕ} [NeZero p] (ψ : DirichletCharacter ℂ p)
    (hp : ψ.IsPrimitive) (a : ℕ) :
    (∑ u : (ZMod p)ˣ, ψ u * (ZMod.stdAddChar (u : ZMod p) ^ 2) ^ a) =
      ψ⁻¹ 2 * ψ⁻¹ (a : ZMod p) * gaussSum ψ ZMod.stdAddChar := by
  rw [← map_mul, ← gaussSum_mulShift_of_isPrimitive _ hp]
  rw [sum_units_eq (fun x => ψ x * (ZMod.stdAddChar x ^ 2) ^ a)
    (fun x hx => by rw [MulChar.map_nonunit _ hx, zero_mul])]
  unfold gaussSum
  refine sum_congr rfl fun x _ => ?_
  rw [AddChar.mulShift_apply, ← pow_mul, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat]

private lemma folded_sum_zero {p : ℕ} [NeZero p] {ψ : DirichletCharacter ℂ p}
    (hp : ψ.IsPrimitive) (ho : ψ.Odd)
    (hn : (∑ a ∈ range (p / 2 + 1), ψ⁻¹ (a : ZMod p)) = 0) :
    (∑ u : (ZMod p)ˣ, ψ u *
      (2 * (∑ a ∈ range (p / 2 + 1), (ZMod.stdAddChar (u : ZMod p) ^ 2) ^ a) - 1)) = 0 := by
  have ht : ∑ u : (ZMod p)ˣ, ψ u = 0 := by
    rw [sum_units_eq ψ (fun _ hx => MulChar.map_nonunit _ hx)]
    exact MulChar.sum_eq_zero_of_ne_one (odd_ne_trivial ho)
  simp only [mul_sub, mul_one, sum_sub_distrib, ht, sub_zero]
  simp_rw [mul_left_comm (ψ _) 2, ← mul_sum, mul_sum _ _ (ψ _)]
  rw [sum_comm]
  simp_rw [transform_square ψ hp]
  rw [← sum_mul, ← mul_sum, hn, mul_zero, zero_mul, mul_zero]

theorem OMA.solution : OMA.R_mo_21125_R1_H1_R1.H2 := by
  intro p hp χ hodd hχ hpχ hzero
  have hψ : χ⁻¹.Odd := by
    change χ⁻¹ (-1) = -1
    rw [MulChar.inv_apply_eq_inv', show χ (-1) = -1 from hχ]
    norm_num
  have ht := folded_sum_zero (primitive_inv hpχ) hψ (by rwa [inv_inv])
  let e : ZMod p → ℂ := ZMod.stdAddChar
  let S := ∑ u : (ZMod p)ˣ, χ⁻¹ u * cotRatio (e u)
  let T := ∑ u : (ZMod p)ˣ, χ⁻¹ u * cotRatio (e (2 * u))
  have hS : S ≠ 0 := odd_ratio_sum_std_ne_zero hp.out.one_lt _ hψ
  let v := ZMod.unitOfCoprime 2 hodd.coprime_two_left
  have hv : (v : ZMod p) = 2 := by simp [v]
  have hd : S = χ⁻¹ 2 * T := by
    unfold S T
    rw [mul_sum]
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft v) _ _ fun u => ?_
    change _ = χ⁻¹ ((↑(v * u)) : ZMod p) * cotRatio (e (↑(v * u)))
    rw [Units.val_mul, hv, map_mul, mul_assoc]
  have h2 : S - 2 * T = 0 := by
    calc
      _ = I * ∑ u : (ZMod p)ˣ, χ⁻¹ u *
          (2 * (∑ a ∈ range (p / 2 + 1), (ZMod.stdAddChar (u : ZMod p) ^ 2) ^ a) - 1) := by
        unfold S T
        rw [mul_sum, ← sum_sub_distrib, mul_sum]
        refine sum_congr rfl fun u _ => ?_
        have hn (b : (ZMod p)ˣ) : e b ≠ 1 := by
          exact fun hab => b.ne_zero (ZMod.injective_stdAddChar
            (hab.trans (AddChar.map_zero_eq_one ZMod.stdAddChar).symm))
        have sqe : e (2 * (u : ZMod p)) = e u ^ 2 := by
          simpa only [e, nsmul_eq_mul, Nat.cast_ofNat] using
            AddChar.map_nsmul_eq_pow ZMod.stdAddChar 2 (u : ZMod p)
        have hne : e u ^ 2 ≠ 1 := by
          have h := hn (v * u)
          rwa [Units.val_mul, hv, sqe] at h
        have hz : e u ^ p = 1 := by
          unfold e
          rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
            AddChar.map_zero_eq_one]
        rw [sqe, mul_left_comm 2 (χ⁻¹ u), ← mul_sub, folding hodd hz (hn u) hne, mul_left_comm]
      _ = 0 := by rw [ht, mul_zero]
  have hc : χ⁻¹ 2 ≠ 2 := by
    intro h
    have hle := DirichletCharacter.norm_le_one χ⁻¹ 2
    rw [h] at hle
    norm_num at hle
  have hT : T ≠ 0 := by
    intro h
    apply hS
    rw [hd, h, mul_zero]
  apply mul_ne_zero (sub_ne_zero.mpr hc) hT
  rwa [sub_mul, ← hd]

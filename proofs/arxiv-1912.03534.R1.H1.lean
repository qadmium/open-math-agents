import OMAReductions.R_arxiv_1912_03534_R1

-- Step arxiv-1912.03534.R1.H1: hypothesis H1 of reduction arxiv-1912.03534.R1
-- Credit: @qadmium
-- H1 := ∀ (N : ℕ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin N)))),     Summable (fun n : Fin N → ℤ => ‖mFourierCoeff f n‖) →     ∃ g : UnitAddTorus (Fin N) → ℂ,       Continuous g ∧ g =ᵐ[(volume : Measure (UnitAddTorus (Fin N)))] f ∧         TendstoUniformly (sphericalPartialSum N f) g atTop

open Filter MeasureTheory Topology UnitAddTorus
open OMA.S_arxiv_1912_03534

lemma OMA.spherical_exhaust (N : ℕ) :
    Tendsto (sphericalFrequencies N) atTop atTop := by
  refine tendsto_atTop.2 fun s => ?_
  change ∀ᶠ r : ℝ in atTop, ∀ n ∈ s, n ∈ sphericalFrequencies N r
  refine (s.eventually_all).2 fun n _ => ?_
  have box : ∀ᶠ r : ℝ in atTop, ∀ i, n i ∈ Finset.Icc (-⌈r⌉) ⌈r⌉ := by
    refine eventually_all.2 fun i => ?_
    filter_upwards [eventually_ge_atTop (n i : ℝ), eventually_ge_atTop (-(n i : ℝ))]
      with r hi hneg
    refine Finset.mem_Icc.2 ⟨neg_le.mp ?_, ?_⟩
    · exact_mod_cast hneg.trans (Int.le_ceil r)
    · exact_mod_cast hi.trans (Int.le_ceil r)
  have sq : Tendsto (fun r : ℝ => r ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [box, sq.eventually_ge_atTop (∑ i, (n i : ℝ) ^ 2)] with r hb hr
  exact Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 hb, hr⟩

theorem OMA.solution : OMA.R_arxiv_1912_03534_R1.H1 := by
  intro N
  have hvol : (volume : Measure (UnitAddTorus (Fin N))) =
      Measure.pi (fun _ : Fin N => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
    change Measure.pi (fun _ : Fin N => (volume : Measure UnitAddCircle)) = _
    simp only [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  rw [hvol]
  let : MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle
  let : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
  intro f h
  let F := fun n : Fin N → ℤ => mFourierCoeff f n • mFourier n
  have hs : Summable F := by
    apply Summable.of_norm
    simpa only [F, norm_smul, mFourier_norm, mul_one] using h
  let g := ∑' n, F n
  refine ⟨g, g.continuous, ?_, ?_⟩
  · let L := ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin N))) ℂ
    have hL : HasSum (fun n => mFourierCoeff f n • mFourierLp 2 n) (L g) := by
      simpa only [Function.comp_def, F, map_smul] using L.hasSum hs.hasSum
    have heq : L g = f := hL.unique (hasSum_mFourier_series_L2 f)
    rw [← heq]
    exact (ContinuousMap.coeFn_toLp volume g).symm
  · have hsum : Tendsto (fun s : Finset (Fin N → ℤ) => ∑ n ∈ s, F n) atTop (𝓝 g) :=
      hs.hasSum
    have hu := ContinuousMap.tendsto_iff_tendstoUniformly.mp
      (hsum.comp (OMA.spherical_exhaust N))
    unfold sphericalPartialSum
    simpa only [Function.comp_def, ContinuousMap.sum_apply, F, ContinuousMap.smul_apply,
      smul_eq_mul] using hu

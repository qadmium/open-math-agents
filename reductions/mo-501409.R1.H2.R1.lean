import OMAReductions.R_mo_501409_R1

-- Reduction mo-501409.R1.H2.R1 of step mo-501409.R1.H2
-- Credit: @qadmium

namespace OMA.R_mo_501409_R1_H2_R1

open OMA.S_mo_501409 (S)

lemma fast_prime (p : ℕ) (hp : p < 5600) :
    (if p ≤ 74 then decide p.Prime else decide (p.gcd (Nat.factorial 74) = 1)) = true ↔ p.Prime := by
  split
  · exact decide_eq_true_iff
  · rename_i h
    rw [decide_eq_true_iff]
    constructor
    · intro hc
      by_contra hn
      have hq := Nat.minFac_prime (show p ≠ 1 by omega)
      have hs := Nat.minFac_sq_le_self (show 0 < p by omega) hn
      have hb : p.minFac ≤ 74 := by nlinarith
      apply hq.not_dvd_one
      rw [← hc]
      exact Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial hq.pos hb)
    · intro hq
      exact hq.coprime_iff_not_dvd.mpr (fun d => h (hq.dvd_factorial.mp d))

lemma prefixes (t : ℕ) (ht : t ≤ 5600) :
    let z := (List.range t).foldl (fun w : ℕ × List ℕ => fun p =>
      if (if p ≤ 74 then decide p.Prime else decide (p.gcd (Nat.factorial 74) = 1)) then (w.1 + p, (w.1 + p) :: w.2) else w) (0, [])
    z.1 = S (Nat.count Nat.Prime t) ∧
      ∀ s ∈ z.2, ∃ i : ℕ, 1 ≤ i ∧ s = S i := by
  induction t with
  | zero => simp [S]
  | succ t ih =>
    specialize ih (by omega)
    dsimp only at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.count_succ]
    have test := fast_prime t (by omega)
    by_cases h : t.Prime
    · rw [if_pos (test.mpr h), if_pos h]
      have hS : S (Nat.count Nat.Prime t + 1) = S (Nat.count Nat.Prime t) + t := by
        rw [S, Finset.sum_range_succ, Nat.nth_count h, S]
      constructor
      · exact (congrArg (· + t) ih.1).trans hS.symm
      · intro s hs
        rcases List.mem_cons.mp hs with h' | h'
        · exact ⟨_, Nat.succ_pos _, h'.trans ((congrArg (· + t) ih.1).trans hS.symm)⟩
        · exact ih.2 s h'
    · rw [if_neg (mt test.mp h), if_neg h]
      exact ih

lemma one_shift (s : List ℕ) (f : ℕ → ℕ) (r n : ℕ)
    (h : (s.foldl (fun v i => v ||| (r <<< f i)) (0 : ℕ)).testBit n = true) :
    ∃ m i : ℕ, i ∈ s ∧ r.testBit m = true ∧ n = m + f i := by
  suffices ∀ b : ℕ, (s.foldl (fun v i => v ||| (r <<< f i)) b).testBit n = true →
      b.testBit n = true ∨ ∃ m i : ℕ, i ∈ s ∧ r.testBit m = true ∧ n = m + f i by
    exact (this 0 h).resolve_left (by simp)
  clear h
  induction s with
  | nil => exact fun b h => .inl h
  | cons i s ih =>
    intro b h
    rcases ih _ (show (s.foldl _ (b ||| (r <<< f i))).testBit n = true from h) with h' | h'
    · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
        decide_eq_true_eq] at h'
      rcases h' with h' | ⟨hi,hr⟩
      · exact .inl h'
      · exact .inr ⟨n-f i, i, by simp, hr, by omega⟩
    · obtain ⟨m,j,hj,hb,he⟩ := h'
      exact .inr ⟨m, j, List.mem_cons_of_mem i hj, hb, he⟩

lemma cert_prefix (t M : ℕ) (ht : t ≤ 5600) (hp :
    let s := ((List.range t).foldl (fun w : ℕ × List ℕ => fun p =>
      if (if p ≤ 74 then decide p.Prime else decide (p.gcd (Nat.factorial 74) = 1)) then (w.1 + p, (w.1 + p) :: w.2) else w) (0, [])).2
    let X := s.foldl (fun r i => r ||| (1 <<< i)) (0 : ℕ)
    let Y := s.foldl (fun r i => r ||| (X <<< i)) (0 : ℕ)
    let Z := s.foldl (fun r i => r ||| (Y <<< (2*i))) (0 : ℕ)
    (Z ||| (2^5340-1)) % 2^M = 2^M-1)
    {n : ℕ} (hn : 5340 ≤ n) (hM : n < M) :
    ∃ i j k : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ 1 ≤ k ∧ n = S i + S j + 2 * S k := by
  have h := congrArg (fun r : ℕ => r.testBit n) hp
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_two_pow_sub_one, hM,
    Nat.not_lt.mpr hn, decide_false, Bool.or_false, decide_true, Bool.true_and] at h
  obtain ⟨a,u,hu,ha,he⟩ := one_shift _ (fun i => 2*i) _ _ h
  obtain ⟨b,v,hv,hb,he'⟩ := one_shift _ (fun i => i) _ _ ha
  obtain ⟨c,w,hw,hc,he''⟩ := one_shift _ (fun i => i) _ _ hb
  change (2^0 : ℕ).testBit c = true at hc
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hc
  obtain ⟨i,hi,ei⟩ := (prefixes t ht).2 w hw
  obtain ⟨j,hj,ej⟩ := (prefixes t ht).2 v hv
  obtain ⟨k,hk,ek⟩ := (prefixes t ht).2 u hu
  exact ⟨i,j,k,hi,hj,hk,by omega⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
lemma finite_interval {n : ℕ} (hl : 5340 ≤ n) (hu : n < 5000000) :
    ∃ i j k : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ 1 ≤ k ∧ n = S i + S j + 2 * S k :=
  cert_prefix 5600 5000000 (by decide) (by decide +kernel) hl hu

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/07f4408a21be50645065814848ac86cd5e6a5f21/proofs/mo-485166.lean#L4270-L4276 (via LTS Wiki)
theorem sum_stdAddChar_mul {m : ℕ} [NeZero m] (r : ZMod m) :
    ∑ a : ZMod m, ZMod.stdAddChar (r * a) = if r = 0 then (m : ℂ) else 0 := by
  by_cases hr : r = 0
  · subst r
    simp [ZMod.card, nsmul_eq_mul]
  · rw [if_neg hr]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m hr)

lemma short_mode (n u : ℕ) (hu : u ≤ 3*n) (r : ZMod (32*(n+1)))
    (hr : min r.val (32*(n+1)-r.val) ≤ 2) :
    1 / 2 ≤ (ZMod.stdAddChar (((u:ZMod (32*(n+1))) - (n : ZMod (32*(n+1)))) * r)).re := by
  have aux : ∃ t : ℤ, -2 ≤ t ∧ t ≤ 2 ∧ (t : ZMod (32*(n+1))) = r := by
    by_cases h : r.val ≤ 2
    · exact ⟨r.val, by omega, by omega, by simp⟩
    · refine ⟨(r.val : ℤ) - ↑(32*(n+1) : ℕ), by omega, ?_, ?_⟩
      · have := r.val_lt
        omega
      · rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val,ZMod.natCast_self,sub_zero]
  obtain ⟨t,hl,hh,te⟩ := aux
  let d : ℤ := (↑u - ↑n) * t
  have bd : |d| ≤ 4 * (n : ℤ) := by
    unfold d
    rw [abs_mul]
    have h1 : |(u:ℤ) - n| ≤ 2 * (n:ℤ) := by rw [abs_le]; omega
    have h2 : |t| ≤ 2 := abs_le.mpr ⟨hl, hh⟩
    nlinarith [mul_le_mul h1 h2 (abs_nonneg _) (by positivity)]
  have eq : (d : ZMod (32*(n+1))) = ((u:ZMod (32*(n+1))) - (n : ZMod (32*(n+1)))) * r := by
    unfold d
    push_cast
    rw [te]
  rw [← eq, ZMod.stdAddChar_coe]
  have pos : (0 : ℝ) < ↑(32 * (n+1) : ℕ) := by positivity
  let y : ℝ := 2 * Real.pi * (d:ℝ) / ↑(32*(n+1) : ℕ)
  have idy : (2:ℂ)*Real.pi*Complex.I*d/↑(32*(n+1) : ℕ) = (y:ℂ)*Complex.I := by
    unfold y
    push_cast
    ring
  rw [idy, Complex.exp_ofReal_mul_I_re]
  rw [← Real.cos_pi_div_three, ← Real.cos_abs y]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
  rw [abs_le]
  have b : |(d:ℝ)| ≤ 4 * (n:ℝ) := by exact_mod_cast bd
  obtain ⟨l,h⟩ := abs_le.mp b
  unfold y
  constructor
  · apply (le_div_iff₀ pos).mpr
    push_cast
    nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left l Real.pi_pos.le]
  · apply (div_le_iff₀ pos).mpr
    push_cast
    nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left h Real.pi_pos.le]

lemma expand {q : ℕ} [NeZero q] (n : ℕ) (A B : Finset ℕ) (r : ZMod q) :
    ((∑ a ∈ A, ZMod.stdAddChar ((a : ZMod _)*r))^2 *
      (∑ b ∈ B, ZMod.stdAddChar ((2*(b:ZMod q))*r)) *
      ZMod.stdAddChar (-(n:ZMod q)*r)).re =
    ∑ a ∈ A, ∑ c ∈ A, ∑ b ∈ B,
      (ZMod.stdAddChar (((↑(a+c+2*b : ℕ):ZMod q) - (n:ZMod q))*r)).re := by
  rw [pow_two, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [Finset.mul_sum A, Finset.sum_mul, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl ?_
  intro c _
  rw [Finset.mul_sum,Finset.sum_mul,Complex.re_sum]
  refine Finset.sum_congr rfl ?_
  intro b _
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  push_cast
  ring_nf

lemma band_test (n : ℕ) (A B : Finset ℕ)
    (hA : ∀ a ∈ A, a ≤ n) (hB : ∀ b ∈ B, 2*b ≤ n)
    (f : ZMod (32*(n+1)) → ℝ)
    (hf : ∀ r, f r = ((∑ a ∈ A, ZMod.stdAddChar ((a : ZMod _)*r))^2 *
      (∑ b ∈ B, ZMod.stdAddChar ((2*(b:ZMod (32*(n+1))))*r)) *
      ZMod.stdAddChar (-(n:ZMod (32*(n+1)))*r)).re)
    (d : ZMod (32*(n+1)) → ℕ)
    (hd : ∀ r, d r = min r.val (32*(n+1)-r.val))
    (h₁ : 18 * (A.card : ℝ)^2 * B.card ≤ ∑ r with 2 < d r ∧ d r < 128, f r)
    (h₂ : -(20 * (A.card : ℝ)^2 * B.card) < ∑ r with 128 ≤ d r, f r) :
    ∃ a ∈ A, ∃ c ∈ A, ∃ b ∈ B, n = a + c + 2*b := by
  have hcore : 5/2 * (A.card : ℝ)^2 * B.card ≤ ∑ r with d r ≤ 2, f r := by
    let C := Finset.univ.filter (fun r => d r ≤ 2)
    have hc : 5 ≤ C.card := by
      let g (i : ℕ) := if i ≤ 2 then i else 32*(n+1)+2-i
      have hg (i : ℕ) (hi : i < 5) : g i < 32*(n+1) := by unfold g; split <;> omega
      let e (i : ℕ) := (↑(g i) : ZMod (32*(n+1)))
      have he (i : ℕ) (hi : i ∈ Finset.range 5) : (e i).val = g i :=
        ZMod.val_natCast_of_lt (hg i (Finset.mem_range.mp hi))
      have hsub : (Finset.range 5).image e ⊆ C := by
        intro r hr
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hd, he i hi]
        have := Finset.mem_range.mp hi
        unfold g
        split <;> omega
      have inj : Set.InjOn e (Finset.range 5 : Finset ℕ) := by
        intro i hi j hj hij
        have h := congrArg ZMod.val hij
        rw [he _ hi, he _ hj] at h
        have := Finset.mem_range.mp hi
        have := Finset.mem_range.mp hj
        unfold g at h
        split_ifs at h <;> omega
      simpa [Finset.card_image_iff.mpr inj] using Finset.card_le_card hsub
    calc
      _ ≤ ∑ _r ∈ C, ∑ _a ∈ A, ∑ _c ∈ A, ∑ _b ∈ B, (1/2 : ℝ) := by
        have hc' : (5:ℝ) ≤ C.card := by exact_mod_cast hc
        simp only [Finset.sum_const, nsmul_eq_mul]
        nlinarith [mul_le_mul_of_nonneg_right hc'
          (show 0 ≤ (A.card:ℝ)^2 * B.card by positivity)]
      _ ≤ _ := by
        refine Finset.sum_le_sum ?_
        intro r hr
        rw [hf,expand]
        refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun c hc =>
          Finset.sum_le_sum fun b hb => ?_
        apply short_mode
        · have := hA a ha
          have := hA c hc
          have := hB b hb
          omega
        · rw [← hd]
          exact (Finset.mem_filter.mp hr).2
  have pos : 0 < ∑ r, f r := by
    have part : (∑ r with d r ≤ 2, f r) + (∑ r with 2 < d r ∧ d r < 128, f r)
        + (∑ r with 128 ≤ d r, f r) = ∑ r, f r := by
      simp only [Finset.sum_filter]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro r _
      split_ifs <;> first | omega | simp_all only [zero_add,add_zero]
    rw [← part]
    linarith [show 0 ≤ (A.card : ℝ)^2 * B.card by positivity]
  by_contra! hn
  apply (ne_of_gt pos)
  simp_rw [hf,expand]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero ?_
  intro a ha
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero ?_
  intro c hc
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero ?_
  intro b hb
  have bound : a+c+2*b < 32*(n+1) := by
    have := hA a ha
    have := hA c hc
    have := hB b hb
    omega
  have nz : ((↑(a+c+2*b : ℕ):ZMod (32*(n+1))) - (n:ZMod (32*(n+1)))) ≠ 0 := by
    intro h
    have e := congrArg ZMod.val (sub_eq_zero.mp h)
    rw [ZMod.val_natCast_of_lt bound, ZMod.val_natCast_of_lt (by omega)] at e
    exact hn a ha c hc b hb e.symm
  rw [← Complex.re_sum, sum_stdAddChar_mul, if_neg nz, Complex.zero_re]

def H1 : Prop := ∀ n : ℕ, 5000000 ≤ n →
  let T := (Finset.Icc 1 n).image S
  let A := T.filter (fun a => a ≤ n)
  let B := T.filter (fun b => 2*b ≤ n)
  let d (r : ZMod (32*(n+1))) := min r.val (32*(n+1)-r.val)
  let f (r : ZMod (32*(n+1))) :=
    ((∑ a ∈ A, ZMod.stdAddChar ((a:ZMod (32*(n+1)))*r))^2 *
      (∑ b ∈ B, ZMod.stdAddChar ((2*(b:ZMod (32*(n+1))))*r)) *
      ZMod.stdAddChar (-(n:ZMod (32*(n+1)))*r)).re
  18 * (A.card : ℝ)^2 * B.card ≤ ∑ r with 2 < d r ∧ d r < 128, f r

def H2 : Prop := ∀ n : ℕ, 5000000 ≤ n →
  let T := (Finset.Icc 1 n).image S
  let A := T.filter (fun a => a ≤ n)
  let B := T.filter (fun b => 2*b ≤ n)
  let d (r : ZMod (32*(n+1))) := min r.val (32*(n+1)-r.val)
  let f (r : ZMod (32*(n+1))) :=
    ((∑ a ∈ A, ZMod.stdAddChar ((a:ZMod (32*(n+1)))*r))^2 *
      (∑ b ∈ B, ZMod.stdAddChar ((2*(b:ZMod (32*(n+1))))*r)) *
      ZMod.stdAddChar (-(n:ZMod (32*(n+1)))*r)).re;
  -(20 * (A.card : ℝ)^2 * B.card) < ∑ r with 128 ≤ d r, f r

theorem main : H1 → H2 → OMA.R_mo_501409_R1.H2 := by
  intro h₁ h₂ n hn
  by_cases h : 5000000 ≤ n
  swap
  · exact finite_interval (by omega) (by omega)
  let T := (Finset.Icc 1 n).image S
  let A := T.filter (fun a => a ≤ n)
  let B := T.filter (fun b => 2*b ≤ n)
  let d (r : ZMod (32*(n+1))) := min r.val (32*(n+1)-r.val)
  let f (r : ZMod (32*(n+1))) :=
    ((∑ a ∈ A, ZMod.stdAddChar ((a:ZMod (32*(n+1)))*r))^2 *
      (∑ b ∈ B, ZMod.stdAddChar ((2*(b:ZMod (32*(n+1))))*r)) *
      ZMod.stdAddChar (-(n:ZMod (32*(n+1)))*r)).re
  have hA : ∀ a ∈ A, a ≤ n := fun _ h => (Finset.mem_filter.mp h).2
  have hB : ∀ b ∈ B, 2*b ≤ n := fun _ h => (Finset.mem_filter.mp h).2
  obtain ⟨a,ha,c,hc,b,hb,he⟩ :=
    band_test n A B hA hB f (fun _ => rfl) d (fun _ => rfl) (h₁ n h) (h₂ n h)
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha).1
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc).1
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb).1
  exact ⟨i,j,k,(Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hj).1,(Finset.mem_Icc.mp hk).1,he⟩

end OMA.R_mo_501409_R1_H2_R1

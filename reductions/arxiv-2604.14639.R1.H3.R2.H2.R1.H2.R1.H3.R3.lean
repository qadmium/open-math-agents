import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1

-- Reduction arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.H3.R3 of step arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.H3
-- Credit: @qadmium

namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/11fe42f5a2b607df0ea80a2f7073d032c5ee51a7/reductions/oeis-a242169.R1.H2.R1.lean#L24-L109 (via LTS Wiki)
theorem recurrence (j : ℕ) : (j+2)^2 * (∑ i ∈ Finset.range ((j+2) + 1), ((j+2).choose i) ^ 3) =
    (7*j^2+21*j+16)*(∑ i ∈ Finset.range ((j+1) + 1), ((j+1).choose i) ^ 3) + 8*(j+1)^2*(∑ i ∈ Finset.range ((j) + 1), ((j).choose i) ^ 3) := by
  let franel (n : ℕ) := ∑ i ∈ Finset.range (n + 1), (n.choose i)^3
  change (j+2)^2 * franel (j+2) = (7*j^2+21*j+16)*franel (j+1) + 8*(j+1)^2*franel j
  let Pc (n k : ℚ) : ℚ :=
    k ^ 3 * (72 + 272 * n + 402 * n ^ 2 + 290 * n ^ 3 + 102 * n ^ 4 + 14 * n ^ 5) -
    k ^ 4 * (78 + 249 * n + 291 * n ^ 2 + 147 * n ^ 3 + 27 * n ^ 4) +
    k ^ 5 * (30 + 78 * n + 66 * n ^ 2 + 18 * n ^ 3) -
    k ^ 6 * (4 + 8 * n + 4 * n ^ 2)

  let H (n k : ℕ) : ℚ := Pc n k * ((n + 2).choose k : ℚ) ^ 3 / (((n : ℚ) + 1) * ((n : ℚ) + 2)) ^ 3

  have c1 (n k : ℕ) (hk : k ≤ n + 2) :
      ((n + 1).choose k : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) / ((n : ℚ) + 2) := by
    have h := Nat.choose_mul_succ_eq (n + 1) k
    have h' : ((n + 1).choose k : ℚ) * ((n : ℚ) + 2) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) := by
      have : ((n + 1 + 1 - k : ℕ) : ℚ) = (n : ℚ) + 2 - k := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← this]; exact_mod_cast h
    have : ((n : ℚ) + 2) ≠ 0 := by positivity
    field_simp; linarith

  have c0 (n k : ℕ) (hk : k ≤ n + 2) :
      (n.choose k : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) * ((n : ℚ) + 1 - k) /
        (((n : ℚ) + 1) * ((n : ℚ) + 2)) := by
    rcases Nat.lt_or_ge (n + 1) k with h | h
    · have hk2 : k = n + 2 := by omega
      subst hk2
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      push_cast; ring
    · have h1 := Nat.choose_mul_succ_eq n k
      have h' : (n.choose k : ℚ) * ((n : ℚ) + 1) = ((n + 1).choose k : ℚ) * ((n : ℚ) + 1 - k) := by
        have : ((n + 1 - k : ℕ) : ℚ) = (n : ℚ) + 1 - k := by
          rw [Nat.cast_sub h]; push_cast; ring
        rw [← this]; exact_mod_cast h1
      rw [c1 n k hk] at h'
      have : ((n : ℚ) + 1) ≠ 0 := by positivity
      have : ((n : ℚ) + 2) ≠ 0 := by positivity
      field_simp at h' ⊢; linear_combination h'

  have cs (n k : ℕ) (hk : k ≤ n + 2) :
      ((n + 2).choose (k + 1) : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) / ((k : ℚ) + 1) := by
    have h := Nat.choose_succ_right_eq (n + 2) k
    have h' : ((n + 2).choose (k + 1) : ℚ) * ((k : ℚ) + 1) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) := by
      have : ((n + 2 - k : ℕ) : ℚ) = (n : ℚ) + 2 - k := by
        rw [Nat.cast_sub hk]; push_cast; ring
      rw [← this]; exact_mod_cast h
    have : ((k : ℚ) + 1) ≠ 0 := by positivity
    field_simp; linarith

  have term (n k : ℕ) (hk : k ≤ n + 2) :
      8 * ((n : ℚ) + 1) ^ 2 * (n.choose k : ℚ) ^ 3 + (7 * (n : ℚ) ^ 2 + 21 * n + 16) * ((n + 1).choose k : ℚ) ^ 3
        - ((n : ℚ) + 2) ^ 2 * ((n + 2).choose k : ℚ) ^ 3 = H n (k + 1) - H n k := by
    unfold H
    rw [cs n k hk, c0 n k hk, c1 n k hk]
    have : ((n : ℚ) + 1) ≠ 0 := by positivity
    have : ((n : ℚ) + 2) ≠ 0 := by positivity
    have : ((k : ℚ) + 1) ≠ 0 := by positivity
    unfold Pc
    push_cast
    field_simp
    ring

  have ext_sum (n e : ℕ) : (franel n : ℚ) = ∑ k ∈ Finset.range (n + 1 + e), ((n.choose k : ℚ)) ^ 3 := by
    induction e with
    | zero => unfold franel; push_cast; rfl
    | succ e ih =>
      rw [← add_assoc, Finset.sum_range_succ, ← ih, Nat.choose_eq_zero_of_lt (by omega)]
      simp

  have frec (n : ℕ) : ((n : ℚ) + 2) ^ 2 * franel (n + 2) =
      (7 * (n : ℚ) ^ 2 + 21 * n + 16) * franel (n + 1) + 8 * ((n : ℚ) + 1) ^ 2 * franel n := by
    have htel := Finset.sum_range_sub (H n) (n + 3)
    have hsum : ∑ k ∈ Finset.range (n + 3), (8 * ((n : ℚ) + 1) ^ 2 * (n.choose k : ℚ) ^ 3
        + (7 * (n : ℚ) ^ 2 + 21 * n + 16) * ((n + 1).choose k : ℚ) ^ 3
        - ((n : ℚ) + 2) ^ 2 * ((n + 2).choose k : ℚ) ^ 3) = H n (n + 3) - H n 0 := by
      rw [← htel]
      exact Finset.sum_congr rfl (fun k hk => term n k (by simp at hk; omega))
    have h0 : H n 0 = 0 := by simp [H, Pc]
    have h3 : H n (n + 3) = 0 := by simp [H]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, h0, h3] at hsum
    rw [ext_sum n 2, ext_sum (n + 1) 1, ext_sum (n + 2) 0]
    rw [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 + 1 = n + 3 by omega,
      show n + 2 + 1 + 0 = n + 3 by omega]
    linarith

  exact_mod_cast frec j

private lemma franel_squeeze (k : ℕ) (hk : 1 ≤ k) :
    8*k*(k+1)*(∑ i ∈ Finset.range ((k) + 1), ((k).choose i) ^ 3) ≤ (k+1)^2*(∑ i ∈ Finset.range ((k+1) + 1), ((k+1).choose i) ^ 3) ∧
    (k+1)^2*(∑ i ∈ Finset.range ((k+1) + 1), ((k+1).choose i) ^ 3) ≤ (8*k*(k+1)+4)*(∑ i ∈ Finset.range ((k) + 1), ((k).choose i) ^ 3) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hrec := recurrence k
    generalize (∑ i ∈ Finset.range ((k) + 1), ((k).choose i) ^ 3) = a at *
    generalize (∑ i ∈ Finset.range ((k+1) + 1), ((k+1).choose i) ^ 3) = b at *
    generalize (∑ i ∈ Finset.range ((k+2) + 1), ((k+2).choose i) ^ 3) = c at *
    rw [hrec]
    constructor
    · have aux : (k^2+3*k)*(8*k*(k+1)+4) ≤ 8*(k+1)^4 := by nlinarith
      have hh : (k^2+3*k)*((k+1)^2*b) ≤ 8*(k+1)^4*a := calc
        _ ≤ (k^2+3*k)*((8*k*(k+1)+4)*a) := Nat.mul_le_mul_left _ ih.2
        _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ aux
      apply Nat.le_of_mul_le_mul_left _ (show 0 < (k+1)^2 by positivity)
      linarith only [hh]
    · have aux : 8*(k+1)^4 ≤ 8*k*(k+1)*(k^2+3*k+4) := by nlinarith
      have hh : 8*(k+1)^4*a ≤ (k^2+3*k+4)*((k+1)^2*b) := calc
        _ ≤ 8*k*(k+1)*(k^2+3*k+4)*a := Nat.mul_le_mul_right _ aux
        _ = (k^2+3*k+4)*(8*k*(k+1)*a) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ ih.1
      apply Nat.le_of_mul_le_mul_left _ (show 0 < (k+1)^2 by positivity)
      linarith only [hh]

open Finset

private theorem prefix_bound (k l j : ℕ) (hj : j ≤ k) :
    (2*k+2)^l * (∑ i ∈ range (j+1), ((3*k+1).choose i)^l) ≤
      k^l * (∑ i ∈ range (j+1), ((3*k+1).choose i)^l) + (2*k+2)^l * ((3*k+1).choose j)^l := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : (2*k+2) * (3*k+1).choose j ≤ k * (3*k+1).choose (j+1) := calc
      _ ≤ (3*k+1).choose j * (3*k+1-j) := by
        rw [mul_comm]
        exact Nat.mul_le_mul_left _ (by omega)
      _ = (3*k+1).choose (j+1) * (j+1) := (Nat.choose_succ_right_eq (3*k+1) j).symm
      _ ≤ _ := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hj
    have hp := Nat.pow_le_pow_left h l
    rw [mul_pow, mul_pow] at hp
    rw [sum_range_succ]
    linarith only [ih (by omega), hp]

private lemma lower_prefix (k l : ℕ) (hk : 1 ≤ k) :
    ((2*k+2)^l + k^l) * ((3*k+1).choose k)^l ≤ (2*k+2)^l * (∑ i ∈ range (k+1), ((3*k+1).choose i)^l) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hr := Nat.choose_succ_right_eq (3*(j+1)+1) j
  rw [show 3*(j+1)+1-j = 2*(j+1)+2 by omega] at hr
  have hp := congrArg (fun t : ℕ => t^l) hr
  rw [mul_pow, mul_pow] at hp
  rw [sum_range_succ, sum_range_succ]
  rw [add_mul, mul_comm ((j+1)^l), hp]
  rw [mul_comm _ ((2*(j+1)+2)^l)]
  rw [add_comm, ← mul_add]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_add_left _ _) _)

private lemma constraints (k l : ℕ) (hk : 1 ≤ k) (h : (∑ i ∈ range (k+1), ((3*k+1).choose i)^l) * (∑ i ∈ range (k+1+1), ((k+1).choose i)^l) = (∑ i ∈ range (k+1+1), ((3*k+1).choose i)^l) * (∑ i ∈ range (k+1), ((k).choose i)^l)) :
    ((∑ i ∈ range (k+1+1), ((k+1).choose i)^l) - (∑ i ∈ range (k+1), ((k).choose i)^l)) ∣ ((3*k+1).choose (k+1))^l * (∑ i ∈ range (k+1), ((k).choose i)^l) ∧
    ((2*k+1)^l * (2*k+2)^l * (∑ i ∈ range (k+1), ((k).choose i)^l) ≤
      (k+1)^l * ((∑ i ∈ range (k+1+1), ((k+1).choose i)^l) - (∑ i ∈ range (k+1), ((k).choose i)^l)) * (2*k+2)^l + (2*k+1)^l * k^l * (∑ i ∈ range (k+1), ((k).choose i)^l)) ∧
    (((2*k+2)^l + k^l) * (k+1)^l * ((∑ i ∈ range (k+1+1), ((k+1).choose i)^l) - (∑ i ∈ range (k+1), ((k).choose i)^l)) ≤
      (2*k+2)^l * (2*k+1)^l * (∑ i ∈ range (k+1), ((k).choose i)^l)) := by
  have ht := prefix_bound k l k le_rfl
  have hs := lower_prefix k l hk
  have hh := Nat.choose_succ_right_eq (3*k+1) k
  rw [show 3*k+1-k = 2*k+1 by omega] at hh
  have hr : (k+1)^l*((3*k+1).choose (k+1))^l = (2*k+1)^l*((3*k+1).choose k)^l := by
    rw [mul_comm, ← mul_pow, hh, mul_pow, mul_comm]
  have hc : 0 < ((3*k+1).choose k)^l := pow_pos (Nat.choose_pos (by omega)) _
  have hn : 0 < (∑ i ∈ range (k+1), ((3*k+1).choose i)^l) := by
    rw [sum_range_succ]
    exact Nat.add_pos_right _ hc
  rw [sum_range_succ (fun i => ((3*k+1).choose i)^l) (k+1)] at h
  generalize (∑ i ∈ range (k+1), ((k).choose i)^l) = d at *
  generalize (∑ i ∈ range (k+1+1), ((k+1).choose i)^l) = e at *
  generalize (∑ i ∈ range (k+1), ((3*k+1).choose i)^l) = n at *
  generalize ((3*k+1).choose k)^l = u at *
  generalize ((3*k+1).choose (k+1))^l = v at *
  have de : d ≤ e := Nat.le_of_mul_le_mul_left (by rw [h]; exact Nat.mul_le_mul_right _ (Nat.le_add_right n v) : n*d ≤ n*e) hn
  obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le de
  subst e
  rw [Nat.add_sub_cancel_left]
  have hn' : n*g = v*d := by linarith only [h]
  refine ⟨⟨n, by rw [← hn', mul_comm]⟩, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hc
    have hng : (k+1)^l * (n*g) = (2*k+1)^l * u * d := by rw [hn', ← mul_assoc, hr]
    linarith only [Nat.mul_le_mul_right ((k+1)^l*g) ht,
      congrArg (fun t => (2*k+2)^l*t) hng, congrArg (fun t => k^l*t) hng]
  · apply Nat.le_of_mul_le_mul_right _ hc
    have hng : (k+1)^l * (n*g) = (2*k+1)^l * u * d := by rw [hn', ← mul_assoc, hr]
    linarith only [Nat.mul_le_mul_right ((k+1)^l*g) hs, congrArg (fun t => (2*k+2)^l*t) hng]

private lemma numeric_gap (k : ℕ) (hk : 11 ≤ k) :
    (7*k^2+6*k+3)*(k+1)*(2*k+2)^3 + (2*k+1)^3*k^3 < (2*k+1)^3*(2*k+2)^3 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  linarith only [Nat.zero_le t, Nat.zero_le (t^2), Nat.zero_le (t^3), Nat.zero_le (t^4), Nat.zero_le (t^5)]

private lemma no_cube (k : ℕ) (hk : 1 ≤ k) :
    (∑ i ∈ range (k+1), ((3*k+1).choose i)^3) * (∑ i ∈ range (k+1+1), ((k+1).choose i)^3) ≠ (∑ i ∈ range (k+1+1), ((3*k+1).choose i)^3) * (∑ i ∈ range (k+1), ((k).choose i)^3) := by
  by_cases h : 11 ≤ k
  · intro htie
    have low := (constraints k 3 hk htie).2.1
    have up := (franel_squeeze k hk).2
    have pos : 0 < (∑ i ∈ range (k+1), ((k).choose i)^3) := by
      rw [sum_range_succ]
      exact Nat.add_pos_right _ (by simp)
    generalize (∑ i ∈ range (k+1), ((k).choose i)^3) = d at *
    generalize (∑ i ∈ range (k+1+1), ((k+1).choose i)^3) = e at *
    have sub : (k+1)^2*(e-d) ≤ (7*k^2+6*k+3)*d := by
      rcases le_total e d with hle|hle
      · rw [Nat.sub_eq_zero_of_le hle, mul_zero]; omega
      · have hh := congrArg (fun x => (k+1)^2*x) (Nat.sub_add_cancel hle)
        linarith only [hh, up]
    have gap := Nat.mul_lt_mul_of_pos_right (numeric_gap k h) pos
    linarith only [low, gap, Nat.mul_le_mul_right ((k+1)*(2*k+2)^3) sub]
  · interval_cases k <;> decide +kernel

private lemma unit_index (l : ℕ) (hl : 4 ≤ l) :
    (∑ i ∈ range (1+1), ((3*1+1).choose i)^l) * (∑ i ∈ range (1+1+1), ((1+1).choose i)^l) ≠ (∑ i ∈ range (1+1+1), ((3*1+1).choose i)^l) * (∑ i ∈ range (1+1), ((1).choose i)^l) := by
  intro h
  have up := (constraints 1 l le_rfl h).2.2
  have h43 : 2 * 3^l < 4^l := by
    clear h up
    induction l, hl using Nat.le_induction with
    | base => decide
    | succ l _ ih => rw [pow_succ, pow_succ]; linarith [Nat.zero_le (3^l)]
  norm_num [sum_range_succ, Nat.choose] at up
  have pw : 2^l * 2^l = 4^l := by rw [← mul_pow]; norm_num
  have he : 1 + 2^l + 1 - 2 = 2^l := by rw [add_comm 1, add_assoc, Nat.add_sub_cancel]
  rw [he, mul_assoc _ (2^l), pw] at up
  nlinarith [Nat.mul_lt_mul_of_pos_left h43 (pow_pos (by decide : 0 < (4 : ℕ)) l)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8b9969f66d0f798854288f461ed1bb50cb77b699/reductions/arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.H3.R1.lean#L41-L59 (via LTS Wiki)
lemma geom (k : ℕ) : ∀ j ≤ k,
    (k + 2) * (3 * k + 2) * ∑ i ∈ range (j + 1), ((3 * k + 1).choose i) ^ 2 ≤
      (2 * k + 2) ^ 2 * ((3 * k + 1).choose j) ^ 2 := by
  intro j
  induction j with
  | zero => intro _; simp; nlinarith
  | succ j ih =>
    intro hj
    rw [sum_range_succ, mul_add]
    have h1 := ih (by omega)
    have hc := Nat.choose_succ_right_eq (3 * k + 1) j
    have h2 : (2 * k + 2) * (3 * k + 1).choose j ≤ k * (3 * k + 1).choose (j + 1) := by
      have ht : 2 * k + 2 ≤ 3 * k + 1 - j := by omega
      calc (2 * k + 2) * (3 * k + 1).choose j ≤ (3 * k + 1).choose j * (3 * k + 1 - j) := by
            rw [mul_comm]; exact Nat.mul_le_mul_left _ ht
        _ = (3 * k + 1).choose (j + 1) * (j + 1) := hc.symm
        _ ≤ k * (3 * k + 1).choose (j + 1) := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hj
    have h3 := Nat.mul_le_mul h2 h2
    nlinarith [h1, h3]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8b9969f66d0f798854288f461ed1bb50cb77b699/reductions/arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.H3.R1.lean#L61-L90 (via LTS Wiki)
theorem tie_two : ∀ k : ℕ, 1 ≤ k →
  (∑ i ∈ Finset.range (k + 1), ((3 * k + 1).choose i) ^ 2) *
      (∑ i ∈ Finset.range (k + 2), ((k + 1).choose i) ^ 2) ≠
    (∑ i ∈ Finset.range (k + 2), ((3 * k + 1).choose i) ^ 2) *
      (∑ i ∈ Finset.range (k + 1), (k.choose i) ^ 2) := by
  intro k hk
  have hg := geom k k le_rfl
  rw [sum_range_succ (fun i => ((3 * k + 1).choose i) ^ 2) (k + 1), Nat.sum_range_choose_sq,
    Nat.sum_range_choose_sq]
  have hD := Nat.succ_mul_centralBinom_succ k
  simp only [Nat.centralBinom] at hD
  have hc := Nat.choose_succ_right_eq (3 * k + 1) k
  rw [show 3 * k + 1 - k = 2 * k + 1 by omega] at hc
  have hc0 : 0 < (3 * k + 1).choose k := Nat.choose_pos (by omega)
  generalize ∑ i ∈ range (k + 1), ((3 * k + 1).choose i) ^ 2 = N at *
  generalize (3 * k + 1).choose (k + 1) = c1 at *
  generalize (3 * k + 1).choose k = c at *
  have hB : 0 < (2 * k).choose k := Nat.choose_pos (by omega)
  generalize (2 * k).choose k = B0 at *
  generalize (2 * (k + 1)).choose (k + 1) = B1 at *
  have key : (3 * k + 1) * N < (k + 1) * c1 ^ 2 := by
    have hpos : 0 < (k + 2) * (3 * k + 2) * (k + 1) ^ 2 := by positivity
    refine Nat.lt_of_mul_lt_mul_right (a := (k + 2) * (3 * k + 2) * (k + 1) ^ 2) ?_
    have e : (k + 1) * c1 ^ 2 * ((k + 2) * (3 * k + 2) * (k + 1) ^ 2) =
        (k + 1) * (k + 2) * (3 * k + 2) * (c * (2 * k + 1)) ^ 2 := by rw [← hc]; ring
    rw [e]
    nlinarith [Nat.mul_le_mul_left ((3 * k + 1) * (k + 1) ^ 2) hg, mul_pos (mul_pos hc0 hc0) (by positivity : 0 < (k + 1) * (4 * k ^ 3 + 3 * k ^ 2))]
  apply ne_of_lt
  refine Nat.lt_of_mul_lt_mul_left (a := k + 1) ?_
  nlinarith [key, hD]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma small_diff :
    ∀ k ∈ List.range 65, ∀ l ∈ List.range 65, 2 ≤ k → 4 ≤ l →
      let d := ((List.range (k+1)).map fun i => (k.choose i)^l).sum
      let e := ((List.range (k+2)).map fun i => ((k+1).choose i)^l).sum
      ¬ (e - d) ∣ ((3*k+1).choose (k+1))^l * d := by
  decide +kernel

def H1 : Prop :=
  ∀ k l : ℕ, 2 ≤ k → 4 ≤ l → 64 < max k l → k % 2 = 0 →
    let d := ∑ i ∈ range (k+1), (k.choose i)^l
    let g := (∑ i ∈ range (k+2), ((k+1).choose i)^l) - d
    (2*k+1)^l * (2*k+2)^l * d ≤ (k+1)^l * g * (2*k+2)^l + (2*k+1)^l * k^l * d →
    ((2*k+2)^l + k^l) * (k+1)^l * g ≤ (2*k+2)^l * (2*k+1)^l * d →
    ¬ g ∣ ((3*k+1).choose (k+1))^l * d

def H2 : Prop :=
  ∀ k l : ℕ, 2 ≤ k → 4 ≤ l → 64 < max k l → k % 2 = 1 →
    let d := ∑ i ∈ range (k+1), (k.choose i)^l
    let g := (∑ i ∈ range (k+2), ((k+1).choose i)^l) - d
    (2*k+1)^l * (2*k+2)^l * d ≤ (k+1)^l * g * (2*k+2)^l + (2*k+1)^l * k^l * d →
    ((2*k+2)^l + k^l) * (k+1)^l * g ≤ (2*k+2)^l * (2*k+1)^l * d →
    ¬ g ∣ ((3*k+1).choose (k+1))^l * d

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1.H3 := by
  intro he ho l k hl hk
  rcases (by omega : l = 2 ∨ l = 3 ∨ 4 ≤ l) with rfl | rfl | h4
  · exact tie_two k hk
  · exact no_cube k hk
  by_cases uk : k = 1
  · subst k
    exact unit_index l h4
  have k2 : 2 ≤ k := by omega
  intro h
  obtain ⟨dv,lo,hi⟩ := constraints k l hk h
  by_cases hs : 64 < max k l
  · rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h0|h1
    · exact he k l k2 h4 hs h0 lo hi dv
    · exact ho k l k2 h4 hs h1 lo hi dv
  have hf := small_diff k (List.mem_range.mpr (by omega)) l (List.mem_range.mpr (by omega)) k2 h4
  simp only [← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at hf
  exact hf dv

end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R3

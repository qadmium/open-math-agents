import OMAReductions.R_mo_74932_R2

-- Reduction mo-74932.R2.H2.R1 of step mo-74932.R2.H2
-- Credit: @qadmium

namespace OMA.R_mo_74932_R2_H2_R1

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
      · exact .inr ⟨n-f i, i, List.mem_cons_self, hr, by omega⟩
    · obtain ⟨m,j,hj,hm,hn⟩ := h'
      exact .inr ⟨m,j,List.mem_cons_of_mem i hj,hm,hn⟩


lemma add_cover (c k L B n : ℕ) (gap : L + 4*c*k^3 ≤ B)
    (lo : L ≤ n) (hi : n < B + c*k^4) :
    ∃ u m : ℕ, L ≤ m ∧ m < B ∧ n = m + c*u^4 := by
  induction k with
  | zero => exact ⟨0,n,lo,by simpa using hi,by simp⟩
  | succ k ih =>
    by_cases h : n < B + c*k^4
    · exact ih (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.le_succ k) 3)) _) gap) h
    have e : c*(k+1)^4 + (6*c*k^2+8*c*k+3*c) = c*k^4 + 4*c*(k+1)^3 := by ring
    exact ⟨k+1,n-c*(k+1)^4,by omega,by omega,by omega⟩
lemma sixteen_certificate
    (hp :
    let m0 := (1 : ℕ)
    let m1 := (List.range 28).foldl (fun u i => u ||| (m0 <<< (1*i^4))) (0 : ℕ)
    let m2 := (List.range 28).foldl (fun u i => u ||| (m1 <<< (1*i^4))) (0 : ℕ)
    let m3 := (List.range 28).foldl (fun u i => u ||| (m2 <<< (1*i^4))) (0 : ℕ)
    let m4 := (List.range 28).foldl (fun u i => u ||| (m3 <<< (1*i^4))) (0 : ℕ)
    let m5 := (List.range 20).foldl (fun u i => u ||| (m4 <<< (5*i^4))) (0 : ℕ)
    let m6 := (List.range 20).foldl (fun u i => u ||| (m5 <<< (5*i^4))) (0 : ℕ)
    let m7 := (List.range 20).foldl (fun u i => u ||| (m6 <<< (5*i^4))) (0 : ℕ)
    let m8 := (List.range 20).foldl (fun u i => u ||| (m7 <<< (5*i^4))) (0 : ℕ)
    let m9 := (List.range 14).foldl (fun u i => u ||| (m8 <<< (25*i^4))) (0 : ℕ)
    let m10 := (List.range 14).foldl (fun u i => u ||| (m9 <<< (25*i^4))) (0 : ℕ)
    let m11 := (List.range 14).foldl (fun u i => u ||| (m10 <<< (25*i^4))) (0 : ℕ)
    let m12 := (List.range 14).foldl (fun u i => u ||| (m11 <<< (25*i^4))) (0 : ℕ)
    let m13 := (List.range 10).foldl (fun u i => u ||| (m12 <<< (125*i^4))) (0 : ℕ)
    let m14 := (List.range 10).foldl (fun u i => u ||| (m13 <<< (125*i^4))) (0 : ℕ)
    let m15 := (List.range 10).foldl (fun u i => u ||| (m14 <<< (125*i^4))) (0 : ℕ)
    let m16 := (List.range 10).foldl (fun u i => u ||| (m15 <<< (125*i^4))) (0 : ℕ)
    (m16 ||| (2^0-1)) % 2^1072095 = 2^1072095-1)
    (n : ℕ) (lo : 0 ≤ n) (hi : n < 1072095) :
    ∃ j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 : ℕ, n = 1*j0^4 + 1*j1^4 + 1*j2^4 + 1*j3^4 + 5*j4^4 + 5*j5^4 + 5*j6^4 + 5*j7^4 + 25*j8^4 + 25*j9^4 + 25*j10^4 + 25*j11^4 + 125*j12^4 + 125*j13^4 + 125*j14^4 + 125*j15^4 := by
  have he := congrArg (fun r : ℕ => r.testBit n) hp
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_two_pow_sub_one, hi,
    Nat.not_lt.mpr lo, decide_false, Bool.or_false, decide_true, Bool.true_and] at he
  obtain ⟨m15, j15, _, h15, e15⟩ := one_shift (List.range 10) (fun i : ℕ => 125*i^4) _ _ he
  obtain ⟨m14, j14, _, h14, e14⟩ := one_shift (List.range 10) (fun i : ℕ => 125*i^4) _ _ h15
  obtain ⟨m13, j13, _, h13, e13⟩ := one_shift (List.range 10) (fun i : ℕ => 125*i^4) _ _ h14
  obtain ⟨m12, j12, _, h12, e12⟩ := one_shift (List.range 10) (fun i : ℕ => 125*i^4) _ _ h13
  obtain ⟨m11, j11, _, h11, e11⟩ := one_shift (List.range 14) (fun i : ℕ => 25*i^4) _ _ h12
  obtain ⟨m10, j10, _, h10, e10⟩ := one_shift (List.range 14) (fun i : ℕ => 25*i^4) _ _ h11
  obtain ⟨m9, j9, _, h9, e9⟩ := one_shift (List.range 14) (fun i : ℕ => 25*i^4) _ _ h10
  obtain ⟨m8, j8, _, h8, e8⟩ := one_shift (List.range 14) (fun i : ℕ => 25*i^4) _ _ h9
  obtain ⟨m7, j7, _, h7, e7⟩ := one_shift (List.range 20) (fun i : ℕ => 5*i^4) _ _ h8
  obtain ⟨m6, j6, _, h6, e6⟩ := one_shift (List.range 20) (fun i : ℕ => 5*i^4) _ _ h7
  obtain ⟨m5, j5, _, h5, e5⟩ := one_shift (List.range 20) (fun i : ℕ => 5*i^4) _ _ h6
  obtain ⟨m4, j4, _, h4, e4⟩ := one_shift (List.range 20) (fun i : ℕ => 5*i^4) _ _ h5
  obtain ⟨m3, j3, _, h3, e3⟩ := one_shift (List.range 28) (fun i : ℕ => 1*i^4) _ _ h4
  obtain ⟨m2, j2, _, h2, e2⟩ := one_shift (List.range 28) (fun i : ℕ => 1*i^4) _ _ h3
  obtain ⟨m1, j1, _, h1, e1⟩ := one_shift (List.range 28) (fun i : ℕ => 1*i^4) _ _ h2
  obtain ⟨m0, j0, _, h0, e0⟩ := one_shift (List.range 28) (fun i : ℕ => 1*i^4) _ _ h1
  change (2^0 : ℕ).testBit m0 = true at h0
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at h0
  exact ⟨j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, j10, j11, j12, j13, j14, j15, by omega⟩

lemma seven_certificate (ws : ℕ → List ℕ) (d : ℕ)
    (hw : ∀ i < 4, ∀ x ∈ ws i, x^4 = (if i < d then 1 else 0) + 5*(x^4 / 5))
    (hd : (if 0 < d then 1 else 0) + (if 1 < d then 1 else 0) +
      (if 2 < d then 1 else 0) + (if 3 < d then 1 else 0) = d)
    (hp :
    let m0 := (1 : ℕ)
    let m1 := (ws 0).foldl (fun u i => u ||| (m0 <<< (i^4 / 5))) (0 : ℕ)
    let m2 := (ws 1).foldl (fun u i => u ||| (m1 <<< (i^4 / 5))) (0 : ℕ)
    let m3 := (ws 2).foldl (fun u i => u ||| (m2 <<< (i^4 / 5))) (0 : ℕ)
    let m4 := (ws 3).foldl (fun u i => u ||| (m3 <<< (i^4 / 5))) (0 : ℕ)
    let m5 := (List.range 58).foldl (fun u i => u ||| (m4 <<< (1*i^4))) (0 : ℕ)
    let m6 := (List.range 40).foldl (fun u i => u ||| (m5 <<< (5*i^4))) (0 : ℕ)
    let m7 := (List.range 26).foldl (fun u i => u ||| (m6 <<< (25*i^4))) (0 : ℕ)
    (m7 ||| (2^214419-1)) % 2^16777216 = 2^16777216-1)
    (n : ℕ) (lo : 214419 ≤ n) (hi : n < 16777216) :
    ∃ j0 j1 j2 j3 j4 j5 j6 : ℕ, d + 5*n = j0^4 + j1^4 + j2^4 + j3^4 + 5*(1*j4^4) + 5*(5*j5^4) + 5*(25*j6^4) := by
  have he := congrArg (fun r : ℕ => r.testBit n) hp
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_two_pow_sub_one, hi,
    Nat.not_lt.mpr lo, decide_false, Bool.or_false, decide_true, Bool.true_and] at he
  obtain ⟨m6, j6, _, h6, e6⟩ := one_shift (List.range 26) (fun i : ℕ => 25*i^4) _ _ he
  obtain ⟨m5, j5, _, h5, e5⟩ := one_shift (List.range 40) (fun i : ℕ => 5*i^4) _ _ h6
  obtain ⟨m4, j4, _, h4, e4⟩ := one_shift (List.range 58) (fun i : ℕ => 1*i^4) _ _ h5
  obtain ⟨m3, j3, hw3, h3, e3⟩ := one_shift (ws 3) (fun i : ℕ => i^4 / 5) _ _ h4
  obtain ⟨m2, j2, hw2, h2, e2⟩ := one_shift (ws 2) (fun i : ℕ => i^4 / 5) _ _ h3
  obtain ⟨m1, j1, hw1, h1, e1⟩ := one_shift (ws 1) (fun i : ℕ => i^4 / 5) _ _ h2
  obtain ⟨m0, j0, hw0, h0, e0⟩ := one_shift (ws 0) (fun i : ℕ => i^4 / 5) _ _ h1
  change (2^0 : ℕ).testBit m0 = true at h0
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at h0
  have t0 := hw 0 (by decide) j0 hw0
  have t1 := hw 1 (by decide) j1 hw1
  have t2 := hw 2 (by decide) j2 hw2
  have t3 := hw 3 (by decide) j3 hw3
  exact ⟨j0, j1, j2, j3, j4, j5, j6, by omega⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
lemma cover_seven (d n : ℕ) (hd : 1 ≤ d) (hd' : d ≤ 4)
    (lo : 214419 ≤ n) (hi : n < 16777216) :
    ∃ a b c e x y z : ℕ,
      d + 5*n = a^4 + b^4 + c^4 + e^4 + 5*x^4 + 25*y^4 + 125*z^4 := by
  let ws (i : ℕ) := if i < d then (List.range 71).filter fun x => decide (x%5 ≠ 0)
    else (List.range 15).map fun x => 5*x
  have hw : ∀ i < 4, ∀ x ∈ ws i, x^4 = (if i < d then 1 else 0) + 5*(x^4 / 5) := by
    intro i _
    unfold ws
    split <;> decide +kernel
  have he : (if 0 < d then 1 else 0) + (if 1 < d then 1 else 0) +
      (if 2 < d then 1 else 0) + (if 3 < d then 1 else 0) = d := by
    interval_cases d <;> decide
  have h := seven_certificate ws d hw he (by
    unfold ws
    interval_cases d <;> decide +kernel) n lo hi
  obtain ⟨a,b,c,e,x,y,z,h⟩ := h
  exact ⟨a,b,c,e,x,y,z,by omega⟩
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
lemma cover_small (n : ℕ) (hi : n < 1072095) :
    ∃ w x y z : Fin 4 → ℤ,
      (n : ℤ) = (∑ i, w i ^ 4) + 5 * (∑ i, x i ^ 4) + 25 * (∑ i, y i ^ 4) + 125 * (∑ i, z i ^ 4) := by
  obtain ⟨j0,j1,j2,j3,j4,j5,j6,j7,j8,j9,j10,j11,j12,j13,j14,j15,e⟩ :=
    sixteen_certificate (by decide +kernel) n (Nat.zero_le n) hi
  refine ⟨![j0,j1,j2,j3],
    ![j4,j5,j6,j7],
    ![j8,j9,j10,j11],
    ![j12,j13,j14,j15],?_⟩
  rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
  change (n : ℤ) = ((j0 : ℤ)^4 + (j1 : ℤ)^4 + (j2 : ℤ)^4 + (j3 : ℤ)^4) +
    5 * ((j4 : ℤ)^4 + (j5 : ℤ)^4 + (j6 : ℤ)^4 + (j7 : ℤ)^4) +
    25 * ((j8 : ℤ)^4 + (j9 : ℤ)^4 + (j10 : ℤ)^4 + (j11 : ℤ)^4) +
    125 * ((j12 : ℤ)^4 + (j13 : ℤ)^4 + (j14 : ℤ)^4 + (j15 : ℤ)^4)
  rw [e]
  push_cast
  ring

lemma finite_quartics (n : ℕ) (hu : ¬ 5 ∣ n) (hi : n < 10^63) :
    ∃ w x y z : Fin 4 → ℤ,
      (n : ℤ) = (∑ i, w i ^ 4) + 5 * (∑ i, x i ^ 4) + 25 * (∑ i, y i ^ 4) + 125 * (∑ i, z i ^ 4) := by
  by_cases h : n < 1072095
  · exact cover_small n h
  have hm := Nat.mod_lt n (by decide : 0 < 5)
  have hd := Nat.mod_add_div n 5
  have hp : 0 < n % 5 := Nat.pos_of_ne_zero (fun e => hu (Nat.dvd_of_mod_eq_zero e))
  have l9 : 214419 ≤ n / 5 := by omega
  have h9 : n / 5 < 222888539479877452527628981008923600800682681227441791037524973 := by omega
  obtain ⟨u8,m8,l8,h8,e8⟩ := add_cover 25 1727972921221463 214419 515953778540285358303500527167607304096217120948 _ (by decide) l9 h9
  obtain ⟨u7,m7,l7,h7,e7⟩ := add_cover 25 379024861011 214419 5445065288433919862904853611067654923 _ (by decide) l8 h8
  obtain ⟨u6,m6,l6,h6,e6⟩ := add_cover 25 683149524 214419 31882128687344983101090560523 _ (by decide) l7 h7
  obtain ⟨u5,m5,l5,h5,e5⟩ := add_cover 5 8936023 214419 14271279914403082921318 _ (by decide) l6 h6
  obtain ⟨u4,m4,l4,h4,e4⟩ := add_cover 5 231138 214419 246971893056911638 _ (by decide) l5 h5
  obtain ⟨u3,m3,l3,h3,e3⟩ := add_cover 5 14907 214419 66253239985633 _ (by decide) l4 h4
  obtain ⟨u2,m2,l2,h2,e2⟩ := add_cover 1 2852 214419 92845704417 _ (by decide) l3 h3
  obtain ⟨u1,m1,l1,h1,e1⟩ := add_cover 1 551 214419 672137216 _ (by decide) l2 h2
  obtain ⟨u0,m0,l0,h0,e0⟩ := add_cover 1 160 214419 16777216 _ (by decide) l1 h1
  obtain ⟨a,b,c,e,x,y,z,hq⟩ := cover_seven (n%5) m0 hp (by omega) l0 h0
  refine ⟨![a,b,c,e], ![x,u0,u1,u2], ![y,u3,u4,u5], ![z,u6,u7,u8], ?_⟩
  rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
  change (n : ℤ) = ((a : ℤ)^4 + (b : ℤ)^4 + (c : ℤ)^4 + (e : ℤ)^4) +
    5 * ((x : ℤ)^4 + (u0 : ℤ)^4 + (u1 : ℤ)^4 + (u2 : ℤ)^4) +
    25 * ((y : ℤ)^4 + (u3 : ℤ)^4 + (u4 : ℤ)^4 + (u5 : ℤ)^4) +
    125 * ((z : ℤ)^4 + (u6 : ℤ)^4 + (u7 : ℤ)^4 + (u8 : ℤ)^4)
  have hn : n = a^4 + b^4 + c^4 + e^4 + 5*(x^4+u0^4+u1^4+u2^4) +
      25*(y^4+u3^4+u4^4+u5^4) + 125*(z^4+u6^4+u7^4+u8^4) := by omega
  exact_mod_cast hn

lemma quartic_gap (u i j x y : ℕ) (h : i < j) (hx : x < 4*u^3) :
    (u+i)^4 + x < (u+j)^4 + y := by
  have h₁ := Nat.pow_le_pow_left (show u+i+1 ≤ u+j by omega) 4
  have h₂ := Nat.pow_le_pow_left (show u ≤ u+i by omega) 3
  have h₃ : (u+i)^4 + 4*(u+i)^3 ≤ (u+i+1)^4 := by
    generalize u+i = z
    nlinarith [sq_nonneg z]
  omega

lemma quartic_grow (u : ℕ) (S : Finset ℕ) (hs : ∀ x ∈ S, x < 4*u^3) :
    ∃ T : Finset ℕ, T.card = u * S.card ∧
      (∀ x ∈ T, x < 20*u^4) ∧
      ∀ x ∈ T, ∃ v y : ℕ, y ∈ S ∧ x = v^4 + y := by
  let f : ℕ × ℕ → ℕ := fun p => (u+p.1)^4 + p.2
  let R := Finset.range u ×ˢ S
  have inj : Set.InjOn f ↑R := by
    rintro ⟨i,x⟩ h₁ ⟨j,y⟩ h₂ he
    change (u+i)^4+x = (u+j)^4+y at he
    rcases lt_trichotomy i j with h|rfl|h
    · exact ((quartic_gap u i j x y h (hs x (Finset.mem_product.mp h₁).2)).ne he).elim
    · exact Prod.ext rfl (Nat.add_left_cancel he)
    · exact ((quartic_gap u j i y x h (hs y (Finset.mem_product.mp h₂).2)).ne he.symm).elim
  refine ⟨R.image f, ?_, ?_, ?_⟩
  · rw [Finset.card_image_iff.mpr inj, Finset.card_product, Finset.card_range]
  · intro x hx
    obtain ⟨⟨i,y⟩,h,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hi,hy⟩ := Finset.mem_product.mp h
    change (u+i)^4 + y < 20*u^4
    have hi' : i < u := Finset.mem_range.mp hi
    have ha := Nat.pow_le_pow_left (show u+i ≤ 2*u by omega) 4
    rw [mul_pow] at ha
    have hb := Nat.pow_le_pow_right (show u > 0 by omega) (show 3 ≤ 4 by decide)
    have hc := hs y hy
    norm_num at ha
    omega
  · intro x hx
    obtain ⟨⟨i,y⟩,h,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨u+i,y,(Finset.mem_product.mp h).2,rfl⟩

lemma quartic_scales (a b : ℕ) (h : 4*b+3 ≤ 3*a) :
    20*(2^b)^4 ≤ 4*(2^a)^3 := by
  have t := Nat.pow_le_pow_right (by decide : 0 < 2) h
  rw [pow_add, Nat.mul_comm 4 b, Nat.mul_comm 3 a, pow_mul, pow_mul] at t
  norm_num at t
  omega

lemma quartic_family (k : ℕ) (hk : 209 ≤ k) :
    ∃ S : Finset ℕ, 2^(175*k/256-18) ≤ S.card ∧
      (∀ s ∈ S, 125*s < 2^k) ∧
      ∀ s ∈ S, ∃ z : Fin 4 → ℤ, (s : ℤ) = ∑ i, z i ^ 4 := by
  let a := (k-12)/4
  let b := (3*a-3)/4
  let c := (3*b-3)/4
  let d := (3*c-3)/4
  obtain ⟨D,Dc,Db,Dw⟩ := quartic_grow (2^d) {0} (by
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    positivity)
  obtain ⟨C,Cc,Cb,Cw⟩ := quartic_grow (2^c) D (fun x h =>
    lt_of_lt_of_le (Db x h) (quartic_scales c d (by omega)))
  obtain ⟨B,Bc,Bb,Bw⟩ := quartic_grow (2^b) C (fun x h =>
    lt_of_lt_of_le (Cb x h) (quartic_scales b c (by omega)))
  obtain ⟨A,Ac,Ab,Aw⟩ := quartic_grow (2^a) B (fun x h =>
    lt_of_lt_of_le (Bb x h) (quartic_scales a b (by omega)))
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [Ac, Bc, Cc, Dc, Finset.card_singleton, mul_one, ← pow_add, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro s hs
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4*a+12 ≤ k by omega)
    rw [pow_add, Nat.mul_comm 4 a, pow_mul] at h
    norm_num at h
    have hx := Ab s hs
    omega
  · intro s hs
    obtain ⟨i,x,hx,rfl⟩ := Aw s hs
    obtain ⟨j,y,hy,rfl⟩ := Bw x hx
    obtain ⟨l,r,hr,rfl⟩ := Cw y hy
    obtain ⟨m,t,ht,rfl⟩ := Dw r hr
    rw [Finset.mem_singleton.mp ht]
    refine ⟨![i,j,l,m],?_⟩
    rw [Fin.sum_univ_four]
    change _ = (i : ℤ)^4 + (j : ℤ)^4 + (l : ℤ)^4 + (m : ℤ)^4
    push_cast
    ring

lemma count_obstruction (k n : ℕ) (hk : 209 ≤ k) (low : 2^k ≤ n) (high : n < 2^(k+1))
    (bad : ¬ ∃ w x y z : Fin 4 → ℤ,
      (n : ℤ) = (∑ i, w i ^ 4) + 5 * (∑ i, x i ^ 4) + 25 * (∑ i, y i ^ 4) + 125 * (∑ i, z i ^ 4)) :
    ∃ E : Finset ℕ, 2^(175*k/256-18) ≤ E.card ∧
      ∀ m ∈ E, 0 < m ∧ m < 2^(k+1) ∧ m % 5 = n % 5 ∧
        ¬ ∃ w x y : Fin 4 → ℤ,
          (m : ℤ) = (∑ i, w i ^ 4) + 5 * (∑ i, x i ^ 4) + 25 * (∑ i, y i ^ 4) := by
  obtain ⟨S,hs,hu,hw⟩ := quartic_family k hk
  let f (s : ℕ) := n - 125*s
  have h (s : ℕ) (hs : s ∈ S) : 125*s < n := (hu s hs).trans_le low
  refine ⟨S.image f, ?_, ?_⟩
  · have inj : Set.InjOn f S := by
      intro x hx y hy he
      have h1 := h x hx
      have h2 := h y hy
      unfold f at he
      omega
    rwa [Finset.card_image_iff.mpr inj]
  · intro m hm
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hm
    have hn := h s hs
    change 0 < n - 125*s ∧ n - 125*s < 2^(k+1) ∧ (n - 125*s) % 5 = n % 5 ∧ _
    refine ⟨by omega, by omega, by omega, ?_⟩
    rintro ⟨w,x,y,he⟩
    obtain ⟨z,hz⟩ := hw s hs
    apply bad
    refine ⟨w,x,y,z,?_⟩
    rw [← he, ← hz]
    unfold f
    rw [Nat.cast_sub hn.le]
    push_cast
    ring

def H1 : Prop :=
  ∀ k : ℕ, 209 ≤ k → ∀ E : Finset ℕ,
    (∀ m ∈ E, 0 < m ∧ m < 2^(k+1) ∧ m % 5 = 1 ∧
      ¬ ∃ (u : ℤ) (v : Fin 3 → ℤ) (x y : Fin 4 → ℤ),
        (m : ℤ) = u^4 + 625*(∑ i, v i ^ 4) + 5*(∑ i, x i ^ 4) + 25*(∑ i, y i ^ 4)) →
    E.card < 2^(175*k/256-18)

def H2 : Prop :=
  ∀ k : ℕ, 209 ≤ k → ∀ d : ℕ, 2 ≤ d → d ≤ 4 → ∀ E : Finset ℕ,
    (∀ m ∈ E, 0 < m ∧ m < 2^(k+1) ∧ m % 5 = d ∧
      ¬ ∃ w x y : Fin 4 → ℤ,
        (m : ℤ) = (∑ i, w i ^ 4) + 5*(∑ i, x i ^ 4) + 25*(∑ i, y i ^ 4)) →
    E.card < 2^(175*k/256-18)

theorem main : H1 → H2 → OMA.R_mo_74932_R2.H2 := by
  intro h₁ h₂ n hn hu _
  by_cases hs : n < 10^63
  · exact finite_quartics n hu hs
  by_contra bad
  let k := Nat.log 2 n
  have hk : 209 ≤ k := Nat.le_log_of_pow_le (by decide)
    ((by decide : 2^209 ≤ (10:ℕ)^63).trans (le_of_not_gt hs))
  obtain ⟨E,he,hE⟩ := count_obstruction k n hk (Nat.pow_log_le_self 2 hn.ne')
    (Nat.lt_pow_succ_log_self (by decide) n) bad
  apply (not_lt_of_ge he)
  have hpos : n % 5 ≠ 0 := fun h => hu (Nat.dvd_of_mod_eq_zero h)
  have hlt := Nat.mod_lt n (by decide : 0 < 5)
  by_cases hd : n % 5 = 1
  · apply h₁ k hk E
    intro m hm
    obtain ⟨h,hh,hr,hbad⟩ := hE m hm
    refine ⟨h,hh,hr.trans hd,?_⟩
    rintro ⟨u,v,x,y,hval⟩
    apply hbad
    refine ⟨![u,5*v 0,5*v 1,5*v 2],x,y,?_⟩
    rw [hval, Fin.sum_univ_three]
    have hq : (∑ i : Fin 4, (![u,5*v 0,5*v 1,5*v 2] i)^4) =
        u^4 + (5*v 0)^4 + (5*v 1)^4 + (5*v 2)^4 := by
      rw [Fin.sum_univ_four]
      rfl
    rw [hq]
    ring
  · exact h₂ k hk (n%5) (by omega) (by omega) E hE

end OMA.R_mo_74932_R2_H2_R1

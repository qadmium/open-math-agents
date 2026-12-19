import OMAReductions.R_oeis_a350860_R1_H2_R1

-- Reduction oeis-a350860.R1.H2.R1.H2.R1 of step oeis-a350860.R1.H2.R1.H2
-- Credit: @qadmium

namespace OMA.R_oeis_a350860_R1_H2_R1_H2_R1

private lemma shifted (s : List ℕ) (f : ℕ → ℕ) (A : ℕ → ℕ) (r n : ℕ) (hr : r < 16)
    (h : (s.foldl (fun w i => w ||| (A ((r + 16 - f i % 16) % 16) <<< ((f i + 15 - r) / 16))) (0:ℕ)).testBit n = true) :
    ∃ m i : ℕ, i ∈ s ∧ (A (m%16)).testBit (m/16) = true ∧ 16*n+r = m + f i := by
  suffices ∀ b : ℕ,
      (s.foldl (fun w i => w ||| (A ((r + 16 - f i % 16) % 16) <<< ((f i + 15 - r) / 16))) b).testBit n = true →
      b.testBit n = true ∨ ∃ m i : ℕ, i ∈ s ∧ (A (m%16)).testBit (m/16) = true ∧ 16*n+r = m + f i by
    exact (this 0 h).resolve_left (by simp)
  clear h
  induction s with
  | nil => exact fun b h => .inl h
  | cons i s ih =>
    intro b h
    simp only [List.foldl_cons] at h
    rcases ih _ h with a|a
    · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
        decide_eq_true_eq] at a
      rcases a with a|⟨hle,ht⟩
      · exact .inl a
      right
      refine ⟨16*n+r-f i,i,by simp,?_,by omega⟩
      rw [show (16*n+r-f i)%16 = (r+16-f i%16)%16 by omega,
          show (16*n+r-f i)/16 = n-(f i+15-r)/16 by omega]
      exact ht
    · obtain ⟨m,j,hj,hh,he⟩ := a
      exact .inr ⟨m,j,List.mem_cons_of_mem i hj,hh,he⟩

set_option maxHeartbeats 1400000 in
private lemma cover_lane (s t : List ℕ) (r M : ℕ) (hc :
    let A := fun b : ℕ => if b = 0 then (1:ℕ) else 0
    let L := fun (F : ℕ → ℕ) (s : ℕ) =>
        if s=0 then F 0 else if s=1 then F 1 else if s=2 then F 2 else
        if s=3 then F 3 else if s=4 then F 4 else if s=5 then F 5 else
        if s=6 then F 6 else if s=7 then F 7 else if s=8 then F 8 else
        if s=9 then F 9 else if s=10 then F 10 else if s=11 then F 11 else
        if s=12 then F 12 else if s=13 then F 13 else if s=14 then F 14 else F 15
    let B := fun b : ℕ =>
      (s.filter fun i => i^2%16 == b).foldl (fun v i => v |||
        (A ((b+16-i^2%16)%16) <<< ((i^2+15-b)/16))) (0:ℕ)
    let C := fun b : ℕ =>
      (s.filter fun i => [0,1,4,9].contains ((b+16-i^2%16)%16)).foldl (fun v i => v |||
        (L B ((b+16-i^2%16)%16) <<< ((i^2+15-b)/16))) (0:ℕ)
    let D := fun b : ℕ => t.foldl (fun v i => v |||
        (L C ((b+16-i^4%16)%16) <<< ((i^4+15-b)/16))) (0:ℕ)
    let V := t.foldl (fun v i => v |||
        (L D ((r+16-i^4%16)%16) <<< ((i^4+15-r)/16))) (0:ℕ)
    let E := [23,44,71,79,184,519,599,4024].foldl (fun v i => v |||
        (A ((r+16-i%16)%16) <<< ((i+15-r)/16))) (0:ℕ)
    (V ||| E) % 2^M = 2^M-1) (n : ℕ) (hn : n/16 < M) (hr : n%16 = r) :
    ∃ w x y z : ℕ, 81*n = 81*w^4+x^4+y^2+z^2 := by
  let A := fun b : ℕ => if b = 0 then (1:ℕ) else 0
  let L := fun (F : ℕ → ℕ) (s : ℕ) =>
      if s=0 then F 0 else if s=1 then F 1 else if s=2 then F 2 else
      if s=3 then F 3 else if s=4 then F 4 else if s=5 then F 5 else
      if s=6 then F 6 else if s=7 then F 7 else if s=8 then F 8 else
      if s=9 then F 9 else if s=10 then F 10 else if s=11 then F 11 else
      if s=12 then F 12 else if s=13 then F 13 else if s=14 then F 14 else F 15
  let B := fun b : ℕ =>
    (s.filter fun i => i^2%16 == b).foldl (fun v i => v |||
      (A ((b+16-i^2%16)%16) <<< ((i^2+15-b)/16))) (0:ℕ)
  let C := fun b : ℕ =>
    (s.filter fun i => [0,1,4,9].contains ((b+16-i^2%16)%16)).foldl (fun v i => v |||
      (L B ((b+16-i^2%16)%16) <<< ((i^2+15-b)/16))) (0:ℕ)
  let D := fun b : ℕ => t.foldl (fun v i => v |||
      (L C ((b+16-i^4%16)%16) <<< ((i^4+15-b)/16))) (0:ℕ)
  let V := t.foldl (fun v i => v |||
      (L D ((r+16-i^4%16)%16) <<< ((i^4+15-r)/16))) (0:ℕ)
  let E := [23,44,71,79,184,519,599,4024].foldl (fun v i => v |||
      (A ((r+16-i%16)%16) <<< ((i+15-r)/16))) (0:ℕ)
  have hL (F : ℕ → ℕ) (i : ℕ) : L F (i%16) = F (i%16) := by
    have := Nat.mod_lt i (by decide : 0 < 16)
    interval_cases i%16 <;> rfl
  have base (i : ℕ) (h : (A (i%16)).testBit (i/16) = true) : i = 0 := by
    change (if i%16=0 then (2:ℕ)^0 else 0).testBit (i/16) = true at h
    split_ifs at h
    · rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
      omega
    · simp at h
  have e := congrArg (fun w : ℕ => w.testBit (n/16)) hc
  change ((V ||| E) % 2^M).testBit (n/16) = (2^M-1:ℕ).testBit (n/16) at e
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hn, decide_true,
    Bool.true_and,Nat.testBit_or,Bool.or_eq_true] at e
  rcases e with h|h
  · obtain ⟨a,w,_,ha,hw⟩ := shifted t (fun i => i^4) (L D) r (n/16) (by omega) h
    rw [hL] at ha
    obtain ⟨b,x,_,hb,hx⟩ := shifted t (fun i => i^4) (L C) (a%16) (a/16) (by omega) ha
    rw [hL] at hb
    obtain ⟨c,y,_,hc',hy⟩ :=
      shifted (s.filter fun i => [0,1,4,9].contains (((b%16)+16-i^2%16)%16))
        (fun i => i^2) (L B) (b%16) (b/16) (by omega) hb
    rw [hL] at hc'
    obtain ⟨d,z,_,hd,hz⟩ :=
      shifted (s.filter fun i => i^2%16 == (c%16)) (fun i => i^2) A (c%16) (c/16) (by omega) hc'
    have := base d hd
    have hh : n = w^4 + x^4 + y^2 + z^2 := by omega
    exact ⟨w,3*x,9*y,9*z,by rw [hh]; ring⟩
  · obtain ⟨d,i,hi,hd,he⟩ := shifted [23,44,71,79,184,519,599,4024] id A r (n/16) (by omega) h
    have := base d hd
    have : n = i := by simp only [id] at he; omega
    rw [this]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨1,1,10,41,by decide⟩
    · exact ⟨1,1,1,59,by decide⟩
    · exact ⟨1,1,38,65,by decide⟩
    · exact ⟨1,1,29,74,by decide⟩
    · exact ⟨0,2,2,122,by decide⟩
    · exact ⟨1,1,74,191,by decide⟩
    · exact ⟨1,1,94,199,by decide⟩
    · exact ⟨0,10,10,562,by decide⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 10000000 in
private lemma lane_8 (n : ℕ) (hn : n/16 < 16777216) (hr : n%16 = 8) :
    ∃ w x y z : ℕ, 81*n = 81*w^4+x^4+y^2+z^2 :=
  cover_lane (List.range 3840) (List.range 128) 8 16777216 (by decide +kernel) n hn hr

set_option maxRecDepth 48000 in
set_option maxHeartbeats 10000000 in
private lemma lane_1 (n : ℕ) (hn : n/16 < 16777216) (hr : n%16 = 1) :
    ∃ w x y z : ℕ, 81*n = 81*w^4+x^4+y^2+z^2 :=
  cover_lane (List.range 2304) (List.range 128) 1 16777216 (by decide +kernel) n hn hr

set_option maxRecDepth 48000 in
set_option maxHeartbeats 10000000 in
private lemma lane_2 (n : ℕ) (hn : n/16 < 16777216) (hr : n%16 = 2) :
    ∃ w x y z : ℕ, 81*n = 81*w^4+x^4+y^2+z^2 :=
  cover_lane (List.range 2048) (List.range 128) 2 16777216 (by decide +kernel) n hn hr

set_option maxRecDepth 48000 in
set_option maxHeartbeats 10000000 in
private lemma lane_3 (n : ℕ) (hn : n/16 < 16777216) (hr : n%16 = 3) :
    ∃ w x y z : ℕ, 81*n = 81*w^4+x^4+y^2+z^2 :=
  cover_lane (List.range 2048) (List.range 128) 3 16777216 (by decide +kernel) n hn hr

set_option maxRecDepth 48000 in
set_option maxHeartbeats 10000000 in
private lemma lane_4 (n : ℕ) (hn : n/16 < 16777216) (hr : n%16 = 4) :
    ∃ w x y z : ℕ, 81*n = 81*w^4+x^4+y^2+z^2 :=
  cover_lane (List.range 2048) (List.range 128) 4 16777216 (by decide +kernel) n hn hr

set_option maxRecDepth 48000 in
set_option maxHeartbeats 10000000 in
private lemma lane_7 (n : ℕ) (hn : n/16 < 16777216) (hr : n%16 = 7) :
    ∃ w x y z : ℕ, 81*n = 81*w^4+x^4+y^2+z^2 :=
  cover_lane (List.range 3136) (List.range 128) 7 16777216 (by decide +kernel) n hn hr

set_option maxRecDepth 48000 in
set_option maxHeartbeats 10000000 in
private lemma lane_5 (n : ℕ) (hn : n/16 < 16777216) (hr : n%16 = 5) :
    ∃ w x y z : ℕ, 81*n = 81*w^4+x^4+y^2+z^2 :=
  cover_lane (List.range 2048) (List.range 128) 5 16777216 (by decide +kernel) n hn hr

set_option maxRecDepth 48000 in
set_option maxHeartbeats 10000000 in
private lemma lane_6 (n : ℕ) (hn : n/16 < 16777216) (hr : n%16 = 6) :
    ∃ w x y z : ℕ, 81*n = 81*w^4+x^4+y^2+z^2 :=
  cover_lane (List.range 2048) (List.range 128) 6 16777216 (by decide +kernel) n hn hr

set_option maxRecDepth 48000 in
set_option maxHeartbeats 10000000 in
private lemma lane_9 (n : ℕ) (hn : n/16 < 16777216) (hr : n%16 = 9) :
    ∃ w x y z : ℕ, 81*n = 81*w^4+x^4+y^2+z^2 :=
  cover_lane (List.range 2048) (List.range 128) 9 16777216 (by decide +kernel) n hn hr

set_option maxRecDepth 48000 in
set_option maxHeartbeats 10000000 in
private lemma lane_12 (n : ℕ) (hn : n/16 < 16777216) (hr : n%16 = 12) :
    ∃ w x y z : ℕ, 81*n = 81*w^4+x^4+y^2+z^2 :=
  cover_lane (List.range 3136) (List.range 128) 12 16777216 (by decide +kernel) n hn hr

set_option maxRecDepth 48000 in
set_option maxHeartbeats 10000000 in
private lemma lane_10 (n : ℕ) (hn : n/16 < 16777216) (hr : n%16 = 10) :
    ∃ w x y z : ℕ, 81*n = 81*w^4+x^4+y^2+z^2 :=
  cover_lane (List.range 2048) (List.range 128) 10 16777216 (by decide +kernel) n hn hr

set_option maxRecDepth 48000 in
set_option maxHeartbeats 10000000 in
private lemma lane_11 (n : ℕ) (hn : n/16 < 16777216) (hr : n%16 = 11) :
    ∃ w x y z : ℕ, 81*n = 81*w^4+x^4+y^2+z^2 :=
  cover_lane (List.range 2048) (List.range 128) 11 16777216 (by decide +kernel) n hn hr

set_option maxRecDepth 48000 in
set_option maxHeartbeats 10000000 in
private lemma lane_13 (n : ℕ) (hn : n/16 < 16777216) (hr : n%16 = 13) :
    ∃ w x y z : ℕ, 81*n = 81*w^4+x^4+y^2+z^2 :=
  cover_lane (List.range 3136) (List.range 128) 13 16777216 (by decide +kernel) n hn hr

set_option maxRecDepth 48000 in
set_option maxHeartbeats 10000000 in
private lemma lane_14 (n : ℕ) (hn : n/16 < 16777216) (hr : n%16 = 14) :
    ∃ w x y z : ℕ, 81*n = 81*w^4+x^4+y^2+z^2 :=
  cover_lane (List.range 2048) (List.range 128) 14 16777216 (by decide +kernel) n hn hr

set_option maxRecDepth 48000 in
set_option maxHeartbeats 10000000 in
private lemma lane_15 (n : ℕ) (hn : n/16 < 16777216) (hr : n%16 = 15) :
    ∃ w x y z : ℕ, 81*n = 81*w^4+x^4+y^2+z^2 :=
  cover_lane (List.range 3136) (List.range 128) 15 16777216 (by decide +kernel) n hn hr

private lemma bounded (n : ℕ) (hn : n < 268435456) (hr : n%16 ≠ 0) :
    ∃ w x y z : ℕ, 81*n = 81*w^4+x^4+y^2+z^2 := by
  have hk : n / 16 < 16777216 := by omega
  have hrs : ∃ r : Fin 16, r.val = n%16 := ⟨⟨n%16,by omega⟩,rfl⟩
  obtain ⟨r',hr'⟩ := hrs
  fin_cases r'
  · exact False.elim (hr hr'.symm)
  · exact lane_1 n hk hr'.symm
  · exact lane_2 n hk hr'.symm
  · exact lane_3 n hk hr'.symm
  · exact lane_4 n hk hr'.symm
  · exact lane_5 n hk hr'.symm
  · exact lane_6 n hk hr'.symm
  · exact lane_7 n hk hr'.symm
  · exact lane_8 n hk hr'.symm
  · exact lane_9 n hk hr'.symm
  · exact lane_10 n hk hr'.symm
  · exact lane_11 n hk hr'.symm
  · exact lane_12 n hk hr'.symm
  · exact lane_13 n hk hr'.symm
  · exact lane_14 n hk hr'.symm
  · exact lane_15 n hk hr'.symm

open Finset

private lemma fourth_root {b x p : ℕ} (pp : p.Prime) (pm : p % 4 = 3)
    (hx : x < p) (e : x^4 ≡ b [MOD p]) :
    let z := (b : ZMod p)
    let a := z^((p/4+1)^2)
    a^4 = z ∧ x ∈ ({a.val, (-a).val} : Finset ℕ) := by
  let _ : Fact p.Prime := ⟨pp⟩
  intro z a
  have h : z = (x:ZMod p)^4 := by
    rw [← Nat.cast_pow]
    exact ((ZMod.natCast_eq_natCast_iff _ _ p).mpr e).symm
  have f (u : ZMod p) : (u^4)^(p/4+1) = u^2 := by
    rw [← pow_mul,show 4*(p/4+1) = p+1 by omega,pow_succ,ZMod.pow_card,pow_two]
  have h2 : a^2 = (x:ZMod p)^2 := by
    change (z^((p/4+1)^2))^2 = _
    rw [h, pow_two (p/4+1),pow_mul, f, ← pow_mul, mul_comm,
      pow_mul, ← pow_mul (x:ZMod p) 2 2, show 2*2 = 4 by decide, f]
  have hv : (x:ZMod p).val = x := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx]
  constructor
  · rw [show 4=2*2 by decide, pow_mul,h2,← pow_mul,h]
  · simp only [Finset.mem_insert,Finset.mem_singleton]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with hh|hh
    · left; rw [hh,hv]
    · right; rw [hh,neg_neg,hv]

private lemma first_prime (a : ℕ) (h : ¬ ∃ x y : ℕ, a = x^2 + y^2) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ a ∧ Odd (padicValNat p a) := by
  rw [Nat.eq_sq_add_sq_iff] at h
  push Not at h
  obtain ⟨p,hp,h4,ho⟩ := h
  exact ⟨p, Nat.prime_of_mem_primeFactors hp, h4, Nat.dvd_of_mem_primeFactors hp,
    Nat.not_even_iff_odd.mp ho⟩

private lemma bad_pair (a : ℕ) (ha : a%4 = 1) (h : ¬ ∃ x y : ℕ, a=x^2+y^2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p%4 = 3 ∧ q%4 = 3 ∧ p*q ∣ a ∧
      Odd (padicValNat p a) ∧ Odd (padicValNat q a) := by
  obtain ⟨p,hp,hp4,hpa,hpo⟩ := first_prime a h
  have : Fact p.Prime := ⟨hp⟩
  let e := padicValNat p a
  have hn : a ≠ 0 := by omega
  obtain ⟨b,hb⟩ := (pow_padicValNat_dvd (n := a) (p := p) : p^e ∣ a)
  have hp0 : p^e ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hb0 : b ≠ 0 := by intro he; rw [he, mul_zero] at hb; contradiction
  have hbc : ¬ p ∣ b := by
    have hu : padicValNat p (p^e * b) = e := congrArg (padicValNat p) hb.symm
    rw [padicValNat.mul hp0 hb0, padicValNat.pow, padicValNat.self hp.one_lt, mul_one] at hu
    have he : padicValNat p b = 0 := by omega
    exact (padicValNat.eq_zero_iff.mp he).resolve_left hp.ne_one |>.resolve_left hb0
  have hb4 : b%4 = 3 := by
    have he : p^e%4 = 3 := by
      obtain ⟨t, ht⟩ : Odd e := hpo
      rw [ht, pow_succ, pow_mul]
      have hs : p^2 ≡ 1 [MOD 4] := by rw [Nat.ModEq, Nat.pow_mod, hp4]
      exact ((hs.pow t).mul (show p ≡ 3 [MOD 4] from hp4)).trans
        (by simp only [one_pow, one_mul]; exact Nat.ModEq.refl _)
    rw [hb, Nat.mul_mod, he] at ha
    omega
  have hbne : ¬ ∃ x y : ℕ, b = x^2 + y^2 := by
    rintro ⟨x,y,hxy⟩
    have hs (z : ℕ) : z^2%4 = 0 ∨ z^2%4 = 1 := by
      rw [Nat.pow_mod]
      have : z%4 < 4 := Nat.mod_lt _ (by decide)
      interval_cases z%4 <;> decide
    rw [hxy, Nat.add_mod] at hb4
    have := hs x
    have := hs y
    omega
  obtain ⟨q,hq,hq4,hqb,hqo⟩ := first_prime b hbne
  have hneq : p ≠ q := by rintro rfl; contradiction
  have hqa : q ∣ a := by rw [hb]; exact dvd_mul_of_dvd_right hqb _
  have ho : Odd (padicValNat q a) := by
    have : Fact q.Prime := ⟨hq⟩
    have hqp : ¬ q ∣ p := (Nat.coprime_primes hq hp).mpr (Ne.symm hneq) |>
      hq.coprime_iff_not_dvd.mp
    rw [hb, padicValNat.mul hp0 hb0, padicValNat.pow,
      padicValNat.eq_zero_of_not_dvd hqp, mul_zero, zero_add]
    exact hqo
  have hdiv := ((Nat.coprime_primes hp hq).mpr hneq).mul_dvd_of_dvd_of_dvd hpa hqa
  rcases lt_or_gt_of_ne hneq with lt | gt
  · exact ⟨p,q,hp,hq,lt,hp4,hq4,hdiv,hpo,ho⟩
  · exact ⟨q,p,hq,hp,gt,hq4,hp4,by rw [mul_comm]; exact hdiv,ho,hpo⟩

private lemma small_obstruction (r : ℕ)
    (res : r%4=1 ∨ r%8=2 ∨ r%16=4 ∨ r%32=8)
    (h : ¬ ∃ a b : ℕ, r=a^2+b^2) :
    ∃ p : ℕ, p.Prime ∧ p%4=3 ∧ p ∣ r ∧ p*p < r := by
  obtain ⟨d,u,hd,hu,hr⟩ : ∃ d u : ℕ, (∃ a b : ℕ, d=a^2+b^2) ∧ u%4=1 ∧ r=d*u := by
    rcases res with h1|h2|h4|h8
    · exact ⟨1,r,⟨1,0,by decide⟩,h1,by omega⟩
    · exact ⟨2,r/2,⟨1,1,by decide⟩,by omega,by omega⟩
    · exact ⟨4,r/4,⟨2,0,by decide⟩,by omega,by omega⟩
    · exact ⟨8,r/8,⟨2,2,by decide⟩,by omega,by omega⟩
  obtain ⟨a,b,hd⟩ := hd
  have notu : ¬ ∃ x y : ℕ, u=x^2+y^2 := by
    rintro ⟨x,y,hxy⟩
    exact h (hr ▸ Nat.sq_add_sq_mul hd hxy)
  obtain ⟨p,q,hp,_,hlt,hpm,_,pq,_⟩ := bad_pair u hu notu
  have dvr : p*q ∣ r := dvd_trans pq (by rw [hr]; exact dvd_mul_left u d)
  exact ⟨p,hp,hpm,dvd_trans (dvd_mul_right p q) dvr,
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt hp.pos)
      (Nat.le_of_dvd (by omega) dvr)⟩

private lemma sifted_cover (S : Finset (ℕ × ℕ)) (M H : Finset ℕ)
    (A B : ℕ → Finset (ℕ × ℕ))
    (small : 5 * (∑ p ∈ M, (A p).card) ≤ 2 * S.card)
    (large : 5 * (∑ p ∈ H, (B p).card) < 3 * S.card) :
    ∃ a ∈ S, (∀ p ∈ M, a ∉ A p) ∧ (∀ p ∈ H, a ∉ B p) := by
  by_contra bad
  have sub : S ⊆ M.biUnion A ∪ H.biUnion B := by
    intro a ha
    by_contra h
    rw [Finset.mem_union, not_or] at h
    exact bad ⟨a,ha,fun p hp hpa => h.1 (Finset.mem_biUnion.mpr ⟨p,hp,hpa⟩),
      fun p hp hpa => h.2 (Finset.mem_biUnion.mpr ⟨p,hp,hpa⟩)⟩
  have hc : S.card ≤ (∑ p ∈ M, (A p).card) + ∑ p ∈ H, (B p).card :=
    (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le))
  omega

def H1 : Prop :=
  ∀ n : ℕ, 268435456 ≤ n → (∀ p : ℕ, p.Prime → ¬p^4 ∣ n) →
    let N := 81*n
    let K := N.sqrt.sqrt
    let R := fun a : ℕ × ℕ => N - 81*a.1^4 - a.2^4
    let S := (Icc 0 (K/3) ×ˢ Icc 1 K).filter fun a =>
      a.2%3 ≠ 0 ∧ 81*a.1^4+a.2^4 < N ∧
      ((R a)%4=1 ∨ (R a)%8=2 ∨ (R a)%16=4 ∨ (R a)%32=8) ∧
      ∀ p ∈ (R a).primeFactors, p%4=3 → K^2 < p^3
    let M := (Icc 1 K).filter fun p => p.Prime ∧ p%4=3 ∧ K^2 < p^3
    let A := fun p : ℕ => S.filter fun a => p ∣ R a
    5 * (∑ p ∈ M, (A p).card) ≤ 2 * S.card

def H2 : Prop :=
  ∀ n : ℕ, 268435456 ≤ n → (∀ p : ℕ, p.Prime → ¬p^4 ∣ n) →
    let N := 81*n
    let K := N.sqrt.sqrt
    let R := fun a : ℕ × ℕ => N - 81*a.1^4 - a.2^4
    let S := (Icc 0 (K/3) ×ˢ Icc 1 K).filter fun a =>
      a.2%3 ≠ 0 ∧ 81*a.1^4+a.2^4 < N ∧
      ((R a)%4=1 ∨ (R a)%8=2 ∨ (R a)%16=4 ∨ (R a)%32=8) ∧
      ∀ p ∈ (R a).primeFactors, p%4=3 → K^2 < p^3
    let H := (Ioc K N.sqrt).filter fun p => p.Prime ∧ p%4=3
    let B := fun p : ℕ => S ∩ (Icc 0 (K/3)).biUnion fun w =>
      let b : ZMod p := ((N - 81*w^4 : ℕ) : ZMod p)
      let v := b^((p/4+1)^2)
      if v^4 = b then ({(w,v.val),(w,(-v).val)} : Finset (ℕ × ℕ)) else ∅
    5 * (∑ p ∈ H, (B p).card) < 3 * S.card

set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → OMA.R_oeis_a350860_R1_H2_R1.H2 := by
  intro h1 h2
  have primitive_large
      {n : ℕ} (hn : 268435456 ≤ n) (hf : ∀ p : ℕ, p.Prime → ¬p^4 ∣ n) :
      ∃ w x y z : ℕ, 81*n = 81*w^4+x^4+y^2+z^2 := by
    let N := 81*n
    let K := N.sqrt.sqrt
    let R := fun a : ℕ × ℕ => N - 81*a.1^4 - a.2^4
    let S := (Icc 0 (K/3) ×ˢ Icc 1 K).filter fun a =>
      a.2%3 ≠ 0 ∧ 81*a.1^4+a.2^4 < N ∧
      ((R a)%4=1 ∨ (R a)%8=2 ∨ (R a)%16=4 ∨ (R a)%32=8) ∧
      ∀ p ∈ (R a).primeFactors, p%4=3 → K^2 < p^3
    let M := (Icc 1 K).filter fun p => p.Prime ∧ p%4=3 ∧ K^2 < p^3
    let A := fun p : ℕ => S.filter fun a => p ∣ R a
    let H := (Ioc K N.sqrt).filter fun p => p.Prime ∧ p%4=3
    let B := fun p : ℕ => S ∩ (Icc 0 (K/3)).biUnion fun w =>
      let b : ZMod p := ((N - 81*w^4 : ℕ) : ZMod p)
      let v := b^((p/4+1)^2)
      if v^4 = b then ({(w,v.val),(w,(-v).val)} : Finset (ℕ × ℕ)) else ∅
    obtain ⟨⟨w,x⟩,mem,med,high⟩ :=
      sifted_cover S M H A B (h1 n hn hf) (h2 n hn hf)
    obtain ⟨inbox,_,lt,res,pre⟩ := mem_filter.mp mem
    obtain ⟨hw,hx⟩ := mem_product.mp inbox
    change 81*w^4+x^4 < N at lt
    by_cases h : ∃ y z : ℕ, R (w,x) = y^2+z^2
    · obtain ⟨y,z,h⟩ := h
      change N - 81*w^4 - x^4 = y^2+z^2 at h
      exact ⟨w,x,y,z,by change N = _; omega⟩
    obtain ⟨p,hp,hp4,hpr,hsq⟩ := small_obstruction _ res h
    have pos : 0 < R (w,x) := lt_of_le_of_lt (Nat.zero_le _) hsq
    have cut : K^2 < p^3 := pre p (Nat.mem_primeFactors.mpr ⟨hp,hpr,pos.ne'⟩) hp4
    exfalso
    rcases le_or_gt p K with hpk|hpk
    · apply med p (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,hpk⟩,hp,hp4,cut⟩)
      exact mem_filter.mpr ⟨mem,hpr⟩
    · have pp : p ≤ N.sqrt := Nat.le_sqrt.mpr (hsq.le.trans
        ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
      apply high p (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpk,pp⟩,hp,hp4⟩)
      refine mem_inter.mpr ⟨mem, mem_biUnion.mpr ⟨w,hw,?_⟩⟩
      have eq : x^4 ≡ N - 81*w^4 [MOD p] :=
        (Nat.modEq_iff_dvd' (by omega : x^4 ≤ N - 81*w^4)).mpr hpr
      obtain ⟨ht,he⟩ := fourth_root hp hp4 ((mem_Icc.mp hx).2.trans_lt hpk) eq
      rw [if_pos ht]
      simp only [mem_insert,mem_singleton,Prod.mk.injEq,true_and] at he ⊢
      exact he
  have all (n : ℕ) : ∃ w x y z : ℕ, 81*n = 81*w^4+x^4+y^2+z^2 := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n = 0
      · exact ⟨0,0,0,0,by rw [hn]; decide⟩
      by_cases pure : ∀ p : ℕ, p.Prime → ¬p^4 ∣ n
      · rcases lt_or_ge n 268435456 with small|large
        · exact bounded n small (fun h => pure 2 Nat.prime_two (Nat.dvd_iff_mod_eq_zero.mpr h))
        · exact primitive_large large pure
      push Not at pure
      obtain ⟨p,hp,m,h⟩ := pure
      have hm : 0 < m := by
        by_contra! he
        have : m=0 := by omega
        rw [this,mul_zero] at h
        contradiction
      obtain ⟨w,x,y,z,eq⟩ := ih m (h ▸ lt_mul_of_one_lt_left hm
        (Nat.one_lt_pow (by decide) hp.one_lt))
      refine ⟨p*w,p*x,p^2*y,p^2*z,?_⟩
      rw [h,show 81*(p^4*m) = p^4*(81*m) by ring,eq]
      ring
  exact fun n _ => all n

end OMA.R_oeis_a350860_R1_H2_R1_H2_R1

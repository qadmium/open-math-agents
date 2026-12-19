import OMAReductions.R_OeisA160324_conjecture4_R1_H1_R1

-- Reduction OeisA160324.conjecture4.R1.H1.R1.H3.R1 of step OeisA160324.conjecture4.R1.H1.R1.H3
-- Credit: @qadmium

namespace OMA.R_OeisA160324_conjecture4_R1_H1_R1_H3_R1

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4ba5ff8d55d6ff16a37a31196bba7e71c10989a/proofs/mo-98278.lean#L1093-L1130 (via LTS Wiki)
private theorem thue_pigeonhole {p : ℕ} (hp_pos : 0 < p) (u : ℤ) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ |x| ≤ (Nat.sqrt (2*p) : ℤ) ∧ |y| ≤ (Nat.sqrt (p/2) : ℤ) ∧
      (p : ℤ) ∣ (x - u * y) := by
  set a := Nat.sqrt (2*p)
  set b := Nat.sqrt (p/2)
  have ha : 2*p < (a+1)*(a+1) := Nat.lt_succ_sqrt _
  have hb : p/2 < (b+1)*(b+1) := Nat.lt_succ_sqrt _
  have hp : p < 2*((b+1)*(b+1)) := by omega
  have hlt : p < (a+1)*(b+1) := by
    have hmul := Nat.mul_lt_mul_of_lt_of_lt ha hp
    by_contra! hh
    have hc := Nat.mul_le_mul hh hh
    nlinarith only [hmul, hc]
  let I := Finset.range (a+1)
  let J := Finset.range (b+1)
  have hcard : p < (I ×ˢ J).card := by
    simpa only [I, J, card_product, card_range] using hlt
  let f : ℕ × ℕ → Fin p := fun q =>
    ⟨(((q.1 : ℤ) - u * (q.2 : ℤ)).emod (p : ℤ)).toNat, by
      have hpz : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos
      have hnn := Int.emod_nonneg ((q.1 : ℤ) - u * (q.2 : ℤ)) hpz.ne'
      have hlt := Int.emod_lt_of_pos ((q.1 : ℤ) - u * (q.2 : ℤ)) hpz
      exact (Int.toNat_lt hnn).mpr hlt⟩
  have hcard' : (Finset.univ : Finset (Fin p)).card < (I ×ˢ J).card := by simpa using hcard
  obtain ⟨q₁, hq₁, q₂, hq₂, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard' (f := f) fun _ _ => mem_univ _
  simp only [I, J, mem_product, mem_range] at hq₁ hq₂
  refine ⟨(q₁.1 : ℤ) - (q₂.1 : ℤ), (q₁.2 : ℤ) - (q₂.2 : ℤ), ?_, ?_, ?_, ?_⟩
  · by_contra h
    apply hne
    ext <;> omega
  · rw [abs_le]; constructor <;> omega
  · rw [abs_le]; constructor <;> omega
  · have hpz : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos
    have hval : (((q₁.1 : ℤ) - u * (q₁.2 : ℤ)) % (p : ℤ)).toNat =
        (((q₂.1 : ℤ) - u * (q₂.2 : ℤ)) % (p : ℤ)).toNat := by
      exact congrArg Fin.val hfeq
    have hn1 := Int.emod_nonneg ((q₁.1 : ℤ) - u * (q₁.2 : ℤ)) hpz.ne'
    have hn2 := Int.emod_nonneg ((q₂.1 : ℤ) - u * (q₂.2 : ℤ)) hpz.ne'
    have hmod : ((q₁.1 : ℤ) - u * (q₁.2 : ℤ)) % (p : ℤ) =
        ((q₂.1 : ℤ) - u * (q₂.2 : ℤ)) % (p : ℤ) := by
      have := congrArg (fun n : ℕ => (n : ℤ)) hval
      rwa [Int.toNat_of_nonneg hn1, Int.toNat_of_nonneg hn2] at this
    have hdvd : (p : ℤ) ∣ (((q₁.1 : ℤ) - u * (q₁.2 : ℤ)) - ((q₂.1 : ℤ) - u * (q₂.2 : ℤ))) := by
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, hmod, sub_self, Int.zero_emod]
    convert hdvd using 1; ring

private lemma sq_three (a : ℤ) : a^2%3 = if a%3=0 then 0 else 1 := by
  have e : a^2%3=(a%3)^2%3 := by simpa only [pow_two] using Int.mul_emod a a 3
  rw [e]
  have lo : 0 ≤ a%3 := by omega
  have hi : a%3 < 3 := by omega
  interval_cases a%3 <;> decide

lemma split_three (p : ℕ) (hp6 : p%6=1) (u : ℤ) (hu : (p:ℤ) ∣ u^2+3) :
    ∃ a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ (p:ℤ) = a^2+3*b^2 := by
  obtain ⟨x,y,ne,hx,hy,he⟩ := thue_pigeonhole (p:=p) (by omega) u
  have hd : (p:ℤ) ∣ x^2+3*y^2 := by
    rw [show x^2+3*y^2=(x-u*y)*(x+u*y)+(u^2+3)*y^2 by ring]
    exact dvd_add (dvd_mul_of_dvd_left he _) (dvd_mul_of_dvd_left hu _)
  obtain ⟨k,hk⟩ := hd
  have bound (z : ℤ) (m : ℕ) (hz : |z| ≤ (m.sqrt:ℤ)) : z^2 ≤ (m:ℤ) := by
    have he : (m.sqrt:ℤ)^2 ≤ (m:ℤ) := by exact_mod_cast Nat.sqrt_le' m
    rw [← sq_abs]
    exact le_trans (pow_le_pow_left₀ (abs_nonneg z) hz _) he
  have hh := bound x (2*p) hx
  have hl := bound y (p/2) hy
  push_cast at hh
  have hp : (0:ℤ)<p := by omega
  have hl' : 2*y^2 ≤ (p:ℤ) := by omega
  have hk0 : 0 < k := by
    by_contra! hn
    have bad := mul_nonpos_of_nonneg_of_nonpos hp.le hn
    rcases ne with e|e
    · linarith [sq_pos_of_ne_zero e,sq_nonneg y]
    · linarith [sq_pos_of_ne_zero e,sq_nonneg x]
  have hk1 : k ≤ 3 := by
    by_contra! hn
    have ht := mul_le_mul_of_nonneg_left (show (4:ℤ) ≤ k by omega) hp.le
    linarith
  have sx := sq_three x
  interval_cases k
  · exact ⟨|x|,|y|,abs_nonneg _,abs_nonneg _,by rw [sq_abs,sq_abs]; linarith⟩
  · split_ifs at sx <;> omega
  · have ex : x = 3*(x/3) := by split_ifs at sx <;> omega
    rw [ex] at hk
    exact ⟨|y|,|x/3|,abs_nonneg _,abs_nonneg _,by rw [sq_abs,sq_abs]; linarith⟩

lemma squareEight (x : ℤ) :
    x^2%8 = if x%2=1 then 1 else if x%4=2 then 4 else 0 := by
  have e : x^2%8=(x%8)^2%8 := by simpa only [pow_two] using Int.mul_emod x x 8
  rw [e,show x%2=x%8%2 by omega,show x%4=x%8%4 by omega]
  have lo : 0 ≤ x%8 := by omega
  have hi : x%8 < 8 := by omega
  interval_cases x%8 <;> decide

set_option maxHeartbeats 3600000 in
lemma six_sectors (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : (a^2+3*b^2)%6=1) :
    ∃ u v : ℤ, -1 ≤ u ∧ u%6=5 ∧ -1 ≤ v ∧ v%4=3 ∧ u^2+3*v^2 = 4*3367*(a^2+3*b^2) := by
  have ha3 : a%3≠0 := by
    have h1 := sq_three a
    split_ifs at h1 <;> omega
  have hp : (a+b)%2=1 := by
    have h1 := squareEight a
    have h2 := squareEight b
    split_ifs at h1 h2 <;> omega
  clear h
  by_cases r : a%3 = 1
  · by_cases d : (a-b)%4 = 1
    · by_cases side : 129*b ≤ 89*a
      · exact ⟨89*a-129*b,43*a+89*b,by omega,by omega,by omega,by omega,by ring⟩
      · exact ⟨201*b-a,67*a+b,by omega,by omega,by omega,by omega,by ring⟩
    by_cases s : (a+b)%4 = 3
    · by_cases side : 99*b ≤ 101*a
      · exact ⟨101*a-99*b,33*a+101*b,by omega,by omega,by omega,by omega,by ring⟩
      · exact ⟨171*b-61*a,57*a+61*b,by omega,by omega,by omega,by omega,by ring⟩
    · by_cases side : 89*b ≤ 43*a
      · exact ⟨89*a+129*b,43*a-89*b,by omega,by omega,by omega,by omega,by ring⟩
      · exact ⟨177*b-55*a,59*a+55*b,by omega,by omega,by omega,by omega,by ring⟩
  · by_cases d : (a-b)%4 = 1
    · by_cases side : 69*b ≤ 109*a
      · exact ⟨109*a-69*b,23*a+109*b,by omega,by omega,by omega,by omega,by ring⟩
      · exact ⟨61*a+171*b,61*b-57*a,by omega,by omega,by omega,by omega,by ring⟩
    by_cases s : (a+b)%4 = 3
    · by_cases side : 27*b ≤ 115*a
      · exact ⟨115*a-27*b,9*a+115*b,by omega,by omega,by omega,by omega,by ring⟩
      · exact ⟨55*a+177*b,55*b-59*a,by omega,by omega,by omega,by omega,by ring⟩
    · by_cases side : b ≤ 67*a
      · exact ⟨a+201*b,67*a-b,by omega,by omega,by omega,by omega,by ring⟩
      · exact ⟨55*a+177*b,55*b-59*a,by omega,by omega,by omega,by omega,by ring⟩

lemma multiplier (n x m : ℕ) (h : 6*n+1=6*x^2+3367*m)
    (hr : ∃ r : ℤ, (m:ℤ) ∣ r^2+3) :
    ∃ u v : ℤ, -1 ≤ u ∧ u%6=5 ∧ -1 ≤ v ∧ v%4=3 ∧
      24*(n:ℤ)+4 = 24*(x:ℤ)^2+u^2+3*v^2 := by
  obtain ⟨r,hr⟩ := hr
  have hm : m%6=1 := by omega
  obtain ⟨a,b,ha,hb,he⟩ := split_three m hm r hr
  obtain ⟨u,v,hu,hu6,hv,hv4,heq⟩ := six_sectors a b ha hb (by rw [← he]; omega)
  refine ⟨u,v,hu,hu6,hv,hv4,?_⟩
  zify at h
  linarith

private lemma shifted (s : List ℕ) (f : ℕ → ℕ) (A : ℕ → ℕ) (r n : ℕ) (hr : r < 2)
    (h : (s.foldl (fun w i => w ||| (A ((r + f i) % 2) <<< ((f i + 1 - r) / 2))) (0:ℕ)).testBit n = true) :
    ∃ m i : ℕ, (A (m%2)).testBit (m/2) = true ∧ 2*n+r = m + f i := by
  suffices ∀ b : ℕ,
      (s.foldl (fun w i => w ||| (A ((r + f i) % 2) <<< ((f i + 1 - r) / 2))) b).testBit n = true →
      b.testBit n = true ∨ ∃ m i : ℕ, (A (m%2)).testBit (m/2) = true ∧ 2*n+r = m + f i by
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
      refine ⟨2*n+r-f i,i,?_,by omega⟩
      rw [show (2*n+r-f i)%2 = (r+f i)%2 by omega,
          show (2*n+r-f i)/2 = n-(f i+1-r)/2 by omega]
      exact ht
    · exact .inr a

set_option maxHeartbeats 1300000 in
private lemma certify_lane (s t w : List ℕ) (r M : ℕ) (h :
    let A := fun b : ℕ => if b = 0 then (1:ℕ) else 0
    let B := fun b : ℕ => s.foldl (fun v i => v |||
      (A ((b + i*(2*i-1))%2) <<< ((i*(2*i-1)+1-b)/2))) (0:ℕ)
    let B' := fun b : ℕ => if b = 0 then B 0 else B 1
    let C := fun b : ℕ => t.foldl (fun v i => v |||
      (B' ((b + i*(3*i-1)/2)%2) <<< ((i*(3*i-1)/2+1-b)/2))) (0:ℕ)
    let C' := fun b : ℕ => if b = 0 then C 0 else C 1
    let D := w.foldl (fun v i => v ||| (C' ((r+i^2)%2) <<< ((i^2+1-r)/2))) (0:ℕ)
    D % 2^M = 2^M - 1) (n : ℕ) (hn : n/2 < M) (hr : n%2=r) :
    ∃ (x : ℕ) (u v : ℤ), -1 ≤ u ∧ u%6=5 ∧ -1 ≤ v ∧ v%4=3 ∧
      24*(n:ℤ)+4 = 24*(x:ℤ)^2+u^2+3*v^2 := by
  let A := fun b : ℕ => if b = 0 then (1:ℕ) else 0
  let B := fun b : ℕ => s.foldl (fun v i => v |||
    (A ((b + i*(2*i-1))%2) <<< ((i*(2*i-1)+1-b)/2))) (0:ℕ)
  let B' := fun b : ℕ => if b = 0 then B 0 else B 1
  let C := fun b : ℕ => t.foldl (fun v i => v |||
    (B' ((b + i*(3*i-1)/2)%2) <<< ((i*(3*i-1)/2+1-b)/2))) (0:ℕ)
  let C' := fun b : ℕ => if b = 0 then C 0 else C 1
  have e := congrArg (fun w : ℕ => w.testBit (n/2)) h
  change (w.foldl (fun v i => v ||| (C' ((r+i^2)%2) <<< ((i^2+1-r)/2))) (0:ℕ) % 2^M).testBit (n/2) = (2^M-1 : ℕ).testBit (n/2) at e
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one,hn, decide_true, Bool.true_and] at e
  obtain ⟨a,x,ha,hx⟩ := shifted w (fun i => i^2) C' r (n/2) (by omega) e
  have pick (F : ℕ → ℕ) (k : ℕ) : (if k%2 = 0 then F 0 else F 1) = F (k%2) := by
    rcases show k%2=0 ∨ k%2=1 by omega with h0|h1
    · rw [h0,if_pos rfl]
    · rw [h1,if_neg (by decide : (1:ℕ)≠0)]
  change (if a%2=0 then C 0 else C 1).testBit (a/2) = true at ha
  rw [pick C a] at ha
  obtain ⟨b,y,hb,hy⟩ := shifted t (fun i => i*(3*i-1)/2) B' (a%2) (a/2) (by omega) ha
  change (if b%2=0 then B 0 else B 1).testBit (b/2) = true at hb
  rw [pick B b] at hb
  obtain ⟨c,z,hc,hz⟩ := shifted s (fun i => i*(2*i-1)) A (b%2) (b/2) (by omega) hb
  have hzero : c = 0 := by
    change (if c%2=0 then (2:ℕ)^0 else 0).testBit (c/2) = true at hc
    split_ifs at hc
    · rw [Nat.testBit_two_pow, decide_eq_true_eq] at hc
      omega
    · simp at hc
  have py : y*(3*y-1)/2*2 + y = 3*y^2 := by
    have mul : y*(3*y-1)+y=3*y^2 := by
      by_cases z0 : y=0
      · simp [z0]
      have eq : 3*y = 3*y-1+1 := by omega
      nlinarith
    have even : y*(3*y-1)%2=0 := by
      rw [Nat.mul_mod]
      have : y%2=0 ∨ (3*y-1)%2=0 := by omega
      rcases this with a|a <;> simp [a]
    omega
  have pz : z*(2*z-1)+z = 2*z^2 := by
    by_cases z0 : z=0
    · simp [z0]
    have eq : 2*z = 2*z-1+1 := by omega
    nlinarith
  have eq : 2*n+y+2*z=2*x^2+3*y^2+4*z^2 := by omega
  refine ⟨x,6*(y:ℤ)-1,4*(z:ℤ)-1,by omega,by omega,by omega,by omega,?_⟩
  zify at eq
  linarith

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32000 in
lemma finite_quadrant (n : ℕ) (hn : n < 33554432) :
    ∃ (x : ℕ) (u v : ℤ), -1 ≤ u ∧ u%6=5 ∧ -1 ≤ v ∧ v%4=3 ∧
      24*(n:ℤ)+4 = 24*(x:ℤ)^2+u^2+3*v^2 := by
  by_cases he : n%2=0
  · exact certify_lane (List.range 1300) (List.range 1300) (List.range 5793)
      0 16777216 (by decide +kernel) n (by omega) he
  · exact certify_lane (List.range 1300) (List.range 1300) (List.range 5793)
      1 16777216 (by decide +kernel) n (by omega) (by omega)

lemma moment_sign (u v : ℝ) (h : u ≤ 0 ∨ v ≤ 0) :
    let R := Real.sqrt (u^2+v^2)
    5*(u*v)*(u^2+v^2) + 5*(u*v)*R*(u+v) + 4*(u*v)^2 ≤ 0 := by
  intro R
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R^2 = u^2+v^2 := Real.sq_sqrt (by positivity)
  have h3 : 0 ≤ 3*R+2*(u+v) := by
    by_contra! hh
    have hlt : (3*R)^2 < (-(2*(u+v)))^2 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
    nlinarith [sq_nonneg (u-v)]
  have h1 : u*v*(R+(u+v)) ≤ 0 := by
    by_cases e : u*v ≤ 0
    · apply mul_nonpos_of_nonpos_of_nonneg e
      by_contra! he
      have hlt : R^2 < (-(u+v))^2 :=
        pow_lt_pow_left₀ (by linarith) hR (by decide)
      nlinarith
    have hneg : u < 0 ∧ v < 0 := by
      rcases mul_pos_iff.mp (not_le.mp e) with a|a
      · rcases h with h|h <;> linarith
      · exact a
    apply mul_nonpos_of_nonneg_of_nonpos (not_le.mp e).le
    by_contra! he
    have hlt : (-(u+v))^2 < R^2 :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
    nlinarith
  have h2 := mul_nonpos_of_nonpos_of_nonneg h1 h3
  linear_combination h2 - 3 * u*v * hR2

def H1 : Prop :=
  ∀ n : ℕ, n%49≠8 → 33554432 ≤ n →
    (¬ ∃ x m : ℕ, 6*n+1=6*x^2+3367*m ∧ ∃ r : ℤ, (m:ℤ) ∣ r^2+3) →
    let L := 24*(n:ℤ)+4
    let S := (range (n+1) ×ˢ Icc (-L) L ×ˢ Icc (-L) L).filter fun p =>
      p.2.1%6=5 ∧ p.2.2%4=3 ∧ L = 24*(p.1:ℤ)^2 + p.2.1^2 + 3*p.2.2^2
    let u := fun p : ℕ × ℤ × ℤ => (p.2.1 : ℝ)
    let v := fun p : ℕ × ℤ × ℤ => Real.sqrt 3 * (p.2.2 : ℝ)
    0 ≤ ∑ p ∈ S, (5*(u p*v p)*((u p)^2+(v p)^2) + 2*(u p*v p)^2)

def H2 : Prop :=
  ∀ n : ℕ, n%49≠8 → 33554432 ≤ n →
    (¬ ∃ x m : ℕ, 6*n+1=6*x^2+3367*m ∧ ∃ r : ℤ, (m:ℤ) ∣ r^2+3) →
    let L := 24*(n:ℤ)+4
    let S := (range (n+1) ×ˢ Icc (-L) L ×ˢ Icc (-L) L).filter fun p =>
      p.2.1%6=5 ∧ p.2.2%4=3 ∧ L = 24*(p.1:ℤ)^2 + p.2.1^2 + 3*p.2.2^2
    let u := fun p : ℕ × ℤ × ℤ => (p.2.1 : ℝ)
    let v := fun p : ℕ × ℤ × ℤ => Real.sqrt 3 * (p.2.2 : ℝ)
    0 < ∑ p ∈ S, (5*(u p*v p)*Real.sqrt ((u p)^2+(v p)^2)*(u p+v p) + 2*(u p*v p)^2)

theorem main : H1 → H2 → OMA.R_OeisA160324_conjecture4_R1_H1_R1.H3 := by
  intro he ho n hmod
  by_cases small : n < 33554432
  · exact finite_quadrant n small
  by_cases fac : ∃ x m : ℕ, 6*n+1=6*x^2+3367*m ∧ ∃ r : ℤ, (m:ℤ) ∣ r^2+3
  · obtain ⟨x,m,hm,hr⟩ := fac
    exact ⟨x,multiplier n x m hm hr⟩
  let L := 24*(n:ℤ)+4
  let S := (range (n+1) ×ˢ Icc (-L) L ×ˢ Icc (-L) L).filter fun p =>
    p.2.1%6=5 ∧ p.2.2%4=3 ∧ L = 24*(p.1:ℤ)^2 + p.2.1^2 + 3*p.2.2^2
  let u := fun p : ℕ × ℤ × ℤ => (p.2.1 : ℝ)
  let v := fun p : ℕ × ℤ × ℤ => Real.sqrt 3 * (p.2.2 : ℝ)
  have he' : 0 ≤ ∑ p ∈ S, (5*(u p*v p)*((u p)^2+(v p)^2) + 2*(u p*v p)^2) :=
    he n hmod (by omega) fac
  have ho' : 0 < ∑ p ∈ S, (5*(u p*v p)*Real.sqrt ((u p)^2+(v p)^2)*(u p+v p) +
      2*(u p*v p)^2) := ho n hmod (by omega) fac
  have hpos := add_pos_of_nonneg_of_pos he' ho'
  rw [← sum_add_distrib] at hpos
  by_contra hn
  apply hpos.not_ge
  apply sum_nonpos
  intro p hp
  obtain ⟨_,hu,hv,eq⟩ := mem_filter.mp hp
  have bad : u p ≤ 0 ∨ v p ≤ 0 := by
    by_cases h1 : p.2.1 ≤ 0
    · exact Or.inl (by dsimp [u]; exact_mod_cast h1)
    by_cases h2 : p.2.2 ≤ 0
    · exact Or.inr (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (by exact_mod_cast h2))
    exact (hn ⟨p.1,p.2.1,p.2.2,by omega,hu,by omega,hv,eq⟩).elim
  have h := moment_sign (u p) (v p) bad
  dsimp only at h
  linarith only [h]

end OMA.R_OeisA160324_conjecture4_R1_H1_R1_H3_R1

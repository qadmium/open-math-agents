import OMAReductions.R_mo_334474_R1

-- Reduction mo-334474.R1.H2.R1 of step mo-334474.R1.H2
-- Credit: @qadmium

namespace OMA.R_mo_334474_R1_H2_R1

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

lemma smooth_cover (xs ys r s : List ℕ) (M : ℕ)
    (h : let X := r.foldl (fun w i => w ||| (1 <<< (2^(i%16) * 3^(i/16))^2)) (0 : ℕ)
         let Y := s.foldl (fun w i => w ||| (X <<< (2^(i%16) * 5^(i/16))^2)) (0 : ℕ)
         let Z := xs.foldl (fun w i => w ||| (Y <<< i^2)) (0 : ℕ)
         let W := ys.foldl (fun w i => w ||| (Z <<< i^2)) (0 : ℕ)
         (W ||| 3) % 2^M = 2^M-1)
    {n : ℕ} (lo : 2 ≤ n) (hi : n < M) :
    ∃ x y a b c d : ℕ, n = x^2 + y^2 + (2^a*3^b)^2 + (2^c*5^d)^2 := by
  have he := congrArg (fun r : ℕ => r.testBit n) h
  have h3 : Nat.testBit 3 n = false := by
    change Nat.testBit (2^2-1) n = false
    simp only [Nat.testBit_two_pow_sub_one, Nat.not_lt.mpr lo, decide_false]
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_two_pow_sub_one, hi,
    h3, Bool.or_false, decide_true, Bool.true_and] at he
  obtain ⟨k,y,_,h1,e1⟩ := one_shift ys (fun i => i^2) _ _ he
  obtain ⟨l,x,_,h2,e2⟩ := one_shift xs (fun i => i^2) _ _ h1
  obtain ⟨u,c,_,h4,e3⟩ := one_shift s (fun i => (2^(i%16)*5^(i/16))^2) _ _ h2
  obtain ⟨v,a,_,h5,e4⟩ := one_shift r (fun i => (2^(i%16)*3^(i/16))^2) _ _ h4
  change (2^0 : ℕ).testBit v = true at h5
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at h5
  exact ⟨x,y,a%16,a/16,c%16,c/16,by omega⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
lemma finite_sun {n : ℕ} (lo : 2 ≤ n) (hi : n < 16777216) :
    ∃ x y a b c d : ℕ, n = x^2 + y^2 + (2^a*3^b)^2 + (2^c*5^d)^2 := by
  exact smooth_cover (List.range 2800) (List.range 3900)
    ((List.range 128).filter (fun i => decide (2^(i%16) * 3^(i/16) < 4096)))
    ((List.range 96).filter (fun i => decide (2^(i%16) * 5^(i/16) < 4096)))
    16777216 (by decide +kernel) lo hi

lemma four_lift (n : ℕ) (h : ∃ x y a b c d : ℕ, n = x^2+y^2+(2^a*3^b)^2+(2^c*5^d)^2) :
    ∃ x y a b c d : ℕ, 4*n = x^2+y^2+(2^a*3^b)^2+(2^c*5^d)^2 := by
  obtain ⟨x,y,a,b,c,d,rfl⟩ := h
  exact ⟨2*x,2*y,a+1,b,c+1,d,by simp only [pow_succ]; ring⟩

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

lemma apart (a b p i j r : ℕ) (hr : r = 3 ∨ r = 5)
    (hp : p.Prime) (hp3 : 3 < p) (hpm : p%4 = 3) (hi : i < j) (hj : j < 3)
    (hd : p ∣ (2^a*r^(b+j))^2 - (2^a*r^(b+i))^2) : False := by
  have h2 : ¬p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have h3 : ¬p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
  have h5 : ¬p ∣ 5 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega
  have h13 : ¬p ∣ 13 := by
    intro h
    have e := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).mp h
    omega
  have hn : ¬p ∣ r := by rcases hr with rfl|rfl <;> assumption
  simp only [pow_add, ← mul_assoc, mul_pow, ← Nat.mul_sub_left_distrib] at hd
  have hid : ¬ p ∣ (2^a * r^b)^2 :=
    fun h => (hp.dvd_mul.mp (hp.dvd_of_dvd_pow h)).elim
      (fun t => h2 (hp.dvd_of_dvd_pow t)) (fun t => hn (hp.dvd_of_dvd_pow t))
  rw [mul_pow] at hid
  have hm := (hp.dvd_mul.mp hd).resolve_left hid
  have hg : (r^j)^2 - (r^i)^2 ∣ 2^4 * 3^2 * 5^2 * 13 := by
    rcases hr with rfl|rfl <;> interval_cases j <;> interval_cases i <;> decide
  have h := (hp.dvd_mul.mp (hm.trans hg)).resolve_right h13
  rcases hp.dvd_mul.mp h with s|s
  · rcases hp.dvd_mul.mp s with t|t
    · exact h2 (hp.dvd_of_dvd_pow t)
    · exact h3 (hp.dvd_of_dvd_pow t)
  · exact h5 (hp.dvd_of_dvd_pow s)

lemma exists_column (n : ℕ) (hn : 16777216 ≤ n) (h4 : ¬ 4 ∣ n) :
    ∃ a c d : ℕ, (2^a * 3^4)^2 + (2^c * 5^d)^2 < n ∧
      (n - (2^c * 5^d)^2 - (2^a*3^2)^2)%4 = 1 ∧
      (¬ 3 ∣ n - (2^c * 5^d)^2 ∨
       (9 ∣ n - (2^c * 5^d)^2 ∧ ¬27 ∣ n - (2^c * 5^d)^2)) := by
  have table : ∀ t : Fin 108, ¬4 ∣ t.val →
      ∃ a c : Fin 3, ∃ d : Fin 6,
        let w := (2^c.val * 5^d.val)^2
        (2^a.val * 3^4)^2 + w < 16777216 ∧
        (108 * 16777216 + t.val - w - (2^a.val*3^2)^2)%4 = 1 ∧
        (¬3 ∣ 108 * 16777216 + t.val - w ∨
          (9 ∣ 108 * 16777216 + t.val - w ∧ ¬27 ∣ 108 * 16777216 + t.val - w)) := by
    decide +kernel
  obtain ⟨a,c,d,h⟩ := table ⟨n%108,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega)
  refine ⟨a.val,c.val,d.val, ?_⟩
  dsimp only at h
  have hle : (2^a.val*3^2)^2 ≤ (2^a.val*3^4)^2 :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by decide)) _
  omega

lemma initial_strip (n : ℕ) (hn : 16777216 ≤ n) (h4 : ¬4 ∣ n) :
    ∃ w : ℕ, ∃ (r u a b c d h : ℕ) (f : Fin 3 → ℕ),
        (r=3 ∧ u=5 ∨ r=5 ∧ u=3) ∧ h ∈ ({1,2,9,18} : Finset ℕ) ∧
        w = f 0 * f 1 * f 2 ∧ ∀ i : Fin 3, f i % 4 = 1 ∧ ¬ 3 ∣ f i ∧
          n = (2^a * r^(b + i.val))^2 + (2^c * u^d)^2 + h * f i := by
  obtain ⟨a,c,d,hl,hm,h3⟩ := exists_column n hn h4
  let h := if 3 ∣ n - (2^c * 5^d)^2 then 9 else 1
  let f := fun i : Fin 3 => (n - (2^c * 5^d)^2 - (2^a*3^(2+i.val))^2) / h
  refine ⟨_, 3, 5, a, 2, c, d, h, f, Or.inl ⟨rfl,rfl⟩, ?_, rfl, ?_⟩
  · dsimp [h]; split <;> decide
  intro i
  have hle : (2^a*3^(2+i.val))^2 ≤ (2^a*3^4)^2 :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))) _
  have hh : (2^a*3^(2+i.val))^2 % 4 = (2^a*3^2)^2 % 4 := by
    rw [pow_add, ← mul_assoc, mul_pow _ (3^i.val), Nat.mul_mod]
    have he : (3^i.val)^2 % 4 = 1 := by fin_cases i <;> decide
    rw [he, mul_one, Nat.mod_mod]
  have hh' : 27 ∣ (2^a*3^(2+i.val))^2 := by
    refine ⟨3 * (2^a*3^i.val)^2,?_⟩
    rw [pow_add]; ring
  dsimp only [f,h]
  split <;> omega

lemma split_pair {t : ℕ} {g : Fin 3 → ℕ} (ht : t = g 0 * g 1 * g 2)
    (hh : ∀ i : Fin 3, g i % 4 = 1 ∧ ¬3 ∣ g i)
    (no : ∀ i : Fin 3, ¬ ∃ x y : ℕ, g i = x^2 + y^2)
    (sep : ∀ p : ℕ, p.Prime → 3 < p → p%4 = 3 →
      ∀ i j : Fin 3, i < j → p ∣ g i → p ∣ g j → False) :
    6 ≤ (t.primeFactors.filter (fun p => 3 < p ∧ p%4 = 3)).card := by
  classical
  choose p q hp hq hlt hp4 hq4 hd _ _ using fun i => bad_pair _ (hh i).1 (no i)
  let P := fun i : Fin 3 => ({p i,q i} : Finset ℕ)
  have key (i : Fin 3) (z : ℕ) (hz : z ∈ P i) :
      z.Prime ∧ 3 < z ∧ z%4=3 ∧ z ∣ g i := by
    have hh3 := (hh i).2
    simp only [P,Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · have hd' := dvd_of_mul_right_dvd (hd i)
      have : p i ≠ 3 := fun e => hh3 (e ▸ hd')
      exact ⟨hp i, by have := hp4 i; omega, hp4 i, hd'⟩
    · have hd' := dvd_of_mul_left_dvd (hd i)
      have : q i ≠ 3 := fun e => hh3 (e ▸ hd')
      exact ⟨hq i, by have := hq4 i; omega, hq4 i, hd'⟩
  have dis : (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint P := by
    intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro z hi hj
    obtain ⟨hz,hl,hm,hd1⟩ := key i z hi
    have hd2 := (key j z hj).2.2.2
    rcases lt_or_gt_of_ne hne with e|e
    · exact sep z hz hl hm i j e hd1 hd2
    · exact sep z hz hl hm j i e hd2 hd1
  have nt : ∀ i, g i ≠ 0 := by intro i; have := (hh i).1; omega
  have ne : t ≠ 0 := by rw [ht]; exact mul_ne_zero (mul_ne_zero (nt 0) (nt 1)) (nt 2)
  have sub : Finset.univ.biUnion P ⊆ t.primeFactors.filter (fun z => 3 < z ∧ z%4=3) := by
    intro z hz
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hprime,hl,hm,hzi⟩ := key i z hi
    refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime,hzi.trans ?_,ne⟩,hl,hm⟩
    rw [ht]
    fin_cases i
    · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · exact dvd_mul_left _ _
  have hs := Finset.card_le_card sub
  have pc (i : Fin 3) : (P i).card = 2 := by simp [P,(hlt i).ne]
  rw [Finset.card_biUnion dis] at hs
  simpa only [pc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hs

lemma sun_of_strip {n w : ℕ} (hw : ∃ (r u a b c d h : ℕ) (f : Fin 3 → ℕ),
        (r=3 ∧ u=5 ∨ r=5 ∧ u=3) ∧ h ∈ ({1,2,9,18} : Finset ℕ) ∧
        w = f 0 * f 1 * f 2 ∧ ∀ i : Fin 3, f i % 4 = 1 ∧ ¬ 3 ∣ f i ∧
          n = (2^a * r^(b + i.val))^2 + (2^c * u^d)^2 + h * f i)
    (bound : (w.primeFactors.filter (fun p => 3 < p ∧ p%4 = 3)).card < 6) :
    ∃ x y a b c d : ℕ, n = x^2+y^2+(2^a*3^b)^2+(2^c*5^d)^2 := by
  obtain ⟨r,u,a,b,c,d,h,f,hru,hh,hprod,hrows⟩ := hw
  have hs : ∃ r s : ℕ, h = r^2 + s^2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl|rfl|rfl|rfl
    · exact ⟨1,0,rfl⟩
    · exact ⟨1,1,rfl⟩
    · exact ⟨3,0,rfl⟩
    · exact ⟨3,3,rfl⟩
  by_cases hit : ∃ i : Fin 3, ∃ x y : ℕ, f i = x^2+y^2
  · obtain ⟨i,x,y,eq⟩ := hit
    obtain ⟨j,s,he⟩ := hs
    obtain ⟨l,v,hu⟩ := Nat.sq_add_sq_mul he eq
    have eq' := (hrows i).2.2
    rcases hru with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨l,v,a,b+i.val,c,d,by omega⟩
    · exact ⟨l,v,c,d,a,b+i.val,by omega⟩
  apply False.elim
  apply (not_le_of_gt bound)
  refine split_pair hprod (fun i => ⟨(hrows i).1,(hrows i).2.1⟩) (not_exists.mp hit) ?_
  intro p hp hp3 hp4 i j hij hi hj
  apply apart a b p i.val j.val r (hru.imp And.left And.left) hp hp3 hp4 hij j.isLt
  have he : (2^a * r^(b+j.val))^2 - (2^a * r^(b+i.val))^2 = h*f i - h*f j := by
    have := (hrows i).2.2
    have := (hrows j).2.2
    omega
  rw [he]
  exact Nat.dvd_sub (dvd_mul_of_dvd_right hi _) (dvd_mul_of_dvd_right hj _)

lemma improve (A : ℕ → Prop) (C : ℕ → ℕ) (K : ℕ)
    (initial : ∃ w, A w)
    (step : ∀ w, A w → K < C w → ∃ v, A v ∧ C v < C w) :
    ∃ w, A w ∧ C w ≤ K := by
  classical
  have h : ∃ j, ∃ w, A w ∧ C w = j := by
    obtain ⟨w,hw⟩ := initial
    exact ⟨_,w,hw,rfl⟩
  obtain ⟨w,hw,e⟩ := Nat.find_spec h
  refine ⟨w,hw,?_⟩
  by_contra! hk
  obtain ⟨v,hv,hv'⟩ := step w hw hk
  have le : Nat.find h ≤ C v := Nat.find_min' h ⟨v,hv,rfl⟩
  omega

def H1 : Prop :=
  ∀ n : ℕ, 16777216 ≤ n → ¬4 ∣ n →
    let A := fun w : ℕ => ∃ (r u a b c d h : ℕ) (f : Fin 3 → ℕ),
        (r=3 ∧ u=5 ∨ r=5 ∧ u=3) ∧ h ∈ ({1,2,9,18} : Finset ℕ) ∧
        w = f 0 * f 1 * f 2 ∧ ∀ i : Fin 3, f i % 4 = 1 ∧ ¬ 3 ∣ f i ∧
          n = (2^a * r^(b + i.val))^2 + (2^c * u^d)^2 + h * f i
    let P := fun w : ℕ => w.primeFactors.filter (fun p => 3 < p ∧ p%4 = 3)
    let S := fun w : ℕ => ((P w).filter (fun p => p^4 ≤ n)).card
    ∀ w, A w → 6 ≤ (P w).card → 2 < S w → ∃ v, A v ∧ S v < S w

def H2 : Prop :=
  ∀ n : ℕ, 16777216 ≤ n → ¬4 ∣ n →
    let A := fun w : ℕ => ∃ (r u a b c d h : ℕ) (f : Fin 3 → ℕ),
        (r=3 ∧ u=5 ∨ r=5 ∧ u=3) ∧ h ∈ ({1,2,9,18} : Finset ℕ) ∧
        w = f 0 * f 1 * f 2 ∧ ∀ i : Fin 3, f i % 4 = 1 ∧ ¬ 3 ∣ f i ∧
          n = (2^a * r^(b + i.val))^2 + (2^c * u^d)^2 + h * f i
    let P := fun w : ℕ => w.primeFactors.filter (fun p => 3 < p ∧ p%4 = 3)
    let S := fun w : ℕ => ((P w).filter (fun p => p^4 ≤ n)).card
    let L := fun w : ℕ => ((P w).filter (fun p => ¬ p^4 ≤ n)).card
    ∀ w, A w → 6 ≤ (P w).card → S w ≤ 2 → ∃ v, (A v ∧ S v ≤ 2) ∧ L v < L w

theorem main : H1 → H2 → OMA.R_mo_334474_R1.H2 := by
  intro h₁ h₂
  suffices h : ∀ n : ℕ, 2 ≤ n →
      ∃ x y a b c d : ℕ, n = x^2+y^2+(2^a*3^b)^2+(2^c*5^d)^2 from
    fun n hn => h n (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases small : n < 16777216
    · exact finite_sun hn small
    by_cases h4 : 4 ∣ n
    · obtain ⟨m,hm⟩ := h4
      rw [hm]
      exact four_lift m (ih m (by omega) (by omega))
    let A := fun w : ℕ => ∃ (r u a b c d h : ℕ) (f : Fin 3 → ℕ),
        (r=3 ∧ u=5 ∨ r=5 ∧ u=3) ∧ h ∈ ({1,2,9,18} : Finset ℕ) ∧
        w = f 0 * f 1 * f 2 ∧ ∀ i : Fin 3, f i % 4 = 1 ∧ ¬ 3 ∣ f i ∧
          n = (2^a * r^(b + i.val))^2 + (2^c * u^d)^2 + h * f i
    let P := fun w : ℕ => w.primeFactors.filter (fun p => 3 < p ∧ p%4 = 3)
    let S := fun w : ℕ => ((P w).filter (fun p => p^4 ≤ n)).card
    let L := fun w : ℕ => ((P w).filter (fun p => ¬ p^4 ≤ n)).card
    have hn' := le_of_not_gt small
    by_contra no
    have lower : ∀ w, A w → 6 ≤ (P w).card :=
      fun w hw => le_of_not_gt fun h => no (sun_of_strip hw h)
    have ht : ∃ w, A w ∧ S w ≤ 2 :=
      improve A S 2 (initial_strip n hn' h4) (fun w hw => h₁ n hn' h4 w hw (lower w hw))
    obtain ⟨w,⟨hw,hS⟩,hL⟩ := improve (fun w => A w ∧ S w ≤ 2) L 3 ht
      (fun w hw _ => h₂ n hn' h4 w hw.1 (lower w hw.1) hw.2)
    have he : S w + L w = (P w).card :=
      Finset.card_filter_add_card_filter_not (fun p => p^4 ≤ n)
    have := lower w hw
    omega

end OMA.R_mo_334474_R1_H2_R1

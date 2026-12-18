import OMAReductions.R_oeis_a303389_R1_H2_R1

-- Reduction oeis-a303389.R1.H2.R1.H2.R1 of step oeis-a303389.R1.H2.R1.H2
-- Credit: @qadmium

namespace OMA.R_oeis_a303389_R1_H2_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a912e96b3069ab7fcc4823729553dfc8e2b0c22/reductions/mo-300962.R1.lean#L12-L17 (via LTS Wiki)
lemma double (k : ℕ) : 2*(k*(k+1)/2)=k*(k+1) := by
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd k with ⟨v,e⟩ | ⟨v,e⟩
  · exact ⟨v*(k+1),by rw [e];ring⟩
  · exact ⟨k*(v+1),by rw [e];ring⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a912e96b3069ab7fcc4823729553dfc8e2b0c22/reductions/mo-300962.R1.lean#L19-L45 (via LTS Wiki)
lemma gaussian (m : ℕ) : (∃ a b : ℕ,m=(a*(a+1)/2)+(b*(b+1)/2)) ↔ ∃ u v : ℕ, 4*m+1=u^2+v^2 := by
  constructor
  · rintro ⟨a,b,rfl⟩
    wlog order : b≤a generalizing a b
    · simpa [add_comm] using this b a (by omega)
    refine ⟨a+b+1,a-b,?_⟩
    have e : a-b+b=a := by omega
    nlinarith only [double a,double b,congrArg (fun x : ℕ => x^2) e,
      congrArg (fun x : ℕ => b*x) e]
  · rintro ⟨u,v,eq⟩
    wlog le : v≤u generalizing u v
    · exact this v u (by simpa [add_comm] using eq) (by omega)
    have oe : u%2+v%2=1 := by
      have mod := congrArg (·%2) eq
      have red (t : ℕ) : t^2%2=t%2 := by
        rw [Nat.pow_mod]; rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h]
      change (4*m+1)%2=(u^2+v^2)%2 at mod
      rw [Nat.add_mod (u^2),red u,red v] at mod
      omega
    let a := (u+v-1)/2
    let b := (u-v-1)/2
    have f : u=a+b+1 := by dsimp [a,b]; omega
    have g : a=b+v := by dsimp [a,b]; omega
    refine ⟨a,b,?_⟩
    rw [f] at eq
    rw [g] at eq ⊢
    nlinarith only [eq,double (b+v),double b]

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

lemma cofactor (N m p q r : ℕ) (hm : 0 < m) (hm' : m ≤ N)
    (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (he : m = p*q*r)
    (hbig : N < p^3)
    (hsmall : ∀ t : ℕ, t.Prime → t%4 = 3 → t^3 ≤ N → Even (padicValNat t m)) :
    r < p ∧ ∃ x y : ℕ, r = x^2+y^2 := by
  have hr0 : 0 < r := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at he; omega)
  have hrr : r^3 ≤ m ∧ r < p := by
    have hr : r < p := by
      by_contra! hr
      have h := Nat.mul_le_mul (Nat.mul_le_mul_left p hlt.le) hr
      rw [show p*p*p = p^3 by ring, ← he] at h
      omega
    refine ⟨?_,hr⟩
    rw [he, show r^3 = r*r*r by ring]
    exact Nat.mul_le_mul_right r (Nat.mul_le_mul hr.le (hr.trans hlt).le)
  refine ⟨hrr.2,Nat.eq_sq_add_sq_iff.mpr ?_⟩
  intro t ht ht4
  have ht' := Nat.prime_of_mem_primeFactors ht
  have htr := Nat.le_of_dvd hr0 (Nat.dvd_of_mem_primeFactors ht)
  have htp := lt_of_le_of_lt htr hrr.2
  have nt : ¬t ∣ p*q := by
    rw [ht'.dvd_mul, Nat.dvd_prime hp, Nat.dvd_prime hq]
    have := ht'.ne_one
    omega
  have : Fact t.Prime := ⟨ht'⟩
  have h := hsmall t ht' ht4 ((Nat.pow_le_pow_left htr 3).trans (hrr.1.trans hm'))
  rw [he, padicValNat.mul (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr0.ne',
    padicValNat.eq_zero_of_not_dvd nt, zero_add] at h
  exact h

lemma increase (n : ℕ)
    (improve : ∀ c d p q r : ℕ, 5^c+5^d ≤ n →
      4*n+1 - 4*(5^c+5^d) = p*q*r →
      p.Prime → q.Prime → p%4 = 3 → q%4 = 3 → p < q → 4*n+1 < p^3 →
      r < p → (∃ x y : ℕ, r=x^2+y^2) →
      ∃ i j : ℕ, 5^i+5^j ≤ n ∧ ∀ t : ℕ, t.Prime → t%4 = 3 → t ≤ p →
        Even (padicValNat t (4*n+1-4*(5^i+5^j))))
    (init : ∃ c d : ℕ, 5^c+5^d ≤ n ∧ ∀ t : ℕ, t.Prime → t%4 = 3 → t^3 ≤ 4*n+1 →
        Even (padicValNat t (4*n+1-4*(5^c+5^d)))) :
    ∃ c d : ℕ, 5^c+5^d ≤ n ∧ ∃ x y : ℕ, 4*n+1-4*(5^c+5^d)=x^2+y^2 := by
  suffices aux : ∀ k c d : ℕ, 5^c+5^d ≤ n →
      (∀ t : ℕ, t.Prime → t%4 = 3 → t^3 ≤ 4*n+1 ∨ t+k ≤ 4*n+1 →
        Even (padicValNat t (4*n+1-4*(5^c+5^d)))) →
      ∃ i j : ℕ, 5^i+5^j ≤ n ∧ ∃ x y : ℕ, 4*n+1-4*(5^i+5^j)=x^2+y^2 by
    obtain ⟨c,d,hc,hs⟩ := init
    apply aux (4*n+1) c d hc
    intro t ht h4 h
    rcases h with h|h
    · exact hs t ht h4 h
    · have := ht.pos
      omega
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro c d hc hs
    let m := 4*n+1-4*(5^c+5^d)
    by_cases hrep : ∃ x y : ℕ, m=x^2+y^2
    · exact ⟨c,d,hc,hrep⟩
    have hm : 0 < m := by unfold m; omega
    have hl : m ≤ 4*n+1 := Nat.sub_le _ _
    obtain ⟨p,q,hp,hq,hlt,hp4,hq4,hd,ho,_⟩ := bad_pair m (by unfold m; omega) hrep
    have hbig : ¬(p^3 ≤ 4*n+1 ∨ p+k ≤ 4*n+1) :=
      fun e => Nat.not_even_iff_odd.mpr ho (hs p hp hp4 e)
    obtain ⟨r,hr⟩ := hd
    obtain ⟨hrp,hrr⟩ := cofactor (4*n+1) m p q r hm hl hp hq hlt hr
      (by omega) (fun t ht ht4 hu => hs t ht ht4 (.inl hu))
    obtain ⟨i,j,hij,hh⟩ := improve c d p q r hc hr hp hq hp4 hq4 hlt (by omega) hrp hrr
    have hpm : p ≤ 4*n+1 := (Nat.le_of_dvd hm (show p ∣ m by rw [hr, mul_assoc]; exact dvd_mul_right _ _)).trans hl
    apply ih (4*n+1-p) (by omega) i j hij
    intro t ht ht4 ht0
    apply hh t ht ht4
    by_contra! h
    have := Nat.pow_le_pow_left h.le 3
    omega

lemma byte_and (a b x y : ℕ) (ha : a < 256) (hb : b < 256) :
    ((a + 256*x) &&& (b + 256*y)) = (a &&& b) + 256*(x &&& y) := by
  have lo : ((a + 256*x) &&& (b + 256*y)) % 256 = a &&& b := by
    rw [show 256 = 2^8 by decide, Nat.and_mod_two_pow, Nat.add_mul_mod_self_left,
      Nat.add_mul_mod_self_left, show (2:ℕ)^8 = 256 by decide, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  have hi : ((a + 256*x) &&& (b + 256*y)) / 256 = x &&& y := by
    rw [show 256 = 2^8 by decide, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.add_mul_div_left _ _ (by decide), Nat.add_mul_div_left _ _ (by decide),
      show (2:ℕ)^8 = 256 by decide, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, zero_add, zero_add]
  exact ((Nat.div_mod_unique (by decide : 0 < 256)).mp ⟨hi,lo⟩).1.symm

lemma count_bytes (s : List ℕ) (hs : s.length < 255) (f g : ℕ → Bool) :
    let pack := fun (z : ℕ → Bool) => s.foldr (fun i a => (if z i then 1 else 0) + 256*a) (0 : ℕ)
    (pack f &&& pack g) % 255 = s.countP (fun i => f i && g i) := by
  let enc (l : List ℕ) (z : ℕ → Bool) := l.foldr (fun i a => (if z i then 1 else 0) + 256*a) (0 : ℕ)
  have aux (l : List ℕ) : (enc l f &&& enc l g) ≡ l.countP (fun i => f i && g i) [MOD 255] := by
    induction l with
    | nil => simp [enc, Nat.ModEq]
    | cons i l ih =>
      change (((if f i then 1 else 0) + 256 * enc l f) &&&
        ((if g i then 1 else 0) + 256 * enc l g)) ≡ _ [MOD 255]
      rw [byte_and _ _ _ _ (by split <;> decide) (by split <;> decide),
        List.countP_cons, add_comm _ (if (f i && g i) then 1 else 0)]
      have h : (((if f i then 1 else 0) &&& (if g i then 1 else 0)) : ℕ) =
          (if (f i && g i) then 1 else 0) := by cases f i <;> cases g i <;> decide
      rw [h]
      simpa only [one_mul] using
        (Nat.ModEq.refl (n:=255) (if (f i && g i) then 1 else 0)).add
          ((show 256 ≡ 1 [MOD 255] by decide).mul ih)
  exact Eq.trans (aux s) (Nat.mod_eq_of_lt (lt_of_le_of_lt List.countP_le_length hs))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
lemma local_bound (r : ℕ) (hr : r < 651)
    (a b c d : ℕ) (ha : a < 55) (hb : b < 57) (hc : c < 253) (hd : d < 301) :
    let s := List.range 144
    let ok (i : ℕ) := let z := 4*(5^(i%12)+5^(i/12))
                      decide (r%3 ≠ z%3 ∧ r%7 ≠ z%7 ∧ r%31 ≠ z%31)
    let hit (p j i : ℕ) := (5^(i%12)+5^(12*(j/p)+i/12))%p == j%p
    18 + s.countP (fun i => ok i && hit 11 a i) + s.countP (fun i => ok i && hit 19 b i) +
      s.countP (fun i => ok i && hit 23 c i) + s.countP (fun i => ok i && hit 43 d i) ≤
      s.countP ok := by
  let s := List.range 144
  let pass (t i : ℕ) := let z := 4*(5^(i%12)+5^(i/12))
                        decide (t%3 ≠ z%3 ∧ t%7 ≠ z%7 ∧ t%31 ≠ z%31)
  let hit (p j i : ℕ) := (5^(i%12)+5^(12*(j/p)+i/12))%p == j%p
  let pack := fun (z : ℕ → Bool) => s.foldr (fun i v => (if z i then 1 else 0) + 256*v) (0 : ℕ)
  let layers (p m : ℕ) := (List.range m).map (fun j => pack (hit p j))
  let top (x : ℕ) (l : List ℕ) := l.foldr (fun y v => max ((x &&& y)%255) v) 0
  have cert : (List.range 651).all (fun i =>
      let x := pack (pass i)
      decide (18 + top x (layers 11 55) + top x (layers 19 57) +
        top x (layers 23 253) + top x (layers 43 301) ≤ x%255)) = true := by
    decide +kernel
  let x := pack (pass r)
  have le (y : ℕ) (l : List ℕ) (hy : y ∈ l) : (x &&& y)%255 ≤ top x l := by
    induction l with
    | nil => simp at hy
    | cons z l ih =>
      change _ ≤ max ((x &&& z)%255) (top x l)
      rcases List.mem_cons.mp hy with e|h
      · subst z; exact le_max_left ..
      · exact le_max_of_le_right (ih h)
  have hs : s.length < 255 := by simp [s]
  have aux (p j m : ℕ) (hj : j < m) :
      s.countP (fun i => pass r i && hit p j i) ≤ top x (layers p m) := by
    rw [← count_bytes s hs]
    exact le (pack (hit p j)) _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)
  have hx : x%255 = s.countP (pass r) := by
    simpa only [Nat.and_self, Bool.and_self] using count_bytes s hs (pass r) (pass r)
  have hc' : 18 + top x (layers 11 55) + top x (layers 19 57) +
      top x (layers 23 253) + top x (layers 43 301) ≤ x%255 :=
    of_decide_eq_true (List.all_eq_true.mp cert r (List.mem_range.mpr hr))
  rw [hx] at hc'
  exact le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_left (aux 11 a 55 ha) 18) (aux 19 b 57 hb))
    (aux 23 c 253 hc)) (aux 43 d 301 hd)) hc'

lemma cap_cover (s : List ℕ) (ok u v w z good : ℕ → Bool)
    (hc : ∀ i ∈ s, ok i → ¬u i → ¬v i → ¬w i → ¬z i → good i) :
    s.countP ok ≤ s.countP (fun i => ok i && u i) + s.countP (fun i => ok i && v i) +
      s.countP (fun i => ok i && w i) + s.countP (fun i => ok i && z i) + s.countP good := by
  induction s with
  | nil => simp
  | cons i s ih =>
    have hi := ih (fun j hj => hc j (List.mem_cons_of_mem _ hj))
    have now := hc i List.mem_cons_self
    simp only [List.countP_cons, Bool.and_eq_true]
    by_cases o : ok i
    · by_cases a : u i
      · simp only [o,a, and_self, if_true, true_and]; omega
      by_cases b : v i
      · simp only [o,b, and_self, if_true, true_and]; omega
      by_cases c : w i
      · simp only [o,c, and_self, if_true, true_and]; omega
      by_cases d : z i
      · simp only [o,d, and_self, if_true, true_and]; omega
      have := now o a b c d
      simp only [o,this, if_true,true_and]; omega
    · simp [o]; omega

lemma drop_period (p k b : ℕ) (hp : 5^(12*k) ≡ 1 [MOD p]) :
    5^(12*b) ≡ 5^(12*(b%k)) [MOD p] := by
  conv => lhs; rw [← Nat.mod_add_div b k, mul_add, ← mul_assoc, pow_add, pow_mul _ (12*k)]
  simpa only [one_pow, mul_one] using (hp.pow (b/k)).mul_left (5^(12*(b%k)))

lemma hit_mask (p k n a b : ℕ) (hp : 0 < p) (h4 : Nat.Coprime 4 p)
    (h5 : Nat.Coprime 5 p) (hk : 0 < k) (hpw : 5^(12*k) ≡ 1 [MOD p]) :
    ∃ j < p*k, ∀ i : ℕ, 5^(12*a+i%12) + 5^(12*(a+b)+i/12) ≤ n →
      p ∣ 4*n+1 - 4*(5^(12*a+i%12) + 5^(12*(a+b)+i/12)) →
      ((5^(i%12)+5^(12*(j/p)+i/12))%p == j%p) = true := by
  let x := 4 * 5^(12*a)
  let y (i : ℕ) := 5^(i%12) + 5^(12*(b%k)+i/12)
  have eq (i : ℕ) (hi : 5^(12*a+i%12) + 5^(12*(a+b)+i/12) ≤ n)
      (hd : p ∣ 4*n+1 - 4*(5^(12*a+i%12) + 5^(12*(a+b)+i/12))) :
      x * y i ≡ 4*n+1 [MOD p] := by
    have h := (Nat.modEq_iff_dvd' (by omega :
      4*(5^(12*a+i%12) + 5^(12*(a+b)+i/12)) ≤ 4*n+1)).2 hd
    rw [mul_add 12 a b, add_assoc (12*a), pow_add 5 (12*a), pow_add 5 (12*a),
      ← mul_add, ← mul_assoc, pow_add 5 (12*b)] at h
    dsimp only [y]
    rw [pow_add 5 (12*(b%k))]
    exact (((drop_period p k b hpw).symm.mul_right (5^(i/12))).add_left (5^(i%12)) |>.mul_left x).trans h
  by_cases ht : ∃ i, x * y i ≡ 4*n+1 [MOD p]
  · obtain ⟨t,ht⟩ := ht
    let r := y t % p
    have hr : r < p := Nat.mod_lt _ hp
    have hd : b%k < k := Nat.mod_lt _ hk
    refine ⟨r + p*(b%k), ?_, ?_⟩
    · have := Nat.mul_le_mul_left p hd
      rw [Nat.mul_succ] at this
      omega
    intro i hi h
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hr, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, beq_iff_eq]
    exact Nat.ModEq.cancel_left_of_coprime
      (h4.mul_left (h5.pow_left (12*a))).symm.gcd_eq_one ((eq i hi h).trans ht.symm)
  · exact ⟨0, Nat.mul_pos hp hk, fun i hi h => False.elim (ht ⟨i,eq i hi h⟩)⟩

lemma initial_gate (n a b i p : ℕ) (hp : p ∣ 651)
    (hi : 5^(12*a+i%12) + 5^(12*(a+b)+i/12) ≤ n)
    (hd : p ∣ 4*n+1 - 4*(5^(12*a+i%12) + 5^(12*(a+b)+i/12))) :
    ((4*n+1)%651)%p = (4*(5^(i%12)+5^(i/12)))%p := by
  have h := (Nat.modEq_iff_dvd' (by omega :
    4*(5^(12*a+i%12) + 5^(12*(a+b)+i/12)) ≤ 4*n+1)).2 hd
  have per (t j : ℕ) : 5^(12*t+j) ≡ 5^j [MOD p] := by
    rw [pow_add, pow_mul]
    have t1 : 5^12 ≡ 1 [MOD p] := (show 5^12 ≡ 1 [MOD 651] by decide).of_dvd hp
    simpa only [one_pow,one_mul] using (t1.pow t).mul_right (5^j)
  rw [Nat.mod_mod_of_dvd _ hp]
  exact h.symm.trans (((per a (i%12)).add (per (a+b) (i/12))).mul_left 4)

lemma block_count (n a b : ℕ) (hn : 2*5^(12*(a+b)+11) ≤ n)
    (accept : ℕ → Bool)
    (ha : ∀ i < 144,
      let z := 5^(12*a+i%12) + 5^(12*(a+b)+i/12)
      let m := 4*n+1-4*z
      z ≤ n → ¬3 ∣ m → ¬7 ∣ m → ¬11 ∣ m → ¬19 ∣ m → ¬23 ∣ m →
      ¬31 ∣ m → ¬43 ∣ m → accept i) :
    18 ≤ (List.range 144).countP accept := by
  obtain ⟨j,hj,ej⟩ := hit_mask 11 5 n a b (by decide) (by decide) (by decide)
    (by decide) (by decide)
  obtain ⟨k,hk,ek⟩ := hit_mask 19 3 n a b (by decide) (by decide) (by decide)
    (by decide) (by decide)
  obtain ⟨l,hl,el⟩ := hit_mask 23 11 n a b (by decide) (by decide) (by decide)
    (by decide) (by decide)
  obtain ⟨v,hv,ev⟩ := hit_mask 43 7 n a b (by decide) (by decide) (by decide)
    (by decide) (by decide)
  let r := (4*n+1)%651
  let ok (i : ℕ) := let z := 4*(5^(i%12)+5^(i/12))
                    decide (r%3 ≠ z%3 ∧ r%7 ≠ z%7 ∧ r%31 ≠ z%31)
  let hit (p t i : ℕ) := (5^(i%12)+5^(12*(t/p)+i/12))%p == t%p
  let s := List.range 144
  have H : 18 + s.countP (fun i => ok i && hit 11 j i) + s.countP (fun i => ok i && hit 19 k i) +
      s.countP (fun i => ok i && hit 23 l i) + s.countP (fun i => ok i && hit 43 v i) ≤ s.countP ok :=
    local_bound r (Nat.mod_lt _ (by decide)) j k l v hj hk hl hv
  have F := cap_cover s ok (hit 11 j) (hit 19 k) (hit 23 l) (hit 43 v) accept
  have B : ∀ i ∈ s, ok i → ¬hit 11 j i → ¬hit 19 k i → ¬hit 23 l i → ¬hit 43 v i → accept i := by
    intro i hsi hi nj nk nl nv
    have hi' : i < 144 := List.mem_range.mp hsi
    have h1 : 5^(12*a+i%12) ≤ 5^(12*(a+b)+11) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 5^(12*(a+b)+i/12) ≤ 5^(12*(a+b)+11) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 5^(12*a+i%12) + 5^(12*(a+b)+i/12) ≤ n := by omega
    obtain ⟨t,u,w⟩ := of_decide_eq_true hi
    apply ha i hi' h3
    · exact fun e => t (initial_gate n a b i 3 (by decide) h3 e)
    · exact fun e => u (initial_gate n a b i 7 (by decide) h3 e)
    · exact fun e => nj (ej i h3 e)
    · exact fun e => nk (ek i h3 e)
    · exact fun e => nl (el i h3 e)
    · exact fun e => w (initial_gate n a b i 31 (by decide) h3 e)
    · exact fun e => nv (ev i h3 e)
  have J := H.trans (F B)
  change 18 ≤ s.countP accept
  omega

lemma shift_ok (n c d : ℕ) (h : 5^c + 5^d ≤ n) :
    4 * (n - (5^c + 5^d)) + 1 = 4*n + 1 - 4 * (5^c + 5^d) := by omega

lemma small_primes (p : ℕ) (hp : p.Prime) (hp4 : p%4 = 3) (hl : p < 47) :
    p=3 ∨ p=7 ∨ p=11 ∨ p=19 ∨ p=23 ∨ p=31 ∨ p=43 := by
  have e : ∀ t : Fin 47, t.val.Prime → t.val%4=3 →
      t.val=3 ∨ t.val=7 ∨ t.val=11 ∨ t.val=19 ∨ t.val=23 ∨ t.val=31 ∨ t.val=43 := by decide
  exact e ⟨p,hl⟩ hp hp4

def H1 : Prop := by
  classical
  exact ∀ n : ℕ, 1000000000 < n → n%25 ≠ 6 →
    (∀ a b : ℕ, 2*5^(12*(a+b)+11) ≤ n →
      18 ≤ (List.range 144).countP (fun i =>
        let m := 4*n+1 - 4*(5^(12*a+i%12) + 5^(12*(a+b)+i/12))
        decide (¬3 ∣ m ∧ ¬7 ∣ m ∧ ¬11 ∣ m ∧ ¬19 ∣ m ∧ ¬23 ∣ m ∧ ¬31 ∣ m ∧ ¬43 ∣ m ∧
          ∃ p : ℕ, p.Prime ∧ p%4 = 3 ∧ 47 ≤ p ∧ p^3 ≤ 4*n+1 ∧ Odd (padicValNat p m)))) →
    ∃ c d : ℕ, 5^c+5^d ≤ n ∧ ∀ t : ℕ, t.Prime → t%4 = 3 → t^3 ≤ 4*n+1 →
      Even (padicValNat t (4*n+1-4*(5^c+5^d)))

def H2 : Prop :=
  ∀ n : ℕ, 1000000000 < n → n%25 ≠ 6 →
    ∀ c d p q r : ℕ, 5^c+5^d ≤ n →
      4*n+1 - 4*(5^c+5^d) = p*q*r →
      p.Prime → q.Prime → p%4 = 3 → q%4 = 3 → p < q → 4*n+1 < p^3 →
      r < p → (∃ x y : ℕ, r=x^2+y^2) →
      ∃ i j : ℕ, 5^i+5^j ≤ n ∧ ∀ t : ℕ, t.Prime → t%4 = 3 → t ≤ p →
        Even (padicValNat t (4*n+1-4*(5^i+5^j)))

theorem main : H1 → H2 → OMA.R_oeis_a303389_R1_H2_R1.H2 := by
  classical
  intro h1 h2 n hn hr
  have init : ∃ c d : ℕ, 5^c+5^d ≤ n ∧ ∀ t : ℕ, t.Prime → t%4 = 3 → t^3 ≤ 4*n+1 →
      Even (padicValNat t (4*n+1-4*(5^c+5^d))) := by
    by_contra hbad
    apply hbad
    apply h1 n hn hr
    intro a b hab
    apply block_count n a b hab
    intro i _ z rem hle h3 h7 h11 h19 h23 h31 h43
    apply decide_eq_true
    refine ⟨h3,h7,h11,h19,h23,h31,h43,?_⟩
    let m := 4*n+1 - 4*(5^(12*a+i%12) + 5^(12*(a+b)+i/12))
    have f : ¬∀ t : ℕ, t.Prime → t%4 = 3 → t^3 ≤ 4*n+1 → Even (padicValNat t m) :=
      fun h => hbad ⟨12*a+i%12,12*(a+b)+i/12,hle,h⟩
    push Not at f
    obtain ⟨p,hp,h4,hc,he⟩ := f
    refine ⟨p,hp,h4,?_,hc,Nat.not_even_iff_odd.mp he⟩
    by_contra! lt
    have hdiv : p ∣ m := by
      by_contra h
      apply he
      rw [padicValNat.eq_zero_of_not_dvd h]
      exact Even.zero
    rcases small_primes p hp h4 lt with e|e|e|e|e|e|e <;> subst p <;> contradiction
  obtain ⟨c,d,hcd,x,y,eq⟩ := increase n (h2 n hn hr) init
  obtain ⟨a,b,hab⟩ := (gaussian (n-(5^c+5^d))).mpr ⟨x,y,(shift_ok n c d hcd).trans eq⟩
  exact ⟨a,b,c,d,by omega⟩

end OMA.R_oeis_a303389_R1_H2_R1_H2_R1

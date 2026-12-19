import OMAReductions.R_OeisA281976_conjecture_R2

-- Reduction OeisA281976.conjecture.R2.H2.R1 of step OeisA281976.conjecture.R2.H2
-- Credit: @qadmium

namespace OMA.R_OeisA281976_conjecture_R2_H2_R1

private lemma one_shift {α : Type} (s : List α) (f : α → ℕ) (r n : ℕ)
    (h : (s.foldl (fun v i => v ||| (r <<< f i)) (0 : ℕ)).testBit n = true) :
    ∃ (m : ℕ) (i : α), i ∈ s ∧ r.testBit m = true ∧ n = m + f i := by
  suffices ∀ b : ℕ, (s.foldl (fun v i => v ||| (r <<< f i)) b).testBit n = true →
      b.testBit n = true ∨ ∃ (m : ℕ) (i : α), i ∈ s ∧ r.testBit m = true ∧ n = m + f i by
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

private lemma twice (z w : ℕ) :
    ∃ x y : ℕ, 2 * (z^2+w^2) = x^2 + y^2 := by
  refine ⟨z+w, ((z:ℤ)-w).natAbs, ?_⟩
  zify
  rw [sq_abs]
  ring
private lemma half_mask (N : ℕ) (xs ys ts : List ℕ) (holes : List (ℕ × ℕ × ℕ × ℕ))
    (hs : ∀ b ∈ holes, 2*b.1 = b.2.1^4+b.2.2.1^2+b.2.2.2^2)
    (h : let Z := xs.foldl (fun w i => w ||| (1 <<< i^2)) (0 : ℕ)
         let W := ys.foldl (fun w i => w ||| (Z <<< i^2)) (0 : ℕ)
         let rays := ([1, 2, 5, 26, 36, 50, 90, 145, 226, 260, 356, 626] : List ℕ).product ts
         let R := (rays.filter fun ct => decide (ct.1*ct.2^4 < 2*N ∧ ct.1*ct.2^4%2 = 0)).foldl
           (fun w ct => w ||| (W <<< (ct.1*ct.2^4/2))) (0 : ℕ)
         let J := holes.foldl (fun w b => w ||| (1 <<< b.1)) (0 : ℕ)
         (R ||| J) % 2^N = 2^N - 1)
    (m : ℕ) (hm : m < N) :
    ∃ c ∈ ([1, 2, 5, 26, 36, 50, 90, 145, 226, 260, 356, 626] : List ℕ), ∃ t z w : ℕ, 2*m = c*t^4+z^2+w^2 := by
  have he := congrArg (fun r : ℕ => r.testBit m) h
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hm,
    decide_true, Bool.true_and, Nat.testBit_or, Bool.or_eq_true] at he
  rcases he with he | he
  · let Z := xs.foldl (fun w i => w ||| (1 <<< i^2)) (0 : ℕ)
    let W := ys.foldl (fun w i => w ||| (Z <<< i^2)) (0 : ℕ)
    let rs := (([1, 2, 5, 26, 36, 50, 90, 145, 226, 260, 356, 626] : List ℕ).product ts).filter fun ct =>
      decide (ct.1*ct.2^4 < 2*N ∧ ct.1*ct.2^4%2 = 0)
    obtain ⟨l,⟨c,t⟩,hr,hw,eq⟩ := one_shift rs (fun ct => ct.1*ct.2^4/2) W m he
    have hc := (List.mem_product.mp (List.mem_filter.mp hr).1).1
    have ht : c*t^4%2 = 0 := (of_decide_eq_true (List.mem_filter.mp hr).2).2
    obtain ⟨j,w,_,hz,h2⟩ := one_shift ys (fun i => i^2) Z l hw
    obtain ⟨k,z,_,hk,h3⟩ := one_shift xs (fun i => i^2) 1 j hz
    change (2^0 : ℕ).testBit k = true at hk
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hk
    change m = l + c * t^4 / 2 at eq
    obtain ⟨x,y,hxy⟩ := twice z w
    exact ⟨c,hc,t,x,y,by omega⟩
  · obtain ⟨k,b,hb,hz,hk⟩ := one_shift holes Prod.fst 1 m he
    change (2^0 : ℕ).testBit k = true at hz
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hz
    have key := hs b hb
    exact ⟨1,by simp,b.2.1,b.2.2.1,b.2.2.2,by rw [one_mul]; omega⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private lemma even_range (n : ℕ) (he : n%2=0) (hn : n < 33554432) :
    ∃ c ∈ ([1, 2, 5, 26, 36, 50, 90, 145, 226, 260, 356, 626] : List ℕ), ∃ t z w : ℕ, n = c*t^4+z^2+w^2 := by
  have sm := half_mask 16777216 (List.range 4096) (List.range 2900) (List.range 77)
    [(7,1,2,3),
     (991,3,26,35),
     (1047,5,5,38),
     (1375,1,30,43),
     (2895,5,26,67),
     (3279,5,2,77),
     (4215,1,50,77),
     (6807,1,82,83),
     (8391,1,34,125),
     (9231,1,85,106),
     (16815,1,98,155),
     (41655,7,130,253),
     (48039,1,74,301),
     (50799,5,22,317),
     (55167,11,38,307),
     (64407,1,227,278),
     (64455,5,11,358),
     (74031,1,206,325),
     (74967,5,170,347),
     (97143,1,77,434),
     (100839,7,19,446),
     (109551,11,170,419),
     (280047,1,197,722),
     (309135,1,190,763),
     (522759,5,613,818),
     (738591,5,286,1181),
     (874671,11,74,1315),
     (897519,1,46,1339),
     (1209831,1,131,1550),
     (1254759,1,179,1574),
     (1667607,17,67,1802),
     (1679727,1,997,1538)]
    (by decide +kernel) (by decide +kernel) (n/2) (by omega)
  rwa [show 2*(n/2) = n by omega] at sm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/282fc59fa8d39ec56651e20d999d8c65147d030c/proofs/oeis-a057655.R1.H1.lean#L39-L47 (via LTS Wiki)
private lemma divSumChi4_mul {m n : ℕ} (hmn : Nat.Coprime m n) :
    (∑ d ∈ (m*n).divisors, ZMod.χ₄ d) = (∑ d ∈ m.divisors, ZMod.χ₄ d) * (∑ d ∈ n.divisors, ZMod.χ₄ d) := by
  rw [hmn.divisors_mul, Finset.sum_map]
  change ∑ p ∈ (m.divisors ×ˢ n.divisors).attach, ZMod.χ₄ ((↑(p.1.1 * p.1.2) : ZMod 4)) = _
  rw [Finset.sum_attach (s := m.divisors ×ˢ n.divisors) (f := fun p => ZMod.χ₄ (↑(p.1 * p.2) : ZMod 4)),
    Finset.sum_product, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Nat.cast_mul, map_mul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/282fc59fa8d39ec56651e20d999d8c65147d030c/proofs/oeis-a057655.R1.H1.lean#L49-L53 (via LTS Wiki)
private lemma divSumChi4_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∑ d ∈ (p^k).divisors, ZMod.χ₄ d) = ∑ j ∈ Finset.range (k + 1), (ZMod.χ₄ p) ^ j := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ZMod.χ₄ (↑(p^j) : ZMod 4) = (ZMod.χ₄ p)^j
  rw [Nat.cast_pow,map_pow]

private lemma zero_balance (r : ℕ) (h : ¬ ∃ x y : ℕ, r=x^2+y^2) :
    (∑ d ∈ r.divisors, ZMod.χ₄ d) = 0 := by
  rw [Nat.eq_sq_add_sq_iff] at h
  push Not at h
  obtain ⟨p,hp,h4,ho⟩ := h
  obtain ⟨pp,_,hr⟩ := Nat.mem_primeFactors.mp hp
  rw [← Nat.factorization_def r pp] at ho
  have ev : Even (r.factorization p + 1) := by rw [Nat.even_add_one]; exact ho
  have hm := divSumChi4_mul ((Nat.coprime_ordCompl pp hr).pow_left (r.factorization p))
  rw [Nat.ordProj_mul_ordCompl_eq_self, divSumChi4_prime_pow pp, ZMod.χ₄_nat_three_mod_four h4] at hm
  have he := geom_sum_mul (-1 : ℤ) (r.factorization p + 1)
  rw [ev.neg_one_pow] at he
  have hz : ∑ i ∈ Finset.range (r.factorization p + 1), (-1 : ℤ)^i = 0 := by omega
  rw [hm,hz,zero_mul]

private lemma hyperbola (r : ℕ) (hr : r % 4 = 1) (h : ¬ ∃ x y : ℕ, r=x^2+y^2) :
    (∑ d ∈ r.divisors with d*d < r, ZMod.χ₄ d) = 0 := by
  let f (d : ℕ) := if d*d < r then ZMod.χ₄ d else 0
  have hsum := Nat.sum_div_divisors r f
  have part : ∑ d ∈ r.divisors, ZMod.χ₄ d =
      (∑ d ∈ r.divisors, f d) + ∑ d ∈ r.divisors, f (r / d) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro d hd
    have hdv := Nat.dvd_of_mem_divisors hd
    have hd0 := Nat.pos_of_mem_divisors hd
    have prod := Nat.div_mul_cancel hdv
    have ns : r / d ≠ d := by
      intro e
      rw [e] at prod
      exact h ⟨d,0,by simpa [sq] using prod.symm⟩
    have comp : ZMod.χ₄ ((r/d : ℕ) : ZMod 4) = ZMod.χ₄ d := by
      have hh : r/d%4 = d%4 := by
        have h4 := congrArg (fun a : ℕ => a%4) prod
        change r/d*d%4 = r%4 at h4
        rw [Nat.mul_mod,hr] at h4
        have tab : ∀ x y : Fin 4, x.val * y.val % 4 = 1 → x.val = y.val := by decide
        exact tab ⟨_,Nat.mod_lt (r/d) (by decide)⟩ ⟨_,Nat.mod_lt d (by decide)⟩ h4
      rw [ZMod.χ₄_nat_eq_if_mod_four,ZMod.χ₄_nat_eq_if_mod_four,hh]
      have hp : r / d % 2 = d % 2 := by omega
      rw [hp]
    rcases lt_or_gt_of_ne ns with hl | hl
    · have hl₁ : ¬ d*d < r := by nlinarith
      have hl₂ : (r/d)*(r/d) < r := by
        have pos : 0 < r/d := Nat.div_pos (Nat.le_of_dvd (by omega) hdv) hd0
        exact (Nat.mul_lt_mul_of_pos_left hl pos).trans_eq prod
      simp only [f,if_neg hl₁,if_pos hl₂,comp,zero_add]
    · have hl₁ : d*d < r := by nlinarith
      have hl₂ : ¬ (r/d)*(r/d) < r := by nlinarith
      simp [f,hl₁,hl₂]
  rw [zero_balance r h,hsum] at part
  rw [Finset.sum_filter]
  change r.divisors.sum f = 0
  exact (mul_eq_zero.mp (show (2:ℤ) * r.divisors.sum f = 0 by rw [two_mul]; exact part.symm)).resolve_left (by decide)

private lemma short_bound (r L : ℕ) (hL : 0 < L) (hr : r % 4 = 1)
    (h : ¬ ∃ x y : ℕ, r=x^2+y^2) :
    ((r.divisors.filter fun d => d*d < r ∧ (L+4)*(d*d) < L*r).sum fun d => ZMod.χ₄ d) ≤ (((Finset.Icc 1 (r.sqrt / L)).filter fun j =>
      let a := (r+4*j^2).sqrt
      a^2 = r + 4*j^2 ∧ (L+2)*j ≤ a ∧ a%4 = (3 + 2*j)%4).card : ℤ) := by
  let D := r.divisors.filter fun d => d*d < r
  let A := D.filter fun d => (L+4)*(d*d) < L*r
  let B := D.filter fun d => ¬ (L+4)*(d*d) < L*r
  let J := B.filter fun d => d%4 = 3
  let P := (Finset.Icc 1 (r.sqrt / L)).filter fun j =>
    let a := (r+4*j^2).sqrt
    a^2 = r + 4*j^2 ∧ (L+2)*j ≤ a ∧ a%4 = (3 + 2*j)%4
  have split : (∑ d ∈ A, ZMod.χ₄ d) + (∑ d ∈ B, ZMod.χ₄ d) = 0 :=
    (Finset.sum_filter_add_sum_filter_not D _ (fun d => ZMod.χ₄ d)).trans (hyperbola r hr h)
  have below : -(J.card : ℤ) ≤ ∑ d ∈ B, ZMod.χ₄ d := by
    calc
      _ = ∑ d ∈ B, (if d%4 = 3 then (-1:ℤ) else 0) := by
        rw [← Finset.sum_filter]
        change -(J.card : ℤ) = ∑ _d ∈ J, (-1:ℤ)
        simp
      _ ≤ _ := by
        refine Finset.sum_le_sum fun d _ => ?_
        rw [ZMod.χ₄_nat_eq_if_mod_four]
        split_ifs <;> omega
  have count : J.card ≤ P.card := by
    have lift (d : ℕ) (hd : d ∈ J) :
        ∃ j ∈ P, r=d*(d+4*j) := by
      obtain ⟨hh,h3⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd',hok⟩ := Finset.mem_filter.mp hh
      obtain ⟨hdiv,hs⟩ := Finset.mem_filter.mp hd'
      have pos := Nat.pos_of_mem_divisors hdiv
      have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdiv)
      have hdlt : d < r/d := lt_of_mul_lt_mul_left (hs.trans_eq he.symm) (by omega)
      have hc : r/d%4=3 := by
        have h4 := congrArg (fun s : ℕ => s%4) he
        change d*(r/d)%4 = r%4 at h4
        rw [Nat.mul_mod,h3,hr] at h4
        omega
      let j := (r/d-d)/4
      have eq : r=d*(d+4*j) := by rw [show d+4*j=r/d by dsimp [j]; omega, he]
      have bj : j*L ≤ d := by
        by_contra! hgt
        apply hok
        conv_rhs => rw [eq]
        nlinarith only [Nat.mul_lt_mul_of_pos_left hgt pos]
      have hsqrt : (r+4*j^2).sqrt = d+2*j := by
        rw [show r+4*j^2=(d+2*j)^2 by rw [eq]; ring, Nat.sqrt_eq']
      refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,?_⟩,eq⟩
      · dsimp [j]; omega
      · apply (Nat.le_div_iff_mul_le hL).mpr
        exact bj.trans (Nat.le_sqrt.mpr (by simpa [sq] using hs.le))
      · dsimp only
        rw [hsqrt]
        constructor
        · rw [eq]; ring
        · exact ⟨by nlinarith [bj],by omega⟩
    choose j hj he using lift
    exact Finset.card_le_card_of_injOn (fun d => if h : d ∈ J then j d h else 0)
      (by intro d hd; simp only [dif_pos (show d ∈ J from hd)]; exact hj d hd)
      (by
        intro d hd e he' hh
        simp only [dif_pos (show d ∈ J from hd),dif_pos (show e ∈ J from he')] at hh
        have ed := he d hd
        have ee := he e he'
        rw [hh] at ed
        rcases lt_trichotomy d e with l|l|l
        · nlinarith [Nat.mul_lt_mul_of_pos_left l (show 0<e by omega),
            Nat.mul_le_mul_right (4*j e he') l.le]
        · exact l
        · nlinarith [Nat.mul_lt_mul_of_pos_left l (show 0<d by omega),
            Nat.mul_le_mul_right (4*j e he') l.le])
  rw [← Finset.filter_filter]
  change (∑ d ∈ A, ZMod.χ₄ d) ≤ (P.card : ℤ)
  omega

private lemma seed (n : ℕ) (hn : 33554432 ≤ n) (he : n%2 = 0) (hp : ¬ 2^4 ∣ n) :
  let K := n.sqrt.sqrt
  let C := ([1, 2, 5, 26, 36, 50, 90, 145, 226, 260, 356, 626] : List ℕ).toFinset
  let B := (C ×ˢ Finset.Icc 1 K) ×ˢ ({1,2,4,8} : Finset ℕ)
  let R (a : (ℕ × ℕ) × ℕ) := (n - a.1.1 * a.1.2^4) / a.2
  let S := B.filter fun a =>
    a.2 ∣ n - a.1.1 * a.1.2^4 ∧ 361 ≤ R a ∧ R a % 4 = 1 ∧
    R a % 3 ≠ 0 ∧ R a % 7 ≠ 0 ∧ R a % 11 ≠ 0
  S.Nonempty := by
  intro K C B R S
  obtain ⟨h,m,hh,hm,hdec⟩ : ∃ h m : ℕ, h ∈ ({1,2,4} : Finset ℕ) ∧ m%4 = 2 ∧ n=h*m := by
    by_cases h : n%4=2
    · exact ⟨1,n,by simp,h,by omega⟩
    by_cases g : n%8=4
    · exact ⟨2,n/2,by simp,by omega,by omega⟩
    exact ⟨4,n/4,by simp,by omega,by omega⟩
  let a := if h = 4 then 65 else 1
  have ha : a ∈ ({1,65} : Finset ℕ) := by unfold a; split <;> simp
  have hac : h*a ∈ C := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl|rfl|rfl <;> decide
  have hpos : 0<h ∧ h ≤ 4 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    omega
  have hab : a ≤ 65 := by simp only [a]; split <;> decide
  have hm0 : 8388608 ≤ m := by nlinarith [Nat.mul_le_mul_right m hpos.2]
  have tab : ∀ x ∈ ({1,65} : Finset ℕ), ∀ y : Fin 924, y.val%4=2 →
      ∃ t ∈ Finset.Icc 1 15, y.val%4=(x*t^4+1)%4 ∧
        y.val%3≠x*t^4%3 ∧ y.val%7≠x*t^4%7 ∧ y.val%11≠x*t^4%11 := by
    decide +kernel
  have modr (p : ℕ) (hd : p ∣ 924) : m%924%p=m%p := Nat.mod_mod_of_dvd m hd
  obtain ⟨t,ht,h4,h3,h7,h11⟩ := tab a ha ⟨m%924,Nat.mod_lt _ (by decide)⟩
    ((modr 4 (by decide)).trans hm)
  change m%924%4 = _ at h4
  change m%924%3 ≠ _ at h3
  change m%924%7 ≠ _ at h7
  change m%924%11 ≠ _ at h11
  rw [modr 4 (by decide)] at h4
  rw [modr 3 (by decide)] at h3
  rw [modr 7 (by decide)] at h7
  rw [modr 11 (by decide)] at h11
  have ht' := Finset.mem_Icc.mp ht
  have hk : 15 ≤ K := Nat.le_sqrt.mpr (Nat.le_sqrt.mpr (by omega))
  have bound := Nat.mul_le_mul hab (Nat.pow_le_pow_left ht'.2 4)
  have hh' : h ∈ ({1,2,4,8} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh ⊢
    exact hh.imp_right fun s => s.imp_right Or.inl
  have hm' : n-h*a*t^4 = h*(m-a*t^4) := by rw [hdec,Nat.mul_sub,Nat.mul_assoc]
  have eq : R ((h*a,t),h) = m-a*t^4 := by
    change (n-h*a*t^4)/h=_
    rw [hm',Nat.mul_div_cancel_left _ hpos.1]
  refine ⟨((h*a,t),h), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_product.mpr ⟨hac,Finset.mem_Icc.mpr ⟨ht'.1,ht'.2.trans hk⟩⟩,hh'⟩,?_,?_⟩⟩
  · change h ∣ n-h*a*t^4
    exact ⟨_,hm'⟩
  · rw [eq]
    omega

private lemma scaled (r h : ℕ) (hh : h ∈ ({1,2,4,8} : Finset ℕ))
    (hr : ∃ z w : ℕ, r=z^2+w^2) : ∃ x y : ℕ, h*r=x^2+y^2 := by
  obtain ⟨z,w,rfl⟩ := hr
  simp only [Finset.mem_insert,Finset.mem_singleton] at hh
  rcases hh with rfl|rfl|rfl|rfl
  · exact ⟨z,w,one_mul _⟩
  · exact twice z w
  · exact ⟨2*z,2*w,by ring⟩
  · obtain ⟨x,y,e⟩ := twice z w
    exact ⟨2*x,2*y,by nlinarith [e]⟩

set_option maxHeartbeats 1900000 in
private lemma compare_counts (n : ℕ) (he : n % 2 = 0)
    (hf : ∀ p : ℕ, p.Prime → ¬ p ^ 4 ∣ n) (hn : 33554432 ≤ n) :
  let L := Nat.log 2 n
  let K := n.sqrt.sqrt
  let C := ([1, 2, 5, 26, 36, 50, 90, 145, 226, 260, 356, 626] : List ℕ).toFinset
  let B := (C ×ˢ Finset.Icc 1 K) ×ˢ ({1,2,4,8} : Finset ℕ)
  let R (a : (ℕ × ℕ) × ℕ) := (n - a.1.1 * a.1.2^4) / a.2
  let S := B.filter fun a =>
    a.2 ∣ n - a.1.1 * a.1.2^4 ∧ 361 ≤ R a ∧ R a % 4 = 1 ∧
    R a % 3 ≠ 0 ∧ R a % 7 ≠ 0 ∧ R a % 11 ≠ 0
  let f (r : ℕ) : ℤ := ((r.divisors.filter fun d => d*d < r ∧ (L+4)*(d*d) < L*r).sum fun d => ZMod.χ₄ d)
  let g (r : ℕ) : ℤ := ((Finset.Icc 1 (r.sqrt / L)).filter fun j =>
      let a := (r+4*j^2).sqrt
      a^2 = r + 4*j^2 ∧ (L+2)*j ≤ a ∧ a%4 = (3 + 2*j)%4).card
  6 * (S.card : ℤ) ≤ (L : ℤ) * (∑ a ∈ S, f (R a)) →
  (L : ℤ) * (∑ a ∈ S, g (R a)) ≤ 5 * (S.card : ℤ) →
  ∃ c ∈ ([1, 2, 5, 26, 36, 50, 90, 145, 226, 260, 356, 626] : List ℕ),
      ∃ t : ℕ, c * t ^ 4 ≤ n ∧
        ∀ q ∈ (n - c * t ^ 4).primeFactors,
          q % 4 = 3 → Even (padicValNat q (n - c * t ^ 4)) := by
  intro L K C B R S f g low high
  have hL : 0 < L := Nat.log_pos (by omega) (by omega)
  have pos : 0 < S.card := Finset.card_pos.mpr (seed n hn he (hf 2 Nat.prime_two))
  by_contra fail
  have bound : (∑ a ∈ S, f (R a)) ≤ ∑ a ∈ S, g (R a) := by
    refine Finset.sum_le_sum ?_
    rintro ⟨⟨c,t⟩,h⟩ ha
    have E := Finset.mem_filter.mp ha
    have hm := E.1
    have hdiv : h ∣ n-c*t^4 := E.2.1
    have hr := E.2.2.1
    have hr4 := E.2.2.2.1
    obtain ⟨hm',hset⟩ := Finset.mem_product.mp hm
    have hmem : c ∈ ([1, 2, 5, 26, 36, 50, 90, 145, 226, 260, 356, 626] : List ℕ) :=
      List.mem_toFinset.mp (Finset.mem_product.mp hm').1
    apply short_bound _ _ hL hr4
    intro hit
    have claim := scaled _ h hset hit
    have eq : h*R ((c,t),h) = n-c*t^4 := Nat.mul_div_cancel' hdiv
    have le : c*t^4 ≤ n := by
      by_contra! hgt
      change 361 ≤ (n-c*t^4)/h at hr
      rw [Nat.sub_eq_zero_of_le hgt.le, Nat.zero_div] at hr
      omega
    rw [eq] at claim
    exact fail ⟨c,hmem,t,le,Nat.eq_sq_add_sq_iff.mp claim⟩
  have absd := (low.trans (mul_le_mul_of_nonneg_left bound (by positivity))).trans high
  omega

def H1 : Prop :=
  ∀ n : ℕ, 33554432 ≤ n → n % 2 = 0 → (∀ p : ℕ, p.Prime → ¬ p ^ 4 ∣ n) →
  let L := Nat.log 2 n
  let K := n.sqrt.sqrt
  let C := ([1, 2, 5, 26, 36, 50, 90, 145, 226, 260, 356, 626] : List ℕ).toFinset
  let B := (C ×ˢ Finset.Icc 1 K) ×ˢ ({1,2,4,8} : Finset ℕ)
  let R (a : (ℕ × ℕ) × ℕ) := (n - a.1.1 * a.1.2^4) / a.2
  let S := B.filter fun a =>
    a.2 ∣ n - a.1.1 * a.1.2^4 ∧ 361 ≤ R a ∧ R a % 4 = 1 ∧
    R a % 3 ≠ 0 ∧ R a % 7 ≠ 0 ∧ R a % 11 ≠ 0
  6 * (S.card : ℤ) ≤ (L : ℤ) * (∑ a ∈ S, let r := R a; ((r.divisors.filter fun d => d*d < r ∧ (L+4)*(d*d) < L*r).sum fun d => ZMod.χ₄ d))

def H2 : Prop :=
  ∀ n : ℕ, 33554432 ≤ n → n % 2 = 0 → (∀ p : ℕ, p.Prime → ¬ p ^ 4 ∣ n) →
  let L := Nat.log 2 n
  let K := n.sqrt.sqrt
  let C := ([1, 2, 5, 26, 36, 50, 90, 145, 226, 260, 356, 626] : List ℕ).toFinset
  let B := (C ×ˢ Finset.Icc 1 K) ×ˢ ({1,2,4,8} : Finset ℕ)
  let R (a : (ℕ × ℕ) × ℕ) := (n - a.1.1 * a.1.2^4) / a.2
  let S := B.filter fun a =>
    a.2 ∣ n - a.1.1 * a.1.2^4 ∧ 361 ≤ R a ∧ R a % 4 = 1 ∧
    R a % 3 ≠ 0 ∧ R a % 7 ≠ 0 ∧ R a % 11 ≠ 0
  (L : ℤ) * (∑ a ∈ S, let r := R a; (((Finset.Icc 1 (r.sqrt / L)).filter fun j =>
      let a := (r+4*j^2).sqrt
      a^2 = r + 4*j^2 ∧ (L+2)*j ≤ a ∧ a%4 = (3 + 2*j)%4).card : ℤ)) ≤ 5 * (S.card : ℤ)

theorem main : H1 → H2 → OMA.R_OeisA281976_conjecture_R2.H2 := by
  intro h₁ h₂ n he hf
  by_cases small : n < 33554432
  · obtain ⟨c,hc,t,z,w,hw⟩ := even_range n he small
    exact ⟨c,hc,t,by omega,Nat.eq_sq_add_sq_iff.mp ⟨z,w,by omega⟩⟩
  have hn : 33554432 ≤ n := by omega
  exact compare_counts n he hf hn (h₁ n hn he hf) (h₂ n hn he hf)

end OMA.R_OeisA281976_conjecture_R2_H2_R1

import OMAReductions.R_oeis_a251416_R1

-- Reduction oeis-a251416.R1.H2.R1 of step oeis-a251416.R1.H2
-- Credit: @qadmium

namespace OMA.R_oeis_a251416_R1_H2_R1

open OMA.S_oeis_a251416

lemma row_length (k : ℕ) : (terms k).length = k+3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [terms, List.length_cons, ih]

lemma read_stable {i k t : ℕ} (hi : i < k+3) (ht : k ≤ t) :
    (terms t).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t h ih =>
    rw [terms, List.reverse_cons, List.getD_append _ _ _ _ (by
      rw [List.length_reverse, row_length]; omega), ih]

lemma read_term {i k : ℕ} (hi : i < k+3) :
    yellowstone (i+1) = (terms k).reverse.getD i 0 := by
  unfold yellowstone
  rw [Nat.add_sub_cancel]
  rcases le_total k (i+1) with h|h
  · exact read_stable hi h
  · exact (read_stable (by omega) h).symm

lemma first_three :
    yellowstone 1 = 1 ∧ yellowstone 2 = 2 ∧ yellowstone 3 = 3 := by
  exact ⟨read_term (i:=0) (k:=0) (by decide), read_term (i:=1) (k:=0) (by decide),
    read_term (i:=2) (k:=0) (by decide)⟩

lemma record_shape (k : ℕ) :
    yellowstone (k+4) = OMA.S_oeis_a251416.next (terms k) ∧
    (terms k).getD 0 0 = yellowstone (k+3) ∧ (terms k).getD 1 0 = yellowstone (k+2) := by
  have last (n : ℕ) : yellowstone (n+3) = (terms n).getD 0 0 := by
    rw [read_term (i:=n+2) (k:=n) (by omega), List.getD_reverse _ (by rw [row_length]; omega),
      row_length, show n+3-1-(n+2) = 0 by omega]
  refine ⟨?_, (last k).symm, ?_⟩
  · rw [show k+4 = (k+1)+3 by omega, last, terms]; rfl
  · rw [read_term (i:=k+1) (k:=k) (by omega), List.getD_reverse _ (by rw [row_length]; omega),
      row_length, show k+3-1-(k+1) = 1 by omega]

lemma earlier (k m : ℕ) :
    m ∉ terms k ↔ ∀ i < k+3, yellowstone (i+1) ≠ m := by
  rw [← List.mem_reverse]
  constructor
  · intro h i hi e
    rw [read_term (k:=k) hi, List.getD_eq_getElem _ _ (by simp [row_length, hi])] at e
    exact h (e ▸ List.getElem_mem _)
  · intro h hm
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hm
    have g : i < k+3 := by simpa [row_length] using hi
    exact h i g (by rw [read_term g, List.getD_eq_getElem _ _ hi,e])

lemma min_rule (k : ℕ) (hx : 1 < yellowstone (k+2))
    (hc : (yellowstone (k+2)).Coprime (yellowstone (k+3))) :
    let S := {m : ℕ | 0 < m ∧ (∀ i < k+3, yellowstone (i+1) ≠ m) ∧
      1 < Nat.gcd (yellowstone (k+2)) m ∧ (yellowstone (k+3)).Coprime m}
    IsLeast S (yellowstone (k+4)) := by
  intro S
  obtain ⟨e,u,w⟩ := record_shape k
  have es : yellowstone (k+4) = sInf S := by
    rw [e, OMA.S_oeis_a251416.next, u, w]
    congr 1
    ext m
    simp only [S, Set.mem_ofPred_eq, earlier, Nat.gcd_comm m, Nat.Coprime, and_comm (b:=1 < _)]
  let x := yellowstone (k+2)
  let E := (terms k).sum + 1
  have pos : 0 < E := Nat.succ_pos _
  have dx : x ∣ x^E := dvd_pow_self _ pos.ne'
  have nf : x^E ∉ terms k := by
    intro h
    have hl := List.le_sum_of_mem h
    exact (Nat.lt_pow_self hx (n:=E)).not_ge (Nat.le_succ_of_le hl)
  rw [es]
  apply isLeast_csInf
  exact ⟨x^E,pow_pos (show 0 < x from Nat.zero_lt_of_lt hx) _,(earlier _ _).mp nf,
    by change 1 < Nat.gcd x (x^E); rwa [Nat.gcd_eq_left dx],hc.symm.pow_right _⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e3cef25f1b2039338c4446aa9d1ea02aec705a96/reductions/oeis-a256368.R1.lean#L102-L137 (via LTS Wiki)
lemma invariant (k : ℕ) : 1 < yellowstone (k+2) ∧ 1 < yellowstone (k+3) ∧
    (yellowstone (k+2)).Coprime (yellowstone (k+3)) := by
  induction k with
  | zero => rw [first_three.2.1, first_three.2.2]; decide
  | succ k ih =>
    obtain ⟨pos,un,_,hc⟩ := (min_rule k ih.1 ih.2.2).1
    have ne := un 0 (by omega)
    rw [first_three.1] at ne
    exact ⟨ih.2.1,show 1 < yellowstone (k+4) by omega,hc⟩

lemma greedy (k : ℕ) :
    IsLeast {m : ℕ | 0 < m ∧ (∀ i < k+3, yellowstone (i+1) ≠ m) ∧
      1 < Nat.gcd (yellowstone (k+2)) m ∧ (yellowstone (k+3)).Coprime m}
      (yellowstone (k+4)) :=
  min_rule k (invariant k).1 (invariant k).2.2

lemma positive (i : ℕ) : 0 < yellowstone (i+1) := by
  cases i with
  | zero => rw [first_three.1]; decide
  | succ i => exact Nat.zero_lt_of_lt (invariant i).1

lemma inj_zero : Function.Injective (fun i => yellowstone (i+1)) := by
  have ne {i j : ℕ} (lt : i < j) : yellowstone (i+1) ≠ yellowstone (j+1) := by
    rcases j with _|j; · omega
    rcases j with _|j; · interval_cases i; rw [first_three.1,first_three.2.1]; decide
    rcases j with _|j
    · interval_cases i <;> simp [first_three.1,first_three.2.1,first_three.2.2]
    exact (greedy j).1.2.1 i lt
  intro i j e
  rcases lt_trichotomy i j with l|l|l
  · exact (ne l e).elim
  · exact l
  · exact (ne l e.symm).elim

lemma word_valid (D J : ℕ → ℕ)
    (h : (List.range 435).all (fun i =>
      let x := D i
      decide (0 < x ∧ J x = i) &&
      (if i < 3 then decide (x = i+1) else
        decide (1 < (D (i-2)).gcd x ∧ (D (i-1)).gcd x = 1) &&
          (List.range x).all (fun m =>
            decide (m = 0 ∨ (D (i-2)).gcd m ≤ 1 ∨ (D (i-1)).gcd m ≠ 1 ∨
              J m < i ∧ D (J m) = m)))) = true) :
    ∀ i < 435, yellowstone (i+1) = D i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have H := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    dsimp only at H
    rw [Bool.and_eq_true, decide_eq_true_eq] at H
    by_cases h3 : i < 3
    · rw [if_pos h3, decide_eq_true_eq] at H
      rw [H.2]
      interval_cases i <;> simp [first_three.1,first_three.2.1,first_three.2.2]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt h3)
    rw [if_neg h3, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at H
    have eq1 : k+3-2 = k+1 := by omega
    have eq2 : k+3-1 = k+2 := by omega
    rw [eq1, eq2, ← ih (k+1) (by omega) (by omega), ← ih (k+2) (by omega) (by omega)] at H
    have g := greedy k
    apply le_antisymm
    · apply g.2
      refine ⟨H.1.1,?_,H.2.1⟩
      intro j hj he
      rw [ih _ hj (by omega)] at he
      have K := List.all_eq_true.mp h j (List.mem_range.mpr (by omega))
      rw [Bool.and_eq_true] at K
      have E : J (D j) = j := (of_decide_eq_true K.1 : 0 < D j ∧ J (D j) = j).2
      exact hj.ne (E.symm.trans ((congrArg J he).trans H.1.2))
    · by_contra! ss
      have e := of_decide_eq_true (H.2.2 _ (List.mem_range.mpr ss))
      rcases e with he|he|he|⟨hj,hj'⟩
      · exact g.1.1.ne' he
      · exact (not_le_of_gt g.1.2.2.1) he
      · exact he g.1.2.2.2
      · exact g.1.2.1 _ hj ((ih _ hj (by omega)).trans hj')

lemma mex_of_prefix {n p : ℕ} (hp : 0 < p)
    (hn : ∀ i < n, yellowstone (i+1) ≠ p)
    (he : ∀ x, 0 < x → x < p → ∃ i < n, yellowstone (i+1) = x) :
    a n = p := by
  let S := {m : ℕ | 0 < m ∧ ∀ i ∈ Finset.Icc 1 n, yellowstone i ≠ m}
  have H : p ∈ S := by
    refine ⟨hp,?_⟩
    intro i hi
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
    cases i with
    | zero => omega
    | succ i => exact hn i (by omega)
  change sInf S = p
  refine le_antisymm (Nat.sInf_le H) ?_
  have hg : sInf S ∈ S := Nat.sInf_mem ⟨p,H⟩
  by_contra! hs
  obtain ⟨j,hj,e⟩ := he _ hg.1 hs
  exact hg.2 _ (Finset.mem_Icc.mpr ⟨Nat.succ_pos j,by omega⟩) e

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma seed :
    (∀ p : ℕ, p.Prime → p ≤ 199 → ∃ n : ℕ, 1 ≤ n ∧ a n = p) ∧
    (∀ m : ℕ, 0 < m → m ≤ 199 → ∃ i < 435, yellowstone (i+1) = m) ∧
    (∀ p : ℕ, p.Prime → 199 < p → ∀ i < 435, ¬ p ∣ yellowstone (i+1)) := by
  let D := fun i : ℕ => ((0x31d1f98e7b263062a013147ecc22433103051b9824a660114976a726185f9e12fc9d4be20f2f47b4bc2312d8814ba21b2e47fcb81f12dd3ccb40b54565a90b9626fe570599f52cc7a4b21dd2c072caf2072a82b50695a406558f29583b6549a195014e714a71bf29878ca447529428cf79463b2510e193e32e508d694034e4d8eb93c6224e04e9a12747449a1bd260bcc990973724ba0992c12a6cc9519f2506a4931872486d49116924050c8f18f2387548d19d228f348708b312458cd9181125cc891812186548518b21058c8128f1f820cbb906306410b89002fa4403f9211fc5947d1571f071c7b1791e464c781551d44fc7a16b1dc57c7614d1cc54c742351c81c4a38e22b2380988de4423603692f1b45046e06b28a358958d21fa350948d026a3203391d19c49c661f918c194898ca276308968c023e2e9538b40c2310918be22e2f0828b82162d82c903164444580f715c2a4540dd1583fc530f51443644e24512c14c550f91483cc500ed13413c6889e1ce2606d8942da240248cf124354460471c22387588a1ae2186688429e1f8218881922085e88016e1f0d587807a27c3d0b10dc0ec5d8760f21c8478741861c05c86c2121981a8ab0d42643108d0d024c320cb0c05242d02f14a1784d8541221383e85c10e160408520560a42b07b0a01d42606f08c0943484a15e1205084210a0f03b83609a110318400ba0e80f81d07c15c1c05105c12c1a07306005c190450500e41605f05404c1f8260620782d8240820881b8180aa048088200660701681a0420340582702c06c0a01501401c080230180640300501c03c0400900800c01001 : ℕ) >>> (11*i)) % 2048
  let J := fun i : ℕ => ((0x33ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc57ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffec9ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa2fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5fffffffffffffffffffffffffe5dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb6ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffea7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa57ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff66ffffffffffffffffffffffffffffffffffffffffffffffffffff8e7ffffffffffffffffffffffffffffffffffffffffffffffffffffffff35ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd1fffffffffffffffffffffffffffffd61ffd47ffffffd8ffffffffffffffffd2ffdf1fffffff29fffffffffffc3fff43fffffffffffffffddffffffffffffc87ffffffc2ffffffffffffffffcc7feebfffffffffffbc7ff25ffb9fff59ffc77ffffffd57fdb1fffffff01fffffff19ffb0fff2dffffffefdffffffee3ffb37ff39ffffffef9ffb7ffebfffaaffe65ffffffe9dfffffffffffbd7ffffff857fed5ffaefffffffb47fe99ffffffe8fffffffe75ffa17ffffffffffeb3ff42ffe7dffabfffffffffffea1ffa07fe61ff94fffffffadffe45ff837ffffff9a6c3ffae906ae57a79e67bffa98be9249a2ffe6e2799ffe5e11958ce83ff919363e2b8dffe2d3f938061a7189ffdfe1d7d8f613ff7b7f5e7ff82ffdd1e770865ca09777d5bbff6c47da5f967ffd8ccd657ad81cf5e9b569d55881573ff5469d3fff52ffd59bf4dffd25e34b76519a34472d05c33f6d4f7ff3b64ce6213767cd5b933ffcc7ff2863cabff2f6ac957d12ffcb7ff2361c84e71fffc618b1660477ff145b43dc71bffc35590b5e42569015541fff05ffbfd50fd4ac0ffef951beffef7ffbd12ef2ffbc170e950bad64ee49b9934e2ffb914ae04e36d22d93435116ded935f5aca3bb4b4cd0ceb2112c63eb38eac443b0b10ccc0afd00bd25aeeecb7382b574b9b5ad4c6abb12cc92a941292a2b130a9cdca2a42be86a03526cbe9e3ca58d899962524e8c2da488e908d228b28888a38ba862a204f684229f0a4781a1e9ec76281fdda74741bc9a6b6e9c9ac69209b59667161887e5c12995825a1d1543e605716070535317886511b1313a4a4c13c6042469204640148ed06463f0f85c3910910e2350d8c44e33320dc322d2b8acac2f0a0a09c24060882e1c1e898781a0906014201904c2011150783a0d0301c2c0b0a83c08050702410030100401ff : ℕ) >>> (9*i)) % 512
  let A := fun i : ℕ => ((0x4a22882310c4310462288e23882d144511444312c4711c4711c41188a22882310c4310c4310462288a2288a208c4310c47104625896258862188622882310c4511441188e208c451145114c531444311c4711c411886209c4510c451144510462188621883110c471144d1344b12c4310c4310c4510462188a22882310c41289a2588621882311445084a2184e1384e108461184611842708c2d0842d08c2509c270842308c2308561184612842308c21184a1284a12842118421084e10842108421084210842128421084210842709c2108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 : ℕ) >>> (5*i)) % 32
  have hd : ∀ i < 435, yellowstone (i+1) = D i := by
    apply word_valid D J
    decide +kernel
  have cover : (List.range 200).all (fun m => decide (m = 0 ∨ (J m < 435 ∧ D (J m) = m))) =
      true := by decide +kernel
  have good (m : ℕ) (hm : 0 < m) (hs : m ≤ 199) : J m < 435 ∧ yellowstone (J m+1) = m := by
    have u := (of_decide_eq_true (List.all_eq_true.mp cover m (List.mem_range.mpr (by omega)))).resolve_left hm.ne'
    exact ⟨u.1,(hd _ u.1).trans u.2⟩
  refine ⟨?_,fun m hm hs => ⟨J m,good m hm hs⟩,?_⟩
  · have order : (List.range 200).all (fun p => !decide p.Prime ||
        (List.range p).all (fun m => decide (m = 0 ∨ J m < J p))) = true := by decide +kernel
    intro p hp hs
    have h := List.all_eq_true.mp order p (List.mem_range.mpr (by omega))
    simp only [decide_eq_true hp, Bool.not_true, Bool.false_or, List.all_eq_true] at h
    have le (m : ℕ) (hm : 0 < m) (hl : m < p) := (of_decide_eq_true
      (h m (List.mem_range.mpr hl))).resolve_left hm.ne'
    refine ⟨J p, by have := le 1 (by decide) hp.one_lt; omega, mex_of_prefix hp.pos ?_ ?_⟩
    · intro i hi he
      exact hi.ne (inj_zero (he.trans (good _ hp.pos hs).2.symm))
    · intro m hm hl
      exact ⟨J m, le m hm hl, (good m hm (by omega)).2⟩
  · have fact : (List.range 435).all (fun i =>
        decide (0 < A i ∧ A i ≤ 199 ∧ 0 < D i / A i ∧ D i / A i ≤ 199 ∧
          D i = A i * (D i / A i))) = true := by decide +kernel
    intro p hp hi j hj hdv
    have h := of_decide_eq_true (List.all_eq_true.mp fact j (List.mem_range.mpr hj))
    rw [hd _ hj, h.2.2.2.2] at hdv
    rcases hp.dvd_mul.mp hdv with d|d
    · exact (Nat.le_of_dvd h.1 d).not_gt (lt_of_le_of_lt h.2.1 hi)
    · exact (Nat.le_of_dvd h.2.2.1 d).not_gt (lt_of_le_of_lt h.2.2.2.1 hi)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e3cef25f1b2039338c4446aa9d1ea02aec705a96/reductions/oeis-a256368.R1.lean#L144-L149 (via LTS Wiki)
lemma multiple_rule {r x y z : ℕ} (hr : r.Prime) (hd : r ∣ x)
    (xy : x.Coprime y) (hz : 0 < z) (zy : z.Coprime y) :
    1 < x.gcd (z*r) ∧ y.Coprime (z*r) := by
  refine ⟨?_,zy.symm.mul_right ((xy.coprime_dvd_left hd).symm)⟩
  have dg := Nat.dvd_gcd hd (dvd_mul_left r z)
  exact lt_of_lt_of_le hr.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right x (Nat.mul_pos hz hr.pos)) dg)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e3cef25f1b2039338c4446aa9d1ea02aec705a96/reductions/oeis-a256368.R1.lean#L150-L152 (via LTS Wiki)
lemma common (k : ℕ) :
    ∃ r : ℕ, r.Prime ∧ r ∣ yellowstone (k+2) ∧ r ∣ yellowstone (k+4) :=
  Nat.Prime.not_coprime_iff_dvd.mp (Nat.ne_of_gt (greedy k).1.2.2.1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e3cef25f1b2039338c4446aa9d1ea02aec705a96/reductions/oeis-a256368.R1.lean#L153-L165 (via LTS Wiki)
lemma large_prime_divisor (B : ℕ) : ∃ p ≥ B, p.Prime ∧ ∃ i, p ∣ yellowstone (i+1) := by
  by_contra! h
  obtain ⟨q,hq,primeq⟩ := Nat.exists_infinite_primes B
  have never (i) := h q hq primeq i
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.1 (inj_zero.nat_tendsto_atTop.eventually_gt_atTop (q*q))
  obtain ⟨r,hr,rx,rz⟩ := common k
  have lt : r < q := by by_contra! hn; exact h r (by omega) hr _ rx
  have elig := multiple_rule hr rx (invariant k).2.2 primeq.pos
    (primeq.coprime_iff_not_dvd.mpr (never _))
  have b := (greedy k).2 (show q*r ∈ _ from
    ⟨Nat.mul_pos primeq.pos hr.pos,fun i _ eq => never i (eq ▸ dvd_mul_right q r),elig⟩)
  have z : q*q < yellowstone (k+4) := hk (k+3) (by omega)
  exact (not_lt_of_ge (b.trans (Nat.mul_le_mul_left q lt.le))) z

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e3cef25f1b2039338c4446aa9d1ea02aec705a96/reductions/oeis-a256368.R1.lean#L167-L176 (via LTS Wiki)
lemma first_birth {q k : ℕ} (hq : q.Prime) (first : ∀ i < k+3, ¬ q ∣ yellowstone (i+1))
    (born : q ∣ yellowstone (k+4)) :
    ∃ r, r.Prime ∧ r ∣ yellowstone (k+2) ∧ yellowstone (k+4) = q*r := by
  obtain ⟨r,hr,rx,rz⟩ := common k
  have qx : ¬ q ∣ yellowstone (k+2) := first (k+1) (by omega)
  have qy : ¬ q ∣ yellowstone (k+3) := first (k+2) (by omega)
  have b := (greedy k).2 (show q*r ∈ _ from
    ⟨Nat.mul_pos hq.pos hr.pos,fun i hi eq => first i hi (eq ▸ dvd_mul_right q r),
      multiple_rule hr rx (invariant k).2.2 hq.pos (hq.coprime_iff_not_dvd.mpr qy)⟩)
  have co : q.Coprime r := hq.coprime_iff_not_dvd.mpr (fun d => qx (d.trans rx))
  exact ⟨r,hr,rx,le_antisymm b (Nat.le_of_dvd (positive (k+3)) (co.mul_dvd_of_dvd_of_dvd born rz))⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e3cef25f1b2039338c4446aa9d1ea02aec705a96/reductions/oeis-a256368.R1.lean#L311-L323 (via LTS Wiki)
lemma earlier_divisor {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p < q)
    (first : ∀ i < k+3, ¬ q ∣ yellowstone (i+1)) (born : q ∣ yellowstone (k+4)) :
    ∃ i < k+3, p ∣ yellowstone (i+1) := by
  by_contra! never
  obtain ⟨r,hr,rx,e⟩ := first_birth hq first born
  have elig := multiple_rule hr rx (invariant k).2.2 hp.pos
    (hp.coprime_iff_not_dvd.mpr (never (k+2) (by omega)))
  have le := (greedy k).2 (show p*r ∈ _ from
    ⟨Nat.mul_pos hp.pos hr.pos,fun i hi eq => never i hi (eq ▸ dvd_mul_right p r),elig⟩)
  rw [e] at le
  exact lt.not_ge (Nat.le_of_mul_le_mul_right le hr.pos)

lemma birth_exists {p : ℕ} (hp : p.Prime) (hi : 199 < p) :
    ∃ i, p ∣ yellowstone (i+1) := by
  obtain ⟨q,hq,pr,hit⟩ := large_prime_divisor (p+1)
  have born := Nat.find_spec hit
  have h : 435 ≤ Nat.find hit := by
    by_contra! l
    exact seed.2.2 q pr (by omega) _ l born
  obtain ⟨k,hk⟩ : ∃ k, Nat.find hit = k+3 := ⟨Nat.find hit-3,by omega⟩
  rw [hk] at born
  obtain ⟨i,_,e⟩ := earlier_divisor hp pr (k:=k) hq (fun i l => Nat.find_min hit (by omega)) born
  exact ⟨i,e⟩

open Finset
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e3cef25f1b2039338c4446aa9d1ea02aec705a96/proofs/oeis-a337455.R2.H1.lean#L10-L26 (via LTS Wiki)
private lemma prod_dvd_of_pairwise_coprime {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℕ) (n : ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ n) :
    (∏ i ∈ s, f i) ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : f a ∣ n := hdvd a (mem_insert_self a s)
    have h2 : (∏ i ∈ s, f i) ∣ n :=
      ih (fun i hi j hj hij => hcop i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij)
         (fun i hi => hdvd i (mem_insert_of_mem hi))
    have hcop_prod : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi =>
        hcop a (mem_insert_self a s) i (mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    exact hcop_prod.mul_dvd_of_dvd_of_dvd h1 h2

lemma missed_composite {k p m r : ℕ} (hp : m < p) (hm : 1 < m)
    (hr : r = m.minFac) (absent : ∀ j < k+5, yellowstone (j+1) ≠ m)
    (s : Finset ℕ)
    (he : ∀ i ∈ s, i ≤ k+1 ∧ r ∣ yellowstone (i+2) ∧ p ≤ yellowstone (i+4))
    (hg : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      (yellowstone (i+3)).gcd (yellowstone (j+3)) ≤ r) :
    r * (r+1)^s.card < p := by
  have rd : r ∣ m := hr.symm ▸ Nat.minFac_dvd m
  have pr : r.Prime := hr.symm ▸ Nat.minFac_prime hm.ne'
  have pos : 0 < m := by omega
  let f := fun i : ℕ => m.gcd (yellowstone (i+3))
  have dv (i : ℕ) : f i ∣ m := Nat.gcd_dvd_left _ _
  have de (i : ℕ) : f i ∣ yellowstone (i+3) := Nat.gcd_dvd_right _ _
  have rn (i : ℕ) (hi : i ∈ s) : ¬ r ∣ yellowstone (i+3) :=
    pr.coprime_iff_not_dvd.mp ((invariant i).2.2.coprime_dvd_left (he i hi).2.1)
  have lo (i : ℕ) (hi : i ∈ s) : r+1 ≤ f i := by
    have nf : ¬ (yellowstone (i+3)).Coprime m := by
      intro co
      have ha := he i hi
      have g : 1 < (yellowstone (i+2)).gcd m :=
        lt_of_lt_of_le pr.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ pos)
          (Nat.dvd_gcd ha.2.1 rd))
      have lt := (greedy i).2 (show m ∈ _ from
        ⟨pos, fun j hj => absent j (by omega), g, co⟩)
      exact hp.not_ge (ha.2.2.trans lt)
    obtain ⟨q,hq,dq,dm⟩ := Nat.Prime.not_coprime_iff_dvd.mp nf
    have ne : r ≠ q := fun h => rn i hi (h.symm ▸ dq)
    have le : r ≤ q := by rw [hr]; exact Nat.minFac_le_of_dvd hq.two_le dm
    have df : q ∣ f i := Nat.dvd_gcd dm dq
    exact le_trans (Nat.succ_le_of_lt (lt_of_le_of_ne le ne))
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ pos) df)
  have pc (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) (ne : i ≠ j) :
      (f i).Coprime (f j) := by
    apply Nat.coprime_of_dvd
    intro q hq qi qj
    have le : r ≤ q := by rw [hr]; exact Nat.minFac_le_of_dvd hq.two_le (qi.trans (dv _))
    have up := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (yellowstone (j+3)) (positive (i+2)))
      (Nat.dvd_gcd (qi.trans (de i)) (qj.trans (de j)))
    have eq : r = q := le_antisymm le (up.trans (hg i hi j hj ne))
    exact rn i hi (eq.symm ▸ qi.trans (de i))
  have pc' : r.Coprime (∏ i ∈ s, f i) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro i hi
    exact pr.coprime_iff_not_dvd.mpr (fun d => rn i hi (d.trans (de i)))
  have bound := Nat.le_of_dvd pos (pc'.mul_dvd_of_dvd_of_dvd rd
    (prod_dvd_of_pairwise_coprime s f m pc (fun i _ => dv i)))
  have big : (r+1)^s.card ≤ ∏ i ∈ s, f i := by
    simpa using Finset.prod_le_prod' (f := fun _ : ℕ => r+1) (g:=f) lo
  exact lt_of_le_of_lt ((Nat.mul_le_mul_left r big).trans bound) hp

def H1 : Prop :=
  ∀ p k : ℕ, p.Prime → 199 < p → p ∣ yellowstone (k+4) →
    (∀ i < k+3, ¬ p ∣ yellowstone (i+1)) →
    ∀ r : ℕ, r.Prime → r^3 < p →
      ∃ s : Finset ℕ, p ≤ r * (r+1)^s.card ∧
        (∀ i ∈ s, i ≤ k+1 ∧ r ∣ yellowstone (i+2) ∧ p ≤ yellowstone (i+4)) ∧
        ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
          (yellowstone (i+3)).gcd (yellowstone (j+3)) ≤ r

def H2 : Prop :=
  ∀ p k : ℕ, p.Prime → 199 < p → p ∣ yellowstone (k+4) →
    (∀ i < k+3, ¬ p ∣ yellowstone (i+1)) →
    ∀ r : ℕ, r.Prime → r^2 < p → p ≤ r^3 →
      ∃ i j : ℕ, i ≠ j ∧
        (i ≤ k+1 ∧ r ∣ yellowstone (i+2) ∧ p ≤ yellowstone (i+4)) ∧
        (j ≤ k+1 ∧ r ∣ yellowstone (j+2) ∧ p ≤ yellowstone (j+4)) ∧
        (yellowstone (i+3)).gcd (yellowstone (j+3)) ≤ r

theorem main : H1 → H2 → OMA.R_oeis_a251416_R1.H2 := by
  intro small large
  have forced_at_birth (p : ℕ) (hp : p.Prime) (hi : 199 < p) :
      ∀ k : ℕ, (∀ i < k+3, ¬ p ∣ yellowstone (i+1)) → p ∣ yellowstone (k+4) →
      a (k+5) = p ∧ yellowstone (k+6) = p := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro k hf hb
      have bound : 435 ≤ k+3 := by
        by_contra! l
        exact seed.2.2 _ hp hi _ l hb
      have un : ∀ i < k+5, yellowstone (i+1) ≠ p := by
        intro i lt e
        by_cases a : i < k+3
        · exact hf i a (e ▸ dvd_refl p)
        rcases (show i = k+3 ∨ i = k+4 by omega) with rfl|rfl
        · obtain ⟨r,pr,_,mul⟩ := first_birth hp hf hb
          have hlt : p*1 < p*r := Nat.mul_lt_mul_of_pos_left pr.one_lt hp.pos
          rw [mul_one,← mul] at hlt
          exact hlt.ne e.symm
        · have c := ((invariant (k+2)).2.2.coprime_dvd_left hb)
          exact hp.coprime_iff_not_dvd.mp c (show p ∣ yellowstone (k+5) from e ▸ dvd_refl p)
      have seen : ∀ m : ℕ, 0 < m → m < p → ∃ i < k+5, yellowstone (i+1) = m := by
        intro m pos lt
        by_cases low : m ≤ 199
        · obtain ⟨i,h,e⟩ := seed.2.1 m pos low
          exact ⟨i,by omega,e⟩
        by_cases prime : m.Prime
        · obtain ⟨i,h,d⟩ := earlier_divisor prime hp lt hf hb
          have ex : ∃ j, m ∣ yellowstone (j+1) := ⟨i,d⟩
          have le := Nat.find_min' ex d
          have hit := Nat.find_spec ex
          have ge : 435 ≤ Nat.find ex := by
            by_contra! l
            exact seed.2.2 _ prime (by omega) _ l hit
          obtain ⟨j,ej⟩ : ∃ j, Nat.find ex = j+3 := ⟨Nat.find ex - 3,by omega⟩
          rw [ej] at hit
          have res := ih m lt prime (by omega) j (fun n hn => Nat.find_min ex (by omega)) hit
          exact ⟨j+5,by omega,res.2⟩
        by_contra! hskip
        let r := m.minFac
        have rp : r.Prime := Nat.minFac_prime (by omega)
        have sq : r^2 < p := lt_of_le_of_lt (Nat.minFac_sq_le_self pos prime) lt
        have no := missed_composite lt (by omega) (r:=r) rfl hskip
        rcases lt_or_ge (r^3) p with short|long
        · obtain ⟨s,hs,he,hg⟩ := small p k hp hi hb hf r rp short
          exact (no s he hg).not_ge hs
        · obtain ⟨i,j,ne,a,b,g⟩ := large p k hp hi hb hf r rp sq long
          have n := no {i,j} (by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl|rfl
            · exact a
            · exact b) (by
            intro u hu v hv huve
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
            rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
            · contradiction
            · exact g
            · rwa [Nat.gcd_comm]
            · contradiction)
          rw [Finset.card_pair ne] at n
          exact n.not_ge (long.trans (by nlinarith [show 0 ≤ r^2 by omega]))
      refine ⟨mex_of_prefix hp.pos un seen, ?_⟩
      have g := greedy (k+2)
      have le : yellowstone (k+6) ≤ p := by
        apply g.2
        refine ⟨hp.pos,un,?_,((invariant (k+2)).2.2.coprime_dvd_left hb).symm⟩
        rw [Nat.gcd_eq_right hb]
        exact hp.one_lt
      by_contra hne
      obtain ⟨j,hj,e⟩ := seen _ (positive (k+5)) (lt_of_le_of_ne le hne)
      exact g.1.2.1 j hj e
  intro p hp
  by_cases hs : p ≤ 199
  · exact seed.1 p hp hs
  have hit := birth_exists hp (by omega)
  have hb := Nat.find_spec hit
  have ge : 435 ≤ Nat.find hit := by
    by_contra! l
    exact seed.2.2 _ hp (by omega) _ l hb
  obtain ⟨k,he⟩ : ∃ k, Nat.find hit = k+3 := ⟨Nat.find hit - 3, by omega⟩
  rw [he] at hb
  exact ⟨k+5,by omega,(forced_at_birth p hp (by omega) k
    (fun i hi => Nat.find_min hit (by omega)) hb).1⟩

end OMA.R_oeis_a251416_R1_H2_R1

import OMAReductions.R_mo_60684_R1
import Mathlib

-- Reduction mo-60684.R1.H2.R1 of step mo-60684.R1.H2
-- Credit: @qadmium

namespace OMA.R_mo_60684_R1_H2_R1

open Finset Filter

private lemma tree (p B d : ℕ) (hb : 0 < B) (f : ℕ → ℕ)
    (h : ∀ i j, i < j → j < 2^d → p ^ min (f i) (f j) ≤ B ^ (j-i)) :
    ∃ i < 2^d, (∏ j ∈ range (2^d), p^(f j)) ≤ B^(d*2^d) * p^(f i) := by
  induction d generalizing f with
  | zero => exact ⟨0, by decide, by simp⟩
  | succ d ih =>
    rw [pow_succ, mul_two] at h ⊢
    obtain ⟨i, hi, s⟩ := ih f fun a b ab hb' => h a b ab (by omega)
    obtain ⟨j, hj, t⟩ := ih (fun a => f (2^d + a)) fun a b ab hb' => by
      simpa only [Nat.add_sub_add_left] using h (2^d+a) (2^d+b) (by omega) (by omega)
    rw [prod_range_add]
    have hmin := (h i (2^d+j) (by omega) (by omega)).trans
      (Nat.pow_le_pow_right hb (show 2^d+j-i ≤ 2^d+2^d by omega))
    have e : (d+1) * (2^d+2^d) = d*2^d+d*2^d+(2^d+2^d) := by ring
    rcases le_total (f i) (f (2^d+j)) with hv|hv
    · rw [min_eq_left hv] at hmin
      refine ⟨2^d+j, by omega, (Nat.mul_le_mul s t).trans ?_⟩
      rw [e, pow_add, pow_add]
      exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ hmin) (le_refl _)).trans_eq (by ring)
    · rw [min_eq_right hv] at hmin
      refine ⟨i, by omega, (Nat.mul_le_mul s t).trans ?_⟩
      rw [e, pow_add, pow_add]
      exact (Nat.mul_le_mul (le_refl _) (Nat.mul_le_mul_left _ hmin)).trans_eq (by ring)

private lemma block_prod (g : ℕ → ℕ) (K J : ℕ) :
    (∏ i ∈ range (K * J), g i) = ∏ k ∈ range K, ∏ j ∈ range J, g (k*J+j) := by
  induction K with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, prod_range_add, ih, prod_range_succ]

private lemma edge_bound (g : ℕ → ℕ) (U : Finset ℕ) (hU : U.Nonempty)
    (E : ℕ) (hE : ∀ i ∈ U, g i ≤ E) (hp : ∀ i ∈ U, 0 < g i) :
    (∏ i ∈ U, g i) ≤ E * ∏ i ∈ U, ∏ j ∈ U.erase i, min (g i) (g j) := by
  obtain ⟨j, hj, hjm⟩ := exists_max_image U g hU
  have hle (i) (hi : i ∈ U.erase j) : g i ≤ ∏ k ∈ U.erase i, min (g i) (g k) := by
    have h := mem_erase.mp hi
    have hj' : j ∈ U.erase i := mem_erase.mpr ⟨Ne.symm h.1, hj⟩
    rw [← prod_erase_mul _ _ hj', min_eq_left (hjm i h.2)]
    exact Nat.le_mul_of_pos_left _ (prod_pos fun k hk => lt_min (hp _ h.2)
      (hp _ (mem_of_mem_erase (mem_of_mem_erase hk))))
  conv_lhs => rw [← prod_erase_mul _ g hj, mul_comm]
  exact Nat.mul_le_mul (hE _ hj) ((prod_le_prod (fun _ _ => Nat.zero_le _) hle).trans
    (prod_le_prod_of_subset_of_one_le (erase_subset _ _) (fun _ _ => Nat.zero_le _)
      fun i hi _ => Nat.succ_le_of_lt (prod_pos fun k hk =>
        lt_min (hp _ hi) (hp _ (mem_of_mem_erase hk)))))

private lemma prod_subparts (P : Finset ℕ) (u : ℕ) (hu : 0 < u) :
    (∏ p ∈ P, p ^ u.factorization p) ≤ u := by
  have e : ∏ p ∈ u.primeFactors ∪ P, p ^ u.factorization p = u := by
    refine Eq.trans (prod_subset (subset_union_left (s₁:=u.primeFactors) (s₂:=P)) ?_).symm
      (Nat.prod_primeFactors_pow_factorization hu.ne').symm
    intro p _ h
    have he : u.factorization p = 0 := by
      by_contra hn
      exact h (Finsupp.mem_support_iff.mpr hn)
    rw [he, pow_zero]
  exact (prod_le_prod_of_subset_of_one_le (f:=fun p => p^u.factorization p)
    subset_union_right (fun _ _ => Nat.zero_le _) (fun p _ _ => by
      by_cases h : p = 0
      · simp [h]
      exact Nat.succ_le_of_lt (pow_pos (Nat.pos_of_ne_zero h) _))).trans_eq e

private lemma side (u : ℕ → ℕ) (Q : Finset ℕ) (B H e : ℕ) (hH : 0 < H)
    (hQ : ∀ p ∈ Q, p.Prime)
    (hu : ∀ i < H, 0 < u i)
    (he : ∀ i < H, ∀ p ∈ Q, p^((u i).factorization p) ≤ B^e)
    (hd : ∀ i < H, ∀ j < H, i ≠ j → (u i).gcd (u j) ≤ B^H) (hb : 0 < B) :
    (∏ i ∈ range H, ∏ p ∈ Q, p^((u i).factorization p)) ≤ B^(e*Q.card + H*H*H) := by
  let F := fun (p i : ℕ) => p ^ ((u i).factorization p)
  have h (p) (hp : p ∈ Q) : (∏ i ∈ range H, F p i) ≤
      B^e * ∏ i ∈ range H, ∏ j ∈ (range H).erase i, min (F p i) (F p j) :=
    edge_bound _ _ ⟨0, mem_range.mpr hH⟩ _ (fun i hi => he i (mem_range.mp hi) p hp)
      fun _ _ => pow_pos (hQ p hp).pos _
  have hpair (i) (hi : i ∈ range H) (j) (hj : j ∈ (range H).erase i) :
      (∏ p ∈ Q, min (F p i) (F p j)) ≤ B^H := by
    have gpos := Nat.gcd_pos_of_pos_left (u j) (hu i (mem_range.mp hi))
    apply le_trans _ (hd i (mem_range.mp hi) j (mem_range.mp (mem_of_mem_erase hj))
      (mem_erase.mp hj).1.symm)
    refine le_trans ?_ (prod_subparts Q _ gpos)
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    dsimp only [F]
    rw [Nat.factorization_gcd (hu i (mem_range.mp hi)).ne'
      (hu j (mem_range.mp (mem_of_mem_erase hj))).ne', Finsupp.inf_apply]
    change _ ≤ p ^ min ((u i).factorization p) ((u j).factorization p)
    rcases le_total ((u i).factorization p) ((u j).factorization p) with hy|hy
    · rw [min_eq_left hy]
      exact min_le_left _ _
    rw [min_eq_right hy]
    exact min_le_right _ _
  rw [Finset.prod_comm]
  refine (prod_le_prod (fun _ _ => Nat.zero_le _) h).trans ?_
  rw [prod_mul_distrib, prod_const, ← pow_mul, pow_add, Finset.prod_comm]
  apply Nat.mul_le_mul_left
  rw [pow_mul _ (H*H)]
  refine (prod_le_prod (fun _ _ => Nat.zero_le _) (g := fun _ => B^(H*H)) ?_).trans_eq
    (by rw [prod_const, card_range])
  intro i hi
  rw [Finset.prod_comm]
  refine (prod_le_prod (fun _ _ => Nat.zero_le _) (hpair _ hi)).trans ?_
  rw [prod_const, ← pow_mul]
  exact Nat.pow_le_pow_right hb (Nat.mul_le_mul_left _ ((card_le_card (erase_subset _ _)).trans_eq
    (card_range H)))

private lemma both (u : ℕ → ℕ) (P Q : Finset ℕ) (d B H J E : ℕ)
    (hb : 0 < B) (hh : 0 < H) (hs : 2^d = J*H)
    (hu : ∀ i < 2^d, 0 < u i ∧ u i ≤ B^(2^d))
    (hg : ∀ i j, i < j → j < 2^d → (u i).gcd (u j) ≤ B^(j-i))
    (hd : ∀ i < 2^d, (u i).primeFactors ⊆ P ∪ Q)
    (hp : ∀ p ∈ Q, p.Prime) (he : ∀ i < 2^d, ∀ p ∈ Q, p^((u i).factorization p) ≤ B^E)
    (R : ℕ) (hR : E*Q.card + H*H*H ≤ R*H) :
    ∃ i < 2^d, u i ≤ B^((d+1)*P.card + R) := by
  let part (A : Finset ℕ) (i : ℕ) := ∏ p ∈ A, p^((u i).factorization p)
  have col (p : ℕ) : (∏ j ∈ range (2^d), p^((u j).factorization p)) ≤ B^((d+1)*2^d) := by
    obtain ⟨i, hi, h⟩ := tree p B d hb (fun j => (u j).factorization p) (by
      intro i j hij hj
      apply le_trans _ (hg i j hij hj)
      apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (hu i (by omega)).1)
      exact Nat.dvd_gcd
        ((pow_dvd_pow p (min_le_left _ _)).trans (Nat.ordProj_dvd _ _))
        ((pow_dvd_pow p (min_le_right _ _)).trans (Nat.ordProj_dvd _ _)))
    rw [add_mul, one_mul, pow_add]
    exact h.trans (Nat.mul_le_mul_left _ ((Nat.le_of_dvd (hu i hi).1
      (Nat.ordProj_dvd _ _)).trans (hu i hi).2))
  have hP : (∏ i ∈ range (2^d), part P i) ≤ (B^((d+1)*P.card))^(2^d) := by
    unfold part
    rw [Finset.prod_comm]
    refine (prod_le_prod (fun _ _ => Nat.zero_le _) (fun p _ => col p)).trans_eq ?_
    rw [prod_const, ← pow_mul, ← pow_mul, mul_right_comm]
  have hQ : (∏ i ∈ range (2^d), part Q i) ≤ (B^R)^(2^d) := by
    rw [hs, block_prod, ← pow_mul, show R*(J*H)=R*H*J by ring, pow_mul]
    refine (prod_le_prod (fun _ _ => Nat.zero_le _) (g:= fun _ => B^(R*H)) ?_).trans_eq
      (by rw [prod_const, card_range])
    intro k hk
    have h (i : ℕ) (hi : i < H) : k*H+i < 2^d := by
      have hh' := Nat.mul_le_mul_right H (mem_range.mp hk)
      rw [Nat.succ_mul] at hh'
      omega
    refine (side (fun j => u (k*H+j)) Q B H E hh hp (fun i hi => (hu _ (h i hi)).1)
      (fun i hi => he _ (h i hi)) ?_ hb).trans (Nat.pow_le_pow_right hb hR)
    intro i hi j hj hne
    rcases lt_or_gt_of_ne hne with hjj | hii
    · exact (hg _ _ (Nat.add_lt_add_left hjj _) (h j hj)).trans
        (Nat.pow_le_pow_right hb (by omega))
    rw [Nat.gcd_comm]
    exact (hg _ _ (Nat.add_lt_add_left hii _) (h i hi)).trans
      (Nat.pow_le_pow_right hb (by omega))
  have row (i) (hi : i ∈ range (2^d)) : u i ≤ part P i * part Q i := by
    have Hpos := (hu i (mem_range.mp hi)).1
    let F := fun p => p^((u i).factorization p)
    have one (p : ℕ) : 1 ≤ F p := by
      unfold F
      by_cases h : p = 0
      · simp [h]
      exact Nat.succ_le_of_lt (pow_pos (Nat.pos_of_ne_zero h) _)
    refine (Nat.prod_primeFactors_pow_factorization Hpos.ne').le.trans
      ((prod_le_prod_of_subset_of_one_le (f:=F) (hd i (mem_range.mp hi))
        (fun _ _ => Nat.zero_le _) (fun p _ _ => one p)).trans ?_)
    exact (Nat.le_mul_of_pos_right _ (prod_pos fun p _ => one p)).trans_eq (prod_union_inter (s₁:=P) (s₂:=Q) (f:=F))
  have hprod : (∏ i ∈ range (2^d), u i) ≤ (B^((d+1)*P.card + R))^(2^d) := by
    refine (prod_le_prod (fun _ _ => Nat.zero_le _) row).trans ?_
    rw [prod_mul_distrib, pow_add, mul_pow]
    exact Nat.mul_le_mul hP hQ
  by_contra! h
  refine (not_lt_of_ge hprod) ?_
  have eqs : (B^((d+1)*P.card + R))^(2^d) =
      ∏ _i ∈ range (2^d), B^((d+1)*P.card + R) := by rw [prod_const, card_range]
  rw [eqs]
  exact prod_lt_prod_of_nonempty (fun _ _ => by positivity) (fun i hi => h i (mem_range.mp hi))
    ⟨0, mem_range.mpr (by positivity)⟩

private lemma den_div (a : ℤ) {b : ℕ} (hb : b ≠ 0) :
    ((a : ℚ) / (b : ℚ)).den ∣ b ∧ ((a : ℚ) / (b : ℚ)).num.natAbs ≤ a.natAbs := by
  rw [show (a : ℚ) / (b : ℚ) = Rat.divInt a (b : ℤ) by
    rw [Rat.divInt_eq_div]; push_cast; rfl]
  refine ⟨Int.natCast_dvd_natCast.mp (Rat.den_dvd a b), ?_⟩
  by_cases ha : a = 0
  · simp [ha, Rat.divInt_eq_div]
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr ha)
    (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd a (by exact_mod_cast hb : (b:ℤ) ≠ 0)))

private lemma den_add (x y : ℚ) : (x+y).den ∣ x.den * y.den ∧
    (x+y).num.natAbs ≤ x.num.natAbs*y.den + x.den*y.num.natAbs := by
  rw [Rat.add_num_den, Rat.divInt_eq_div, ← Nat.cast_mul]
  have e := den_div (x.num * ↑y.den + ↑x.den * y.num) (Nat.mul_ne_zero x.den_ne_zero y.den_ne_zero)
  exact ⟨e.1, e.2.trans (by simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_add_le (x.num * ↑y.den) (↑x.den * y.num))⟩

private lemma hgt {w : ℕ → ℤ} {a b B : ℕ} (hb : b ≤ B)
    (hw : ∀ i, (w i).natAbs ≤ B) :
    let q := ∑ i ∈ Ioc a b, (w i : ℚ) / i
    q.num.natAbs ≤ (2*B)^(b-a) ∧ q.den ≤ (2*B)^(b-a) := by
  induction b with
  | zero => simp
  | succ b ih =>
    by_cases ha : a ≤ b
    · rw [sum_Ioc_succ_top ha, Nat.succ_sub ha, pow_succ]
      let x := ∑ i ∈ Ioc a b, (w i : ℚ) / i
      let y := (w (b+1) : ℚ) / ((b+1 : ℕ) : ℚ)
      have hx : x.num.natAbs ≤ (2*B)^(b-a) ∧ x.den ≤ (2*B)^(b-a) := ih (by omega)
      have hy : y.num.natAbs ≤ B ∧ y.den ≤ B := by
        have e := den_div (w (b+1)) (Nat.succ_ne_zero b)
        exact ⟨e.2.trans (hw _), (Nat.le_of_dvd (by omega) e.1).trans hb⟩
      refine ⟨(den_add x y).2.trans ?_, (Nat.le_of_dvd (by positivity) (den_add x y).1).trans ?_⟩
      · exact (Nat.add_le_add (Nat.mul_le_mul hx.1 hy.2) (Nat.mul_le_mul hx.2 hy.1)).trans_eq (by ring)
      exact Nat.mul_le_mul hx.2 (by omega)
    simp [Ioc_eq_empty_of_le (by omega : b+1 ≤ a), Nat.sub_eq_zero_of_le (by omega : b+1 ≤ a)]

private lemma dif_num (x y : ℚ) : x.num.natAbs.gcd y.num.natAbs ∣ (x-y).num.natAbs := by
  let g := x.num.natAbs.gcd y.num.natAbs
  have gx : g ∣ x.num.natAbs := Nat.gcd_dvd_left _ _
  have gy : g ∣ y.num.natAbs := Nat.gcd_dvd_right _ _
  have h : x-y = Rat.divInt (x.num * ↑y.den - y.num * ↑x.den) (↑x.den * ↑y.den) := by
    rw [← Rat.divInt_sub_divInt x.num y.num (by exact_mod_cast x.den_ne_zero : (x.den : ℤ) ≠ 0)
      (by exact_mod_cast y.den_ne_zero : (y.den : ℤ) ≠ 0), Rat.num_divInt_den, Rat.num_divInt_den]
  obtain ⟨c,cn,cd⟩ := Rat.num_den_mk (by exact_mod_cast Nat.mul_ne_zero x.den_ne_zero y.den_ne_zero) h
  have hn : (g : ℤ) ∣ c * (x-y).num := by
    rw [← cn]
    exact dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr gx) _)
      (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr gy) _)
  have cop := (x.reduced.of_dvd_left gx).mul_right (y.reduced.of_dvd_left gy)
  have cc : c.natAbs ∣ x.den * y.den := by
    have := congrArg Int.natAbs cd
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at this
    exact ⟨_, this⟩
  have hn' := Int.natCast_dvd.mp hn
  rw [Int.natAbs_mul] at hn'
  exact (cop.of_dvd_right cc).dvd_of_dvd_mul_left hn'

private lemma near_den (x y : ℚ) (hne : x ≠ y) (hs : y.num.natAbs ≤ x.num.natAbs) :
    min x.den y.den ≤ 2 * x.num.natAbs * (x-y).den := by
  have hx (q : ℚ) : |q| * q.den = (q.num.natAbs : ℚ) := by
    conv_lhs => lhs; arg 1; rw [← Rat.num_div_den q]
    rw [abs_div, abs_of_nonneg (by positivity : (0:ℚ) ≤ q.den), div_mul_cancel₀ _ (by positivity)]
    simp
  have h : (1:ℚ) ≤ |x-y| * (x-y).den := by
    rw [hx]
    exact_mod_cast Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (sub_ne_zero.mpr hne))
  let m : ℚ := ↑(min x.den y.den)
  have hm : |x-y| * m ≤ 2 * (x.num.natAbs : ℚ) := calc
    _ ≤ (|x| + |y|) * m := mul_le_mul_of_nonneg_right (abs_sub _ _) (by unfold m; positivity)
    _ ≤ |x| * x.den + |y| * y.den := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (by unfold m; exact_mod_cast min_le_left _ _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (by unfold m; exact_mod_cast min_le_right _ _) (abs_nonneg _))
    _ ≤ _ := by rw [hx, hx, two_mul]; exact add_le_add le_rfl (by exact_mod_cast hs)
  have e : m ≤ 2 * (x.num.natAbs : ℚ) * (x-y).den := by
    calc
      _ ≤ (|x-y| * (x-y).den) * m := le_mul_of_one_le_left (by unfold m; positivity) h
      _ = _ := mul_right_comm _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hm (by positivity)
  unfold m at e
  exact_mod_cast e

private lemma block_denom (w : ℕ → ℤ) (n p : ℕ) (hp : p.Prime)
    (ha : ¬ p ∣ (∑ i ∈ Ioc 0 n, (w i : ℚ) / i).den) :
    p ∣ (∑ j ∈ Ioc 0 (n/p), (w (p*j) : ℚ) / j).num.natAbs := by
  let f : ℕ → ℚ := fun i => (w i : ℚ) / i
  let S := Ioc 0 n
  let T := S.filter (fun i => ¬p ∣ i)
  have aux (U : Finset ℕ) (hu : U ⊆ T) : ¬p ∣ (∑ i ∈ U, f i).den := by
    induction U using Finset.induction_on with
    | empty => simpa using hp.not_dvd_one
    | @insert i U hi ih =>
      rw [sum_insert hi]
      have h := mem_filter.mp (hu (mem_insert_self i U))
      intro he
      rcases hp.dvd_or_dvd (he.trans (den_add (f i) (∑ j ∈ U, f j)).1) with h₁|h₂
      · exact h.2 (h₁.trans (den_div _ (mem_Ioc.mp h.1).1.ne').1)
      exact ih (Subset.trans (subset_insert _ _) hu) h₂
  let y := (∑ i ∈ S, f i) - ∑ i ∈ T, f i
  have hy : ¬ p ∣ y.den := by
    unfold y
    rw [sub_eq_add_neg]
    intro hd
    rcases hp.dvd_or_dvd (hd.trans (den_add _ _).1) with h₁ | h₂
    · exact ha h₁
    rw [Rat.neg_den] at h₂
    exact aux T (Subset.refl _) h₂
  have eq : (∑ j ∈ Ioc 0 (n/p), (w (p*j) : ℚ) / j) = p * y := by
    have hY : y = ∑ i ∈ S with p ∣ i, f i :=
      sub_eq_of_eq_add (sum_filter_add_sum_filter_not S (fun i => p ∣ i) f).symm
    rw [hY, Finset.mul_sum]
    refine sum_bij (fun j _ => p*j) ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨hj1, hj2⟩ := mem_Ioc.mp hj
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hp.pos hj1,
        by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).mp hj2⟩, dvd_mul_right p j⟩
    · intro i _ j _ h
      exact Nat.mul_left_cancel hp.pos h
    · intro i hi
      obtain ⟨hi', j, rfl⟩ := mem_filter.mp hi
      have h := mem_Ioc.mp hi'
      exact ⟨j, mem_Ioc.mpr ⟨Nat.pos_of_mul_pos_left h.1,
        (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [mul_comm]; exact h.2)⟩, rfl⟩
    · intro j hj
      have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      dsimp only [f]
      rw [Nat.cast_mul, div_mul_eq_div_div, ← mul_div_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hpq]
  rw [eq]
  let z : ℚ := p * y
  have hn : z.num * (y.den : ℤ) = (p : ℤ) * y.num * z.den := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [← Rat.mul_den_eq_num z, ← Rat.mul_den_eq_num y]
    unfold z
    ring
  have hm : (p : ℤ) ∣ z.num * (y.den : ℤ) := by rw [hn]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hh := Int.natCast_dvd.mp hm
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hh
  exact (hp.coprime_iff_not_dvd.mpr hy).dvd_of_dvd_mul_right hh

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c8f0c13590b76206e55405f7cc6cb0f58766b4e8/reductions/oeis-a247834.R2.lean#L38-L58 (via LTS Wiki)
theorem count_dyadic (h : ℕ) :
    2^h ≤ h+1 + h*(2^h).primeCounting := by
  have lo := Chebyshev.psi_ge (2^h)
  have hi := Chebyshev.psi_le_primeCounting_mul_log (2^h)
  have hlog : Real.log ((2^h : ℕ) : ℝ) = (h : ℝ)*Real.log 2 := by
    simp only [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have h1 : 1 ≤ (2:ℝ)^h := one_le_pow₀ (by norm_num)
  have extra : Real.log (((2^h : ℕ) : ℝ)+1) ≤ ((h:ℝ)+1)*Real.log 2 := by
    calc Real.log (((2^h : ℕ) : ℝ)+1) ≤ Real.log ((2:ℝ)^(h+1)) := by
          apply Real.log_le_log (by positivity)
          push_cast
          rw [pow_succ]
          linarith
      _ = ((h:ℝ)+1)*Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  rw [hlog] at hi
  have comb : ((2^h : ℕ) : ℝ)*Real.log 2 ≤
      (((h+1+h*(2^h).primeCounting : ℕ) : ℝ))*Real.log 2 := by
    push_cast
    push_cast at lo hi extra
    nlinarith [lo,hi,extra]
  exact_mod_cast (le_of_mul_le_mul_right comb (Real.log_pos (by norm_num : (1:ℝ)<2)))

private lemma primes_dyadic : ∃ d₀ : ℕ, ∀ d ≥ d₀,
    2^d ≤ d * (((2^(d+4) : ℕ).primesLE \ (2^d : ℕ).primesLE).card) := by
  have hp := Chebyshev.eventually_primeCounting_le (Real.log_pos (show (1:ℝ)<2 by norm_num))
  obtain ⟨x, hx⟩ := eventually_atTop.1 hp
  obtain ⟨m, hm⟩ := exists_nat_gt x
  refine ⟨m+4, ?_⟩
  intro d hd
  have hdom : x ≤ ↑(2^d : ℕ) := hm.le.trans (by exact_mod_cast (le_trans (by omega : m≤d)
    (Nat.lt_two_pow_self (n:=d)).le))
  have hlog := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have a := hx _ hdom
  rw [Nat.floor_natCast, show Real.log 4 = 2 * Real.log 2 by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num] at a
  have aa := (le_div_iff₀ (Real.log_pos (by exact_mod_cast
    (show 1 < (2:ℕ)^d from one_lt_pow₀ (by decide) (by omega))))).mp a
  have hu : d * (2^d).primeCounting ≤ 3 * 2^d := by
    have lr : Real.log ((2^d : ℕ) : ℝ) = d * Real.log 2 := by simp [Real.log_pow]
    rw [lr] at aa
    have hu' : (↑(d * (2^d).primeCounting : ℕ) : ℝ) * Real.log 2 ≤
        (↑(3 * 2^d : ℕ) : ℝ) * Real.log 2 := by
      push_cast at aa ⊢
      linarith
    exact_mod_cast le_of_mul_le_mul_right hu' hlog
  have hh := count_dyadic (d+4)
  have hpow := Nat.lt_two_pow_self (n:=d)
  have mm : d+4 ≤ 2*d := by omega
  rw [pow_add] at hh
  have hl : 4 * 2^d ≤ d * (2^(d+4)).primeCounting := by
    have := Nat.mul_le_mul_right (2^(d+4)).primeCounting mm
    rw [pow_add] at this ⊢
    rw [mul_assoc] at this
    norm_num at hh this ⊢
    omega
  rw [card_sdiff_of_subset (Nat.primesLE_mono (Nat.pow_le_pow_right (by decide) (by omega : d ≤ d+4)))]
  have count (n : ℕ) : n.primesLE.card = n.primeCounting :=
    (Nat.count_eq_card_filter_range Nat.Prime (n+1)).symm
  rw [count, count, Nat.mul_sub]
  omega

private lemma dilate_first {t p : ℕ} (ht : 0 < t) (hp : p.Prime) (hpt : t < p)
    (w : ℕ → ℤ) (hw : Function.Periodic w t) (hne : ∃ i, w i ≠ 0) :
    ∃ k ∈ Ioc 0 t, w (p*k) ≠ 0 ∧ ∀ j, 0 < j → j < k → w (p*j) = 0 := by
  have hc := hp.coprime_iff_not_dvd.mpr (fun h => hpt.not_ge (Nat.le_of_dvd ht h))
  obtain ⟨i, hi⟩ := hne
  let a := (↑p : ZMod t)⁻¹.val * i
  have hh : p*a ≡ i [MOD t] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    unfold a
    rw [Nat.cast_mul, Nat.cast_mul, ← mul_assoc, ZMod.mul_val_inv hc, one_mul]
  have hz : w (p*(a%t)) = w i := by
    rw [← hw.map_mod_nat, Nat.mul_mod_mod, show (p*a)%t = i%t from hh, hw.map_mod_nat]
  have h : ∃ j : ℕ, 0 < j ∧ w (p*j) ≠ 0 := by
    refine ⟨a%t+t, by omega, ?_⟩
    have hper : w (p*(a%t)+p*t) = w (p*(a%t)) := by simpa using hw.nat_mul p (p*(a%t))
    rwa [Nat.mul_add, hper, hz]
  have hmin := Nat.find_spec h
  refine ⟨Nat.find h, mem_Ioc.mpr ⟨hmin.1, ?_⟩, hmin.2, ?_⟩
  · by_contra! lt
    have pos : 0 < Nat.find h - t := by omega
    have heq : w (p*(Nat.find h-t)) = w (p*Nat.find h) := by
      have hr : w (p*(Nat.find h-t)+p*t) = w (p*(Nat.find h-t)) := by
        simpa using hw.nat_mul p (p*(Nat.find h-t))
      rwa [← mul_add, Nat.sub_add_cancel lt.le, eq_comm] at hr
    exact Nat.find_min h (show Nat.find h - t < Nat.find h by omega)
      ⟨pos, by rw [heq]; exact hmin.2⟩
  intro j hj hlt
  exact not_not.mp (fun hn => Nat.find_min h hlt ⟨hj,hn⟩)

private lemma forced (w : ℕ → ℤ) (n p k : ℕ) (hp : p.Prime)
    (hk : n / p = k) (hpw : (w (p*k)).natAbs < p) (hn : w (p*k) ≠ 0)
    (hend : 0 < k) (hz : ∀ j, 0 < j → j < k → w (p*j) = 0) :
    p ∣ (∑ i ∈ Ioc 0 n, (w i:ℚ) / i).den := by
  by_contra h
  have hh := block_denom w n p hp h
  rw [hk, sum_eq_single_of_mem k (mem_Ioc.mpr ⟨hend,le_rfl⟩)] at hh
  · have hm : (w (p*k) : ℚ) / k ≠ 0 :=
      div_ne_zero (by exact_mod_cast hn) (by positivity)
    exact hpw.not_ge ((Nat.le_of_dvd (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hm)) hh).trans
      (den_div (w (p*k)) hend.ne').2)
  intro j hj hjk
  have h' := mem_Ioc.mp hj
  rw [hz j h'.1 (lt_of_le_of_ne h'.2 hjk), Int.cast_zero, zero_div]

open Polynomial

private lemma periodic_inj (w : ℕ → ℤ) (t : ℕ) (ht : 0 < t)
    (hw : Function.Periodic w t) (hne : ∃ i, w i ≠ 0) (r : ℕ) (hr : r < t) :
    ∃ m : ℕ, Function.Injective (fun k : ℕ =>
      ∑ i ∈ Ioc 0 (r+(m+k)*t), (w i : ℚ) / i) := by
  let S := Ioc r (r+t)
  let F : ℕ → Polynomial ℚ := fun i => X + C (i:ℚ)
  let P := ∑ i ∈ S, C (w i:ℚ) * ∏ j ∈ S.erase i, F j
  have nz : P ≠ 0 := by
    obtain ⟨k,hk⟩ := hne
    obtain ⟨i,hi,wi⟩ : ∃ i ∈ S, w i ≠ 0 := by
      have hk' := hw.map_mod_nat k
      have hb := Nat.mod_lt k ht
      by_cases h : k%t ≤ r
      · refine ⟨k%t+t, mem_Ioc.mpr (by omega), ?_⟩
        rwa [hw, hk']
      exact ⟨k%t, mem_Ioc.mpr (by omega), by rwa [hk']⟩
    have hx : P.eval (-(i : ℚ)) ≠ 0 := by
      unfold P
      rw [eval_finsetSum, sum_eq_single_of_mem i hi]
      · rw [eval_mul, eval_C, eval_prod]
        refine mul_ne_zero (by exact_mod_cast wi) (prod_ne_zero_iff.mpr ?_)
        intro j hj
        simp only [F, eval_add, eval_X, eval_C]
        rw [add_comm, ← sub_eq_add_neg]
        exact sub_ne_zero.mpr (by exact_mod_cast (mem_erase.mp hj).1)
      intro j _ hji
      rw [eval_mul, eval_prod, prod_eq_zero (mem_erase.mpr ⟨Ne.symm hji, hi⟩), mul_zero]
      simp [F]
    intro hp
    exact hx (by rw [hp, eval_zero])
  let T (k : ℕ) := ∑ i ∈ Ioc 0 (r+k*t), (w i:ℚ) / i
  have inc (k : ℕ) : P.eval (↑(k*t):ℚ) =
      (T (k+1)-T k) * ∏ i ∈ S, (((k*t:ℕ):ℚ) + (i:ℚ)) := by
    have extn : T (k+1)-T k = ∑ i ∈ S, (w i:ℚ) / ((↑(k*t):ℚ)+i) := by
      unfold T
      rw [Nat.succ_mul, ← add_assoc, ← sum_Ioc_consecutive _ (Nat.zero_le (r+k*t)) (Nat.le_add_right _ t),
        add_sub_cancel_left]
      symm
      refine sum_bij (fun i _ => i+k*t) ?_ ?_ ?_ ?_
      · intro i hi
        have := mem_Ioc.mp hi
        exact mem_Ioc.mpr (by omega)
      · intro i _ j _ ij
        omega
      · intro i hi
        have := mem_Ioc.mp hi
        exact ⟨i-k*t, mem_Ioc.mpr (by omega), by omega⟩
      intro i _
      have h := hw.nat_mul k i
      simp only [Nat.cast_id] at h
      rw [h, Nat.cast_add, add_comm (i:ℚ)]
    rw [extn, sum_mul]
    unfold P
    rw [eval_finsetSum]
    refine sum_congr rfl fun i hi => ?_
    have hi0 : 0 < i := Nat.zero_le r |>.trans_lt (mem_Ioc.mp hi).1
    change _ = (w i:ℚ) / ((↑(k*t):ℚ)+i) * (∏ j ∈ S, (((k*t:ℕ):ℚ) + (j:ℚ)))
    rw [eval_mul, eval_prod, eval_C, ← prod_erase_mul _ _ hi,
      mul_comm (∏ j ∈ S.erase i, (((k*t:ℕ):ℚ) + (j:ℚ))), ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    simp [F]
  have pp (k : ℕ) : 0 < ∏ i ∈ S, (((k*t:ℕ):ℚ) + (i:ℚ)) := by
    apply prod_pos
    intro i hi
    have : 0 < i := (Nat.zero_le r).trans_lt (mem_Ioc.mp hi).1
    positivity
  rcases (leadingCoeff_ne_zero.mpr nz).lt_or_gt with l|l
  · have hneg : ∀ᶠ x : ℚ in atTop, 0 < (-P).eval x :=
      (-P).isEquivalent_atTop_lead.eventually_pos (by
        filter_upwards [eventually_gt_atTop (0:ℚ)] with x hx
        rw [leadingCoeff_neg]
        exact mul_pos (neg_pos.mpr l) (pow_pos hx _))
    obtain ⟨m, hm⟩ := eventually_atTop.mp
      ((tendsto_natCast_atTop_atTop (R := ℚ)).eventually hneg)
    suffices h : StrictAnti (fun k => T (m+k)) from ⟨m, h.injective⟩
    apply strictAnti_nat_of_succ_lt
    intro k
    have h := hm ((m+k)*t) ((Nat.le_add_right m k).trans
      (Nat.le_mul_of_pos_right _ ht))
    rw [eval_neg, inc, ← neg_mul, mul_pos_iff_of_pos_right (pp _), neg_pos, sub_neg] at h
    exact h
  have hpos : ∀ᶠ x : ℚ in atTop, 0 < P.eval x :=
    P.isEquivalent_atTop_lead.eventually_pos (by
      filter_upwards [eventually_gt_atTop (0:ℚ)] with x hx
      exact mul_pos l (pow_pos hx _))
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop (R := ℚ)).eventually hpos)
  suffices h : StrictMono (fun k => T (m+k)) from ⟨m, h.injective⟩
  apply strictMono_nat_of_lt_succ
  intro k
  have h := hm ((m+k)*t) ((Nat.le_add_right m k).trans (Nat.le_mul_of_pos_right _ ht))
  rw [inc, mul_pos_iff_of_pos_right (pp _), sub_pos] at h
  exact h

private lemma no_zeros (w : ℕ → ℤ) {t : ℕ} (ht : 0 < t) (hw : Function.Periodic w t)
    (hne : ∃ i, w i ≠ 0) :
    ∃ l, ∀ n ≥ l, (∑ i ∈ Ioc 0 n, (w i:ℚ)/i) ≠ 0 := by
  let F := fun n => ∑ i ∈ Ioc 0 n, (w i:ℚ)/i
  have he : ∀ᶠ n : ℕ in atTop, ∀ r ∈ range t, F (r+n*t) ≠ 0 := by
    rw [eventually_all_finset]
    intro r hr
    obtain ⟨m,hm⟩ := periodic_inj w t ht hw hne r (mem_range.mp hr)
    by_cases h : ∃ j : ℕ, F (r+(m+j)*t) = 0
    · obtain ⟨j,hj⟩ := h
      filter_upwards [eventually_gt_atTop (m+j)] with k hk
      intro hnk
      have h' : F (r+(m+(k-m))*t) = F (r+(m+j)*t) := by
        rw [Nat.add_sub_of_le (show m ≤ k by omega), hnk, hj]
      have := hm h'
      omega
    push Not at h
    filter_upwards [eventually_ge_atTop m] with k hk
    simpa only [Nat.add_sub_of_le hk] using h (k-m)
  obtain ⟨M, hM⟩ := eventually_atTop.mp he
  refine ⟨M*t, fun n hn => ?_⟩
  have hv := hM (n/t) ((Nat.le_div_iff_mul_le ht).mpr hn) (n%t)
    (mem_range.mpr (Nat.mod_lt _ ht))
  rwa [Nat.mod_add_div'] at hv

private lemma forced_prefixes (w : ℕ → ℤ) {t : ℕ} (ht : 0 < t)
    (hw : Function.Periodic w t) (hne : ∃ i, w i ≠ 0) :
    ∃ K : ℕ, ∀ p : ℕ, p.Prime → t < p → ∀ k ≥ K, (∑ j ∈ Ioc 0 k, (w (p*j):ℚ)/j) ≠ 0 := by
  have he : ∀ᶠ k : ℕ in atTop, ∀ a ∈ range t,
      (∃ i, w (a*i) ≠ 0) → (∑ j ∈ Ioc 0 k, (w (a*j):ℚ)/j) ≠ 0 := by
    rw [eventually_all_finset]
    intro a _
    by_cases hm : ∃ i, w (a*i) ≠ 0
    · have hper : Function.Periodic (fun j => w (a*j)) t := by
        intro j
        dsimp
        rw [mul_add]
        simpa using hw.nat_mul a (a*j)
      obtain ⟨m,h⟩ := no_zeros _ ht hper hm
      filter_upwards [eventually_ge_atTop m] with k hk
      exact fun _ => h k hk
    exact Eventually.of_forall fun _ h => (hm h).elim
  obtain ⟨K,hK⟩ := eventually_atTop.mp he
  refine ⟨K, ?_⟩
  intro p hp htp k hk
  obtain ⟨i, -, hi, -⟩ := dilate_first ht hp htp w hw hne
  have heq (j : ℕ) : w (p % t * j) = w (p*j) := by
    rw [← hw.map_mod_nat, Nat.mod_mul_mod, hw.map_mod_nat]
  have := hK k hk (p % t) (mem_range.mpr (Nat.mod_lt _ ht)) ⟨i, by rwa [heq]⟩
  simpa only [heq] using this

private lemma band (w : ℕ → ℤ) {t : ℕ} (ht : 0 < t) (hw : Function.Periodic w t)
    (hne : ∃ i, w i ≠ 0) {d c : ℕ} (hd : c ≤ d) (hc : (4*t+2)*t ≤ 2^c)
    (hh : t ≤ 2^d) (hw' : ∀ i, (w i).natAbs ≤ 2^d)
    (hq : 2^(d+c) ≤ (d+c) * (((2^(d+c+4) : ℕ).primesLE \ (2^(d+c) : ℕ).primesLE).card)) :
    ∃ a Z : ℕ, 2^d ≤ a ∧ a+2*2^d ≤ (32*2^c)*2^d ∧
      2^d ≤ (2*(16*2^c+1)*t)*Z ∧
      ∀ n, a*t ≤ n → n ≤ (a+2*2^d)*t → 2^Z ≤ (∑ i ∈ Ioc 0 n, (w i:ℚ)/i).den := by
  let L := 2^d
  let C := 2^c
  let T := (2^(d+c+4) : ℕ).primesLE \ (2^(d+c) : ℕ).primesLE
  have hl : 0 < L := by unfold L; positivity
  have hC : 1 ≤ C := Nat.succ_le_of_lt (by unfold C; positivity)
  have hL : L ≤ C*L := Nat.le_mul_of_pos_left _ hC
  have ht' : ∀ p ∈ T, p.Prime ∧ C*L < p ∧ p ≤ 16*C*L := by
    intro p hp
    have hp := Finset.mem_sdiff.mp hp
    rw [Nat.mem_primesLE, Nat.mem_primesLE, pow_add 2 (d+c), pow_add 2 d] at hp
    refine ⟨hp.1.2, ?_, ?_⟩
    · rw [mul_comm]
      exact not_le.mp fun h => hp.2 ⟨h,hp.1.2⟩
    exact hp.1.1.trans_eq (by unfold L C; ring)
  have hdil (p) (hp : p ∈ T) := dilate_first ht (ht' p hp).1
    (lt_of_le_of_lt (hh.trans hL) (ht' p hp).2.1) w hw hne
  choose! k hk using hdil
  let V := range (16*C+1) ×ˢ Ioc 0 t
  let r := 4*L*t
  have hr : L ≤ r := (show L ≤ 4*L by omega).trans (Nat.le_mul_of_pos_right _ ht)
  let f := fun p => (p/r,k p)
  have hmap (p) (hp : p ∈ T) : f p ∈ V := by
    apply mem_product.mpr
    refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_of_le_mul ?_)), (hk p hp).1⟩
    exact (ht' p hp).2.2.trans ((Nat.mul_le_mul_left _ hr).trans_eq (mul_comm _ _))
  have hv : V.Nonempty := ⟨(0,t), mem_product.mpr ⟨mem_range.mpr (by omega),mem_Ioc.mpr ⟨ht,le_rfl⟩⟩⟩
  obtain ⟨⟨j,u⟩, hj, hsize⟩ : ∃ b ∈ V, T.card ≤ V.card * (T.filter (fun p => f p = b)).card := by
    obtain ⟨b,hb,he⟩ := exists_max_image V (fun b => (T.filter (fun p => f p = b)).card) hv
    refine ⟨b,hb,?_⟩
    by_contra! hx
    obtain ⟨b',hb',he'⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmap hx
    exact he'.not_ge (he b' hb')
  let U := T.filter fun p => f p = (j,u)
  have hU (p) (hp : p ∈ U) : p ∈ T ∧ p/r = j ∧ k p = u := by
    simpa [U,f] using hp
  have hlower : L ≤ 2*(16*C+1)*t*(d*U.card) := by
    have he : V.card = (16*C+1)*t := by simp [V]
    rw [he] at hsize
    calc
      L ≤ 2^(d+c) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ (d+c)*T.card := hq
      _ ≤ (2*d) * ((16*C+1)*t*U.card) := Nat.mul_le_mul (by omega) hsize
      _ = _ := by ring
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < U.card by
    by_contra! hz
    rw [show U.card=0 by omega] at hlower
    simp at hlower
    omega)
  let a := u*(j+1)*(4*L)
  have htj := mem_Ioc.mp (mem_product.mp hj).2
  have ha : L ≤ a := (show L ≤ 4*L by omega).trans (Nat.le_mul_of_pos_left _
    (Nat.mul_pos htj.1 (Nat.succ_pos _)))
  have win (q) (h : q ∈ U) : u*q ≤ a*t ∧ (a+2*L)*t < (u+1)*q := by
    have hh' := hU q h
    have hqr := Nat.lt_mul_div_succ q (hl.trans_le hr)
    have hrq := Nat.div_mul_le_self q r
    rw [hh'.2.1] at hqr hrq
    refine ⟨(Nat.mul_le_mul_left u hqr.le).trans_eq (by unfold a r; ring), ?_⟩
    calc
      (a+2*L)*t = u*(j*r) + (4*u+2)*t*L := by unfold a r; ring
      _ ≤ u*q+C*L := Nat.add_le_add (Nat.mul_le_mul_left _ hrq) (Nat.mul_le_mul_right _
        ((Nat.mul_le_mul_right t (show 4*u+2 ≤ 4*t+2 by omega)).trans hc))
      _ < u*q+q := Nat.add_lt_add_left (ht' q hh'.1).2.1 _
      _ = _ := by ring
  have hupp : a + 2*L ≤ (32*C)*L := by
    have h1 := (win p hp).2
    have h2 := (ht' p (hU p hp).1).2.2
    have hh2 : u+1 ≤ 2*t := by omega
    have h3 : (a+2*L)*t < (32*C*L)*t :=
      h1.trans_le ((Nat.mul_le_mul hh2 h2).trans_eq (by ring))
    exact (Nat.lt_of_mul_lt_mul_right h3).le
  refine ⟨a,d*U.card,ha,hupp,hlower,?_⟩
  intro n hn hn'
  have div (q) (h : q ∈ U) : q ∣ (∑ i ∈ Ioc 0 n, (w i:ℚ)/i).den := by
    have hv' := hU q h
    have hq' := ht' q hv'.1
    have hu := hk q hv'.1
    rw [hv'.2.2] at hu
    have eq : n/q = u := by
      have h1 := (Nat.le_div_iff_mul_le hq'.1.pos).mpr ((win q h).1.trans hn)
      have h2 := (Nat.div_lt_iff_lt_mul hq'.1.pos).mpr (hn'.trans_lt (win q h).2)
      omega
    exact forced w n q u hq'.1 eq ((hw' _).trans_lt (hL.trans_lt hq'.2.1)) hu.2.1 htj.1 hu.2.2
  have hl2 : (∏ _i ∈ U, 2^d) ≤ ∏ q ∈ U, q :=
    prod_le_prod (fun _ _ => Nat.zero_le _) (fun q h => hL.trans (ht' q (hU q h).1).2.1.le)
  rw [prod_const, ← pow_mul] at hl2
  exact hl2.trans (Nat.le_of_dvd (by positivity) (prod_primes_dvd _
    (fun q h => Nat.prime_iff.mp (ht' q (hU q h).1).1) div))

private lemma remove_p (w : ℕ → ℤ) (n p : ℕ) (hp : p.Prime)
    (h : (∑ j ∈ Ioc 0 (n/p), (w (p*j) : ℚ) / j) = 0) :
    (∑ i ∈ Ioc 0 n, (w i:ℚ)/i) = ∑ i ∈ Ioc 0 n with ¬ p ∣ i, (w i:ℚ)/i := by
  let f : ℕ → ℚ := fun i => (w i : ℚ) / i
  let S := Ioc 0 n
  let T := S.filter (fun i => ¬p ∣ i)
  let y := (∑ i ∈ S, f i) - ∑ i ∈ T, f i
  have eq : (∑ j ∈ Ioc 0 (n/p), (w (p*j) : ℚ) / j) = p * y := by
    have hY : y = ∑ i ∈ S with p ∣ i, f i :=
      sub_eq_of_eq_add (sum_filter_add_sum_filter_not S (fun i => p ∣ i) f).symm
    rw [hY, Finset.mul_sum]
    refine sum_bij (fun j _ => p*j) ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨hj1, hj2⟩ := mem_Ioc.mp hj
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hp.pos hj1,
        by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).mp hj2⟩, dvd_mul_right p j⟩
    · intro i _ j _ h
      exact Nat.mul_left_cancel hp.pos h
    · intro i hi
      obtain ⟨hi', j, rfl⟩ := mem_filter.mp hi
      have h := mem_Ioc.mp hi'
      exact ⟨j, mem_Ioc.mpr ⟨Nat.pos_of_mul_pos_left h.1,
        (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [mul_comm]; exact h.2)⟩, rfl⟩
    · intro j hj
      have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      dsimp only [f]
      rw [Nat.cast_mul, div_mul_eq_div_div, ← mul_div_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hpq]
  rw [eq] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by exact_mod_cast hp.ne_zero))

private lemma sparse_primes (w : ℕ → ℤ) {t Y M T l : ℕ}
    (ht : 0 < t) (hw : Function.Periodic w t) (hb : ∀ j, (w j).natAbs ≤ T)
    (hm : M ≤ T) (hl : 2*T ≤ 2^l) :
    ∃ P : Finset ℕ, P.card ≤ Y+1 + t*(M+1)*(l*M) ∧
      ∀ p : ℕ, p.Prime → p ∉ P → Y < p ∧
        ∀ k ≤ M, p ∣ (∑ j ∈ Ioc 0 k, (w (p*j):ℚ)/j).num.natAbs →
          (∑ j ∈ Ioc 0 k, (w (p*j):ℚ)/j) = 0 := by
  let F (z : ℕ × ℕ) := (∑ j ∈ Ioc 0 z.2, (w (z.1*j):ℚ)/j).num.natAbs
  let V := range t ×ˢ range (M+1)
  let U := V.biUnion (fun z => (F z).primeFactors)
  have hsmall (z) (hz : z ∈ V) : (F z).primeFactors.card ≤ l*M := by
    have hz' : z.2 ≤ M := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hz).2)
    by_cases h : F z = 0
    · simp [h]
    apply (Nat.pow_le_pow_iff_right (show (1:ℕ)<2 by decide)).mp
    have hn : 2^(F z).primeFactors.card ≤ F z := by
      rw [← prod_const]
      exact (prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)).trans
        (Nat.le_of_dvd (Nat.pos_of_ne_zero h) (Nat.prod_primeFactors_dvd _))
    apply hn.trans
    have hx := (hgt (w:=fun j => w (z.1*j)) (a:=0) (hz'.trans hm) (fun _ => hb _)).1
    rw [Nat.sub_zero] at hx
    exact hx.trans (((Nat.pow_le_pow_left hl _).trans (Nat.pow_le_pow_right (by positivity) hz')).trans_eq
      (pow_mul 2 l M).symm)
  have hsize : U.card ≤ t*(M+1)*(l*M) := by
    refine card_biUnion_le.trans ((sum_le_card_nsmul V _ (l*M) hsmall).trans_eq ?_)
    simp [V]
  refine ⟨range (Y+1) ∪ U, (card_union_le _ _).trans (by rw [card_range]; omega), ?_⟩
  intro p hp hn
  rw [mem_union, not_or, mem_range] at hn
  refine ⟨by omega, ?_⟩
  intro k hk hd
  have eq : F (p%t,k) = (∑ j ∈ Ioc 0 k, (w (p*j):ℚ)/j).num.natAbs := by
    have heq (j) : w (p%t*j) = w (p*j) := by
      rw [← hw.map_mod_nat, Nat.mod_mul_mod, hw.map_mod_nat]
    simp only [F, heq]
  by_contra h
  apply hn.2
  refine mem_biUnion.mpr ⟨(p%t,k),mem_product.mpr
    ⟨mem_range.mpr (Nat.mod_lt _ ht),mem_range.mpr (by omega)⟩,?_⟩
  rw [eq]
  exact Nat.mem_primeFactors.mpr ⟨hp,hd,Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr h)⟩

private lemma adjacent (w : ℕ → ℤ) {n m T Z : ℕ} (hm : m ≤ T) (hn : n ≤ m)
    (hw : ∀ i, (w i).natAbs ≤ T)
    (h : (∑ i ∈ Ioc 0 m, (w i:ℚ)/i) ≠ ∑ i ∈ Ioc 0 n, (w i:ℚ)/i)
    (hm' : 2^Z ≤ (∑ i ∈ Ioc 0 m, (w i:ℚ)/i).den)
    (hn' : 2^Z ≤ (∑ i ∈ Ioc 0 n, (w i:ℚ)/i).den) :
    ∃ r, (r = n ∨ r = m) ∧
      2^Z ≤ 2 * (∑ i ∈ Ioc 0 r, (w i:ℚ)/i).num.natAbs * (2*T)^(m-n) := by
  let a (i : ℕ) : ℚ := (w i:ℚ)/i
  let x := ∑ i ∈ Ioc 0 m, a i
  let y := ∑ i ∈ Ioc 0 n, a i
  have hd : (x-y).den ≤ (2*T)^(m-n) := by
    unfold x y
    rw [← sum_Ioc_consecutive a (Nat.zero_le n) hn, add_sub_cancel_left]
    exact (hgt hm hw).2
  rcases le_total y.num.natAbs x.num.natAbs with hs | hs
  · exact ⟨m, Or.inr rfl, (le_min hm' hn').trans ((near_den x y h hs).trans
      (Nat.mul_le_mul_left _ hd))⟩
  have hd' : (y-x).den ≤ (2*T)^(m-n) := by rwa [← neg_sub x, Rat.neg_den]
  exact ⟨n, Or.inl rfl, (le_min hn' hm').trans ((near_den y x (Ne.symm h) hs).trans
    (Nat.mul_le_mul_left _ hd'))⟩

private lemma collect (w : ℕ → ℤ) (P Q : Finset ℕ) {t a T Z l C d H J E R : ℕ}
    (hT : T ≤ C*2^d) (hT' : (a+2*2^d)*t ≤ T) (hl : 2*T ≤ 2^l)
    (hw : ∀ j, (w j).natAbs ≤ T) (hc : 3*t ≤ C)
    (hi : Function.Injective (fun j : ℕ => ∑ i ∈ Ioc 0 ((a+j)*t), (w i:ℚ)/i))
    (hd : ∀ n, a*t ≤ n → n ≤ (a+2*2^d)*t → 2^Z ≤ (∑ i ∈ Ioc 0 n, (w i:ℚ)/i).den)
    (hh : 0 < H) (hs : 2^d = J*H)
    (ha : ∀ n, a*t ≤ n → n ≤ T → (∑ i ∈ Ioc 0 n, (w i:ℚ)/i).num.natAbs.primeFactors ⊆ P ∪ Q)
    (hq : ∀ p ∈ Q, p.Prime) (hqT : ∀ p ∈ Q, p ≤ T)
    (he : ∀ n, a*t ≤ n → n ≤ T → ∀ p ∈ Q,
      (∑ i ∈ Ioc 0 n, (w i:ℚ)/i).num.natAbs.factorization p ≤ E)
    (hR : E*Q.card + H*H*H ≤ R*H) :
    Z ≤ 1 + l*C*((d+1)*P.card + R + 1) := by
  let F (n : ℕ) := ∑ i ∈ Ioc 0 n, (w i:ℚ)/i
  let L (i : ℕ) := (a+2*i)*t
  let V (i : ℕ) := (a+2*i+1)*t
  let B := 2^(l*C)
  have hb : 0 < B := by unfold B; positivity
  have step {k j : ℕ} (hk : k ≤ C*j) : (2*T)^k ≤ B^j :=
    (Nat.pow_le_pow_left hl k).trans ((Nat.pow_le_pow_right (by positivity) hk).trans_eq
      (by unfold B; rw [← pow_mul, ← pow_mul, mul_assoc]))
  have bounds (i) (hi : i < 2^d) : a*t ≤ L i ∧ L i ≤ V i ∧ V i ≤ (a+2*2^d)*t :=
    ⟨Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul_right _ (by omega),
      Nat.mul_le_mul_right _ (by omega)⟩
  have select (i) : ∃ j : ℕ, (j = 2*i ∨ j = 2*i+1) ∧
      (i < 2^d → 2^Z ≤ 2 * (F ((a+j)*t)).num.natAbs * B) := by
    by_cases h : i < 2^d
    · obtain ⟨h1,h2,h3⟩ := bounds i h
      have h4 : F (V i) ≠ F (L i) := hi.ne (show 2*i+1 ≠ 2*i by omega)
      obtain ⟨r,er,hr⟩ := adjacent w (h3.trans hT') h2 hw h4 (hd _ (h1.trans h2) h3)
        (hd _ h1 (h2.trans h3))
      have hp : (2*T)^(V i-L i) ≤ B := by
        rw [← pow_one B]
        apply step
        unfold V L
        rw [Nat.succ_mul, Nat.add_sub_cancel_left]
        omega
      rcases er with rfl | rfl
      · exact ⟨2*i, Or.inl rfl, fun _ => hr.trans (Nat.mul_le_mul_left _ hp)⟩
      exact ⟨2*i+1, Or.inr rfl, fun _ => hr.trans (Nat.mul_le_mul_left _ hp)⟩
    exact ⟨2*i, Or.inl rfl, fun h' => (h h').elim⟩
  choose j hj hu using select
  let N (i : ℕ) := (a+j i)*t
  let u (i : ℕ) := (F (N i)).num.natAbs
  have NN (i) (i' : i < 2^d) : a*t ≤ N i ∧ N i ≤ T := by
    have hv := hj i
    exact ⟨Nat.mul_le_mul_right _ (Nat.le_add_right _ _),
      (Nat.mul_le_mul_right _ (by omega : a+j i ≤ a+2*2^d)).trans hT'⟩
  have pos (i) (i' : i < 2^d) : 0 < u i ∧ u i ≤ B^(2^d) := by
    have hu' : 0 < 2*u i*B := lt_of_lt_of_le (by positivity) (hu i i')
    refine ⟨Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right hu'), ?_⟩
    exact (hgt (a:=0) (NN i i').2 hw).1.trans (step (by rw [Nat.sub_zero]; exact (NN i i').2.trans hT))
  have gg (i k) (hik : i < k) (hk : k < 2^d) : (u i).gcd (u k) ≤ B^(k-i) := by
    have h1 := hj i
    have h2 := hj k
    have hle : N i ≤ N k := Nat.mul_le_mul_right _ (by omega : a+j i ≤ a+j k)
    have hf : F (N k) ≠ F (N i) := hi.ne (show j k ≠ j i by omega)
    have hgt' : (F (N k) - F (N i)).num.natAbs ≤ (2*T)^(N k - N i) := by
      unfold F
      rw [← sum_Ioc_consecutive _ (Nat.zero_le (N i)) hle, add_sub_cancel_left]
      exact (hgt (NN k hk).2 hw).1
    rw [Nat.gcd_comm]
    refine (Nat.le_of_dvd (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (sub_ne_zero.mpr hf)))
      (dif_num _ _)).trans (hgt'.trans (step ?_))
    unfold N
    rw [← Nat.sub_mul]
    calc
      _ ≤ (3*(k-i))*t := Nat.mul_le_mul_right _ (by omega)
      _ = 3*t*(k-i) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hc
  have pe (i) (i' : i < 2^d) (p) (hp : p ∈ Q) : p^((u i).factorization p) ≤ B^E := by
    have h1 := NN i i'
    have hb' : T ≤ B := le_trans (by omega : T ≤ 2*T) (by
      rw [← pow_one B, ← pow_one (2*T)]
      apply step
      rw [mul_one]
      have : 0 < t := by
        by_contra! ht
        have h0 : (0:ℕ) ≠ 1 := by decide
        exact h0 (hi (by simp [show t = 0 by omega]))
      omega)
    exact (Nat.pow_le_pow_left ((hqT p hp).trans hb') _).trans
      (Nat.pow_le_pow_right hb (he _ h1.1 h1.2 p hp))
  obtain ⟨i,hi',hiu⟩ := both u P Q d B H J E hb hh hs pos gg
    (fun i hi' => ha _ (NN i hi').1 (NN i hi').2) hq pe R hR
  apply (Nat.pow_le_pow_iff_right (show (1:ℕ) < 2 by decide)).mp
  refine (hu i hi').trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hiu)).trans_eq ?_)
  unfold B
  rw [pow_add 2 1, pow_one, pow_mul 2 (l*C), pow_succ, ← mul_assoc]

private lemma control (w : ℕ → ℤ) (P V : Finset ℕ) {L t M T K E Y : ℕ}
    (ht : t ≤ Y) (hM : T ≤ M*Y) (hT : T ≤ E^3)
    (hs : ∀ p : ℕ, p.Prime → p ∉ P → Y < p ∧
        ∀ k ≤ M, p ∣ (∑ j ∈ Ioc 0 k, (w (p*j):ℚ)/j).num.natAbs →
          (∑ j ∈ Ioc 0 k, (w (p*j):ℚ)/j) = 0)
    (hk : ∀ p : ℕ, p.Prime → t < p → ∀ s ≥ K, (∑ j ∈ Ioc 0 s, (w (p*j):ℚ)/j) ≠ 0)
    (hv : ∀ p : ℕ, p.Prime → t < p → ∀ s : ℕ, 1 ≤ s → s < K →
      (∑ j ∈ Ioc 0 s, (w (p*j):ℚ)/j) = 0 → ∀ n : ℕ, n ≤ T → n/p = s →
      p ≤ ((∑ i ∈ Ioc 0 n with ¬ p ∣ i, (w i:ℚ)/i).num.natAbs.factorization p)^3 → p ∈ V)
    (hn : ∀ n ≥ L, ∀ p : ℕ, p.Prime → p ∣ (∑ i ∈ Ioc 0 n, (w i:ℚ)/i).num.natAbs → p ≤ n) :
    ∃ Q : Finset ℕ, Q.card ≤ T ∧
      (∀ n, L ≤ n → n ≤ T → (∑ i ∈ Ioc 0 n, (w i:ℚ)/i).num.natAbs.primeFactors ⊆ (P ∪ V) ∪ Q) ∧
      (∀ p ∈ Q, p.Prime) ∧ (∀ p ∈ Q, p ≤ T) ∧
      ∀ n, L ≤ n → n ≤ T → ∀ p ∈ Q,
        (∑ i ∈ Ioc 0 n, (w i:ℚ)/i).num.natAbs.factorization p ≤ E := by
  let Q := (Ioc 0 T).filter fun p => p.Prime ∧ p ∉ P ∪ V
  refine ⟨Q, (card_filter_le _ _).trans (by simp), ?_,
    fun _ hp => (mem_filter.mp hp).2.1,
    fun _ hp => (mem_Ioc.mp (mem_filter.mp hp).1).2, ?_⟩
  · intro n hL hT' p hp
    rcases Nat.mem_primeFactors.mp hp with ⟨hp',hd,-⟩
    by_cases h : p ∈ P ∪ V
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨hp'.pos,(hn _ hL _ hp' hd).trans hT'⟩, hp', h⟩)
  intro n hL hT' p hp
  obtain ⟨hp', hnPV⟩ := (mem_filter.mp hp).2
  have hpn := (mem_Ioc.mp (mem_filter.mp hp).1).2
  let x := (∑ i ∈ Ioc 0 n, (w i:ℚ)/i)
  change x.num.natAbs.factorization p ≤ E
  by_cases h : p ∣ x.num.natAbs
  · have hle := hn _ hL _ hp' h
    have hb := hs p hp' (fun u => hnPV (mem_union_left _ u))
    have hm : n/p ≤ M := Nat.div_le_of_le_mul
      (hT'.trans (hM.trans ((Nat.mul_le_mul_left _ hb.1.le).trans_eq (Nat.mul_comm M p))))
    have hnd : ¬ p ∣ x.den := fun he => hp'.ne_one (Nat.eq_one_of_dvd_coprimes x.reduced h he)
    have hz := hb.2 _ hm (block_denom w n p hp' hnd)
    have htp := ht.trans_lt hb.1
    have hlt : n/p < K := lt_of_not_ge fun e => hk _ hp' htp _ e hz
    by_contra! hg
    apply hnPV
    refine mem_union_right _ (hv p hp' htp (n/p)
      ((Nat.le_div_iff_mul_le hp'.pos).mpr (by simpa)) hlt hz n hT' rfl ?_)
    rw [← remove_p w n p hp' hz]
    exact hpn.trans (hT.trans (Nat.pow_le_pow_left hg.le _))
  rw [Nat.factorization_eq_zero_of_not_dvd h]
  exact Nat.zero_le _

private lemma join_exceptions (w : ℕ → ℤ) (t K : ℕ)
    (ha : ∀ s : ℕ, 1 ≤ s → ∀ᶠ D : ℕ in atTop,
      ∃ V : Finset ℕ, V.card * (D+1)^3 ≤ 2^D ∧
        ∀ p : ℕ, p.Prime → t < p → (∀ j ∈ Ioc 0 s, w (p*j) = 0) →
          ∀ n : ℕ, n ≤ 2^D → n/p = s →
            p ≤ ((∑ i ∈ Ioc 0 n with ¬ p ∣ i, (w i:ℚ)/i).num.natAbs.factorization p)^3 → p ∈ V)
    (hb : ∀ s : ℕ, 1 ≤ s → ∀ᶠ D : ℕ in atTop,
      ∃ V : Finset ℕ, V.card * (D+1)^3 ≤ 2^D ∧
        ∀ p : ℕ, p.Prime → t < p → (∃ j ∈ Ioc 0 s, w (p*j) ≠ 0) →
          (∑ j ∈ Ioc 0 s, (w (p*j):ℚ)/j) = 0 →
          ∀ n : ℕ, n ≤ 2^D → n/p = s →
            p ≤ ((∑ i ∈ Ioc 0 n with ¬ p ∣ i, (w i:ℚ)/i).num.natAbs.factorization p)^3 → p ∈ V) :
    ∀ᶠ D : ℕ in atTop,
      ∃ V : Finset ℕ, V.card * (D+1)^3 ≤ 2*K*2^D ∧
        ∀ p : ℕ, p.Prime → t < p → ∀ s : ℕ, 1 ≤ s → s < K →
          (∑ j ∈ Ioc 0 s, (w (p*j):ℚ)/j) = 0 → ∀ n : ℕ, n ≤ 2^D → n/p = s →
          p ≤ ((∑ i ∈ Ioc 0 n with ¬ p ∣ i, (w i:ℚ)/i).num.natAbs.factorization p)^3 → p ∈ V := by
  have per : ∀ᶠ D : ℕ in atTop, ∀ s ∈ Ioc 0 K,
      ∃ V : Finset ℕ, V.card * (D+1)^3 ≤ 2*2^D ∧
        ∀ p : ℕ, p.Prime → t < p →
          (∑ j ∈ Ioc 0 s, (w (p*j):ℚ)/j) = 0 → ∀ n : ℕ, n ≤ 2^D → n/p = s →
          p ≤ ((∑ i ∈ Ioc 0 n with ¬ p ∣ i, (w i:ℚ)/i).num.natAbs.factorization p)^3 → p ∈ V := by
    rw [eventually_all_finset]
    intro s hs
    filter_upwards [ha s (mem_Ioc.mp hs).1, hb s (mem_Ioc.mp hs).1] with D h₁ h₂
    obtain ⟨A,hA,fa⟩ := h₁
    obtain ⟨B,hB,fb⟩ := h₂
    refine ⟨A ∪ B, (Nat.mul_le_mul_right _ (card_union_le _ _)).trans ?_, ?_⟩
    · rw [add_mul, two_mul]
      exact Nat.add_le_add hA hB
    intro p hp ht hz n hn hd he
    by_cases hx : ∀ j ∈ Ioc 0 s, w (p*j) = 0
    · exact mem_union_left _ (fa p hp ht hx n hn hd he)
    push Not at hx
    exact mem_union_right _ (fb p hp ht hx hz n hn hd he)
  filter_upwards [per] with D h
  choose! V hV f using h
  refine ⟨(Ioc 0 K).biUnion V, ?_, ?_⟩
  · apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
    rw [sum_mul]
    refine (sum_le_card_nsmul _ _ _ hV).trans_eq ?_
    simp only [Nat.card_Ioc,Nat.sub_zero,smul_eq_mul]
    ring
  intro p hp ht s hs hK hz n hn hd he
  have h' : s ∈ Ioc 0 K := mem_Ioc.mpr ⟨hs,hK.le⟩
  exact mem_biUnion.mpr ⟨s,h',f s h' p hp ht hz n hn hd he⟩

private lemma room (A C t K c : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ U : ℕ, U*(12*k+c+1)^3 ≤ 2*K*C*2^(12*k) →
    let l := 12*k+c+1
    let M := C*2^(3*k)
    A*(1 + l*C*((12*k+1)*(2^(9*k)+1+t*(M+1)*(l*M)+U)+(C*C+1)*2^(11*k)+1)) < 2^(12*k) := by
  let W := 2+t*(C+1)*C
  let D := A*(1+C*(W+(C*C+1)+1))
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt 3 (show (1:ℝ)<2 by norm_num)).const_mul
    (↑(2*D*14^3 : ℕ) : ℝ)
  rw [mul_zero] at lim
  filter_upwards [lim.eventually_lt_const zero_lt_one, eventually_ge_atTop (c+1),
    eventually_ge_atTop (2*A*C*(2*K*C))] with k hk hk' hh
  let l := 12*k+c+1
  have hl : 1 ≤ l := by unfold l; omega
  have hsmall : 2*D*l^3 < 2^k := by
    have hl' : l ≤ 14*k := by unfold l; omega
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl' 3)).trans_lt ?_
    change (↑(2*D*14^3 : ℕ) : ℝ) * ((k:ℝ)^3 / 2^k) < 1 at hk
    rw [← mul_div_assoc, div_lt_one (by positivity)] at hk
    rw [mul_pow, ← mul_assoc]
    exact_mod_cast hk
  intro U hu
  let X := 2^k
  have hx : 0 < X := by unfold X; positivity
  have hx' (a b : ℕ) (h : a ≤ b) : X^a ≤ X^b := Nat.pow_le_pow_right hx h
  have h11 : 1 ≤ X^11 := Nat.succ_le_iff.mpr (by positivity)
  have h3 : 1 ≤ X^3 := Nat.succ_le_iff.mpr (by positivity)
  have hbase : X^9 + 1 + t*(C*X^3+1)*(l*(C*X^3)) ≤ W*l*X^11 := by
    calc
      _ ≤ X^11 + X^11 + t*(C*X^3+X^3)*(l*(C*X^3)) := by
        gcongr
        decide
      _ = 2*X^11 + t*(C+1)*C*l*X^6 := by ring
      _ ≤ 2*X^11*l + t*(C+1)*C*l*X^11 :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ hl) (Nat.mul_le_mul_left _ (hx' 6 11 (by decide)))
      _ = _ := by unfold W; ring
  have htop : A*(1 + l*C*((12*k+1)*(X^9+1+t*(C*X^3+1)*(l*(C*X^3))+U)+(C*C+1)*X^11+1)) ≤
      D*l^3*X^11 + A*C*l^2*U := by
    have h2 : 1 ≤ l^2 := Nat.succ_le_iff.mpr (by positivity)
    have h3' : 1 ≤ l^3*X^11 := Nat.succ_le_iff.mpr (by positivity)
    calc
      _ ≤ A*(l^3*X^11 + l*C*(l*(W*l*X^11+U)+(C*C+1)*X^11*l^2+l^2*X^11)) := by
        have hm : 12*k+1 ≤ l := by unfold l; omega
        have hv := Nat.le_mul_of_pos_right ((C*C+1)*X^11) h2
        have hw : 1 ≤ l^2*X^11 := Nat.succ_le_iff.mpr (by positivity)
        gcongr
      _ = _ := by unfold D; ring
  have hlow : 2*(D*l^3*X^11) < 2^(12*k) := by
    calc
      _ = (2*D*l^3) * X^11 := by ring
      _ < X*X^11 := Nat.mul_lt_mul_of_pos_right hsmall h11
      _ = 2^(12*k) := by rw [Nat.mul_comm 12, pow_mul]; unfold X; ring
  have hu' : 2*(A*C*l^2*U) ≤ 2^(12*k) := by
    apply Nat.le_of_mul_le_mul_right _ hl
    calc
      _ = (2*A*C)*(U*l^3) := by ring
      _ ≤ (2*A*C)*(2*K*C*2^(12*k)) := Nat.mul_le_mul_left _ hu
      _ ≤ _ := by
        rw [← mul_assoc, mul_comm _ l]
        exact Nat.mul_le_mul_right _ (hh.trans (by unfold l; omega))
  dsimp only
  rw [show (2:ℕ)^(3*k)=X^3 by rw [Nat.mul_comm, pow_mul],
      show (2:ℕ)^(9*k)=X^9 by rw [Nat.mul_comm, pow_mul],
      show (2:ℕ)^(11*k)=X^11 by rw [Nat.mul_comm, pow_mul]]
  exact htop.trans_lt (by omega)

private lemma gaps (w : ℕ → ℤ) {t : ℕ} (ht : 0 < t)
    (hw : Function.Periodic w t) (hne : ∃ i, w i ≠ 0)
    (hex : ∀ K : ℕ, ∀ᶠ D : ℕ in atTop,
      ∃ V : Finset ℕ, V.card * (D+1)^3 ≤ 2*K*2^D ∧
        ∀ p : ℕ, p.Prime → t < p → ∀ s : ℕ, 1 ≤ s → s < K →
          (∑ j ∈ Ioc 0 s, (w (p*j):ℚ)/j) = 0 → ∀ n : ℕ, n ≤ 2^D → n/p = s →
          p ≤ ((∑ i ∈ Ioc 0 n with ¬ p ∣ i, (w i:ℚ)/i).num.natAbs.factorization p)^3 → p ∈ V)
    (L : ℕ) : ∃ n p : ℕ, L ≤ n ∧ p.Prime ∧ n < p ∧
      (p:ℤ) ∣ (∑ i ∈ Icc 1 n, (w i:ℚ)/i).num := by
  by_contra hn
  have fail : ∀ n ≥ L, ∀ p : ℕ, p.Prime →
      p ∣ (∑ i ∈ Ioc 0 n, (w i:ℚ)/i).num.natAbs → p ≤ n := by
    intro n hl p hp hd
    by_contra! h
    apply hn
    refine ⟨n,p,hl,hp,h,?_⟩
    rw [show Icc 1 n = Ioc 0 n by ext; simp; omega, Int.natCast_dvd]
    exact hd
  obtain ⟨m,hi⟩ := periodic_inj w t ht hw hne 0 ht
  obtain ⟨K,hK⟩ := forced_prefixes w ht hw hne
  obtain ⟨D₀,hD₀⟩ := eventually_atTop.mp (hex K)
  obtain ⟨d₀,hd₀⟩ := primes_dyadic
  let W := (range t).sup fun i => (w i).natAbs
  let b := (4*t+2)*t
  let c := 32*2^b*t
  let C := 2^c
  let A := 2*(16*2^b+1)*t
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp (room A C t K c)
  let k := k₀ + W + t + b + d₀ + D₀ + m + L + 1
  let d := 12*k
  let D := d+c
  let T := 2^D
  let M := C*2^(3*k)
  let Y := 2^(9*k)
  let E := C*2^(4*k)
  let H := 2^(5*k)
  let R := (C*C+1)*2^(11*k)
  have hd : d < 2^d := Nat.lt_two_pow_self
  have hdk : W+t+b+d₀+D₀+m+L ≤ d := by unfold d k; omega
  have hc : 32*2^b*t ≤ C := Nat.lt_two_pow_self.le
  have hct : 3*t ≤ C := (Nat.mul_le_mul_right t (by
    have : 0 < (2:ℕ)^b := by positivity
    omega : 3 ≤ 32*2^b)).trans hc
  have hc1 : 0 < C := by unfold C; positivity
  have hwi (j : ℕ) : (w j).natAbs ≤ 2^d := by
    rw [← hw.map_mod_nat j]
    have hx : (w (j%t)).natAbs ≤ W :=
      le_sup (f:=fun i => (w i).natAbs) (mem_range.mpr (Nat.mod_lt _ ht))
    omega
  obtain ⟨a,Z,ha,ha',hz,hdn⟩ := band w ht hw hne (by omega : b ≤ d)
    Nat.lt_two_pow_self.le (by omega) hwi (hd₀ (d+b) (by omega))
  have hT : T = C*2^d := by unfold T D C; rw [Nat.add_comm, pow_add]
  have hL : L ≤ a*t := (show L ≤ a by omega).trans (Nat.le_mul_of_pos_right _ ht)
  have hi' : Function.Injective (fun j : ℕ => ∑ i ∈ Ioc 0 ((a+j)*t), (w i:ℚ)/i) := by
    intro i j hij
    have hg : a-m+i = a-m+j := hi (by
      simp only [zero_add, show m+(a-m+i) = a+i by omega, show m+(a-m+j) = a+j by omega]
      exact hij)
    omega
  have hwT (j) : (w j).natAbs ≤ T := (hwi j).trans (Nat.pow_le_pow_right (by decide)
    (Nat.le_add_right d c))
  have hMT : M ≤ T := by
    rw [hT]
    exact Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by decide) (by unfold d; omega))
  have hMY : T ≤ M*Y := by
    unfold M Y
    rw [hT, mul_assoc, ← pow_add 2 (3*k) (9*k), show 3*k+9*k = d by unfold d; omega]
  have hl : 2*T ≤ 2^(D+1) := by unfold T; rw [pow_succ']
  have hE : T ≤ E^3 := by
    unfold E
    rw [hT, mul_pow, ← pow_mul 2 (4*k) 3, show 4*k*3 = d by unfold d; omega]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) C)
  obtain ⟨P,hP,hp⟩ := sparse_primes (Y:=Y) w ht hw hwT hMT hl
  obtain ⟨V,hV,hv⟩ := hD₀ D (by unfold D; omega)
  have hy : t ≤ Y := (show t ≤ 9*k by unfold k; omega).trans Nat.lt_two_pow_self.le
  obtain ⟨Q,hQ,cover,qp,qt,ex⟩ := control w P V hy hMY hE hp hK hv
    (fun n hn' => fail n (hL.trans hn'))
  have hR : E*Q.card + H*H*H ≤ R*H := by
    apply (Nat.add_le_add (Nat.mul_le_mul_left E hQ) (le_refl (H*H*H))).trans
    unfold R E H
    rw [hT, add_mul (C*C), add_mul _ _ (2^(5*k)), one_mul]
    apply Nat.add_le_add
    · rw [show C*2^(4*k)*(C*2^d)=C*C*(2^(4*k)*2^d) by ring, mul_assoc (C*C), ← pow_add 2 (4*k) d, ← pow_add 2 (11*k) (5*k)]
      exact le_of_eq (by rw [show 4*k+d = 11*k+5*k by unfold d; omega])
    rw [← pow_add, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hat : (a+2*2^d)*t ≤ T := by
    rw [hT]
    exact (Nat.mul_le_mul_right _ ha').trans
      ((le_of_eq (by ring : 32*2^b*2^d*t = (32*2^b*t)*2^d)).trans
        (Nat.mul_le_mul_right _ hc))
  have hcZ := collect w (P ∪ V) Q (le_of_eq hT) hat hl hwT hct hi' hdn
    (by unfold H; positivity : 0 < H)
    (show 2^d = 2^(7*k)*H by unfold H; rw [← pow_add, show 7*k+5*k=d by unfold d; omega])
    cover qp qt ex hR
  have huv : V.card*(12*k+c+1)^3 ≤ 2*K*C*2^(12*k) := by rw [mul_assoc (2*K)]; rwa [← hT]
  have hsmall := hk₀ k (by unfold k; omega) V.card huv
  have hcard := (card_union_le P V).trans (Nat.add_le_add hP (le_refl V.card))
  apply (Nat.not_lt.mpr hz)
  refine lt_of_le_of_lt (Nat.mul_le_mul_left A hcZ) (lt_of_le_of_lt ?_ hsmall)
  dsimp only [A,D,d,Y,M,R]
  gcongr

private lemma odd_num (w : ℕ → ℤ) (h : ∀ i, Odd (w i)) (s : ℕ) (hs : 1 ≤ s) :
    ¬ 2 ∣ (∑ j ∈ Ioc 0 s, (w j:ℚ)/j).num.natAbs := by
  induction s using Nat.strong_induction_on generalizing w with
  | h s ih =>
    by_cases h1 : s = 1
    · subst s
      rw [show Ioc (0:ℕ) 1 = {1} by exact Nat.Ioc_succ_singleton 0,
        sum_singleton, Nat.cast_one, div_one, Rat.num_intCast]
      exact Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp (Int.natAbs_odd.mpr (h 1)))
    intro hd
    have hn := fun e => Nat.prime_two.ne_one (Nat.eq_one_of_dvd_coprimes
      (∑ j ∈ Ioc 0 s, (w j:ℚ)/j).reduced hd e)
    exact ih (s/2) (Nat.div_lt_self hs (by decide)) (fun j => w (2*j))
      (fun j => h (2*j)) (by omega) (block_denom w s 2 Nat.prime_two hn)

theorem no_cancellation (w : ℕ → ℤ) {t : ℕ} (ht : 0 < t) (hw : Function.Periodic w t)
    (hne : ∃ i, w i ≠ 0)
    (h : ∀ p : ℕ, p.Prime → t < p → ∀ s : ℕ, 1 ≤ s →
      (∑ j ∈ Ioc 0 s, (w (p*j):ℚ)/j) ≠ 0)
    (L : ℕ) : ∃ n p : ℕ, L ≤ n ∧ p.Prime ∧ n < p ∧
      (p:ℤ) ∣ (∑ i ∈ Icc 1 n, (w i:ℚ)/i).num := by
  apply gaps w ht hw hne _ L
  intro K
  exact Eventually.of_forall fun D => ⟨∅,by simp,
    fun p hp htp s hs _ hz => (h p hp htp s hs hz).elim⟩

theorem simple_weights (w : ℕ → ℤ) (t : ℕ) (ht : 0 < t) (hw : Function.Periodic w t)
    (h : (∀ i, Odd (w i)) ∨
      ((∀ i : ℕ, i.Coprime t → w i ≠ 0) ∧ ((∀ i, 0 ≤ w i) ∨ ∀ i, w i ≤ 0)))
    (L : ℕ) : ∃ n p : ℕ, L ≤ n ∧ p.Prime ∧ n < p ∧
      (p:ℤ) ∣ (∑ i ∈ Icc 1 n, (w i:ℚ)/i).num := by
  have hne : w 1 ≠ 0 := by
    rcases h with ho|⟨hu,-⟩
    · exact fun e => Int.not_odd_zero (e ▸ ho 1)
    exact hu _ (Nat.coprime_one_left _)
  apply no_cancellation w ht hw ⟨1,hne⟩ _ L
  intro p hp htp s hs
  have hc := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ht htp)
  have h1 : 1 ∈ Ioc 0 s := mem_Ioc.mpr ⟨by decide,hs⟩
  rcases h with odd|⟨hu,nn|np⟩
  · intro e
    apply odd_num (fun j => w (p*j)) (fun j => odd _) s hs
    simp only [e,Rat.num_zero,Int.natAbs_zero,dvd_zero]
  · have hv : 0 < w p := lt_of_le_of_ne (nn _) (Ne.symm (hu _ hc))
    apply ne_of_gt
    exact sum_pos' (fun i _ => div_nonneg (by exact_mod_cast nn (p*i)) (by positivity))
      ⟨1,h1,by simpa using hv⟩
  · have hv : w p < 0 := lt_of_le_of_ne (np _) (hu _ hc)
    apply ne_of_lt
    exact sum_neg' (fun i _ => div_nonpos_of_nonpos_of_nonneg
      (by exact_mod_cast np (p*i)) (by positivity)) ⟨1,h1,by simpa using hv⟩

private lemma zero_case (w : ℕ → ℤ) (s : ℕ) (hs : 2 ≤ s)
    (hz : (∑ j ∈ Ioc 0 s, (w j:ℚ)/j) = 0) :
    ∃ n p : ℕ, 2 ≤ n ∧ p.Prime ∧ n < p ∧
      (p:ℤ) ∣ (∑ i ∈ Icc 1 n, (w i:ℚ)/i).num := by
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (s+1)
  exact ⟨s,p,hs,pr,hp,by rw [show Icc 1 s = Ioc 0 s by ext; simp; omega,hz]; simp⟩

theorem unit_signs (w : ℕ → ℤ) (t : ℕ) (ht : 0 < t) (hw : Function.Periodic w t)
    (h1 : w 1 ≠ 0)
    (hu : ∀ p : ℕ, p.Prime → t < p → (∀ j : ℕ, w (p*j) = w j) ∨
      (∀ j : ℕ, w (p*j) = -w j)) :
    ∃ n p : ℕ, 2 ≤ n ∧ p.Prime ∧ n < p ∧
      (p:ℤ) ∣ (∑ i ∈ Icc 1 n, (w i:ℚ)/i).num := by
  by_cases h : ∃ s : ℕ, 2 ≤ s ∧ (∑ j ∈ Ioc 0 s, (w j:ℚ)/j) = 0
  · obtain ⟨s,hs,hz⟩ := h
    exact zero_case w s hs hz
  apply no_cancellation w ht hw ⟨1,h1⟩ _ 2
  intro p hp htp s hs hz
  have hx : (∑ j ∈ Ioc 0 s, (w j:ℚ)/j) = 0 := by
    rcases hu p hp htp with hpos|hneg
    · simpa only [hpos] using hz
    simpa only [hneg,Int.cast_neg,neg_div,sum_neg_distrib,neg_eq_zero] using hz
  have hne : s ≠ 1 := by
    rintro rfl
    rw [show Ioc (0:ℕ) 1 = {1} by exact Nat.Ioc_succ_singleton 0] at hx
    exact h1 (by simpa using hx)
  exact h ⟨s,by omega,hx⟩

theorem small_period (w : ℕ → ℤ) {t : ℕ} (ht : 0 < t) (ht' : t ≤ 2)
    (hw : Function.Periodic w t) : ∃ n p : ℕ, 2 ≤ n ∧ p.Prime ∧ n < p ∧
      (p:ℤ) ∣ (∑ i ∈ Icc 1 n, (w i:ℚ)/i).num := by
  have h2 : Function.Periodic w 2 := by
    rcases (show t = 1 ∨ t = 2 by omega) with rfl|rfl
    · exact fun x => (hw (x+1)).trans (hw x)
    exact hw
  by_cases h : w 1 = 0
  · refine ⟨6,11,by decide,by decide,by decide,?_⟩
    let r := (∑ i ∈ Icc 1 6, (w i:ℚ)/i)
    have e : 12*r = 11*w 2 := by
      have h₃ : w 3 = 0 := (h2 1).trans h
      have h₄ : w 4 = w 2 := h2 2
      have h₅ : w 5 = 0 := (h2 3).trans h₃
      have h₆ : w 6 = w 2 := (h2 4).trans h₄
      unfold r
      rw [show Icc (1:ℕ) 6 = {1,2,3,4,5,6} by decide]
      norm_num [h,h₃,h₄,h₅,h₆]
      ring
    have ed : (12:ℤ)*r.num = 11*(w 2*r.den) := by
      have : (12:ℚ)*r.num = 11*((w 2:ℚ)*r.den) := by
        rw [← r.mul_den_eq_num, ← mul_assoc, e, mul_assoc]
      exact_mod_cast this
    have hp : Prime (11:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact (hp.dvd_or_dvd (by rw [ed]; exact dvd_mul_right (11:ℤ) (w 2*r.den) :
      (11:ℤ) ∣ 12*r.num)).resolve_left (by decide)
  apply unit_signs w 2 (by decide) h2 h
  intro p hp htp
  left
  intro j
  have hm := Nat.odd_iff.mp (hp.odd_of_ne_two htp.ne')
  rw [← h2.map_mod_nat (p*j), ← Nat.mod_mul_mod, hm, one_mul, h2.map_mod_nat]

def H1 : Prop :=
  ∀ (w : ℕ → ℤ) (t : ℕ), 2 < t → Function.Periodic w t → (∃ i, w i ≠ 0) →
    ∀ s : ℕ, 1 ≤ s → s < t → ∀ᶠ D : ℕ in atTop,
      ∃ V : Finset ℕ, V.card * (D+1)^3 ≤ 2^D ∧
        ∀ p : ℕ, p.Prime → t < p → (∀ j ∈ Ioc 0 s, w (p*j) = 0) →
          ∀ n : ℕ, n ≤ 2^D → n/p = s →
            p ≤ ((∑ i ∈ Ioc 0 n with ¬ p ∣ i, (w i:ℚ)/i).num.natAbs.factorization p)^3 → p ∈ V

def H2 : Prop :=
  ∀ (w : ℕ → ℤ) (t : ℕ), 2 < t → Function.Periodic w t → (∃ i, w i ≠ 0) →
    ¬ (∀ i, Odd (w i)) → ∀ s : ℕ, 2 ≤ s → (∑ j ∈ Ioc 0 s, (w j:ℚ)/j) ≠ 0 → ∀ᶠ D : ℕ in atTop,
      ∃ V : Finset ℕ, V.card * (D+1)^3 ≤ 2^D ∧
        ∀ p : ℕ, p.Prime → t < p → (∃ j ∈ Ioc 0 s, w (p*j) ≠ 0) →
          (∑ j ∈ Ioc 0 s, (w (p*j):ℚ)/j) = 0 →
          ∀ n : ℕ, n ≤ 2^D → n/p = s →
            p ≤ ((∑ i ∈ Ioc 0 n with ¬ p ∣ i, (w i:ℚ)/i).num.natAbs.factorization p)^3 → p ∈ V

theorem main : H1 → H2 → OMA.R_mo_60684_R1.H2 := by
  intro ha hb w t ht hw hbad
  by_cases hsmall : t ≤ 2
  · exact small_period w ht hsmall hw
  by_cases hz : ∃ s : ℕ, 2 ≤ s ∧ (∑ j ∈ Ioc 0 s, (w j:ℚ)/j) = 0
  · obtain ⟨s,hs,h⟩ := hz
    exact zero_case w s hs h
  by_cases simple : (∀ i, Odd (w i)) ∨
      ((∀ i : ℕ, i.Coprime t → w i ≠ 0) ∧ ((∀ i, 0 ≤ w i) ∨ ∀ i, w i ≤ 0))
  · exact simple_weights w t ht hw simple 2
  obtain ⟨i,j,-,hne⟩ := hbad 1 (Nat.coprime_one_left _)
  have hw' : ∃ i, w i ≠ 0 := by
    by_cases he : w i = 0
    · exact ⟨j,fun h => hne (he.trans h.symm)⟩
    exact ⟨i,he⟩
  refine gaps w ht hw hw' (fun K => join_exceptions w t K ?_ ?_) 2
  · intro s hs
    by_cases hst : s < t
    · exact ha w t (lt_of_not_ge hsmall) hw hw' s hs hst
    refine Eventually.of_forall fun D => ⟨∅,by simp,?_⟩
    intro p hp htp hz
    obtain ⟨k,hk,hk',-⟩ := dilate_first ht hp htp w hw hw'
    exact (hk' (hz k (mem_Ioc.mpr ⟨(mem_Ioc.mp hk).1, (mem_Ioc.mp hk).2.trans
      (le_of_not_gt hst)⟩))).elim
  intro s hs
  by_cases hss : 2 ≤ s
  · exact hb w t (lt_of_not_ge hsmall) hw hw' (fun h => simple (Or.inl h)) s hss (fun e => hz ⟨s,hss,e⟩)
  refine Eventually.of_forall fun D => ⟨∅,by simp,?_⟩
  have hs' : s = 1 := by omega
  subst s
  intro p _ _ hne' hz
  rw [show Ioc (0:ℕ) 1 = {1} by exact Nat.Ioc_succ_singleton 0] at hne' hz
  simp at hne' hz
  exact (hne' hz).elim

end OMA.R_mo_60684_R1_H2_R1

import OMAReductions.R_oeis_a307981_R1_H2_R1_H2_R1

-- Reduction oeis-a307981.R1.H2.R1.H2.R1.H2.R1 of step oeis-a307981.R1.H2.R1.H2.R1.H2
-- Credit: @qadmium

namespace OMA.R_oeis_a307981_R1_H2_R1_H2_R1_H2_R1

lemma one_shift (s : List ℕ) (f : ℕ → ℕ) (r n : ℕ)
    (h : (s.foldl (fun v i => v ||| (r <<< f i)) (0 : ℕ)).testBit n = true) :
    ∃ m i : ℕ, r.testBit m = true ∧ n = m + f i := by
  suffices ∀ b : ℕ, (s.foldl (fun v i => v ||| (r <<< f i)) b).testBit n = true →
      b.testBit n = true ∨ ∃ m i : ℕ, r.testBit m = true ∧ n = m + f i by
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
      · exact .inr ⟨n-f i, i, hr, by omega⟩
    · exact .inr h'

lemma cubic_certificate (a b c d M : ℕ) (hp :
    let X := (List.range a).foldl (fun r i => r ||| (1 <<< i^3)) (0 : ℕ)
    let Y := (List.range b).foldl (fun r i => r ||| (X <<< (2*i^3))) (0 : ℕ)
    let Z := (List.range c).foldl (fun r i => r ||| (Y <<< (3*i^3))) (0 : ℕ)
    let V := (List.range d).foldl (fun r i => r ||| (Z <<< (i*(i+1)*(i+2)/6))) (0 : ℕ)
    V % 2^M = 2^M-1)
    {n : ℕ} (hn : n < M) :
    ∃ x y z w : ℕ, x^3+2*y^3+3*z^3+w*(w+1)*(w+2)/6 = n := by
  have h := congrArg (fun r : ℕ => r.testBit n) hp
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hn, decide_true,
    Bool.true_and] at h
  obtain ⟨p,w,hw,he⟩ := one_shift _ (fun i => i*(i+1)*(i+2)/6) _ _ h
  obtain ⟨q,z,hz,hp⟩ := one_shift _ (fun i => 3*i^3) _ _ hw
  obtain ⟨r,y,hy,hq⟩ := one_shift _ (fun i => 2*i^3) _ _ hz
  obtain ⟨s,x,hx,hr⟩ := one_shift _ (fun i => i^3) _ _ hy
  change (2^0 : ℕ).testBit s = true at hx
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hx
  exact ⟨x,y,z,w, by omega⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
lemma cover_cubes {n : ℕ} (h : n < 12000000) :
    ∃ x y z w : ℕ, x^3+2*y^3+3*z^3+w*(w+1)*(w+2)/6 = n :=
  cubic_certificate 156 152 136 264 12000000 (by decide +kernel) h

lemma exact_division (m : ℕ) :
    6 * (m*(m+1)*(m+2)/6) = m*(m+1)*(m+2) := by
  apply Nat.mul_div_cancel'
  refine ⟨(m+2).choose 3, ?_⟩
  have h := Nat.descFactorial_eq_factorial_mul_choose (m+2) 3
  simpa only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.add_sub_cancel,
    show m + 2 - 1 = m+1 by omega, Nat.sub_zero, mul_one, mul_assoc m, show (3 : ℕ).factorial = 6 by decide] using h

lemma tetra_permutation (i e : ℕ) :
    Function.Bijective (fun t : Fin (3^e) =>
      (⟨((3*t.val+i)*(3*t.val+i+1)*(3*t.val+i+2)/6) % (3^e),
        Nat.mod_lt _ (by positivity)⟩ : Fin (3^e))) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  intro u v h
  let x := u.val
  let y := v.val
  let T := fun m : ℕ => m*(m+1)*(m+2)/6
  have ht : T (3*x+i) ≡ T (3*y+i) [MOD 3^e] := congrArg Fin.val h
  let D := 3*(x^2+x*y+y^2)+3*(i+1)*(x+y)+i^2+2*i
  have hxy : 2*T (3*x+i) + y*(3*D+2) = 2*T (3*y+i) + x*(3*D+2) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    dsimp [D, T]
    linear_combination exact_division (3*x+i) - exact_division (3*y+i)
  have hc : (3^e).Coprime (3*D+2) := by
    apply Nat.Coprime.pow_left
    exact Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
  have hyx : y * (3*D+2) ≡ x * (3*D+2) [MOD 3^e] :=
    (ht.mul_left 2).add_left_cancel (by rw [hxy])
  exact Fin.ext ((Nat.ModEq.cancel_right_of_coprime hc hyx).eq_of_lt_of_lt v.isLt u.isLt).symm

lemma short_preimage {n i t : ℕ} (hn : 0 < n) (hi : i < 3) (ht : t^3 ≤ n) :
    (3*t+i)*(3*t+i+1)*(3*t+i+2)/6 ≤ 64*n := by
  by_cases h : t = 0
  · subst t
    interval_cases i <;> norm_num <;> omega
  have ha : 3*t+i ≤ 7*t := by omega
  have hb : 3*t+i+1 ≤ 7*t := by omega
  have hc : 3*t+i+2 ≤ 7*t := by omega
  have hl := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
  rw [show 7*t*(7*t)*(7*t) = 343*t^3 by ring] at hl
  omega

lemma inverse_family (e : ℕ) :
    ∃ g : ℕ → ℕ → ℕ, ∀ i r : ℕ, r < 3^e → g i r < 3^e ∧
      (3*g i r+i)*(3*g i r+i+1)*(3*g i r+i+2)/6 % (3^e) = r := by
  classical
  have h (i r : ℕ) : ∃ t : ℕ, t < 3^e ∧
      (3*t+i)*(3*t+i+1)*(3*t+i+2)/6 % (3^e) = r % (3^e) := by
    obtain ⟨t, ht⟩ := (tetra_permutation i e).surjective ⟨r % (3^e), Nat.mod_lt _ (by positivity)⟩
    exact ⟨t, t.isLt, congrArg Fin.val ht⟩
  choose g hg using h
  exact ⟨g, fun i r hr => ⟨(hg i r).1, (hg i r).2.trans (Nat.mod_eq_of_lt hr)⟩⟩

def H1 : Prop :=
  ∀ n : ℕ, 12000000 ≤ n → 3 ∣ n →
    (∀ a b w : ℕ, 3*(a^3+b^3)+w*(w+1)*(w+2)/6 ≠ n) →
    let M := 3^(Nat.log 3 (64*n)+1)
    ∀ g : ℕ → ℕ → ℕ, (∀ i r : ℕ, r < M → g i r < M ∧
      (3*g i r+i)*(3*g i r+i+1)*(3*g i r+i+2)/6 % M = r) →
      ∃ x y z i : ℕ, i < 3 ∧ x^3+2*y^3+3*z^3 ≤ n ∧
        (g i (n-(x^3+2*y^3+3*z^3)))^3 ≤ n

def H2 : Prop :=
  ∀ n : ℕ, 12000000 ≤ n → ¬ 3 ∣ n →
    (∀ a b w : ℕ, 3*(a^3+b^3)+w*(w+1)*(w+2)/6 ≠ n) →
    let M := 3^(Nat.log 3 (64*n)+1)
    ∀ g : ℕ → ℕ → ℕ, (∀ i r : ℕ, r < M → g i r < M ∧
      (3*g i r+i)*(3*g i r+i+1)*(3*g i r+i+2)/6 % M = r) →
      ∃ x y z i : ℕ, i < 3 ∧ x^3+2*y^3+3*z^3 ≤ n ∧
        (g i (n-(x^3+2*y^3+3*z^3)))^3 ≤ n

theorem main : H1 → H2 → OMA.R_oeis_a307981_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ n hn
  rcases lt_or_ge n 12000000 with hs | hs
  · exact cover_cubes hs
  by_cases hd : ∃ a b w : ℕ, 3*(a^3+b^3)+w*(w+1)*(w+2)/6 = n
  · obtain ⟨a,b,w,rfl⟩ := hd
    exact ⟨a,a,b,w, by ring⟩
  push Not at hd
  let e := Nat.log 3 (64*n)+1
  have hm : 64*n < 3^e := Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨g,hg⟩ := inverse_family e
  obtain ⟨x,y,z,i,hi,hle,ht⟩ :=
    (show ∃ x y z i : ℕ, i < 3 ∧ x^3+2*y^3+3*z^3 ≤ n ∧
        (g i (n-(x^3+2*y^3+3*z^3)))^3 ≤ n from by
      by_cases h : 3 ∣ n
      · exact h₁ n hs h hd g hg
      · exact h₂ n hs h hd g hg)
  let r := n-(x^3+2*y^3+3*z^3)
  have hc := (hg i r (by dsimp [r]; omega)).2
  rw [Nat.mod_eq_of_lt (lt_of_le_of_lt (short_preimage (by omega) hi ht) hm)] at hc
  exact ⟨x,y,z,3*g i r+i, by rw [hc]; exact Nat.add_sub_of_le hle⟩

end OMA.R_oeis_a307981_R1_H2_R1_H2_R1_H2_R1

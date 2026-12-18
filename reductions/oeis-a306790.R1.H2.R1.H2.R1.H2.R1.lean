import OMAReductions.R_oeis_a306790_R1_H2_R1_H2_R1

-- Reduction oeis-a306790.R1.H2.R1.H2.R1.H2.R1 of step oeis-a306790.R1.H2.R1.H2.R1.H2
-- Credit: @qadmium

namespace OMA.R_oeis_a306790_R1_H2_R1_H2_R1_H2_R1

lemma exact_division (m : ℕ) :
    6 * (m*(m+1)*(m+2)/6) = m*(m+1)*(m+2) := by
  apply Nat.mul_div_cancel'
  refine ⟨(m+2).choose 3, ?_⟩
  have h := Nat.descFactorial_eq_factorial_mul_choose (m+2) 3
  simpa only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.add_sub_cancel,
    show m + 2 - 1 = m+1 by omega, Nat.sub_zero, mul_one, mul_assoc m, show (3 : ℕ).factorial = 6 by decide] using h

lemma union_bit (f : ℕ → ℕ) (s : List ℕ) (n : ℕ)
    (h : (s.foldl (fun v i => v ||| f i) 0).testBit n = true) :
    ∃ i, (f i).testBit n = true := by
  suffices ∀ a : ℕ, (s.foldl (fun v i => v ||| f i) a).testBit n = true →
      a.testBit n = true ∨ ∃ i, (f i).testBit n = true by
    exact (this 0 h).resolve_left (by simp)
  clear h
  induction s with
  | nil => exact fun a ha => .inl ha
  | cons i s ih =>
    intro a ha
    rcases ih (a ||| f i) ha with hb|hb
    · rw [Nat.testBit_or, Bool.or_eq_true] at hb
      exact hb.imp_right fun q => ⟨i,q⟩
    · exact .inr hb

lemma lane_certificate (a b c r M : ℕ) (hr : r < 3) (h :
    let T := fun j : ℕ => j*(j+1)*(j+2)/6
    let P := fun s i : ℕ =>
      let k : ℤ := if i%2 = 0 then (i/2 : ℕ) else -(((i+1)/2 : ℕ) : ℤ)
      let x : ℤ := 3*k-s
      let p := (x*(3*x+1)/2).toNat
      if 0 < p ∧ p%3 = s then 1 <<< (p/3) else 0
    let X := fun s => (List.range a).foldl (fun v i => v ||| P s i) 0
    let Y := fun s => (List.range b).foldl (fun v i => v ||| (X s <<< T i)) 0
    let A := Y 0
    let B := Y 1
    let C := Y 2
    let Z := fun i =>
      let t := T i
      let s := (r+3-t%3)%3
      (if s = 0 then A else if s = 1 then B else C) <<< ((s+t)/3)
    let V := (List.range c).foldl (fun v i => v ||| Z i) 0
    (V ||| (if r = 0 then 1 else 0)) % 2^M = 2^M-1)
    (n : ℕ) (hn : n < M) (hnr : 0 < 3*n+r) :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x*(3*x+1)/2 + ((y : ℤ)*(y+1)*(y+2))/2 +
        ((z : ℤ)*(z+1)*(z+2))/6 = ((3*n+r : ℕ) : ℤ) := by
  let T := fun j : ℕ => j*(j+1)*(j+2)/6
  let K := fun i : ℕ => if i%2 = 0 then ((i/2 : ℕ) : ℤ) else -(((i+1)/2 : ℕ) : ℤ)
  let P := fun s i : ℕ =>
    let x : ℤ := 3*K i-s
    let p := (x*(3*x+1)/2).toNat
    if 0 < p ∧ p%3 = s then 1 <<< (p/3) else 0
  let X := fun s => (List.range a).foldl (fun v i => v ||| P s i) 0
  let Y := fun s => (List.range b).foldl (fun v i => v ||| (X s <<< T i)) 0
  let Z := fun i =>
    let t := T i
    let s := (r+3-t%3)%3
    (if s = 0 then Y 0 else if s = 1 then Y 1 else Y 2) <<< ((s+t)/3)
  change ((List.range c).foldl (fun v i => v ||| Z i) 0 |||
    (if r = 0 then 1 else 0)) % 2^M = 2^M-1 at h
  have hb := congrArg (fun w : ℕ => w.testBit n) h
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hn, decide_true,
    Bool.true_and, Nat.testBit_or, Bool.or_eq_true] at hb
  have hseed : (if r = 0 then 1 else 0 : ℕ).testBit n ≠ true := by
    split
    · change (2^0 : ℕ).testBit n ≠ true
      rw [Nat.testBit_two_pow]
      simp only [ne_eq, decide_eq_true_eq]
      omega
    · simp
  obtain ⟨z,hz⟩ := union_bit Z _ _ (hb.resolve_right hseed)
  let s := (r+3-T z%3)%3
  have hs : s < 3 := Nat.mod_lt _ (by decide)
  have he : Z z = Y s <<< ((s+T z)/3) := by
    change (if s = 0 then Y 0 else if s = 1 then Y 1 else Y 2) <<< ((s+T z)/3) = _
    interval_cases s <;> rfl
  rw [he, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hz
  obtain ⟨y,hy⟩ := union_bit (fun i => X s <<< T i) _ _ hz.2
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hy
  obtain ⟨i,hi⟩ := union_bit (P s) _ _ hy.2
  let x := 3*K i-(s : ℤ)
  let p := (x*(3*x+1)/2).toNat
  change (if 0 < p ∧ p%3 = s then 1 <<< (p/3) else 0 : ℕ).testBit _ = true at hi
  split at hi
  case isFalse => simp at hi
  case isTrue hp =>
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hi
    have hi' := hi.2
    change (2^0 : ℕ).testBit _ = true at hi'
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hi'
    have ha : (s+T z)%3 = r := by dsimp [s]; omega
    have hn' : p + 3*T y + T z = 3*n+r := by omega
    have hx : x ≠ 0 := by
      intro heq
      have hpos := hp.1
      simp [p,heq] at hpos
    refine ⟨x,y,z,hx,?_⟩
    have hp' : (p : ℤ) = x*(3*x+1)/2 := by unfold p at *; omega
    have hy' : 6 * (T y : ℤ) = (y : ℤ)*(y+1)*(y+2) := by exact_mod_cast exact_division y
    have hz' : 6 * (T z : ℤ) = (z : ℤ)*(z+1)*(z+2) := by exact_mod_cast exact_division z
    rw [← hp',← hy',← hz']
    omega

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
lemma case_0 (n : ℕ) (hn : n < 7500000) (hp : 0 < 3*n+0) :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x*(3*x+1)/2 + ((y : ℤ)*(y+1)*(y+2))/2 +
        ((z : ℤ)*(z+1)*(z+2))/6 = ((3*n+0 : ℕ) : ℤ) :=
  lane_certificate 1725 348 464 0 7500000 (by decide) (by decide +kernel) n hn hp

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
lemma case_1 (n : ℕ) (hn : n < 7500000) (hp : 0 < 3*n+1) :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x*(3*x+1)/2 + ((y : ℤ)*(y+1)*(y+2))/2 +
        ((z : ℤ)*(z+1)*(z+2))/6 = ((3*n+1 : ℕ) : ℤ) :=
  lane_certificate 1725 348 464 1 7500000 (by decide) (by decide +kernel) n hn hp

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
lemma case_2 (n : ℕ) (hn : n < 7500000) (hp : 0 < 3*n+2) :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x*(3*x+1)/2 + ((y : ℤ)*(y+1)*(y+2))/2 +
        ((z : ℤ)*(z+1)*(z+2))/6 = ((3*n+2 : ℕ) : ℤ) :=
  lane_certificate 1725 348 464 2 7500000 (by decide) (by decide +kernel) n hn hp

lemma initial_block (n : ℕ) (hp : 0 < n) (hn : n < 22500000) :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x*(3*x+1)/2 + ((y : ℤ)*(y+1)*(y+2))/2 +
        ((z : ℤ)*(z+1)*(z+2))/6 = (n : ℤ) := by
  have eq : 3*(n/3) + n%3 = n := Nat.div_add_mod n 3
  have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hcases with h|h|h
  · rw [← eq,h]
    exact case_0 (n/3) (by omega) (by omega)
  · rw [← eq,h]
    exact case_1 (n/3) (by omega) (by omega)
  · rw [← eq,h]
    exact case_2 (n/3) (by omega) (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/07f4408a21be50645065814848ac86cd5e6a5f21/reductions/oeis-a343460.R1.H2.R1.lean#L11-L41 (via LTS Wiki)
theorem pentagonal_of_square {r w : ℕ} (h : 24 * r + 1 = w ^ 2) :
    ∃ z : ℤ, z * (3 * z + 1) / 2 = (r : ℤ) := by
  have hInt : 24 * (r : ℤ) + 1 = (w : ℤ) ^ 2 := by exact_mod_cast h
  have hmod : (((w : ℤ) % 6) ^ 2) % 6 = 1 := by
    rw [pow_two, ← Int.mul_emod, ← pow_two, ← hInt]
    omega
  have hnonneg := Int.emod_nonneg (w : ℤ) (by decide : (6 : ℤ) ≠ 0)
  have hlt := Int.emod_lt_of_pos (w : ℤ) (by decide : (0 : ℤ) < 6)
  have hresidue : (w : ℤ) % 6 = 1 ∨ (w : ℤ) % 6 = 5 := by
    interval_cases hm : (w : ℤ) % 6 using hnonneg, hlt
    all_goals norm_num [hm] at hmod <;> norm_num [hm]
  obtain ⟨t, htmod, htSq⟩ : ∃ t : ℤ, t % 6 = 1 ∧ t ^ 2 = 24 * (r : ℤ) + 1 := by
    rcases hresidue with hone | hfive
    · exact ⟨(w : ℤ), hone, hInt.symm⟩
    · refine ⟨-(w : ℤ), by omega, ?_⟩
      calc
        (-(w : ℤ)) ^ 2 = (w : ℤ) ^ 2 := by ring
        _ = 24 * (r : ℤ) + 1 := hInt.symm
  let z : ℤ := (t - 1) / 6
  have hz : 6 * z + 1 = t := by
    dsimp [z]
    omega
  have hpoly : 12 * (z * (3 * z + 1)) = 24 * (r : ℤ) := by
    calc
      12 * (z * (3 * z + 1)) = (6 * z + 1) ^ 2 - 1 := by ring
      _ = t ^ 2 - 1 := by rw [hz]
      _ = 24 * (r : ℤ) := by omega
  have hnum : z * (3 * z + 1) = 2 * (r : ℤ) := by omega
  refine ⟨z, ?_⟩
  rw [hnum]
  omega

lemma square_sieve (r q : ℕ) (h : q^2 ∣ 24*r+1) (hb : 24*r+1 < 73*q^2) :
    ∃ z : ℕ, 24*r+1 = z^2 := by
  obtain ⟨d,hd⟩ := h
  have hlt : d < 73 := Nat.lt_of_mul_lt_mul_left (a:=q^2) (by rw [← hd,mul_comm (q^2)]; exact hb)
  have hmod : q^2*d % 24 = 1 := by rw [← hd]; omega
  rw [Nat.mul_mod, Nat.pow_mod] at hmod
  have he : ∀ a b : Fin 24, (a.val^2 % 24 * b.val) % 24 = 1 → b.val = 1 := by decide
  have hr : d%24 = 1 := he ⟨q%24,Nat.mod_lt _ (by decide)⟩
    ⟨d%24,Nat.mod_lt _ (by decide)⟩ hmod
  have he' : d = 1 ∨ d = 25 ∨ d = 49 := by omega
  rw [hd]
  rcases he' with rfl|rfl|rfl
  · exact ⟨q,by ring⟩
  · exact ⟨5*q,by ring⟩
  · exact ⟨7*q,by ring⟩

lemma realize (n y z q : ℕ)
    (hlt : 12*(y*(y+1)*(y+2)) + 4*(z*(z+1)*(z+2)) < 24*n)
    (hb : 24*n+1 < 73*q^2)
    (hq : q^2 ∣ 24*n+1 - (12*(y*(y+1)*(y+2)) + 4*(z*(z+1)*(z+2)))) :
    ∃ x : ℤ, ∃ a b : ℕ, x ≠ 0 ∧
      x*(3*x+1)/2 + ((a : ℤ)*(a+1)*(a+2))/2 +
        ((b : ℤ)*(b+1)*(b+2))/6 = (n : ℤ) := by
  let u := y*(y+1)*(y+2)/6
  let v := z*(z+1)*(z+2)/6
  have hu : 6*u = y*(y+1)*(y+2) := exact_division _
  have hv : 6*v = z*(z+1)*(z+2) := exact_division _
  let r := n - (3*u + v)
  have hpos : 0 < r := by dsimp [r]; omega
  have hnr : r + 3*u + v = n := by dsimp [r]; omega
  have hsub : 24*n+1 - (12*(y*(y+1)*(y+2)) + 4*(z*(z+1)*(z+2))) = 24*r+1 := by omega
  rw [hsub] at hq
  obtain ⟨w,hw⟩ := square_sieve r q hq (by omega)
  obtain ⟨x,hx⟩ := pentagonal_of_square hw
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
    omega
  have hy : 6 * (u : ℤ) = (y : ℤ)*(y+1)*(y+2) := by exact_mod_cast hu
  have hz : 6 * (v : ℤ) = (z : ℤ)*(z+1)*(z+2) := by exact_mod_cast hv
  refine ⟨x,y,z,hx0,?_⟩
  rw [hx,← hy,← hz]
  omega

def H1 : Prop :=
  ∀ n : ℕ, 22500000 ≤ n → 3 ∣ n → ¬ IsSquare (24*n+1) →
    ∃ y z q : ℕ,
      12*(y*(y+1)*(y+2)) + 4*(z*(z+1)*(z+2)) < 24*n ∧
      24*n+1 < 73*q^2 ∧
      q^2 ∣ 24*n+1 - (12*(y*(y+1)*(y+2)) + 4*(z*(z+1)*(z+2)))

def H2 : Prop :=
  ∀ n : ℕ, 22500000 ≤ n → ¬ 3 ∣ n → ¬ IsSquare (24*n+1) →
    ∃ y z q : ℕ,
      12*(y*(y+1)*(y+2)) + 4*(z*(z+1)*(z+2)) < 24*n ∧
      24*n+1 < 73*q^2 ∧
      q^2 ∣ 24*n+1 - (12*(y*(y+1)*(y+2)) + 4*(z*(z+1)*(z+2)))

theorem main : H1 → H2 → OMA.R_oeis_a306790_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n _ hn
  rcases lt_or_ge n 22500000 with h|h
  · exact initial_block n hn h
  by_cases hs : IsSquare (24*n+1)
  · obtain ⟨w,hw⟩ := hs
    rw [← pow_two] at hw
    obtain ⟨x,hx⟩ := pentagonal_of_square hw
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
      omega
    exact ⟨x,0,0,hx0,by simp [hx]⟩
  obtain ⟨y,z,q,hl,hb,hq⟩ := (em (3 ∣ n)).elim (fun h3 => h1 n h h3 hs)
    (fun h3 => h2 n h h3 hs)
  exact realize n y z q hl hb hq

end OMA.R_oeis_a306790_R1_H2_R1_H2_R1_H2_R1

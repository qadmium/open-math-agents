import OMAReductions.R_oeis_a358337_R1_H2_R1

-- Reduction oeis-a358337.R1.H2.R1.H2.R1 of step oeis-a358337.R1.H2.R1.H2
-- Credit: @qadmium

namespace OMA.R_oeis_a358337_R1_H2_R1_H2_R1

open OMA.S_oeis_a358337 Finset

set_option maxHeartbeats 2000000 in
private theorem grid_facts :
    Function.Bijective spiralCell ∧
    (∀ n r : ℕ, n < (2*r+1)^2 ↔ |(spiralCell n).1| ≤ r ∧ |(spiralCell n).2| ≤ r) ∧
    ∀ r : ℕ, 0 < r →
      spiralCell ((2*r-1)^2+(2*r-1)) = ((r:ℤ),(r:ℤ)) ∧
      ∀ i < (2*r-1)^2+(2*r-1), (spiralCell i).1+(spiralCell i).2 < 2*(r:ℤ) := by
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L7-L11 (via LTS Wiki)
  let border (r k : ℤ) : ℤ × ℤ :=
    if k < 2*r then (r,1-r+k)
    else if k < 4*r then (3*r-1-k,r)
    else if k < 6*r then (-r,5*r-1-k)
    else (1-7*r+k,-r)

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L13-L13 (via LTS Wiki)
  let radius (u : ℤ × ℤ) : ℤ := max (max u.1 (-u.1)) (max u.2 (-u.2))

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L15-L19 (via LTS Wiki)
  let offset (u : ℤ × ℤ) (r : ℤ) : ℤ :=
    if u.1=r ∧ -r<u.2 then u.2+r-1
    else if u.2=r then 3*r-1-u.1
    else if u.1 = -r then 5*r-1-u.2
    else u.1+7*r-1

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L21-L24 (via LTS Wiki)
  have border_parameters {r k : ℤ} (hr : 0<r) (h0 : 0≤k) (hk : k<8*r) :
      radius (border r k)=r ∧ offset (border r k) r=k := by
    unfold border
    split_ifs <;> simp only [radius,offset] <;> constructor <;> (try split_ifs) <;> (try simp only [true_and] at *) <;> omega

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L26-L42 (via LTS Wiki)
  have recover_vertex (u : ℤ × ℤ) (hu : u≠(0,0)) :
      let r := radius u
      let k := offset u r
      0<r ∧ 0≤k ∧ k<8*r ∧ border r k=u := by
    obtain ⟨x,y⟩ := u
    let r := radius (x,y)
    change 0<r ∧ 0≤offset (x,y) r ∧ offset (x,y) r<8*r ∧ border r (offset (x,y) r)=(x,y)
    have hxy : x≠0 ∨ y≠0 := by
      by_contra! h
      exact hu (Prod.ext h.1 h.2)
    have hside : (-r≤x ∧ x≤r ∧ -r≤y ∧ y≤r) ∧
        (x=r ∨ x= -r ∨ y=r ∨ y= -r) := by
      simp only [r,radius]
      omega
    have hr : 0<r := by omega
    simp only [offset]
    split_ifs <;> simp only [border] <;> (try split_ifs) <;> simp only [Prod.mk.injEq] <;> omega

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L44-L55 (via LTS Wiki)
  have index_bounds {n : ℕ} (hn : n≠0) :
      let r := spiralRadius n
      0<r ∧ (2*r-1)^2≤n ∧ n<(2*r+1)^2 := by
    let s := n.sqrt
    let r := spiralRadius n
    have lo := Nat.sqrt_le' n
    have hi := Nat.lt_succ_sqrt' n
    have hs : 0<s := Nat.sqrt_pos.mpr (by omega)
    have hlow : 2*r-1 ≤ s := by dsimp [r,spiralRadius,s]; omega
    have hupp : s+1 ≤ 2*r+1 := by dsimp [r,spiralRadius,s]; omega
    exact ⟨by dsimp [r,spiralRadius,s] at *;omega, (Nat.pow_le_pow_left hlow 2).trans lo,
      hi.trans_le (Nat.pow_le_pow_left hupp 2)⟩

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L57-L61 (via LTS Wiki)
  have shell_size (r : ℕ) (hr : 0<r) : (2*r+1)^2=(2*r-1)^2+8*r := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
    rw [show 2*s.succ-1=2*s+1 by omega]
    simp only [Nat.succ_eq_add_one]
    ring

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L63-L68 (via LTS Wiki)
  have shell_radius (r k : ℕ) (hr : 0<r) (hk : k<8*r) :
      spiralRadius ((2*r-1)^2+k)=r := by
    have lo : 2*r-1 ≤ Nat.sqrt ((2*r-1)^2+k) := Nat.le_sqrt'.2 (by omega)
    have hi : Nat.sqrt ((2*r-1)^2+k) < 2*r+1 := Nat.sqrt_lt'.2 (by rw [shell_size r hr]; omega)
    unfold spiralRadius
    omega

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L70-L76 (via LTS Wiki)
  have shell_at (r k : ℕ) (hr : 0<r) (hk : k<8*r) :
      spiralCell ((2*r-1)^2+k)=border r k := by
    have ht : 0 < (2*r-1)^2 := pow_pos (by omega) 2
    simp only [spiralCell,show (2*r-1)^2+k≠0 by omega,if_false,shell_radius r k hr hk,
      Nat.add_sub_cancel_left]
    unfold border
    split_ifs <;> first | rfl | exfalso; omega

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L78-L86 (via LTS Wiki)
  have parameters (n : ℕ) (hn : n≠0) :
      ∃ r k : ℕ, 0<r ∧ k<8*r ∧ n=(2*r-1)^2+k := by
    obtain ⟨hr,hl,hu⟩ := index_bounds hn
    let r := spiralRadius n
    change (2*r-1)^2≤n at hl
    refine ⟨r,n-(2*r-1)^2,hr,?_,by omega⟩
    change n<(2*r+1)^2 at hu
    rw [shell_size r hr] at hu
    omega

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L88-L128 (via LTS Wiki)
  have spiral_bijective : Function.Bijective spiralCell := by
    constructor
    · intro m n he
      by_cases hm : m=0
      · subst m
        by_contra hn
        obtain ⟨r,k,hr,hk,rfl⟩ := parameters n (by omega)
        rw [shell_at r k hr hk] at he
        have h := (border_parameters (r:=(r:ℤ)) (k:=(k:ℤ)) (by omega) (by omega) (by omega)).1
        rw [←he] at h
        change 0=(r:ℤ) at h
        omega
      by_cases hn : n=0
      · subst n
        obtain ⟨r,k,hr,hk,rfl⟩ := parameters m hm
        rw [shell_at r k hr hk] at he
        have h := (border_parameters (r:=(r:ℤ)) (k:=(k:ℤ)) (by omega) (by omega) (by omega)).1
        rw [he] at h
        change 0=(r:ℤ) at h
        omega
      obtain ⟨r,k,hr,hk,rfl⟩ := parameters m hm
      obtain ⟨s,l,hs,hl,rfl⟩ := parameters n hn
      rw [shell_at r k hr hk,shell_at s l hs hl] at he
      obtain ⟨hR,hK⟩ := border_parameters (r:=(r:ℤ)) (k:=(k:ℤ)) (by omega) (by omega) (by omega)
      obtain ⟨hS,hL⟩ := border_parameters (r:=(s:ℤ)) (k:=(l:ℤ)) (by omega) (by omega) (by omega)
      rw [he, hS] at hR
      have eqrs : r=s := by omega
      subst s
      rw [he,hL] at hK
      have eqkl : k=l := by omega
      subst l
      rfl
    · intro u
      by_cases hu : u=(0,0)
      · exact ⟨0,by simp [spiralCell,hu]⟩
      obtain ⟨hr,hk,hupp,hrecover⟩ := recover_vertex u hu
      let r := (radius u).toNat
      let k := (offset u (radius u)).toNat
      have hcr : (r:ℤ)=radius u := Int.toNat_of_nonneg (by omega)
      have hck : (k:ℤ)=offset u (radius u) := Int.toNat_of_nonneg hk
      exact ⟨(2*r-1)^2+k,by rw [shell_at r k (by omega) (by omega),hcr,hck]; exact hrecover⟩

  have sq (n r : ℕ) : n < (2*r+1)^2 ↔ |(spiralCell n).1| ≤ r ∧ |(spiralCell n).2| ≤ r := by
    by_cases hz : n=0
    · subst n; simp [spiralCell]
    obtain ⟨s,k,hs,hk,rfl⟩ := parameters n hz
    rw [shell_at s k hs hk]
    have eq := (border_parameters (r := (s:ℤ)) (k := (k:ℤ)) (by omega) (by omega) (by omega)).1
    simp only [radius,abs_eq_max_neg] at eq ⊢
    constructor
    · intro hi
      have hs' : s ≤ r := by
        by_contra! h
        have := Nat.pow_le_pow_left (show 2*r+1 ≤ 2*s-1 by omega) 2
        omega
      omega
    · intro hh
      have sr : s ≤ r := by omega
      have := Nat.pow_le_pow_left (show 2*s+1 ≤ 2*r+1 by omega) 2
      rw [shell_size s hs] at this
      omega
  refine ⟨spiral_bijective,sq,?_⟩
  intro r hr
  constructor
  · rw [shell_at r (2*r-1) hr (by omega)]
    simp only [border]
    split_ifs <;> ext <;> omega
  intro i hi
  by_cases h : i < (2*r-1)^2
  · have q := (sq i (r-1)).mp (by rwa [show 2*(r-1)+1=2*r-1 by omega])
    simp only [abs_eq_max_neg] at q
    omega
  let k := i-(2*r-1)^2
  have ek : i = (2*r-1)^2+k := by dsimp [k]; omega
  have ek' : k < 2*r-1 := by omega
  rw [ek,shell_at r k hr (by omega)]
  simp only [border, if_pos (show (k:ℤ)<2*r by omega)]
  omega

private theorem sum_neighbors (g : ℤ × ℤ → ℤ) (i : ℕ) (S : Finset ℕ)
    (hs : ∀ j, j ∈ S ↔ Adjacent (spiralCell j) (spiralCell i)) :
    let x := (spiralCell i).1
    let y := (spiralCell i).2
    (∑ j ∈ S, g (spiralCell j)) = g (x-1,y)+g (x+1,y)+g (x,y-1)+g (x,y+1) := by
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L135-L135 (via LTS Wiki)
  let neigh (x y : ℤ) : Finset (ℤ × ℤ) := {(x-1,y),(x+1,y),(x,y-1),(x,y+1)}

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L137-L140 (via LTS Wiki)
  have neigh_mem (x y : ℤ) (v : ℤ × ℤ) : v∈neigh x y ↔ Adjacent v (x,y) := by
    obtain ⟨a,b⟩ := v
    simp only [neigh,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,Adjacent,abs_eq_max_neg]
    omega

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L142-L151 (via LTS Wiki)
  have neigh_sum (g : ℤ × ℤ → ℤ) (x y : ℤ) :
      (neigh x y).sum g = g (x-1,y)+g (x+1,y)+g (x,y-1)+g (x,y+1) := by
    have edge1 : (x-1,y)∉({(x+1,y),(x,y-1),(x,y+1)} : Finset (ℤ×ℤ)) := by
      simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq];omega
    have edge2 : (x+1,y)∉({(x,y-1),(x,y+1)} : Finset (ℤ×ℤ)) := by
      simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq];omega
    have edge3 : (x,y-1)∉({(x,y+1)} : Finset (ℤ×ℤ)) := by
      simp only [Finset.mem_singleton,Prod.mk.injEq];omega
    dsimp only [neigh]
    rw [Finset.sum_insert edge1,Finset.sum_insert edge2,Finset.sum_insert edge3,Finset.sum_singleton]
    ring
  dsimp only
  rw [← neigh_sum]
  apply Finset.sum_bij (fun j _ => spiralCell j)
  · intro j hj
    rw [neigh_mem]
    exact (hs j).mp hj
  · intro j _ k _ he
    exact grid_facts.1.1 he
  · intro u hu
    obtain ⟨j,rfl⟩ := grid_facts.1.2 u
    exact ⟨j,(hs j).mpr ((neigh_mem ..).mp hu), rfl⟩
  · intros; rfl

private theorem integrate_pair (g : ℤ → ℤ) :
    ∃ f : ℤ → ℤ, ∀ x, f x + f (x+1) = g x := by
  let p : ℕ → ℤ := Nat.rec 0 (fun n a => g n - a)
  let q : ℕ → ℤ := Nat.rec 0 (fun n a => g (-((n:ℤ)+1)) - a)
  let f : ℤ → ℤ := fun z => if 0 ≤ z then p z.toNat else q (-z).toNat
  refine ⟨f, ?_⟩
  intro x
  by_cases hx : 0 ≤ x
  · have h : p (x.toNat+1) = g x.toNat - p x.toNat := rfl
    simp only [f, if_pos hx, if_pos (show 0 ≤ x+1 by omega),
      show (x+1).toNat = x.toNat+1 by omega, h, Int.toNat_of_nonneg hx]
    ring
  · have eq (z : ℤ) (hz : z ≤ 0) : f z = q (-z).toNat := by
      rcases hz.eq_or_lt with rfl | hlt
      · rfl
      exact if_neg (by omega)
    rw [eq x (by omega), eq (x+1) (by omega)]
    let i := (-(x+1)).toNat
    rw [show (-x).toNat = i + 1 by dsimp [i]; omega]
    change (g (-((i:ℤ)+1)) - q i) + q i = _
    rw [sub_add_cancel, show -((i:ℤ)+1) = x by dsimp [i]; omega]

private theorem plane_wave (d : ℤ) :
    ∃ f : ℤ × ℤ → ℤ,
    (∀ x y, f (x,y) = f (x-1,y)+f (x+1,y)+f (x,y-1)+f (x,y+1)) ∧
    (∀ x y, x+y < d → f (x,y) = 0) ∧
    (∀ x y, x+y = d → f (x,y) = if x%2 = 0 then 1 else -1) ∧
    (∀ x y, x+y = d+1 → f (x,y) = if x%2 = 0 then -x else x) := by
  choose I hI using integrate_pair
  let e : ℤ → ℤ := fun x => if x%2 = 0 then 1 else -1
  let v : ℤ → ℤ := fun x => if x%2 = 0 then -x else x
  let rows : ℕ → (ℤ → ℤ) × (ℤ → ℤ) :=
    Nat.rec (e,v) (fun _ a => (a.2, I (fun x => a.2 x - a.1 (x-1) - a.1 x)))
  let a (n : ℕ) := (rows n).1
  let F : ℤ → ℤ → ℤ := fun k x => if k < d then 0 else a (k-d).toNat x
  have lo {k : ℤ} (hk : k < d) (x : ℤ) : F k x = 0 := if_pos hk
  have first (x : ℤ) : F d x = e x := by simp [F]; rfl
  have next (x : ℤ) : F (d+1) x = v x := by simp [F]; rfl
  refine ⟨fun u => F (u.1+u.2) u.1, ?_, fun x y h => lo h x,
    fun x y h => by simpa only [h] using first x,
    fun x y h => by simpa only [h] using next x⟩
  intro x y
  simp only [show x-1+y=x+y-1 by ring, show x+1+y=x+y+1 by ring,
    show x+(y-1)=x+y-1 by ring, show x+(y+1)=x+y+1 by ring]
  generalize x+y=k
  by_cases h : k+1 < d
  · rw [lo (by omega), lo (by omega), lo h, lo (by omega), lo h]
    simp
  by_cases h₁ : k+1 = d
  · rw [lo (by omega), lo (by omega), lo (k := k-1) (by omega), h₁, first, first]
    unfold e
    split_ifs <;> omega
  by_cases h₂ : k = d
  · subst k
    rw [first, lo (by omega), next, lo (by omega), next]
    unfold e v
    split_ifs <;> omega
  let i := (k-d-1).toNat
  have hr : d < k := by omega
  have hh := hI (fun x => a (i+1) x - a i (x-1) - a i x) x
  have H (z : ℤ) : F (k+1) z =
      I (fun x => a (i+1) x - a i (x-1) - a i x) z := by
    simp only [F, if_neg (not_lt.mpr (by omega : d ≤ k+1)),
      show (k+1-d).toNat = i+2 by dsimp [i]; omega]
    rfl
  rw [H,H]
  simp only [F, if_neg (not_lt.mpr hr.le), if_neg (not_lt.mpr (by omega : d ≤ k-1)),
    show (k-d).toNat=i+1 by dsimp [i]; omega, show (k-1-d).toNat=i by dsimp [i]; omega]
  linarith

private theorem face_limit (d : ℤ) (a b : ℤ × ℤ) (hne : a ≠ b)
    (ht : (∀ f : ℤ × ℤ → ℤ, (∀ x y : ℤ, f (x,y) = f (x-1,y)+f (x+1,y)+f (x,y-1)+f (x,y+1)) →
      (∀ u : ℤ × ℤ, |u.1|+|u.2| ≤ d → f u = 0) → f a = f b)) :
    (a.1+a.2 ≤ d ∧ b.1+b.2 ≤ d) ∨
      (a.1+a.2 = d+1 ∧ b.1+b.2 = d+1 ∧ a.1%2 = b.1%2) := by
  have pin (l : ℤ) (hl : d < l) :
      ∃ f : ℤ × ℤ → ℤ, f a = f b ∧
      (∀ x y, x+y < l → f (x,y) = 0) ∧
      (∀ x y, x+y = l → f (x,y) = if x%2 = 0 then 1 else -1) ∧
      (∀ x y, x+y = l+1 → f (x,y) = if x%2 = 0 then -x else x) := by
    obtain ⟨f,hf,hz,he⟩ := plane_wave l
    exact ⟨f, ht f hf (fun u hu => hz u.1 u.2 (by simp only [abs_eq_max_neg] at hu; omega)), hz, he⟩
  rcases le_or_gt (max (a.1+a.2) (b.1+b.2)) d with h | h
  · left; omega
  right
  obtain ⟨f,hf,hz,he,-⟩ := pin _ h
  have ha : a.1+a.2 = b.1+b.2 := by
    by_contra hh
    rcases lt_or_gt_of_ne hh with l | l
    · rw [hz a.1 a.2 (by omega), he b.1 b.2 (by omega)] at hf
      split at hf <;> omega
    rw [he a.1 a.2 (by omega), hz b.1 b.2 (by omega)] at hf
    split at hf <;> omega
  rw [he a.1 a.2 (by omega), he b.1 b.2 (by omega)] at hf
  have par : a.1%2 = b.1%2 := by split_ifs at hf <;> omega
  have lt : a.1+a.2 ≤ d+1 := by
    by_contra! bad
    obtain ⟨g,hg,-,-,hv⟩ := pin (a.1+a.2-1) (by omega)
    rw [hv a.1 a.2 (by omega), hv b.1 b.2 (by omega)] at hg
    apply hne
    split_ifs at hg <;> ext <;> omega
  omega

private theorem edge_limits_aux (d : ℤ) (a b : ℤ × ℤ) (hne : a ≠ b)
    (ht : (∀ f : ℤ × ℤ → ℤ, (∀ x y : ℤ, f (x,y) = f (x-1,y)+f (x+1,y)+f (x,y-1)+f (x,y+1)) →
      (∀ u : ℤ × ℤ, |u.1|+|u.2| ≤ d → f u = 0) → f a = f b)) :
    (|a.1|+|a.2| ≤ d ∧ |b.1|+|b.2| ≤ d) ∨
      (|a.1|+|a.2| = d+1 ∧ |b.1|+|b.2| = d+1) := by
  have go (s t : Bool) :
      ((if s then -a.1 else a.1) + (if t then -a.2 else a.2) ≤ d ∧
       (if s then -b.1 else b.1) + (if t then -b.2 else b.2) ≤ d) ∨
      ((if s then -a.1 else a.1) + (if t then -a.2 else a.2) = d+1 ∧
       (if s then -b.1 else b.1) + (if t then -b.2 else b.2) = d+1) := by
    let ρ : ℤ × ℤ → ℤ × ℤ := fun u =>
      (if s then -u.1 else u.1, if t then -u.2 else u.2)
    have inj : Function.Injective ρ := by
      apply Function.LeftInverse.injective (g := ρ)
      intro u
      cases s <;> cases t <;> simp [ρ]
    have k : ((ρ a).1+(ρ a).2 ≤ d ∧ (ρ b).1+(ρ b).2 ≤ d) ∨
        ((ρ a).1+(ρ a).2 = d+1 ∧ (ρ b).1+(ρ b).2 = d+1) := by
      suffices (∀ f : ℤ × ℤ → ℤ, (∀ x y : ℤ, f (x,y) = f (x-1,y)+f (x+1,y)+f (x,y-1)+f (x,y+1)) →
          (∀ u : ℤ × ℤ, |u.1|+|u.2| ≤ d → f u = 0) → f (ρ a) = f (ρ b)) from
        by have := face_limit d (ρ a) (ρ b) (inj.ne hne) this; omega
      intro f hf hz
      apply ht (f ∘ ρ)
      · intro x y
        have he := hf (ρ (x,y)).1 (ρ (x,y)).2
        cases s <;> cases t <;>
          simp [ρ, sub_eq_add_neg, add_comm, add_left_comm] at he ⊢ <;> exact he
      · intro u hu
        apply hz
        cases s <;> cases t <;> simpa [ρ]
    exact k
  have r := go false false
  have s := go true false
  have t := go false true
  have u := go true true
  simp only [Bool.false_eq_true, if_false, if_true] at r s t u
  simp only [abs_eq_max_neg]
  omega

private theorem edge_limits (d : ℤ) (a b : ℤ × ℤ) (hne : a ≠ b)
    (ht : (∀ f : ℤ × ℤ → ℤ, (∀ x y : ℤ, f (x,y) = f (x-1,y)+f (x+1,y)+f (x,y-1)+f (x,y+1)) →
      (∀ u : ℤ × ℤ, |u.1|+|u.2| ≤ d → f u = 0) → f a = f b)) :
    |a.1|+|a.2| ≤ d+1 ∧ |b.1|+|b.2| ≤ d+1 := by
  have := edge_limits_aux d a b hne ht
  omega

private theorem separate_window (A : ℕ → ℤ) (d : ℤ) (S : Finset (ℕ × ℕ))
    (hs : ∀ p ∈ S, (∀ f : ℤ × ℤ → ℤ, (∀ x y : ℤ, f (x,y) = f (x-1,y)+f (x+1,y)+f (x,y-1)+f (x,y+1)) →
      (∀ u : ℤ × ℤ, |u.1|+|u.2| ≤ d → f u = 0) → f (spiralCell p.1) = f (spiralCell p.2)) → A p.1 ≠ A p.2) :
    ∃ g : ℤ × ℤ → ℤ, (∀ x y : ℤ, g (x,y) = g (x-1,y)+g (x+1,y)+g (x,y-1)+g (x,y+1)) ∧
      (∀ u : ℤ × ℤ, |u.1|+|u.2| ≤ d → g u = 0) ∧
      ∀ p ∈ S, A p.1 + g (spiralCell p.1) ≠ A p.2 + g (spiralCell p.2) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  | @insert p T _ ih =>
    obtain ⟨g,hg,hg0,hsep⟩ := ih (fun u hu => hs u (mem_insert_of_mem hu))
    by_cases e : A p.1 + g (spiralCell p.1) = A p.2 + g (spiralCell p.2)
    · have hn : ¬ (∀ f : ℤ × ℤ → ℤ, (∀ x y : ℤ, f (x,y) = f (x-1,y)+f (x+1,y)+f (x,y-1)+f (x,y+1)) →
      (∀ u : ℤ × ℤ, |u.1|+|u.2| ≤ d → f u = 0) → f (spiralCell p.1) = f (spiralCell p.2)) := by
        intro h
        exact hs p (mem_insert_self ..) h (by have := h g hg hg0; omega)
      push Not at hn
      obtain ⟨f,hf,hf0,hp⟩ := hn
      let B (i : ℕ) := A i + g (spiralCell i)
      let C (i : ℕ) := f (spiralCell i)
      let M : ℤ := 1 + ∑ u ∈ insert p T, |B u.1 - B u.2|
      refine ⟨fun z => g z + M * f z, ?_, ?_, ?_⟩
      · intro x y
        dsimp only
        rw [hg x y, hf x y]
        ring
      · intro u hu
        dsimp only
        rw [hg0 _ hu, hf0 _ hu]
        ring
      intro u hu he
      have hz : B u.1 - B u.2 = M * (C u.2 - C u.1) := by
        dsimp only [B,C]
        linear_combination he
      have hlt : |B u.1-B u.2| < M := by
        have h := single_le_sum (f := fun i : ℕ × ℕ => |B i.1 - B i.2|)
          (fun i _ => abs_nonneg _) hu
        dsimp only [M]
        omega
      have ht : C u.1 = C u.2 := by
        by_contra hn
        have h1 : 1 ≤ |C u.2-C u.1| := by
          have := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hn))
          omega
        have h0 : 0 ≤ M := (abs_nonneg _).trans hlt.le
        have h2 := mul_le_mul_of_nonneg_left h1 h0
        rw [hz,abs_mul,abs_of_nonneg h0] at hlt
        rw [mul_one] at h2
        omega
      rcases mem_insert.mp hu with rfl | hu
      · exact hp ht
      rw [ht, sub_self, mul_zero] at hz
      exact hsep u hu (sub_eq_zero.mp hz)
    refine ⟨g,hg,hg0,?_⟩
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact e
    exact hsep u hu

private theorem pack_finite (K : ℕ) (A : ℕ → ℤ) (d : ℤ)
    (he : ∀ i < K, ∀ S : Finset ℕ,
      (∀ j, j ∈ S ↔ Adjacent (spiralCell j) (spiralCell i)) →
      (∀ j ∈ S, j < K) → A i = S.sum A)
    (hn : ∀ i < K, ∀ j < K, i ≠ j →
      (∀ f : ℤ × ℤ → ℤ, (∀ x y : ℤ, f (x,y) = f (x-1,y)+f (x+1,y)+f (x,y-1)+f (x,y+1)) →
      (∀ u : ℤ × ℤ, |u.1|+|u.2| ≤ d → f u = 0) → f (spiralCell i) = f (spiralCell j)) → A i ≠ A j) :
    ∃ p : ℕ → ℤ, ((fun (K : ℕ) (p : ℕ → ℤ) =>
    (∀ i < K, ∀ j < K, p i = p j → i = j) ∧
    (∀ i < K, ∀ S : Finset ℕ,
      (∀ j, j ∈ S ↔ Adjacent (spiralCell j) (spiralCell i)) →
      (∀ j ∈ S, j < K) → p i = S.sum p)) K p) ∧
      ∀ i, |(spiralCell i).1|+|(spiralCell i).2| ≤ d → p i = A i := by
  classical
  let S := ((range K) ×ˢ (range K)).filter fun p => p.1 ≠ p.2
  obtain ⟨g,hg,hg0,hs⟩ := separate_window A d S (by
    intro p h
    simp [S] at h
    exact hn p.1 h.1.1 p.2 h.1.2 h.2)
  refine ⟨fun i => A i + g (spiralCell i), ⟨?_,?_⟩, ?_⟩
  · intro i hi j hj e
    by_contra hn'
    exact hs (i,j) (by simp [S, hi, hj, hn']) e
  · intro i hi s hadj hsmall
    dsimp only
    rw [sum_add_distrib, he i hi s hadj hsmall, sum_neighbors g i s hadj]
    exact congrArg ((s.sum A) + ·) (hg (spiralCell i).1 (spiralCell i).2)
  · intro i hi
    simp only [hg0 (spiralCell i) hi, add_zero]

private theorem finite_min (K : ℕ) :
    let valid := fun (K : ℕ) (p : ℕ → ℤ) =>
    (∀ i < K, ∀ j < K, p i = p j → i = j) ∧
    (∀ i < K, ∀ S : Finset ℕ,
      (∀ j, j ∈ S ↔ Adjacent (spiralCell j) (spiralCell i)) →
      (∀ j ∈ S, j < K) → p i = S.sum p)
    ∃ p : ℕ → ℤ, valid K p ∧ (∀ q : ℕ → ℤ, valid K q → ∀ i < K, (∀ j < i, p j = q j) → priority (p i) ≤ priority (q i)) := by
  classical
  intro valid
  suffices ∀ m : ℕ, ∃ p : ℕ → ℤ, valid K p ∧
      (∀ q : ℕ → ℤ, valid K q → ∀ i < m, (∀ j < i, p j = q j) → priority (p i) ≤ priority (q i)) from this K
  intro m
  induction m with
  | zero =>
    obtain ⟨p,hp,_⟩ := pack_finite K (fun _ => 0) (-1) (by simp) (by
      intro i _ j _ hn h
      have t := edge_limits (-1) _ _ (grid_facts.1.1.ne hn) h
      exfalso
      apply hn
      apply grid_facts.1.1
      simp only [abs_eq_max_neg] at t
      exact Prod.ext (by omega) (by omega))
    exact ⟨p, hp, by simp⟩
  | succ m ih =>
    obtain ⟨p,hp,hl⟩ := ih
    have e : ∃ k : ℕ, ∃ q : ℕ → ℤ, valid K q ∧ (∀ i < m, p i = q i) ∧ priority (q m) = k :=
      ⟨_,p,hp,fun _ _ => rfl,rfl⟩
    obtain ⟨q,hq,hprev,hc⟩ := Nat.find_spec e
    refine ⟨q,hq,?_⟩
    intro v hv i hi hs
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hin|rfl
    · rw [← hprev i hin]
      exact hl v hv i hin fun j hj => (hprev j (hj.trans hin)).trans (hs j hj)
    · rw [hc]
      exact Nat.find_min' e ⟨v,hv,fun j hj => (hprev j hj).trans (hs j hj),rfl⟩

private theorem extend_diamond (D : ℕ) (f : ℤ × ℤ → ℤ)
    (h : ∀ x y : ℤ, |x|+|y| < (D:ℤ) →
      f (x,y) = f (x-1,y)+f (x+1,y)+f (x,y-1)+f (x,y+1)) :
    ∃ g : ℤ × ℤ → ℤ, (∀ x y : ℤ, g (x,y) = g (x-1,y)+g (x+1,y)+g (x,y-1)+g (x,y+1)) ∧
      ∀ z : ℤ × ℤ, |z.1|+|z.2| ≤ (D:ℤ) → g z = f z := by
  let build (a b : ℤ → ℤ) := Nat.rec (motive := fun _ => (ℤ → ℤ) × (ℤ → ℤ)) (a,b)
    (fun _ u => (u.2, fun x => u.2 x - u.2 (x-1) - u.2 (x+1) - u.1 x))
  let up := build (fun x => f (x,0)) (fun x => f (x,1))
  let down := build (fun x => f (x,1)) (fun x => f (x,0))
  let g : ℤ × ℤ → ℤ := fun z =>
    if 0 ≤ z.2 then (up z.2.toNat).1 z.1 else (down (1-z.2).toNat).1 z.1
  have a (x : ℤ) (n : ℕ) : g (x,n) = (up n).1 x := by simp [g]
  have b (x : ℤ) (n : ℕ) : g (x,1-(n:ℤ)) = (down n).1 x := by
    match n with
    | 0 => simp only [Nat.cast_zero, sub_zero]; rfl
    | 1 => simp only [Nat.cast_one, sub_self]; rfl
    | n+2 =>
      unfold g
      dsimp only
      rw [if_neg (by omega), show (1-(1-((n+2:ℕ):ℤ))).toNat = n+2 by omega]
  have hh : (∀ x y : ℤ, g (x,y) = g (x-1,y)+g (x+1,y)+g (x,y-1)+g (x,y+1)) := by
    intro x y
    by_cases hy : 1 ≤ y
    · obtain ⟨n,rfl⟩ : ∃ n : ℕ, y = ((n+1:ℕ):ℤ) := ⟨(y-1).toNat,by omega⟩
      rw [show ((n+1:ℕ):ℤ)-1 = n by omega, show ((n+1:ℕ):ℤ)+1 = ((n+2:ℕ):ℤ) by omega]
      simp only [a]
      change (up n).2 x = (up n).2 (x-1) + (up n).2 (x+1) + (up n).1 x +
        ((up n).2 x - (up n).2 (x-1) - (up n).2 (x+1) - (up n).1 x)
      ring
    · obtain ⟨n,rfl⟩ : ∃ n : ℕ, y = 1-((n+1:ℕ):ℤ) := ⟨(-y).toNat,by omega⟩
      rw [show 1-((n+1:ℕ):ℤ)-1 = 1-((n+2:ℕ):ℤ) by omega, show 1-((n+1:ℕ):ℤ)+1 = 1-(n:ℤ) by omega]
      simp only [b]
      change (down n).2 x = (down n).2 (x-1) + (down n).2 (x+1) +
        ((down n).2 x - (down n).2 (x-1) - (down n).2 (x+1) - (down n).1 x) + (down n).1 x
      ring
  refine ⟨g,hh,?_⟩
  rintro ⟨x,y⟩ hxy
  change |x| + |y| ≤ _ at hxy
  generalize hnum : y.natAbs = n
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    by_cases z : y = 0
    · subst y; rfl
    by_cases z' : y = 1
    · subst y; rfl
    simp only [abs_eq_max_neg] at hxy
    by_cases pos : 1 < y
    · have e := hh x (y-1)
      rw [sub_add_cancel, ih _ (by omega) (x-1) (y-1) (by simp only [abs_eq_max_neg]; omega) rfl,
        ih _ (by omega) (x+1) (y-1) (by simp only [abs_eq_max_neg]; omega) rfl,
        ih _ (by omega) x (y-1-1) (by simp only [abs_eq_max_neg]; omega) rfl,
        ih _ (by omega) x (y-1) (by simp only [abs_eq_max_neg]; omega) rfl] at e
      have e' := h x (y-1) (by simp only [abs_eq_max_neg]; omega)
      rw [sub_add_cancel] at e'
      omega
    by_cases minor : y = -1
    · subst y
      have e := hh x 0
      have e' := h x 0 (by simp only [abs_eq_max_neg]; omega)
      change f (x,0) = f (x-1,0) + f (x+1,0) + g (x,-1) + f (x,1) at e
      norm_num at e'
      omega
    have e := hh x (y+1)
    rw [add_sub_cancel_right, ih _ (by omega) (x-1) (y+1) (by simp only [abs_eq_max_neg]; omega) rfl,
      ih _ (by omega) (x+1) (y+1) (by simp only [abs_eq_max_neg]; omega) rfl,
      ih _ (by omega) x (y+1+1) (by simp only [abs_eq_max_neg]; omega) rfl,
      ih _ (by omega) x (y+1) (by simp only [abs_eq_max_neg]; omega) rfl] at e
    have e' := h x (y+1) (by simp only [abs_eq_max_neg]; omega)
    rw [add_sub_cancel_right] at e'
    omega

private theorem extend_square (r K : ℕ) (p : ℕ → ℤ)
    (hp : ((fun (K : ℕ) (p : ℕ → ℤ) =>
    (∀ i < K, ∀ j < K, p i = p j → i = j) ∧
    (∀ i < K, ∀ S : Finset ℕ,
      (∀ j, j ∈ S ↔ Adjacent (spiralCell j) (spiralCell i)) →
      (∀ j ∈ S, j < K) → p i = S.sum p)) ((2*(2*r+1)+1)^2) p)) :
    ∃ q : ℕ → ℤ, ((fun (K : ℕ) (p : ℕ → ℤ) =>
    (∀ i < K, ∀ j < K, p i = p j → i = j) ∧
    (∀ i < K, ∀ S : Finset ℕ,
      (∀ j, j ∈ S ↔ Adjacent (spiralCell j) (spiralCell i)) →
      (∀ j ∈ S, j < K) → p i = S.sum p)) K q) ∧
      ∀ i < (2*r+1)^2, q i = p i := by
  classical
  let D := 2*r+1
  let E := (2*D+1)^2
  let e : ℕ ≃ ℤ × ℤ := Equiv.ofBijective spiralCell grid_facts.1
  let f (z : ℤ × ℤ) := p (e.symm z)
  have fe (i : ℕ) : f (spiralCell i) = p i := congrArg p (e.symm_apply_apply i)
  have localEq (x y : ℤ) (hxy : |x|+|y| < (D:ℤ)) :
      f (x,y) = f (x-1,y)+f (x+1,y)+f (x,y-1)+f (x,y+1) := by
    let i := e.symm (x,y)
    have hi : spiralCell i = (x,y) := e.apply_symm_apply _
    have hwin (a : ℕ) : a < E ↔ |(spiralCell a).1| ≤ D ∧ |(spiralCell a).2| ≤ D :=
      grid_facts.2.1 a D
    have ix : i < E := (hwin i).2 (by rw [hi]; simp only [abs_eq_max_neg] at hxy ⊢; constructor <;> omega)
    have near (j : ℕ) (hj : Adjacent (spiralCell j) (spiralCell i)) : j < E := by
      rw [hi] at hj
      simp only [Adjacent, abs_eq_max_neg] at hj
      simp only [abs_eq_max_neg] at hxy
      rw [hwin]; simp only [abs_eq_max_neg]; constructor <;> omega
    let S := (range E).filter fun j => Adjacent (spiralCell j) (spiralCell i)
    have hs (j : ℕ) : j ∈ S ↔ Adjacent (spiralCell j) (spiralCell i) := by
      simp only [S,mem_filter,mem_range]
      exact and_iff_right_of_imp (near j)
    have h := hp.2 i ix S hs (fun j hj => near j ((hs j).1 hj))
    have ht := sum_neighbors f i S hs
    simp only [fe,hi] at ht
    exact h.trans ht
  obtain ⟨g,hg,ha⟩ := extend_diamond D f localEq
  have ok (i : ℕ) (hi : |(spiralCell i).1|+|(spiralCell i).2| ≤ (D:ℤ)) :
      i < E ∧ g (spiralCell i) = p i :=
    ⟨(grid_facts.2.1 i D).2 (by simp only [abs_eq_max_neg] at hi ⊢; constructor <;> omega), (ha _ hi).trans (fe i)⟩
  obtain ⟨q,hq,hqg⟩ := pack_finite K (fun i => g (spiralCell i)) (2*(r:ℤ)) (by
    intro i _ S hs _
    rw [sum_neighbors g i S hs]
    exact hg _ _) (by
    intro i _ j _ hne h
    obtain ⟨ai,aj⟩ := edge_limits _ _ _ (grid_facts.1.1.ne hne) h
    obtain ⟨hi,he⟩ := ok i (by dsimp [D]; omega)
    obtain ⟨hj,hf⟩ := ok j (by dsimp [D]; omega)
    intro eq
    exact hne (hp.1 i hi j hj (he.symm.trans (eq.trans hf))))
  refine ⟨q,hq,?_⟩
  intro i hi
  have h := (grid_facts.2.1 i r).1 hi
  exact (hqg i (by omega)).trans (ok i (by dsimp [D]; omega)).2

private theorem stable_min (r K : ℕ) (hK : (2*(2*r+1)+1)^2 ≤ K) :
    let valid := fun (K : ℕ) (p : ℕ → ℤ) =>
    (∀ i < K, ∀ j < K, p i = p j → i = j) ∧
    (∀ i < K, ∀ S : Finset ℕ,
      (∀ j, j ∈ S ↔ Adjacent (spiralCell j) (spiralCell i)) →
      (∀ j ∈ S, j < K) → p i = S.sum p)
    ∀ p q : ℕ → ℤ, valid ((2*(2*r+1)+1)^2) p → valid K q →
      (∀ v : ℕ → ℤ, valid ((2*(2*r+1)+1)^2) v → ∀ i < ((2*(2*r+1)+1)^2), (∀ j < i, p j = v j) → priority (p i) ≤ priority (v i)) →
      (∀ v : ℕ → ℤ, valid K v → ∀ i < K, (∀ j < i, q j = v j) → priority (q i) ≤ priority (v i)) →
      ∀ i < (2*r+1)^2, q i = p i := by
  intro valid p q hp hq lp lq
  obtain ⟨v,hv,hvp⟩ := extend_square r K p hp
  have qr : valid ((2*(2*r+1)+1)^2) q := by
    refine ⟨fun i hi j hj h => hq.1 i (hi.trans_le hK) j (hj.trans_le hK) h,?_⟩
    intro i hi S he ht
    exact hq.2 i (hi.trans_le hK) S he fun j hj => (ht j hj).trans_le hK
  have bound := Nat.pow_le_pow_left (show 2*r+1 ≤ 2*(2*r+1)+1 by omega) 2
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have a := lp q qr i (hi.trans_le bound) (fun j hj => (ih j hj (hj.trans hi)).symm)
    have b := lq v hv i ((hi.trans_le bound).trans_le hK)
      (fun j hj => (ih j hj (hj.trans hi)).trans (hvp j (hj.trans hi)).symm)
    rw [hvp _ hi] at b
    unfold priority at a b
    split_ifs at a b <;> omega

set_option maxHeartbeats 1200000 in
private theorem blocked (K r : ℕ) (p : ℕ → ℤ) (z : ℤ)
    (hr : 0 < r) (hc : ((2*r-1)^2+(2*r-1)) < K)
    (hp : ((fun (K : ℕ) (p : ℕ → ℤ) =>
    (∀ i < K, ∀ j < K, p i = p j → i = j) ∧
    (∀ i < K, ∀ S : Finset ℕ,
      (∀ j, j ∈ S ↔ Adjacent (spiralCell j) (spiralCell i)) →
      (∀ j ∈ S, j < K) → p i = S.sum p)) K p))
    (lp : (∀ q : ℕ → ℤ, ((fun (K : ℕ) (p : ℕ → ℤ) =>
    (∀ i < K, ∀ j < K, p i = p j → i = j) ∧
    (∀ i < K, ∀ S : Finset ℕ,
      (∀ j, j ∈ S ↔ Adjacent (spiralCell j) (spiralCell i)) →
      (∀ j ∈ S, j < K) → p i = S.sum p)) K q) → ∀ i < K, (∀ j < i, p j = q j) → priority (p i) ≤ priority (q i)))
    (hz : priority z < priority (p ((2*r-1)^2+(2*r-1)))) :
    let d := 2*(r:ℤ)
    let f := fun i : ℕ =>
        let a := spiralCell i
        if a.1 + a.2 = d then (if a.1 % 2 = 0 then (1:ℤ) else -1)
        else if a.1 + a.2 = d+1 then (if a.1 % 2 = 0 then -a.1 else a.1)
        else 0
    let T := (if (r:ℤ)%2 = 0 then (1:ℤ) else -1)*(z-p ((2*r-1)^2+(2*r-1)))
    ∃ i < K, ∃ j < K, f i ≠ f j ∧ p i + T*f i = p j + T*f j ∧
      ((|(spiralCell i).1|+|(spiralCell i).2| ≤ d ∧
        |(spiralCell j).1|+|(spiralCell j).2| ≤ d) ∨
      ((spiralCell i).1+(spiralCell i).2 = d+1 ∧
        (spiralCell j).1+(spiralCell j).2 = d+1 ∧
        (spiralCell i).1%2 = (spiralCell j).1%2 ∧
        |(spiralCell i).1|+|(spiralCell i).2| = d+1 ∧
        |(spiralCell j).1|+|(spiralCell j).2| = d+1)) := by
  intro d f T
  let c := ((2*r-1)^2+(2*r-1))
  obtain ⟨a,ha,h0,h1,h2⟩ := plane_wave d
  let A (i : ℕ) := p i + T * a (spiralCell i)
  obtain ⟨hcell,hprev⟩ := grid_facts.2.2 r hr
  have hc0 : A c = z := by
    dsimp only [A,c]
    rw [hcell,h1 _ _ (by dsimp [d]; omega)]
    dsimp only [T]
    split_ifs <;> ring
  have hprev' (i : ℕ) (hi : i < c) : A i = p i := by
    dsimp only [A]
    rw [h0 _ _ (hprev i hi), mul_zero, add_zero]
  have hlin : ∀ i < K, ∀ S : Finset ℕ,
      (∀ j, j ∈ S ↔ Adjacent (spiralCell j) (spiralCell i)) →
      (∀ j ∈ S, j < K) → A i = S.sum A := by
    intro i hi S hs ht
    simp only [A, sum_add_distrib, ← mul_sum, hp.2 i hi S hs ht, sum_neighbors a i S hs]
    exact congrArg (fun t => S.sum p + T*t) (ha (spiralCell i).1 (spiralCell i).2)
  have ht (i : ℕ) (h : |(spiralCell i).1|+|(spiralCell i).2| ≤ d+1) :
      a (spiralCell i) = f i := by
    dsimp only [f]
    split
    · exact h1 _ _ (by assumption)
    split
    · exact h2 _ _ (by assumption)
    exact h0 (spiralCell i).1 (spiralCell i).2 (by
      simp only [abs_eq_max_neg] at h
      omega)
  by_contra none
  obtain ⟨q,hq,hqA⟩ := pack_finite K A d hlin (by
    intro i hi j hj hij hx he
    have ne := grid_facts.1.1.ne hij
    obtain ⟨li,lj⟩ := edge_limits d _ _ ne hx
    dsimp only [A] at he
    rw [ht i li, ht j lj] at he
    have hf : f i ≠ f j := by
      intro e
      rw [e] at he
      exact hij (hp.1 i hi j hj (add_right_cancel he))
    apply none
    refine ⟨i,hi,j,hj,hf,he,?_⟩
    rcases edge_limits_aux d _ _ ne hx with h | h
    · exact .inl h
    rcases face_limit d _ _ ne hx with h' | h'
    · exfalso
      apply hf
      have g (v : ℕ) (a : |(spiralCell v).1|+|(spiralCell v).2| = d+1)
          (b : (spiralCell v).1+(spiralCell v).2 ≤ d) : f v = 0 := by
        dsimp only [f]
        simp only [abs_eq_max_neg] at a
        split_ifs <;> omega
      exact (g i h.1 h'.1).trans (g j h.2 h'.2).symm
    exact .inr ⟨h'.1,h'.2.1,h'.2.2,h⟩)
  have eq (i : ℕ) (hi : i ≤ c) : q i = A i := by
    have ir : i < (2*r+1)^2 := by
      apply lt_of_le_of_lt hi
      change (2*r-1)^2+(2*r-1) < _
      nlinarith [show 2*r-1+1=2*r by omega]
    obtain ⟨u,v⟩ := (grid_facts.2.1 i r).1 ir
    exact hqA i (by dsimp [d]; omega)
  have h := lp q hq c hc (fun i hi => ((eq i hi.le).trans (hprev' i hi)).symm)
  rw [eq c le_rfl,hc0] at h
  exact hz.not_ge h

set_option maxHeartbeats 1600000 in
private theorem corner_bound (K r : ℕ) (p : ℕ → ℤ)
    (hr : 0 < r) (hc : ((2*r-1)^2+(2*r-1)) < K)
    (hp : ((fun (K : ℕ) (p : ℕ → ℤ) =>
    (∀ i < K, ∀ j < K, p i = p j → i = j) ∧
    (∀ i < K, ∀ S : Finset ℕ,
      (∀ j, j ∈ S ↔ Adjacent (spiralCell j) (spiralCell i)) →
      (∀ j ∈ S, j < K) → p i = S.sum p)) K p))
    (lp : (∀ q : ℕ → ℤ, ((fun (K : ℕ) (p : ℕ → ℤ) =>
    (∀ i < K, ∀ j < K, p i = p j → i = j) ∧
    (∀ i < K, ∀ S : Finset ℕ,
      (∀ j, j ∈ S ↔ Adjacent (spiralCell j) (spiralCell i)) →
      (∀ j ∈ S, j < K) → p i = S.sum p)) K q) → ∀ i < K, (∀ j < i, p j = q j) → priority (p i) ≤ priority (q i))) :
    (p ((2*r-1)^2+(2*r-1))).natAbs ≤ (2*r+2)*2*(2*(2*r+1)+1)^2 := by
  classical
  let d := 2*(r:ℤ)
  let c := ((2*r-1)^2+(2*r-1))
  let f := fun i : ℕ =>
      let a := spiralCell i
      if a.1 + a.2 = d then (if a.1 % 2 = 0 then (1:ℤ) else -1)
      else if a.1 + a.2 = d+1 then (if a.1 % 2 = 0 then -a.1 else a.1)
      else 0
  let s := (if (r:ℤ)%2 = 0 then (1:ℤ) else -1)
  let S := range ((2*(2*r+1)+1)^2)
  let A := S.filter (fun i => |(spiralCell i).1| + |(spiralCell i).2| ≤ d+1 ∧ f i ≠ 0)
  have mem (i : ℕ) (hi : |(spiralCell i).1|+|(spiralCell i).2| ≤ d+1) :
      i ∈ S := by
    apply mem_range.mpr
    rw [grid_facts.2.1]
    simp only [d, abs_eq_max_neg] at hi ⊢
    constructor <;> omega
  have info (i : ℕ) (hi : i ∈ A) :
      0 ≤ (spiralCell i).1 ∧ (spiralCell i).1 ≤ d+1 ∧
      (spiralCell i).1+(spiralCell i).2 ∈ Set.Icc d (d+1) := by
    obtain ⟨_,le,ne⟩ := mem_filter.mp hi
    simp only [abs_eq_max_neg] at le
    simp only [Set.mem_Icc]
    by_cases h : (spiralCell i).1+(spiralCell i).2 < d
    · apply (ne _).elim
      dsimp only [f]
      split_ifs <;> omega
    omega
  have ca : A.card ≤ (2*r+2)*2 := by
    let code (i : ℕ) := ((spiralCell i).1.natAbs, ((spiralCell i).1+(spiralCell i).2-d).natAbs)
    have h : A.card ≤ ((range (2*r+2)) ×ˢ (range 2)).card := by
      apply card_le_card_of_injOn code
      · intro i hi
        obtain ⟨h1,h2,h3,h4⟩ := info i hi
        simp only [mem_coe, mem_product, mem_range, code]
        dsimp only [d] at h2
        constructor <;> omega
      · intro i hi j hj he
        obtain ⟨h1,h2,h3,h4⟩ := info i hi
        obtain ⟨k1,k2,k3,k4⟩ := info j hj
        simp only [code, Prod.mk.injEq] at he
        apply grid_facts.1.1
        exact Prod.ext (by omega) (by omega)
    simpa using h
  have witnesses (z : ℕ) (hz : z < (p c).natAbs) :
      ∃ ij : ℕ × ℕ, ij ∈ A ×ˢ S ∧ f ij.1 ≠ f ij.2 ∧
        p ij.1 + s*((z:ℤ)-p c)*f ij.1 = p ij.2 + s*((z:ℤ)-p c)*f ij.2 := by
    have hlt : priority (z:ℤ) < priority (p c) := by
      unfold priority
      split_ifs <;> omega
    obtain ⟨i,_,j,_,hn,he,hd⟩ := blocked K r p z hr hc hp lp hlt
    change f i ≠ f j at hn
    have li : |(spiralCell i).1|+|(spiralCell i).2| ≤ d+1 := by omega
    have lj : |(spiralCell j).1|+|(spiralCell j).2| ≤ d+1 := by omega
    by_cases hi : f i = 0
    · have hj : f j ≠ 0 := fun h => hn (hi.trans h.symm)
      exact ⟨(j,i), mem_product.mpr ⟨mem_filter.mpr ⟨mem j lj,lj,hj⟩,mem i li⟩,Ne.symm hn,he.symm⟩
    exact ⟨(i,j), mem_product.mpr ⟨mem_filter.mpr ⟨mem i li,li,hi⟩,mem j lj⟩,hn,he⟩
  choose! g hg hn he using witnesses
  have h : (range (p c).natAbs).card ≤ (A ×ˢ S).card := by
    apply card_le_card_of_injOn g
    · exact fun i hi => hg i (mem_range.mp hi)
    · intro x hx y hy eq
      have ex := he x (mem_range.mp hx)
      have ey := he y (mem_range.mp hy)
      rw [eq] at ex
      have pr : (s * ((x:ℤ)-y)) * (f (g y).1 - f (g y).2) = 0 := by
        linear_combination ex - ey
      have hxy := (mul_eq_zero.mp pr).resolve_right (sub_ne_zero.mpr (hn y (mem_range.mp hy)))
      have hs : s ≠ 0 := by dsimp only [s]; split <;> decide
      have := (mul_eq_zero.mp hxy).resolve_left hs
      omega
  simp only [card_range,card_product,S] at h
  exact h.trans (Nat.mul_le_mul_right _ ca)

private theorem choose_radius (z : ℤ) (S B : Finset ℕ) (R K : ℕ) (p : ℕ → ℤ)
    (hR : (z.natAbs^2+priority z+1)^2 ≤ R)
    (hs : 2 * R.sqrt < S.card) (hb : B.card ≤ R.sqrt)
    (hsi : ∀ r ∈ S, 1 ≤ r ∧ ((2*r-1)^2+(2*r-1)) < K)
    (hp : ∀ i < K, ∀ j < K, p i = p j → i = j) :
    ∃ r ∈ S, r ∉ B ∧ z.natAbs^2 ≤ r ∧ priority z < priority (p ((2*r-1)^2+(2*r-1))) := by
  let D := S.filter (fun r => priority (p ((2*r-1)^2+(2*r-1))) ≤ priority z)
  have hD : D.card ≤ priority z + 1 := by
    have : D.card ≤ (range (priority z + 1)).card := by
      apply card_le_card_of_injOn (fun r => priority (p ((2*r-1)^2+(2*r-1))))
      · intro i hi
        exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)
      · intro i hi j hj e
        obtain ⟨hi1, hi2⟩ := hsi i (mem_filter.mp hi).1
        obtain ⟨hj1, hj2⟩ := hsi j (mem_filter.mp hj).1
        have inj : Function.Injective priority := by
          intro a b he
          unfold priority at he
          split_ifs at he <;> omega
        have hh := hp _ hi2 _ hj2 (inj e)
        have := congrArg spiralCell hh
        rw [(grid_facts.2.2 i hi1).1, (grid_facts.2.2 j hj1).1] at this
        exact Int.ofNat_inj.mp (congrArg Prod.fst this)
    simpa using this
  by_contra! hn
  have sub : S ⊆ (B ∪ range (z.natAbs^2)) ∪ D := by
    intro r hr
    by_cases h : r ∈ B
    · exact mem_union_left _ (mem_union_left _ h)
    by_cases H : r < z.natAbs^2
    · exact mem_union_left _ (mem_union_right _ (mem_range.mpr H))
    exact mem_union_right _ (mem_filter.mpr ⟨hr,hn r hr h (le_of_not_gt H)⟩)
  have u := (card_le_card sub).trans (card_union_le _ _)
  have v := card_union_le B (range (z.natAbs^2))
  rw [card_range] at v
  have := Nat.le_sqrt.mpr (show (z.natAbs^2+priority z+1)*(z.natAbs^2+priority z+1) ≤ R by
    simpa only [sq] using hR)
  omega

def H1 : Prop :=
  let valid := fun (K : ℕ) (p : ℕ → ℤ) =>
    (∀ i < K, ∀ j < K, p i = p j → i = j) ∧
    (∀ i < K, ∀ S : Finset ℕ,
      (∀ j, j ∈ S ↔ Adjacent (spiralCell j) (spiralCell i)) →
      (∀ j ∈ S, j < K) → p i = S.sum p)
  ∀ z : ℤ, ∀ L : ℕ, ∃ R : ℕ, L ≤ R ∧
    let K := (2*(2*(2*R)+1)+1)^2
    ∀ p : ℕ → ℤ, valid K p →
      (∀ q : ℕ → ℤ, valid K q → ∀ i < K,
        (∀ j < i, p j = q j) → priority (p i) ≤ priority (q i)) →
      (∀ r : ℕ, 1 ≤ r → r ≤ R →
        (p ((2*r-1)^2+(2*r-1))).natAbs ≤ (2*r+2)*2*(2*(2*r+1)+1)^2) →
      ∃ S : Finset ℕ, 2 * R.sqrt < S.card ∧ ∀ r ∈ S,
        1 ≤ r ∧ r ≤ R ∧
        let d := 2*(r:ℤ)
        let c := ((2*r-1)^2+(2*r-1))
        let T := (if (r:ℤ)%2 = 0 then (1:ℤ) else -1)*(z-p c)
        let f := fun i : ℕ =>
          let a := spiralCell i
          if a.1+a.2 = d then (if a.1%2 = 0 then (1:ℤ) else -1) else 0
        ∀ i < K, ∀ j < K, i ≠ j →
          |(spiralCell i).1|+|(spiralCell i).2| ≤ d →
          |(spiralCell j).1|+|(spiralCell j).2| ≤ d →
          p i + T*f i = p j + T*f j →
          (i = c ∧ f j = 0) ∨ (j = c ∧ f i = 0)

def H2 : Prop :=
  let valid := fun (K : ℕ) (p : ℕ → ℤ) =>
    (∀ i < K, ∀ j < K, p i = p j → i = j) ∧
    (∀ i < K, ∀ S : Finset ℕ,
      (∀ j, j ∈ S ↔ Adjacent (spiralCell j) (spiralCell i)) →
      (∀ j ∈ S, j < K) → p i = S.sum p)
  ∃ L : ℕ, ∀ R ≥ L,
    let K := (2*(2*(2*R)+1)+1)^2
    ∀ p : ℕ → ℤ, valid K p →
      (∀ q : ℕ → ℤ, valid K q → ∀ i < K,
        (∀ j < i, p j = q j) → priority (p i) ≤ priority (q i)) →
      (∀ r : ℕ, 1 ≤ r → r ≤ R →
        (p ((2*r-1)^2+(2*r-1))).natAbs ≤ (2*r+2)*2*(2*(2*r+1)+1)^2) →
      ∃ B : Finset ℕ, B.card ≤ R.sqrt ∧ ∀ r : ℕ, 1 ≤ r → r ≤ R → r ∉ B →
        let d := 2*(r:ℤ)+1
        let c := ((2*r-1)^2+(2*r-1))
        ∀ i < K, ∀ j < K, i ≠ j →
          let a := spiralCell i
          let b := spiralCell j
          |a.1|+|a.2| = d → |b.1|+|b.2| = d →
          a.1+a.2 = d → b.1+b.2 = d → a.1%2 = b.1%2 →
          ∀ z : ℤ, z.natAbs^2 ≤ r →
            p i - p j ≠ (if (r:ℤ)%2 = 0 then (1:ℤ) else -1) * (z-p c) *
              (if a.1%2 = 0 then a.1-b.1 else b.1-a.1)

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_oeis_a358337_R1_H2_R1.H2 := by
  intro h1 h2 z
  obtain ⟨L,hL⟩ := h2
  obtain ⟨R,hr,hS⟩ := h1 z (max L ((z.natAbs^2+priority z+1)^2))
  let K := (2*(2*(2*R)+1)+1)^2
  let m := (2*(2*R)+1)^2
  obtain ⟨p,hp,lp⟩ := finite_min K
  have hc (r : ℕ) (hl : 1 ≤ r) (hu : r ≤ R) : ((2*r-1)^2+(2*r-1)) < K := by
    apply (grid_facts.2.1 _ (2*(2*R)+1)).2
    rw [(grid_facts.2.2 r hl).1]
    simp only [abs_eq_max_neg]
    constructor <;> omega
  have hb (r : ℕ) (hl : 1 ≤ r) (hu : r ≤ R) :
      (p ((2*r-1)^2+(2*r-1))).natAbs ≤ (2*r+2)*2*(2*(2*r+1)+1)^2 :=
    corner_bound K r p hl (hc r hl hu) hp lp
  obtain ⟨S,hs,hsr⟩ := hS p hp lp hb
  obtain ⟨B,hb',hbr⟩ := hL R (le_trans (le_max_left _ _) hr) p hp lp hb
  obtain ⟨r,hri,hrb,hzr,hz⟩ := choose_radius z S B R K p
    (le_trans (le_max_right _ _) hr) hs hb' (fun a ha =>
      ⟨(hsr a ha).1, hc a (hsr a ha).1 (hsr a ha).2.1⟩) hp.1
  obtain ⟨hl,hu,hi⟩ := hsr r hri
  have ho := hbr r hl hu hrb
  obtain ⟨i,hik,j,hjk,ne,e,he⟩ := blocked K r p z hl (hc r hl hu) hp lp hz
  let d := 2*(r:ℤ)
  let c := ((2*r-1)^2+(2*r-1))
  let T := (if (r:ℤ)%2 = 0 then (1:ℤ) else -1)*(z-p c)
  let f := fun i : ℕ =>
      let a := spiralCell i
      if a.1 + a.2 = d then (if a.1 % 2 = 0 then (1:ℤ) else -1)
      else if a.1 + a.2 = d+1 then (if a.1 % 2 = 0 then -a.1 else a.1)
      else 0
  change f i ≠ f j at ne
  change p i + T*f i = p j + T*f j at e
  have hij : i ≠ j := fun eq => ne (congrArg f eq)
  have hit : ∃ v < m, p v = z := by
    rcases he with ⟨li,lj⟩ | ⟨ai,aj,ab,li,lj⟩
    · let g := fun v : ℕ =>
        let a := spiralCell v
        if a.1+a.2 = d then (if a.1%2 = 0 then (1:ℤ) else -1) else 0
      have inside (v : ℕ) (hv : |(spiralCell v).1|+|(spiralCell v).2| ≤ d) :
          f v = g v ∧ v < m := by
        simp only [abs_eq_max_neg] at hv
        constructor
        · dsimp only [f,g]
          split_ifs <;> omega
        · apply (grid_facts.2.1 v (2*R)).2
          simp only [abs_eq_max_neg]
          dsimp only [d] at hv
          constructor <;> omega
      obtain ⟨fi,im⟩ := inside i li
      obtain ⟨fj,jm⟩ := inside j lj
      have gc : p c + T*g c = z := by
        dsimp only [g,c,T]
        rw [(grid_facts.2.2 r hl).1]
        simp only [show (r:ℤ)+r = d by dsimp only [d]; omega, if_true]
        split_ifs <;> ring
      rw [fi, fj] at e
      rcases hi i hik j hjk hij li lj e with ⟨ic,gj⟩ | ⟨jc,gi⟩
      · change i = c at ic
        change g j = 0 at gj
        rw [ic, gc, gj, mul_zero, add_zero] at e
        exact ⟨j,jm,e.symm⟩
      change j = c at jc
      change g i = 0 at gi
      rw [jc, gc, gi, mul_zero, add_zero] at e
      exact ⟨i,im,e⟩
    · exfalso
      apply ho i hik j hjk hij li lj ai aj ab z hzr
      change p i - p j = T * (if (spiralCell i).1%2 = 0 then
        (spiralCell i).1 - (spiralCell j).1 else (spiralCell j).1 - (spiralCell i).1)
      change (spiralCell i).1 + (spiralCell i).2 = d+1 at ai
      change (spiralCell j).1 + (spiralCell j).2 = d+1 at aj
      simp only [f,ai,aj,ab,show d+1 ≠ d by omega, if_false,if_true] at e
      rw [ab]
      split_ifs at e ⊢ <;> linear_combination e
  refine ⟨m,?_⟩
  intro N
  obtain ⟨v,hv,hpv⟩ := hit
  let W := max K (max N m)
  obtain ⟨q,hq,lq⟩ := finite_min W
  have agree : q v = p v := stable_min (2*R) W (le_max_left _ _) p q hp hq lp lq v hv
  exact ⟨W,le_max_right _ _,q,hq,lq,v,hv,agree.trans hpv⟩

end OMA.R_oeis_a358337_R1_H2_R1_H2_R1

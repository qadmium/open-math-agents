import OMAReductions.R_Green14_W_3_15_R3

-- Step Green14.W_3_15.R3.H3: hypothesis H3 of reduction Green14.W_3_15.R3
-- Credit: @qadmium
-- H3 := ∃ c : Icc (1 : ℕ) 217 → Fin 2,     (¬ ∃ s : Finset (Icc 1 217), ({(x : ℕ) | x ∈ s}).IsAPOfLength 3 ∧       ∀ x ∈ s, c x = 0) ∧     (¬ ∃ s : Finset (Icc 1 217), ({(x : ℕ) | x ∈ s}).IsAPOfLength 15 ∧       ∀ x ∈ s, c x = 1)

open Set

lemma OMA.avoid {k : ℕ} (hk : 3 ≤ k) (c : ℕ → Fin 2) (b : Fin 2)
    (check : ∀ a : Fin 218, ∀ d : Fin 109, 1 ≤ a.val → 1 ≤ d.val →
      a.val + (k - 1) * d.val ≤ 217 → ¬ ∀ i : Fin k, c (a.val + i.val * d.val) = b) :
    ¬ ∃ s : Finset (Icc (1 : ℕ) 217), ({(x : ℕ) | x ∈ s}).IsAPOfLength k ∧
      ∀ x ∈ s, c x.val = b := by
  rintro ⟨s, ⟨a, d, hcard, hset⟩, hmono⟩
  have term (i : ℕ) (hi : i < k) : a + i * d ∈ ({(x : ℕ) | x ∈ s} : Set ℕ) := by
    rw [hset]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  have first : a ∈ ({(x : ℕ) | x ∈ s} : Set ℕ) := by simpa using term 0 (by omega)
  have hd : 1 ≤ d := by
    by_contra! h
    have heq : ({(x : ℕ) | x ∈ s} : Set ℕ) = {a} := by
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨first, ?_⟩
      intro x hx
      rw [hset] at hx
      obtain ⟨i, _, rfl⟩ := hx
      simp [show d = 0 by omega]
    have he : (k : ℕ∞) = 1 := by rw [← hcard, heq]; simp
    have : k = 1 := by exact_mod_cast he
    omega
  obtain ⟨x, _, hx⟩ := first
  obtain ⟨y, _, hy⟩ := term (k - 1) (by omega)
  have ha : 1 ≤ a := hx ▸ x.property.1
  have hl : a + (k - 1) * d ≤ 217 := hy ▸ y.property.2
  have hb := Nat.mul_le_mul_right d (show 2 ≤ k - 1 by omega)
  apply check ⟨a, by omega⟩ ⟨d, by omega⟩ ha hd hl
  intro i
  obtain ⟨z, hz, hval⟩ := term i.val i.isLt
  change c (a + i.val * d) = b
  rw [← hval]
  exact hmono z hz

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56fb1a9fe5e9f4048d1e82bc8cb30dbc36e7984a/reductions/Green14.W_3_15.R2.lean#L203-L216 (via LTS Wiki)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem OMA.solution : OMA.R_Green14_W_3_15_R3.H3 := by
  let c (i : ℕ) : Fin 2 := if (0x8060030041001a0a10040080806001108080300420020c404400 : ℕ).testBit i then 0 else 1
  refine ⟨fun x => c x.val, OMA.avoid (k := 3) (by decide) c 0 ?_,
    OMA.avoid (k := 15) (by decide) c 1 ?_⟩
  · decide +kernel
  · decide +kernel

import Mathlib

/-!
# Borel sets with almost equal sections

Source: https://mathoverflow.net/questions/280940
Credit: @qadmium
Conventions: Use strict rational lower cuts for the real line. This is an effective Borel coding with an arithmetically definable range and effective Borel inverse. Pair the two codes coordinatewise for the plane. Use the projection-of-a-computable-tree characterization of lightface analytic sets (Andrew Marks, Effective Descriptive Set Theory, Exercise 1.8). Both alternatives are recorded, with the stronger assertion first. Only sections over the projection are compared, as in the corrected question.
-/

namespace OMA.S_mo_280940

noncomputable def rationalAt (k : ℕ) : ℝ :=
  let (a, b) := k.unpair
  ((a.unpair.1 : ℝ) - a.unpair.2) / ((b : ℝ) + 1)

noncomputable def cut (x : ℝ) (k : ℕ) : ℕ :=
  if rationalAt k < x then 1 else 0

noncomputable def planeCode (z : ℝ × ℝ) (k : ℕ) : ℕ :=
  Nat.pair (cut z.1 k) (cut z.2 k)

def LightAnalytic {X : Type} (code : X → ℕ → ℕ) (A : Set X) : Prop :=
  ∃ T : List (ℕ × ℕ) → Prop, ComputablePred T ∧
    (∀ s, T s → ∀ k, T (s.take k)) ∧
    ∀ x : X, x ∈ A ↔ ∃ w : ℕ → ℕ, ∀ k : ℕ,
      T (List.ofFn (fun i : Fin k => (code x i, w i)))

def LightDelta {X : Type} (code : X → ℕ → ℕ) (A : Set X) : Prop :=
  LightAnalytic code A ∧ LightAnalytic code Aᶜ

def vertical (B : Set (ℝ × ℝ)) (x : ℝ) : Set ℝ := {y | (x, y) ∈ B}

def Represents (B : Set (ℝ × ℝ)) (X : Set ℝ) : Prop :=
  ∀ x, (vertical B x).Nonempty → (symmDiff X (vertical B x)).Countable

theorem main :
    ∀ B : Set (ℝ × ℝ), B.Nonempty → LightDelta planeCode B →
      (∀ x y, (vertical B x).Nonempty → (vertical B y).Nonempty →
        (symmDiff (vertical B x) (vertical B y)).Countable) →
      (∃ X : Set ℝ, LightDelta cut X ∧ Represents B X) ∧
      (∃ X : Set ℝ, LightAnalytic cut X ∧ Represents B X) := by
  sorry

end OMA.S_mo_280940

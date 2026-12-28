import Std

/- Local proof obligations, not a formalization of the entire rule.
   Natural utility tables can represent rational rows after positive scaling. -/
namespace Proposal

-- Each row test compares the owner's value with every trimmed value.
def Row {I : Type} (u : I → Nat) (d : I → I → Nat) (a : I) : Prop :=
  ∀ k, d a k ≤ u a

-- Transfer from the signal sender j to i. The two changed columns are
-- bounded by the old untrimmed recipient value and old trimmed donor value.
theorem transfer {I : Type} (u : I → Nat) (d e : I → I → Nat)
    (i j : I) (old : ∀ a, Row u d a)
    (donor : ∀ k, e j k = 0)
    (recv : ∀ a, a ≠ i → a ≠ j → e a i ≤ u a)
    (rest : ∀ a k, a ≠ i → a ≠ j → k ≠ i → e a k ≤ d a k)
    (v : I → Nat) (same : ∀ a, a ≠ i → a ≠ j → v a = u a) :
    ∀ a, a ≠ i → Row v e a := by
  intro a hai k
  by_cases haj : a = j
  · subst a
    rw [donor k]
    exact Nat.zero_le _
  rw [same a hai haj]
  by_cases hki : k = i
  · subst k
    exact recv a hai haj
  exact Nat.le_trans (rest a k hai haj hki) (old a k)

-- One trimming rotation. src names the old column supplying each
-- new column. Movers get the row maximum, including the self column.
theorem rotation {I : Type} (i : I) (u v : I → Nat)
    (d e : I → I → Nat) (src : I → I) (move : I → Prop)
    (ok : ∀ a, a ≠ i → Row u d a)
    (violation : ∃ k, u i < d i k)
    (shrink : ∀ a k, e a k ≤ d a (src k))
    (stay : ∀ a, ¬ move a → v a = u a)
    (pick : ∀ a, move a → v a = d a (src a))
    (best : ∀ a, move a → ∀ k, d a k ≤ d a (src a)) :
    (∀ a, a ≠ i → Row v e a) ∧ u i ≤ v i ∧
    (move i → u i < v i ∧ Row v e i) := by
  have moved : ∀ a, move a → Row v e a := by
    intro a h k
    rw [pick a h]
    exact Nat.le_trans (shrink a k) (best a h (src k))
  have gain : move i → u i < v i := by
    intro h
    obtain ⟨k, hk⟩ := violation
    rw [pick i h]
    exact Nat.lt_of_lt_of_le hk (best i h k)
  constructor
  · intro a ha
    by_cases h : move a
    · exact moved a h
    intro k
    rw [stay a h]
    exact Nat.le_trans (shrink a k) (ok a ha (src k))
  constructor
  · by_cases h : move i
    · exact Nat.le_of_lt (gain h)
    · exact Nat.le_of_eq (stay i h).symm
  · exact fun h => ⟨gain h, moved i h⟩

-- Integer part of the signal. The payload is the already packed code.
theorem liftCode (c R H : Nat) (hc : c < R) :
    (c + (H+1)*R) % R = c ∧ H < c + (H+1)*R := by
  constructor
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  · have r : 1 ≤ R := by omega
    have h := Nat.mul_le_mul_left (H+1) r
    rw [Nat.mul_one] at h
    omega

-- Exact threshold test x/(1+x) < p/q by cross multiplication.
-- p/q is the midpoint of the two transformed integer reports.
def below (x p q : Nat) : Prop := x*q < p*(1+x)

theorem midpoint (x y : Nat) (h : x < y) :
    let p := x*(1+y)+y*(1+x)
    let q := 2*(1+x)*(1+y)
    below x p q ∧ ¬ below y p q := by
  dsimp [below]
  have hxy : x*(1+y) < y*(1+x) := by
    rw [Nat.mul_add, Nat.mul_add y, Nat.mul_one, Nat.mul_one, Nat.mul_comm y x]
    omega
  have h1 := Nat.mul_lt_mul_of_pos_right
    (show 2*(x*(1+y)) < x*(1+y)+y*(1+x) by omega) (show 0 < 1+x by omega)
  have h2 := Nat.mul_lt_mul_of_pos_right
    (show x*(1+y)+y*(1+x) < 2*(y*(1+x)) by omega) (show 0 < 1+y by omega)
  constructor
  · rw [show x*(2*(1+x)*(1+y)) = 2*(x*(1+y))*(1+x) by ac_rfl]
    exact h1
  · apply Nat.not_lt_of_ge
    apply Nat.le_of_lt
    rw [show y*(2*(1+x)*(1+y)) = 2*(y*(1+x))*(1+y) by ac_rfl]
    exact h2

-- The set C represents completions of the known reports. A single
-- accepted proposal with the transfer bound rules out safety.
theorem notSafe {C A : Type} (util : A → Nat) (truth lie : C → A)
    (w : C) (proposal draft : A) (g : Nat)
    (positive : 0 < g) (bound : util draft + g ≤ util proposal)
    (accept : truth w = proposal) (fallback : lie w = draft) :
    ¬ (∀ z, util (truth z) ≤ util (lie z)) := by
  intro safe
  have h := safe w
  rw [accept, fallback] at h
  omega

#print axioms transfer
#print axioms rotation
#print axioms liftCode
#print axioms midpoint
#print axioms notSafe
end Proposal

import Mathlib

/-! Chapter 3: May We Argue by Contradiction? -/

namespace Ch03

-- 3.1 Negation is a function that yields False
example (P : Prop) : ¬ (P ∧ ¬ P) := by
  intro h
  obtain ⟨hp, hnp⟩ := h
  exact hnp hp

-- 3.2 Real proof by contradiction
example (P : Prop) (h : ¬ ¬ P) : P := by
  by_contra hn
  exact h hn

-- 3.3 De Morgan (no excluded middle needed)
example (P Q : Prop) (h : ¬ (P ∨ Q)) : ¬ P ∧ ¬ Q := by
  constructor
  · intro hp
    exact h (Or.inl hp)
  · intro hq
    exact h (Or.inr hq)

-- 3.3 De Morgan (excluded middle needed)
example (P Q : Prop) (h : ¬ (P ∧ Q)) : ¬ P ∨ ¬ Q := by
  by_cases hp : P
  · right
    intro hq
    exact h ⟨hp, hq⟩
  · left
    exact hp

-- 3.4 An existence proof with no witness
theorem irrational_pow_irrational :
    ∃ a b : ℝ, Irrational a ∧ Irrational b ∧
      ∃ q : ℚ, (q : ℝ) = a ^ b := by
  by_cases h : ∃ q : ℚ, (q : ℝ) = √2 ^ √2
  · exact ⟨√2, √2, irrational_sqrt_two,
      irrational_sqrt_two, h⟩
  · refine ⟨√2 ^ √2, √2, h, irrational_sqrt_two,
      2, ?_⟩
    rw [← Real.rpow_mul (Real.sqrt_nonneg 2),
      Real.mul_self_sqrt (by norm_num)]
    norm_num

end Ch03

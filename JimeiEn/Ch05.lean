import Mathlib

/-! Chapter 5: Adding Odd Numbers Gives a Square -/

namespace Ch05

-- 5.2 Using the summation sign ∑
example : ∑ i ∈ Finset.range 5, (2 * i + 1) = 25 := by
  decide

-- 5.3 Proof by induction
theorem sum_odd (n : ℕ) :
    ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

-- 5.5 Induction for an inequality
theorem succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    omega

end Ch05

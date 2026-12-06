import Mathlib

/-! Chapter 4: 1 + 2 + ... + n = n(n+1)/2 -/

namespace Ch04

-- 4.2 Defining the sum as a function
def sumTo : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumTo n + (n + 1)

#eval sumTo 100

-- 4.4 Natural-number division rounds down
example : 7 / 2 = 3 := by decide

example : 3 - 5 = 0 := by decide

example (a b : ℕ) (h : b ≤ a) : a - b + b = a := by
  omega

-- 4.5 Proving a version without division
theorem two_mul_sumTo (n : ℕ) :
    2 * sumTo n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo, mul_add, ih]
    ring

theorem two_mul_sumTo' (n : ℕ) :
    2 * sumTo n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc 2 * sumTo (n + 1)
        = 2 * (sumTo n + (n + 1)) := by rw [sumTo]
      _ = 2 * sumTo n + 2 * (n + 1) := by ring
      _ = n * (n + 1) + 2 * (n + 1) := by rw [ih]
      _ = (n + 1) * (n + 1 + 1) := by ring

-- 4.6 Back to the version with division
theorem sumTo_eq (n : ℕ) :
    sumTo n = n * (n + 1) / 2 := by
  rw [← two_mul_sumTo]
  omega

-- 4.7 Homework from Chapter 1: 0 + n = n
inductive N where
  | zero : N
  | succ : N → N

open N

def add : N → N → N
  | n, zero => n
  | n, succ m => succ (add n m)

theorem add_zero_left (n : N) : add zero n = n := by
  induction n with
  | zero => rfl
  | succ m ih => rw [add, ih]

-- 4.8 Comparing with Mathlib
example (n : ℕ) :
    (∑ i ∈ Finset.range n, i) * 2 = n * (n - 1) :=
  Finset.sum_range_id_mul_two n

end Ch04

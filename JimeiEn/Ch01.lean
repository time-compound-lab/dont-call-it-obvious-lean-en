import Mathlib

/-! Chapter 1: Proving 1 + 1 = 2 -/

namespace Ch01

-- 1.1 The first line
example : 1 + 1 = 2 := by
  rfl

example : 1 + 1 = 2 := by
  decide

example : 123456 * 654321 = 80779853376 := by
  norm_num

-- 1.2 Reading the goal
example (n : ℕ) (h : n = 3) : n + 1 = 4 := by
  rw [h]

-- 1.3 Building the natural numbers ourselves
inductive N where
  | zero : N
  | succ : N → N

open N

def add : N → N → N
  | n, zero => n
  | n, succ m => succ (add n m)

def one : N := succ zero
def two : N := succ one

example : add one one = two := by
  rfl

-- 1.5 "Obvious" has a direction
example (n : N) : add n zero = n := by
  rfl

end Ch01

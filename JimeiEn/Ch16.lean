import Mathlib
import JimeiEn.Ch02
import JimeiEn.Ch03
import JimeiEn.Ch04
import JimeiEn.Ch07
import JimeiEn.Ch12
import JimeiEn.Ch13

/-! Chapter 16: What "Obvious" Really Means -/

namespace Ch16

-- 16.2 "Obvious" by computation
example : (2 : ℕ) ^ 10 = 1024 := by decide
example : Nat.Prime 97 := by norm_num

-- 16.3 "Obvious" by rewriting
example (n : ℕ) : 0 + n * 1 = n := by simp

-- simp? tells us which lemmas simp used
example (n : ℕ) : 0 + n * 1 = n := by
  simp only [mul_one, zero_add]

-- 16.4 "Obvious" by algebra
example (a b : ℝ) :
    (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  ring

-- 16.5 "Obvious" by inequalities
example (x y : ℕ) (h : x < y) : x + 1 ≤ y := by omega

example (x y : ℝ) (h1 : x < y) (h2 : y < 3) :
    x < 3 := by
  linarith

example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ a * b + a ^ 2 := by
  positivity

-- omega fails here, but nlinarith succeeds
example (x y : ℕ) (h : x ≤ y) : x * x ≤ y * y := by
  nlinarith

-- 16.7 The barber, without excluded middle
theorem barber' {α : Type} (mem : α → α → Prop) :
    ¬ ∃ R, ∀ x, mem x R ↔ ¬ mem x x := by
  rintro ⟨R, hR⟩
  exact iff_not_self (hR R)

#print axioms barber'

-- Sidebar at the end of the chapter:
-- show_term shows the proof a tactic built
example (n : ℕ) : 0 + n * 1 = n := by
  show_term simp

-- show_term ring prints a proof of more than
-- 200 lines (34 internal theorems)
example (a b : ℕ) :
    (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  show_term ring

-- 16.8
theorem huge (n : ℕ) (h : n < 0) : n = 2099 := by
  omega

end Ch16

-- 16.7 What does a proof depend on?
#print axioms Ch04.two_mul_sumTo
#print axioms Ch02.exists_bigger
#print axioms Ch12.cantor
#print axioms Ch13.barber
#print axioms Ch16.barber'
#print axioms Ch03.irrational_pow_irrational
#print axioms Ch07.sqrt_two_irrational

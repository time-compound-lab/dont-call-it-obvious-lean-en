import Mathlib

/-! Chapter 6: If n² Is Even, Then n Is Even -/

namespace Ch06

-- 6.2 Checking the definitions of even and odd
example : Even 10 := ⟨5, rfl⟩
example : Odd 7 := ⟨3, rfl⟩

-- 6.3 The square of an odd number is odd
theorem odd_sq (n : ℕ) (h : Odd n) : Odd (n ^ 2) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨2 * k ^ 2 + 2 * k, by ring⟩

-- 6.4 Taking the contrapositive
theorem even_of_even_sq (n : ℕ) (h : Even (n ^ 2)) :
    Even n := by
  contrapose! h
  rw [Nat.not_even_iff_odd] at h ⊢
  exact odd_sq n h

-- 6.5 Comparing with Mathlib
example (n : ℕ) (h : Even (n ^ 2)) : Even n :=
  (Nat.even_pow.mp h).1

-- 6.5 "Not even" is "odd", by hand
theorem my_not_even_iff_odd (n : ℕ) :
    ¬ Even n ↔ Odd n := by
  constructor
  · intro h
    have h2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases h2 with h0 | h1
    · exfalso
      exact h ⟨n / 2, by omega⟩
    · exact ⟨n / 2, by omega⟩
  · rintro ⟨m, hm⟩ ⟨r, hr⟩
    omega

end Ch06

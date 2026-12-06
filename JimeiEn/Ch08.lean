import Mathlib

/-! Chapter 8: There Are Infinitely Many Primes -/

namespace Ch08

-- 8.2 A common misconception
example : 2 * 3 * 5 * 7 * 11 * 13 + 1 = 59 * 509 := by
  norm_num

example : ¬ Nat.Prime 30031 := by
  norm_num

-- 8.4 There is a prime at least n, for every n
theorem exists_prime_ge (n : ℕ) :
    ∃ p, n ≤ p ∧ p.Prime := by
  -- let N = n! + 1
  set N := n.factorial + 1
  -- let p be the smallest prime factor of N
  set p := N.minFac
  have hN1 : N ≠ 1 := by
    have := Nat.factorial_pos n
    omega
  have hp : p.Prime := Nat.minFac_prime hN1
  refine ⟨p, ?_, hp⟩
  -- assume p < n and derive a contradiction
  by_contra hlt
  rw [not_le] at hlt
  have h1 : p ∣ n.factorial :=
    Nat.dvd_factorial hp.pos hlt.le
  have h2 : p ∣ N := Nat.minFac_dvd N
  have h3 : p ∣ 1 := (Nat.dvd_add_right h1).mp h2
  exact hp.one_lt.ne' (Nat.dvd_one.mp h3)

-- 8.5 Comparing with Mathlib
example (n : ℕ) : ∃ p, n ≤ p ∧ p.Prime :=
  Nat.exists_infinite_primes n

-- 8.5 Every n >= 2 has a prime factor (by hand)
theorem exists_prime_dvd (n : ℕ) (hn : 2 ≤ n) :
    ∃ p, p.Prime ∧ p ∣ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hp : n.Prime
    · exact ⟨n, hp, dvd_refl n⟩
    · have hm : ∃ m, 2 ≤ m ∧ m < n ∧ m ∣ n := by
        by_contra hno
        apply hp
        rw [Nat.prime_def_lt']
        refine ⟨hn, ?_⟩
        intro m h2 hlt hd
        exact hno ⟨m, h2, hlt, hd⟩
      obtain ⟨m, hm2, hmlt, hmn⟩ := hm
      obtain ⟨p, hpp, hpm⟩ := ih m hmlt hm2
      exact ⟨p, hpp, dvd_trans hpm hmn⟩

theorem exists_prime_ge' (n : ℕ) :
    ∃ p, n ≤ p ∧ p.Prime := by
  have h2 : 2 ≤ n.factorial + 1 := by
    have := Nat.factorial_pos n
    omega
  obtain ⟨p, hp, hpN⟩ := exists_prime_dvd _ h2
  refine ⟨p, ?_, hp⟩
  by_contra hlt
  rw [not_le] at hlt
  have h1 : p ∣ n.factorial :=
    Nat.dvd_factorial hp.pos hlt.le
  have h3 : p ∣ 1 := (Nat.dvd_add_right h1).mp hpN
  exact hp.one_lt.ne' (Nat.dvd_one.mp h3)

end Ch08

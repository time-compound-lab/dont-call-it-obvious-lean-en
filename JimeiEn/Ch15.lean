import Mathlib

/-! Chapter 15: 1/n Converges to 0 -/

namespace Ch15

-- 15.3 An ε-N proof by hand
theorem one_div_tendsto :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      |(1 : ℝ) / n - 0| < ε := by
  intro ε hε
  -- Archimedean property: some N exceeds 1/ε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hNpos : (0 : ℝ) < N :=
    lt_trans (by positivity) hN
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le hNpos hn'
  rw [sub_zero, abs_of_pos (by positivity),
    div_lt_iff₀ hnpos]
  have h1 : 1 / ε < n := lt_of_lt_of_le hN hn'
  rw [div_lt_iff₀ hε] at h1
  linarith

-- 15.4 Dividing by zero
example : (1 : ℝ) / 0 = 0 := by simp

-- 15.5 Comparing with Mathlib
open Filter Topology

example : Tendsto (fun n : ℕ ↦ (1 : ℝ) / n)
    atTop (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat

example : Tendsto (fun n : ℕ ↦ (1 : ℝ) / n)
    atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := one_div_tendsto ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  exact hN n hn

end Ch15

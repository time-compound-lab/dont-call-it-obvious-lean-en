import Mathlib

/-! Chapter 11: The Pigeonhole Principle -/

namespace Ch11

-- 11.2 Small cases by brute force
example : ∀ f : Fin 3 → Fin 2,
    ¬ Function.Injective f := by
  decide

-- 11.3 General case: n + 1 pigeons, n holes
theorem pigeonhole (n : ℕ) (f : Fin (n + 1) → Fin n) :
    ¬ Function.Injective f := by
  intro hf
  have h := Fintype.card_le_of_injective f hf
  simp at h

-- 11.5 Proving it with our own hands
theorem shrink (n : ℕ)
    (f : Fin (n + 2) → Fin (n + 1))
    (hf : Function.Injective f) :
    ∃ g : Fin (n + 1) → Fin n,
      Function.Injective g := by
  -- swap the last pigeon's hole with the last hole
  let s := Equiv.swap (f (Fin.last (n + 1)))
    (Fin.last n)
  -- no other pigeon is in the last hole
  have hs : ∀ i : Fin (n + 1),
      s (f i.castSucc) ≠ Fin.last n := by
    intro i h
    have h1 : s (f i.castSucc)
        = s (f (Fin.last (n + 1))) := by
      simp [s, h]
    have h2 := hf (s.injective h1)
    exact (Fin.castSucc_lt_last i).ne h2
  -- remove the last pigeon and the last hole
  refine
    ⟨fun i ↦ (s (f i.castSucc)).castPred (hs i), ?_⟩
  intro i j hij
  have h3 :
      s (f i.castSucc) = s (f j.castSucc) := by
    simpa using hij
  exact Fin.castSucc_injective _
    (hf (s.injective h3))

theorem pigeonhole' (n : ℕ) :
    ∀ f : Fin (n + 1) → Fin n,
      ¬ Function.Injective f := by
  induction n with
  | zero =>
    intro f _
    exact (f 0).elim0
  | succ n ih =>
    intro f hf
    obtain ⟨g, hg⟩ := shrink n f hf
    exact ih g hg

-- 11.6 Two people with the same birth month
example (f : Fin 13 → Fin 12) :
    ∃ x y, x ≠ y ∧ f x = f y :=
  Fintype.exists_ne_map_eq_of_card_lt f (by simp)

end Ch11

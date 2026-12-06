import Mathlib

/-! Chapter 12: Cantor's Theorem -/

namespace Ch12

-- 12.2 ℕ embeds injectively into Set ℕ
example :
    Function.Injective (fun n : ℕ ↦ ({n} : Set ℕ)) :=
  Set.singleton_injective

-- 12.3 No f : α → Set α is surjective
theorem cantor {α : Type} (f : α → Set α) :
    ¬ Function.Surjective f := by
  intro hf
  -- d, the owner of the diagonal set {x | x ∉ f x}
  obtain ⟨d, hd⟩ := hf {x | x ∉ f x}
  have h : d ∈ f d ↔ d ∉ f d := by
    constructor
    · intro h1
      rw [hd] at h1
      exact h1
    · intro h2
      rw [hd]
      exact h2
  exact iff_not_self h

-- 12.5 Comparing with Mathlib
example {α : Type} (f : α → Set α) :
    ¬ Function.Surjective f :=
  Function.cantor_surjective f

end Ch12

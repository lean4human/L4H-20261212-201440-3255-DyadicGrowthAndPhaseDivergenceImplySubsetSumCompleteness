import Mathlib

open Filter
open scoped BigOperators

noncomputable def erdos254Count (A : Set ℕ) (x : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 x).filter (fun n => n ∈ A)).card

noncomputable def erdos254PhaseSum (A : Set ℕ) (θ : ℝ) (N : ℕ) : ℝ := by
  classical
  exact ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ∈ A),
    min (Int.fract (θ * (n : ℝ))) (1 - Int.fract (θ * (n : ℝ)))

def wishpool_target_prop : Prop :=
  ∀ A : Set ℕ,
    Tendsto (fun x : ℕ => erdos254Count A (2 * x) - erdos254Count A x) atTop atTop →
    (∀ θ : ℝ, θ ∈ Set.Ioo 0 1 → Tendsto (erdos254PhaseSum A θ) atTop atTop) →
    ∃ N₀ : ℕ, ∀ m : ℕ, N₀ ≤ m →
      ∃ s : Finset ℕ, (↑s : Set ℕ) ⊆ A ∧ ∑ n ∈ s, n = m

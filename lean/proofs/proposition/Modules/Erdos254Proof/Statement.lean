/-
MIT License

Copyright (c) 2026 Will Blair

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

---

NOTICE — third-party files

ErdosProblems/Erdos154.lean is a third-party formalization included as a build
dependency for the 154 sumset proof. It is the Lean formalization of Lindström's
residue-distribution theorem for Sidon sets (formal authors Aristotle and Wouter
van Doorn), hosted via plby/lean-proofs, and is used under its original license
as stated in its file header. Mathlib is licensed under Apache-2.0.
-/

import Mathlib

/-!
Erdős Problem 254: canonical formal statement

This file contains only the definitions and the proposition to be proved.  The
independent verification gate in `check_answer/verify.sh` requires this file to
be byte-for-byte identical to `check_answer/Statement.lean`.
-/

namespace Erdos254

open Filter
open scoped BigOperators

noncomputable section

/-- Distance from a real number to the nearest integer.  Since
`Int.fract x ∈ [0,1)`, the two candidates are the floor and the next integer. -/
def nearestIntegerDistance (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

/-- Number of members of `A` in the integer interval `[1,x]`. -/
def countingFunction (A : Set ℕ) (x : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 x).filter (fun n => n ∈ A)).card

/-- The cardinality difference in the first hypothesis. -/
def dyadicIncrement (A : Set ℕ) (x : ℕ) : ℕ :=
  countingFunction A (2 * x) - countingFunction A x

/-- Partial sums, in the natural order, of the nonnegative series appearing in
Problem 254. -/
def phasePartialSum (A : Set ℕ) (θ : ℝ) (N : ℕ) : ℝ := by
  classical
  exact ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ∈ A),
    nearestIntegerDistance (θ * (n : ℝ))

/-- Every sufficiently large natural number is a sum of distinct members of
`A`; distinctness is encoded by the use of a `Finset`. -/
def IsComplete (A : Set ℕ) : Prop :=
  ∃ N₀ : ℕ, ∀ m : ℕ, N₀ ≤ m →
    ∃ s : Finset ℕ, (↑s : Set ℕ) ⊆ A ∧ ∑ n ∈ s, n = m

/-- Faithful formalization of Erdős Problem 254. -/
def Statement : Prop :=
  ∀ A : Set ℕ,
    Tendsto (dyadicIncrement A) (atTop : Filter ℕ) atTop →
    (∀ θ : ℝ, θ ∈ Set.Ioo 0 1 →
      Tendsto (phasePartialSum A θ) atTop atTop) →
    IsComplete A

end

end Erdos254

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
import Erdos254Proof.PiecewiseAssembly
import Erdos254Proof.CompactCorrectionCover

namespace Erdos254.ConditionalBohrCriterion

open scoped Topology
open Erdos254.PiecewiseAssembly Erdos254.CompactCorrectionCover

noncomputable section

variable {T : Type*} [TopologicalSpace T] [AddCommGroup T]
  [IsTopologicalAddGroup T] [CompactSpace T]

/-- Formal compact-group core of the Bergelson--Simmons completeness
criterion. All use of summands is explicitly disjoint. -/
theorem conditional_piecewise_bohr_completeness
    (B C D : Set ℕ)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D)
    (a : T) (H : AddSubgroup T) (hHclosed : IsClosed (H : Set T))
    (haH : a ∈ H)
    (hcorr : ∀ x ∈ H, ∀ O : Set T, IsOpen O → x ∈ O →
      ∃ q : ℕ, Representable C q ∧ q • a ∈ O)
    (U : Set T) (hUopen : IsOpen U)
    (n₀ : ℕ) (hn₀U : n₀ • a ∈ U)
    (J : Set ℕ) (hJ : IsThick J)
    (hpiece : ∀ n : ℕ, n ∈ J → n • a ∈ U → Representable B n)
    (K : ℕ) (hsyndetic : ∀ n : ℕ, ∃ s : ℕ,
      Representable D s ∧ s ≤ n ∧ n ≤ s + K) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Representable (B ∪ C ∪ D) n := by
  obtain ⟨Q, N₁, hQ, hcover⟩ := finite_correction_cover C a H hHclosed haH
    hcorr U hUopen n₀ hn₀U
  exact piecewise_correction_syndetic_assembly B C D hBC hBD hCD J
    (fun n => n • a ∈ U) hJ hpiece Q hQ N₁ hcover K hsyndetic

end

end Erdos254.ConditionalBohrCriterion

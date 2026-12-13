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
import Erdos254Proof.BohrReturnSyndetic

namespace Erdos254.PiecewiseFiniteEmbedding

open Filter Topology
open scoped BigOperators
open Erdos254.PiecewiseAssembly Erdos254.BohrReturnSyndetic

noncomputable section

/-- A piecewise-Bohr return set finitely contains a smaller pure Bohr return
set. Thickness supplies a long interval, while syndeticity of the smaller
return set lets the common translating shift be chosen inside that interval. -/
theorem pure_bohr_finitely_embeds_piecewise
    {T : Type*} [TopologicalSpace T] [T2Space T] [AddCommGroup T]
    [IsTopologicalAddGroup T] [CompactSpace T]
    (a : T) (U : Set T) (hUopen : IsOpen U) (hzero : (0 : T) ∈ U)
    (J Q : Set ℕ) (hJ : IsThick J)
    (hQ : ∀ n : ℕ, n • a ∈ U → n ∈ J → n ∈ Q) :
    ∃ V : Set T, IsOpen V ∧ (0 : T) ∈ V ∧
      ∀ F : Finset ℕ, (∀ n ∈ F, n • a ∈ V) →
        ∃ r : ℕ, ∀ n ∈ F, n + r ∈ Q := by
  obtain ⟨V, hVopen, hVzero, hVV⟩ :=
    exists_open_nhds_zero_half (hUopen.mem_nhds hzero)
  obtain ⟨K, hK⟩ := compact_rotation_return_syndetic a V hVopen hVzero
  refine ⟨V, hVopen, hVzero, ?_⟩
  intro F hF
  let R : ℕ := ∑ n ∈ F, n
  obtain ⟨t, ht⟩ := hJ (K + R)
  obtain ⟨q, hqK, hqphase⟩ := hK t
  refine ⟨t + q, ?_⟩
  intro n hnF
  apply hQ (n + (t + q))
  · have hnphase := hF n hnF
    have hadd := hVV _ hnphase _ hqphase
    simpa [add_nsmul, add_assoc, add_comm, add_left_comm] using hadd
  · have hnR : n ≤ R := by
      dsimp [R]
      exact Finset.single_le_sum (s := F) (f := fun m : ℕ => m)
        (fun _ _ => Nat.zero_le _) hnF
    have hqn : q + n ≤ K + R := Nat.add_le_add hqK hnR
    have := ht (q + n) hqn
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

end

end Erdos254.PiecewiseFiniteEmbedding

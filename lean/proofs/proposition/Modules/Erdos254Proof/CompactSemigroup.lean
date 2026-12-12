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

namespace Erdos254.CompactSemigroup

/-- A nonempty closed subset of a compact topological additive group which is
closed under addition is the carrier of an additive subgroup. -/
theorem compact_add_subsemigroup_is_addSubgroup
    {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [CompactSpace G] [T2Space G] [IsTopologicalAddGroup G]
    (S : Set G) (hne : S.Nonempty) (hclosed : IsClosed S)
    (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) :
    ∃ H : AddSubgroup G, (H : Set G) = S := by
  obtain ⟨e, heS, he⟩ := exists_idempotent_in_compact_add_subsemigroup
    (fun r => continuous_id.add continuous_const) S hne hclosed.isCompact hadd
  have he0 : e = 0 := by
    apply add_left_cancel (a := e)
    simpa using he
  have hzero : (0 : G) ∈ S := he0 ▸ heS
  let M : AddSubmonoid G :=
    { carrier := S
      zero_mem' := hzero
      add_mem' := fun hx hy => hadd _ hx _ hy }
  have hneg : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    have hxgen : x ∈ AddSubgroup.closure ({x} : Set G) :=
      AddSubgroup.subset_closure (Set.mem_singleton x)
    have hnxgen : -x ∈ AddSubgroup.closure ({x} : Set G) :=
      (AddSubgroup.closure ({x} : Set G)).neg_mem hxgen
    have hnxclGroup : -x ∈ closure (AddSubgroup.closure ({x} : Set G) : Set G) :=
      subset_closure hnxgen
    have hnxclMonoid : -x ∈ closure (AddSubmonoid.closure ({x} : Set G) : Set G) := by
      rw [closure_addSubmonoidClosure_eq_closure_addSubgroupClosure]
      exact hnxclGroup
    have hmono : (AddSubmonoid.closure ({x} : Set G) : Set G) ⊆ S := by
      intro y hy
      exact (AddSubmonoid.closure_le.mpr (by simpa [M] using hx) :
        AddSubmonoid.closure ({x} : Set G) ≤ M) hy
    exact (closure_minimal hmono hclosed) hnxclMonoid
  let H : AddSubgroup G :=
    { carrier := S
      zero_mem' := hzero
      add_mem' := fun hx hy => hadd _ hx _ hy
      neg_mem' := fun hx => hneg _ hx }
  exact ⟨H, rfl⟩

end Erdos254.CompactSemigroup

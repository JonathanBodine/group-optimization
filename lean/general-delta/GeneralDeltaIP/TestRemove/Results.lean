import GeneralDeltaChallenges.RelationTests
import GeneralDeltaIP.TestRemove.Pin
import GeneralDeltaIP.GroupExchange.Update
import GeneralDeltaIP.GroupBlocks.Results

/-! # Removing a minimal unpaired test

A paired side cannot lie strictly inside a literal from its group.
Consequently, a minimal unpaired subset can be cleared by its own
pairs without changing any remaining test.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Block
open scoped Classical

variable {E M I : Type} [Fintype M] {T L : Rel E M} {D Z : Set E} {P : E → Set M}
    {g : M → I} {d : E} {i : I}

private theorem literal_at (valid : Valid L g D Z P) (hd : d ∈ D)
    (sub : P d ⊆ fiber g i) : Literal L g d i (P d) := by
  obtain ⟨j,lit⟩ := valid.2 d hd
  obtain ⟨a,ha⟩ := lit.1.1
  have eq : i = j := (show g a = i from sub ha).symm.trans (lit.1.2.1 ha)
  exact eq.symm ▸ lit

private theorem restore (hd : d ∈ D) (zero : ∀ x ∈ pinned T Z, residual d (P d) x = 0) :
    tests T D Z P = tests T (D \ {d}) Z P ⊓ LinearMap.ker (parity (P d)) := by
  ext z
  constructor
  · rintro ⟨x,hx,test⟩
    exact ⟨⟨x,hx,fun e he ↦ test e he.1⟩,
      LinearMap.mem_ker.mpr ((test d hd).symm.trans (zero x hx))⟩
  rintro ⟨⟨x,hx,test⟩,ker⟩
  refine ⟨x,hx,fun e he ↦ ?_⟩
  by_cases eq : e = d
  · subst e
    exact (zero x hx).trans (LinearMap.mem_ker.mp ker).symm
  exact test e ⟨he,eq⟩

theorem remove_of_zero : ZeroUnpaired → RemoveUnpaired := by
  intro zero E M I _ _ _ T L s r g C D Z P even mx grp all valid smaller bad u hu i properU
  by_contra miss
  let A := {d ∈ D | proper g i (P d) ∧ ¬ ∃ e ∈ D, P e = fiber g i \ P d}
  obtain ⟨d,⟨hd,prop,out⟩,least⟩ := Set.exists_min_image A (fun j ↦ (P j).ncard)
    (Set.toFinite _) ⟨u,hu,properU,miss⟩
  have lit := literal_at valid hd prop.2.1
  have comparable (e) (he : e ∈ D) : P d ⊆ P e ∨ Disjoint (P d) (P e) := by
    obtain ⟨k,hk⟩ := valid.2 e he
    rcases proper.nested even mx grp all lit hk with sub|sub|dis
    · exact .inl sub
    · left
      by_contra strict
      have he' := literal_at valid he (sub.trans prop.2.1)
      have alone : ¬ ∃ v ∈ D, P v = fiber g i \ P e := by
        rintro ⟨v,hv,eq⟩
        have hv' : Literal L g v i (fiber g i \ P e) := by
          have inI : P v ⊆ fiber g i := by rw [eq]; exact Set.sdiff_subset
          exact eq ▸ literal_at valid hv inI
        rcases Literal.in_block even mx grp all he' hv' lit with le|dis
        · exact strict le
        obtain ⟨a,ha⟩ := hk.1.1
        exact (dis (sub ha)).2 ha
      exact (Set.ncard_lt_ncard (show P e ⊂ P d from ⟨sub,strict⟩)).not_ge
        (least e ⟨he,he'.1,alone⟩)
    exact .inr dis
  have little : (D \ {d}).ncard < D.ncard := by
    exact Set.ncard_lt_ncard ⟨Set.sdiff_subset,fun le ↦ (le hd).2 rfl⟩
  have gen := smaller L g grp all (D \ {d}) Z P ⟨valid.1,fun e he ↦ valid.2 e he.1⟩ little
  have vanish := zero T L s r g C D Z P even mx grp all valid smaller bad d hd i prop out
  apply bad
  rw [restore hd vanish]
  refine pinBlock _ _ gen ?_
  intro a ha b hb
  refine ⟨0,Submodule.zero_mem _,fun e he ↦ ?_⟩
  rw [map_zero,eq_comm,parity_pair_zero]
  rcases comparable e he.1 with sub|dis
  · exact iff_of_true (sub ha) (sub hb)
  exact iff_of_false (Set.disjoint_left.mp dis ha) (Set.disjoint_left.mp dis hb)

end GroupOptimization.GeneralDeltaIP.Relations

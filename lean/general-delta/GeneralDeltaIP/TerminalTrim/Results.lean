import GeneralDeltaChallenges.TerminalResult
import GeneralDeltaIP.TerminalGlue.Vertices
import GeneralDeltaIP.TerminalStar.Results
import GeneralDeltaIP.TerminalFour.Results

/-! # Removing unused vertices of a drawing

Every used vertex joins a fixed root by a pair in the image. Otherwise
the set of exceptions would be a nonempty set of free vertices with no
neighbors. Keeping these used vertices and all roots makes the image
the whole even space.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Relations Function
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M V : Type} [Fintype M] [Fintype V] {S : Set K} {Q : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {h : K →ₗ[ZMod 2] Bits (M ⊕ V)}

private theorem rooted_pair (pub : Public Q t) (str : Strong S Q) (d : Sketch S Q t h)
    (a : M) (i : M ⊕ V) (hi : i ∈ covered S h ∪ roots M V) :
    pair i (.inl a) ∈ (whole S Q).map h := by
  let B := (whole S Q).map h
  have term (j) (hj : j ∈ roots M V) : pair j (.inl a) ∈ B := by
    obtain ⟨b,rfl⟩ := hj
    have mem : pair b a ∈ Q.map t := by
      rw [pub.full]
      exact LinearMap.mem_ker.mpr (parity_pair_zero.mpr (by simp))
    obtain ⟨x,hx,eq⟩ := mem
    refine ⟨x,Submodule.mem_sup_left hx,?_⟩
    rw [d.acts _ hx,eq,Gluing.include_eq,collapse_pair]
  let U := {j ∈ covered S h | pair j (.inl a) ∉ B}
  have sub : U ⊆ free S h := fun j hj ↦ ⟨hj.1,fun root ↦ hj.2 (term j root)⟩
  have empty : gate S h U = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro j ⟨⟨x,⟨hx,k,hk,hit⟩,mem⟩,off⟩
    have jk : j ≠ k := by rintro rfl; exact off hk
    have good : pair j (.inl a) ∈ B := by_contra fun bad ↦ off ⟨⟨x,hx,mem⟩,bad⟩
    obtain ⟨l,eq⟩ := Star.end_at (d.edges x hx) mem
    rw [eq] at hit
    have kl : k = l := (mem_pair.mp hit).elim And.left (fun e ↦ (jk e.1.symm).elim)
    have edge : pair k j ∈ B :=
      ⟨x,Submodule.mem_sup_right (Submodule.subset_span hx),by rw [kl,eq]⟩
    exact hk.2 ((pair_chain k j (.inl a)) ▸ B.add_mem edge good)
  by_contra bad
  have low := neighbors S Q t h d str U sub ⟨i,hi.resolve_right (fun root ↦ bad (term i root)),bad⟩
  simp [empty] at low

theorem trimDrawing : TrimDrawing := by
  intro K _ _ _ M V _ _ S Q t h pub str d
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 4) pub.large)
  let T := {v : V | Sum.inr v ∈ covered S h}
  let g : M ⊕ V → M ⊕ T := Sum.elim Sum.inl
    (fun v ↦ if hv : v ∈ T then .inr ⟨v,hv⟩ else .inl a)
  let j : M ⊕ T → M ⊕ V := Sum.map id Subtype.val
  have left (i) : g (j i) = i := by
    rcases i with i|i
    · rfl
    simp [j,g,i.property]
  have right (i) (hi : i ∈ covered S h ∪ roots M V) : j (g i) = i := by
    rcases i with i|v
    · rfl
    have hv : v ∈ T := hi.resolve_right (by rintro ⟨i,eq⟩; cases eq)
    simp [j,g,hv]
  let k := (collapse g).comp h
  have back (x) (hx : x ∈ whole S Q) : collapse j (k x) = h x := by
    rw [show k x = collapse g (h x) from rfl,← send_comp]
    exact send_same fun i hi ↦ right i (support_whole d hx hi)
  have sk : Sketch S Q t k := by
    refine ⟨?_,?_,fun x hx ↦ (d.edges x hx).rename g⟩
    · intro x hx y hy eq
      apply d.inj hx hy
      rw [← back x hx,← back y hy,eq]
    intro x hx
    rw [show k x = collapse g (h x) from rfl,d.acts _ hx,Gluing.include_eq,
      Gluing.include_eq,← send_comp]
    rfl
  refine ⟨T,inferInstance,k,sk,le_antisymm ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact sk.parity pub hx
  have link (i : M ⊕ T) : pair i (.inl a) ∈ (whole S Q).map k := by
    have used : j i ∈ covered S h ∪ roots M V := by
      rcases i with i|i
      · exact .inr ⟨i,rfl⟩
      exact .inl i.property
    obtain ⟨x,hx,eq⟩ := rooted_pair pub str d a _ used
    refine ⟨x,hx,?_⟩
    rw [show k x = collapse g (h x) from rfl,eq,collapse_pair,left]
    rfl
  have : Nonempty (M ⊕ T) := ⟨.inl a⟩
  apply even_le_of_pairs
  intro i l
  rw [← pair_chain i (.inl a) l,show pair (.inl a) l = pair l (.inl a) from add_comm ..]
  exact Submodule.add_mem _ (link i) (link l)

end GroupOptimization.GeneralDeltaIP.Terminal

import GeneralDeltaIP.TerminalAssign.Send

/-! # Preservation of a parity board under deletion and identification -/

namespace GroupOptimization.GeneralDeltaIP.Terminal.ParityBoard

open Relations Function
open scoped Classical

variable {V : Type} [Fintype V] {U T J : Set V} {N : V → Set V} {u v : V}
    {z : Bits V} {g : V → V}

theorem neighbor (b : Board U T J N z) (hu : u ∈ U) : ∃ v ∈ N u, u ≠ v := by
  have low := b.slack {u} (Set.singleton_subset_iff.mpr hu) (Set.singleton_nonempty _)
  rw [Set.ncard_singleton,show hood N {u} = N u by ext; simp [hood]] at low
  by_contra! all
  have sub : N u ⊆ {u} := fun v hv ↦ (all v hv).symm
  have high := Set.ncard_le_ncard sub
  rw [Set.ncard_singleton] at high
  omega

omit [Fintype V] in
theorem cut_sub (N : V → Set V) (u v x : V) : CutArc N u v x ⊆ N x := by
  unfold CutArc
  split
  · exact Set.sdiff_subset
  exact Set.Subset.rfl

theorem fewer (hv : v ∈ N u) :
    (∑ x, (CutArc N u v x).ncard) < ∑ x, (N x).ncard := by
  apply Finset.sum_lt_sum (fun x _ ↦ Set.ncard_le_ncard (cut_sub N u v x))
  refine ⟨u,Finset.mem_univ _,Set.ncard_lt_ncard ⟨cut_sub N u v u,?_⟩⟩
  intro sub
  have bad := sub hv
  simp [CutArc] at bad

omit [Fintype V] in
theorem cut (b : Board U T J N z) (ne : u ≠ v) (sl : Slack U (CutArc N u v)) :
    Board U T J (CutArc N u v) z := by
  refine ⟨b.apart,b.marks,b.bits,fun x hx ↦ (cut_sub N u v x).trans (b.targets x hx),?_,sl⟩
  intro x hx nj
  have loop := b.loops x hx nj
  by_cases eq : x = u
  · subst x
    simp [CutArc,loop,ne]
  simpa [CutArc,eq] using loop

theorem restore (p : Placed U T J (CutArc N u v) z g) : Placed U T J N z g := by
  have sub : Bonds U (CutArc N u v) g ≤ Bonds U N g := by
    apply Submodule.span_mono
    rintro x ⟨a,ha,c,hc,eq,hx⟩
    exact ⟨a,ha,c,cut_sub N u v a hc,eq,hx⟩
  exact ⟨p.fixes,p.sends,fun x hx ↦ sub (p.paths x hx),p.odd⟩

theorem fuse (b : Board U T J N z) (hu : u ∈ U) (nj : u ∉ J) (hv : v ∈ N u)
    (ne : u ≠ v) (sl : Slack (U \ {u}) (Fuse N u v)) :
    Board (U \ {u}) T J (Fuse N u v) (collapse (shift u v) z) := by
  have tv := b.targets u hu hv
  have stays (x) (hx : x ∈ U ∪ T) (nx : x ≠ u) : x ∈ (U \ {u}) ∪ T :=
    hx.imp_left fun mem ↦ ⟨mem,nx⟩
  have moves (x) (hx : x ∈ U ∪ T) : shift u v x ∈ (U \ {u}) ∪ T := by
    unfold shift
    split
    · exact stays _ tv.1 ne.symm
    exact stays _ hx (by assumption)
  refine ⟨b.apart.mono_left Set.sdiff_subset,?_,?_,?_,?_,sl⟩
  · intro j hj
    have ju : j ≠ u := by rintro rfl; exact nj hj
    have vj : v ≠ j := by rintro rfl; exact tv.2 hj
    rw [mem_support,send_fixes (by simp [shift,ju]) (by
      intro i _ eq
      by_cases e : i = u
      · simp [shift,e,vj] at eq
      simpa [shift,e] using eq)]
    exact b.marks hj
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := send_support _ _ hy
    exact moves x (b.bits hx)
  · rintro x hx _ ⟨y,hy,rfl⟩
    have ty : y ∈ (U ∪ T) \ J := by
      split at hy
      · exact hy.elim (fun h ↦ b.targets x hx.1 h) (fun h ↦ b.targets u hu h)
      exact b.targets x hx.1 hy
    refine ⟨moves y ty.1,?_⟩
    unfold shift
    split
    · exact tv.2
    exact ty.2
  intro x hx no
  have loop := b.loops x hx.1 no
  refine ⟨x,?_,by simp [shift,show x ≠ u from hx.2]⟩
  split
  · exact .inl loop
  exact loop

end GroupOptimization.GeneralDeltaIP.Terminal.ParityBoard

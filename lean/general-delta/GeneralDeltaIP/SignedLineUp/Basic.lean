import GeneralDeltaChallenges.SignedAlternative
import GeneralDeltaIP.SignedColor.Results
import GeneralDeltaIP.SignedEars.Basic

/-! # Simultaneous switches along a connected set -/

namespace GroupOptimization.GeneralDeltaIP.Signed.LineUp

variable {V R : Type} {G : Net V} {H : R → Net V} {D C : Set V} {x y : V}

/-- Keep exactly those edges on which every network offers the switched zero bit. -/
def common (G : Net V) (H : R → Net V) (p : R → V → ZMod 2) : Net V where
  adj x y b := G.adj x y b ∧ ∀ β, (H β).adj x y (p β x + p β y)
  ne := fun _ _ _ h ↦ G.ne h.1
  symm := by
    intro x y b h
    exact ⟨G.symm h.1,fun β ↦ by rw [add_comm]; exact (H β).symm (h.2 β)⟩

theorem transport {p q : R → V → ZMod 2} (h : Connected (common G H p) D)
    (agree : ∀ β, Set.EqOn (q β) (p β) D) : Connected (common G H q) D := by
  intro u hu v hv
  obtain ⟨b,S,sub,path⟩ := h u hu v hv
  refine ⟨b,S,sub,path.transfer ?_⟩
  intro x hx y hy a edge
  exact ⟨edge.1,fun β ↦ by rw [agree β (sub hx), agree β (sub hy)]; exact edge.2 β⟩

/-- At a new vertex, the switches can be prescribed independently for each network. -/
theorem extend (par : ∀ β, Parallel G (H β)) {p : R → V → ZMod 2}
    (conn : Connected (common G H p) D) (hx : x ∈ D) (hy : y ∉ D)
    {b : ZMod 2} (edge : G.adj x y b) :
    ∃ q, Connected (common G H q) (insert y D) := by
  classical
  choose a ha using fun β ↦ (par β x y).mp ⟨b,edge⟩
  let q (β : R) := Function.update (p β) y (p β x + a β)
  have agree (β : R) : Set.EqOn (q β) (p β) D :=
    fun {v} hv ↦ Function.update_of_ne (fun eq : v = y ↦ hy (eq ▸ hv)) _ _
  have adj : (common G H q).adj x y b := by
    refine ⟨edge,fun β ↦ ?_⟩
    rw [agree β hx, show q β y = p β x + a β from Function.update_self ..,
      ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    exact ha β
  have old := transport conn agree
  have toY (v : V) (hv : v ∈ insert y D) : Joined (common G H q) (insert y D) v y := by
    rcases hv with rfl | mem
    · exact Joined.refl (Set.mem_insert _ _)
    exact ((old v mem x hx).mono (Set.subset_insert _ _)).extend adj (Set.mem_insert _ _)
  exact ⟨q,fun u hu v hv ↦ (toY u hu).trans (toY v hv).symm⟩

theorem frontier (p : Joined G C x y) (hx : x ∈ D) (hy : y ∉ D) :
    ∃ u ∈ D, ∃ v ∈ C, v ∉ D ∧ ∃ b, G.adj u v b := by
  have reach := p.reaches
  clear p
  induction reach with
  | refl => exact False.elim (hy hx)
  | @tail u v _ edge ih =>
    by_cases hu : u ∈ D
    · exact ⟨u,hu,v,edge.2,hy,edge.1⟩
    exact ih hu

theorem branch [Fintype V] (par : ∀ β, Parallel G (H β))
    (active : C.Nonempty) (conn : Connected G C) :
    ∃ p, Connected (common G H p) C := by
  let family : Set (Set V) := {D | D ⊆ C ∧ D.Nonempty ∧ ∃ p, Connected (common G H p) D}
  have some : family.Nonempty := by
    obtain ⟨x,hx⟩ := active
    refine ⟨{x},Set.singleton_subset_iff.mpr hx,Set.singleton_nonempty x,0,?_⟩
    rintro u (rfl : u = x) v (rfl : v = u)
    exact Joined.refl (Set.mem_singleton _)
  obtain ⟨D,⟨sub,nonempty,p,h⟩,maximal⟩ :=
    Set.exists_max_image family Set.ncard family.toFinite some
  suffices C ⊆ D by rw [Set.Subset.antisymm this sub]; exact ⟨p,h⟩
  intro y hy
  by_contra out
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨u,hu,v,hv,new,_,edge⟩ := frontier (conn x (sub hx) y hy) hx out
  have grow := extend par h hu new edge
  have le := maximal (insert v D) ⟨Set.insert_subset hv sub,Set.insert_nonempty ..,grow⟩
  exact (Set.ncard_lt_ncard (Set.ssubset_insert new) (Set.toFinite _)).not_ge le

end GroupOptimization.GeneralDeltaIP.Signed.LineUp

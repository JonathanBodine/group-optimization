import GeneralDeltaChallenges.TerminalPaths
import GeneralDeltaIP.TerminalNeighbors.Results
import GeneralDeltaIP.TerminalStar.Results

/-! # Closed neighborhoods and disjoint paths to prescribed terminals -/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Relations Function
open scoped Classical

namespace Connections

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {V : Type} {S : Set K} {f : K →ₗ[ZMod 2] Bits V}

/-- The external part of the closed neighborhood is exactly the gate. -/
theorem gate_eq (S : Set K) (f : K →ₗ[ZMod 2] Bits V) (X : Set V) :
    gate S f X = hood (moves S f ∅) X \ X := by
  ext v
  constructor
  · rintro ⟨⟨x,⟨hx,u,hu,hit⟩,hv⟩,off⟩
    have ne : v ≠ u := by rintro rfl; exact off hu
    exact ⟨⟨u,hu,.inr ⟨⟨x,⟨hx,u,rfl,hit⟩,hv⟩,ne⟩,Set.notMem_empty _⟩,off⟩
  rintro ⟨⟨u,hu,hit,_⟩,off⟩
  rcases hit with rfl | ⟨⟨x,⟨hx,w,hw,mem⟩,hv⟩,_⟩
  · exact (off hu).elim
  change w = u at hw
  subst w
  exact ⟨⟨x,⟨hx,u,hu,mem⟩,hv⟩,off⟩

/-- Every nontrivial adjacent pair inside a fiber comes from an internal column. -/
theorem lift_bonds [Fintype V] (edges : ∀ x ∈ S, Simple (f x)) (U : Set V) (g : V → V) :
    Bonds U (moves S f ∅) g ≤ (lin (internal S f g)).map f := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,_,v,⟨hit,_⟩,same,rfl⟩
  rcases hit with rfl|⟨⟨x,⟨hx,w,wu,hw⟩,hv⟩,ne⟩
  · rw [self_pair]
    exact Submodule.zero_mem _
  change w = u at wu
  subst w
  obtain ⟨a,eq⟩ := Star.end_at (edges x hx) hv
  rw [eq] at hw
  have ua : u = a := (mem_pair.mp hw).elim And.left (fun e ↦ (ne e.1.symm).elim)
  subst a
  exact ⟨x,Submodule.subset_span ⟨hx,by rw [eq,collapse_pair,same,self_pair]⟩,eq⟩

theorem paths_of_link (link : LinkOrSeparate) : PathsOrBlock := by
  intro K _ _ _ V _ S f D T edges sub
  let U := covered S f \ T
  let N := moves S f ∅
  have incl : covered S f ∪ T ⊆ U ∪ T := by
    intro v hv
    by_cases root : v ∈ T
    · exact .inr root
    exact .inl ⟨hv.resolve_right root,root⟩
  have self : ∀ u ∈ U, u ∈ N u := fun _ _ ↦ ⟨.inl rfl,Set.notMem_empty _⟩
  have target : ∀ u ∈ U, N u ⊆ U ∪ T := by
    rintro u hu v ⟨hit,_⟩
    rcases hit with rfl|⟨⟨x,hx,hv⟩,_⟩
    · exact .inl hu
    exact incl (.inl ⟨x,hx.1,hv⟩)
  rcases link U N T D Set.disjoint_sdiff_left (sub.trans incl) self target with
    ⟨X,xs,ne,low⟩ | ⟨g,fixes,sends,inj,paths⟩
  · left
    refine ⟨X,xs,ne,?_⟩
    have eq : X ∪ (hood N X \ X) = X ∪ hood N X := by
      ext v
      rw [Set.mem_union,Set.mem_sdiff,Set.mem_union]
      tauto
    rw [gate_eq,eq]
    exact low
  exact .inr ⟨g,⟨fixes,sends,fun x hx ↦ lift_bonds edges U g (paths x hx)⟩,inj⟩

theorem preserve [Fintype V] {g : V → V} {z : Bits V} (inj : Set.InjOn g (support z)) :
    wt z ≤ wt (collapse g z) := by
  have hit (u : support z) : g u ∈ support (collapse g z) := by
    change collapse g z (g u) ≠ 0
    rw [collapse_apply,Finset.sum_eq_single_of_mem u.val (Set.mem_toFinset.mpr rfl)]
    · exact u.property
    exact fun v hv ne ↦ by_contra fun nz ↦ ne (inj nz u.property (Set.mem_toFinset.mp hv))
  rw [wt,wt,← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective (fun u : support z ↦
    (⟨g u,hit u⟩ : support (collapse g z))) fun u v eq ↦
      Subtype.ext (inj u.property v.property (congrArg Subtype.val eq))

theorem four_of_paths (paths : PathsOrBlock) : FourPaths := by
  intro K _ _ _ M V _ _ S Q t h sk x hx size
  rcases paths S h (support (h x)) (roots M V) sk.edges (support_whole sk hx) with
    blocked|⟨g,send,inj⟩
  · exact .inl blocked
  exact .inr ⟨g,send,(show 3 ≤ wt (h x) by omega).trans (preserve inj)⟩

end Connections

end GroupOptimization.GeneralDeltaIP.Terminal

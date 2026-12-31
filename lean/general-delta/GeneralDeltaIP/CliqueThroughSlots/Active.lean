import GeneralDeltaIP.CliqueThroughSlots.Basic

/-! # Fully retained cells and cells with just two retained contacts -/

namespace GroupOptimization.GeneralDeltaIP.Clique.ThroughSlots

open Relations Function

variable {E M : Type} [Fintype E] [Fintype M] {k l : ℕ} {A W U : Space E}
    {Q : Set E} {tag : E → E} {f : Bits E →ₗ[ZMod 2] Bits M}
    {g : Bits E →ₗ[ZMod 2] Bits (Fin k)} {O R : Set M} {i : E}
    {r v : M} {β : Fin k} {w : Bits M}

/-- All gains in a fully retained cell vanish, so any release of the
original cell works. Its witnesses survive the outside equations. -/
theorem full [Nonempty E] (disp : SplitDisplay U Q l tag A W f g)
    (clear : Cleared A tag f g R) (dis : Disjoint R O)
    (sub : boundary A tag f i ⊆ R) (hr : r ∈ boundary A tag f i)
    (allow : ∀ u ∈ boundary A tag f i, ThroughBit A tag f g R O β i u (w u)) :
    Solution (privateSpace (fold A f O) tag i) (tag ⁻¹' {i}) f g (boundary A tag f i) r w β := by
  have hit : (boundary A tag f i).Nonempty := ⟨r,hr⟩
  have zero := clear.whole i hit sub
  have bits (u) (hu : u ∈ boundary A tag f i) : w u = 0 := by
    rcases allow u hu with h|⟨_,_,_,_,_,x,elem,_,one⟩
    · exact h
    rw [zero x (old elem.1)] at one
    exact (zero_ne_one one).elim
  obtain ⟨comp,small,even⟩ := disp.local_data i (boundary_fiber hit)
  obtain ⟨_,form,pairs⟩ := contactPairs A _ comp f even small
  have lift : LiftsBit (privateSpace A tag i) f g β 0 := by
    rintro _ ⟨x,hx,rfl⟩ nz
    obtain ⟨a,ha,b,hb,ne,eq⟩ := form _ hx nz
    obtain ⟨y,elem,fy⟩ := pairs a ha b hb ne
    exact ⟨y,elem,fy.trans eq.symm,congrFun (zero _ elem.1) β⟩
  obtain ⟨_,rel,_⟩ := WireTriple.local_release disp i r (fun _ ↦ hr) β 0 lift
  obtain ⟨J,slot,ok⟩ := rel 0
  refine ⟨fun _ ↦ 0,J,slot,⟨ok.inside,fun _ ↦ hit,
    fun x hx ↦ ok.indep x (old hx),?_⟩,?_⟩
  · intro v hv ne
    obtain ⟨inside,off,x,hx,supp,one,eq,_⟩ := ok.link v hv ne
    exact ⟨inside,off,x,keep hx eq dis (sub hr) (sub hv),supp,one,eq,zero _ hx⟩
  intro v hv _
  simp [bits r hr,bits v hv]

/-- With only two retained contacts, a nonzero choice must be witnessed
by their pair. For zero, use a cleared elementary word of the old cell. -/
theorem two (disp : SplitDisplay U Q l tag A W f g) (clear : Cleared A tag f g R)
    (dis : Disjoint R O) (hr : r ∈ boundary A tag f i ∩ R)
    (hv : v ∈ boundary A tag f i ∩ R) (ne : r ≠ v)
    (small : boundary A tag f i ∩ R ⊆ {r,v})
    (allow : ∀ u ∈ boundary A tag f i ∩ R, ThroughBit A tag f g R O β i u (w u)) :
    Solution (privateSpace (fold A f O) tag i) (tag ⁻¹' {i}) f g
      (boundary A tag f i ∩ R) r w β := by
  have only (u) (hu : u ∈ boundary A tag f i ∩ R) (nr : u ≠ r) : u = v :=
    (small hu).resolve_left nr
  by_cases z : w r + w v = 0
  · obtain ⟨comp,size,even⟩ := disp.local_data i (boundary_fiber ⟨r,hr.1⟩)
    obtain ⟨x,elem,eq⟩ := (contactPairs A _ comp f even size).2.2 r hr.1 v hv.1 ne
    have lift : Pair.Elementary (privateSpace (fold A f O) tag i) x :=
      ⟨keep elem.1 eq dis hr.2 hv.2,elem.2.1,fun y hy ↦ elem.2.2 y (old hy)⟩
    exact single lift eq hv only (by rw [clear.through i _ hr.2 _ hv.2 ne x elem eq,z]; rfl)
  have witness : ∃ u ∈ R, ∃ j ∈ R, u ≠ j ∧ ∃ x,
      Pair.Elementary (privateSpace (fold A f O) tag i) x ∧ f x = pair u j ∧ g x β = 1 := by
    rcases allow r hr with zr|h
    · rcases allow v hv with zv|h
      · exact (z (by rw [zr,zv,zero_add])).elim
      exact h
    exact h
  obtain ⟨u,hu,j,hj,nj,x,elem,eq,bit⟩ := witness
  obtain ⟨cu,cj⟩ := ends elem.1 eq nj
  have same : pair u j = pair r v := by
    have su : u = r ∨ u = v := small ⟨cu,hu⟩
    have sj : j = r ∨ j = v := small ⟨cj,hj⟩
    rcases su with rfl|rfl <;> rcases sj with rfl|rfl
    · exact (nj rfl).elim
    · rfl
    · rw [pair,pair,add_comm]
    · exact (nj rfl).elim
  exact single elem (eq.trans same) hv only
    (bit.trans ((by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ z).symm)

end GroupOptimization.GeneralDeltaIP.Clique.ThroughSlots

import GeneralDeltaIP.AstraDisk.Facing

/-! # Each incidence determines a unique outgoing radius -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Function
open scoped Classical

variable {E : Type} {a b : E → Plane} {J : E → Set Plane} {W : Set Plane}
    {x y z d w : Plane} {A B C D : Set Plane} {r t : ℝ} {U V : Set Sphere}
    {L R : E → Set Plane}

lemma directions.inter (h : d ∈ directions A x) (k : d ∈ directions B x) :
    d ∈ directions (A ∩ B) x := by
  obtain ⟨u,r,hr,s⟩ := h
  obtain ⟨_,t,ht,q⟩ := k
  have pos := lt_min hr ht
  refine ⟨u,_,pos,?_⟩
  intro y hy
  obtain ⟨le,m⟩ := (Schoenflies.mem_radial_iff u pos).mp hy
  exact ⟨s ((Schoenflies.mem_radial_iff u hr).mpr ⟨le.trans (min_le_left ..),m⟩),
    q ((Schoenflies.mem_radial_iff u ht).mpr ⟨le.trans (min_le_right ..),m⟩)⟩

abbrev AtVertex (J : E → Set Plane) (x : Plane) := {e // x ∈ J e}

lemma Drawing.eq_of_direction (g : Drawing a b J W) {e f : E} (h : d ∈ directions (J e) x)
    (k : d ∈ directions (J f) x) : e = f := by
  by_contra ne
  have m : d ∈ directions W x := Schoenflies.localDirs_mono (g.meet e f ne) (directions.inter h k)
  rw [PolySet.pointDirs W g.finite] at m
  exact m

lemma Drawing.one (g : Drawing a b J W) {e : E} (hx : x ∈ W) (m : x ∈ J e) :
    ∃ d, directions (J e) x = {d} := by
  rcases (g.vertices e).le ⟨hx,m⟩ with eq|eq
  · rw [eq]
    exact Arm.one (g.edge e).2 (g.edge e).1
  rw [mem_singleton_iff.mp eq]
  exact Arm.one (g.edge e).2.reverse (g.edge e).1

lemma Drawing.rotation [Finite E] (g : Drawing a b J W) (hx : x ∈ W) :
    ∃ f : AtVertex J x ≃ ↥(directions (drawn J W) x), ∀ e, (f e).val ∈ directions (J e.val) x := by
  choose v hv using fun e : AtVertex J x ↦ g.one hx e.property
  have contained : ∀ e : AtVertex J x, v e ∈ directions (J e.val) x := by
    intro e; rw [hv]; exact rfl
  let f : AtVertex J x → ↥(directions (drawn J W) x) := fun e ↦ ⟨v e,by
    rw [g.dirs]; exact mem_iUnion.mpr ⟨_,contained e⟩⟩
  have inj : Injective f := by
    intro e i eq
    have ei : v e = v i := congrArg Subtype.val eq
    exact Subtype.ext (g.eq_of_direction (contained e) (ei.symm ▸ contained i))
  have sur : Surjective f := by
    rintro ⟨d,hd⟩
    rw [g.dirs] at hd
    obtain ⟨e,m⟩ := mem_iUnion.mp hd
    let i : AtVertex J x := ⟨e,Schoenflies.mem_of_mem_localDirs m⟩
    have eq : d = v i := (hv i).le m
    exact ⟨i,Subtype.ext eq.symm⟩
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩,contained⟩

lemma Drawing.short (g : Drawing a b J W) (_hx : x ∈ W) {e : E}
    (h : d ∈ directions (J e) x) (hr : 0 < r) :
    ∃ t, 0 < t ∧ t < r ∧ x + t • d ∈ J e \ W := by
  obtain ⟨u,hu⟩ := PolySet.localRadius (g.edge e).1 x
  obtain ⟨v,hv⟩ := PolySet.localRadius (PolySet.finite g.finite) x
  obtain ⟨t,ht,le⟩ := exists_between (lt_min hr (lt_min hu.1 hv.1))
  obtain ⟨tr,tu,tv⟩ := (show t < r ∧ t < u ∧ t < v by simpa [lt_min_iff] using le)
  obtain ⟨mem,ne⟩ := rayPoint h hu ht tu.le
  refine ⟨t,ht,tr,mem,?_⟩
  intro bad
  have dis := (radialPoint h.1 ht x).le.trans tv.le
  have hit := (hv.2 _ dis).mp bad
  simp [ne,PolySet.pointDirs W g.finite] at hit

end GroupOptimization.GeneralDeltaIP.Astra.Disk

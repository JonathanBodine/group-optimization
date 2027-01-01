import GeneralDeltaChallenges.AstraWalksPairings

/-! # Deleting and restoring a paired edge -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Pairings
open GeneralDeltaIP.Flow Wick Equality Matrix Finset
open scoped Classical

variable {K E U : Type} [Field K] {l r : E → U} {x y z : U}
  {A : Finset U} {S T : Finset E} {e f : E} {L X Y : List U}

@[simp] theorem mem_nodes : x ∈ nodes l r e ↔ x = l e ∨ x = r e := by simp [nodes]

theorem Perfect.has (p : Perfect l r A S) (m : e ∈ S) (u : x ∈ nodes l r e) : x ∈ A :=
  p.1 ▸ mem_biUnion.mpr ⟨e,m,u⟩

theorem Perfect.cover (p : Perfect l r A S) (m : x ∈ A) : ∃ e ∈ S, x ∈ nodes l r e :=
  mem_biUnion.mp (p.1.symm ▸ m)

theorem Perfect.unique (p : Perfect l r A S) (m : e ∈ S) (n : f ∈ S)
    (u : x ∈ nodes l r e) (v : x ∈ nodes l r f) : e = f :=
  Classical.byContradiction fun z ↦ disjoint_left.mp (p.2 _ m _ n z) u v

theorem Perfect.join (p : Perfect l r A S) (d : Disjoint (nodes l r e) A) :
    Perfect l r (nodes l r e ∪ A) (insert e S) := by
  refine ⟨by rw [biUnion_insert,p.1],?_⟩
  have dis (f) (m : f ∈ S) := d.mono_right (show nodes l r f ⊆ A from fun _ ↦ p.has m)
  intro f h g k n
  rcases mem_insert.mp h with rfl|hm <;> rcases mem_insert.mp k with rfl|km
  · exact (n rfl).elim
  · exact dis g km
  · exact (dis f hm).symm
  exact p.2 f hm g km n

theorem Perfect.remove (p : Perfect l r A S) (m : e ∈ S) :
    Perfect l r (A \ nodes l r e) (S.erase e) := by
  refine ⟨?_,fun f n g k ↦ p.2 f (mem_of_mem_erase n) g (mem_of_mem_erase k)⟩
  ext x
  rw [mem_biUnion,mem_sdiff]
  constructor
  · rintro ⟨f,n,u⟩
    obtain ⟨a,b⟩ := mem_erase.mp n
    exact ⟨p.has b u,fun v ↦ a (p.unique b m u v)⟩
  rintro ⟨u,v⟩
  obtain ⟨f,n,z⟩ := p.cover u
  exact ⟨f,mem_erase.mpr ⟨fun a ↦ v (a ▸ z),n⟩,z⟩

theorem paired (ne : l e ≠ r e) (u : x ∈ nodes l r e) :
    ∃ y, x ≠ y ∧ nodes l r e = {x,y} := by
  rcases mem_nodes.mp u with rfl|rfl
  · exact ⟨_,ne,rfl⟩
  exact ⟨_,ne.symm,pair_comm ..⟩

variable [Fintype E]

@[simp] theorem in_pm : S ∈ matchings l r A ↔ Perfect l r A S := by simp [matchings]

theorem none : matchings l r ∅ = {∅} := by
  ext S
  rw [in_pm,mem_singleton]
  constructor
  · intro p
    exact eq_empty_iff_forall_notMem.mpr fun e h ↦
      notMem_empty _ (p.has h (show l e ∈ nodes l r e by simp))
  rintro rfl
  simp [Perfect]

def withPair (l r : E → U) (x y : U) (A : Finset U) :=
  (univ.filter fun e ↦ nodes l r e = {x,y}).biUnion fun e ↦
    (matchings l r A).image (Insert.insert e)

theorem in_pair (hx : x ∉ A) (hy : y ∉ A) :
    S ∈ withPair l r x y A ↔ Perfect l r (insert x (insert y A)) S ∧
      ∃ e ∈ S, nodes l r e = {x,y} := by
  constructor
  · intro m
    obtain ⟨e,a,b⟩ := mem_biUnion.mp m
    obtain ⟨T,t,rfl⟩ := mem_image.mp b
    have eq := (mem_filter.mp a).2
    refine ⟨?_,e,mem_insert_self ..,eq⟩
    have h := (in_pm.mp t).join (e := e) (by simp [eq,hx,hy])
    simpa [eq] using h
  rintro ⟨h,e,m,a⟩
  have g : insert x (insert y A) \ nodes l r e = A := by
    rw [a]; ext; simp; grind
  have z := h.remove m
  rw [g] at z
  exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,a⟩,mem_image.mpr
    ⟨_,in_pm.mpr z,insert_erase m⟩⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Pairings

import GeneralDeltaIP.AstraRegular.GExchange

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen

open scoped Classical

variable {Γ V : Type} [AddCommGroup Γ] {G : Net Γ V} {w : Cost Γ V}
  {D A : Set V} {p : V → Γ} {k : ℕ} {a b c : V × Γ}

/-- The incompatible pairs form parallel classes among exposed states.
Changing the label of one endpoint of an edge therefore forbids every
pair at that edge, whenever that endpoint has two possible labels. -/
def Flexible (G : Net Γ V) (D A : Set V) (p : V → Γ) (k : ℕ) :=
  ∀ x ∈ D, x ∉ A → ∀ g : Γ, ∃ h : Γ, h ≠ g ∧ Exposed G D A p k (x,h)

theorem Joint.ne (h : Joint G D A p k a b) : a.1 ≠ b.1 := by
  obtain ⟨P,t,u,ht,ft,hu,fu,dis⟩ := h
  rw [← ht.tip, ← hu.tip]
  exact fun e ↦ Set.disjoint_left.mp dis t.trip.right (e.symm ▸ u.trip.right)

variable [Finite V] (max : MaximalPack G D A p k) (flex : Flexible G D A p k)

include max flex in
theorem Joint.terminal (h : Joint G D A p k a b) {d} (adj : G.adj a.1 b.1 d)
    (dom : b.1 ∈ D) : b.1 ∈ A := by
  by_contra out
  obtain ⟨g,ne,exp⟩ := flex _ dom out (a.2+d)
  rcases h.exchange max exp with l|r
  · exact ne (l.edge max adj).symm
  exact r.ne rfl

def trivialTrack (G : Net Γ V) (x : V) : Track G 0 := ⟨x,x,0,{x},0,.nil _⟩

variable (P : Pack G 0 D A p k)

omit [Finite V] in
theorem trivialLoose {x : V} (hx : x ∈ A) (hd : x ∈ D) :
    Loose D A p (x,p x) (trivialTrack G x) :=
  ⟨Set.singleton_subset_iff.mpr hd,hx,fun _ _ h ↦ h,rfl,add_zero _⟩

omit [Finite V] in
theorem Pack.joint {x y : V} (ne : x ≠ y)
    (hx : x ∈ A) (dx : x ∈ D \ (P.used ∩ A))
    (hy : y ∈ A) (dy : y ∈ D \ (P.used ∩ A)) : Joint G D A p k (x,p x) (y,p y) := by
  have free (z) (h : z ∈ A) (d : z ∈ D \ (P.used ∩ A)) : P.Free (trivialTrack G z).S :=
    (P.free_iff _).mpr (Set.disjoint_singleton_left.mpr (fun e ↦ d.2 ⟨e,h⟩))
  exact ⟨P,_,_,trivialLoose hx dx.1,free _ hx dx,trivialLoose hy dy.1,free _ hy dy,
    Set.disjoint_singleton_left.mpr ne⟩

include max flex in
theorem Pack.returning {z x y d S n} (path : Trip G w x y d S n) (hy : y ∈ A)
    (sub : S ⊆ D \ (P.used ∩ A)) (out : z ∉ S)
    (hz : z ∈ A) (dz : z ∈ D \ (P.used ∩ A))
    (incompatible : ∀ g : Γ, ¬ Joint G D A p k (z,p z) (x,g)) : False := by
  induction path with
  | nil x =>
    exact incompatible _ (P.joint (fun e ↦ out e) hz dz hy (sub (Set.mem_singleton x)))
  | @step x u y a d S n adj away tail ih =>
    have dx := sub (Set.mem_insert x S)
    have no : x ∉ A := fun hx ↦ incompatible _ (P.joint (fun e ↦ out (.inl e)) hz dz hx dx)
    apply ih hy ((Set.subset_insert x S).trans sub) (fun h ↦ out (.inr h))
    intro g joint
    obtain ⟨b,_,exp⟩ := flex x dx.1 no 0
    rcases joint.exchange max exp with l|r
    · exact incompatible b l
    exact no (r.symm.terminal max flex (G.symm adj) dx.1)

include max flex in
theorem Pack.block {x y d S n} (path : Trip G w x y d S n) (hx : x ∈ A) (hy : y ∈ A)
    (sub : S ⊆ D \ (P.used ∩ A)) : p x + d = p y := by
  induction path with
  | nil => exact add_zero _
  | @step x u y a d S n adj away tail ih =>
    have dx := sub (Set.mem_insert x S)
    have ds := (Set.subset_insert x S).trans sub
    have du := ds tail.left
    have hu : u ∈ A := by
      by_contra out
      exact P.returning max flex tail hy ds away hx dx (fun _ h ↦ out (h.terminal max flex adj du.1))
    have eq : p x + a = p u := (P.joint (G.ne adj) hx dx hu du).edge max adj
    rw [← add_assoc,eq,ih hu hy ds]

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen

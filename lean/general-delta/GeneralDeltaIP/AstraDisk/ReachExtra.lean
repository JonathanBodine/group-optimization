import GeneralDeltaIP.AstraDisk.ReachTile

/-! # One-step extensions of the interior or exterior grid -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function
open scoped Classical

variable {E V : Type} {a b' : E → V} {H : Set E} {t : E → Set V} {C X Y : Set V}
    {p : V → Sphere} {J : V → V → Set Sphere} {m : ℕ} {B : Squares m → Set V}
    {R T : Set (Squares m)} {U W Q : Set Sphere} {s d : Tile m} {i j : Squares m}
    {x y z : V}

lemma linkedSet.add (r : linkedSet R) (k : j ∈ R) (e : linked i j) : linkedSet (insert i R) := by
  intro P f u a w v c
  have l := r P (fun _ n _ n' ↦ f _ (.inr n) _ (.inr n'))
  have pj : P j := by
    rcases a with eq|m
    · subst u
      exact f i (.inl rfl) j (.inr k) e w
    exact l u m w j k
  rcases c with eq|m
  · subst v
    exact f j (.inr k) i (.inl rfl) e.symm pj
  exact l j k pj v m

lemma BranchGrid.cross (b : BranchGrid H t B) (g : NodePicture H t p J) :
    modelTrace H t p J B R ∩ modelTrace H t p J B T ⊆ modelTrace H t p J B (R ∩ T) :=
  g.inter.trans (nodeTrace.mono (b.inter R T))

lemma modelTrace.one (i : Squares m) :
    modelTrace H t p J B {i} = nodeTrace H t p J (B i) := by
  simp [modelTrace,branches]

lemma BranchGrid.piece (b : BranchGrid H t B) (g : NodePicture H t p J)
    (q : SquareLoop H t p J B s Q) (off : Disjoint s.border R) :
    Q ∩ modelTrace H t p J B (insert i R) ⊆ Q ∩ nodeTrace H t p J (B i) := by
  rw [← modelTrace.one]
  intro w h
  have sub : s.border ∩ insert i R ⊆ ({i} : Set (Squares m)) := by
    rintro u ⟨n,m⟩
    exact m.resolve_right (Set.disjoint_left.mp off n)
  exact ⟨h.1,modelTrace.mono sub (b.cross g ⟨q.cover h.1,h.2⟩)⟩

lemma SquareLoop.covers (g : NodePicture H t p J)
    (q : SquareLoop H t p J B s Q) {F : Set (Squares m)} (r : F ⊆ R ∪ T)
    (steps : ∀ i ∈ F, ∀ j ∈ F, linked i j →
      (i ∈ R ∧ j ∈ R) ∨ (i ∈ T ∧ j ∈ T)) :
    Q ∩ modelTrace H t p J B F ⊆ modelTrace H t p J B R ∪ modelTrace H t p J B T := by
  intro w h
  have node (x) (hx : x ∈ nodes H t) (eq : p x = w) :
      w ∈ modelTrace H t p J B R ∪ modelTrace H t p J B T := by
    subst w
    obtain ⟨u,n,l⟩ := branches.mem.mp (g.atNode hx h.2)
    rcases r n with k|k
    · exact .inl (nodeTrace.node (branches.inc k l) hx)
    exact .inr (nodeTrace.node (branches.inc k l) hx)
  rcases nodeTrace.mem.mp h.2 with ⟨x,v,e⟩|⟨x,v,y,k,e,l⟩
  · exact node x v.2 e
  by_cases d : w ∈ ({p x,p y} : Set Sphere)
  · rcases d with z|z
    · exact node x e.left z.symm
    exact node y e.right (mem_singleton_iff.mp z).symm
  obtain ⟨i,hi,u⟩ := branches.mem.mp v
  obtain ⟨j,hj,v⟩ := branches.mem.mp k
  have both : (i ∈ R ∧ j ∈ R) ∨ (i ∈ T ∧ j ∈ T) := by
    rcases (q.edges x y e ⟨w,h.1,l,d⟩).2 i j u v with eq|a
    · subst j
      exact (r hi).imp (fun m ↦ ⟨m,m⟩) (fun m ↦ ⟨m,m⟩)
    exact steps _ hi _ hj a
  rcases both with t|t
  · exact .inl (nodeTrace.edge e (branches.inc t.1 u) (branches.inc t.2 v) l)
  exact .inr (nodeTrace.edge e (branches.inc t.1 u) (branches.inc t.2 v) l)

end GroupOptimization.GeneralDeltaIP.Astra.Disk

import GeneralDeltaIP.AstraRegular.GEars

/-! Group-labelled version of the signed path construction. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen

namespace EarExtension

variable {Γ V : Type} [AddCommGroup Γ] {G : Net Γ V} {T B S L R : Set V} {x y u v : V} {a b c : Γ}

/-- The conclusion of anchoring for one ordered pair. -/
def Paired (G : Net Γ V) (T D : Set V) (x y : V) : Prop :=
  ∃ (u v : V) (a b : Γ) (L R : Set V),
    u ∈ T ∧ v ∈ T ∧ Path G x u a L ∧ Path G y v b R ∧ L ⊆ D ∧ R ⊆ D ∧ Disjoint L R

theorem Paired.symm (h : Paired G T B x y) : Paired G T B y x := by
  obtain ⟨u,v,a,b,L,R,hu,hv,p,q,l,r,d⟩ := h
  exact ⟨v,u,b,a,R,L,hv,hu,q,p,r,l,d.symm⟩

/-- Each incoming path meets the old set only at its last vertex.
Disjoint paths there can therefore be used unchanged. -/
theorem via (anchor : Anchored G T B) (hu : u ∈ B) (hv : v ∈ B)
    (p : Path G x u a L) (q : Path G y v b R)
    (l : L ⊆ B ∪ S) (r : R ⊆ B ∪ S) (d : Disjoint L R)
    (left : L ∩ B ⊆ {u}) (right : R ∩ B ⊆ {v}) :
    Paired G T (B ∪ S) x y := by
  have ne : u ≠ v := fun eq ↦ Set.disjoint_left.mp d (eq ▸ p.right) q.right
  obtain ⟨s,t,i,j,A,C,hs,ht,f,g,aa,cc,ac⟩ := anchor u hu v hv ne
  have la : L ∩ A ⊆ {u} := fun _ h ↦ left ⟨h.1, aa h.2⟩
  have rc : R ∩ C ⊆ {v} := fun _ h ↦ right ⟨h.1, cc h.2⟩
  refine ⟨s,t,_,_,_,_,hs,ht,p.merge f la,q.merge g rc,Set.union_subset l
    (aa.trans Set.subset_union_left),Set.union_subset r (cc.trans Set.subset_union_left),?_⟩
  rw [Set.disjoint_left] at ac d ⊢
  rintro i (il | ia) (ir | ic)
  · exact d il ir
  · have eq : i = u := left ⟨il, cc ic⟩
    exact ac f.left (eq ▸ ic)
  · have eq : i = v := right ⟨ir, aa ia⟩
    exact ac (eq ▸ ia) g.left
  · exact ac ia ic

/-- Two disjoint subpaths of the ear ending at opposite old vertices. -/
theorem along (anchor : Anchored G T B) (ear : Ear G B u v c S)
    (p : Path G x u a L) (q : Path G y v b R)
    (l : L ⊆ S) (r : R ⊆ S) (d : Disjoint L R) : Paired G T (B ∪ S) x y := by
  obtain ⟨_,hu,hv,_,ends⟩ := ear
  apply via anchor hu hv p q (l.trans Set.subset_union_right)
    (r.trans Set.subset_union_right) d
  · intro i hi
    rcases ends ⟨l hi.1,hi.2⟩ with eq | eq
    · exact eq
    · have e : i = v := eq
      exact False.elim (Set.disjoint_left.mp d (e ▸ hi.1) q.right)
  · intro i hi
    rcases ends ⟨r hi.1,hi.2⟩ with eq | eq
    · exact False.elim (Set.disjoint_left.mp d p.right (eq ▸ hi.1))
    · exact eq

variable {Γ V : Type} [AddCommGroup Γ] {G : Net Γ V} {T B S : Set V} {x y u v : V} {b : Γ}

/-- Cutting first at one vertex locates the other on one of the two pieces.
Cut that piece again and discard the intervening segment. -/
theorem both (anchor : Anchored G T B) (ear : Ear G B u v b S)
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) : Paired G T (B ∪ S) x y := by
  obtain ⟨_,_,L,R,p,q,un,inter,_⟩ := ear.1.split hx
  rw [← un] at hy
  rcases hy with hy | hy
  · obtain ⟨_,_,A,C,f,g,ac,meet,_⟩ := p.split hy
    apply Paired.symm
    apply along anchor ear f.reverse q
    · rw [← un, ← ac]
      exact Set.subset_union_left.trans Set.subset_union_left
    · rw [← un]
      exact Set.subset_union_right
    rw [Set.disjoint_left]
    intro i ia ir
    have ix : i = x := inter.subset ⟨ac.subset (.inl ia),ir⟩
    exact ne (meet.subset ⟨ix ▸ ia,g.right⟩)
  · obtain ⟨_,_,A,C,f,g,ac,meet,_⟩ := q.split hy
    apply along anchor ear p.reverse g
    · rw [← un]
      exact Set.subset_union_left
    · rw [← un, ← ac]
      exact Set.subset_union_right.trans Set.subset_union_right
    rw [Set.disjoint_left]
    intro i il ic
    have ix : i = x := inter.subset ⟨il,ac.subset (.inr ic)⟩
    exact ne (meet.subset ⟨f.left,ix ▸ ic⟩)

/-- The new vertex can go to the first end, as the other vertex is off the ear. -/
theorem single (anchor : Anchored G T B) (ear : Ear G B u v b S)
    (hx : x ∈ S) (new : x ∉ B) (hy : y ∈ B) (off : y ∉ S) :
    Paired G T (B ∪ S) x y := by
  obtain ⟨p,hu,hv,_,ends⟩ := ear
  obtain ⟨_,_,L,R,f,g,un,inter,_⟩ := p.split hx
  have ls : L ⊆ S := Set.subset_union_left.trans un.subset
  apply via anchor hu hy f.reverse (Path.nil y) (ls.trans Set.subset_union_right)
    (Set.singleton_subset_iff.mpr (.inl hy))
  · exact Set.disjoint_singleton_right.mpr (fun h ↦ off (ls h))
  · intro i hi
    rcases ends ⟨ls hi.1,hi.2⟩ with eq | eq
    · exact eq
    · have iv : i = v := eq
      have vx : v = x := inter.subset ⟨iv ▸ hi.1,g.right⟩
      exact False.elim (new (vx ▸ hv))
  · exact Set.inter_subset_left

end EarExtension

open EarExtension in
theorem earExtension : EarExtension := by
  intro Γ V _ G T B anchor u v b S ear x hx y hy ne
  by_cases oldx : x ∈ B
  · by_cases oldy : y ∈ B
    · obtain ⟨s,t,i,j,A,C,hs,ht,f,g,l,r,d⟩ := anchor x oldx y oldy ne
      exact ⟨s,t,i,j,A,C,hs,ht,f,g,l.trans Set.subset_union_left,
        r.trans Set.subset_union_left,d⟩
    have ys := hy.resolve_left oldy
    by_cases xs : x ∈ S
    · exact both anchor ear xs ys ne
    · exact (single anchor ear ys oldy oldx xs).symm
  have xs := hx.resolve_left oldx
  by_cases ys : y ∈ S
  · exact both anchor ear xs ys ne
  · exact single anchor ear xs oldx (hy.resolve_right ys) ys

open Finset Function
open scoped Classical

variable {Γ V I : Type} [AddCommGroup Γ] {G H : Net Γ V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : Γ} {w : Cost Γ V} {d e k n : ℕ}

def Net.fixed (G : Net Γ V) (p : V → Γ) : Net Γ V where
  adj u v b := G.adj u v b ∧ b = p v - p u
  symm := fun _ _ _ h ↦ ⟨G.symm h.1,by rw [h.2,neg_sub]⟩
  ne := fun _ _ _ h ↦ G.ne h.1

def ColorPath : Prop :=
  ∀ {Γ V : Type} [AddCommGroup Γ] (G : Net Γ V) (p : V → Γ) (B : Set V) (x y : V) b S,
    Path G x y b S → S ∩ B ⊆ {x,y} → b = p y - p x →
    ∃ q : V → Γ, Set.EqOn q p B ∧ q x = p x ∧ q y = p y ∧ Path (G.fixed q) x y b S

def Balanced (G : Net Γ V) (B : Set V) (p : V → Γ) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, ∀ b, G.adj x y b → b = p y - p x

def Colored (G : Net Γ V) (T B : Set V) (p : V → Γ) :=
  T ⊆ B ∧ (∀ t ∈ T, p t = 0) ∧ Anchored (G.fixed p) T B

def EarColor : Prop :=
  ∀ {Γ V : Type} [AddCommGroup Γ] (G : Net Γ V) (D T B : Set V) (p : V → Γ),
    (∀ S ⊆ D, ¬ Odd G T S) → B ⊆ D → Colored G T B p →
    ∀ x y b S, Ear G B x y b S → S ⊆ D → b = p y - p x

def BalancedPart : Prop :=
  ∀ {Γ V : Type} [AddCommGroup Γ] [Fintype V] (G : Net Γ V) (D T : Set V), T ⊆ D →
    (∀ S ⊆ D, ¬ Odd G T S) →
      ∃ B ⊆ D, ∃ p, Colored G T B p ∧ Closed G D B ∧ Balanced G B p

variable {Γ V : Type} [AddCommGroup Γ] {G H : Net Γ V} {x y : V} {b : Γ} {S : Set V}
  {p : V → Γ} {w : Cost Γ V} {d : ℕ}

theorem Trip.transfer (h : Trip G w x y b S d)
    (edges : ∀ u ∈ S, ∀ v ∈ S, ∀ c, G.adj u v c → H.adj u v c) :
    Trip H w x y b S d := by
  induction h with
  | nil => exact .nil _
  | step adj away tail ih =>
    exact .step (edges _ (Set.mem_insert _ _) _ (Set.mem_insert_of_mem _ tail.left) _ adj)
      away (ih fun u hu v hv ↦ edges u (Set.mem_insert_of_mem _ hu) v (Set.mem_insert_of_mem _ hv))

theorem Path.transfer (h : Path G x y b S)
    (edges : ∀ u ∈ S, ∀ v ∈ S, ∀ c, G.adj u v c → H.adj u v c) :
    Path H x y b S := Trip.transfer h edges

theorem Path.sub (h : Path G x y b S) (sub : G.Sub H) : Path H x y b S :=
  h.transfer (fun _ _ _ _ _ e ↦ sub e)

theorem Trip.fixed (h : Trip (G.fixed p) w x y b S d) : b = p y - p x := by
  induction h with
  | nil => exact (sub_self _).symm
  | step adj _ _ ih =>
    rw [adj.2,ih]; abel

theorem Path.fixed (h : Path (G.fixed p) x y b S) : b = p y - p x :=
  Trip.fixed h

/-- Work back from the final vertex, assigning the new first vertex at each step.
Simplicity ensures that the assignment preserves every edge of the tail. -/
private theorem color_tail (h : Trip G w x y b S d) (p : V → Γ) :
    ∃ q : V → Γ, (∀ v ∉ S, q v = p v) ∧ q y = p y ∧ Path (G.fixed q) x y b S := by
  classical
  induction h with
  | nil => exact ⟨p,fun _ _ ↦ rfl,rfl,.nil _⟩
  | @step x u y a b S d adj away tail ih =>
    obtain ⟨q,out,last,path⟩ := ih
    let r := Function.update q x (q u - a)
    have same (v : V) (hv : v ∈ S) : r v = q v :=
      Function.update_of_ne (fun e : v = x ↦ away (e ▸ hv)) _ _
    refine ⟨r,?_,(same y tail.right).trans last,Path.step (y := u) (b := a) ?_ away ?_⟩
    · intro v hv
      exact (Function.update_of_ne (fun e : v = x ↦ hv (.inl e)) _ _).trans
        (out v (fun h ↦ hv (.inr h)))
    · refine ⟨adj,?_⟩
      rw [same u tail.left,show r x = q u - a from Function.update_self ..,
        sub_sub_cancel]
    · apply path.transfer
      intro v hv z hz c edge
      exact ⟨edge.1,by rw [same v hv,same z hz,edge.2]⟩

theorem colorPath : ColorPath := by
  intro Γ V _ G p B x y b S h meet label
  obtain ⟨q,out,last,path⟩ := color_tail h p
  have first : q x = p x := by
    have eq := path.fixed.symm.trans label
    rw [last] at eq
    exact sub_right_inj.mp eq
  refine ⟨q,?_,first,last,path⟩
  intro v hv
  by_cases inside : v ∈ S
  · rcases meet ⟨inside,hv⟩ with e|e
    · exact e.symm ▸ first
    · exact (show v = y from e).symm ▸ last
  exact out v inside

open Finset Function
open scoped Classical

variable {Γ V I : Type} [AddCommGroup Γ] {G H : Net Γ V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : Γ} {w : Cost Γ V} {d e k n : ℕ}

theorem Net.fixed_le (G : Net Γ V) (p : V → Γ) : (G.fixed p).Sub G := fun _ _ _ h ↦ h.1

theorem earColor : EarColor := by
  intro Γ V _ G D T B p quiet sub colored x y b S ear inside
  obtain ⟨_,zero,fan⟩ := colored
  obtain ⟨path,hx,hy,diff,outer⟩ := ear
  obtain ⟨u,v,a,c,L,R,hu,hv,left,right,lb,rb,dis⟩ := fan x hx y hy diff
  have first : L ∩ S ⊆ {x} := by
    rintro i ⟨h,s⟩
    rcases outer ⟨s,lb h⟩ with m|m
    · exact m
    exact False.elim (Set.disjoint_left.mp dis h
      ((show i = y from m).symm ▸ right.left))
  have last : (L ∪ S) ∩ R ⊆ {y} := by
    rintro i ⟨h|s,r⟩
    · exact False.elim (Set.disjoint_left.mp dis h r)
    rcases outer ⟨s,rb r⟩ with m|m
    · subst i
      exact False.elim (Set.disjoint_left.mp dis left.left r)
    exact m
  have all := (((left.sub (G.fixed_le p)).reverse.merge path first).merge
    (right.sub (G.fixed_le p)) last)
  have sum : -a+b+c = 0 := by
    by_contra h
    exact quiet _ (Set.union_subset (Set.union_subset (lb.trans sub) inside) (rb.trans sub))
      ⟨u,hu,v,hv,_,h,all⟩
  rw [left.fixed,right.fixed,zero u hu,zero v hv] at sum
  calc
    b = (- (0 - p x) + b + (0 - p y)) + (p y - p x) := by abel
    _ = _ := by rw [sum,zero_add]

theorem Anchored.congr {p q : V → Γ} (h : Anchored (G.fixed p) T B)
    (same : Set.EqOn q p B) : Anchored (G.fixed q) T B := by
  intro x hx y hy ne
  obtain ⟨u,v,a,b,L,R,hu,hv,pl,pr,lb,rb,dis⟩ := h x hx y hy ne
  have incl (x) (hx : x ∈ B) (y) (hy : y ∈ B) (c) (edge : (G.fixed p).adj x y c) :
      (G.fixed q).adj x y c := ⟨edge.1,by rw [same hx,same hy,edge.2]⟩
  exact ⟨u,v,a,b,L,R,hu,hv,pl.transfer (fun i h j t ↦ incl i (lb h) j (lb t)),
    pr.transfer (fun i h j t ↦ incl i (rb h) j (rb t)),lb,rb,dis⟩

theorem colored_start (G : Net Γ V) (T : Set V) : Colored G T T 0 := by
  refine ⟨Set.Subset.rfl,fun _ _ ↦ rfl,?_⟩
  intro x hx y hy ne
  exact ⟨x,y,0,0,{x},{y},hx,hy,Path.nil _,Path.nil _,Set.singleton_subset_iff.mpr hx,
    Set.singleton_subset_iff.mpr hy,Set.disjoint_singleton.mpr ne⟩

open Finset Function
open scoped Classical

theorem balancedPart : BalancedPart := by
  intro Γ V _ _ G D T td quiet
  let good := {B : Set V | B ⊆ D ∧ ∃ p, Colored G T B p}
  have init : T ∈ good := ⟨td,0,colored_start G T⟩
  obtain ⟨B,⟨bd,p,col⟩,big⟩ := Set.exists_max_image good Set.ncard good.toFinite ⟨T,init⟩
  have read := earColor G D T B p quiet bd col
  refine ⟨B,bd,p,col,(earCriterion _ _ _).mpr ?_,?_⟩
  · intro x y b S h sd
    obtain ⟨q,agree,_,_,path⟩ := colorPath G p B x y b S h.1 h.2.2.2.2 (read x y b S h sd)
    have ext : B ∪ S ∈ good := by
      refine ⟨Set.union_subset bd sd,q,col.1.trans Set.subset_union_left,
        fun t ht ↦ (agree (col.1 ht)).trans (col.2.1 t ht),?_⟩
      exact earExtension _ _ _ (col.2.2.congr agree) x y b S ⟨path,h.2⟩
    exact Set.union_subset_iff.mp
      (Set.eq_of_subset_of_ncard_le Set.subset_union_left (big _ ext)).ge |>.2
  intro x hx y hy b edge
  exact read x y b {x,y} ⟨Path.edge edge,hx,hy,G.ne edge,Set.inter_subset_left⟩
    (Set.insert_subset (bd hx) (Set.singleton_subset_iff.mpr (bd hy)))

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen

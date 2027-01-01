import GeneralDeltaIP.AstraRegular.GBalanced

/-! Group-labelled version of the signed path construction. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen

open Finset Function
open scoped Classical

variable {Γ V I : Type} [AddCommGroup Γ] {G H : Net Γ V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : Γ} {w : Cost Γ V} {d e k n : ℕ}

structure Model (G : Net Γ V) (B : I → Set V) : Prop where
  active : ∀ i, (B i).Nonempty
  apart : Pairwise (fun i j ↦ Disjoint (B i) (B j))
  tree : ∀ i, Connected G.clean (B i)
  link : ∀ i j, i ≠ j → Joins G (B i) (B j) 0

/-- Every marked vertex has two disjoint ways out through its own
branch to any two other branches. -/
structure Rooted (G : Net Γ V) (B : I → Set V) (r : I → V) : Prop extends Model G B where
  root : ∀ i, r i ∈ B i
  cross : ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
    ∃ x y S, Path G x y 0 S ∧ S ⊆ B i ∧ r i ∈ S ∧
      (∃ z ∈ B j, G.adj z x 0) ∧ (∃ z ∈ B l, G.adj y z 0)

def TwinBranches : Prop :=
  ∀ {Γ V I : Type} [AddCommGroup Γ] (G : Net Γ V) (B : I × Bool → Set V), Model G B →
    ∃ r, Rooted G (fun i ↦ B (i,false) ∪ B (i,true)) r

def ClearBranches : Prop :=
  ∀ {Γ V I : Type} [AddCommGroup Γ] [Fintype V] [Fintype I] (G : Net Γ V) (B : I → Set V) (r : I → V) (k : ℕ),
    Model G B → (∀ i, r i ∈ B i) →
    (∃ S : Fin k → Set V, (∀ i, Odd G (Set.range r) (S i)) ∧
      Pairwise (fun i j ↦ Disjoint (S i) (S j))) →
    ∃ (S : Fin k → Set V) (F : Set I),
      (∀ i, Odd G (Set.range r) (S i)) ∧ Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      Fintype.card I ≤ F.ncard + 2*k ∧ ∀ i, ∀ j ∈ F, Disjoint (S i) (B j)

variable {Γ V : Type} [AddCommGroup Γ] {G : Net Γ V} {x y : V} {b : Γ} {A B S : Set V}
  {w : Cost Γ V} {d : ℕ}

theorem Trip.clean_gain (h : Trip G.clean w x y b S d) : b = 0 := by
  induction h with
  | nil => rfl
  | step adj _ _ ih => rw [adj.2,ih,add_zero]

theorem Path.clean_gain (h : Path G.clean x y b S) : b = 0 := Trip.clean_gain h

theorem Connected.join (a : Connected G A) (b : Connected G B) {c : Γ}
    (h : Joins G A B c) : Connected G (A ∪ B) := by
  obtain ⟨u,hu,v,hv,edge⟩ := h
  have step : Joined G (A ∪ B) u v := Joined.single edge (.inl hu) (.inr hv)
  have fromU (z) (hz : z ∈ A ∪ B) : Joined G (A ∪ B) u z := by
    rcases hz with left | right
    · exact (a u hu z left).mono Set.subset_union_left
    exact step.trans ((b v hv z right).mono Set.subset_union_right)
  exact fun x hx y hy ↦ (fromU x hx).symm.trans (fromU y hy)

/-- The two halves are disjoint, so paths in the halves concatenate
across the specified clean edge without repeating vertices. -/
private theorem across {u v : V} (dis : Disjoint A B)
    (left : Joined G.clean A x u) (right : Joined G.clean B v y) (edge : G.adj u v 0) :
    ∃ S, Path G x y 0 S ∧ S ⊆ A ∪ B ∧ u ∈ S := by
  obtain ⟨a,L,subL,p⟩ := left
  obtain ⟨b,R,subR,q⟩ := right
  have away : u ∉ R := fun h ↦ Set.disjoint_left.mp dis (subL p.right) (subR h)
  have tail := Path.step (show G.clean.adj u v 0 from ⟨edge,rfl⟩) away q
  have full := p.merge tail (by
    rintro z ⟨hz,hz'⟩
    rcases hz' with eq | mem
    · exact eq
    exact (Set.disjoint_left.mp dis (subL hz) (subR mem)).elim)
  rw [full.clean_gain] at full
  refine ⟨_,full.sub (fun _ _ _ e ↦ e.1),?_,.inl p.right⟩
  exact Set.union_subset (subL.trans Set.subset_union_left)
    (Set.insert_subset_iff.mpr ⟨.inl (subL p.right),subR.trans Set.subset_union_right⟩)

theorem twinBranches : TwinBranches := by
  intro Γ V I _ G B h
  have twin (i : I) : Joins G (B (i,false)) (B (i,true)) 0 := h.link _ _ (by simp)
  unfold Joins at twin
  choose r hr s hs edge using twin
  refine ⟨r,⟨⟨fun i ↦ ⟨r i,.inl (hr i)⟩,?_,?_,?_⟩,fun i ↦ .inl (hr i),?_⟩⟩
  · intro i j ne
    have dis (a b : Bool) : Disjoint (B (i,a)) (B (j,b)) :=
      h.apart (fun eq ↦ ne (congrArg Prod.fst eq))
    exact Disjoint.sup_left (Disjoint.sup_right (dis _ _) (dis _ _))
      (Disjoint.sup_right (dis _ _) (dis _ _))
  · intro i
    exact (h.tree _).join (h.tree _) (c := 0) ⟨_,hr i,_,hs i,edge i,rfl⟩
  · intro i j ne
    obtain ⟨x,hx,y,hy,adj⟩ := h.link (i,false) (j,false) (by simp [ne])
    exact ⟨x,.inl hx,y,.inl hy,adj⟩
  · intro i j l ij _ _
    obtain ⟨z,hz,x,hx,first⟩ := h.link (j,false) (i,false) (by simp [Ne.symm ij])
    obtain ⟨y,hy,t,ht,last⟩ := h.link (i,true) (l,false) (by simp)
    obtain ⟨S,path,sub,root⟩ := across (h.apart (by simp))
      (h.tree _ _ hx _ (hr i)) (h.tree _ _ (hs i) _ hy) (edge i)
    exact ⟨x,y,S,path,sub,root,⟨z,.inl hz,first⟩,⟨t,.inl ht,last⟩⟩

namespace ClearBranches

open scoped Classical

variable {Γ V I : Type} [AddCommGroup Γ] {G : Net Γ V} {B : I → Set V}
  {x y : V} {S T : Set V} {b : Γ} {d : ℕ}

def toll (B : I → Set V) : Cost Γ V :=
  fun x y _ ↦ if ∃ i, x ∈ B i ∧ y ∈ B i then 0 else 1

theorem symmetric (B : I → Set V) (x y : V) (b : Γ) : toll B x y b = toll B y x (-b) := by
  simp only [toll, and_comm]

/-- A trip of zero cost cannot leave the branch where it starts. -/
theorem stays (model : Model G B) {i : I} (p : Trip G (toll B) x y b S d)
    (zero : d = 0) (start : x ∈ B i) : y ∈ B i := by
  induction p with
  | nil => exact start
  | @step x u y a b S d _ _ _ ih =>
    obtain ⟨edge,rest⟩ := Nat.add_eq_zero_iff.mp zero
    have same : ∃ j, x ∈ B j ∧ u ∈ B j := by
      by_contra bad
      simp [toll, bad] at edge
    obtain ⟨j,hx,hu⟩ := same
    have eq : j = i := by
      by_contra ne
      exact Set.disjoint_left.mp (model.apart ne) hx start
    exact ih rest (eq ▸ hu)

theorem positive (model : Model G B) {i j : I} (ne : i ≠ j)
    (p : Trip G (toll B) x y b S d) (hx : x ∈ B i) (hy : y ∈ B j) : 0 < d :=
  Nat.pos_of_ne_zero fun h ↦ Set.disjoint_left.mp (model.apart ne) (stays model p h hx) hy

/-- Follow a clean path in a branch only until its first contact with the target. -/
theorem first {i : I} {w : Cost Γ V} (p : Trip G.clean w x y b S d)
    (sub : S ⊆ B i) (hit : y ∈ T) :
    ∃ z ∈ T, ∃ A ⊆ S, Trip G (toll B) x z 0 A 0 ∧ A ∩ T ⊆ {z} := by
  induction p with
  | nil x => exact ⟨x,hit,{x},Set.Subset.rfl,.nil _,Set.inter_subset_left⟩
  | @step x u y a b S d adj away tail ih =>
    have hx : x ∈ B i := sub (Set.mem_insert _ _)
    by_cases h : x ∈ T
    · exact ⟨x,h,{x},Set.singleton_subset_iff.mpr (Set.mem_insert _ _),.nil _,Set.inter_subset_left⟩
    have sb : S ⊆ B i := Set.Subset.trans (Set.subset_insert _ _) sub
    have free : toll B x u (0 : Γ) = 0 := by
      simp [toll, show ∃ j, x ∈ B j ∧ u ∈ B j from ⟨i,hx,sb tail.left⟩]
    obtain ⟨z,hz,A,sa,path,meet⟩ := ih sb hit
    have ax : x ∉ A := fun h ↦ away (sa h)
    refine ⟨z,hz,insert x A,Set.insert_subset_insert sa,?_,?_⟩
    · simpa only [adj.2,free,zero_add] using Trip.step adj.1 ax path
    · rintro v ⟨eq | hv,ht⟩
      · exact False.elim (h (eq ▸ ht))
      · exact meet ⟨hv,ht⟩



variable {Γ V I : Type} [AddCommGroup Γ]

/-- A member of a packing with endpoint indices and cost recorded. -/
structure Member (G : Net Γ V) (B : I → Set V) (r : I → V) where
  a : I
  b : I
  vertices : Set V
  cost : ℕ
  gain : Γ
  ne : gain ≠ 0
  path : Trip G (toll B) (r a) (r b) gain vertices cost

variable {G : Net Γ V} {B : I → Set V} {r : I → V} {k : ℕ}

def Separate (P : Fin k → Member G B r) :=
  Pairwise (fun i j ↦ Disjoint (P i).vertices (P j).vertices)

theorem Separate.update {P : Fin k → Member G B r} (h : Separate P)
    (i : Fin k) (m : Member G B r)
    (clear : ∀ j, i ≠ j → Disjoint m.vertices (P j).vertices) :
    Separate (Function.update P i m) := by
  intro u v ne
  by_cases ui : u = i
  · subst u
    rw [Function.update_self, Function.update_of_ne ne.symm]
    exact clear v ne
  by_cases vi : v = i
  · subst v
    rw [Function.update_self, Function.update_of_ne ui]
    exact (clear u (Ne.symm ui)).symm
  rw [Function.update_of_ne ui, Function.update_of_ne vi]
  exact h ne

/-- Both pieces of a trip meeting an unused branch cost at least one.
Joining the odd piece to a free path from that branch reduces the cost. -/
theorem shorten (model : Model G B) (root : ∀ j, r j ∈ B j)
    (m : Member G B r) {j : I} (na : m.a ≠ j) (nb : m.b ≠ j)
    {z : V} {A : Set V} (hit : z ∈ m.vertices) (hz : z ∈ B j)
    (path : Trip G (toll B) (r j) z 0 A 0) (meet : A ∩ m.vertices ⊆ {z}) :
    ∃ n : Member G B r, n.cost < m.cost ∧ n.vertices ⊆ A ∪ m.vertices := by
  obtain ⟨a,b,L,R,l,t,f,g,un,_,parity,total⟩ := m.path.split hit
  have posL := positive model na f (root _) hz
  have posR := positive model nb.symm g hz (root _)
  have ls : L ⊆ m.vertices := Set.subset_union_left.trans un.subset
  have rs : R ⊆ m.vertices := Set.subset_union_right.trans un.subset
  by_cases ha : a ≠ 0
  · have p := path.merge (f.reverse (symmetric B)) (fun _ h ↦ meet ⟨h.1,ls h.2⟩)
    rw [zero_add,zero_add] at p
    exact ⟨⟨j,m.a,_,_,_,neg_ne_zero.mpr ha,p⟩,show l < m.cost by omega,Set.union_subset_union_right _ ls⟩
  · have hb : b ≠ 0 := by
      intro e
      exact m.ne (by rw [← parity,not_not.mp ha,e,zero_add])
    have p := path.merge g (fun _ h ↦ meet ⟨h.1,rs h.2⟩)
    rw [zero_add,zero_add] at p
    exact ⟨⟨j,m.b,_,_,_,hb,p⟩,show t < m.cost by omega,Set.union_subset_union_right _ rs⟩

theorem improve (model : Model G B) (root : ∀ j, r j ∈ B j)
    {P : Fin k → Member G B r} (h : Separate P) {j : I}
    (na : ∀ i, (P i).a ≠ j) (nb : ∀ i, (P i).b ≠ j)
    {x : V} (hx : x ∈ B j) (used : x ∈ ⋃ i, (P i).vertices) :
    ∃ Q : Fin k → Member G B r, Separate Q ∧ (∑ i, (Q i).cost) < ∑ i, (P i).cost := by
  obtain ⟨_,_,sub,p⟩ := model.tree j _ (root _) _ hx
  obtain ⟨z,hz,A,sa,path,meet⟩ := first p sub used
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
  obtain ⟨n,cheap,inside⟩ := shorten model root (P i) (na i) (nb i) hi
    (sub (sa path.right)) path (fun _ h ↦ meet ⟨h.1,Set.mem_iUnion.mpr ⟨i,h.2⟩⟩)
  refine ⟨Function.update P i n, h.update i n ?_, ?_⟩
  · intro u ne
    have sep := Set.disjoint_left.mp (h ne)
    refine Set.disjoint_left.mpr ?_
    intro v hv hu
    rcases inside hv with mem | mem
    · have eq : v = z := meet ⟨mem,Set.mem_iUnion.mpr ⟨u,hu⟩⟩
      exact sep hi (eq ▸ hu)
    · exact sep mem hu
  · refine Finset.sum_lt_sum ?_ ⟨i,Finset.mem_univ _,by simpa using cheap⟩
    intro u _
    by_cases eq : u = i
    · subst u
      simpa using cheap.le
    rw [Function.update_of_ne eq]

end ClearBranches
open ClearBranches

/-- Minimize the total cost of moves between branches. Any contact with an
unused branch would allow one member of the packing to be shortened. -/
theorem clearBranches : ClearBranches := by
  classical
  intro Γ V I _ _ _ G B r k model root pack
  let feasible (n : ℕ) := ∃ P : Fin k → Member G B r, Separate P ∧ (∑ i, (P i).cost) = n
  have someCost : ∃ n, feasible n := by
    obtain ⟨S,odd,sep⟩ := pack
    have each (i : Fin k) : ∃ m : Member G B r, m.vertices = S i := by
      obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,_,ne,p⟩ := odd i
      obtain ⟨_,q⟩ := p.cost (toll B)
      exact ⟨⟨a,b,_,_,_,ne,q⟩,rfl⟩
    choose P eq using each
    refine ⟨_,P,?_,rfl⟩
    intro i j ne
    rw [eq i,eq j]
    exact sep ne
  obtain ⟨P,h,least⟩ := Nat.find_spec someCost
  let D := Set.range (fun i ↦ (P i).a) ∪ Set.range (fun i ↦ (P i).b)
  refine ⟨fun i ↦ (P i).vertices,Dᶜ,fun i ↦ ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,(P i).ne,(P i).path.path⟩,h,?_,?_⟩
  · have small (f : Fin k → I) : (Set.range f).ncard ≤ k := by
      rw [← Set.image_univ]
      simpa using Set.ncard_image_le (s := Set.univ) (f := f)
    have le : D.ncard ≤ k + k := (Set.ncard_union_le _ _).trans (Nat.add_le_add (small _) (small _))
    have card := Set.ncard_add_ncard_compl D
    rw [Nat.card_eq_fintype_card] at card
    omega
  · intro i j free
    apply Set.disjoint_left.mpr
    intro x hx hj
    obtain ⟨Q,hq,lt⟩ := improve model root h
      (fun u eq ↦ free (.inl ⟨u,eq⟩)) (fun u eq ↦ free (.inr ⟨u,eq⟩))
      hj (Set.mem_iUnion.mpr ⟨i,hx⟩)
    rw [least] at lt
    exact Nat.find_min someCost lt ⟨Q,hq,rfl⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen

import GroupOptimization.DeltaModularIP.Shared.Tracks.TrackMobile
import GroupOptimization.DeltaModularIP.Shared.Wall.Selection
import GroupOptimization.DeltaModularIP.Shared.WallGraph.Block

/-! # A subcubic inclusion with no loops or repeated edges -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}

theorem simpleWall :
    ∀ s, BoxGrid.Distinct (lo s) (hi s) ∧ ThinGraph (lo s) (hi s) := by
  intro s
  have thin := Wall.degree s
  have ne (i) : lo s i ≠ hi s i := fun eq ↦ thin.1 i (congrArg Subtype.val eq)
  refine ⟨⟨ne,?_⟩,ne,?_⟩
  · intro i j eq
    rcases eq with ⟨lo',hi'⟩|⟨left,right⟩
    · exact Brick.unique s i j lo' hi'
    have one := (Tracks.wallSteps s _ _).mp ⟨i,rfl,rfl⟩
    have two := (Tracks.wallSteps s _ _).mp ⟨j,rfl,rfl⟩
    rw [left,right] at one
    omega
  intro v
  apply le_trans _ (thin.2 v.val)
  refine Set.ncard_le_ncard ?_
  rintro e (h|h)
  · exact Or.inl (congrArg Subtype.val h)
  exact Or.inr (congrArg Subtype.val h)

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Degree bounds on the edge supports of paths and subdivisions -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Interior Subdivision Function
open scoped Classical

/-- Every neighbor comes from an incident step of the abstract graph. -/
private theorem degree_of_steps {M V E H : Type} [Fintype E] [Fintype V] {d : ℕ}
    {a b : M → V} {l r : E → H} {p : H → V} {f : E → M} (inj : Injective p)
    (reads : ∀ e, join a b (f e) (p (l e)) (p (r e)))
    (thin : ∀ u, {e | l e = u ∨ r e = u}.ncard ≤ d) : degree a b (Set.range f) d := by
  intro v
  let I : Set E := {e | p (l e) = v ∨ p (r e) = v}
  have small : I.ncard ≤ d := by
    by_cases h : v ∈ Set.range p
    · obtain ⟨u, rfl⟩ := h
      apply (Set.ncard_le_ncard (t := {e | l e = u ∨ r e = u}) ?_).trans (thin u)
      exact fun _ he ↦ Or.imp (fun h ↦ inj h) (fun h ↦ inj h) he
    have empty : I = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro e (h₁|h₂)
      · exact h ⟨_, h₁⟩
      exact h ⟨_, h₂⟩
    simp [empty]
  let next := fun e ↦ if a (f e) = v then b (f e) else a (f e)
  have cover : {w | Adj a b (Set.range f) v w} ⊆ next '' I := by
    rintro w ⟨_, ⟨e, rfl⟩, edge⟩
    refine ⟨e, ?_, ?_⟩
    · rcases reads e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases edge with ⟨s, t⟩ | ⟨s, t⟩
      · exact Or.inl (h₁.symm.trans s)
      · exact Or.inr (h₂.symm.trans t)
      · exact Or.inr (h₁.symm.trans s)
      exact Or.inl (h₂.symm.trans t)
    rcases edge with ⟨s, t⟩ | ⟨s, t⟩
    · simp [next, s, t]
    simp [next, s, t]
    grind
  exact (Set.ncard_le_ncard cover).trans (le_trans Set.ncard_image_le small)

/-- Follow a simple walk and retain one witnessing edge for each step. -/
theorem thinPath :
    open Finset Matrix Module Binary Cap Saturation in
    open Relations WallRegion Clique Compass in
    open Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V : Type} [Fintype V] (a b : M → V) (X : Set M) (S : Set V),
      Tied a b X S → ∀ u ∈ S, ∀ v ∈ S, ∃ (Y : Set M) (T : Set V),
        Y ⊆ X ∧ T ⊆ S ∧ u ∈ T ∧ v ∈ T ∧ Tied a b Y T ∧ degree a b Y 2 := by
  intro M V _ a b X S tied u hu v hv
  obtain ⟨n, p, ⟨inj, edges⟩, first, last, sub⟩ := travel a b X S tied u hu v hv
  choose f hf reads using edges
  refine ⟨Set.range f, Set.range p, Set.range_subset_iff.mpr hf, sub, ⟨_, first⟩, ⟨_, last⟩, ?_, ?_⟩
  · intro w eq
    have same (i : Fin (n+1)) : w (p 0) = w (p i) := by
      induction i using Fin.induction with
      | zero => rfl
      | succ j prev =>
        exact prev.trans (eq _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ ⟨_, ⟨j, rfl⟩, reads j⟩)
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact (same i).symm.trans (same j)
  apply degree_of_steps (l := Fin.castSucc) (r := Fin.succ) inj reads
  intro i
  have left : {j : Fin n | j.castSucc = i}.Subsingleton :=
    fun _ h _ h' ↦ Fin.castSucc_injective n (Eq.trans h (Eq.symm h'))
  have right : {j : Fin n | j.succ = i}.Subsingleton :=
    fun _ h _ h' ↦ Fin.succ_injective n (Eq.trans h (Eq.symm h'))
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add
    (Set.ncard_le_one_iff_subsingleton.mpr left) (Set.ncard_le_one_iff_subsingleton.mpr right))

/-- Subdivision preserves the old incidence bounds and introduces only
vertices with two incident steps. -/
private theorem subdivided {E H : Type} [Fintype E] {l r : E → H}
    (thin : ThinGraph l r) (d : E → ℕ) (u : Nodes H d) :
    {e | source l d e = u ∨ target r d e = u}.ncard ≤ 3 := by
  cases u with
  | inl v =>
    let pick : E → Steps d := fun i ↦ ⟨i, if l i = v then 0 else Fin.last (d i)⟩
    have cover : {e | source l d e = Sum.inl v ∨ target r d e = Sum.inl v} ⊆
        pick '' {i | l i = v ∨ r i = v} := by
      rintro ⟨i, j⟩ (src|dst)
      · cases j using Fin.cases with
        | zero =>
          have h : l i = v := by simpa [source] using src
          exact ⟨i, Or.inl h, by simp [pick, h]⟩
        | succ j => simp [source] at src
      cases j using Fin.lastCases with
      | last =>
        have h : r i = v := by simpa [target] using dst
        have ne : l i ≠ v := fun eq ↦ thin.1 i (eq.trans h.symm)
        exact ⟨i, Or.inr h, by simp [pick, ne]⟩
      | cast j => simp [target] at dst
    exact (Set.ncard_le_ncard cover).trans (le_trans Set.ncard_image_le (thin.2 v))
  | inr z =>
    obtain ⟨i, j⟩ := z
    have cover : {e | source l d e = Sum.inr ⟨i, j⟩ ∨ target r d e = Sum.inr ⟨i, j⟩} ⊆
        ({⟨i, j.succ⟩} : Set (Steps d)) ∪ {⟨i, j.castSucc⟩} := by
      rintro ⟨k, m⟩ (src|dst)
      · cases m using Fin.cases with
        | zero => simp [source] at src
        | succ m =>
          have eq : (⟨k, m⟩ : Σ i, Fin (d i)) = ⟨i, j⟩ := by simpa [source] using src
          exact Or.inl (congrArg (fun x : Σ i, Fin (d i) ↦ (⟨x.1, x.2.succ⟩ : Steps d)) eq)
      cases m using Fin.lastCases with
      | last => simp [target] at dst
      | cast m =>
        have eq : (⟨k, m⟩ : Σ i, Fin (d i)) = ⟨i, j⟩ := by simpa [target] using dst
        exact Or.inr (congrArg (fun x : Σ i, Fin (d i) ↦ (⟨x.1, x.2.castSucc⟩ : Steps d)) eq)
    exact (Set.ncard_le_ncard cover).trans ((Set.ncard_union_le _ _).trans (by simp))

theorem thinDrawing :
    open Finset Matrix Module Binary Cap Saturation in
    open Relations WallRegion Clique Compass in
    open Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V : Type} [Fintype V] (a b : M → V) (X : Set M) (h : ℕ)
      (W : Drawing a b X h), degree a b (Set.range W.steps) 3 := by
  intro M V _ a b X h W
  exact degree_of_steps W.vertices W.reads (subdivided (simpleWall h).2 W.d)

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # Dividing the marks of a connected vertex set with bounded degree -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Relations
open scoped Classical

variable {M V : Type} {a b : M → V} {X : Set M} {S A P C : Set V} {u : V}

private theorem tied_singleton (a b : M → V) (X : Set M) (v : V) :
    Tied a b X {v} := by
  rintro w _ _ rfl _ rfl
  rfl

/-- A vertex of the first side can be added to the other side while
preserving its connectivity, even if the other side starts empty. -/
private theorem attachment (conn : Tied a b X S) (out : Tied a b X (S \ P))
    (subP : P ⊆ S) (ne : P.Nonempty) : ∃ u ∈ P, Tied a b X (insert u (S \ P)) := by
  by_cases other : (S \ P).Nonempty
  · obtain ⟨v,hv⟩ := other
    by_contra! bad
    have sub : S ⊆ S \ P := by
      apply conn.closed _ hv.1 hv
      intro x _ hx y hy edge
      exact ⟨hy,fun hit ↦ bad y hit (out.adjoin hx edge)⟩
    obtain ⟨x,hx⟩ := ne
    exact (sub (subP hx)).2 hx
  obtain ⟨x,hx⟩ := ne
  rw [Set.not_nonempty_iff_eq_empty.mp other]
  exact ⟨x,hx,by simpa using tied_singleton a b X x⟩

/-- Extend a potential across a component of the punctured set by
giving the entire component the value at the removed vertex. -/
private theorem without_component (conn : Tied a b X P)
    (comp : Component a b X (P \ {u}) S C) : Tied a b X (P \ C) := by
  intro w eq x hx y hy
  let z : Bits V := fun v ↦ if v ∈ C then w u else w v
  have boundary (v) (hv : v ∈ C) (t) (ht : t ∈ P) (miss : t ∉ C)
      (edge : Adj a b X v t) : t = u :=
    by_contra fun ne ↦ miss (comp.extend v hv t ⟨ht,ne⟩ edge)
  have flat : ∀ v ∈ P, ∀ t ∈ P, Adj a b X v t → z v = z t := by
    intro v hv t ht edge
    by_cases i : v ∈ C
    · by_cases j : t ∈ C
      · simp [z,i,j]
      rw [show z v = w u from ite_eq_left i,show z t = w t from ite_eq_right j,
        boundary v i t ht j edge]
    by_cases j : t ∈ C
    · rw [show z v = w v from ite_eq_right i,show z t = w u from ite_eq_left j,
        boundary t j v hv i edge.flip]
    simpa only [z,ite_eq_right i,ite_eq_right j] using eq v ⟨hv,i⟩ t ⟨ht,j⟩ edge
  simpa only [z,ite_eq_right hx.2,ite_eq_right hy.2] using conn z flat x hx.1 y hy.1

private theorem rest_tied {B : Set V} (sub : P ⊆ S) (conn : Tied a b X P)
    (hu : u ∈ P) (attach : Tied a b X (insert u (S \ P)))
    (comp : Component a b X (P \ {u}) B C) : Tied a b X (S \ C) := by
  have inside : C ⊆ P := comp.within.trans Set.sdiff_subset
  have miss : u ∉ C := fun h ↦ (comp.within h).2 rfl
  have eq : S \ C = (P \ C) ∪ insert u (S \ P) := by grind
  rw [eq]
  exact (without_component conn comp).merge attach ⟨u,⟨hu,miss⟩,Set.mem_insert ..⟩

private theorem union_bound [Fintype V] (F : Set (Set V)) (k : ℕ)
    (small : ∀ B ∈ F, B.ncard ≤ k) : (⋃₀ F).ncard ≤ F.ncard * k := by
  induction F, F.toFinite using Set.Finite.induction_on with
  | empty => simp
  | @insert B F new _ ih =>
    rw [Set.sUnion_insert,Set.ncard_insert_of_notMem new,Nat.succ_mul,Nat.add_comm _ k]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (small B (Set.mem_insert _ _))
      (ih fun C h ↦ small C (Set.mem_insert_of_mem _ h)))

theorem halve :
    open Finset Matrix Module Binary Function Cap Saturation in
    open WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V : Type} [Fintype V] (a b : M → V) (X : Set M) (S A : Set V) (d k : ℕ),
      degree a b X d → Tied a b X S → A ⊆ S → 1 ≤ k → (d+2)*k ≤ A.ncard →
      ∃ P Q : Set V, P ⊆ S ∧ Q ⊆ S ∧ Disjoint P Q ∧ Tied a b X P ∧ Tied a b X Q ∧
        k ≤ (P ∩ A).ncard ∧ k ≤ (Q ∩ A).ncard := by
  intro M V _ a b X S A d k deg conn marks pos many
  let choices := {P : Set V | P ⊆ S ∧ Tied a b X P ∧ Tied a b X (S \ P) ∧
    k ≤ (P ∩ A).ncard}
  have start : S ∈ choices := by
    refine ⟨Set.Subset.rfl,conn,?_,?_⟩
    · rw [Set.sdiff_self]
      exact fun _ _ _ h ↦ h.elim
    rw [Set.inter_eq_self_of_subset_right marks]
    exact (Nat.le_mul_of_pos_left k (by omega)).trans many
  obtain ⟨P,⟨sub,tied,out,enough⟩,least⟩ :=
    Set.exists_min_image choices Set.ncard choices.toFinite ⟨_,start⟩
  refine ⟨P,S \ P,sub,Set.sdiff_subset,Set.disjoint_left.mpr (fun _ h g ↦ g.2 h),
    tied,out,enough,?_⟩
  obtain ⟨v,hv,_⟩ := (Set.ncard_pos (P ∩ A).toFinite).mp (pos.trans enough)
  obtain ⟨u,hu,attach⟩ := attachment conn out sub ⟨v,hv⟩
  let N := {v ∈ P \ {u} | Adj a b X u v}
  let C := fun v ↦ sector a b X (P \ {u}) {v}
  have parts (v) (hv : v ∈ N) : Component a b X (P \ {u}) {v} (C v) :=
    makeComponent a b X _ _ (Set.singleton_subset_iff.mpr hv.1) (tied_singleton _ _ _ _)
  have small (v) (hv : v ∈ N) : (C v ∩ A).ncard ≤ k := by
    have comp := parts v hv
    have strict : C v ⊂ P :=
      ⟨comp.within.trans Set.sdiff_subset,fun rev ↦ (comp.within (rev hu)).2 rfl⟩
    by_contra! big
    exact (Set.ncard_lt_ncard strict).not_ge (least _ ⟨strict.1.trans sub,comp.tied,
      rest_tied sub tied hu attach comp,big.le⟩)
  have cover : P ⊆ insert u (⋃₀ (C '' N)) := by
    apply tied.closed _ hu (Set.mem_insert ..)
    intro i _ hi j hj edge
    by_cases eq : j = u
    · exact .inl eq
    right
    rcases hi with rfl|⟨_,⟨w,hw,rfl⟩,hit⟩
    · have near : j ∈ N := ⟨⟨hj,eq⟩,edge⟩
      exact ⟨_,⟨j,near,rfl⟩,(parts j near).contains rfl⟩
    exact ⟨_,⟨w,hw,rfl⟩,(parts w hw).extend _ hit _ ⟨hj,eq⟩ edge⟩
  let F := (fun v ↦ C v ∩ A) '' N
  have size : F.ncard ≤ d :=
    le_trans Set.ncard_image_le ((Set.ncard_le_ncard (show N ⊆ {v | Adj a b X u v} from
      fun _ h ↦ h.2)).trans (deg u))
  have bound : (⋃₀ F).ncard ≤ d*k := by
    refine (union_bound F k ?_).trans (Nat.mul_le_mul_right _ size)
    rintro _ ⟨w,hw,rfl⟩
    exact small w hw
  have all : A ⊆ ({u} ∪ ⋃₀ F) ∪ ((S \ P) ∩ A) := by
    intro i hi
    by_cases hp : i ∈ P
    · rcases cover hp with eq|⟨_,⟨w,hw,rfl⟩,hit⟩
      · exact .inl (.inl eq)
      exact .inl (.inr ⟨_,⟨w,hw,rfl⟩,hit,hi⟩)
    exact .inr ⟨⟨marks hi,hp⟩,hi⟩
  have total := (Set.ncard_le_ncard all).trans (Set.ncard_union_le _ _)
  have first := Set.ncard_union_le ({u} : Set V) (⋃₀ F)
  rw [Set.ncard_singleton] at first
  rw [Nat.add_mul] at many
  omega

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # Lifting grid and wall models through a graphical contraction -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Binary Relations Interior Grid Wall Function
open scoped Classical

theorem classes :
    open Finset Matrix Module Cap Saturation in
    open WallRegion Clique Compass in
    open Subdivision in
    ∀ {M V : Type} (a b : M → V) (X : Set M),
      ∀ w, Tied a b X {v | signatures a b X v = w} := by
  intro M V a b X w p flat u hu v hv
  let q := signatures a b X
  let A := {i | q i = w}
  have pinned : ∀ e ∈ X, Clique.cuts a b (A.indicator p) e = 0 := by
    intro e he
    have eq : q (a e) = q (b e) := (Interior.contract a b X id).2 e he
    have same : a e ∈ A ↔ b e ∈ A := by
      change q (a e) = w ↔ q (b e) = w
      rw [eq]
    change A.indicator p (a e) + A.indicator p (b e) = 0
    by_cases h : a e ∈ A
    · have h' := same.mp h
      rw [Set.indicator_of_mem h,Set.indicator_of_mem h',
        flat _ h _ h' ⟨e,he,.inl ⟨rfl,rfl⟩⟩,CharTwo.add_self_eq_zero]
    rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (mt same.mpr h),zero_add]
  have eq : q u = q v := (show q u = w from hu).trans (show q v = w from hv).symm
  have read : A.indicator p u = A.indicator p v := congrFun eq ⟨_,pinned⟩
  rwa [Set.indicator_of_mem (show u ∈ A from hu),Set.indicator_of_mem
    (show v ∈ A from hv)] at read

variable {M V W : Type}

/-- Discard unused potential coordinates before extracting the inner grid.
Every vertex of the resulting realization has an original representative. -/
private theorem restrict_range (q : V → W) (a b : M → V) :
    graph (Set.rangeFactorization q ∘ a) (Set.rangeFactorization q ∘ b) =
      graph (q ∘ a) (q ∘ b) := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    refine ⟨extend Subtype.val p 0,?_⟩
    funext e
    exact congrArg₂ (· + ·)
      (Subtype.val_injective.extend_apply p 0 (Set.rangeFactorization q (a e)))
      (Subtype.val_injective.extend_apply p 0 (Set.rangeFactorization q (b e)))
  rintro ⟨p,rfl⟩
  exact ⟨p ∘ Subtype.val,rfl⟩

private theorem project_graph (a b : M → V) (X : Set M) :
    project (graph a b) X = graph (a ∘ (Subtype.val : X → M)) (b ∘ Subtype.val) := by
  rw [project,graph,← LinearMap.range_comp]
  rfl

theorem gridModel :
    open Finset Matrix Module Cap Saturation in
    open WallRegion Clique Compass in
    open Subdivision in
    ∀ {M V : Type} [Fintype M] [Fintype V] (a b : M → V) (X : Set M) (n : ℕ),
      HasMinor (project (graph a b) X) (Grid.gradient (n+4)) →
        ∃ R, Model a b X (left : Grid.Edge n → Vertex n) right R := by
  intro M V _ _ a b X n minor
  rw [project_graph] at minor
  obtain ⟨P,f,_,_,_,read⟩ := independent_pins minor
  let a' := a ∘ (Subtype.val : X → M)
  let b' := b ∘ (Subtype.val : X → M)
  let q := signatures a' b' P
  let d := Set.rangeFactorization q
  have image : graph (d ∘ a' ∘ f) (d ∘ b' ∘ f) = Grid.gradient (n+4) :=
    (restrict_range q (a' ∘ f) (b' ∘ f)).trans
      ((Interior.contract a' b' P f).1.symm.trans read)
  obtain ⟨l,t,_,inj,drawn⟩ := Interior.draw (d ∘ a' ∘ f) (d ∘ b' ∘ f) image
  let R := fun i ↦ {v | q v = (t i).val}
  refine ⟨R,fun i ↦ (t i).property,?_,?_,?_⟩
  · intro i j v hi hj
    exact inj (Subtype.ext ((show q v = (t i).val from hi).symm.trans hj))
  · intro i w flat
    apply classes a' b' P (t i).val w
    rintro x hx y hy ⟨e,_,adj⟩
    exact flat x hx y hy ⟨e.val,e.property,adj⟩
  intro e
  let k := f (l e)
  rcases drawn e with ⟨left,right⟩|⟨right,left⟩
  · exact ⟨a' k,congrArg Subtype.val left,b' k,congrArg Subtype.val right,
      k.val,k.property,.inl ⟨rfl,rfl⟩⟩
  exact ⟨b' k,congrArg Subtype.val left,a' k,congrArg Subtype.val right,
    k.val,k.property,.inr ⟨rfl,rfl⟩⟩

theorem wallModel :
    open Finset Matrix Module Cap Saturation in
    open WallRegion Clique Compass in
    open Subdivision in
    ∀ s, ∃ w, ∀ {M V : Type} [Fintype M] [Fintype V] (a b : M → V) (X : Set M),
      w < branchWidth (project (graph a b) X) → ∃ R, Model a b X (lo s) (hi s) R := by
  intro s
  obtain ⟨w,bound⟩ := binaryGrid (2*s+4) (by omega)
  refine ⟨w,?_⟩
  intro M V _ _ a b X wide
  obtain ⟨R,model⟩ := gridModel a b X (2*s) (by_contra fun miss ↦
    (not_le.mpr wide) (bound _ miss))
  exact ⟨R ∘ Subtype.val,fun i ↦ model.live i.val,
    fun _ _ v hi hj ↦ Subtype.ext (model.apart _ _ v hi hj),
    fun i ↦ model.tied i.val,fun e ↦ model.crosses e.val⟩

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # Distinct edges along subdivided paths -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Interior Subdivision

variable {E H : Type} {l r : E → H} {d : E → ℕ} {i j : Steps d}

private theorem same_source (eq : source l d i = source l d j) :
    i = j ∨ (i.2.val = 0 ∧ j.2.val = 0 ∧ l i.1 = l j.1) := by
  obtain ⟨a,u⟩ := i
  obtain ⟨b,v⟩ := j
  cases u using Fin.cases <;> cases v using Fin.cases <;>
    simp only [source,Fin.cases_zero,Fin.cases_succ,Sum.inl.injEq,Sum.inr.injEq,
      reduceCtorEq] at eq
  · exact .inr ⟨rfl,rfl,eq⟩
  obtain ⟨rfl,h⟩ := Sigma.mk.inj eq
  exact .inl (by rw [eq_of_heq h])

private theorem same_target (eq : target r d i = target r d j) :
    i = j ∨ r i.1 = r j.1 := by
  obtain ⟨a,u⟩ := i
  obtain ⟨b,v⟩ := j
  cases u using Fin.lastCases <;> cases v using Fin.lastCases <;>
    simp only [target,Fin.lastCases_last,Fin.lastCases_castSucc,Sum.inl.injEq,Sum.inr.injEq,
      reduceCtorEq] at eq
  · exact .inr eq
  obtain ⟨rfl,h⟩ := Sigma.mk.inj eq
  exact .inl (by rw [eq_of_heq h])

private theorem follows (eq : source l d i = target r d j) :
    (i.2.val = 0 ∧ l i.1 = r j.1) ∨ (i.1 = j.1 ∧ i.2.val = j.2.val + 1) := by
  obtain ⟨a,u⟩ := i
  obtain ⟨b,v⟩ := j
  cases u using Fin.cases <;> cases v using Fin.lastCases <;>
    simp only [source,target,Fin.cases_zero,Fin.cases_succ,Fin.lastCases_last,
      Fin.lastCases_castSucc,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at eq
  · exact .inl ⟨rfl,eq⟩
  obtain ⟨rfl,h⟩ := Sigma.mk.inj eq
  exact .inr ⟨rfl,by rw [eq_of_heq h]; rfl⟩

private theorem same_step (h : i.1 = j.1) (eq : i.2.val = j.2.val) : i = j := by
  obtain ⟨a,u⟩ := i
  obtain ⟨b,v⟩ := j
  change a = b at h
  subst b
  exact congrArg (Sigma.mk a) (Fin.ext eq)

theorem simpleSteps :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Grid Wall in
    ∀ {E H : Type} (l r : E → H) (d : E → ℕ),
      BoxGrid.Distinct l r → BoxGrid.Distinct (source l d) (target r d) := by
  intro E H l r d distinct
  constructor
  · intro i eq
    rcases follows eq with ⟨_,loop⟩ | ⟨_,inc⟩
    · exact distinct.1 _ loop
    omega
  rintro i j (⟨a,b⟩|⟨a,b⟩)
  · rcases same_source a with eq|⟨hi,hj,h⟩
    · exact eq
    rcases same_target b with eq|k
    · exact eq
    exact same_step (distinct.2 _ _ (.inl ⟨h,k⟩)) (hi.trans hj.symm)
  rcases follows a with ⟨hi,h⟩|⟨e,inc⟩ <;>
    rcases follows b.symm with ⟨hj,k⟩|⟨f,inc'⟩
  · exact same_step (distinct.2 _ _ (.inr ⟨h,k.symm⟩)) (hi.trans hj.symm)
  · exact (distinct.1 _ (h.trans (congrArg r f))).elim
  · exact (distinct.1 _ (k.trans (congrArg r e))).elim
  omega

theorem edges :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Grid Wall in
    ∀ {M V E H : Type} (a b : M → V) (X : Set M) (l r : E → H) (d : E → ℕ)
      (p : Nodes H d → V), BoxGrid.Distinct l r → Injective p →
      (∀ i, Adj a b X (p (source l d i)) (p (target r d i))) →
        Nonempty (Mapping a b X l r) := by
  intro M V E H a b X l r d p distinct inj adj
  choose f sub joins using adj
  refine ⟨⟨d,p,f,inj,?_,sub,joins⟩⟩
  intro i j eq
  have hj := joins j
  rw [← eq] at hj
  apply (simpleSteps l r d distinct).2
  rcases joins i with ⟨u,v⟩|⟨u,v⟩ <;> rcases hj with ⟨w,x⟩|⟨w,x⟩
  · exact .inl ⟨inj (u.symm.trans w),inj (v.symm.trans x)⟩
  · exact .inr ⟨inj (u.symm.trans w),inj (v.symm.trans x)⟩
  · exact .inr ⟨inj (v.symm.trans x),inj (u.symm.trans w)⟩
  exact .inl ⟨inj (v.symm.trans x),inj (u.symm.trans w)⟩

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # A common centre for up to three prescribed vertices -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Function
open scoped Classical

theorem fork_of_travel (path : (
    open Finset Matrix Module Binary Cap Saturation in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid Wall in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (S : Set V), Tied a b X S →
      ∀ x ∈ S, ∀ y ∈ S, ∃ (n : ℕ) (p : Fin (n+1) → V),
        Walk a b X p ∧ p 0 = x ∧ p (Fin.last n) = y ∧ Set.range p ⊆ S)) (sub : (
    open Finset Matrix Module Binary Cap Saturation in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid Wall in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (n : ℕ) (p : Fin (n+1) → V),
      Walk a b X p → ∀ i j : Fin (n+1), i ≤ j →
        Tied a b X (p '' Set.Icc i j))) :
    open Finset Matrix Module Binary Cap Saturation in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid Wall in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (S : Set V) (p : Fin 3 → V),
      Tied a b X S → (∀ i, p i ∈ S) → ∃ o A, Fan a b X S p o A := by
  intro M V a b X S p tied mem
  obtain ⟨n,f,wf,left,right,fs⟩ := path a b X S tied _ (mem 0) _ (mem 1)
  obtain ⟨m,g,wg,third,last,gs⟩ := path a b X S tied _ (mem 2) _ (mem 0)
  -- Stop the second walk at its first contact with the first walk.
  let hits := g ⁻¹' Set.range f
  have live : hits.Nonempty := ⟨Fin.last m,0,left.trans last.symm⟩
  obtain ⟨j,hit,first⟩ := Set.exists_min_image hits id hits.toFinite live
  obtain ⟨i,same⟩ := hit
  let A := f '' Set.Icc 0 i
  let B := f '' Set.Icc i (Fin.last n)
  let C := g '' Set.Icc 0 j
  have meet (v : V) (ha : v ∈ A) (hb : v ∈ B) : v = f i := by
    obtain ⟨k,hk,rfl⟩ := ha
    obtain ⟨l,hl,eq⟩ := hb
    obtain rfl := wf.1 eq
    exact congrArg f (le_antisymm hk.2 hl.1)
  have joined (v : V) (hc : v ∈ C) (hv : v ∈ Set.range f) : v = f i := by
    obtain ⟨k,hk,rfl⟩ := hc
    have eq : k = j := le_antisymm hk.2 (first k hv)
    exact (congrArg g eq).trans same.symm
  refine ⟨f i,![A,B,C],fs (Set.mem_range_self i),?_,?_⟩
  · intro k
    fin_cases k
    · exact ⟨(Set.image_subset_range _ _).trans fs,
        ⟨i,⟨Fin.zero_le _,le_rfl⟩,rfl⟩,⟨0,⟨le_rfl,Fin.zero_le _⟩,left⟩,
        sub a b X n f wf 0 i (Fin.zero_le _)⟩
    · exact ⟨(Set.image_subset_range _ _).trans fs,
        ⟨i,⟨le_rfl,Fin.le_last _⟩,rfl⟩,⟨Fin.last n,⟨Fin.le_last _,le_rfl⟩,right⟩,
        sub a b X n f wf i _ (Fin.le_last _)⟩
    exact ⟨(Set.image_subset_range _ _).trans gs,
      ⟨j,⟨Fin.zero_le _,le_rfl⟩,same.symm⟩,⟨0,⟨le_rfl,Fin.zero_le _⟩,third⟩,
      sub a b X m g wg 0 j (Fin.zero_le _)⟩
  intro k l ne v hv hw
  fin_cases k <;> fin_cases l <;> try exact (ne rfl).elim
  · exact meet v hv hw
  · exact joined v hw (Set.image_subset_range _ _ hv)
  · exact meet v hw hv
  · exact joined v hw (Set.image_subset_range _ _ hv)
  · exact joined v hv (Set.image_subset_range _ _ hw)
  exact joined v hv (Set.image_subset_range _ _ hw)

theorem arms_of_fork (triple : (
    open Finset Matrix Module Binary Cap Saturation in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid Wall in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (S : Set V) (p : Fin 3 → V),
      Tied a b X S → (∀ i, p i ∈ S) → ∃ o A, Fan a b X S p o A)) :
    open Finset Matrix Module Binary Cap Saturation in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid Wall in
    ∀ {M V E : Type} [Fintype E] (a b : M → V) (X : Set M) (S : Set V) (p : E → V),
      Tied a b X S → S.Nonempty → (∀ i, p i ∈ S) → Nat.card E ≤ 3 → ∃ o A, Fan a b X S p o A := by
  intro M V E _ a b X S p tied live mem size
  obtain ⟨e⟩ : Nonempty (E ↪ Fin 3) := by
    apply Embedding.nonempty_of_card_le
    rwa [Fintype.card_fin,← Nat.card_eq_fintype_card]
  let q : Fin 3 → S := extend e (fun i ↦ ⟨p i,mem i⟩) (fun _ ↦ ⟨_,live.choose_spec⟩)
  have eq (i : E) : (q (e i)).val = p i := by
    unfold q
    rw [e.injective.extend_apply]
  obtain ⟨o,A,base,each,meet⟩ := triple a b X S (fun j ↦ (q j).val) tied (fun j ↦ (q j).property)
  refine ⟨o,A ∘ e,base,?_,fun i j ne ↦ meet _ _ (e.injective.ne ne)⟩
  intro i
  obtain ⟨sub,center,hit,connected⟩ := each (e i)
  exact ⟨sub,center,(eq i) ▸ hit,connected⟩

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # Drawing the chosen subdivision in the ambient graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}

theorem realize_of_edges (path : (
    ∀ {M V : Type} (a b : M → V) (X : Set M) (S : Set V), Tied a b X S →
      ∀ x ∈ S, ∀ y ∈ S, ∃ (n : ℕ) (p : Fin (n+1) → V),
        Walk a b X p ∧ p 0 = x ∧ p (Fin.last n) = y ∧ Set.range p ⊆ S)) (real : (
    ∀ {M V E H : Type} (a b : M → V) (X : Set M) (l r : E → H) (d : E → ℕ)
      (p : Nodes H d → V), BoxGrid.Distinct l r → Injective p →
      (∀ i, Adj a b X (p (source l d i)) (p (target r d i))) →
        Nonempty (Mapping a b X l r))) :
    ∀ {M V E H : Type} (a b : M → V) (X : Set M) (l r : E → H) (o : H → V) (C : E → Set V),
      BoxGrid.Distinct l r → Corridor a b X l r o C → Nonempty (Mapping a b X l r) := by
  intro M V E H a b X l r o C dist corridors
  obtain ⟨inj,joined,limits,meet⟩ := corridors
  have each (i : E) : ∃ d : ℕ, ∃ p : Fin (d+1+1) → V, Walk a b X p ∧
      p 0 = o (l i) ∧ p (Fin.last (d+1)) = o (r i) ∧ Set.range p ⊆ C i := by
    obtain ⟨left,right,tie⟩ := joined i
    obtain ⟨n,p,walk,first,last,sub⟩ := path a b X _ tie _ left _ right
    cases n with
    | zero =>
      exact (dist.1 i (inj (first.symm.trans last))).elim
    | succ d => exact ⟨d,p,walk,first,last,sub⟩
  choose d p walk first last sub using each
  let mid := fun i (j : Fin (d i)) ↦ p i j.castSucc.succ
  have inner (i) (j : Fin (d i)) : mid i j ∈ C i :=
    sub i (Set.mem_range_self _)
  have fresh (i) (j : Fin (d i)) (h) : mid i j ≠ o h := by
    intro eq
    have hit : o h ∈ C i := eq ▸ inner i j
    rcases limits i h hit with rfl|rfl
    · have num := (walk i).1 (eq.trans (first i).symm)
      simp at num
    have num := (walk i).1 (eq.trans (last i).symm)
    have := congrArg Fin.val num
    simp only [Fin.val_succ,Fin.val_castSucc,Fin.val_last] at this
    omega
  let q : Nodes H d → V := Sum.elim o fun i ↦ mid i.1 i.2
  have qi : Injective q := by
    rintro (h|⟨i,j⟩) (g|⟨k,z⟩) eq
    · exact congrArg Sum.inl (inj eq)
    · exact (fresh k z h eq.symm).elim
    · exact (fresh i j g eq).elim
    change mid i j = mid k z at eq
    by_cases h : i = k
    · subst k
      have num := (walk i).1 eq
      have val := congrArg Fin.val num
      have same : j = z := Fin.ext (by simpa using val)
      rw [same]
    obtain ⟨y,hy⟩ := meet i k h _ (inner i j) (eq.symm ▸ inner k z)
    exact (fresh i j y hy.symm).elim
  refine real a b X l r d q dist qi ?_
  rintro ⟨i,j⟩
  have src : q (source l d ⟨i,j⟩) = p i j.castSucc := by
    cases j using Fin.cases
    · exact (first i).symm
    rfl
  have tgt : q (target r d ⟨i,j⟩) = p i j.succ := by
    cases j using Fin.lastCases
    · rw [target,Fin.lastCases_last,Fin.succ_last]
      exact (last i).symm
    simp only [target,Fin.lastCases_castSucc]
    rfl
  rw [src,tgt]
  exact (walk i).2 j

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Turning disjoint escapes into chords through the exterior -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Function Tracks

private theorem select_ends {V I : Type} [Fintype V] {n : ℕ} (y : I → V)
    (P : Fin n → Set V) (dis : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (count : ∀ i, 2 ≤ (P i ∩ Set.range y).ncard) :
    ∃ f : Fin n × Bool → I, Injective f ∧ ∀ i, y (f i) ∈ P i.1 := by
  have two (i : Fin n) : ∃ u v, y u ∈ P i ∧ y v ∈ P i ∧ u ≠ v := by
    by_contra! bad
    have one : (P i ∩ Set.range y).Subsingleton := by
      rintro _ ⟨hu,u,rfl⟩ _ ⟨hv,v,rfl⟩
      exact congrArg y (bad u v hu hv)
    exact (by decide : ¬ 2 ≤ 1) ((count i).trans (Set.ncard_le_one_iff_subsingleton.mpr one))
  choose u v left right ne using two
  let f : Fin n × Bool → I := fun i ↦ if i.2 then v i.1 else u i.1
  have mem (i) : y (f i) ∈ P i.1 := by
    unfold f
    split
    · exact right _
    exact left _
  refine ⟨f,?_,mem⟩
  rintro ⟨i,b⟩ ⟨j,c⟩ eq
  have same : i = j := by
    by_contra diff
    exact Set.disjoint_left.mp (dis diff) (mem (i,b)) (eq.symm ▸ mem (j,c))
  subst j
  cases b <;> cases c <;> simp [f,ne i,(ne i).symm] at eq ⊢

theorem escapeSpans_of_match (pair : (
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    ∀ {M V : Type} [Fintype V] (a b : M → V) (X : Set M) (S A : Set V) (d n : ℕ),
      degree a b X d → Tied a b X S → A ⊆ S → quota d n ≤ A.ncard →
      ∃ P : Fin n → Set V, Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
        ∀ i, P i ⊆ S ∧ Tied a b X (P i) ∧ 2 ≤ (P i ∩ A).ncard)) :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    ∀ {M V I : Type} [Fintype V] [Fintype I] (a b : M → V) (X : Set M)
      (h : ℕ) (W : Drawing a b X h) (B : I → Set V) (A T : Set V) (Y : Set M)
      (d n r : ℕ), Blocks W B r → (∀ i, Disjoint (B i) (A ∪ T)) →
      Disjoint (Set.range W.nodes) (A ∪ T) → Disjoint A T →
      degree a b Y d → Tied a b Y T → quota d n ≤ Fintype.card I →
      FromBlocks a b B A T →
        ∃ (x : Fin n × Bool → Tracks.Mark W.d) (S : Fin n → Set V), Spans W x S r := by
  rintro M V I _ _ a b X h W B A T Y d n r blocks _ away dis deg connected size
    ⟨u,y,R,arms,separate⟩
  have inj : Injective y := by
    intro i j eq
    by_contra ne
    exact Set.disjoint_left.mp (separate ne) (arms i).last (eq.symm ▸ (arms j).last)
  have many : quota d n ≤ (Set.range y).ncard := by
    rwa [Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card]
  obtain ⟨P,apart,conn⟩ := pair a b Y T (Set.range y) d n deg connected
    (Set.range_subset_iff.mpr fun i ↦ (arms i).target) many
  obtain ⟨f,mono,ends⟩ := select_ends y P apart (fun j ↦ (conn j).2.2)
  choose z src using fun i ↦ blocks.1 i (arms i).source
  let S := fun i ↦ P i ∪ R (f (i,false)) ∪ R (f (i,true))
  have mark (i) : W.nodes (z i) ∈ B i := by rw [src]; exact (arms i).source
  have single (i) (w) (hw : W.nodes w ∈ R i) : w = z i := by
    have off := Set.disjoint_left.mp away (Set.mem_range_self w)
    rcases (arms i).uses hw with eq|eq|hit
    · exact W.vertices (eq.trans (src i).symm)
    · exact (off (.inr (eq.symm ▸ (arms i).target))).elim
    exact (off (.inl hit)).elim
  refine ⟨z ∘ f,S,⟨fun i ↦ blocks.2.1 _ _ (mark (f i)),?_⟩,?_,?_⟩
  · intro i j near
    exact mono (blocks.2.2 _ _ _ _ (mark (f i)) (mark (f j)) near)
  · intro i
    have first := ((conn i).2.1.more (Set.subset_univ _)).merge (arms (f (i,false))).tied
      ⟨_,ends (i,false),(arms _).last⟩
    have both := first.merge (arms (f (i,true))).tied
      ⟨_,.inl (ends (i,true)),(arms _).last⟩
    refine ⟨.inl (.inr ?_),.inr ?_,both,?_⟩
    · rw [comp_apply,src]
      exact (arms _).first
    · rw [comp_apply,src]
      exact (arms _).first
    rintro w ((inside|left)|right)
    · exact (Set.disjoint_left.mp away (Set.mem_range_self w) (.inr ((conn i).1 inside))).elim
    · exact .inl (single _ _ left)
    exact .inr (single _ _ right)
  have unique (i j : Fin n) (ne : i ≠ j) (c : Bool) :
      Disjoint (P i) (R (f (j,c))) := by
    apply Set.disjoint_left.mpr
    intro v hv hit
    have target := (conn i).1 hv
    rcases (arms _).uses hit with eq|eq|mem
    · exact Set.disjoint_left.mp away ⟨_,(src _).trans eq.symm⟩ (.inr target)
    · exact Set.disjoint_left.mp (apart ne) hv (eq.symm ▸ ends (j,c))
    exact Set.disjoint_left.mp dis mem target
  intro i j ne
  have distinct (c e : Bool) : Disjoint (R (f (i,c))) (R (f (j,e))) :=
    separate (fun eq ↦ ne (congrArg Prod.fst (mono eq)))
  have arm (c : Bool) : Disjoint (R (f (i,c))) (S j) := by
    simp only [S,Set.disjoint_union_right]
    exact ⟨⟨(unique j i ne.symm c).symm,distinct c false⟩,distinct c true⟩
  have block : Disjoint (P i) (S j) := by
    simp only [S,Set.disjoint_union_right]
    exact ⟨⟨apart ne,unique i j ne false⟩,unique i j ne true⟩
  simp only [S,Set.disjoint_union_left]
  exact ⟨⟨block,arm false⟩,arm true⟩

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # Connecting disjoint branch sets through separate contacts -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

theorem splitContact :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V : Type} (a b : M → V) (Z L R : Set V), Disjoint L R → Contacts a b Z L R →
      ∃ S ⊆ Z, Tied a b Set.univ S ∧ (S ∩ L).Nonempty ∧ Disjoint S R ∧
        BoxGrid.Bridge a b S R := by
  intro M V a b Z L R dis contact
  obtain ⟨tied, ⟨x, xz, xl⟩, ⟨y, yz, yr⟩⟩ := contact
  have single : Tied a b Set.univ {x} := by
    intro w _ i hi j hj
    rw [Set.mem_singleton_iff.mp hi, Set.mem_singleton_iff.mp hj]
  let S := sector a b Set.univ (Z \ R) {x}
  have comp : Component a b Set.univ (Z \ R) {x} S :=
    makeComponent a b _ _ _ (Set.singleton_subset_iff.mpr ⟨xz, Set.disjoint_left.mp dis xl⟩)
      single
  have xs := comp.contains (Set.mem_singleton x)
  refine ⟨S, fun _ h ↦ (comp.within h).1, comp.tied, ⟨x, xs, xl⟩,
    Set.disjoint_left.mpr (fun _ h ↦ (comp.within h).2), ?_⟩
  by_contra missing
  have all : Z ⊆ S := by
    apply tied.closed S xz xs
    intro u _ us v vz edge
    apply comp.extend u us v _ edge
    refine ⟨vz, fun vr ↦ missing ?_⟩
    obtain ⟨e, _, ⟨l, r⟩ | ⟨l, r⟩⟩ := edge
    · exact ⟨e, .inl ⟨l.symm ▸ us, r.symm ▸ vr⟩⟩
    exact ⟨e, .inr ⟨l.symm ▸ vr, r.symm ▸ us⟩⟩
  exact (comp.within (all yz)).2 yr

private theorem asBox {M V : Type} {a b : M → V} {S : Set V}
    (h : Tied a b Set.univ S) : BoxGrid.Tied a b S := by
  intro w edge
  apply h w
  rintro u hu v hv ⟨e, _, ⟨l, r⟩ | ⟨l, r⟩⟩
  · rw [← l, ← r]
    exact edge e (l.symm ▸ hu) (r.symm ▸ hv)
  rw [← l, ← r]
  exact (edge e (l.symm ▸ hv) (r.symm ▸ hu)).symm

theorem joinClique :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V : Type} (a b : M → V) (p : ℕ)
      (A : Fin p → Set V) (B : Requests p → Set V),
      (∀ i, Tied a b Set.univ (A i)) → Pairwise (fun i j ↦ Disjoint (A i) (A j)) →
      (∀ i, Contacts a b (B i) (A i.1) (A i.2)) →
      Pairwise (fun i j ↦ Disjoint (B i) (B j)) →
      (∀ i j, i.1 ≠ j → i.2 ≠ j → Disjoint (B i) (A j)) →
        HasMinor (graph a b) (Clique.gradient p) := by
  intro M V a b p A B tied apart contact disjoint outside
  choose S sub conn meets avoids bridge using fun (i j : Fin p) (ne : i ≠ j) ↦
    splitContact a b (B (i,j)) (A i) (A j) (apart ne) (contact (i,j))
  let U (i : Fin p) := A i ∪ {v | ∃ j, ∃ ne : i ≠ j, v ∈ S i j ne}
  have base (i : Fin p) : A i ⊆ U i := Set.subset_union_left
  have added (i j : Fin p) (ne : i ≠ j) : S i j ne ⊆ U i :=
    fun _ h ↦ .inr ⟨j, ne, h⟩
  have avoidsOther (i j k : Fin p) (ne : i ≠ j) (diff : i ≠ k) :
      Disjoint (S i j ne) (A k) := by
    by_cases same : j = k
    · subst k
      exact avoids i j ne
    exact (outside (i,j) k diff same).mono_left (sub i j ne)
  have nonempty (i : Fin p) : (A i).Nonempty := by
    obtain ⟨v, _, h⟩ := (contact (i,i)).2.1
    exact ⟨v, h⟩
  refine BoxGrid.cliqueMinor a b U ?_ (fun i ↦ (nonempty i).mono (base i)) ?_ ?_
  · intro i j v vi vj
    by_contra diff
    rcases vi with vi | ⟨k, ik, vi⟩ <;> rcases vj with vj | ⟨l, jl, vj⟩
    · exact Set.disjoint_left.mp (apart diff) vi vj
    · exact Set.disjoint_left.mp (avoidsOther j l i jl (Ne.symm diff)) vj vi
    · exact Set.disjoint_left.mp (avoidsOther i k j ik diff) vi vj
    have separate : (i,k) ≠ (j,l) := fun eq ↦ diff (congrArg Prod.fst eq)
    exact Set.disjoint_left.mp (disjoint separate) (sub i k ik vi) (sub j l jl vj)
  · intro i
    apply asBox
    intro w eq
    obtain ⟨x, hx⟩ := nonempty i
    have constant (v : V) (hv : v ∈ U i) : w v = w x := by
      rcases hv with hv | ⟨j, ne, hv⟩
      · exact tied i w (fun s hs t ht ↦ eq s (base i hs) t (base i ht)) v hv x hx
      have inc := Set.union_subset (added i j ne) (base i)
      exact ((conn i j ne).merge (tied i) (meets i j ne)) w
        (fun s hs t ht ↦ eq s (inc hs) t (inc ht)) v (.inl hv) x (.inr hx)
    exact fun u hu v hv ↦ (constant u hu).trans (constant v hv).symm
  intro i j ne
  obtain ⟨e, ⟨l, r⟩ | ⟨l, r⟩⟩ := bridge i j ne
  · exact ⟨e, .inl ⟨added i j ne l, base j r⟩⟩
  exact ⟨e, .inr ⟨base j l, added i j ne r⟩⟩

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # Long connected rows and columns yield a clique minor -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem chain :
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V : Type} (a b : M → V) (p : ℕ) (R : Fin p → Set V),
      (∀ i, Tied a b Set.univ (R i)) →
      (∀ i j : Fin p, i.val + 1 = j.val → (R i ∩ R j).Nonempty) →
        Tied a b Set.univ (⋃ i, R i) := by
  intro M V a b p R connected touch w step
  have within (i : Fin p) : ∀ x ∈ R i, ∀ y ∈ R i, w x = w y :=
    connected i w (fun x hx y hy ↦ step x (Set.mem_iUnion.mpr ⟨i,hx⟩)
      y (Set.mem_iUnion.mpr ⟨i,hy⟩))
  have earlier (i j : Fin p) (le : i ≤ j) :
      ∀ x ∈ R i, ∀ y ∈ R j, w x = w y := by
    have go (k : ℕ) : ∀ m : Fin p, m.val = k → i ≤ m →
        ∀ x ∈ R i, ∀ y ∈ R m, w x = w y := by
      induction k with
      | zero =>
        intro m eq le
        rw [show m = i by omega]
        exact within i
      | succ k ih =>
        intro m eq le
        by_cases same : i = m
        · rw [← same]
          exact within i
        let a : Fin p := ⟨k,by omega⟩
        have less : i ≤ a := by change i.val ≤ k; omega
        obtain ⟨z,hl,hr⟩ := touch a m eq.symm
        intro x hx y hy
        exact (ih a rfl less x hx z hl).trans (within _ z hr y hy)
    exact go _ j rfl le
  intro x hx y hy
  obtain ⟨i,xi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨j,yj⟩ := Set.mem_iUnion.mp hy
  rcases le_total i j with le | le
  · exact earlier i j le x xi y yj
  exact (earlier j i le y yj x xi).symm

theorem crissCross :
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V : Type} (a b : M → V) (p : ℕ) (R C : Fin p → Set V) (F : Requests p → Set V),
      (∀ i, Tied a b Set.univ (R i)) → (∀ i, Tied a b Set.univ (C i)) →
      Pairwise (fun i j ↦ Disjoint (R i) (R j)) → Pairwise (fun i j ↦ Disjoint (C i) (C j)) →
      (∀ i j, Disjoint (R i) (C j)) → Pairwise (fun i j ↦ Disjoint (F i) (F j)) →
      (∀ i, Contacts a b (F i) (R i.1) (C i.2)) →
      (∀ i j, i.1 ≠ j → Disjoint (F i) (R j)) →
      (∀ i j, i.2 ≠ j → Disjoint (F i) (C j)) →
        HasMinor (graph a b) (Clique.gradient p) := by
  intro M V a b p R C F rowT colT rows cols sep boxes connects rowMiss colMiss
  let U (i) := (F (i,i) ∪ R i) ∪ C i
  have held (i) : Tied a b Set.univ (U i) := by
    obtain ⟨t,hr,z,hz,hc⟩ := connects (i,i)
    exact (t.merge (rowT i) hr).merge (colT i) ⟨z,.inl hz,hc⟩
  apply joinClique a b p U F held
  · intro i j diff
    have ne : (i,i) ≠ (j,j) := fun e ↦ diff (congrArg Prod.fst e)
    simp only [U,Set.disjoint_union_left,Set.disjoint_union_right]
    exact ⟨⟨⟨⟨boxes ne,(rowMiss (j,j) _ diff.symm).symm⟩,(colMiss (j,j) _ diff.symm).symm⟩,
      ⟨⟨rowMiss (i,i) _ diff,rows diff⟩,(sep j i).symm⟩⟩,
      ⟨⟨colMiss (i,i) _ diff,sep i j⟩,cols diff⟩⟩
  · intro i
    obtain ⟨t,⟨x,hx,hr⟩,y,hy,hc⟩ := connects i
    exact ⟨t,⟨x,hx,.inl (.inr hr)⟩,y,hy,.inr hc⟩
  · exact boxes
  intro i j dr dc
  have ne : i ≠ (j,j) := fun e ↦ dr (congrArg Prod.fst e)
  exact Set.disjoint_union_right.mpr
    ⟨Set.disjoint_union_right.mpr ⟨boxes ne,rowMiss i j dr⟩,colMiss i j dc⟩

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Joining local fans into corridors for a subcubic model -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open scoped Classical

private theorem across {M V : Type} {a b : M → V} {X : Set M}
    {S T : Set V} {u v : V} (hs : Tied a b X S) (ht : Tied a b X T)
    (hu : u ∈ S) (hv : v ∈ T) (adj : Adj a b X u v) : Tied a b X (S ∪ T) := by
  intro w step
  have left := hs w fun i hi j hj ↦ step i (.inl hi) j (.inl hj)
  have right := ht w fun i hi j hj ↦ step i (.inr hi) j (.inr hj)
  have bridge := step u (.inl hu) v (.inr hv) adj
  have same : ∀ i ∈ S ∪ T, w i = w v := by
    rintro i (hi|hi)
    · exact (left i hi u hu).trans bridge
    exact right i hi v hv
  exact fun i hi j hj ↦ (same i hi).trans (same j hj).symm

theorem corridors_of_arms (arms : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid Wall in
    ∀ {M V E : Type} [Fintype E] (a b : M → V) (X : Set M) (S : Set V) (p : E → V),
      Tied a b X S → S.Nonempty → (∀ i, p i ∈ S) → Nat.card E ≤ 3 → ∃ o A, Fan a b X S p o A)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid Wall in
    ∀ {M V E H : Type} [Fintype E] (a b : M → V) (X : Set M) (l r : E → H)
      (R : H → Set V), ThinGraph l r → Model a b X l r R →
        ∃ o C, Corridor a b X l r o C := by
  intro M V E H _ a b X l r R thin model
  choose u hu v hv edge using model.crosses
  let I (h : H) := {i | l i = h ∨ r i = h}
  let p (h : H) (i : I h) := if l i.val = h then u i.val else v i.val
  have inside (h : H) (i : I h) : p h i ∈ R h := by
    obtain ⟨i,hi⟩ := i
    change (if l i = h then u i else v i) ∈ R h
    split
    · next eq => rw [← eq]; exact hu _
    next ne => exact (hi.resolve_left ne) ▸ hv i
  have degree (h : H) : Nat.card ↥(I h) ≤ 3 := by
    rw [Nat.card_coe_set_eq]
    exact thin.2 h
  choose o A fan using fun h ↦
    arms a b X (R h) (p h) (model.tied h) (model.live h) (inside h) (degree h)
  let C (i : E) := A (l i) ⟨i,.inl rfl⟩ ∪ A (r i) ⟨i,.inr rfl⟩
  have part (i : E) (x : V) (hx : x ∈ C i) :
      ∃ h, ∃ hi : i ∈ I h, x ∈ A h ⟨i,hi⟩ := by
    rcases hx with left|right
    · exact ⟨l i,.inl rfl,left⟩
    exact ⟨r i,.inr rfl,right⟩
  refine ⟨o,C,?_,?_,?_,?_⟩
  · intro h k eq
    exact model.apart h k (o h) (fan h).1 (eq.symm ▸ (fan k).1)
  · intro i
    obtain ⟨_,ol,ul,tl⟩ := (fan (l i)).2.1 ⟨i,.inl rfl⟩
    obtain ⟨_,orr,vr,tr⟩ := (fan (r i)).2.1 ⟨i,.inr rfl⟩
    refine ⟨.inl ol,.inr orr,across tl tr ?_ ?_ (edge i)⟩
    · simpa [p] using ul
    simpa [p,thin.1 i] using vr
  · intro i h hit
    obtain ⟨k,hk,mem⟩ := part i (o h) hit
    have eq := model.apart k h (o h) (((fan k).2.1 ⟨i,hk⟩).1 mem) (fan h).1
    subst k
    exact hk
  intro i j ne x xi xj
  obtain ⟨h,hi,first⟩ := part i x xi
  obtain ⟨k,hj,second⟩ := part j x xj
  have eq := model.apart h k x (((fan h).2.1 ⟨i,hi⟩).1 first) (((fan k).2.1 ⟨j,hj⟩).1 second)
  subst k
  exact ⟨h,((fan h).2.2 ⟨i,hi⟩ ⟨j,hj⟩
    (fun e ↦ ne (congrArg Subtype.val e)) x first second).symm⟩

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # A wide graphic projection contains a wall on its original vertices and edges -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}

theorem fork :
    ∀ {M V : Type} (a b : M → V) (X : Set M) (S : Set V) (p : Fin 3 → V),
      Tied a b X S → (∀ i, p i ∈ S) → ∃ o A, Fan a b X S p o A := fork_of_travel travel traceWalk

theorem arms :
    ∀ {M V E : Type} [Fintype E] (a b : M → V) (X : Set M) (S : Set V) (p : E → V),
      Tied a b X S → S.Nonempty → (∀ i, p i ∈ S) → Nat.card E ≤ 3 → ∃ o A, Fan a b X S p o A := arms_of_fork fork

theorem corridors :
    ∀ {M V E H : Type} [Fintype E] (a b : M → V) (X : Set M) (l r : E → H)
      (R : H → Set V), ThinGraph l r → Model a b X l r R →
        ∃ o C, Corridor a b X l r o C := corridors_of_arms arms

theorem realize :
    ∀ {M V E H : Type} (a b : M → V) (X : Set M) (l r : E → H) (o : H → V) (C : E → Set V),
      BoxGrid.Distinct l r → Corridor a b X l r o C → Nonempty (Mapping a b X l r) := realize_of_edges travel edges

theorem extract :
    ∀ s, ∃ w, ∀ {M V : Type} [Fintype M] [Fintype V] (a b : M → V) (X : Set M),
      w < branchWidth (project (graph a b) X) → Nonempty (Mapping a b X (lo s) (hi s)) := by
  intro s
  obtain ⟨w,model⟩ := wallModel s
  refine ⟨w,?_⟩
  intro M V _ _ a b X wide
  obtain ⟨R,hr⟩ := model a b X wide
  obtain ⟨simple,thin⟩ := simpleWall s
  obtain ⟨o,C,chosen⟩ := corridors a b X _ _ R thin hr
  exact realize a b X _ _ o C simple chosen

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # A linked edge set cannot pass through two disjoint zones -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Relations
open scoped Classical

private theorem boundary_hit {M V : Type} {a b : M → V} {X B : Set M} {D A P : Set V}
    (zone : Zone a b X D A P) (link : Linked a b B D)
    {u v : V} (hu : u ∈ vertices a b B) (inside : u ∈ A)
    (hv : v ∈ vertices a b B) (away : v ∉ D) (outside : v ∉ A) :
    ∃ w ∈ vertices a b X ∩ vertices a b B, w ∈ A := by
  by_contra! miss
  have off (w : V) (hw : w ∈ vertices a b B) : w ∉ P :=
    fun h ↦ miss w ⟨zone.onDisk h,hw⟩ (zone.boundary h)
  let f : Bits V := A.indicator (fun _ ↦ 1)
  have step (e : M) (he : e ∈ B) (left : a e ∉ D) (right : b e ∉ D) :
      f (a e) = f (b e) := by
    have same : a e ∈ A ↔ b e ∈ A := by
      constructor
      · intro ha
        exact (zone.exit e (.inl ⟨ha,off _ (.inl ⟨e,he,rfl⟩)⟩)).2.resolve_right right
      intro hb
      exact (zone.exit e (.inr ⟨hb,off _ (.inr ⟨e,he,rfl⟩)⟩)).1.resolve_right left
    by_cases ha : a e ∈ A
    · simp [f,ha,same.mp ha]
    simp [f,ha,mt same.mpr ha]
  have eq := link f step u hu (Set.disjoint_left.mp zone.clear inside) v hv away
  simp [f,inside,outside] at eq

theorem miss :
    open Finset Matrix Module Binary Function Cap Saturation in
    open WallRegion Clique Compass in
    ∀ {M V : Type} (a b : M → V) (X B : Set M) (D : Set V)
      (A P : Fin 2 → Set V), (∀ i, Zone a b X D (A i) (P i)) →
      Disjoint (A 0) (A 1) → Linked a b B D →
      (vertices a b X ∩ vertices a b B).Subsingleton →
      ∃ i, Disjoint (A i) (vertices a b B) := by
  intro M V a b X B D A P zones dis link joint
  by_cases left : Disjoint (A 0) (vertices a b B)
  · exact ⟨0,left⟩
  by_cases right : Disjoint (A 1) (vertices a b B)
  · exact ⟨1,right⟩
  obtain ⟨u,hu,ub⟩ := Set.not_disjoint_iff.mp left
  obtain ⟨v,hv,vb⟩ := Set.not_disjoint_iff.mp right
  obtain ⟨p,hp,pa⟩ := boundary_hit (zones 0) link ub hu vb
    (Set.disjoint_left.mp (zones 1).clear hv) (Set.disjoint_right.mp dis hv)
  obtain ⟨q,hq,qa⟩ := boundary_hit (zones 1) link vb hv ub
    (Set.disjoint_left.mp (zones 0).clear hu) (Set.disjoint_left.mp dis hu)
  exact (Set.disjoint_left.mp dis pa (joint hq hp ▸ qa)).elim

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # A surviving band rules out peripheral edges in one region -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

theorem crossing :
    ∀ {M V : Type} (a b : M → V) (I O B : Set M),
      Live (graph a b) → Together (graph a b) Set.univ Set.univ →
      Disjoint I O → I ∪ O = Bᶜ → Splits (graph a b) I O →
      vertices a b I ∩ vertices a b O ⊆ vertices a b B := crossing_of_robust robust

theorem bypass_of_miss (away : (
    ∀ {M V : Type} (a b : M → V) (X B : Set M) (D : Set V)
      (A P : Fin 2 → Set V), (∀ i, Zone a b X D (A i) (P i)) →
      Disjoint (A 0) (A 1) → Linked a b B D →
      (vertices a b X ∩ vertices a b B).Subsingleton →
      ∃ i, Disjoint (A i) (vertices a b B))) (safe : (
    ∀ {M V : Type} (a b : M → V) (X B J : Set M) (D A P : Set V),
      Live (graph a b) → Together (graph a b) Set.univ Set.univ →
      Zone a b X D A P → Separates (graph a b) X B J → Disjoint A (vertices a b B) →
        Disjoint A (vertices a b J))) :
    ∀ {M V : Type} [Fintype M] [Fintype V] (a b : M → V) (J : Set M) (n w : ℕ)
      (R : Bands (graph a b) J n w) (D : Set V) (A P : Fin 2 → Set V),
      D.ncard * D.ncard < n → (∀ i, Zone a b R.disk D (A i) (P i)) →
      Disjoint (A 0) (A 1) → ∃ i, Disjoint (A i) (vertices a b J) := by
  intro M V _ _ a b J n w R D A P small zone dis
  have connect {X : Set M} (tied : Together (graph a b) X X) :
      Linked a b X ∅ := robust a b X tied _ (by simp)
  have pairs (i j) (ne : i ≠ j) :
      (vertices a b (R.belt i) ∩ vertices a b (R.belt j)).Subsingleton :=
    joint a b _ _ (connect (R.linked i)) (connect (R.linked j)) (R.paired i j ne)
  obtain ⟨i,one⟩ := survives n (fun i ↦ vertices a b (R.belt i)) D small pairs
  have joined := robust a b _ (R.linked i) _ one
  have shared := joint a b _ _ (connect R.joins) (connect (R.linked i)) (R.apart i)
  obtain ⟨k,out⟩ := away a b _ _ D A P zone dis joined shared
  exact ⟨k,safe a b _ _ _ _ _ _ R.live R.whole (zone k) (R.split i) out⟩

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # A zone missing a separating band stays on its inner side -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

private theorem vertices_mono {M V : Type} {a b : M → V} {X Y : Set M} (sub : X ⊆ Y) :
    vertices a b X ⊆ vertices a b Y :=
  Set.union_subset_union (Set.image_mono sub) (Set.image_mono sub)

theorem avoid_of_crossing (cross : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    ∀ {M V : Type} (a b : M → V) (I O B : Set M),
      Live (graph a b) → Together (graph a b) Set.univ Set.univ →
      Disjoint I O → I ∪ O = Bᶜ → Splits (graph a b) I O →
      vertices a b I ∩ vertices a b O ⊆ vertices a b B)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    ∀ {M V : Type} (a b : M → V) (X B J : Set M) (D A P : Set V),
      Live (graph a b) → Together (graph a b) Set.univ Set.univ →
      Zone a b X D A P → Separates (graph a b) X B J → Disjoint A (vertices a b B) →
        Disjoint A (vertices a b J) := by
  rintro M V a b X B J D A P live whole zone ⟨I,O,dis,eq,inner,outer,split⟩ miss
  have cut := cross a b I O B live whole dis eq split
  have away {v} (hv : v ∈ A) (ho : v ∈ vertices a b O) : v ∉ vertices a b I :=
    fun hi ↦ Set.disjoint_left.mp miss hv (cut ⟨hi,ho⟩)
  have inside : A ⊆ vertices a b I := by
    apply zone.tied _ (zone.onDisk.trans (vertices_mono inner))
    intro e ha hb
    have side : e ∈ I ∪ O := by
      rw [eq]
      exact fun h ↦ Set.disjoint_left.mp miss ha (.inl ⟨e,h,rfl⟩)
    rcases side with h | h
    · exact ⟨fun _ ↦ .inr ⟨e,h,rfl⟩,fun _ ↦ .inl ⟨e,h,rfl⟩⟩
    exact iff_of_false (away ha (.inl ⟨e,h,rfl⟩)) (away hb (.inr ⟨e,h,rfl⟩))
  exact Set.disjoint_left.mpr fun _ hv hj ↦ away hv (vertices_mono outer hj) (inside hv)

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # Recursively cutting off a pair of terminals -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

theorem matchMarks_of_halve (split : (
    ∀ {M V : Type} [Fintype V] (a b : M → V) (X : Set M) (S A : Set V) (d k : ℕ),
      degree a b X d → Tied a b X S → A ⊆ S → 1 ≤ k → (d+2)*k ≤ A.ncard →
      ∃ P Q : Set V, P ⊆ S ∧ Q ⊆ S ∧ Disjoint P Q ∧ Tied a b X P ∧ Tied a b X Q ∧
        k ≤ (P ∩ A).ncard ∧ k ≤ (Q ∩ A).ncard)) :
    ∀ {M V : Type} [Fintype V] (a b : M → V) (X : Set M) (S A : Set V) (d n : ℕ),
      degree a b X d → Tied a b X S → A ⊆ S → quota d n ≤ A.ncard →
      ∃ P : Fin n → Set V, Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
        ∀ i, P i ⊆ S ∧ Tied a b X (P i) ∧ 2 ≤ (P i ∩ A).ncard := by
  intro M V _ a b X S A d n low connected sub many
  induction n generalizing S A with
  | zero =>
    exact ⟨Fin.elim0,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    have enough : 2 ≤ quota d n := Nat.le_mul_of_pos_right _ (by positivity)
    have large : (d+2)*quota d n ≤ A.ncard := by
      unfold quota at many ⊢
      rw [pow_succ] at many
      convert many using 1
      ring
    obtain ⟨P,Q,left,right,apart,hp,hq,mp,mq⟩ :=
      split a b X S A d _ low connected sub (by omega) large
    obtain ⟨R,disj,info⟩ := ih Q (Q ∩ A) hq Set.inter_subset_left mq
    refine ⟨Fin.cons P R,?_,?_⟩
    · intro i j ne
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (ne rfl).elim
      · rename_i j
        simpa using apart.mono_right (info j).1
      · rename_i i
        simpa using apart.symm.mono_left (info i).1
      rename_i i j
      simpa using disj (show i ≠ j from fun e ↦ ne (congrArg Fin.succ e))
    intro i
    cases i using Fin.cases with
    | zero => simpa using And.intro left (And.intro hp (enough.trans mp))
    | succ i =>
      obtain ⟨incl,tied,marks⟩ := info i
      simp only [Fin.cons_succ]
      exact ⟨incl.trans right,tied,marks.trans
        (Set.ncard_le_ncard (fun _ h ↦ ⟨h.1,h.2.2⟩))⟩

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Coordinates and the interior of a translated patch -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Wall Tracks

theorem patchRead :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
      (i j g : ℕ) (z : Tracks.Mark W.d), W.nodes z ∈ patch W i j g ↔
      i < col (owner W.d z) ∧ col (owner W.d z) ≤ i+2*g ∧
      j < row (owner W.d z) ∧ row (owner W.d z) ≤ j+g := by
  intro M V a b X h W i j g z
  constructor
  · rintro ⟨w,inside,eq⟩
    obtain rfl := W.vertices eq
    exact inside
  exact fun inside ↦ ⟨z,inside,rfl⟩

theorem coordinates :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h g i j : ℕ) (W : Drawing a b X h)
      (R : Drawing a b X g), Aligned W R i j →
        (∀ x y, R.nodes x = W.nodes y →
          col (owner W.d y) = i + col (owner R.d x) ∧
          row (owner W.d y) = j + row (owner R.d x)) ∧
        Set.range R.nodes ⊆ patch W i j g ∧
        (∀ z, i+2 ≤ col (owner W.d z) → col (owner W.d z)+1 < i+2*g →
          j+2 ≤ row (owner W.d z) → row (owner W.d z)+1 < j+g →
            W.nodes z ∈ Set.range R.nodes) := by
  intro M V a b X h g i j W R aligned
  have read (x y) (eq : R.nodes x = W.nodes y) :
      col (owner W.d y) = i + col (owner R.d x) ∧
      row (owner W.d y) = j + row (owner R.d x) := by
    rcases x with u|⟨e,k⟩
    · obtain ⟨v,c,r,same⟩ := aligned.sites u
      rw [W.vertices (eq.symm.trans same)]
      exact ⟨c,r⟩
    obtain ⟨f,c,r,_,_,same⟩ := aligned.links e
    obtain ⟨t,hit⟩ := same k
    rw [W.vertices (eq.symm.trans hit)]
    exact ⟨c,r⟩
  refine ⟨read,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨y,eq⟩ := aligned.sub (Set.mem_range_self x)
    obtain ⟨c,r⟩ := read x y eq.symm
    rw [← eq,patchRead,c,r]
    have bounds := (wallPoints g).1 (owner R.d x)
    unfold Point at bounds
    omega
  obtain ⟨p,l,placed,nodes,_⟩ := aligned.copy
  obtain ⟨sites,links⟩ := WallRegion.fill h g i j p l placed
  rintro (v|⟨e,k⟩) low high bot top <;>
    simp only [owner,Sum.elim_inl,Sum.elim_inr,id_eq] at low high bot top <;>
    rw [nodes]
  · obtain ⟨u,rfl⟩ := sites v low (by omega) bot (by omega)
    exact ⟨.inl u,rfl⟩
  have near := (wallSteps h _ _).mp ⟨e,rfl,rfl⟩
  have inside : e ∈ Set.range l := by
    apply links
    · exact sites _ low (by omega) bot (by omega)
    apply sites <;> omega
  obtain ⟨f,rfl⟩ := inside
  exact ⟨.inr ⟨f,k⟩,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # A good test in a protected array -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Tracks

private theorem sameLine {p d w : ℕ} {x : Fin p → ℕ} (line : Lineup x w)
    {i j : Fin p} {u v : ℕ} (left : x i + d < u) (right : u ≤ x i + w)
    (left' : x j + d < v) (right' : v ≤ x j + w) (near : close d u v) : i = j := by
  unfold close at near
  rcases lt_trichotomy i j with lt | eq | lt
  · have := line.1 i j lt
    omega
  · exact eq
  have := line.1 j i lt
  omega

theorem findTest_of_array (crossing : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h g : ℕ) (W : Drawing a b X h)
      (R : Drawing a b X g) (B D : Set V) (d x y w i j : ℕ),
      Fit h x y w i j g d → Aligned W R i j → Secure W B D d → Set.range R.nodes ⊆ B →
      ¬ Good W R D → Tile W (vents W D (Set.range R.nodes)) x y w)) (exclude : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
      (p w : ℕ) (x y : Fin p → ℕ) (E : Requests p → Set V),
      Lineup x w → Lineup y w → Pairwise (fun i j ↦ Disjoint (E i) (E j)) →
      (∀ i : Requests p, Square h (x i.2) (y i.1) w ∧ x i.2+w+4 < 2*h ∧
        y i.1+w+4 < h ∧ Tile W (E i) (x i.2) (y i.1) w) →
          HasMinor (graph a b) (Clique.gradient p))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    ∀ {M V : Type} [Fintype M] (a b : M → V) (X : Set M) (h g : ℕ)
      (W : Drawing a b X h) (D : Set V) (p d t l w : ℕ) (x y : Fin p → ℕ),
      DeviceClique.Lacks p (graph a b) → Secure W (patch W t t l) D d →
      t+l < h → TestArray h g d t l w x y →
        ∃ (i : Fin p) (R : Drawing a b X g), Good W R D ∧ Stays W R ∧
          Set.range R.nodes ⊆ Set.range W.nodes ∧
          ∀ z, W.nodes z ∈ Set.range R.nodes → y i < row (owner W.d z) ∧
            row (owner W.d z) ≤ y i + w := by
  intro M V _ a b X h g W D p d t l w x y lacks secure room arr
  have place (k : Requests p) :
      ∃ R : Drawing a b X g, Aligned W R (x k.2 + 8 + d) (y k.1 + 8 + d) := by
    have fit := arr.fits k.1 k.2
    have bx := fit.bigX
    have by' := fit.bigY
    have cx := arr.coverX k.2
    have cy := arr.coverY k.1
    exact translate a b X h W g _ _ fit.high fit.odd (by omega) (by omega) (by omega)
      (by omega) fit.parity
  choose R aligned using place
  have bounds (k : Requests p) (z : Tracks.Mark W.d)
      (hz : W.nodes z ∈ Set.range (R k).nodes) :
      x k.2 + d < col (owner W.d z) ∧ col (owner W.d z) ≤ x k.2 + w ∧
      y k.1 + d < row (owner W.d z) ∧ row (owner W.d z) ≤ y k.1 + w := by
    have inside := (coordinates a b X h g _ _ W (R k) (aligned k)).2.1 hz
    rw [patchRead] at inside
    have bx := (arr.fits k.1 k.2).bigX
    have by' := (arr.fits k.1 k.2).bigY
    omega
  have covered (k : Requests p) : Set.range (R k).nodes ⊆ patch W t t l := by
    intro v hv
    obtain ⟨z, rfl⟩ := (aligned k).sub hv
    have bnd := bounds k z hv
    have cx := arr.coverX k.2
    have cy := arr.coverY k.1
    rw [patchRead]
    omega
  by_cases some : ∃ k, Good W (R k) D
  · obtain ⟨k, good⟩ := some
    refine ⟨k.1, R k, good, (aligned k).stays, (aligned k).sub, ?_⟩
    intro z hz
    have := bounds k z hz
    omega
  let E (k : Requests p) := vents W D (Set.range (R k).nodes)
  exfalso
  apply lacks.1
  apply exclude a b X h W p w x y E arr.horizontal arr.vertical
  · intro i j diff
    apply ventGap a b X h W _ D _ _ d secure (covered i) (covered j) (aligned i).sub (aligned j).sub
    intro u v hu hv near
    obtain ⟨ui, ui', vi, vi'⟩ := bounds i u hu
    obtain ⟨uj, uj', vj, vj'⟩ := bounds j v hv
    exact diff (Prod.ext (sameLine arr.vertical vi vi' vj vj' near.2)
      (sameLine arr.horizontal ui ui' uj uj' near.1))
  intro k
  have cx := arr.coverX k.2
  have cy := arr.coverY k.1
  have fit := arr.fits k.1 k.2
  exact ⟨fit.toSquare, by omega, by omega, crossing a b X h g W (R k) _ D d _ _ _ _ _
    fit (aligned k) secure (covered k) (fun good ↦ some ⟨k, good⟩)⟩

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # Connectivity of interior wall rectangles at least two columns wide -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Tracks Wall

theorem atSite (h x y : ℕ) (left : 2 ≤ x) (right : x < 2*h) (low : 2 ≤ y) (high : y < h) :
    ∃ v : Site h, col v = x ∧ row v = y := by
  apply (wallPoints h).2.1
  unfold Point
  omega

theorem rectConnected :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    ∀ h l u y z, 2 ≤ l → l < u → u < 2*h → 2 ≤ y → y ≤ z → z < h →
      BoxGrid.Tied (lo h) (hi h) (rect h l u y z) := by
  intro h l u y z left width right low height high w step
  let S := rect h l u y z
  have horizontal (v t : Site h) (hv : v ∈ S) (ht : t ∈ S) (eq : row v = row t) :
      w v = w t := by
    apply wallLine h v t S w eq _ step
    intro p hp below above
    simp only [S,rect,Perimeter.box,Set.mem_ofPred_eq] at hv ht ⊢
    omega
  have site (i j : ℕ) (li : l ≤ i) (iu : i ≤ u) (yj : y ≤ j) (jz : j ≤ z) :
      ∃ v ∈ S, col v = i ∧ row v = j := by
    obtain ⟨v,c,r⟩ := atSite h i j (left.trans li) (iu.trans_lt right)
      (low.trans yj) (jz.trans_lt high)
    exact ⟨v,⟨by omega,by omega,by omega,by omega⟩,c,r⟩
  obtain ⟨o,ho,_,base⟩ := site l y le_rfl width.le le_rfl height
  have reach (j : ℕ) (yj : y ≤ j) (jz : j ≤ z) :
      ∀ v ∈ S, row v = j → w o = w v := by
    induction j, yj using Nat.le_induction with
    | base =>
      intro v hv r
      exact horizontal o v ho hv (base.trans r.symm)
    | succ j yj ih =>
      intro v hv r
      have parity : ∃ i, l ≤ i ∧ i ≤ u ∧ (i+j)%2 = 1 := by
        by_cases odd : (l+j)%2 = 1
        · exact ⟨l,le_rfl,width.le,odd⟩
        exact ⟨l+1,by omega,width,by omega⟩
      obtain ⟨i,li,iu,odd⟩ := parity
      obtain ⟨p,hp,cp,rp⟩ := site i j li iu yj (by omega)
      obtain ⟨q,hq,cq,rq⟩ := site i (j+1) li iu (by omega) jz
      obtain ⟨e,a,b⟩ := (wallSteps h p q).mpr (.inr ⟨cp.trans cq.symm,by omega,by omega⟩)
      have vertical := step e (a.symm ▸ hp) (b.symm ▸ hq)
      rw [a,b] at vertical
      exact (ih (by omega) p hp rp).trans (vertical.trans (horizontal q v hq hv (rq.trans r.symm)))
  intro v hv t ht
  exact (reach _ hv.2.2.1 hv.2.2.2 v hv rfl).symm.trans (reach _ ht.2.2.1 ht.2.2.2 t ht rfl)

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # Extending the two strands of a tile and reaching adjacent tiles -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Tracks Wall

variable {M V : Type} {a b : M → V} {X : Set M} {h : ℕ} {W : Drawing a b X h}

private theorem cloth_owner {S : Set (Site h)} {z : Tracks.Mark W.d}
    (mem : W.nodes z ∈ cloth W S) : owner W.d z ∈ S := by
  apply ((anchorRead a b X h W z).2 S).1.mp mem
  cases z with
  | inl => rfl
  | inr => exact .inl rfl

private theorem cloth_site {S : Set (Site h)} {v : Site h} (mem : v ∈ S) :
    W.nodes (.inl v) ∈ cloth W S := ⟨.inl v,mem,rfl⟩

theorem extendTile :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
      (E : Set V) (x y w : ℕ), Square h x y w → x+w+4 < 2*h → y+w+4 < h →
      Tile W E x y w → ∃ A B F, Cell W E x y w A B F := by
  rintro M V a b X h W E x y w ⟨left,top,right,bottom,wide⟩ farX farY
    ⟨H,K,dis,horiz,vert⟩
  let G := cloth W (gapH h x y w)
  let J := cloth W (gapV h x y w)
  let F := cloth W (rect h x (x+w) y (y+w))
  have tg : Tied a b Set.univ G :=
    (clothTied a b X h W _ (by unfold gapH; apply rectConnected <;> omega)).1
  have tj : Tied a b Set.univ J :=
    (clothTied a b X h W _ (by unfold gapV; apply rectConnected <;> omega)).1
  have tf : Tied a b Set.univ F :=
    (clothTied a b X h W _ (by apply rectConnected <;> omega)).1
  obtain ⟨u,cu,hu⟩ := horiz.finish
  obtain ⟨v,rv,hv⟩ := vert.finish
  have lowU : laneH x y w u := horiz.within _ hu
  have lowV : laneV x y w v := vert.within _ hv
  unfold laneH at lowU
  unfold laneV at lowV
  have ug : W.nodes (.inl u) ∈ G := by
    apply cloth_site
    simp only [gapH,rect,Perimeter.box,Set.mem_ofPred_eq]
    omega
  have vj : W.nodes (.inl v) ∈ J := by
    apply cloth_site
    simp only [gapV,rect,Perimeter.box,Set.mem_ofPred_eq]
    omega
  have onF (p : Site h) (bounds : x ≤ col p ∧ col p ≤ x+w ∧ y ≤ row p ∧ row p ≤ y+w) :
      W.nodes (.inl p) ∈ F := cloth_site bounds
  refine ⟨H ∪ G,K ∪ J,F,?_,horiz.tied.merge tg ⟨_,hu,ug⟩,vert.tied.merge tj ⟨_,hv,vj⟩,
    ⟨tf,⟨_,onF u (by omega),.inl hu⟩,⟨_,onF v (by omega),.inl hv⟩⟩,
    Set.image_subset_range _ _,?_,fun _ hit ↦ cloth_owner hit,?_,?_,?_,?_,
    Set.subset_union_right,Set.subset_union_right⟩
  · apply Set.disjoint_left.mpr
    rintro p (ha|ha) (hb|hb)
    · exact Set.disjoint_left.mp dis ha hb
    · obtain ⟨z,rfl⟩ := Set.image_subset_range _ _ hb
      have h1 := horiz.within z ha
      have h2 := cloth_owner hb
      simp only [laneH,gapV,rect,Perimeter.box,Set.mem_ofPred_eq] at h1 h2
      omega
    · obtain ⟨z,rfl⟩ := Set.image_subset_range _ _ ha
      have h1 := cloth_owner ha
      have h2 := vert.within z hb
      simp only [laneV,gapH,rect,Perimeter.box,Set.mem_ofPred_eq] at h1 h2
      omega
    obtain ⟨z,rfl⟩ := Set.image_subset_range _ _ ha
    have h1 := cloth_owner ha
    have h2 := cloth_owner hb
    simp only [gapH,gapV,rect,Perimeter.box,Set.mem_ofPred_eq] at h1 h2
    omega
  · rintro p ((h1|h1)|(h1|h1))
    · exact horiz.uses h1
    · exact .inl (Set.image_subset_range _ _ h1)
    · exact vert.uses h1
    exact .inl (Set.image_subset_range _ _ h1)
  · rintro z (hit|hit)
    · have bounds := horiz.within z hit
      unfold laneH at bounds
      omega
    have bounds := cloth_owner hit
    simp only [gapH,rect,Perimeter.box,Set.mem_ofPred_eq] at bounds
    omega
  · rintro z (hit|hit)
    · have bounds := vert.within z hit
      unfold laneV at bounds
      omega
    have bounds := cloth_owner hit
    simp only [gapV,rect,Perimeter.box,Set.mem_ofPred_eq] at bounds
    omega
  · obtain ⟨p,c,hp⟩ := horiz.start
    exact ⟨p,c,.inl hp⟩
  obtain ⟨p,r,hp⟩ := vert.start
  exact ⟨p,r,.inl hp⟩

theorem neighbors :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
      (E E' : Set V) (x y u v w : ℕ) (A B F A' B' F' : Set V),
      Cell W E x y w A B F → Cell W E' u v w A' B' F' →
      (u = x+w+4 → v = y → (A ∩ A').Nonempty) ∧
      (v = y+w+4 → u = x → (B ∩ B').Nonempty) := by
  intro M V a b X h W E E' x y u v w A B F A' B' F' first next
  constructor
  · rintro rfl rfl
    obtain ⟨p,c,hp⟩ := next.firstH
    have bounds := next.rowSpan _ hp
    simp only [owner,Sum.elim_inl,id_eq] at bounds
    refine ⟨_,first.nextH (cloth_site ?_),hp⟩
    simp only [gapH,rect,Perimeter.box,Set.mem_ofPred_eq]
    omega
  rintro rfl rfl
  obtain ⟨p,r,hp⟩ := next.firstV
  have bounds := next.colSpan _ hp
  simp only [owner,Sum.elim_inl,id_eq] at bounds
  refine ⟨_,first.nextV (cloth_site ?_),hp⟩
  simp only [gapV,rect,Perimeter.box,Set.mem_ofPred_eq]
  omega

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # Separating one anchor inside a test from an anchor outside -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

structure Bar (S : Set (Site h)) (P : Site h → Prop) (f : Site h → ℕ)
    (l u : ℕ) : Prop where
  tied : BoxGrid.Tied (lo h) (hi h) S
  within : ∀ v ∈ S, P v
  start : ∃ v ∈ S, f v = l
  finish : ∃ v ∈ S, f v = u

structure Wings (S T : Set (Site h)) (P : Site h → Prop) (f : Site h → ℕ)
    (l u : ℕ) (v z : Site h) : Prop where
  first : BoxGrid.Tied (lo h) (hi h) S
  last : BoxGrid.Tied (lo h) (hi h) T
  within : ∀ v ∈ S ∪ T, P v
  start : ∃ v ∈ S ∪ T, f v = l
  finish : ∃ v ∈ S ∪ T, f v = u
  holds : (v ∈ S ∧ z ∈ T) ∨ (v ∈ T ∧ z ∈ S)

def AcrossH (x y w : ℕ) (v z : Site h) :=
  ∃ F S T, Disjoint F (S ∪ T) ∧ Bar F (sideH x y w) col x (x+w) ∧
    Wings S T (sideV x y w) row y (y+w) v z

def AcrossV (x y w : ℕ) (v z : Site h) :=
  ∃ F S T, Disjoint F (S ∪ T) ∧ Bar F (sideV x y w) row y (y+w) ∧
    Wings S T (sideH x y w) col x (x+w) v z

def middle (x y w : ℕ) (z : Site h) :=
  x+4 ≤ col z ∧ col z + 4 ≤ x+w ∧ y+4 ≤ row z ∧ row z + 4 ≤ y+w

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Lifting a bar and its two wings to disjoint strands -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Tracks GroupOptimization.DeltaModularIP.Shared.Wall

variable {M V : Type} {a b : M → V} {X : Set M} {h : ℕ}
    {W : Drawing a b X h} {E : Set V} {F S T : Set (Site h)}
    {P Q : Site h → Prop} {f : Site h → ℕ} {l u : ℕ}

private theorem barStrand (bar : Bar F P f l u) (relax : ∀ v, P v → Q v) :
    Strand W E Q f l u (cloth W F) := by
  have ends (k : ℕ) (hit : ∃ v ∈ F, f v = k) :
      ∃ v, f v = k ∧ W.nodes (.inl v) ∈ cloth W F := by
    obtain ⟨v, hv, eq⟩ := hit
    exact ⟨v, eq, .inl v, hv, rfl⟩
  refine ⟨(clothTied a b X h W F bar.tied).1,
    (Set.image_subset_range _ _).trans Set.subset_union_left, ?_,
    ends l bar.start, ends u bar.finish⟩
  intro m hm
  apply relax
  apply bar.within
  apply ((anchorRead a b X h W m).2 F).1.mp hm
  rcases m with v | ⟨i,j⟩
  · exact rfl
  exact Or.inl rfl

private theorem wingsStrand {v z : Site h} {m n : Tracks.Mark W.d} {J : Set V}
    (off : Disjoint E (Set.range W.nodes)) (av : anchorAt W m v) (az : anchorAt W n z)
    (tied : Tied a b Set.univ J) (jm : W.nodes m ∈ J) (jn : W.nodes n ∈ J)
    (sub : J ⊆ insert (W.nodes m) (insert (W.nodes n) E))
    (dis : Disjoint F (S ∪ T)) (wings : Wings S T P f l u v z)
    (relax : ∀ x y, far 1 x y → P y → Q x) :
    ∃ K, Disjoint (cloth W F) K ∧ Strand W E Q f l u K := by
  have pm (U : Set (Site h)) (hv : v ∈ U) : W.nodes m ∈ pad W U :=
    ((anchorRead a b X h W m).2 U).2.mpr ⟨v, av, hv⟩
  have pn (U : Set (Site h)) (hz : z ∈ U) : W.nodes n ∈ pad W U :=
    ((anchorRead a b X h W n).2 U).2.mpr ⟨z, az, hz⟩
  have hits : (J ∩ pad W S).Nonempty ∧ (J ∩ pad W T).Nonempty := by
    rcases wings.holds with ⟨vs, zt⟩ | ⟨vt, zs⟩
    · exact ⟨⟨_, jm, pm S vs⟩, ⟨_, jn, pn T zt⟩⟩
    exact ⟨⟨_, jn, pn S zs⟩, ⟨_, jm, pm T vt⟩⟩
  let K := J ∪ pad W S ∪ pad W T
  have conn : Tied a b Set.univ K := by
    obtain ⟨x, xj, xt⟩ := hits.2
    exact (tied.merge (clothTied a b X h W S wings.first).2 hits.1).merge
      (clothTied a b X h W T wings.last).2 ⟨x, .inl xj, xt⟩
  have mono (U : Set (Site h)) (inc : U ⊆ S ∪ T) : pad W U ⊆ pad W (S ∪ T) := by
    intro x hx
    obtain ⟨k, rfl⟩ := Set.image_subset_range _ _ hx
    obtain ⟨p, hp, pu⟩ := ((anchorRead a b X h W k).2 U).2.mp hx
    exact ((anchorRead a b X h W k).2 _).2.mpr ⟨p, hp, inc pu⟩
  have cover : K ⊆ pad W (S ∪ T) ∪ E := by
    rintro x ((xj | xs) | xt)
    · rcases sub xj with rfl | rfl | xe
      · exact .inl (pm _ (wings.holds.elim (fun p ↦ .inl p.1) (fun p ↦ .inr p.1)))
      · exact .inl (pn _ (wings.holds.elim (fun p ↦ .inr p.2) (fun p ↦ .inl p.2)))
      exact .inr xe
    · exact .inl (mono S Set.subset_union_left xs)
    exact .inl (mono T Set.subset_union_right xt)
  have ends (k : ℕ) (hit : ∃ x ∈ S ∪ T, f x = k) :
      ∃ x, f x = k ∧ W.nodes (.inl x) ∈ K := by
    obtain ⟨x, xs | xt, eq⟩ := hit
    · exact ⟨x, eq, .inl (.inr ⟨.inl x, xs, rfl⟩)⟩
    exact ⟨x, eq, .inr ⟨.inl x, xt, rfl⟩⟩
  refine ⟨K, ?_, conn, cover.trans (Set.union_subset_union (Set.image_subset_range _ _) le_rfl),
    ?_, ends l wings.start, ends u wings.finish⟩
  · apply Set.disjoint_left.mpr
    intro x hx hk
    rcases cover hk with p | e
    · exact Set.disjoint_left.mp (noTouch a b X h W _ _ dis) hx p
    exact Set.disjoint_left.mp off e (Set.image_subset_range _ _ hx)
  intro k hk
  have p := (cover hk).resolve_right (fun e ↦ Set.disjoint_left.mp off e (Set.mem_range_self _))
  obtain ⟨x, ax, hx⟩ := ((anchorRead a b X h W k).2 _).2.mp p
  exact relax _ _ ((anchorRead a b X h W k).1 x ax) (wings.within x hx)

theorem carryAcross :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
      (E : Set V) (x y w : ℕ) (v z : Site h) (m n : Tracks.Mark W.d)
      (J : Set V), Disjoint E (Set.range W.nodes) → anchorAt W m v → anchorAt W n z →
      Tied a b Set.univ J → W.nodes m ∈ J → W.nodes n ∈ J →
      J ⊆ insert (W.nodes m) (insert (W.nodes n) E) →
      AcrossH x y w v z ∨ AcrossV x y w v z → Tile W E x y w := by
  intro M V a b X h W E x y w v z m n J off av az tied jm jn sub across
  have hor (s t : Site h) (near : far 1 s t) (inside : sideH x y w t) : laneH x y w s := by
    unfold far within close at near
    unfold sideH at inside
    unfold laneH
    omega
  have vert (s t : Site h) (near : far 1 s t) (inside : sideV x y w t) : laneV x y w s := by
    unfold far within close at near
    unfold sideV at inside
    unfold laneV
    omega
  have self (s : Site h) : far 1 s s := by unfold far within close; omega
  rcases across with ⟨F, S, T, dis, bar, wings⟩ | ⟨F, S, T, dis, bar, wings⟩
  · obtain ⟨K, apart, vk⟩ := wingsStrand off av az tied jm jn sub dis wings vert
    exact ⟨_, K, apart, barStrand bar (fun s ↦ hor s s (self s)), vk⟩
  obtain ⟨K, apart, hk⟩ := wingsStrand off av az tied jm jn sub dis wings hor
  exact ⟨K, _, apart.symm, hk, barStrand bar (fun s ↦ vert s s (self s))⟩

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # Using a bridge that crosses the test perimeter -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

theorem barriers_of_cases (rows : (
    ∀ h x y w i j g d, Fit h x y w i j g d → ∀ v z : Site h,
      v ∈ centerBox h i j g → middle x y w z →
      (col z ≤ i ∨ i+2*g < col z ∨ row z ≤ j ∨ j+g < row z) →
        AcrossH x y w v z ∨ AcrossV x y w v z)) (corners : (
    ∀ h x y w i j g d, Fit h x y w i j g d → ∀ v z : Site h,
      v ∈ centerBox h i j g → middle x y w z →
      ((col z = i+1 ∧ row z = j+1) ∨ (col z = i+2*g ∧ row z = j+g)) →
        AcrossH x y w v z)) :
    ∀ h x y w i j g d, Fit h x y w i j g d → ∀ v z : Site h,
      v ∈ centerBox h i j g → middle x y w z → z ∉ test h i j g →
        AcrossH x y w v z ∨ AcrossV x y w v z := by
  intro h x y w i j g d fit v z inside middle off
  by_cases out : col z ≤ i ∨ i+2*g < col z ∨ row z ≤ j ∨ j+g < row z
  · exact rows h x y w i j g d fit v z inside middle out
  apply Or.inl
  apply corners h x y w i j g d fit v z inside middle
  simp only [test,Set.mem_ofPred_eq] at off
  omega

theorem useBridge {B : Set V} (W : Drawing a b X h) (hu : u ∈ B) (edge : bridge W D u v) :
    ∃ J, Tied a b Set.univ J ∧ u ∈ J ∧ v ∈ J ∧ J ⊆ insert u (insert v (vents W D B)) := by
  rcases edge with ⟨e,_,next⟩ | ⟨S,clear,connected,⟨l,hl,f⟩,r,hr,g⟩
  · have single : Tied a b Set.univ {v} := by
      rintro w _ a ha b hb
      rw [Set.mem_singleton_iff.mp ha,Set.mem_singleton_iff.mp hb]
    have step : Adj a b Set.univ u v := ⟨e,trivial,next⟩
    refine ⟨insert u {v},single.adjoin (show v ∈ ({v} : Set V) from rfl) step.flip,
      .inl rfl,.inr rfl,?_⟩
    exact Set.insert_subset (Set.mem_insert _ _) (Set.singleton_subset_iff.mpr (.inr (.inl rfl)))
  refine ⟨insert u (insert v S),(connected.adjoin hr g.flip).adjoin (.inr hl) f.flip,
    .inl rfl,.inr (.inl rfl),?_⟩
  exact Set.insert_subset_insert (Set.insert_subset_insert
    (fun _ hv ↦ ⟨S,clear,connected,hv,u,hu,l,hl,f⟩))

theorem escaping_of_barriers (split : (
    ∀ h x y w i j g d, Fit h x y w i j g d → ∀ v z : Site h,
      v ∈ centerBox h i j g → middle x y w z → z ∉ test h i j g →
        AcrossH x y w v z ∨ AcrossV x y w v z)) (carry : (
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
      (E : Set V) (x y w : ℕ) (v z : Site h) (m n : Tracks.Mark W.d)
      (J : Set V), Disjoint E (Set.range W.nodes) → anchorAt W m v → anchorAt W n z →
      Tied a b Set.univ J → W.nodes m ∈ J → W.nodes n ∈ J →
      J ⊆ insert (W.nodes m) (insert (W.nodes n) E) →
      AcrossH x y w v z ∨ AcrossV x y w v z → Tile W E x y w)) :
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h g : ℕ) (W : Drawing a b X h)
      (R : Drawing a b X g) (B D : Set V) (d x y w i j : ℕ),
      Fit h x y w i j g d → Aligned W R i j → Secure W B D d → Set.range R.nodes ⊆ B →
      ¬ Divides W R D → Tile W (vents W D (Set.range R.nodes)) x y w := by
  intro M V a b X h g W R B D d x y w i j fit aligned safe incl bad
  unfold Divides at bad
  push Not at bad
  obtain ⟨u,hu,_,⟨⟨n,rfl⟩,alive⟩,edge,outside⟩ := bad
  obtain ⟨m,rfl⟩ := aligned.sub hu.1
  have closeBy := safe.2 m (incl hu.1) n alive edge
  have first := coreAnchors a b X h g i j W R fit.high fit.odd aligned hu
  obtain ⟨v,lv,inside⟩ := ((anchorRead a b X h W m).2 _).2.mp first
  rw [testRange a b X h g i j W R fit.high fit.odd aligned,
    ((anchorRead a b X h W n).2 _).1] at outside
  push Not at outside
  obtain ⟨z,lz,off⟩ := outside
  have mid : middle x y w z := by
    have atLeft := (anchorRead a b X h W m).1 v lv
    have atRight := (anchorRead a b X h W n).1 z lz
    have := fit.smallX
    have := fit.smallY
    have := fit.bigX
    have := fit.bigY
    simp only [centerBox,rect,Perimeter.box,Set.mem_ofPred_eq] at inside
    unfold far within close at closeBy atLeft atRight
    unfold middle
    omega
  obtain ⟨J,tied,first,last,sub⟩ := useBridge W hu.1 edge
  exact carry a b X h W _ x y w v z m n J (vents_disjoint W D _) lv lz tied first last sub
    (split h x y w i j g d fit v z inside mid off)

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Straight bars separating two interior sites -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Tracks Wall

variable {h x y w : ℕ} {v z : Site h}

private theorem vertical_bar (sq : Square h x y w) (mv : middle x y w v)
    (mz : middle x y w z) (c : ℕ)
    (sep : (col v < c ∧ c+1 < col z) ∨ (col z < c ∧ c+1 < col v)) :
    AcrossV x y w v z := by
  obtain ⟨left,top,right,bottom,wide⟩ := sq
  unfold middle at mv mz
  refine ⟨rect h c (c+1) y (y+w),rect h x (c-1) (y+4) (y+w-4),
    rect h (c+2) (x+w) (y+4) (y+w-4),?_,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · apply Set.disjoint_left.mpr
    intro u hu hu'
    simp only [rect,Perimeter.box,Set.mem_ofPred_eq,Set.mem_union] at hu hu'
    omega
  · apply rectConnected <;> omega
  · intro u hu
    simp only [rect,Perimeter.box,Set.mem_ofPred_eq] at hu
    unfold sideV
    omega
  · obtain ⟨u,cu,ru⟩ := atSite h c y (by omega) (by omega) (by omega) (by omega)
    exact ⟨u,⟨by omega,by omega,by omega,by omega⟩,ru⟩
  · obtain ⟨u,cu,ru⟩ := atSite h c (y+w) (by omega) (by omega) (by omega) (by omega)
    exact ⟨u,⟨by omega,by omega,by omega,by omega⟩,ru⟩
  · apply rectConnected <;> omega
  · apply rectConnected <;> omega
  · intro u hu
    simp only [rect,Perimeter.box,Set.mem_ofPred_eq,Set.mem_union] at hu
    unfold sideH
    omega
  · obtain ⟨u,cu,ru⟩ := atSite h x (y+4) (by omega) (by omega) (by omega) (by omega)
    exact ⟨u,.inl ⟨by omega,by omega,by omega,by omega⟩,cu⟩
  · obtain ⟨u,cu,ru⟩ := atSite h (x+w) (y+4) (by omega) (by omega) (by omega) (by omega)
    exact ⟨u,.inr ⟨by omega,by omega,by omega,by omega⟩,cu⟩
  simp only [rect,Perimeter.box,Set.mem_ofPred_eq]
  omega

private theorem horizontal_bar (sq : Square h x y w) (mv : middle x y w v)
    (mz : middle x y w z) (c : ℕ)
    (sep : (row v < c ∧ c < row z) ∨ (row z < c ∧ c < row v)) :
    AcrossH x y w v z := by
  obtain ⟨left,top,right,bottom,wide⟩ := sq
  unfold middle at mv mz
  refine ⟨rect h x (x+w) c c,rect h (x+4) (x+w-4) y (c-1),
    rect h (x+4) (x+w-4) (c+1) (y+w),?_,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · apply Set.disjoint_left.mpr
    intro u hu hu'
    simp only [rect,Perimeter.box,Set.mem_ofPred_eq,Set.mem_union] at hu hu'
    omega
  · apply rectConnected <;> omega
  · intro u hu
    simp only [rect,Perimeter.box,Set.mem_ofPred_eq] at hu
    unfold sideH
    omega
  · obtain ⟨u,cu,ru⟩ := atSite h x c (by omega) (by omega) (by omega) (by omega)
    exact ⟨u,⟨by omega,by omega,by omega,by omega⟩,cu⟩
  · obtain ⟨u,cu,ru⟩ := atSite h (x+w) c (by omega) (by omega) (by omega) (by omega)
    exact ⟨u,⟨by omega,by omega,by omega,by omega⟩,cu⟩
  · apply rectConnected <;> omega
  · apply rectConnected <;> omega
  · intro u hu
    simp only [rect,Perimeter.box,Set.mem_ofPred_eq,Set.mem_union] at hu
    unfold sideV
    omega
  · obtain ⟨u,cu,ru⟩ := atSite h (x+4) y (by omega) (by omega) (by omega) (by omega)
    exact ⟨u,.inl ⟨by omega,by omega,by omega,by omega⟩,ru⟩
  · obtain ⟨u,cu,ru⟩ := atSite h (x+4) (y+w) (by omega) (by omega) (by omega) (by omega)
    exact ⟨u,.inr ⟨by omega,by omega,by omega,by omega⟩,ru⟩
  simp only [rect,Perimeter.box,Set.mem_ofPred_eq]
  omega

theorem straight :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    ∀ h x y w i j g d, Fit h x y w i j g d → ∀ v z : Site h,
      v ∈ centerBox h i j g → middle x y w z →
      (col z ≤ i ∨ i+2*g < col z ∨ row z ≤ j ∨ j+g < row z) →
        AcrossH x y w v z ∨ AcrossV x y w v z := by
  intro h x y w i j g d fit v z hv hz outside
  obtain ⟨sq,smallX,smallY,bigX,bigY,_,high,_⟩ := fit
  simp only [centerBox,rect,Perimeter.box,Set.mem_ofPred_eq] at hv
  have mv : middle x y w v := by unfold middle; omega
  rcases outside with left | right | top | bottom
  · exact .inr (vertical_bar sq mv hz (i+1) (by omega))
  · exact .inr (vertical_bar sq mv hz (i+2*g-1) (by omega))
  · exact .inl (horizontal_bar sq mv hz (j+1) (by omega))
  exact .inl (horizontal_bar sq mv hz (j+g) (by omega))

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # A horizontal barrier with one vertical step at an omitted corner -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open GroupOptimization.DeltaModularIP.Shared.Wall Tracks

/-- The two horizontal segments are joined by the wall link in column
`c` between rows `r` and `r+1`. -/
private theorem stepTied {h x y w c r : ℕ} (sq : Square h x y w)
    (left : x < c) (right : c < x+w) (top : y ≤ r) (bottom : r+1 ≤ y+w)
    (odd : (c+r)%2 = 1) :
    BoxGrid.Tied (lo h) (hi h)
      (rect h x c (r+1) (r+1) ∪ rect h c (x+w) r r) := by
  obtain ⟨xl, yt, xr, yb, _⟩ := sq
  obtain ⟨p, cp, rp⟩ := atSite h c r (by omega) (by omega) (by omega) (by omega)
  obtain ⟨q, cq, rq⟩ := atSite h c (r+1) (by omega) (by omega) (by omega) (by omega)
  have hp : p ∈ rect h c (x+w) r r := ⟨by omega, by omega, by omega, by omega⟩
  have hq : q ∈ rect h x c (r+1) (r+1) := ⟨by omega, by omega, by omega, by omega⟩
  obtain ⟨e, src, dst⟩ := (wallSteps h p q).mpr
    (.inr ⟨cp.trans cq.symm, by omega, by omega⟩)
  intro b eq
  have bridge : b p = b q := by
    rw [← src, ← dst]
    exact eq e (Or.inr (src.symm ▸ hp)) (Or.inl (dst.symm ▸ hq))
  have same (v) (hv : v ∈ rect h x c (r+1) (r+1) ∪ rect h c (x+w) r r) : b p = b v := by
    rcases hv with hv | hv
    · exact bridge.trans (rectConnected h x c (r+1) (r+1) xl left (by omega)
        (by omega) le_rfl (by omega) b (fun i a z ↦ eq i (.inl a) (.inl z)) q hq v hv)
    exact rectConnected h c (x+w) r r (by omega) right xr (by omega) le_rfl (by omega) b
      (fun i a z ↦ eq i (.inr a) (.inr z)) p hp v hv
  exact fun u hu v hv ↦ (same u hu).symm.trans (same v hv)

/-- Wings in opposite quadrants avoid both horizontal segments. -/
private theorem stepped {h x y w c r : ℕ} (sq : Square h x y w)
    (left : x+6 ≤ c) (right : c+6 ≤ x+w) (top : y+4 ≤ r) (bottom : r+5 ≤ y+w)
    (odd : (c+r)%2 = 1) (v z : Site h)
    (hold : (v ∈ rect h (x+4) (c-1) y r ∧ z ∈ rect h (c+1) (x+w-4) (r+1) (y+w)) ∨
      (v ∈ rect h (c+1) (x+w-4) (r+1) (y+w) ∧ z ∈ rect h (x+4) (c-1) y r)) :
    AcrossH x y w v z := by
  have tied := stepTied (c := c) (r := r) sq (by omega) (by omega) (by omega) (by omega) odd
  obtain ⟨xl, yt, xr, yb, _⟩ := sq
  refine ⟨_, _, _, ?_, ⟨tied, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, hold⟩⟩
  · apply Set.disjoint_left.mpr
    intro t ht hm
    simp only [Set.mem_union, rect, Perimeter.box, Set.mem_ofPred_eq] at ht hm
    omega
  · intro t ht
    simp only [Set.mem_union, rect, Perimeter.box, Set.mem_ofPred_eq] at ht
    unfold sideH
    omega
  · obtain ⟨t, a, b⟩ := atSite h x (r+1) xl (by omega) (by omega) (by omega)
    exact ⟨t, Or.inl ⟨by omega, by omega, by omega, by omega⟩, a⟩
  · obtain ⟨t, a, b⟩ := atSite h (x+w) r (by omega) xr (by omega) (by omega)
    exact ⟨t, Or.inr ⟨by omega, by omega, by omega, by omega⟩, a⟩
  · exact rectConnected h _ _ _ _ (by omega) (by omega) (by omega) yt (by omega) (by omega)
  · exact rectConnected h _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) yb
  · intro t ht
    simp only [Set.mem_union, rect, Perimeter.box, Set.mem_ofPred_eq] at ht
    unfold sideV
    omega
  · obtain ⟨t, a, b⟩ := atSite h (x+4) y (by omega) (by omega) yt (by omega)
    exact ⟨t, Or.inl ⟨by omega, by omega, by omega, by omega⟩, b⟩
  obtain ⟨t, a, b⟩ := atSite h (c+1) (y+w) (by omega) (by omega) (by omega) yb
  exact ⟨t, Or.inr ⟨by omega, by omega, by omega, by omega⟩, b⟩

theorem turned :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid in
    ∀ h x y w i j g d, Fit h x y w i j g d → ∀ v z : Site h,
      v ∈ centerBox h i j g → middle x y w z →
      ((col z = i+1 ∧ row z = j+1) ∨ (col z = i+2*g ∧ row z = j+g)) →
        AcrossH x y w v z := by
  intro h x y w i j g d fit v z hv _ corner
  obtain ⟨sq, sx, sy, bx, by', parity, high, odd⟩ := fit
  simp only [centerBox, rect, Perimeter.box, Set.mem_ofPred_eq] at hv
  rcases corner with tl | br
  · apply stepped (c := i+2) (r := j+1) sq (by omega) (by omega) (by omega) (by omega) (by omega)
    right
    simp only [rect, Perimeter.box, Set.mem_ofPred_eq]
    omega
  apply stepped (c := i+2*g-1) (r := j+g-1) sq (by omega) (by omega) (by omega) (by omega) (by omega)
  left
  simp only [rect, Perimeter.box, Set.mem_ofPred_eq]
  omega

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # Routing a prescribed partition of separated wall vertices -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Tracks Relations

theorem channel :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    ∀ {M V I J : Type} [Fintype I] [Fintype J] (a b : M → V) (X : Set M)
      (h : ℕ) (W : Drawing a b X h) (n : ℕ) (x : I → Tracks.Mark W.d) (f : I → J),
      Fintype.card I + Fintype.card J ≤ n → 2*margin n ≤ h → Clear W.d x (margin n) →
      ∃ A : J → Set V, Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
        (∀ j, A j ⊆ Set.range W.nodes ∧ Tied a b X (A j)) ∧
        ∀ i, W.nodes (x i) ∈ A (f i) := by
  intro M V I J _ _ a b X h W n x f small size clear
  have inj : Function.Injective x := by
    intro i j eq
    apply clear.2
    simp only [Function.comp_apply,eq,within,close]
    omega
  have deep : ∀ v ∈ Set.range x, inside (owner W.d v) (margin n) := by
    rintro _ ⟨i,rfl⟩
    exact clear.1 i
  have apart : Switch.Apart (owner W.d) (far (margin n)) (Set.range x) := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ near
    exact congrArg x (clear.2 i j near)
  obtain ⟨_,choose⟩ := wallMobile h n W.d _ size deep apart small x f inj Set.Subset.rfl
  obtain ⟨t,star,_,read⟩ := choose (fun _ ↦ true)
  refine ⟨fun j ↦ W.nodes '' (t ⁻¹' {some j}),?_,?_,fun i ↦ ⟨_,read i,rfl⟩⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,same⟩
    obtain rfl := W.vertices same
    exact ne (Option.some.inj ((show t v = some i from hu).symm.trans hv))
  intro j
  refine ⟨Set.image_subset_range _ _,?_⟩
  rintro w eq _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
  refine star.2.1 (some j) (w ∘ W.nodes) ?_ u hu v hv
  intro e he hf
  exact eq _ ⟨_,he,rfl⟩ _ ⟨_,hf,rfl⟩ ⟨_,W.sub e,W.reads e⟩

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # Restricting escape from one of many source blocks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem manySpans :
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V I : Type} [Fintype I] (a b : M → V) (X : Set M)
      (h : ℕ) (W : Drawing a b X h) (p : ℕ) (x : I × Bool → Tracks.Mark W.d) (S : I → Set V),
      p*p ≤ Fintype.card I → 2*spacing p ≤ h → Spans W x S (spacing p) →
      HasMinor (graph a b) (Clique.gradient p) := manySpans_of_channel channel joinClique

theorem matchMarks :
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V : Type} [Fintype V] (a b : M → V) (X : Set M) (S A : Set V) (d n : ℕ),
      degree a b X d → Tied a b X S → A ⊆ S → quota d n ≤ A.ncard →
      ∃ P : Fin n → Set V, Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
        ∀ i, P i ⊆ S ∧ Tied a b X (P i) ∧ 2 ≤ (P i ∩ A).ncard := matchMarks_of_halve halve

theorem escapeSpans :
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V I : Type} [Fintype V] [Fintype I] (a b : M → V) (X : Set M)
      (h : ℕ) (W : Drawing a b X h) (B : I → Set V) (A T : Set V) (Y : Set M)
      (d n r : ℕ), Blocks W B r → (∀ i, Disjoint (B i) (A ∪ T)) →
      Disjoint (Set.range W.nodes) (A ∪ T) → Disjoint A T →
      degree a b Y d → Tied a b Y T → quota d n ≤ Fintype.card I →
      FromBlocks a b B A T →
        ∃ (x : Fin n × Bool → Tracks.Mark W.d) (S : Fin n → Set V), Spans W x S r := escapeSpans_of_match matchMarks

theorem arrest :
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V I : Type} [Fintype M] [Fintype V] [Fintype I] (a b : M → V) (X : Set M)
      (h : ℕ) (W : Drawing a b X h) (B : I → Set V) (A T : Set V) (Y : Set M)
      (d p : ℕ), DeviceClique.Lacks p (graph a b) → 2*spacing p ≤ h →
      Blocks W B (spacing p) → Disjoint (Set.range W.nodes) (A ∪ T) → Disjoint A T →
      degree a b Y d → Tied a b Y T → quota d (p*p) ≤ Fintype.card I →
      ∃ (i : I) (D K : Set V), D ⊆ A ∪ T ∧ D.ncard < Fintype.card I ∧ Blocked a b (B i) A T D K := by
  intro M V I _ _ _ a b X h W B A T Y d p lack high blocks away apart low tied size
  have miss (i) := away.mono_left (blocks.1 i)
  have disj : Pairwise (fun i j ↦ Disjoint (B i) (B j)) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro v hi hj
    obtain ⟨x,rfl⟩ := blocks.1 i hi
    exact ne (blocks.2.2 i j x x hi hj (by unfold Tracks.far Tracks.within Tracks.close; omega))
  rcases blockMenger a b B A T disj miss apart with arms | cut
  · obtain ⟨x,S,spans⟩ := escapeSpans a b X h W B A T Y d (p*p) _ blocks miss away
      apart low tied size arms
    exact (lack.1 (manySpans a b X h W p x S (by simp) high spans)).elim
  exact cut

theorem saturate :
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V : Type} [Fintype M] [Fintype V] (a b : M → V) (X : Set M)
      (h : ℕ) (W : Drawing a b X h) (p : ℕ),
      DeviceClique.Lacks p (graph a b) → 2*spacing p ≤ h → Nonempty (Reserve W p) := saturate_of_paths manySpans thinPath

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Counting available neighbors in a union of sparse supports -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

theorem combineDegree :
    ∀ {M V : Type} [Fintype V] (a b : M → V) (X : Set M) (d : ℕ)
      {I : Type} [Fintype I] (Y : I → Set M) (t : ℕ),
      degree a b X d → (∀ i, degree a b (Y i) t) →
      degree a b (X ∪ ⋃ i, Y i) (d + Fintype.card I * t) := by
  intro M V _ a b X d I _ Y t low sparse u
  let near := fun i ↦ {v | Adj a b (Y i) u v}
  have bound (L : Set I) : (⋃ i ∈ L, near i).ncard ≤ L.ncard * t := by
    induction L, Set.toFinite L using Set.Finite.induction_on with
    | empty => simp
    | @insert j L hj _ ih =>
      rw [Set.biUnion_insert,Set.ncard_insert_of_notMem hj,Nat.succ_mul,add_comm (L.ncard * t)]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (sparse j u) ih)
  have outer : (⋃ i, near i).ncard ≤ Fintype.card I * t := by
    simpa [Nat.card_eq_fintype_card] using bound Set.univ
  have incl : {v | Adj a b (X ∪ ⋃ i, Y i) u v} ⊆
      {v | Adj a b X u v} ∪ (⋃ i, near i) := by
    rintro v ⟨e,he | he,join⟩
    · exact .inl ⟨e,he,join⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp he
    exact .inr (Set.mem_iUnion.mpr ⟨i,e,hi,join⟩)
  exact (Set.ncard_le_ncard incl).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add (low u) outer))

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # A sparse connected support for the exterior paths and their shell -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Tracks

theorem exteriorSupport :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    ∀ {M V : Type} [Fintype V] (a b : M → V) (X : Set M) (h : ℕ)
      (W : Drawing a b X h) (p : ℕ) (C : Reserve W p) (t g : ℕ)
      (R : Drawing a b X g), Aligned W R t t → 4 ≤ t → t + g + 4 ≤ h →
      (∀ z, W.nodes z ∉ shell W t g → admissible W C.tip (spacing p) z) →
      Disjoint (Set.range R.nodes) (exterior W C t g) ∧
        ∃ Y, degree a b Y (escapeDegree p) ∧ Tied a b Y (exterior W C t g) := by
  intro M V _ a b X h W p C t g R aligned wide room clear
  obtain ⟨tied, away⟩ := surround a b X h W t g wide room
  have tip (i) : W.nodes (C.tip i) ∈ shell W t g := by
    by_contra off
    apply (clear _ off).2 i
    unfold far within close
    omega
  constructor
  · apply Set.disjoint_left.mpr
    intro v hv hit
    apply Set.disjoint_left.mp (away R aligned) hv
    rcases hit with seen | path
    · exact seen
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp path
    obtain ⟨z, rfl⟩ := aligned.sub hv
    rcases (C.spans.2.1 i).2.2.2 z hi with rfl | rfl <;> exact tip _
  let Y := Set.range W.steps ∪ ⋃ i, C.support i
  refine ⟨Y, ?_, ?_⟩
  · intro u
    apply (combineDegree a b _ 3 C.support 2 (thinDrawing a b X h W) C.thin u).trans
    rw [Fintype.card_fin]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right 2 C.count) 3
  intro w eq
  have base := tied.more (show Set.range W.steps ⊆ Y from Set.subset_union_left)
    w (fun u hu v hv ↦ eq u (.inl hu) v (.inl hv))
  have anchor (v) (hv : v ∈ exterior W C t g) : ∃ x ∈ shell W t g, w v = w x := by
    rcases hv with hit | path
    · exact ⟨v, hit, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp path
    have sub : C.support i ⊆ Y := (Set.subset_iUnion C.support i).trans Set.subset_union_right
    have inc : C.path i ⊆ exterior W C t g :=
      (Set.subset_iUnion C.path i).trans Set.subset_union_right
    exact ⟨_, tip (i,false), (C.tied i).more sub w
      (fun x hx y hy ↦ eq x (inc hx) y (inc hy)) v hi _ (C.spans.2.1 i).1⟩
  intro u hu v hv
  obtain ⟨x, hx, left⟩ := anchor u hu
  obtain ⟨y, hy, right⟩ := anchor v hv
  exact left.trans ((base x hx y hy).trans right.symm)

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # Four exits of a crossed test -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

def ray (h i j g x y w : ℕ) : Fin 4 → Set (Site h) :=
  ![rect h (i+1) (i+2) y (j+1),
    rect h (i+2*g) (x+w) (j+1) (j+1),
    rect h (i+2*g-1) (i+2*g) (j+g) (y+w),
    rect h x (i+1) (j+g) (j+g)]

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Four disjoint exits from the corners of a translated test -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Tracks Wall

variable {h g d x y w i j : ℕ} {M V : Type} {a b : M → V} {X : Set M}
    {W : Drawing a b X h} {R : Drawing a b X g}

private theorem owner_inside {S : Set (Site h)} {z : Tracks.Mark W.d}
    (mem : W.nodes z ∈ cloth W S) : owner W.d z ∈ S := by
  apply ((anchorRead a b X h W z).2 S).1.mp mem
  cases z with
  | inl => rfl
  | inr => exact .inl rfl

private theorem ray_overlap (fit : Fit h x y w i j g d) (k : Fin 4)
    {u : Site h} (hu : u ∈ test h i j g) :
    u ∈ ray h i j g x y w k ↔ col u = i + ![2,2*g,2*g-1,1] k ∧
      row u = j + ![1,1,g,g] k := by
  obtain ⟨_,_,_,_,_,_,_,_⟩ := fit
  simp only [test,Set.mem_ofPred_eq] at hu
  fin_cases k <;> simp [ray,rect,Perimeter.box] <;> omega

private theorem ray_end (fit : Fit h x y w i j g d) (align : Aligned W R i j)
    (k : Fin 4) (v : V) (inside : v ∈ Set.range R.nodes) :
    v ∈ cloth W (ray h i j g x y w k) ↔ endPoint R k v := by
  rw [testEnds a b X h g i j W R fit.high fit.odd align]
  rw [testRange a b X h g i j W R fit.high fit.odd align] at inside
  constructor
  · rintro ⟨u|⟨e,t⟩,mem,rfl⟩
    · exact ⟨u,rfl,(ray_overlap fit k (owner_inside inside)).mp mem⟩
    have both := ((anchorRead a b X h W (.inr ⟨e,t⟩)).2 _).1.mp inside
    have low := (ray_overlap fit k (both (lo h e) (.inl rfl))).mp mem.1
    have high := (ray_overlap fit k (both (hi h e) (.inr rfl))).mp mem.2
    have step := (wallSteps h _ _).mp ⟨e,rfl,rfl⟩
    omega
  rintro ⟨u,rfl,c,r⟩
  exact ⟨.inl u,(ray_overlap fit k (owner_inside inside)).mpr ⟨c,r⟩,rfl⟩

private theorem distinct_rays (fit : Fit h x y w i j g d) :
    Pairwise (fun k l ↦ Disjoint (cloth W (ray h i j g x y w k))
      (cloth W (ray h i j g x y w l))) := by
  have large := fit.high
  intro k l ne
  apply Set.disjoint_left.mpr
  rintro v hk hl
  obtain ⟨z,rfl⟩ := Set.image_subset_range _ _ hk
  have one := owner_inside hk
  have two := owner_inside hl
  fin_cases k <;> fin_cases l <;> try exact (ne rfl).elim
  all_goals simp [ray,rect,Perimeter.box] at one two
  all_goals omega

theorem rays :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h g : ℕ) (W : Drawing a b X h)
      (R : Drawing a b X g) (d x y w i j : ℕ), Fit h x y w i j g d → Aligned W R i j →
      let L := fun k ↦ cloth W (ray h i j g x y w k)
      (∀ k, Tied a b Set.univ (L k)) ∧ Pairwise (fun i j ↦ Disjoint (L i) (L j)) ∧
      (∀ k v, v ∈ Set.range R.nodes → (v ∈ L k ↔ endPoint R k v)) ∧
      (∀ z, W.nodes z ∈ L 3 ∪ L 1 → laneH x y w (owner W.d z)) ∧
      (∀ z, W.nodes z ∈ L 0 ∪ L 2 → laneV x y w (owner W.d z)) ∧
      (∃ v : Site h, col v = x ∧ W.nodes (.inl v) ∈ L 3) ∧
      (∃ v : Site h, col v = x+w ∧ W.nodes (.inl v) ∈ L 1) ∧
      (∃ v : Site h, row v = y ∧ W.nodes (.inl v) ∈ L 0) ∧
      (∃ v : Site h, row v = y+w ∧ W.nodes (.inl v) ∈ L 2) := by
  intro M V a b X h g W R d x y w i j fit align
  refine ⟨?_,distinct_rays fit,ray_end fit align,?_,?_,?_,?_,?_,?_⟩
  all_goals obtain ⟨⟨left,top,right,bottom,wide⟩,sx,sy,bx,by',_,high,_⟩ := fit
  · intro k
    apply (clothTied a b X h W _ _).1
    fin_cases k <;> simp only [ray] <;> apply rectConnected <;> omega
  · rintro z (mem|mem) <;> have own := owner_inside mem <;>
      simp [ray,rect,Perimeter.box] at own <;> unfold laneH <;> omega
  · rintro z (mem|mem) <;> have own := owner_inside mem <;>
      simp [ray,rect,Perimeter.box] at own <;> unfold laneV <;> omega
  · obtain ⟨u,c,r⟩ := atSite h x (j+g) left (by omega) (by omega) (by omega)
    refine ⟨u,c,.inl u,?_,rfl⟩
    change u ∈ ray h i j g x y w 3
    simp [ray,rect,Perimeter.box,c,r]
    omega
  · obtain ⟨u,c,r⟩ := atSite h (x+w) (j+1) (by omega) right (by omega) (by omega)
    refine ⟨u,c,.inl u,?_,rfl⟩
    change u ∈ ray h i j g x y w 1
    simp [ray,rect,Perimeter.box,c,r]
    omega
  · obtain ⟨u,c,r⟩ := atSite h (i+2) y (by omega) (by omega) top (by omega)
    refine ⟨u,r,.inl u,?_,rfl⟩
    change u ∈ ray h i j g x y w 0
    simp [ray,rect,Perimeter.box,c,r]
    omega
  obtain ⟨u,c,r⟩ := atSite h (i+2*g-1) (y+w) (by omega) (by omega) (by omega) bottom
  refine ⟨u,r,.inl u,?_,rfl⟩
  change u ∈ ray h i j g x y w 2
  simp [ray,rect,Perimeter.box,c,r]
  omega

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # Extending opposite compass paths through the four corner rays -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Tracks

theorem crossed_of_rays (extensions : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h g : ℕ) (W : Drawing a b X h)
      (R : Drawing a b X g) (d x y w i j : ℕ), Fit h x y w i j g d → Aligned W R i j →
      let L := fun k ↦ cloth W (ray h i j g x y w k)
      (∀ k, Tied a b Set.univ (L k)) ∧ Pairwise (fun i j ↦ Disjoint (L i) (L j)) ∧
      (∀ k v, v ∈ Set.range R.nodes → (v ∈ L k ↔ endPoint R k v)) ∧
      (∀ z, W.nodes z ∈ L 3 ∪ L 1 → laneH x y w (owner W.d z)) ∧
      (∀ z, W.nodes z ∈ L 0 ∪ L 2 → laneV x y w (owner W.d z)) ∧
      (∃ v : Site h, col v = x ∧ W.nodes (.inl v) ∈ L 3) ∧
      (∃ v : Site h, col v = x+w ∧ W.nodes (.inl v) ∈ L 1) ∧
      (∃ v : Site h, row v = y ∧ W.nodes (.inl v) ∈ L 0) ∧
      (∃ v : Site h, row v = y+w ∧ W.nodes (.inl v) ∈ L 2))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h g : ℕ) (W : Drawing a b X h)
      (R : Drawing a b X g) (D : Set V) (d x y w i j : ℕ),
      Fit h x y w i j g d → Aligned W R i j → Grounded R D → Confined W R D →
      Cross R (yard R D) → Tile W (vents W D (Set.range R.nodes)) x y w := by
  intro M V a b X h g W R D d x y w i j fit aligned ground confined cross
  obtain ⟨S, sy, T, ty, apart, ⟨ts, s0, s2⟩, ⟨tt, t1, t3⟩⟩ := cross
  let L := fun k ↦ cloth W (ray h i j g x y w k)
  obtain ⟨tied, separate, ends, hor, vert, left, right, top, bottom⟩ :=
    extensions a b X h g W R d x y w i j fit aligned
  have wall (k) : L k ⊆ Set.range W.nodes := Set.image_subset_range _ _
  have attach (U : Set V) (k : Fin 4) (hit : ∃ v ∈ U, endPoint R k v) :
      (U ∩ L k).Nonempty ∧ yard R D ∩ L k ⊆ U := by
    obtain ⟨v, hv, p, hp, ep⟩ := hit
    refine ⟨⟨v, hv, (ends k v ⟨_, ep⟩).mpr ⟨p, hp, ep⟩⟩, ?_⟩
    rintro z ⟨zy, zl⟩
    obtain ⟨q, hq, eq⟩ := (ends k z (confined ⟨zy, wall k zl⟩)).mp zl
    have same := ((corners g fit.high fit.odd).1 k).unique hq hp
    rw [← eq, same, ep]
    exact hv
  obtain ⟨m0, a0⟩ := attach S 0 s0
  obtain ⟨m2, a2⟩ := attach S 2 s2
  obtain ⟨m1, a1⟩ := attach T 1 t1
  obtain ⟨m3, a3⟩ := attach T 3 t3
  have extend (U : Set V) (k l : Fin 4) (conn : Tied a b Set.univ U)
      (mk : (U ∩ L k).Nonempty) (ml : (U ∩ L l).Nonempty) :
      Tied a b Set.univ (U ∪ (L k ∪ L l)) := by
    obtain ⟨v, vu, vl⟩ := ml
    rw [← Set.union_assoc]
    exact (conn.merge (tied k) mk).merge (tied l) ⟨v, .inl vu, vl⟩
  have avoid (U Z : Set V) (k : Fin 4) (sub : U ⊆ yard R D)
      (off : Disjoint U Z) (touch : yard R D ∩ L k ⊆ Z) : Disjoint U (L k) :=
    Set.disjoint_left.mpr fun _ hu hl ↦ Set.disjoint_left.mp off hu (touch ⟨sub hu, hl⟩)
  have clear : Disjoint (T ∪ (L 3 ∪ L 1)) (S ∪ (L 0 ∪ L 2)) := by
    apply Set.disjoint_union_left.mpr
    refine ⟨Set.disjoint_union_right.mpr ⟨apart.symm, Set.disjoint_union_right.mpr
      ⟨avoid T S 0 ty apart.symm a0, avoid T S 2 ty apart.symm a2⟩⟩,
      Set.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
    · exact (Set.disjoint_union_right.mpr ⟨avoid S T 3 sy apart a3, avoid S T 1 sy apart a1⟩).symm
    exact Set.disjoint_union_left.mpr
      ⟨Set.disjoint_union_right.mpr ⟨separate (by decide), separate (by decide)⟩,
        Set.disjoint_union_right.mpr ⟨separate (by decide), separate (by decide)⟩⟩
  have uses (U : Set V) (sub : U ⊆ yard R D) (k l : Fin 4) :
      U ∪ (L k ∪ L l) ⊆ Set.range W.nodes ∪ vents W D (Set.range R.nodes) := by
    apply Set.union_subset
    · exact sub.trans ((ventYard a b X h g W R D ground confined).trans
        (Set.union_subset_union aligned.sub le_rfl))
    exact (Set.union_subset (wall k) (wall l)).trans Set.subset_union_left
  have lanes (z) (mem : W.nodes z ∈ yard R D) :
      laneH x y w (owner W.d z) ∧ laneV x y w (owner W.d z) := by
    have inside := confined ⟨mem, Set.mem_range_self _⟩
    have patch := (coordinates a b X h g i j W R aligned).2.1 inside
    rw [patchRead] at patch
    have xl := fit.smallX
    have xr := fit.bigX
    have yt := fit.smallY
    have yb := fit.bigY
    unfold laneH laneV
    omega
  obtain ⟨u, ux, ul⟩ := left
  obtain ⟨v, vx, vr⟩ := right
  obtain ⟨p, py, pt⟩ := top
  obtain ⟨q, qy, qb⟩ := bottom
  refine ⟨_, _, clear, ⟨extend T 3 1 tt m3 m1, uses T ty 3 1, ?_,
    ⟨u, ux, .inr (.inl ul)⟩, ⟨v, vx, .inr (.inr vr)⟩⟩,
    extend S 0 2 ts m0 m2, uses S sy 0 2, ?_,
    ⟨p, py, .inr (.inl pt)⟩, ⟨q, qy, .inr (.inr qb)⟩⟩
  · exact fun z hz ↦ hz.elim (fun hit ↦ (lanes z (ty hit)).1) (hor z)
  exact fun z hz ↦ hz.elim (fun hit ↦ (lanes z (sy hit)).2) (vert z)

end GroupOptimization.DeltaModularIP.Shared.WallGraph

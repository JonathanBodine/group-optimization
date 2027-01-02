import GroupOptimization.DeltaModularIP.BinarySignedFlowsAndVertexLengths.ImprovementStepHelpers
import GroupOptimization.DeltaModularIP.CutwidthOfSignedGraphs.AlternatingEulerTours
import GroupOptimization.DeltaModularIP.CutwidthOfSignedGraphs.BalancingTheEnds
import GroupOptimization.DeltaModularIP.CutwidthOfSignedGraphs.DisjointPathsAcrossCut
import GroupOptimization.DeltaModularIP.CutwidthOfSignedGraphs.OrderlyContacts
import GroupOptimization.DeltaModularIP.CutwidthOfSignedGraphs.ParallelReturns
import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.SignsAlongTheDoubleCover
import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.CutwidthAndBalancingHelpers
import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.GraphicHostReductionHelpers
import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.OrdersAlongTracks

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine ResiduePatterns GainGraphs
open scoped Classical
open SignedCycles

namespace cutwidthAndBalancing_aux_layout

open Cutwidth Finset

variable {V E : Type} {H : SignedGraph V E} {C : (underlying H).ConnectedComponent}
  (τ : EulerTour H C) {a q b : ℕ}

private lemma initial : ∃ S, InitialTracks τ S := by
  let f (j : Fin τ.n) (prev : ∀ i, i < j → Prop) :=
    ∃ i < j, τ.v i = τ.v j ∧ ∀ x, i ≤ x → ∀ h : x < j, ¬ prev x h
  let R : Set (Fin τ.n) := {j | (wellFounded_lt : WellFounded ((· < ·) : Fin τ.n → _ → _)).fix
    (C := fun _ ↦ Prop) f j}
  have greedy (j : Fin τ.n) : j ∈ R ↔
      ∃ i < j, τ.v i = τ.v j ∧ ∀ x, i ≤ x → x < j → x ∉ R := by
    exact iff_of_eq (WellFounded.fix_eq wellFounded_lt f j)
  have hit (i j) (lt : i < j) (eq : τ.v i = τ.v j) : (Set.Icc i j ∩ R).Nonempty := by
    by_contra no
    exact no ⟨j,⟨lt.le,le_rfl⟩,(greedy j).mpr
      ⟨i,lt,eq,fun x lo hi h ↦ no ⟨x,⟨lo,hi.le⟩,h⟩⟩⟩
  let d := fun (x : Fin τ.n) (r : R) ↦ (x < r.val,r.val < x)
  let F := fun x ↦ {y | d y = d x}
  let S := univ.image F
  have mem (i) : F i ∈ S := mem_image_of_mem _ (mem_univ _)
  have interval {x y z} (py : d y = d x) (pz : d z = d x) (w) (lo : y ≤ w) (hi : w ≤ z) :
      d w = d x := by
    funext r
    have h₁ := congrFun py r
    have h₂ := congrFun pz r
    simp only [d,Prod.mk.injEq,eq_iff_iff] at h₁ h₂ ⊢
    omega
  have simple (y z) (e : d y = d z) (eq : τ.v y = τ.v z) (lt : y < z) : False := by
    obtain ⟨r,⟨l,h⟩,hr⟩ := hit y z lt eq
    have p := congrFun e ⟨r,hr⟩
    simp only [d,Prod.mk.injEq,eq_iff_iff] at p
    omega
  refine ⟨S,⟨?_,?_,fun x ↦ ⟨_,mem x,rfl⟩⟩,R,hit,?_,?_,?_⟩
  · intro T ht
    obtain ⟨x,_,rfl⟩ := mem_image.mp ht
    refine ⟨⟨x,rfl⟩,⟨fun _ hy _ hz _ h ↦ interval hy hz _ h.1 h.2⟩,?_⟩
    intro y hy z hz eq
    have e : d y = d z := Eq.trans hy (Eq.symm hz)
    exact le_antisymm (not_lt.mp (simple z y e.symm eq.symm)) (not_lt.mp (simple y z e eq))
  · intro X hX Y hY ne
    obtain ⟨x,_,rfl⟩ := mem_image.mp hX
    obtain ⟨y,_,rfl⟩ := mem_image.mp hY
    exact Set.disjoint_left.mpr fun z (hx : d z = d x) (hy : d z = d y) ↦
      ne (by unfold F; rw [hx.symm.trans hy])
  · intro j hj
    obtain ⟨i,lt,eq,avoid⟩ := (greedy j).mp hj
    exact ⟨i,lt,eq,Set.disjoint_left.mpr fun _ h ↦ avoid _ h.1 h.2⟩
  · intro r hr
    have eq : F r = {r} := by
      ext x
      refine ⟨fun (h : d x = d r) ↦ ?_,fun h ↦ by rw [Set.mem_singleton_iff] at h; subst x; exact rfl⟩
      have he := congrFun h ⟨r,hr⟩
      simp only [d,Prod.mk.injEq,eq_iff_iff] at he
      rw [Set.mem_singleton_iff]
      omega
    rw [← eq]; exact mem r
  intro x y h
  refine ⟨F x,mem x,rfl,?_⟩
  change d y = d x
  funext r
  have hr : r.val ∉ Set.uIcc x y := fun hr ↦ Set.disjoint_left.mp h hr r.property
  simp only [Set.mem_uIcc] at hr
  simp only [d,Prod.mk.injEq,eq_iff_iff]
  omega

private lemma refined [Fintype V] [Fintype E] [DecidableEq V] (hb : BalancedEnds H a q b) :
    ∃ S, Tracks τ S ∧ Orderly τ S ∧ S.card ≤ cTr a q b ∧ FewParallelReturns τ S a b := by
  obtain ⟨S,hS⟩ := initial τ
  obtain ⟨_,T,ref,size,ord,inherit⟩ := orderlyContacts hb τ S hS
  obtain ⟨U,sub,bound,few⟩ := parallelReturns hb τ T ref.1 ord size
  exact ⟨U,sub.1,inherit U sub,bound,few⟩

private lemma monotone (a b) : Monotone (h a b) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [h]
  have l : h a b i ≤ (1 + h a b i) ^ (i+1) :=
    (Nat.le_add_left ..).trans (Nat.le_self_pow (by omega) _)
  have pos : 0 < cRet a b := by unfold cRet; omega
  exact le_trans l ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2 ^ (i+1))).trans
    ((Nat.le_mul_of_pos_right _ (by positivity : 0 < (i+2) ^ (i+2))).trans
      ((Nat.le_mul_of_pos_right _ pos).trans (Nat.le_add_left ..))))

private abbrev Vertex (S : Finset (Set (Fin τ.n))) := ↥(positions S) ⊕ ↥C.supp

private def pos {S : Finset (Set (Fin τ.n))} (ht : Tracks τ S) (i : Fin τ.n) : ↥(positions S) :=
  ⟨i,by simpa only [positions,Set.mem_iUnion,exists_prop] using ht.2.2 i⟩

private structure Roads {S : Finset (Set (Fin τ.n))} (ht : Tracks τ S) where
  name : Fin S.card ≃ ↥S
  P : Fin S.card → Track (layoutGraph τ S)
  atPos : ∀ i, Fin ((P i).length + 1) → Fin τ.n
  exactPos : ∀ i j, (P i).p j = .inl (pos τ ht (atPos i j))
  increasing : ∀ i, StrictMono (atPos i)
  covers : ∀ i, Set.range (atPos i) = (name i).val

variable {S : Finset (Set (Fin τ.n))} {ht : Tracks τ S}

private lemma roads (ht : Tracks τ S) : Nonempty (Roads τ ht) := by
  let name := S.equivFin.symm
  let T (i) := (name i).val
  have mem (i) := (name i).property
  choose l hl low using fun i ↦ Set.exists_min_image (T i) id (Set.toFinite _)
    (ht.1 _ (mem i)).1
  choose r hr high using fun i ↦ Set.exists_max_image (T i) id (Set.toFinite _)
    (ht.1 _ (mem i)).1
  simp only [id_eq] at low high
  let len i := (r i).val - (l i).val
  let f (i) (j : Fin (len i + 1)) : Fin τ.n :=
    ⟨(l i).val + j.val,by have := low i _ (hr i); have hj := j.isLt; unfold len at hj; omega⟩
  have inc (i) : StrictMono (f i) := by intro j k lt; simp only [f,Fin.mk_lt_mk]; omega
  have inside (i) (j) : f i j ∈ T i := by
    apply (ht.1 _ (mem i)).2.1.out (hl i) (hr i)
    have := low i _ (hr i)
    simp only [Set.mem_Icc,f,Fin.le_def,len]
    unfold len at j
    omega
  let p (i) (j : Fin (len i + 1)) : Vertex τ S := .inl (pos τ ht (f i j))
  have inj (i) : Function.Injective (p i) :=
    fun _ _ h ↦ (inc i).injective (congrArg Subtype.val (Sum.inl.inj h))
  have adj (i) (j : Fin (len i)) : (layoutGraph τ S).Adj (p i j.castSucc) (p i j.succ) := by
    refine ⟨(inj i).ne (by simp [Fin.ext_iff]),.inl ⟨?_,_,mem i,inside _ _,inside _ _⟩⟩
    simp [pos,f,Nat.add_assoc]
  refine ⟨⟨name,fun i ↦ ⟨len i,p i,inj i,adj i⟩,f,fun _ _ ↦ rfl,inc,fun i ↦ ?_⟩⟩
  ext x
  refine ⟨by rintro ⟨j,rfl⟩; exact inside i j,fun hx ↦ ?_⟩
  have := low i _ hx
  have := high i _ hx
  refine ⟨⟨x.val - (l i).val,by change x.val - (l i).val < len i + 1; unfold len; omega⟩,Fin.ext ?_⟩
  simp [f]; omega

private lemma unique (t : Tracks τ S) {A B} (ha : A ∈ S) (hb : B ∈ S) {x}
    (xa : x ∈ A) (xb : x ∈ B) : A = B :=
  Classical.byContradiction fun ne ↦ Set.disjoint_left.mp (t.2.1 ha hb ne) xa xb

private lemma walkLift {X Y : Type} (J : SimpleGraph X) (ι : X → Y) (W : Set Y)
    (r : Y → Y → Prop) (e : ∀ x y, r x y → x ∈ W ∧ y ∈ W ∧
      ∀ z, ι z = x → ∃ w, ι w = y ∧ J.Adj z w) {u : X} (hu : ι u ∈ W)
    {v : Y} (p : Relation.ReflTransGen r (ι u) v) :
    ∃ z : X, ι z = v ∧ ∃ l : J.Walk u z, ∀ x ∈ l.support, ι x ∈ W := by
  induction p with
  | refl => exact ⟨u,rfl,.nil,by simpa⟩
  | @tail x y _ edge ih =>
    obtain ⟨z,hz,l,hl⟩ := ih
    obtain ⟨_,hy,next⟩ := e x y edge
    obtain ⟨w,hw,adj⟩ := next z hz
    refine ⟨w,hw,l.append (.cons adj .nil),fun a ha ↦ ?_⟩
    rw [SimpleGraph.Walk.mem_support_append_iff] at ha
    rcases ha with h|h
    · exact hl a h
    simp at h
    rcases h with rfl|rfl
    · exact hl _ l.end_mem_support
    rwa [hw]

private def selected (g : Roads τ ht) (U : Set (Fin S.card)) :=
  U.toFinset.image fun i ↦ (g.name i).val

private lemma picked (g : Roads τ ht) (U : Set (Fin S.card)) :
    selected τ g U ⊆ S := by
  intro A h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact (g.name i).property

private def liftV (g : Roads τ ht) (U : Set (Fin S.card)) :
    Vertex τ (selected τ g U) → Vertex τ S :=
  Sum.map (fun i ↦ pos τ ht i.val) id

private lemma move (g : Roads τ ht) (U : Set (Fin S.card))
    {x y : Vertex τ S} (e : onTracks g.P U x y)
    (z : Vertex τ (selected τ g U)) (eq : liftV τ g U z = x) :
    ∃ w, liftV τ g U w = y ∧ (layoutGraph τ (selected τ g U)).Adj z w := by
  subst x
  have chosen {i} (m : i ∈ U) : (g.name i).val ∈ selected τ g U :=
    mem_image_of_mem _ (Set.mem_toFinset.mpr m)
  have pick {i : ↥(positions S)} (p : ∀ a, Sum.inl i ∈ Set.range (g.P a).p → a ∈ U)
      (A) (ha : A ∈ S) (h : i.val ∈ A) : A ∈ selected τ g U := by
    obtain ⟨a,eq⟩ := g.name.surjective ⟨A,ha⟩
    have he : (g.name a).val = A := congrArg Subtype.val eq
    rw [← he]
    apply chosen
    apply p
    rw [← he,← g.covers] at h
    obtain ⟨j,hj⟩ := h
    exact ⟨j,(g.exactPos a j).trans (congrArg Sum.inl (Subtype.ext hj))⟩
  have sub (j : ↥(positions S)) (p : ∀ a, Sum.inl j ∈ Set.range (g.P a).p → a ∈ U) :
      j.val ∈ positions (selected τ g U) := by
    obtain ⟨A,ha,h⟩ := ht.2.2 j.val
    exact Set.mem_iUnion.mpr ⟨A,Set.mem_iUnion.mpr ⟨pick p A ha h,h⟩⟩
  obtain ⟨l,r,adj⟩ := e
  cases y with
  | inl j =>
    refine ⟨.inl ⟨j.val,sub j r⟩,rfl,fun he ↦ adj.1 (congrArg (liftV τ g U) he),?_⟩
    cases z with
    | inl i =>
      rcases adj.2 with ⟨h,A,ha,u,v⟩|⟨h,A,ha,u,v⟩
      · exact .inl ⟨h,A,pick r A ha v,u,v⟩
      exact .inr ⟨h,A,pick r A ha u,u,v⟩
    | inr v => exact adj.2
  | inr v =>
    refine ⟨.inr v,rfl,fun he ↦ adj.1 (congrArg (liftV τ g U) he),?_⟩
    cases z <;> exact adj.2

private lemma traffic [Fintype V] [Fintype E] [DecidableEq V] (hb : BalancedEnds H a q b)
    (ho : Orderly τ S) (hs : S.card ≤ cTr a q b) (few : FewParallelReturns τ S a b)
    (g : Roads τ ht) : TrackBound g.P (h a b (cTr a q b)) := by
  intro U i hi t l D pack
  by_cases base : l = 0
  · omega
  let A := (g.name i).val
  let B := selected τ g U
  let L := {x | ∃ j, (g.atPos i j = x) ∧ j.val < t}
  let R := {x | ∃ j, (g.atPos i j = x) ∧ t ≤ j.val}
  have chosen : A ∈ B := mem_image_of_mem _ (Set.mem_toFinset.mpr hi)
  let p (j) : ↥(positions B) := ⟨g.atPos i j,Set.mem_iUnion.mpr
    ⟨A,Set.mem_iUnion.mpr ⟨chosen,by unfold A; rw [← g.covers]; exact ⟨j,rfl⟩⟩⟩⟩
  have one (k : Fin l) : ∃ P : PathAcross τ B L R,
      ∀ x ∈ P.path.val.support, liftV τ g U x ∈ D k := by
    obtain ⟨_,⟨j,rfl,lj⟩,_,⟨z,rfl,rz⟩,hx,_,chain⟩ := pack.2 k
    rw [g.exactPos,g.exactPos] at chain
    rw [g.exactPos] at hx
    obtain ⟨w,eq,path,supp⟩ := walkLift (layoutGraph τ B) (liftV τ g U) (D k)
      (fun x y ↦ x ∈ D k ∧ y ∈ D k ∧ onTracks g.P U x y)
      (fun _ _ e ↦ ⟨e.1,e.2.1,move τ g U e.2.2⟩) (u := .inl (p j)) hx chain
    have he : w = .inl (p z) := by
      cases w with
      | inl w =>
        have eq' : pos τ ht w.val = pos τ ht (g.atPos i z) := Sum.inl.inj eq
        exact congrArg Sum.inl (Subtype.ext (congrArg (Subtype.val : ↥(positions S) → Fin τ.n) eq'))
      | inr => contradiction
    subst w
    exact ⟨⟨p j,p z,⟨j,rfl,lj⟩,⟨z,rfl,rz⟩,path.toPath⟩,
      fun _ h ↦ supp _ (path.support_toPath_subset_support h)⟩
  choose P supp using one
  let k : Fin l := ⟨0,Nat.pos_of_ne_zero base⟩
  have cut : Cutwidth.Cut A L R := by
    refine ⟨⟨_,(P k).left⟩,⟨_,(P k).right⟩,?_,?_⟩
    · unfold A
      rw [← g.covers]
      ext x
      constructor
      · rintro ⟨j,rfl⟩
        exact (lt_or_ge j.val t).imp (fun h ↦ ⟨j,rfl,h⟩) (fun h ↦ ⟨j,rfl,h⟩)
      rintro (⟨j,rfl,_⟩|⟨j,rfl,_⟩) <;> exact ⟨j,rfl⟩
    rintro _ ⟨j,rfl,hj⟩ _ ⟨z,rfl,hz⟩
    exact g.increasing i (by omega : j < z)
  refine (disjointPathsAcrossCut hb τ S ht ho hs few B (picked τ g U) A chosen L R cut P
    ?_).trans (monotone a b ((card_le_card (picked τ g U)).trans hs))
  intro j w ne x hx hy
  exact Set.disjoint_left.mp (pack.1 ne) (supp j x hx) (supp w x hy)

private lemma layout [Fintype V] [Fintype E] [DecidableEq V] (hb : BalancedEnds H a q b)
    (ho : Orderly τ S) (hs : S.card ≤ cTr a q b) (few : FewParallelReturns τ S a b)
    (t : Tracks τ S) :
    CoveredOrder (layoutGraph τ S) (S.card * (2 * h a b (cTr a q b) + 1)) := by
  obtain ⟨g⟩ := roads τ t
  have separate {i j} (ne : i ≠ j) (u v) : g.atPos i u ≠ g.atPos j v := by
    intro eq
    apply ne
    apply g.name.injective
    exact Subtype.ext (unique τ t (g.name i).property (g.name j).property
      (by rw [← g.covers]; exact ⟨u,rfl⟩) (by rw [← g.covers]; exact ⟨v,eq.symm⟩))
  refine ordersAlongTracks (layoutGraph τ S) _ _ g.P ?_ ?_ ?_ (traffic τ hb ho hs few g)
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro x ⟨u,rfl⟩ ⟨v,eq⟩
    rw [g.exactPos,g.exactPos] at eq
    exact separate ne u v (congrArg Subtype.val (Sum.inl.inj eq.symm))
  · intro i j ne u v adj
    rw [g.exactPos,g.exactPos] at adj
    have common (A) (ha : A ∈ S) (hu : g.atPos i u ∈ A) (hv : g.atPos j v ∈ A) : False := by
      have ei := unique τ t (g.name i).property ha (by rw [← g.covers]; exact ⟨u,rfl⟩) hu
      have ej := unique τ t (g.name j).property ha (by rw [← g.covers]; exact ⟨v,rfl⟩) hv
      exact ne (g.name.injective (Subtype.ext (ei.trans ej.symm)))
    rcases adj.2 with ⟨_,A,ha,x,y⟩|⟨_,A,ha,y,x⟩ <;> exact common A ha x y
  · have all (i : ↥(positions S)) (p : ∀ a, Sum.inl i ∈ Set.range (g.P a).p →
        a ∈ (∅ : Set (Fin S.card))) : False := by
      obtain ⟨A,h,hx⟩ := t.2.2 i.val
      obtain ⟨a,eq⟩ := g.name.surjective ⟨A,h⟩
      have he : (g.name a).val = A := congrArg Subtype.val eq
      rw [← he,← g.covers] at hx
      obtain ⟨j,hj⟩ := hx
      exact p a ⟨j,(g.exactPos a j).trans (congrArg Sum.inl (Subtype.ext hj))⟩
    rintro (x|x) (y|y) ⟨p,q,adj⟩
    · exact all x p
    · exact all x p
    · exact all y q
    exact adj.2.elim id id

private def owner (S : Finset (Set (Fin τ.n))) : Vertex τ S → V :=
  Sum.elim (fun i ↦ τ.v i.val) Subtype.val

private lemma owner_mem (S : Finset (Set (Fin τ.n))) (x : Vertex τ S) :
    owner τ S x ∈ C.supp := by
  cases x with
  | inl i => change τ.v i.val ∈ C.supp; rw [← τ.vertices]; exact ⟨i.val,rfl⟩
  | inr v => exact v.property

private lemma internal (t : Tracks τ S) :
    ∃ F : Finset E, F.card ≤ S.card ∧ ∀ e ∈ componentEdges H C, e ∉ F →
      ∃ i j : Fin τ.n, i.val+1 = j.val ∧ H.Joins e (τ.v i) (τ.v j) ∧
        (layoutGraph τ S).Adj (.inl (pos τ t i)) (.inl (pos τ t j)) := by
  choose first mem least using fun A : S ↦ Set.exists_min_image A.val id (Set.toFinite _)
    (t.1 _ A.property).1
  let F := univ.image fun a ↦ τ.e (first a)
  refine ⟨F,by simpa [F] using card_image_le (s := univ) (f := fun a ↦ τ.e (first a)),?_⟩
  intro e he hn
  rw [← τ.edges] at he
  obtain ⟨j,rfl⟩ := he
  obtain ⟨A,hA,hj⟩ := t.2.2 j
  let a : S := ⟨A,hA⟩
  have lt : first a < j := lt_of_le_of_ne (least a _ hj)
    (fun eq ↦ hn (mem_image.mpr ⟨a,mem_univ _,congrArg τ.e eq⟩))
  let i : Fin τ.n := ⟨j.val-1,by omega⟩
  have eq : i.val+1 = j.val := by dsimp [i]; omega
  have hi : i ∈ A := (t.1 _ hA).2.1.out (mem a) hj (show i ∈ Set.Icc (first a) j from
    ⟨by omega,by omega⟩)
  refine ⟨i,j,eq,?_,fun e ↦ ?_,.inl ⟨eq,A,hA,hi,hj⟩⟩
  · have step := τ.step i
    have rot : SignedGraph.next i = j := Fin.ext (by simp [SignedGraph.next,eq,Nat.mod_eq_of_lt j.isLt])
    simp only [rot,SignedGraph.CoverArc,SignedGraph.mate,Prod.mk.injEq] at step
    unfold SignedGraph.Joins
    grind
  have : i = j := congrArg Subtype.val (Sum.inl.inj e)
  omega

def limit (a q b : ℕ) :=
  4 * aPlus a b * (cTr a q b * (2 * h a b (cTr a q b) + 1)) + cTr a q b

set_option maxHeartbeats 800000 in
private lemma cover [Fintype V] [Fintype E] [DecidableEq V] (hb : BalancedEnds H a q b)
    (t : Tracks τ S) (sz : S.card ≤ cTr a q b)
    (f : Vertex τ S → ℕ) (k : ℕ) (X : Set (Vertex τ S))
    (count : X.ncard ≤ S.card * (2 * h a b (cTr a q b) + 1))
    (cut : ∀ u ∈ {x | f x < k}, ∀ v ∉ {x | f x < k}, (layoutGraph τ S).Adj u v →
      u ∈ X ∨ v ∈ X) :
    ∃ F : Finset E, F.card ≤ limit a q b ∧ ∀ e ∈ componentEdges H C, e ∉ F →
      ∀ x y : ↥C.supp, H.Joins e x y → (f (.inr x) < k ↔ f (.inr y) < k) := by
  obtain ⟨B,small,inside⟩ := internal τ t
  let incident (x : Vertex τ S) := univ.filter fun e ↦
    H.left e = owner τ S x ∨ H.right e = owner τ S x
  have nonempty : (componentEdges H C).Nonempty := by
    rw [← τ.edges]
    exact ⟨_,⟨⟨0,τ.positive⟩,rfl⟩⟩
  have few (x) (_ : x ∈ X.toFinset) : (incident x).card ≤ 4 * aPlus a b :=
    ((alternatingEulerTours hb C nonempty).2 τ _ (owner_mem τ S x)).2
  refine ⟨(X.toFinset.biUnion incident) ∪ B,?_,?_⟩
  · rw [Set.ncard_eq_toFinset_card'] at count
    exact (card_union_le ..).trans (Nat.add_le_add
      ((card_biUnion_le_card_mul _ _ _ few).trans (by
        rw [mul_comm]
        exact Nat.mul_le_mul_left _ (count.trans (Nat.mul_le_mul_right _ sz))))
      (small.trans sz))
  intro e he hn x y join
  obtain ⟨i,j,_,edge,adj⟩ := inside e he (fun h ↦ hn (mem_union_right _ h))
  have safe (v) (hv : H.left e = owner τ S v ∨ H.right e = owner τ S v) : v ∉ X :=
    fun h ↦ hn (mem_union_left _ (mem_biUnion.mpr
      ⟨v,Set.mem_toFinset.mpr h,mem_filter.mpr ⟨mem_univ _,hv⟩⟩))
  have same {u v} (a : (layoutGraph τ S).Adj u v) (hu : u ∉ X) (hv : v ∉ X) :
      f u < k ↔ f v < k :=
    ⟨fun p ↦ Classical.byContradiction fun q ↦ (cut _ p _ q a).elim hu hv,
      fun p ↦ Classical.byContradiction fun q ↦ (cut _ p _ q a.symm).elim hv hu⟩
  have atV (v : ↥C.supp) (l : Fin τ.n) (eq : τ.v l = v.val)
      (inc : H.left e = v.val ∨ H.right e = v.val) :
      f (.inr v) < k ↔ f (.inl (pos τ t l)) < k :=
    same ⟨by simp,.inr eq⟩ (safe _ inc) (safe _ (by change H.left e = τ.v l ∨ H.right e = τ.v l; rwa [eq]))
  have mid := same adj (safe _ (edge.imp And.left And.right))
    (safe _ (Or.symm (edge.imp And.right And.left)))
  have xi : H.left e = x.val ∨ H.right e = x.val := join.imp And.left And.right
  have yi : H.left e = y.val ∨ H.right e = y.val := Or.symm (join.imp And.right And.left)
  have dir : (τ.v i = x.val ∧ τ.v j = y.val) ∨ (τ.v j = x.val ∧ τ.v i = y.val) := by
    unfold SignedGraph.Joins at edge join; grind
  rcases dir with ⟨u,v⟩|⟨u,v⟩
  · exact (atV x i u xi).trans (mid.trans (atV y j v yi).symm)
  exact (atV x j u xi).trans (mid.symm.trans (atV y i v yi).symm)

private lemma part [Fintype V] [Fintype E] [DecidableEq V] (hb : BalancedEnds H a q b)
    (C : (underlying H).ConnectedComponent) :
    ∃ f : V → ℕ, Set.InjOn f C.supp ∧ ∀ k, ∃ F : Finset E, F.card ≤ limit a q b ∧
      ∀ e ∈ componentEdges H C, e ∉ F → (f (H.left e) ≤ k ↔ f (H.right e) ≤ k) := by
  by_cases ne : (componentEdges H C).Nonempty
  · obtain ⟨τ⟩ := (alternatingEulerTours hb C ne).1
    obtain ⟨S,t,ho,sz,few⟩ := refined τ hb
    obtain ⟨f,inj,bd⟩ := layout τ hb ho sz few t
    refine ⟨fun v ↦ if hv : v ∈ C.supp then f (.inr ⟨v,hv⟩) else 0,?_,?_⟩
    · intro u hu v hv eq
      simp only [hu,hv,↓reduceDIte] at eq
      exact congrArg Subtype.val (Sum.inr.inj (inj eq))
    intro k
    obtain ⟨X,count,cut⟩ := bd (k+1)
    obtain ⟨F,card,avoid⟩ := cover τ hb t sz f (k+1) X count cut
    refine ⟨F,card,fun e he hn ↦ ?_⟩
    have edge := avoid e he hn ⟨H.left e,he.1⟩ ⟨H.right e,he.2⟩ (.inl ⟨rfl,rfl⟩)
    simpa only [he.1,he.2,↓reduceDIte,Nat.lt_succ_iff] using edge
  exact ⟨_,(Fin.val_injective.comp (Fintype.equivFin V).injective).injOn,
    fun _ ↦ ⟨∅,by simp,fun e he ↦ (ne ⟨e,he⟩).elim⟩⟩

private lemma globalOrder [Fintype V] [Fintype E] [DecidableEq V] (hb : BalancedEnds H a q b) :
    ∃ π : V ↪ ℕ, Cutwidth.width H π ≤ limit a q b := by
  let J := underlying H
  let c := J.connectedComponentMk
  let _ : Fintype J.ConnectedComponent := Fintype.ofFinite _
  let j := Fintype.equivFin J.ConnectedComponent
  let tag (v) := (j (c v)).val
  have tags {u v} : tag u = tag v ↔ c u = c v := (Fin.val_injective.comp j.injective).eq_iff
  have here (v) : v ∈ (c v).supp := rfl
  choose f inj bound using part hb
  let r v := f (c v) v
  let M := univ.sup r + 1
  let g v := tag v * M + r v
  have earlier (x y) (h : tag x < tag y) : g x < g y := by
    have l : r x < M := Nat.lt_succ_of_le (le_sup (f := r) (mem_univ x))
    have p := Nat.mul_le_mul_right M (show tag x + 1 ≤ tag y from h)
    rw [Nat.succ_mul] at p
    unfold g
    omega
  have same {x y} (eq : c x = c y) : g x ≤ g y ↔ f (c y) x ≤ f (c y) y := by
    simp only [g,r,tags.mpr eq,eq,add_le_add_iff_left]
  have injective : Function.Injective g := by
    intro x y he
    have et : tag x = tag y := le_antisymm (not_lt.mp fun p ↦ (earlier y x p).ne he.symm)
      (not_lt.mp fun p ↦ (earlier x y p).ne he)
    have eq := tags.mp et
    apply inj (c y) (eq ▸ here x) (here y)
    simpa only [g,r,et,eq,add_right_inj] using he
  refine ⟨⟨g,injective⟩,Finset.sup_le_iff.mpr fun v _ ↦ ?_⟩
  obtain ⟨F,count,ok⟩ := bound (c v) (r v)
  refine le_trans (card_le_card ?_) count
  intro e he
  by_contra hn
  have bad : ¬ (g (H.left e) ≤ g v ↔ g (H.right e) ≤ g v) := (mem_filter.mp he).2
  have edge : J.Adj (H.left e) (H.right e) := ⟨hb.loopless e,.inl ⟨e,.inl ⟨rfl,rfl⟩⟩⟩
  have eq : c (H.left e) = c (H.right e) := SimpleGraph.ConnectedComponent.sound edge.reachable
  have ht := tags.mpr eq
  apply bad
  rcases lt_trichotomy (tag (H.right e)) (tag v) with l|et|l
  · exact iff_of_true (earlier _ _ (ht.trans_lt l)).le (earlier _ _ l).le
  · have hv := tags.mp et
    rw [same (eq.trans hv),same hv]
    exact ok e ⟨eq.trans hv,hv⟩ hn
  exact iff_of_false (earlier _ _ (l.trans_eq ht.symm)).not_ge (earlier _ _ l).not_ge

/-- Reading the ranks as naturals gives the same cuts. A nonempty prefix
has a last vertex, and the empty prefix never contributes an edge. -/
lemma ranks {n m : ℕ} (H : SignedGraph (Fin n) (Fin m)) (p : Equiv.Perm (Fin n)) :
    ((range (n + 1)).sup fun j ↦ (univ.filter fun e ↦
      ¬ ((p (H.left e)).val < j ↔ (p (H.right e)).val < j)).card) = SignedCycles.width H p := by
  let cut (j : ℕ) := (univ.filter fun e ↦
    ¬ ((p (H.left e)).val < j ↔ (p (H.right e)).val < j)).card
  change ((range (n+1)).sup cut) = (univ.sup fun v ↦ (univ.filter fun e ↦
    ¬ ((p (H.left e)).val ≤ (p v).val ↔ (p (H.right e)).val ≤ (p v).val)).card)
  have step (v : Fin n) : cut ((p v).val+1) =
      (univ.filter fun e ↦
        ¬ ((p (H.left e)).val ≤ (p v).val ↔ (p (H.right e)).val ≤ (p v).val)).card := by
    simp only [cut,Nat.lt_succ_iff]
  simp_rw [← step]
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    cases i with
    | zero => simp [cut]
    | succ i =>
      let v := p.symm ⟨i,Nat.lt_of_succ_lt_succ (mem_range.mp hi)⟩
      have eq : (p v).val = i := by simp [v]
      exact (congrArg (fun j ↦ cut (j+1)) eq.symm).le.trans
        (Finset.le_sup (f := fun u ↦ cut ((p u).val+1)) (mem_univ v))
  exact Finset.sup_le fun v _ ↦ Finset.le_sup (f := cut)
    (mem_range.mpr (Nat.succ_lt_succ (p v).isLt))

private lemma word_count [DecidableEq V] {a l : ℕ} (h : WordPackingAtMost H a)
    (F : Fin l → Finset E) (words : ∀ i, H.Word (F i))
    (disjoint : Pairwise fun i j ↦ Disjoint (F i) (F j)) : l ≤ a := by
  by_contra! many
  exact h ⟨fun i ↦ F (i.castLE many), fun _ ↦ words _,
    fun _ _ ne ↦ disjoint (fun e ↦ ne (Fin.ext (congrArg (Fin.val : Fin l → ℕ) e)))⟩

private lemma packed [Fintype V] [Fintype E] [DecidableEq V]
    (hb : Bounded H a q b) : WordPackingAtMost H a :=
  hb.1

private lemma compress {n m k : ℕ} {H : SignedGraph (Fin n) (Fin m)} (π : Fin n ↪ ℕ)
    (small : Cutwidth.width H π ≤ k) :
    ∃ f, SignedCycles.width H f ≤ k := by
  let X := univ.image π
  have card : X.card = n := by simp [X,card_image_of_injective _ π.injective]
  let r (x) : ↥X := ⟨π x,mem_image_of_mem _ (mem_univ x)⟩
  let f := (X.orderIsoOfFin card).symm
  have bij : Function.Bijective (fun i ↦ f (r i)) :=
    Finite.injective_iff_bijective.mp fun i j he ↦
      π.injective (congrArg Subtype.val (f.injective he))
  let p : Equiv.Perm (Fin n) := Equiv.ofBijective _ bij
  have cmp (x y) : (p x).val ≤ (p y).val ↔ π x ≤ π y := f.le_iff_le
  refine ⟨p,?_⟩
  change (univ.sup fun v ↦ (univ.filter fun e ↦
    ¬ ((p (H.left e)).val ≤ (p v).val ↔ (p (H.right e)).val ≤ (p v).val)).card) ≤ k
  simp only [cmp]
  exact small

lemma upper {n m : ℕ} (H : SignedGraph (Fin n) (Fin m))
    (loop : Loopless H) (hb : Bounded H a q b) :
    ∃ f, SignedCycles.width H f ≤ limit a q b := by
  have words := packed hb
  have imb : ∑ v, |imbalance H v| ≤ (b : ℤ) := by
    have p := Int.ofNat_le.mpr hb.2.2
    simpa [imbalance] using p
  obtain ⟨r,s,_,_,J,_,balanced,restrict⟩ := balancingTheEnds H a q b loop words hb.2.1 imb
  obtain ⟨π,h⟩ := globalOrder balanced
  exact compress _ ((restrict π).trans h)

private lemma power : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  let g := fun (a : ℕ) (p : ℕ × ℕ) ↦ p.2 * a
  have step : Primrec₂ g := Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst
  apply Primrec.of_eq (Primrec.nat_rec (Primrec.const 1) step)
  rintro ⟨a,j⟩
  change Nat.rec (motive := fun _ ↦ ℕ) 1 (fun i t ↦ g a (i,t)) j = a ^ j
  induction j with
  | zero => simp
  | succ j ih => simp [g,ih,pow_succ]

private lemma pairs : Primrec (fun n ↦ Nat.choose n 2) := by
  have step : Primrec₂ (fun i k : ℕ ↦ i + k) := Primrec.nat_add
  apply Primrec.of_eq (Primrec.nat_rec₁ 0 step)
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [Nat.choose_succ_succ,ih]

abbrev Params := ℕ × ℕ × ℕ

def ω (x : Params) := limit x.1 x.2.1 x.2.2

set_option maxHeartbeats 700000 in
lemma numeric : Primrec ω := by
  let d (x : Params) := aPlus x.1 x.2.2
  let e (x : Params) := cList x.1 x.2.2
  let t (x : Params) := cWit x.1 x.2.1 x.2.2
  let u (x : Params) := 2 * t x + 1
  let s (x : Params) := k₁ x.1 x.2.1 x.2.2
  let p (x : Params) := cRet x.1 x.2.2
  let l (x : Params) := cTr x.1 x.2.1 x.2.2
  have a : Primrec (fun x : Params ↦ x.1) := Primrec.fst
  have b : Primrec (fun x : Params ↦ x.2.2) := Primrec.snd.comp Primrec.snd
  have q : Primrec (fun x : Params ↦ x.2.1) := Primrec.fst.comp Primrec.snd
  have hd : Primrec d := Primrec.nat_max.comp (.const 1) (Primrec.nat_add.comp a b)
  have he : Primrec e := Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) hd) (.const 1)
  have ht : Primrec t := Primrec.nat_add.comp hd (power.comp (.const 18)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 17)
      (Primrec.nat_max.comp (Primrec.nat_add.comp (Primrec.nat_add.comp q b) (.const 1))
        (Primrec.nat_mul.comp (.const 4) (Primrec.nat_add.comp hd (.const 1))))) (.const 1)))
  have hu : Primrec u := Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) ht) (.const 1)
  have hs : Primrec s := Primrec.nat_add.comp hu
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 16) ht) (pairs.comp hu))
  have hp : Primrec p := Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp (pairs.comp he) (.const 2))
      (Primrec.nat_mul.comp (.const 3) he)) (.const 2)
  have i : Primrec (fun y : Params × ℕ × ℕ ↦ y.2.1) := Primrec.fst.comp Primrec.snd
  have r : Primrec (fun y : Params × ℕ × ℕ ↦ y.2.2) := Primrec.snd.comp Primrec.snd
  have hl : Primrec l := by
    let step (x : Params) (y : ℕ × ℕ) := y.2 + 2 * d x * y.2 ^ (2+y.1)
    have hstep : Primrec₂ step := Primrec.nat_add.comp r
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2) (hd.comp Primrec.fst))
        (power.comp r (Primrec.nat_add.comp (.const 2) i)))
    apply Primrec.of_eq (Primrec.nat_rec' (Primrec.nat_sub.comp he (.const 2)) hs hstep)
    intro x
    unfold l cTr
    change Nat.rec (motive := fun _ ↦ ℕ) (s x) (fun j k ↦ step x (j,k)) (e x - 2) =
      (List.range' 2 (e x - 2)).foldl (fun k j ↦ k + 2 * d x * k ^ j) (s x)
    generalize e x - 2 = n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range'_1_concat,List.foldl_append]
      exact congrArg (fun k ↦ step x (n,k)) ih
  have hh : Primrec (fun x : Params ↦ h x.1 x.2.2 (l x)) := by
    let step (x : Params) (y : ℕ × ℕ) :=
      1 + 2 ^ (y.1+1) * (1+y.2) ^ (y.1+1) * (y.1+2) ^ (y.1+2) * p x
    have j := Primrec.nat_add.comp i (.const 1)
    have k := Primrec.nat_add.comp i (.const 2)
    have hstep : Primrec₂ step := Primrec.nat_add.comp (.const 1) (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (power.comp (.const 2) j)
        (power.comp (Primrec.nat_add.comp (.const 1) r) j)) (power.comp k k)) (hp.comp Primrec.fst))
    apply Primrec.of_eq (Primrec.nat_rec' hl (Primrec.const 0) hstep)
    intro x
    change Nat.rec (motive := fun _ ↦ ℕ) 0 (fun j k ↦ step x (j,k)) (l x) = h x.1 x.2.2 (l x)
    generalize l x = n
    induction n with
    | zero => rfl
    | succ n ih => rw [h]; exact congrArg (fun k ↦ step x (n,k)) ih
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 4) hd)
    (Primrec.nat_mul.comp hl (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) hh)
      (.const 1)))) hl

def deletion (x : Params) :=
  let k := 2 * ω x * (1 + 2 * ω x) * (x.1 + x.2.1)
  8 * k + 64 * k ^ 2

lemma deletion_numeric : Primrec deletion := by
  have ha : Primrec (fun x : Params ↦ x.1 + x.2.1) :=
    Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hw := Primrec.nat_mul.comp (.const 2) numeric
  have hk := Primrec.nat_mul.comp (Primrec.nat_mul.comp hw
    (Primrec.nat_add.comp (.const 1) hw)) ha
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 8) hk)
    (Primrec.nat_mul.comp (.const 64) (power.comp hk (.const 2)))

end cutwidthAndBalancing_aux_layout

namespace cutwidthAndBalancing_aux_deletions

open Finset

variable {n m a q b w : ℕ} {H : SignedGraph (Fin n) (Fin m)}

def object (H : SignedGraph (Fin n) (Fin m)) (U : Set (Fin n)) :=
  ∃ C : H.Cycle, U = Set.range C.vertex ∧ (C.Unbalanced ∨ H.Word (univ.image C.edge))

lemma packs (hb : Bounded H a q b) (S : Finset (Set (Fin n)))
    (bad : ∀ U ∈ S, object H U) (dis : (↑S : Set (Set (Fin n))).Pairwise Disjoint) :
    S.card ≤ a + q := by
  choose C eq h using fun i : S ↦ bad i.val i.property
  have d (i j : S) (ne : i ≠ j) : Disjoint (Set.range (C i).vertex) (Set.range (C j).vertex) := by
    rw [← eq,← eq]
    exact dis i.property j.property (fun p ↦ ne (Subtype.ext p))
  let U := univ.filter fun i ↦ (C i).Unbalanced
  let W := univ.filter fun i ↦ ¬ (C i).Unbalanced
  have few : U.card ≤ q := by
    by_contra! many
    let f (i : Fin (q+1)) := U.equivFin.symm (i.castLE many)
    refine hb.2.1 ⟨fun i ↦ C (f i).val,fun i ↦ (mem_filter.mp (f i).property).2,?_⟩
    intro i j ne
    exact d _ _ fun e ↦ ne (Fin.ext (congrArg (Fin.val : Fin U.card → ℕ) (U.equivFin.symm.injective (Subtype.ext e))))
  have words : W.card ≤ a := by
    let f := W.equivFin.symm
    refine cutwidthAndBalancing_aux_layout.word_count
      (cutwidthAndBalancing_aux_layout.packed hb) (fun i ↦ univ.image (C (f i).val).edge) (fun i ↦
      (h _).resolve_left (mem_filter.mp (f i).property).2) ?_
    have left (i : S) (e) (he : e ∈ univ.image (C i).edge) :
        H.left e ∈ Set.range (C i).vertex := by
      obtain ⟨k,_,rfl⟩ := mem_image.mp he
      rcases (C i).follows k with h|h
      · exact ⟨_,h.1.symm⟩
      exact ⟨_,h.1.symm⟩
    intro i j ne
    exact disjoint_left.mpr fun e he hf ↦ Set.disjoint_left.mp
      (d (f i).val (f j).val fun h ↦ ne (f.injective (Subtype.ext h))) (left _ _ he) (left _ _ hf)
  have size : U.card + W.card = S.card := by
    simpa [U,W] using card_filter_add_card_filter_not (s := univ) (fun i ↦ (C i).Unbalanced)
  omega

lemma constant {k : ℕ} {α : Type} (f : Fin k → α)
    (step : ∀ i, f i = f (SignedGraph.next i)) (i j : Fin k) : f i = f j := by
  let z : Fin k := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
  have aux (x : Fin k) : f x = f z := by
    cases k with
    | zero => exact Fin.elim0 x
    | succ k =>
      induction x using Fin.induction with
      | zero => exact congrArg f (Fin.ext rfl)
      | succ x ih =>
        have eq : SignedGraph.next x.castSucc = x.succ :=
          Fin.ext (by simp [SignedGraph.next, Nat.mod_eq_of_lt (show x.val + 1 < k + 1 from x.succ.isLt)])
        exact ((step x.castSucc).trans (congrArg f eq)).symm.trans ih
  exact (aux i).trans (aux j).symm

def crossing (H : SignedGraph (Fin n) (Fin m)) (p : Equiv.Perm (Fin n)) (k : ℕ) :=
  univ.filter fun e ↦ ¬((p (H.left e)).val < k ↔ (p (H.right e)).val < k)

lemma crossSize {p : Equiv.Perm (Fin n)} (small : SignedCycles.width H p ≤ w)
    (k : ℕ) (hk : k ≤ n) : (crossing H p k).card ≤ w := by
  rw [← cutwidthAndBalancing_aux_layout.ranks] at small
  exact (Finset.le_sup (f := fun i ↦ (crossing H p i).card)
    (mem_range.mpr (Nat.lt_succ_of_le hk))).trans small

def Hit (H : SignedGraph (Fin n) (Fin m)) (X : Finset (Fin n)) :=
  ∀ C : H.Cycle, (C.Unbalanced ∨ H.Word (univ.image C.edge)) → ∃ i, C.vertex i ∈ X

lemma switching {X : Finset (Fin n)} (hl : Loopless H) (hit : Hit H X) :
    ∃ s, Switches H X ∅ s := by
  let J : Cut.PortGraph (Fin n) (Fin m) Empty Unit :=
    ⟨H,hl,Empty.elim,Empty.elim,∅,fun _ ↦ (),fun _ ↦ ()⟩
  let U := {v | v ∉ X}
  have no : ¬ J.UnbalancedIn U := by
    rintro ⟨C,h,sub⟩
    obtain ⟨i,hi⟩ := hit C (.inl h)
    exact sub (Set.mem_range_self i) hi
  obtain ⟨η,factor⟩ := (Cut.unbalancedClosedWalks J).2.1 U no
  refine ⟨fun v ↦ if hv : v ∉ X then η ⟨v,hv⟩ else 1,?_⟩
  intro e _ l r
  have eq : -(H.ε e * H.ε' e) = η ⟨H.left e,l⟩ * η ⟨H.right e,r⟩ :=
    factor e _ _ (.inl ⟨rfl,rfl⟩)
  simp only [SignedGraph.switch,l,r]
  rcases Int.units_eq_one_or (η ⟨H.left e,l⟩) with a|a <;>
    rcases Int.units_eq_one_or (η ⟨H.right e,r⟩) with b|b <;>
    rcases Int.units_eq_one_or (H.ε' e) with d|d <;>
    rcases Int.units_eq_one_or (H.ε e) with g|g <;> simp [a,b,d,g] at eq ⊢

lemma noCycle {X : Finset (Fin n)} {s : Fin n → ℤˣ}
    (hl : Loopless H) (hq : H.PackingAtMost q) (hit : Hit H X) (hs : Switches H X ∅ s)
    (C : Words.DirectedCycle H) (avoids : ∀ i, (C.state i).1 ∉ X) : False := by
  let color (i) := s (C.state i).1 * (C.state i).2
  have step (i) : color i = color (SignedGraph.next i) := by
    have l := avoids i
    have r := avoids (SignedGraph.next i)
    have sw := hs (C.edge i) (notMem_empty _)
    unfold color
    rcases C.follows i with ⟨u,v⟩|⟨u,v⟩ <;> rw [u] at l ⊢ <;> rw [v] at r ⊢ <;>
      simp only [SignedGraph.switch,SignedGraph.mate,mul_neg] at l r sw ⊢
    · exact sw l r
    rw [sw r l,neg_neg]
  have free : Words.MateFree C.states := by
    rintro x ⟨i,rfl⟩ y ⟨j,rfl⟩ eq
    have h := constant color step i j
    unfold color at h
    rw [eq] at h
    exact Prod.ext eq (mul_left_cancel h)
  obtain ⟨D,vertices,edges,word,_⟩ :=
    (Words.signsAlongTheDoubleCover H hl hq (fun _ ↦ ())).2.2 C free
  have eq : (univ.image D.edge) = (univ.image C.edge) := by
    ext e
    simpa using (show e ∈ List.ofFn D.edge ↔ e ∈ List.ofFn C.edge from edges ▸ Iff.rfl)
  have dec : (fun a b : Fin m ↦ Classical.propDecidable (a = b)) = instDecidableEqFin m :=
    Subsingleton.elim _ _
  have dn : (fun a b : Fin n ↦ Classical.propDecidable (a = b)) = instDecidableEqFin n :=
    Subsingleton.elim _ _
  rw [dec,dn] at word
  obtain ⟨i,h⟩ := hit D (.inr (by rw [eq]; exact word))
  have hi : D.vertex i ∈ List.ofFn D.vertex := List.mem_ofFn.mpr ⟨i,rfl⟩
  rw [vertices,List.mem_ofFn] at hi
  obtain ⟨j,hj⟩ := hi
  exact avoids j (hj.symm ▸ h)

lemma acyclic {X : Finset (Fin n)} {s : Fin n → ℤˣ}
    (hl : Loopless H) (hq : H.PackingAtMost q) (hit : Hit H X) (hs : Switches H X ∅ s) :
    AcyclicAfter H X ∅ := by
  intro C
  let _ : DecidableEq (Fin n × ℤˣ) := Classical.typeDecidableEq _
  left
  by_contra! avoid
  let D := SignedCycles.cover H (fun _ ↦ ())
  let L := C.arcs
  have pos : 0 < L.length := List.length_pos_iff.mpr C.nonempty
  let v := fun i : Fin L.length ↦ D.tail (L.get i)
  have inj : Function.Injective v := by
    intro i j eq
    exact List.nodup_iff_injective_get.mp (List.Nodup.of_map _ C.nodupVerts)
      (List.inj_on_of_nodup_map C.nodupVerts (List.get_mem _ _) (List.get_mem _ _) eq)
  have adj (i : Fin L.length) : D.head (L.get i) = v (SignedGraph.next i) := by
    have spec := WalkIndices.endpoints C.follows
    by_cases lt : i.val + 1 < L.length
    · exact (spec i).2.1 _ (Nat.mod_eq_of_lt lt).symm
    have eq : i.val + 1 = L.length := by omega
    exact ((spec i).2.2 eq).trans (C.closed.trans
      ((spec (SignedGraph.next i)).1 (by simp [SignedGraph.next,eq,L])).symm)
  let f := fun i : Fin L.length ↦ (L.get i).1
  have step (i) : H.CoverArc (f i) (v i) (v (SignedGraph.next i)) := by
    rw [← adj]
    unfold f v
    rcases L.get i with ⟨e,_|_⟩
    · exact Or.inr ⟨rfl,rfl⟩
    exact Or.inl ⟨rfl,rfl⟩
  exact noCycle hl hq hit hs ⟨L.length,pos,⟨v,inj⟩,f,step⟩ fun i ↦
    avoid _ (List.mem_toFinset.mpr (List.mem_map_of_mem (L.get_mem i)))

def incident (H : SignedGraph (Fin n) (Fin m)) (v : Fin n) :=
  univ.filter fun e ↦ H.left e = v ∨ H.right e = v

lemma degree (hl : Loopless H) {p : Equiv.Perm (Fin n)}
    (small : SignedCycles.width H p ≤ w) (v : Fin n) :
    (incident H v).card ≤ 2*w := by
  let k := (p v).val
  have sub : incident H v ⊆ crossing H p k ∪ crossing H p (k+1) := by
    intro e he
    have ne := (p.injective.ne (hl e))
    have h : (p (H.left e)).val ≠ (p (H.right e)).val := fun h ↦ ne (Fin.ext h)
    simp only [crossing,mem_union,mem_filter,mem_univ,true_and,k]
    rcases (mem_filter.mp he).2 with rfl|rfl <;> omega
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (crossSize small _ (p v).isLt.le) (crossSize small _ (p v).isLt)))

lemma edges {X : Finset (Fin n)} {s : Fin n → ℤˣ} (hs : Switches H X ∅ s)
    (acyc : AcyclicAfter H X ∅) :
    let F := X.biUnion (incident H)
    AcyclicAfter H ∅ F ∧ Switches H ∅ F s ∧ (∀ C : H.Cycle, (∃ i, C.vertex i ∈ X) →
      ∃ i, C.edge i ∈ F) := by
  intro F
  have mem (v) (hv : v ∈ X) (e) (he : H.left e = v ∨ H.right e = v) : e ∈ F :=
    mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  refine ⟨?_,fun e h _ _ ↦ hs e (notMem_empty _)
    (fun a ↦ h (mem _ a _ (.inl rfl))) (fun a ↦ h (mem _ a _ (.inr rfl))),?_⟩
  · intro C
    right
    let _ : DecidableEq (Fin n × ℤˣ) := Classical.typeDecidableEq _
    rcases acyc C with ⟨u,h,hx⟩|⟨a,_,no⟩
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      refine ⟨a,ha,mem _ hx _ ?_⟩
      rcases a with ⟨e,_|_⟩
      · exact .inr rfl
      exact .inl rfl
    exact (notMem_empty _ no).elim
  rintro C ⟨i,hi⟩
  exact ⟨i,mem _ hi _ ((C.follows i).imp And.left And.right)⟩

end cutwidthAndBalancing_aux_deletions

namespace cutwidthAndBalancing_aux_round

open Finset Shared Shared.Stable GroupSFM

variable {n m k : ℕ} {H : SignedGraph (Fin n) (Fin m)}

/-- A switching on the graph with the given edge set removed. -/
private lemma switchOff (hl : Loopless H) {F : Finset (Fin m)}
    (hit : ∀ C : H.Cycle, C.Unbalanced → ∃ i, C.edge i ∈ F) :
    ∃ s, Switches H ∅ F s := by
  let E := {e : Fin m // e ∉ F}
  let K : SignedGraph (Fin n) E := ⟨fun e ↦ H.left e.val,fun e ↦ H.right e.val,
    fun e ↦ H.ε e.val,fun e ↦ H.ε' e.val⟩
  let J : Cut.PortGraph (Fin n) E Empty Unit :=
    ⟨K,fun e ↦ hl e.val,Empty.elim,Empty.elim,∅,fun _ ↦ (),fun _ ↦ ()⟩
  have no : ¬ J.UnbalancedIn Set.univ := by
    rintro ⟨C,bad,_⟩
    let D : H.Cycle := ⟨C.length,C.positive,C.vertex,
      C.edge.trans (Function.Embedding.subtype (· ∉ F)),C.follows⟩
    obtain ⟨i,hi⟩ := hit D bad
    exact (C.edge i).property hi
  obtain ⟨s,eq⟩ := (Cut.unbalancedClosedWalks J).2.1 _ no
  let t : Fin n → ℤˣ := fun v ↦ s ⟨v,Set.mem_univ _⟩
  refine ⟨t,fun e he _ _ ↦ ?_⟩
  have h : -(H.ε e * H.ε' e) = t (H.left e) * t (H.right e) :=
    eq ⟨e,he⟩ _ _ (.inl ⟨rfl,rfl⟩)
  simp only [SignedGraph.switch]
  rcases Int.units_eq_one_or (t (H.left e)) with x|x <;>
    rcases Int.units_eq_one_or (t (H.right e)) with y|y <;>
    rcases Int.units_eq_one_or (H.ε e) with a|a <;>
    rcases Int.units_eq_one_or (H.ε' e) with b|b <;> simp [x,y,a,b] at h ⊢

private def sign (b : Bool) : ℤ := if b then -1 else 1

private def coeff (H : SignedGraph (Fin n) (Fin m)) : Rows n m → Cols n m → ℤ
  | .inl _, .inl _ => 0
  | .inl i, .inr (j,v) => if j = i then if v = i then -1 else 0 else 0
  | .inr (_,e,_), .inl a => if a = e then -1 else 0
  | .inr (i,e,b), .inr (j,v) => if j = i then sign b * H.incidence v e else 0

private def lp (H : SignedGraph (Fin n) (Fin m)) : FiniteLP.Problem (Rows n m) (Cols n m) :=
  ⟨Matrix.of (coeff H),Sum.elim (fun _ ↦ -1) (fun _ ↦ 0),Sum.elim (fun _ ↦ -1) (fun _ ↦ 0)⟩

private lemma ternary (hl : Loopless H) : (lp H).Small 1 := by
  rintro (i|⟨i,e,b⟩) (a|⟨j,v⟩)
  · simp [lp,coeff]
  · simp [lp,coeff]; split_ifs <;> decide
  · simp [lp,coeff]; split <;> decide
  have ne := hl e
  rcases Int.units_eq_one_or (H.ε e) with s|s <;>
    rcases Int.units_eq_one_or (H.ε' e) with t|t <;> cases b <;>
    simp [lp,coeff,sign,SignedGraph.incidence,s,t] <;> split_ifs <;>
    first | decide | subst_vars; exact (ne (by solve | assumption | symm; assumption)).elim

private lemma evaluate (H : SignedGraph (Fin n) (Fin m)) (x : Cols n m → ℤ) :
    (∀ i, ((lp H).A *ᵥ x) (.inl i) = -x (.inr (i,i))) ∧
    ∀ i e b, ((lp H).A *ᵥ x) (.inr (i,e,b)) = -x (.inl e) + sign b *
      ((H.ε e : ℤ) * x (.inr (i,H.left e)) + (H.ε' e : ℤ) * x (.inr (i,H.right e))) := by
  constructor
  · intro i
    simp [mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,lp,coeff,ite_mul]
  intro i e b
  simp [mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,lp,coeff,ite_mul,
    SignedGraph.incidence,mul_add,add_mul,mul_ite,sum_add_distrib,mul_assoc]

private lemma objective (H : SignedGraph (Fin n) (Fin m)) (x : Cols n m → ℤ) :
    (lp H).c ⬝ᵥ x = -∑ e, x (.inl e) := by simp [dotProduct,lp,Fintype.sum_sum_type]

private def prototype (F : Finset (Fin m)) (s : Fin n → ℤˣ) : Cols n m → ℤ :=
  Sum.elim (fun e ↦ if e ∈ F then 2 else 0) (fun p ↦ (s p.1 : ℤ) * s p.2)

private lemma feasible {F : Finset (Fin m)} {s : Fin n → ℤˣ} (h : Switches H ∅ F s) :
    (lp H).A *ᵥ prototype F s ≤ (lp H).b := by
  rintro (i|⟨i,e,b⟩)
  · rw [(evaluate _ _).1]
    rcases Int.units_eq_one_or (s i) with x|x <;> simp [prototype,x,lp]
  rw [(evaluate _ _).2]
  change -(if e ∈ F then 2 else 0) + sign b * ((H.ε e : ℤ) * (s i * (s (H.left e) : ℤ)) +
    (H.ε' e : ℤ) * (s i * (s (H.right e) : ℤ))) ≤ 0
  by_cases he : e ∈ F
  · rw [ite_eq_left he]
    have mag (u : ℤˣ) (v : ℤˣ) : |(u : ℤ) * (s i * (v : ℤ))| = 1 := by
      have uabs (w : ℤˣ) : |(w : ℤ)| = 1 := by
        rcases Int.units_eq_one_or w with e|e <;> simp [e]
      simp [abs_mul,uabs]
    have bnd := abs_add_le ((H.ε e : ℤ) * (s i * (s (H.left e) : ℤ)))
      ((H.ε' e : ℤ) * (s i * (s (H.right e) : ℤ)))
    rw [mag,mag,abs_le] at bnd
    cases b <;> simp [sign] <;> omega
  have eq := congrArg (fun u : ℤˣ ↦ (u : ℤ)) (h e he (notMem_empty _) (notMem_empty _))
  simp only [SignedGraph.switch,Units.val_mul,Units.val_neg] at eq
  rw [ite_eq_right he,show (H.ε e : ℤ) * (s i * (s (H.left e) : ℤ)) +
      (H.ε' e : ℤ) * (s i * (s (H.right e) : ℤ)) = 0 by linear_combination (s i : ℤ) * eq]
  simp

private lemma ok (H : SignedGraph (Fin n) (Fin m)) : (lp H).Ok := by
  constructor
  · let x := prototype (univ : Finset (Fin m)) (fun _ : Fin n ↦ 1)
    have h : (lp H).A *ᵥ x ≤ (lp H).b :=
      feasible (F := univ) (s := fun _ ↦ 1) (fun e he ↦ (he (mem_univ e)).elim)
    refine ⟨fun j ↦ (x j : ℚ),fun i ↦ ?_⟩
    have eq : (overQ (lp H).A *ᵥ fun j ↦ (x j : ℚ)) i = (((lp H).A *ᵥ x) i : ℚ) := by
      simp [overQ,mulVec,dotProduct]
    exact eq.trans_le (Int.cast_le.mpr (h i))
  intro z hz
  by_cases hn : 0 < n
  · let u : Fin n := ⟨0,hn⟩
    have pos (e : Fin m) : 0 ≤ z (.inl e) := by
      have lo := hz (.inr (u,e,false))
      have hi := hz (.inr (u,e,true))
      simp [lp,mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,coeff,ite_mul,
        sign] at lo hi
      linarith
    simpa [lp,dotProduct,Fintype.sum_sum_type] using sum_nonneg (s := univ) (fun e _ ↦ pos e)
  have hempty : IsEmpty (Fin m) := ⟨fun e ↦ hn (Nat.zero_lt_of_lt (H.left e).isLt)⟩
  simp [lp,dotProduct,Fintype.sum_sum_type]

private abbrev Cert (H : SignedGraph (Fin n) (Fin m))
    (Z : FiniteLP.Witness (Rows n m) (Cols n m)) := (lp H).Cert Z

variable {Z : FiniteLP.Witness (Rows n m) (Cols n m)}

private lemma total_le (hl : Loopless H) (h : CanBalance H k) (hz : Cert H Z) :
    ∑ e : Fin m, Z.x (.inl e) ≤ (Z.p : ℤ) * (2*k) := by
  obtain ⟨F,size,hit⟩ := h
  obtain ⟨s,hs⟩ := switchOff hl hit
  have weak : (Z.q : ℤ) * ((lp H).c ⬝ᵥ prototype F s) ≤ (lp H).b ⬝ᵥ Z.y := by
    rw [← smul_eq_mul,← smul_dotProduct,← hz.dual,mulVec_transpose,
      ← dotProduct_mulVec, dotProduct_comm]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (feasible hs i) (hz.nonneg i)
  have v : (lp H).c ⬝ᵥ prototype F s = -(2 * (F.card : ℤ)) := by
    rw [objective]
    simp [prototype,mul_comm]
  rw [v] at weak
  have strong := hz.tight
  rw [objective] at strong
  have t := mul_le_mul_of_nonneg_left weak (Nat.cast_nonneg (α := ℤ) Z.p)
  rw [← strong] at t
  have q : 0 < (Z.q : ℤ) := by exact_mod_cast hz.denom
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Int.ofNat_le.mpr size) (by decide : (0:ℤ) ≤ 2)) (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_left _ q
  linarith

private def len (Z : FiniteLP.Witness (Rows n m) (Cols n m)) (e : Fin m) : ℤ :=
  4 * Z.x (.inl e)

private def dist (Z : FiniteLP.Witness (Rows n m) (Cols n m)) (i v : Fin n) : ℤ :=
  4 * ((Z.p : ℤ) - |Z.x (.inr (i,v))|)

private def spin (Z : FiniteLP.Witness (Rows n m) (Cols n m)) (i v : Fin n) : ℤˣ :=
  if Z.x (.inr (i,v)) < 0 then -1 else 1

private lemma origin (hz : Cert H Z) (i : Fin n) : dist Z i i ≤ 0 := by
  have h := hz.primal (.inl i)
  rw [(evaluate _ _).1] at h
  change -Z.x (.inr (i,i)) ≤ (Z.p : ℤ) * -1 at h
  unfold dist
  have := le_abs_self (Z.x (.inr (i,i)))
  omega

private lemma lipschitz (hz : Cert H Z) (i : Fin n) (e : Fin m) :
    |dist Z i (H.left e) - dist Z i (H.right e)| ≤ len Z e ∧
    (len Z e < Z.p → dist Z i (H.left e) ≤ 3 * Z.p → dist Z i (H.right e) ≤ 3 * Z.p →
      (H.switch (spin Z i)).ε e = -(H.switch (spin Z i)).ε' e) := by
  have hi := hz.primal (.inr (i,e,false))
  have lo := hz.primal (.inr (i,e,true))
  rw [(evaluate _ _).2] at hi lo
  rcases Int.units_eq_one_or (H.ε e) with s|s <;>
    rcases Int.units_eq_one_or (H.ε' e) with t|t <;>
    simp [lp,sign,s,t,dist,len,abs_eq_max_neg,SignedGraph.switch,spin] at hi lo ⊢ <;>
    constructor
  all_goals first | omega | intro a b c; split_ifs <;> first | decide | omega

private lemma nonneg (hz : Cert H Z) (e : Fin m) : 0 ≤ len Z e :=
  (abs_nonneg _).trans (lipschitz hz (H.left e) e).1

private lemma total (hl : Loopless H) (hk : CanBalance H k) (hz : Cert H Z) :
    ∑ e, len Z e ≤ (8 * (k : ℤ)) * Z.p := by
  unfold len
  rw [← mul_sum]
  linarith [total_le hl hk hz]

private def short (Z : FiniteLP.Witness (Rows n m) (Cols n m)) :=
  univ.filter (fun e ↦ len Z e < Z.p)

private def inside (H : SignedGraph (Fin n) (Fin m))
    (Z : FiniteLP.Witness (Rows n m) (Cols n m)) (U : Finset (Fin n)) :=
  (short Z).filter (fun e ↦ H.left e ∈ U ∧ H.right e ∈ U)

private def boundary (H : SignedGraph (Fin n) (Fin m))
    (Z : FiniteLP.Witness (Rows n m) (Cols n m)) (U : Finset (Fin n)) (i : Fin n) (r : ℤ) :=
  (inside H Z U).filter fun e ↦ ¬ (dist Z i (H.left e) ≤ r ↔ dist Z i (H.right e) ≤ r)

private def rest (Z : FiniteLP.Witness (Rows n m) (Cols n m)) (U : Finset (Fin n))
    (i : Fin n) (r : ℤ) := U.filter fun v ↦ r < dist Z i v

private lemma crossings (hz : Cert H Z) (U : Finset (Fin n)) (i : Fin n) (a : ℤ)
    (E : Finset (Fin m))
    (sub : ∀ r ∈ Ico a (a + Z.p), boundary H Z U i r ⊆ E) :
    ∑ r ∈ Ico a (a + Z.p), ((boundary H Z U i r).card : ℤ) ≤ ∑ e ∈ E, len Z e := by
  let I := Ico a (a + Z.p)
  let f := fun (r : ℤ) (e : Fin m) ↦ if e ∈ boundary H Z U i r then (1 : ℤ) else 0
  calc
    _ = ∑ r ∈ I, ∑ e ∈ E, f r e := by
      refine sum_congr rfl fun r hr ↦ ?_
      rw [show ∑ e ∈ E, f r e = ∑ e ∈ boundary H Z U i r, (1:ℤ) by
        simp only [f,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub r hr)]]
      simp
    _ = ∑ e ∈ E, ∑ r ∈ I, f r e := sum_comm
    _ ≤ _ := by
      refine sum_le_sum fun e _ ↦ ?_
      let x := dist Z i (H.left e)
      let y := dist Z i (H.right e)
      have sub' : I.filter (fun r ↦ e ∈ boundary H Z U i r) ⊆ Ico (min x y) (max x y) := by
        intro r hr
        have h : ¬ (x ≤ r ↔ y ≤ r) := (mem_filter.mp (mem_filter.mp hr).2).2
        rw [mem_Ico]
        omega
      have size := card_le_card sub'
      have h : |x - y| ≤ len Z e := (lipschitz hz i e).1
      rw [abs_le] at h
      simp only [f,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      rw [Int.card_Ico] at size
      omega

private def candidate (Z : FiniteLP.Witness (Rows n m) (Cols n m)) (i : Fin n) (a : ℤ)
    (v : Fin n) := if dist Z i v < a + Z.p then max a (dist Z i v) else a

private def count (H : SignedGraph (Fin n) (Fin m))
    (Z : FiniteLP.Witness (Rows n m) (Cols n m)) (U : Finset (Fin n)) (i : Fin n) (a : ℤ)
    (v : Fin n) := (boundary H Z U i (candidate Z i a v)).card

private lemma minimizer (H : SignedGraph (Fin n) (Fin m))
    (Z : FiniteLP.Witness (Rows n m) (Cols n m)) (U : Finset (Fin n)) (i : Fin n) (a : ℤ) :
    ∃ v, ∀ w, count H Z U i a v ≤ count H Z U i a w := by
  obtain ⟨v,_,h⟩ := exists_min_image univ (count H Z U i a) ⟨i,mem_univ _⟩
  exact ⟨v,fun w ↦ h w (mem_univ _)⟩

private def best (H : SignedGraph (Fin n) (Fin m))
    (Z : FiniteLP.Witness (Rows n m) (Cols n m)) (U : Finset (Fin n)) (i : Fin n) (a : ℤ) :=
  candidate Z i a (Machine.pick (minimizer H Z U i a))

private lemma best_mem (hz : Cert H Z) (U : Finset (Fin n)) (i : Fin n) (a : ℤ) :
    best H Z U i a ∈ Ico a (a + Z.p) := by
  have := hz.pos
  rw [mem_Ico]
  unfold best candidate
  split <;> omega

private lemma best_le (hz : Cert H Z) (U : Finset (Fin n)) (i : Fin n) {a r : ℤ}
    (ha : 0 ≤ a) (hr : r ∈ Ico a (a + Z.p)) :
    (boundary H Z U i (best H Z U i a)).card ≤ (boundary H Z U i r).card := by
  rw [mem_Ico] at hr
  obtain ⟨v,hv,hm⟩ := exists_max_image (univ.filter fun v ↦ dist Z i v ≤ r) (dist Z i)
    ⟨i,mem_filter.mpr ⟨mem_univ _,(origin hz i).trans (ha.trans hr.1)⟩⟩
  have hv := (mem_filter.mp hv).2
  have eq (w : Fin n) : dist Z i w ≤ candidate Z i a v ↔ dist Z i w ≤ r := by
    unfold candidate
    rw [ite_eq_left (hv.trans_lt hr.2)]
    exact ⟨fun h ↦ h.trans (max_le hr.1 hv), fun h ↦ le_max_of_le_right
      (hm w (mem_filter.mpr ⟨mem_univ _,h⟩))⟩
  have same : boundary H Z U i (candidate Z i a v) = boundary H Z U i r := by
    ext
    simp only [boundary,mem_filter,eq]
  rw [← same]
  exact Machine.pick_spec (minimizer H Z U i a) v

private def radius (H : SignedGraph (Fin n) (Fin m))
    (Z : FiniteLP.Witness (Rows n m) (Cols n m)) (U : Finset (Fin n)) (i : Fin n) :=
  let r := best H Z U i Z.p
  if (boundary H Z U i r).card = 0 then r else best H Z U i (2 * Z.p)

private lemma range_radius (hz : Cert H Z) (U : Finset (Fin n)) (i : Fin n) :
    0 ≤ radius H Z U i ∧ radius H Z U i ≤ 3 * Z.p := by
  have := mem_Ico.mp (best_mem hz U i Z.p)
  have := mem_Ico.mp (best_mem hz U i (2 * Z.p))
  unfold radius
  dsimp only
  split <;> omega

private lemma mass_drop (hz : Cert H Z) (U : Finset (Fin n)) (i : Fin n) (r : ℤ)
    (hr : 2 * Z.p ≤ r)
    (h : (boundary H Z U i (best H Z U i Z.p)).card ≠ 0) :
    (Z.p : ℤ) ≤ ∑ e ∈ inside H Z U \ inside H Z (rest Z U i r), len Z e := by
  have sub : ∀ t ∈ Ico (Z.p : ℤ) ((Z.p : ℤ) + Z.p), boundary H Z U i t ⊆
      inside H Z U \ inside H Z (rest Z U i r) := by
    intro t ht e he
    obtain ⟨eU,ed⟩ := mem_filter.mp he
    refine mem_sdiff.mpr ⟨eU,fun bad ↦ ?_⟩
    obtain ⟨l,r'⟩ := (mem_filter.mp bad).2
    have l := (mem_filter.mp l).2
    have r' := (mem_filter.mp r').2
    have := mem_Ico.mp ht
    omega
  refine le_trans ?_ (crossings hz U i _ _ sub)
  calc
    _ = ∑ _t ∈ Ico (Z.p : ℤ) ((Z.p : ℤ) + Z.p), (1:ℤ) := by simp
    _ ≤ _ := by
      refine sum_le_sum fun t ht ↦ ?_
      have := best_le hz U i (Nat.cast_nonneg _) ht
      omega

private lemma few (hl : Loopless H) (hk : CanBalance H k) (hz : Cert H Z)
    (U : Finset (Fin n)) (i : Fin n) (a : ℤ) (ha : 0 ≤ a) :
    ((boundary H Z U i (best H Z U i a)).card : ℤ) ≤ 8 * k := by
  have sum := (crossings hz U i a univ fun _ _ ↦ subset_univ _).trans (total hl hk hz)
  refine le_of_mul_le_mul_right (le_trans ?_ sum) (by exact_mod_cast hz.pos)
  rw [mul_comm]
  have eq : ((Ico a (a + Z.p)).card : ℤ) = Z.p := by simp
  conv_lhs => lhs; rw [← eq]
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun r hr ↦ Int.ofNat_le.mpr (best_le hz U i ha hr)

/-- Isolated balls need no charge. Every other ball consumes at least one
eighth of a unit of length on edges that leave the remaining graph. -/
private lemma pay (hl : Loopless H) (hk : CanBalance H k) (hz : Cert H Z)
    (U : Finset (Fin n)) (i : Fin n) :
    let r := radius H Z U i
    (Z.p : ℤ) * (boundary H Z U i r).card ≤
      (8 * (k : ℤ)) * ∑ e ∈ inside H Z U \ inside H Z (rest Z U i r), len Z e := by
  unfold radius
  dsimp only
  split
  · rename_i zero
    rw [zero,Nat.cast_zero,mul_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun e _ ↦ nonneg hz e)
  rename_i h
  rw [mul_comm]
  exact mul_le_mul (few hl hk hz U i _ (by positivity))
    (mass_drop hz U i _ (mem_Ico.mp (best_mem hz U i (2*Z.p))).1 h)
    (Nat.cast_nonneg _) (by positivity)

private abbrev State (n : ℕ) := Finset (Fin n) × (Fin n → ℤˣ)

private def step (H : SignedGraph (Fin n) (Fin m))
    (Z : FiniteLP.Witness (Rows n m) (Cols n m)) (S : State n) (i : Fin n) : State n :=
  let r := radius H Z S.1 i
  (rest Z S.1 i r, fun v ↦ if v ∈ S.1 ∧ dist Z i v ≤ r then spin Z i v else S.2 v)

def bad (H : SignedGraph (Fin n) (Fin m)) (s : Fin n → ℤˣ) :=
  univ.filter fun e ↦ (H.switch s).ε e ≠ -(H.switch s).ε' e

private def lost (H : SignedGraph (Fin n) (Fin m))
    (Z : FiniteLP.Witness (Rows n m) (Cols n m)) (S : State n) :=
  (short Z \ inside H Z S.1).filter fun e ↦
    H.left e ∈ S.1 ∨ H.right e ∈ S.1 ∨ e ∈ bad H S.2

private lemma charge (hz : Cert H Z) (S : State n) (i : Fin n) :
    lost H Z (step H Z S i) ⊆ lost H Z S ∪ boundary H Z S.1 i (radius H Z S.1 i) := by
  let r := radius H Z S.1 i
  let T := step H Z S i
  intro e he
  change e ∈ lost H Z T at he
  obtain ⟨h,wrong⟩ := mem_filter.mp he
  obtain ⟨sh,out⟩ := mem_sdiff.mp h
  have sub : T.1 ⊆ S.1 := filter_subset ..
  rw [mem_union]
  by_cases inside₀ : e ∈ inside H Z S.1
  · right
    obtain ⟨l,u⟩ := (mem_filter.mp inside₀).2
    refine mem_filter.mpr ⟨inside₀, fun eq ↦ ?_⟩
    by_cases a : dist Z i (H.left e) ≤ r
    · have b : dist Z i (H.right e) ≤ r := eq.mp a
      have lim : r ≤ 3 * Z.p := (range_radius hz S.1 i).2
      have good := (lipschitz hz i e).2 (mem_filter.mp sh).2 (a.trans lim) (b.trans lim)
      rcases wrong with w|w|w
      · exact (not_lt_of_ge a) (mem_filter.mp w).2
      · exact (not_lt_of_ge b) (mem_filter.mp w).2
      have w := (mem_filter.mp w).2
      apply w
      simpa only [SignedGraph.switch,step,T,show radius H Z S.1 i = r from rfl,
        ite_eq_left (And.intro l a),ite_eq_left (And.intro u b)] using good
    have b := mt eq.mpr a
    exact out (mem_filter.mpr ⟨sh,mem_filter.mpr ⟨l,lt_of_not_ge a⟩,
      mem_filter.mpr ⟨u,lt_of_not_ge b⟩⟩)
  left
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨sh,inside₀⟩,?_⟩
  by_cases l : H.left e ∈ S.1
  · exact .inl l
  by_cases u : H.right e ∈ S.1
  · exact .inr (.inl u)
  rcases wrong with w|w|w
  · exact (l (sub w)).elim
  · exact (u (sub w)).elim
  right; right
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  simpa [SignedGraph.switch,T,step,l,u] using (mem_filter.mp w).2

private def sweep (H : SignedGraph (Fin n) (Fin m))
    (Z : FiniteLP.Witness (Rows n m) (Cols n m)) : ℕ → State n
  | 0 => (univ,fun _ ↦ 1)
  | j+1 => if h : j < n then step H Z (sweep H Z j) ⟨j,h⟩ else sweep H Z j

private lemma sweep_succ (H : SignedGraph (Fin n) (Fin m))
    (Z : FiniteLP.Witness (Rows n m) (Cols n m)) (i : Fin n) :
    sweep H Z (i.val+1) = step H Z (sweep H Z i.val) i := by
  rw [sweep,dite_eq_left i.isLt]

private lemma account (hl : Loopless H) (hk : CanBalance H k) (hz : Cert H Z) (j : ℕ)
    (hj : j ≤ n) :
    let S := sweep H Z j
    (∀ v ∈ S.1, j ≤ v.val) ∧
    (Z.p : ℤ) * (lost H Z S).card + (8 * (k : ℤ)) * (∑ e ∈ inside H Z S.1, len Z e)
      ≤ (8 * (k : ℤ)) * ∑ e, len Z e := by
  induction j with
  | zero =>
    have h : inside H Z univ = short Z := by ext; simp [inside]
    have eq : lost H Z (sweep H Z 0) = ∅ := by simp [sweep,lost,h]
    refine ⟨fun _ _ ↦ Nat.zero_le _,?_⟩
    rw [eq,card_empty,Nat.cast_zero,mul_zero,zero_add]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ ↦ nonneg hz e) (by positivity)
  | succ j ih =>
    obtain ⟨vertices,cost⟩ := ih (by omega)
    let i : Fin n := ⟨j,hj⟩
    let S := sweep H Z j
    let T := step H Z S i
    let r := radius H Z S.1 i
    rw [show sweep H Z (j+1) = T from sweep_succ H Z i]
    constructor
    · intro v hv
      obtain ⟨old,far⟩ := mem_filter.mp hv
      have low := vertices v old
      by_contra! lt
      have e : v = i := Fin.ext (by change v.val = j; omega)
      subst v
      exact (not_lt_of_ge ((origin hz i).trans (range_radius hz S.1 i).1)) far
    have inc : (lost H Z T).card ≤ (lost H Z S).card + (boundary H Z S.1 i r).card :=
      (card_le_card (charge hz S i)).trans (card_union_le ..)
    have count' : ((lost H Z T).card : ℤ) ≤
        (lost H Z S).card + ((boundary H Z S.1 i r).card : ℤ) := by exact_mod_cast inc
    have sub : inside H Z T.1 ⊆ inside H Z S.1 := by
      intro e he
      obtain ⟨a,b,c⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨a,(mem_filter.mp b).1,(mem_filter.mp c).1⟩
    have paid : (Z.p : ℤ) * (boundary H Z S.1 i r).card ≤
        (8 * (k : ℤ)) * ∑ e ∈ inside H Z S.1 \ inside H Z T.1, len Z e :=
      pay hl hk hz S.1 i
    refine le_trans ?_ cost
    change (Z.p : ℤ) * (lost H Z T).card + _ ≤
      (Z.p : ℤ) * (lost H Z S).card + 8 * (k : ℤ) * (∑ e ∈ inside H Z S.1, len Z e)
    rw [← sum_sdiff sub]
    linarith only [paid,mul_le_mul_of_nonneg_left count' (Int.natCast_nonneg Z.p)]

private def result (H : SignedGraph (Fin n) (Fin m))
    (Z : FiniteLP.Witness (Rows n m) (Cols n m)) :=
  let s := (sweep H Z n).2
  Value.pair (.mask (bad H s)) (switchOutput s)

private lemma correct (hl : Loopless H) (hk : CanBalance H k) (hz : Cert H Z) :
    BalanceOutput H k (result H Z) := by
  let S := sweep H Z n
  refine ⟨bad H S.2,S.2,rfl,?_,fun e he _ _ ↦ ?_⟩
  · obtain ⟨v,cost⟩ := account hl hk hz n le_rfl
    have empty : S.1 = ∅ := eq_empty_of_forall_notMem fun i hi ↦ i.isLt.not_ge (v i hi)
    have cover : bad H S.2 ⊆ (univ \ short Z) ∪ lost H Z S := by
      intro e he
      by_cases small : e ∈ short Z
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨small,
          by simp [inside,empty]⟩,.inr (.inr he)⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,small⟩)
    refine (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add ?_ ?_))
    · have b : ∑ _e ∈ univ \ short Z, (Z.p : ℤ) ≤ ∑ e, len Z e := by
        refine le_trans (b := ∑ e ∈ univ \ short Z, len Z e)
          (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ ↦ nonneg hz e)
        intro e he
        exact le_of_not_gt fun h ↦ (mem_sdiff.mp he).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
      rw [sum_const,nsmul_eq_mul] at b
      have bound := le_of_mul_le_mul_right (b.trans (total hl hk hz))
        (show (0 : ℤ) < Z.p by exact_mod_cast hz.pos)
      exact_mod_cast bound
    have ht := mul_le_mul_of_nonneg_left (total hl hk hz) (show (0:ℤ) ≤ 8 * k by positivity)
    have low : 0 ≤ (8 * (k : ℤ)) * ∑ e ∈ inside H Z (sweep H Z n).1, len Z e :=
      mul_nonneg (by positivity) (sum_nonneg fun e _ ↦ nonneg hz e)
    have bound : ((lost H Z (sweep H Z n)).card : ℤ) ≤ 64 * (k : ℤ)^2 := by
      apply le_of_mul_le_mul_left _ (show (0 : ℤ) < Z.p by exact_mod_cast hz.pos)
      linarith only [low,cost,ht]
    exact_mod_cast bound
  exact Classical.byContradiction fun b ↦ he (mem_filter.mpr ⟨mem_univ _,b⟩)

private def rowN (n m : ℕ) : Stable.Numbering (Rows n m) :=
  (Numbering.fin n).sum ((Numbering.fin n).prod ((Numbering.fin m).prod Numbering.binary))

private def colN (n m : ℕ) : Stable.Numbering (Cols n m) :=
  (Numbering.fin m).sum ((Numbering.fin n).prod (Numbering.fin n))

section

open Shared.Flow GroupConstrainedIP GroupConstrainedIP.Certificates TrimodularIP.Program

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ}
    {H : ∀ i, SignedGraph (Fin (n i)) (Fin (m i))}
    {Z : ∀ i, FiniteLP.Witness (Rows (n i) (m i)) (Cols (n i) (m i))}

private lemma rowsCode (a : ∀ i, Rows (n i) (m i) → Value)
    (hm : SP E (fun i ↦ .idx (m i)))
    (l : SP E (fun i ↦ .vec (n i) fun v ↦ a i (.inl v)))
    (r : SP E (fun i ↦ .vec (n i) fun v ↦ .vec (m i) fun e ↦
      Numbering.binary.table fun b ↦ a i (.inr (v,e,b)))) :
    SP E (fun i ↦ (rowN (n i) (m i)).table (a i)) := by
  let N := fun i ↦ Numbering.fin (n i)
  let M := fun i ↦ Numbering.fin (m i)
  let T := fun i ↦ (M i).prod Numbering.binary
  refine NumberLP.sumTable N (fun i ↦ (N i).prod (T i)) a l ?_
  refine NumberLP.prodTable N T (fun i j ↦ a i (.inr j)) (hm.mul (Run.const E 2)) ?_
  have t : SP E (fun i ↦ .vec (n i) fun v ↦ (T i).table fun j ↦ a i (.inr (v,j))) := by
    refine l.len.vec fun D h j ↦ ?_
    exact NumberLP.prodTable (E := D) (fun i ↦ M i.1) (fun _ ↦ Numbering.binary)
      (fun i k ↦ a i.1 (.inr (i.2,k))) (Run.const D 2) ((r.pull h).get j)
  exact t

private lemma colsCode (a : ∀ i, Cols (n i) (m i) → Value)
    (hn : SP E (fun i ↦ .idx (n i)))
    (l : SP E (fun i ↦ .vec (m i) fun e ↦ a i (.inl e)))
    (r : SP E (fun i ↦ .vec (n i) fun v ↦ .vec (n i) fun w ↦ a i (.inr (v,w)))) :
    SP E (fun i ↦ (colN (n i) (m i)).table (a i)) := by
  let N := fun i ↦ Numbering.fin (n i)
  exact NumberLP.sumTable (fun i ↦ Numbering.fin (m i)) (fun i ↦ (N i).prod (N i)) a l
    (NumberLP.prodTable N N (fun i j ↦ a i (.inr j)) hn r)

variable {v w : ∀ i, Fin (n i)} {e : ∀ i, Fin (m i)} {b : Ω → Bool}

private lemma rootRow (a : SP E (fun i ↦ graphInput (H i)))
    (p : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ (colN (n i) (m i)).table fun j ↦ .rat (coeff (H i) (.inl (v i)) j)) := by
  refine colsCode (fun i j ↦ .rat (coeff (H i) (.inl (v i)) j)) a.fst
    (a.snd.len.vec fun D _ _ ↦ (Run.zeroQ D).congr fun _ ↦ by simp [coeff]) ?_
  refine a.fst.vec fun _ l j ↦ (a.fst.pull l).vec fun D t k ↦ ?_
  have first := (j.eqFin (p.pull l)).pull t
  have second := k.eqFin (p.pull (t.trans l))
  have zero := Run.zeroQ D
  exact (first.ite (second.ite (Run.oneQ D).negQ zero) zero).congr fun i ↦ by
    simp [coeff,apply_ite Value.rat,apply_ite Int.cast]

private lemma linkRow (a : SP E (fun i ↦ graphInput (H i)))
    (p : SP E (fun i ↦ .idx (v i).val)) (q : SP E (fun i ↦ .idx (e i).val))
    (s : SP E (fun i ↦ Numbering.binary.key (b i))) :
    SP E (fun i ↦ (colN (n i) (m i)).table fun j ↦
      .rat (coeff (H i) (.inr (v i,e i,b i)) j)) := by
  refine colsCode (fun i j ↦ .rat (coeff (H i) (.inr (v i,e i,b i)) j)) a.fst ?_ ?_
  · refine a.snd.len.vec fun D l j ↦ ?_
    exact ((j.eqFin (q.pull l)).ite (Run.oneQ D).negQ (Run.zeroQ D)).congr fun i ↦ by
      simp [coeff,apply_ite Value.rat,apply_ite Int.cast]
  have σ : SP E (fun i ↦ .rat (sign (b i))) :=
    ((Cone.Tariff.boolCode s).ite (Run.oneQ E).negQ (Run.oneQ E)).congr fun i ↦ by
      cases b i <;> simp [sign]
  refine a.fst.vec fun _ l j ↦ (a.fst.pull l).vec fun D t k ↦ ?_
  have same := (j.eqFin (p.pull l)).pull t
  have z := t.trans l
  have value := (((inputCode a).pull z).get k).entry (q.pull z)
  exact (same.ite ((σ.pull z).mulQ value) (Run.zeroQ D)).congr fun i ↦ by
    simp [coeff,apply_ite Value.rat,apply_ite Int.cast]

private lemma build (a : SP E (fun i ↦ graphInput (H i))) :
    SP E (fun i ↦ let P := (lp (H i)).reindex (rowN (n i) (m i)).e (colN (n i) (m i)).e
      Value.pair (.integerMatrix P.A) (.pair (.integerVector P.b) (.integerVector P.c))) := by
  have A := rowsCode (fun i r ↦ (colN (n i) (m i)).table fun j ↦ .rat (coeff (H i) r j))
    a.snd.len (a.fst.vec fun _ l j ↦ rootRow (a.pull l) j)
    (a.fst.vec fun _ l j ↦ (a.snd.len.pull l).vec fun _ t k ↦
      (Run.const _ Numbering.binary.n).vec fun D g r ↦
        linkRow (a.pull (g.trans (t.trans l))) (j.pull (g.trans t)) (k.pull g)
          (WalkLP.atKey (E := D) (fun _ ↦ Numbering.binary) r))
  have rhs := rowsCode (fun i r ↦ .rat ((lp (H i)).b r)) a.snd.len
    (a.fst.vec fun D _ _ ↦ (Run.oneQ D).negQ.congr fun _ ↦ by simp [lp])
    (a.fst.vec fun _ l _ ↦ (a.snd.len.pull l).vec fun D _ _ ↦
      (Run.const D 2).vec fun F _ _ ↦ (Run.zeroQ F).congr fun _ ↦ by simp [lp])
  have obj := colsCode (fun i j ↦ .rat ((lp (H i)).c j)) a.fst
    (a.snd.len.vec fun D _ _ ↦ (Run.oneQ D).negQ.congr fun _ ↦ by simp [lp])
    (a.fst.vec fun _ l _ ↦ (a.fst.pull l).vec fun D _ _ ↦
      (Run.zeroQ D).congr fun _ ↦ by simp [lp])
  exact A.both (Q := fun _ _ ↦ True) (rhs.both obj)

private def packet {n m : ℕ} (H : SignedGraph (Fin n) (Fin m))
    (Z : FiniteLP.Witness (Rows n m) (Cols n m)) :=
  Value.pair (graphInput H) (.pair (.rat Z.p) ((colN n m).weights Z.x))

private lemma potentialCode (a : SP E (fun i ↦ packet (H i) (Z i)))
    (p : SP E (fun i ↦ .idx (v i).val)) (q : SP E (fun i ↦ .idx (w i).val)) :
    SP E (fun i ↦ .rat ((Z i).x (.inr (v i,w i)))) := by
  have hn := a.fst.fst
  have hm := a.fst.snd.len
  exact Cone.Tariff.readKey (fun i ↦ colN (n i) (m i)) (fun i ↦ .inr (v i,w i))
    a.snd.snd (hm.add (q.add (hn.mul p)))

private lemma distCode (a : SP E (fun i ↦ packet (H i) (Z i)))
    (p : SP E (fun i ↦ .idx (v i).val)) (q : SP E (fun i ↦ .idx (w i).val)) :
    SP E (fun i ↦ .rat (dist (Z i) (v i) (w i))) := by
  have x := potentialCode a p q
  refine ((Run.literal E 4).mulQ (a.snd.fst.subQ x.absQ)).congr fun i ↦ ?_
  norm_num [dist]

private lemma shortCode (a : SP E (fun i ↦ packet (H i) (Z i)))
    (p : SP E (fun i ↦ .idx (e i).val)) :
    SP E (fun i ↦ .bit (decide (e i ∈ short (Z i)))) := by
  have x := Cone.Tariff.readKey (fun i ↦ colN (n i) (m i)) (fun i ↦ .inl (e i)) a.snd.snd p
  refine (((Run.literal E 4).mulQ x).ltQ a.snd.fst).iff fun i ↦ ?_
  have eq : e i ∈ short (Z i) ↔ len (Z i) (e i) < (Z i).p :=
    ⟨fun h ↦ (Finset.mem_filter.mp h).2,fun h ↦ Finset.mem_filter.mpr ⟨mem_univ _,h⟩⟩
  rw [eq,len]
  norm_cast

variable {U : ∀ i, Finset (Fin (n i))} {r : Ω → ℤ}

private lemma boundaryCode (a : SP E (fun i ↦ packet (H i) (Z i)))
    (u : SP E (fun i ↦ .mask (U i))) (p : SP E (fun i ↦ .idx (v i).val))
    (t : SP E (fun i ↦ .rat (r i))) :
    SP E (fun i ↦ .mask (boundary (H i) (Z i) (U i) (v i) (r i))) := by
  refine a.fst.snd.len.mask fun D l j ↦ ?_
  let left := fun i : Steps m ↦ (H i.1).left i.2
  let right := fun i : Steps m ↦ (H i.1).right i.2
  have pair := ((a.fst.snd.pull l).get (i := Sigma.snd) j).fst
  have both := ((u.pull l).mem (i := left) pair.fst).conj ((u.pull l).mem (i := right) pair.snd)
  have x := (distCode (w := left) (a.pull l) (p.pull l) pair.fst).leQ (t.pull l)
  have y := (distCode (w := right) (a.pull l) (p.pull l) pair.snd).leQ (t.pull l)
  have cross := ((x.imp y).conj (y.imp x)).neg
  refine (((shortCode (a.pull l) j).conj both).conj cross).iff fun i ↦ ?_
  simp only [boundary,inside,mem_filter,Int.cast_le,left,right]
  tauto

private lemma candidateCode (a : SP E (fun i ↦ packet (H i) (Z i)))
    (p : SP E (fun i ↦ .idx (v i).val)) (t : SP E (fun i ↦ .rat (r i)))
    (q : SP E (fun i ↦ .idx (w i).val)) :
    SP E (fun i ↦ .rat (candidate (Z i) (v i) (r i) (w i))) := by
  have x := distCode a p q
  have lt : SP E (fun i ↦ .bit (decide (dist (Z i) (v i) (w i) < r i + (Z i).p))) :=
    (x.ltQ (t.addQ a.snd.fst)).iff fun _ ↦ by norm_cast
  exact (lt.iteQ (t.maxQ x) t).congr fun _ ↦ by simp [candidate,apply_ite Int.cast]

private lemma bestCode (a : SP E (fun i ↦ packet (H i) (Z i)))
    (u : SP E (fun i ↦ .mask (U i))) (p : SP E (fun i ↦ .idx (v i).val))
    (t : SP E (fun i ↦ .rat (r i))) :
    SP E (fun i ↦ .rat (best (H i) (Z i) (U i) (v i) (r i))) := by
  refine candidateCode a p t (a.fst.fst.selectIndex
    (fun i ↦ minimizer (H i) (Z i) (U i) (v i) (r i)) ?_)
  intro D l j
  have c := (boundaryCode (a.pull l) (u.pull l) (p.pull l)
    (candidateCode (a.pull l) (p.pull l) (t.pull l) j)).card
  refine (a.fst.fst.pull l).all fun _ f k ↦ ?_
  let g := f.trans l
  exact (c.pull f).le (boundaryCode (a.pull g) (u.pull g) (p.pull g)
    (candidateCode (a.pull g) (p.pull g) (t.pull g) k)).card

private lemma radiusCode (a : SP E (fun i ↦ packet (H i) (Z i)))
    (u : SP E (fun i ↦ .mask (U i))) (p : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .rat (radius (H i) (Z i) (U i) (v i))) := by
  have one : SP E (fun i ↦ .rat ((Z i).p : ℤ)) := a.snd.fst.congr fun _ ↦ by simp
  have two : SP E (fun i ↦ .rat (2 * (Z i).p : ℤ)) :=
    (one.addQ one).congr fun _ ↦ by simp [two_mul]
  have x := bestCode a u p one
  have empty := (boundaryCode a u p x).card.eq (Run.zero E)
  exact (empty.iteQ x (bestCode a u p two)).congr fun _ ↦ by simp [radius,apply_ite Int.cast]

private def stateCode {n : ℕ} (s : State n) := Value.pair (.mask s.1) (switchOutput s.2)

private lemma stepCode {S : ∀ i, State (n i)}
    (a : SP E (fun i ↦ packet (H i) (Z i))) (p : SP E (fun i ↦ .idx (v i).val))
    (s : SP E (fun i ↦ stateCode (S i))) :
    SP E (fun i ↦ stateCode (step (H i) (Z i) (S i) (v i))) := by
  let r := fun i ↦ radius (H i) (Z i) (S i).1 (v i)
  have t := radiusCode a s.fst p
  have rem : SP E (fun i ↦ .mask (rest (Z i) (S i).1 (v i) (r i))) := by
    refine a.fst.fst.mask fun D l j ↦ ?_
    have d := distCode (a.pull l) (p.pull l) j
    exact (((s.fst.pull l).mem j).conj ((t.pull l).ltQ d)).iff fun i ↦ by
      simp [rest,r]
  refine rem.both (Q := fun _ _ ↦ True) ?_
  refine a.fst.fst.vec fun D l j ↦ ?_
  have d := distCode (a.pull l) (p.pull l) j
  have x := potentialCode (a.pull l) (p.pull l) j
  have inside := ((s.fst.pull l).mem j).conj (d.leQ (t.pull l))
  have old := (s.snd.pull l).get (i := Sigma.snd) j
  refine (inside.ite (x.ltQ (Run.zeroQ D)) old).congr fun ⟨i,j⟩ ↦ ?_
  simp only [step,spin,Int.cast_le,Int.cast_lt_zero]
  split_ifs <;> norm_num <;> omega

private lemma sweepCode (a : SP E (fun i ↦ packet (H i) (Z i))) :
    SP E (fun i ↦ stateCode (sweep (H i) (Z i) (n i))) := by
  let s := fun i j ↦ stateCode (sweep (H i) (Z i) j)
  have init : SP E (fun i ↦ s i 0) := by
    refine a.fst.fst.univ.both (Q := fun _ _ ↦ True) ?_
    exact a.fst.fst.vec fun D _ _ ↦ (Run.no D).congr fun _ ↦ by simp [sweep]
  have store : Storage E n s (fun _ _ _ ↦ True) := by
    have hn := a.fst.fst.idx_time
    have sizes := (hn.add hn).add (.const 1)
    constructor
    · refine (((sizes.add sizes).add (.const 1)).pull Sigma.fst).mono fun i ↦ ?_
      simp [s,stateCode,Value.mask_words,switchOutput,Value.words]
    · refine (Small.const 0).mono fun i ↦ ?_
      simp [s,stateCode,Value.mask_width,switchOutput,Value.width]
  refine a.fst.fst.fold init store fun D l j prev ↦ ?_
  exact (stepCode (a.pull l) j prev).congr fun _ ↦ by unfold s; rw [sweep_succ]

lemma productSign {x y : Ω → ℤˣ}
    (p : SP E (fun i ↦ .bit (decide (x i = -1))))
    (q : SP E (fun i ↦ .bit (decide (y i = -1)))) :
    SP E (fun i ↦ .bit (decide (x i * y i = -1))) := by
  refine ((p.imp q).conj (q.imp p)).neg.iff fun i ↦ ?_
  rcases Int.units_eq_one_or (x i) with u|u <;>
    rcases Int.units_eq_one_or (y i) with v|v <;> simp [u,v]

lemma badCode {s : ∀ i, Fin (n i) → ℤˣ}
    (a : SP E (fun i ↦ graphInput (H i))) (t : SP E (fun i ↦ switchOutput (s i))) :
    SP E (fun i ↦ .mask (bad (H i) (s i))) := by
  refine a.snd.len.mask fun D l j ↦ ?_
  have z := (a.snd.pull l).get (i := Sigma.snd) j
  have x := productSign ((t.pull l).get (i := fun i ↦ (H i.1).left i.2) z.fst.fst) z.snd.fst
  have y := productSign ((t.pull l).get (i := fun i ↦ (H i.1).right i.2) z.fst.snd) z.snd.snd
  refine ((x.imp y).conj (y.imp x)).iff fun ⟨i,e⟩ ↦ ?_
  simp only [bad,mem_filter,mem_univ,true_and]
  change (((H i).switch (s i)).ε e = -1 → ((H i).switch (s i)).ε' e = -1) ∧
    (((H i).switch (s i)).ε' e = -1 → ((H i).switch (s i)).ε e = -1) ↔ _
  rcases Int.units_eq_one_or (((H i).switch (s i)).ε e) with u|u <;>
    rcases Int.units_eq_one_or (((H i).switch (s i)).ε' e) with v|v <;> simp [u,v]

private lemma resultCode (a : SP E (fun i ↦ packet (H i) (Z i))) :
    SP E (fun i ↦ result (H i) (Z i)) := by
  have s := (sweepCode a).snd
  exact (badCode a.fst s).both s

private structure Instance where
  n : ℕ
  m : ℕ
  H : SignedGraph (Fin n) (Fin m)
  hl : Loopless H

private def dim (i : Instance) := i.n + i.m

private def src (i : Instance) := start (graphInput i.H)

private lemma words : Time dim (fun i ↦ (src i).words) := by
  have hn : Time dim Instance.n := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hm : Time dim Instance.m := Small.base.mono fun _ ↦ Nat.le_add_left ..
  refine WordCost.pair (.const 4) ?_
  exact WordCost.pair (hn.add (.const 1)) (WordCost.vec hm
    (WordCost.pair (WordCost.pair (WordCost.index (hn.pull Sigma.fst))
      (WordCost.index (hn.pull Sigma.fst))) (.const 3)))

lemma solve :
    ∃ (p : Program) (d e : ℕ), ∀ {n m : ℕ} (H : SignedGraph (Fin n) (Fin m)), Loopless H →
      StrongRun p d e (n+m) (graphInput H) (fun out ↦ ∀ k, CanBalance H k → BalanceOutput H k out) := by
  let D := make dim src words
  have arg : Act D src := Act.arg D rfl
  have seed : Act D (fun _ ↦ Seed.seed true) := arg.fst
  have problem := mapAct seed arg.snd fun _ x ↦ build x
  obtain ⟨Z,h,sol⟩ := improvementStep_aux_number (E := D)
    (fun i : Instance ↦ rowN i.n i.m) (fun i ↦ colN i.n i.m)
    (fun i ↦ lp i.H) (seed.pair problem) (fun i ↦ ternary i.hl) (fun _ ↦ ok _)
  have final : Act D (fun i ↦ result i.H (Z i)) :=
    mapAct seed (arg.snd.pair sol.fst) fun _ a ↦ resultCode (Z := Z) (H := Instance.H) a
  obtain ⟨p,d,e,run⟩ := Act.finish (N := dim) (src := src) (h := words)
    (accept := fun i out ↦ ∀ k, CanBalance i.H k → BalanceOutput i.H k out) final
    (fun i _ hk ↦ correct i.hl hk (h i))
  refine ⟨.code p,d,e,fun {n m} H hl ↦ ?_⟩
  obtain ⟨c,out,x,z,t,b,a⟩ := run ⟨n,m,H,hl⟩
  rw [one_mul] at t b
  exact ⟨c,out,.code x,z,t,b,a⟩

end
end cutwidthAndBalancing_aux_round
end GroupOptimization.DeltaModularIP
end

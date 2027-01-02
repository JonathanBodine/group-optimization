import GroupOptimization.DeltaModularIP.GeelenGerardsWhittle.StructureTheorem.Window

noncomputable section

/- The argument follows GGW (2007), Theorems 1.1 and 2.2.
All contractions are given by setting coordinates to zero. A restriction
can retain discarded positions as loops, or as free coordinates in the
dual. The two exclusions below are expressed by equality of projection
ranks with a binary representation of the grid.

The reduction to fully linked sets comes first. The density estimate
and the extraction of bundles give the inputs for the linking argument.
The last two steps are the selection of skew circuits and the density
contradiction from the two possible types of incidences. -/

namespace GroupOptimization.DeltaModularIP.Shared.geelenGerardsWhittle_aux_GGW

open Binary Module Function
open scoped Classical

variable {𝕜 : Type} [Field 𝕜]

open Finset Matrix
open Grid (FullyLinked)
open Grid (FullyLinked)

/- GGW (2007), Lemmas 5.1 and 5.4. Successive levels on a shortest
path of row types give the horizontal edges of the grid. -/
open Grid (Vertex Edge)
open Grid.GridBasis (start finish)

section

namespace Paths

variable {T : Type} {F : Set (Set T)} {v x y : T} {i j : ℕ} {D : Set T}

/-- Reachability in at most the given number of steps. -/
def ball (F : Set (Set T)) (v : T) : ℕ → Set T
  | 0 => {v}
  | i+1 => {x | ∃ y ∈ ball F v i, x ∈ insert y (adjacentTypes F y)}

theorem grow (h : x ∈ ball F v i) : x ∈ ball F v (i+1) :=
  ⟨x,h,Set.mem_insert _ _⟩

theorem mono (le : i ≤ j) : ball F v i ⊆ ball F v j := by
  induction j, le using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ j _ ih => exact fun _ h ↦ grow (ih h)

theorem step (h : x ∈ ball F v i) (d : D ∈ F) (xd : x ∈ D) (yd : y ∈ D) :
    y ∈ ball F v (i+1) := by
  by_cases same : y = x
  · exact same.symm ▸ grow h
  exact ⟨x,h,.inr ⟨same,D,d,xd,yd⟩⟩

theorem inside (start : v ∈ ⋃₀ F) (i : ℕ) : ball F v i ⊆ ⋃₀ F := by
  induction i with
  | zero => exact Set.singleton_subset_iff.mpr start
  | succ i ih =>
    rintro x ⟨y,hy,(rfl|⟨_,D,d,_,xd⟩)⟩
    · exact ih hy
    exact ⟨D,d,xd⟩

theorem bound [Fintype T] {k : ℕ} (degree : ∀ v, (adjacentTypes F v).ncard ≤ k)
    (v : T) (i : ℕ) : (ball F v i).ncard ≤ (k+1)^i := by
  induction i with
  | zero => simp [ball]
  | succ i ih =>
    let near := fun x ↦ (insert x (adjacentTypes F x)).toFinset
    have count (x) (_ : x ∈ (ball F v i).toFinset) : (near x).card ≤ k+1 := by
      unfold near
      rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
      exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right (degree x) _)
    have cover : (ball F v (i+1)).toFinset ⊆ (ball F v i).toFinset.biUnion near := by
      intro x hx
      obtain ⟨y,hy,hxy⟩ := Set.mem_toFinset.mp hx
      exact mem_biUnion.mpr ⟨y,Set.mem_toFinset.mpr hy,Set.mem_toFinset.mpr hxy⟩
    have h := (card_le_card cover).trans (card_biUnion_le_card_mul _ near _ count)
    simp only [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at h
    rw [pow_succ]
    exact h.trans (Nat.mul_le_mul_right _ ih)

structure AtDistance (F : Set (Set T)) (v : T) (i : ℕ) (x : T) : Prop where
  reached : x ∈ ball F v i
  new : ∀ j < i, x ∉ ball F v j

theorem AtDistance.near (a : AtDistance F v i x) (b : AtDistance F v j y)
    (d : D ∈ F) (xd : x ∈ D) (yd : y ∈ D) : j ≤ i+1 :=
  le_of_not_gt fun gt ↦ b.new _ gt (step a.reached d xd yd)

theorem AtDistance.previous (h : AtDistance F v (i+1) x) :
    ∃ y, AtDistance F v i y ∧ ∃ D ∈ F, y ∈ D ∧ x ∈ D := by
  obtain ⟨y,hy,edge⟩ := h.reached
  rcases edge with rfl|⟨_,D,d,yd,xd⟩
  · exact (h.new _ (Nat.lt_succ_self _) hy).elim
  exact ⟨y,⟨hy,fun j lt mem ↦ h.new _ (Nat.succ_lt_succ lt) (step mem d yd xd)⟩,
    D,d,yd,xd⟩

/-- Follow predecessors, storing the vertex at each distance. -/
theorem AtDistance.trace (h : AtDistance F v i x) :
    ∃ p : ℕ → T, p i = x ∧ (∀ j ≤ i, AtDistance F v j (p j)) ∧
      ∀ j < i, ∃ D ∈ F, p j ∈ D ∧ p (j+1) ∈ D := by
  induction i generalizing x with
  | zero =>
    refine ⟨fun _ ↦ x,rfl,?_,fun _ lt ↦ (Nat.not_lt_zero _ lt).elim⟩
    intro j hj
    rwa [Nat.eq_zero_of_le_zero hj]
  | succ i ih =>
    obtain ⟨y,prev,D,d,yd,xd⟩ := h.previous
    obtain ⟨p,last,dist,edges⟩ := ih prev
    let q := fun j ↦ if j ≤ i then p j else x
    have same (j : ℕ) (le : j ≤ i) : q j = p j := ite_eq_left le
    have endpt : q (i+1) = x := ite_eq_right (by omega)
    refine ⟨q,endpt,?_,?_⟩
    · intro j hj
      rcases lt_or_eq_of_le hj with lt|rfl
      · rw [same j (by omega)]
        exact dist _ (by omega)
      rwa [endpt]
    intro j hj
    rw [same j (by omega)]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · rw [same (j+1) lt]
      exact edges j lt
    rw [endpt,last]
    exact ⟨D,d,yd,xd⟩

/-- All vertices of an edge have distances differing by at most one. Thus
the edge witnessing a step cannot contain a third vertex of the path. -/
theorem AtDistance.path (h : AtDistance F v i x) (start : v ∈ ⋃₀ F) :
    ∃ p, PathEdges F i p := by
  obtain ⟨p,_,dist,edges⟩ := h.trace
  let q := fun j : Fin (i+1) ↦ p j.val
  have atD (j : Fin (i+1)) : AtDistance F v j.val (q j) := dist _ (Nat.le_of_lt_succ j.isLt)
  refine ⟨q,?_,fun j ↦ inside start _ (atD j).reached,?_⟩
  · intro a b eq
    rcases lt_trichotomy a b with lt|same|gt
    · exact ((atD b).new _ lt (eq ▸ (atD a).reached)).elim
    · exact same
    exact ((atD a).new _ gt (eq.symm ▸ (atD b).reached)).elim
  intro a
  obtain ⟨D,d,left,right⟩ := edges a.val a.isLt
  change q a.castSucc ∈ D at left
  change q a.succ ∈ D at right
  refine ⟨D,d,fun j ↦ ⟨fun hit ↦ ?_,?_⟩⟩
  · have hi := (atD a.castSucc).near (atD j) d left hit
    have lo := (atD j).near (atD a.succ) d hit right
    change j.val ≤ a.val+1 at hi
    change a.val+1 ≤ j.val+1 at lo
    rw [Fin.ext_iff,Fin.ext_iff]
    change j.val = a.val ∨ j.val = a.val+1
    omega
  rintro (rfl|rfl)
  · exact left
  exact right

end Paths

theorem longPath : LongPath := by
  intro n k hn
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  refine ⟨(k+1)^i+1,by omega,?_⟩
  intro T _ F conn degree many
  obtain ⟨v,start⟩ := (Set.ncard_pos (Set.toFinite _)).mp
    (show 0 < (⋃₀ F).ncard by omega)
  have proper : Paths.ball F v i ⊂ ⋃₀ F := by
    refine ⟨Paths.inside start i,fun le ↦ ?_⟩
    have := (Set.ncard_le_ncard le).trans (Paths.bound degree v i)
    omega
  have root : v ∈ Paths.ball F v i := Paths.mono (Nat.zero_le i)
    (show v ∈ Paths.ball F v 0 from rfl)
  obtain ⟨D,d,⟨x,xd,hx⟩,⟨y,yd,out⟩⟩ := conn _ proper ⟨v,root⟩
  have last : Paths.AtDistance F v (i+1) y :=
    ⟨Paths.step hx d xd yd,fun _ lt h ↦ out (Paths.mono (Nat.le_of_lt_succ lt) h)⟩
  exact last.path start

end

section

variable [Fintype 𝕜]

theorem edgeSize : EdgeSize 𝕜 := edgeSize_of_rows rowDensity

theorem degree : Degree 𝕜 := degree_of_size columnDensity edgeSize

theorem repeat_limit (long : LongPath) (grid : PathGrid 𝕜) (n : ℕ) (hn : 4 ≤ n) :
    ∃ m : ℕ, ∀ t b d : ℕ, b + m ≤ t → ∃ k : ℕ,
      ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (X Y : Set E) (P : Set (Set E)) (f : E → ℕ),
        OmitBoth n U → BasisOrder U X Y P t f → k ≤ P.ncard → Collectible U X Y P b d := by
  obtain ⟨a,ha,sparse⟩ := vectorDensity (𝕜 := 𝕜) n hn
  obtain ⟨m,_,path⟩ := long n ((2*a)^2) (by omega)
  refine ⟨m+1,?_⟩
  intro t b d margin
  let l := max (max d t) (max (n+1) (2*a+1))
  obtain ⟨k,get⟩ := getRepeat (𝕜 := 𝕜) t l (by unfold l; omega)
  refine ⟨k,?_⟩
  intro E _ U X Y P f exc order count
  obtain ⟨Q,w,z,H,W,Z,σ,F,size,h⟩ := get U X Y P f order count
  have enough : d ≤ l := by unfold l; omega
  by_cases small : (⋃₀ F).ncard < m
  · obtain ⟨L,sub,num⟩ := Set.exists_subset_card_eq (enough.trans_eq size.symm)
    have all := fewTypes U X Y P Q t f w z H W Z σ F h
    refine ⟨L,sub.trans h.win.sub,num,?_⟩
    exact fun S x y ↦ le_trans (by omega : b ≤ t - (⋃₀ F).ncard - 1)
      (all.fewer (Set.sUnion_mono sub) S x y)
  obtain ⟨J,r,c,levels⟩ :=
    makeLevels U X Y P Q t f w z H W Z σ F l h size (by unfold l; omega)
  have pin := (paddedExclusion n U J exc).1
  have bound := degree n a ha sparse _ _ _ _ _ _ pin levels
    (by rw [order.right]; unfold l; omega) (by unfold l; omega)
  obtain ⟨p,steps⟩ := path F h.connected bound (le_of_not_gt small)
  exact (grid _ _ _ _ _ _ p levels steps (by unfold l; omega) pin).elim

theorem wholeStrands_of_path (long : LongPath) (grid : PathGrid 𝕜) : WholeStrands 𝕜 := by
  intro n b hn _
  obtain ⟨m,limit⟩ := repeat_limit long grid n hn
  let t := b + m
  have bt : b ≤ t := by unfold t; omega
  refine ⟨t,bt,?_⟩
  intro d _
  obtain ⟨k,collect⟩ := limit t b d le_rfl
  refine ⟨k + d,by omega,?_⟩
  intro E _ U X Y P exc dis link bundle off size
  obtain ⟨A,ax,left,l⟩ := shrink U X Y t dis link
  obtain ⟨B,by',right,both⟩ := shrink U Y A t (dis.symm.mono_right ax) l.symm
  have net : LinkedBundle U A B P t :=
    ⟨dis.mono ax by',left,right,both.symm,bundle,off.mono_left (Set.union_subset_union ax by')⟩
  suffices yes : Collectible U A B P b d by
    obtain ⟨Q,sub,num,ok⟩ := yes
    exact ⟨Q,sub,num,ok.mono ax by'⟩
  by_contra bad
  obtain ⟨V,Q,omits,prepared,large,fail⟩ := prepare n t b d U A B P bt exc net bad
  obtain ⟨f,order⟩ := prepareOrder _ _ _ _ _ prepared
  exact fail (collect V A B Q f omits order (by omega))

end

section

variable [Fintype 𝕜]

theorem wholeStrands : WholeStrands 𝕜 := wholeStrands_of_path longPath pathGrid

theorem linkedBound_of_obstruction (obstruction : NoCircuitFamily 𝕜) : LinkedBound 𝕜 :=
  circuitReduction wholeStrands obstruction

end

section

variable [Fintype 𝕜]

namespace Protect

variable {E : Type} [Fintype E]

omit [Fintype 𝕜] in
/-- Pinning labels increases nullity by at most the number of pins. -/
theorem pin_nullity (U : Space 𝕜 E) (A Z : Set E) :
    nullity U Z ≤ nullity (center U A) Z ∧
    nullity (center U A) Z ≤ nullity U Z + A.ncard := by
  have lo := Linking.mono U (show Z ⊆ Z ∪ A from Set.subset_union_left)
  have pin := Outside.pin_rank U A Z
  have hi := Capacity.subadd U Z A
  have size := Capacity.card U A
  unfold nullity
  omega

/-- Apply bundle extraction in a restriction. The padded positions are
free, so none can belong to one of the resulting strands. -/
theorem extract_inside {n d : ℕ} (hn : 4 ≤ n) (hd : 3 ≤ d) :
    ∃ a : ℕ, ∀ {E : Type} [Fintype E] (V : Space 𝕜 E) (Z : Set E),
      OmitBoth n V → a ≤ nullity V Z →
      ∃ P : Set (Set E), P.ncard = d ∧ Bundle V P ∧ ⋃₀ P ⊆ Z := by
  obtain ⟨a,_,extract⟩ := bundleExtraction (𝕜 := 𝕜) n d hn (by omega)
  refine ⟨a,?_⟩
  intro E _ V Z excluded big
  have same : nullity (free V Zᶜ) Z = nullity V Z := by
    rw [nullity,freeRank,Set.sdiff_eq,compl_compl,Set.inter_self,
      Set.inter_compl_self,Set.ncard_empty,add_zero]
    rfl
  have high := (big.trans_eq same.symm).trans
    (nullity_mono (free V Zᶜ) (Set.subset_univ Z))
  obtain ⟨P,size,p⟩ := extract _ (paddedExclusion n V Zᶜ excluded).2 high
  have many := hd.trans_eq size.symm
  exact ⟨P,size,Series.lift p many,fun i hi ↦ not_not.mp
    (Set.disjoint_left.mp (Series.avoid p many) hi)⟩

end Protect

/-- GGW (2007), Theorem 4.5 and Lemma 7.1. Use a large bundle inside
the possible linking set to preserve one of the other pairwise links. -/
theorem preserveOne_of_shrink (shrinkBase : TestShrink 𝕜) : PreserveOne 𝕜 := by
  intro n b hn hb
  obtain ⟨t,high,strands⟩ := wholeStrands (𝕜 := 𝕜) n b hn hb
  refine ⟨t+2,by omega,?_⟩
  intro u hu
  obtain ⟨r,large,take⟩ := strands (u+1) (by omega)
  obtain ⟨a,extract⟩ := Protect.extract_inside (𝕜 := 𝕜) hn (show 3 ≤ r by omega)
  refine ⟨max u (a + 2*t),le_max_left _ _,?_⟩
  intro E _ U C D Z excluded sep off small con many
  obtain ⟨X,xc,Y,yd,I,_,sx,sy,link,same⟩ := shrinkBase U C D t sep small con
  let V := center U I
  have big : a ≤ nullity V Z := by
    rw [← same] at many
    have count := Set.ncard_union_le X Y
    have loss := (Protect.pin_nullity (center U I) (X ∪ Y) Z).2
    unfold V
    omega
  have exc : OmitBoth n V := (paddedExclusion n U I excluded).1
  obtain ⟨P,size,p,sub⟩ := extract V Z exc big
  have dis := off.mono (Set.union_subset_union xc yd) sub
  obtain ⟨Q,qp,num,keep⟩ := take V X Y P exc (sep.mono xc yd) link p dis size.ge
  refine ⟨⋃₀ Q,(Set.sUnion_mono qp).trans sub,?_,?_⟩
  · have enough := (p.subset qp).size
    rw [num] at enough
    rw [← same]
    have lower := (Protect.pin_nullity V (X ∪ Y) (⋃₀ Q)).1
    exact (Nat.le_of_succ_le_succ enough).trans lower
  unfold V at keep
  rw [← center_union,Set.union_comm,center_union] at keep
  exact keep.unpin.mono xc yd

end

section

variable [Fintype 𝕜]

theorem preserveOne : PreserveOne 𝕜 := preserveOne_of_shrink testShrink

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {S Z Y C D : Set E} {b : ℕ}

omit [Fintype 𝕜] in
theorem PairTest.fewer (link : PairTest (center U Z) Y C D b) (sub : S ⊆ Z) :
    PairTest (center U S) Y C D b := by
  unfold PairTest at *
  rw [← center_union] at link ⊢
  exact link.fewer (Set.union_subset_union_left _ sub)

theorem preserveMany_of_test (test : TestPair 𝕜) : PreserveMany 𝕜 := by
  intro n b hn hb
  obtain ⟨t,high,step⟩ := preserveOne (𝕜 := 𝕜) n b hn hb
  refine ⟨t,high,?_⟩
  intro p u hu
  induction p with
  | zero =>
    refine ⟨u,le_rfl,?_⟩
    intro E _ U P K Z _ _ _ size _ _ many
    have empty : ¬ K.Nonempty := fun ne ↦ ((Set.ncard_pos K.toFinite).mpr ne).ne' size
    exact ⟨Z,Set.Subset.rfl,many,fun q mem ↦ (empty ⟨q,mem⟩).elim⟩
  | succ p ih =>
    obtain ⟨v,uv,rest⟩ := ih
    obtain ⟨h,vh,one⟩ := step v (hu.trans uv)
    refine ⟨h,uv.trans vh,?_⟩
    intro E _ U P K Z excluded direct sub size off linked many
    obtain ⟨q,mem⟩ := (Set.ncard_pos K.toFinite).mp (show 0 < K.ncard by omega)
    have pair := sub mem
    let A := (⋃₀ P) \ (q.1 ∪ q.2)
    have inside : q.1 ∪ q.2 ⊆ ⋃₀ P :=
      Set.union_subset (Set.subset_sUnion_of_mem pair.1) (Set.subset_sUnion_of_mem pair.2.1)
    have all : center (center U A) (q.1 ∪ q.2) = center U (⋃₀ P) := by
      rw [← center_union,Set.sdiff_union_of_subset inside]
    have low : nullity (center U A) (q.1 ∪ q.2) = 2 :=
      (test U P q.1 q.2 direct pair).2.1
    obtain ⟨R,rz,big,first⟩ := one (center U A) q.1 q.2 Z
      (paddedExclusion n U A excluded).1 (direct.apart _ pair.1 _ pair.2.1 pair.2.2)
      (off.mono_left inside) low.le (linked q mem) (by rwa [all])
    rw [all] at big
    have firstTest : PairTest (center U R) (⋃₀ P) q.1 q.2 b := by
      change Connects (center (center U R) A) q.1 q.2 b
      rwa [← center_union,Set.union_comm,center_union]
    have count : (K \ {q}).ncard = p := by
      rw [Set.ncard_sdiff_singleton_of_mem mem,size]
      omega
    obtain ⟨S,sr,large,keep⟩ := rest U P (K \ {q}) R excluded direct
      (Set.sdiff_subset.trans sub) count (off.mono_right rz) (fun i hi ↦ linked i hi.1) big
    refine ⟨S,sr.trans rz,large,?_⟩
    intro i hi
    by_cases eq : i = q
    · subst i
      exact firstTest.fewer sr
    exact keep i ⟨hi,eq⟩

end

section

variable [Fintype 𝕜]

set_option maxHeartbeats 600000 in
theorem assignPairs_of_links (many : PreserveMany 𝕜) (make : MakeLink 𝕜)
    (chooseCols : ChooseColumns 𝕜) (keep : KeepColumns 𝕜) : AssignPairs 𝕜 := by
  intro n c p s hn hc
  induction p generalizing s with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro E _ U P K D _ _ _ size _ _
    have empty : K = ∅ := Set.eq_empty_of_forall_notMem fun q m ↦
      ((Set.ncard_pos K.toFinite).mpr ⟨q,m⟩).ne' size
    subst K
    refine ⟨∅,fun _ ↦ ∅,?_,⟨by simp,by simp,by simp⟩,by simp⟩
    simp [overlap,rank_empty]
  | succ p ih =>
    obtain ⟨b,hb,next⟩ := ih (s+c)
    obtain ⟨t,bt,threshold⟩ := many n b hn hb
    obtain ⟨k,ck,protect⟩ := threshold p c hc
    refine ⟨t+k+s,by omega,?_⟩
    intro E _ U P K D exc dir pairs count budget test
    let Y := ⋃₀ P
    obtain ⟨q,qk⟩ := (Set.ncard_pos K.toFinite).mp (by omega)
    let R := K \ {q}
    have sub : R ⊆ K := Set.sdiff_subset
    have size : R.ncard = p := by
      rw [show R = K \ {q} from rfl,Set.ncard_sdiff_singleton_of_mem qk,count]
      omega
    obtain ⟨J,off,num,left,right⟩ := make _ _ q.1 q.2 _ dir (pairs qk) (test q qk)
    have enough : k ≤ nullity (center U Y) (J \ D) := by
      have drop := avoid_nullity (center U Y) J D
      change t + k + s ≤ nullity (center U Y) J at num
      omega
    obtain ⟨S,inside,large,ok⟩ := protect U P R (J \ D) exc dir (sub.trans pairs) size
      (off.mono_right Set.sdiff_subset) (fun r m ↦ (test r (sub m)).lower (by omega)) enough
    have sj := inside.trans Set.sdiff_subset
    obtain ⟨B,bs,L,ls,price,cl,col⟩ := chooseCols U Y q.1 q.2 S c
      (off.mono_right sj) large (Capacity.sub_ind left sj) (Capacity.sub_ind right sj)
    have cut := (paddedExclusion n U B exc).1
    have after := (keep U P B dir price).1
    have cost := (Set.ncard_union_le D L).trans (Nat.add_le_add budget cl.le)
    obtain ⟨B',M,price',rest,dis⟩ := next (center U B) P R (D ∪ L) cut after
      (sub.trans pairs) size cost (fun r m ↦ (ok r m).fewer bs)
    have new := (keep _ _ _ after price').2 q.1 q.2 L col
    have sep : Disjoint L D := Set.disjoint_left.mpr fun _ i ↦ (inside (ls i)).2
    obtain ⟨N,assigned,avoid⟩ := Assigned.insert (K := K) (p := q) rest new cl sep dis
    refine ⟨B ∪ B',N,?_,by rwa [center_union],avoid⟩
    rw [← overlap_pin,price,price',zero_add]

end

section

variable [Fintype 𝕜]

theorem preserveMany : PreserveMany 𝕜 := preserveMany_of_test testPair

theorem assignPairs : AssignPairs 𝕜 := assignPairs_of_links preserveMany makeLink chooseColumns keepColumns

theorem allPairs : AllPairs 𝕜 := by
  intro n c m hn hc
  choose h _pos useAt using fun k ↦ assignPairs (𝕜 := 𝕜) n c k 0 hn hc
  let bound := (Finset.range (m*m+1)).sup h
  refine ⟨bound+1,Nat.succ_pos _,?_⟩
  intro E _ U P exc dir size high
  let K := tests P
  have le : K.ncard ≤ m*m := by
    have sub : K ⊆ P ×ˢ P := fun _ q ↦ ⟨q.1,q.2.1⟩
    exact (Set.ncard_le_ncard sub).trans_eq (by rw [Set.ncard_prod,size])
  have low : h K.ncard ≤ bound :=
    Finset.le_sup (f := h) (Finset.mem_range.mpr (Nat.lt_succ_of_le le))
  have linked (q : Set E × Set E) (mem : q ∈ K) :
      PairTest U (⋃₀ P) q.1 q.2 (h K.ncard) := by
    refine PairTest.lower ?_ (low.trans (Nat.le_succ _))
    unfold PairTest
    rw [dir.toPieces.omit_pair mem.1 mem.2.1]
    exact high _ mem.1 _ mem.2.1 mem.2.2
  obtain ⟨B,L,zero,assign,_⟩ :=
    useAt K.ncard U P K ∅ exc dir Set.Subset.rfl rfl (by simp) linked
  exact ⟨center U B,L,(paddedExclusion n U B exc).1,(keepColumns _ _ _ dir zero).1,assign⟩

end

/- GGW (2007), Lemmas 7.1, 9.1 and 9.2. There are independent
columns linking each pair of skew circuits. On each circuit,
partition its labels by their coefficients on nonincident columns.
The dual density bound controls the number of parts. -/

section

variable {E : Type} [Fintype E]

def weight (d x : E → 𝕜) (i : E) := x i * d i

def Normal (U : Space 𝕜 E) (Y : Set E) (d : E → 𝕜) : Prop :=
  (∀ i ∈ Y, d i ≠ 0) ∧ ∀ x ∈ U, response d x Y = 0

def Describes (U : Space 𝕜 E) (Y L : Set E) (M : E → E → 𝕜) : Prop :=
  ∃ d, Normal U Y d ∧ ∀ e ∈ L, e ∉ Y ∧ ∀ x ∈ U, x e = response (M e) (weight d x) Y

theorem Describes.off {U : Space 𝕜 E} {Y I : Set E} {M : E → E → 𝕜}
    (desc : Describes U Y I M) {i : E} (hi : i ∈ I) : i ∉ Y := by
  obtain ⟨_,_,h⟩ := desc
  exact (h i hi).1

end

section

variable [Fintype 𝕜]

variable {E : Type}

def used (L : Set E × Set E → Set E) (P : Set (Set E)) := ⋃₀ (L '' tests P)

def signsAt (M : E → E → 𝕜) (I : Set E) (x : E) := fun e ↦ if e ∈ I then M e x else 0

def patternsAt (M : E → E → 𝕜) (I C : Set E) := signsAt M I '' C

def cellAt (M : E → E → 𝕜) (I C : Set E) (s : E → 𝕜) := {x ∈ C | signsAt M I x = s}

def varies (M : E → E → 𝕜) (C : Set E) (e : E) : Prop :=
  ∃ i ∈ C, ∃ j ∈ C, M e i ≠ M e j

def Visible (M : E → E → 𝕜) (I C : Set E) (e : E) : Prop :=
  ∃ s ∈ patternsAt M I C, varies M (cellAt M I C s) e

def FewCells (M : E → E → 𝕜) (L : Set E × Set E → Set E) (P : Set (Set E)) (a : ℕ) : Prop :=
  ∀ C ∈ P, (patternsAt M (used L (P \ {C})) C).ncard ≤ a

def ColumnMasks (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (Y I : Set E),
    Disjoint Y I → I ⊆ hull U Y → Dep U Y → ∃ M, Describes U Y I M

def CellDensity (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ n a : ℕ, Sparse 𝕜 n a → ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set (Set E))
    (I : Set E) (M : E → E → 𝕜),
    OmitBoth n U → Direct U P → Describes U (⋃₀ P) I M →
    {C ∈ P | a < (patternsAt M I C).ncard}.ncard ≤ a * I.ncard

def InvisibleCount (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (Y C L I : Set E) (M : E → E → 𝕜),
    C ⊆ Y → Describes U Y L M → rk (center U (Y \ C)) L = L.ncard →
    {e ∈ L | ¬ Visible M I C e}.ncard ≤ Fintype.card 𝕜 ^ (patternsAt M I C).ncard

def AvoidChoice : Prop :=
  ∀ {T : Type} [Fintype T] (P : Set T) (B : Set T → Set T) (m d : ℕ),
    (∀ S ⊆ P, S.ncard ≤ m → (B S).ncard ≤ d) →
    m*(m+d) < P.ncard →
    ∃ Q ⊆ P, Q.ncard = m ∧ ∀ C ∈ Q, C ∉ B (Q \ {C})

end

section

variable [Fintype 𝕜]

variable {E : Type}

def nonincident (L : Set E × Set E → Set E) (P : Set (Set E)) (C : Set E) :=
  used L (P \ {C})

def VisiblePairs (M : E → E → 𝕜) (L : Set E × Set E → Set E) (P : Set (Set E)) : Prop :=
  ∀ C ∈ P, ∀ D ∈ P, C ≠ D → ∃ e ∈ L (C,D),
    Visible M (nonincident L P C) C e ∧ Visible M (nonincident L P D) D e

def MasksSmall (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ n a c m : ℕ, Sparse 𝕜 n a → ∃ k : ℕ, ∀ {E : Type} [Fintype E] (U : Space 𝕜 E)
    (P : Set (Set E)) (L : Set E × Set E → Set E) (M : E → E → 𝕜),
    OmitBoth n U → Direct U P → Assigned U (⋃₀ P) (tests P) L c →
    Describes U (⋃₀ P) (used L P) M → k ≤ P.ncard →
    ∃ Q ⊆ P, Q.ncard = m ∧ FewCells M L Q a

def SeeBoth (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P Q : Set (Set E)) (L : Set E × Set E → Set E)
    (M : E → E → 𝕜) (a c : ℕ),
    Assigned U (⋃₀ P) (tests P) L c → Describes U (⋃₀ P) (used L P) M →
    Q ⊆ P → FewCells M L Q a → 2 * Fintype.card 𝕜 ^ a < c → VisiblePairs M L Q

def Rectangle : Prop :=
  ∀ a l r : ℕ, 1 ≤ a → 1 ≤ l → 1 ≤ r → ∃ m : ℕ,
    ∀ {T : Type} [Fintype T] (P : Set T) (color : T → T → Fin a),
      m ≤ P.ncard → ∃ A ⊆ P, ∃ B ⊆ P, Disjoint A B ∧ A.ncard = l ∧ B.ncard = r ∧
        ∃ i, ∀ x ∈ A, ∀ y ∈ B, color x y = i

structure CellChoice (M : E → E → 𝕜) (I : Set E) (P A B : Set (Set E)) (W : Set E → Set E) :
    Prop where
  sub : A ∪ B ⊆ P
  sep : Disjoint A B
  cells : ∀ C ∈ A ∪ B, W C ⊆ C ∧ (W C).Nonempty
  edges : ∀ C ∈ A, ∀ D ∈ B, ∃ e ∈ I, varies M (W C) e ∧ varies M (W D) e ∧
    ∀ J ∈ A ∪ B, J ≠ C → J ≠ D → ¬ varies M (W J) e

def PickCells (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ a l r : ℕ, 1 ≤ a → 1 ≤ l → 1 ≤ r → ∃ m : ℕ,
    ∀ {E : Type} [Fintype E] (Q : Set (Set E)) (M : E → E → 𝕜)
      (L : Set E × Set E → Set E),
      m ≤ Q.ncard → FewCells M L Q a → VisiblePairs M L Q →
      ∃ (A B : Set (Set E)), ∃ W, A.ncard = l ∧ B.ncard = r ∧ CellChoice M (used L Q) Q A B W

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {Y I C L : Set E} {e : E}

theorem mask_exists (out : e ∉ Y) (span : e ∈ hull U Y) :
    ∃ S ⊆ Y, Dep U (insert e S) := by
  let V := center (Binary.dual U) (insert e Y)ᶜ
  have rank : rk V {e} = 1 := by
    have a := nullity_add_dual_rank U (insert e Y)
    have b := nullity_add_dual_rank U Y
    have c := Outside.pin_rank (Binary.dual U) (insert e Y)ᶜ {e}
    have eq : {e} ∪ (insert e Y)ᶜ = Yᶜ := by
      ext i
      by_cases hi : i = e <;> simp [hi,out]
    rw [eq] at c
    change rk U (insert e Y) = rk U Y at span
    unfold nullity at a b
    rw [Set.ncard_insert_of_notMem out,span] at a
    have := Capacity.card U Y
    unfold V
    omega
  have live := rank_one_iff.mp rank
  rw [mem_hull] at live
  push Not at live
  obtain ⟨x,hx,nz⟩ := live
  have mem := mem_center_iff.mp hx.1
  refine ⟨activeOn Y x,fun _ m ↦ m.1,x,mem.1,?_⟩
  ext i
  simp only [activeOn,Set.mem_insert_iff,Set.mem_ofPred_eq,Set.mem_univ,true_and]
  by_cases hit : i = e
  · simp [hit,nz]
  by_cases hi : i ∈ Y
  · simp [hit,hi]
  simp [hit,hi,mem.2 i (by simp [hi,hit])]

variable [Fintype 𝕜]

theorem columnMasks : ColumnMasks 𝕜 := by
  intro E _ U Y I off span dep
  obtain ⟨d,live,zero⟩ := (dep_iff_response _ _).mp dep
  have get (e) (he : e ∈ I) : ∃ M : E → 𝕜, ∀ x ∈ U, x e = response M (weight d x) Y := by
    have out := Set.disjoint_left.mp off.symm he
    obtain ⟨S,sub,h⟩ := mask_exists out (span he)
    obtain ⟨y,hy,supp⟩ := h.word
    have nz := (supp e).mpr (Set.mem_insert _ _)
    refine ⟨fun i ↦ -(y i / y e) / d i,fun x hx ↦ ?_⟩
    have sum := mem_dual.mp hy _ hx
    rw [dotProduct,← sum_subset (subset_univ (insert e Y.toFinset)) ?away,
      sum_insert (by simpa using out)] at sum
    case away =>
      intro i _ hi
      have z : y i = 0 := by
        by_contra ne
        exact hi (by simpa using (Set.insert_subset_insert sub ((supp _).mp ne)))
      rw [z,mul_zero]
    calc
      x e = -(∑ i ∈ Y.toFinset, x i * y i) / y e := (eq_div_iff nz).mpr
        (add_eq_zero_iff_eq_neg.mp sum)
      _ = _ := by
        rw [← sum_neg_distrib,Finset.sum_div]
        apply sum_congr rfl
        intro i hi
        unfold weight
        have ni := live i (Set.mem_toFinset.mp hi)
        field_simp
  choose! M read using get
  exact ⟨M,d,⟨live,zero⟩,fun e he ↦ ⟨Set.disjoint_left.mp off.symm he,read e he⟩⟩

end

section

variable [Fintype 𝕜]

variable {E : Type} {P Q : Set (Set E)} {U : Space 𝕜 E} {Y I J : Set E}
    {M : E → E → 𝕜} {L : Set E × Set E → Set E} {c : ℕ}

theorem used_mono (L : Set E × Set E → Set E) (sub : Q ⊆ P) : used L Q ⊆ used L P :=
  Set.sUnion_mono (Set.image_mono (fun _ p ↦ ⟨sub p.1,sub p.2.1,p.2.2⟩))

variable [Fintype E]

omit [Fintype 𝕜] in
theorem Describes.subset (h : Describes U Y I M) (sub : J ⊆ I) : Describes U Y J M :=
  by obtain ⟨d,n,eq⟩ := h; exact ⟨d,n,fun _ m ↦ eq _ (sub m)⟩

theorem Assigned.describe (dep : Dep U Y) (a : Assigned U Y (tests P) L c) :
    ∃ M, Describes U Y (used L P) M := by
  refine columnMasks _ _ _ ?_ ?_ dep
  · apply Set.disjoint_left.mpr
    rintro e ey ⟨_,⟨q,hq,rfl⟩,he⟩
    exact Set.disjoint_left.mp (a.cols q hq).off ey he
  rintro e ⟨_,⟨q,hq,rfl⟩,he⟩
  exact (a.cols q hq).span he

namespace Masks

omit [Fintype 𝕜] in
theorem size (a : Assigned U Y (tests P) L c) (K : Set (Set E × Set E))
    (sub : K ⊆ tests P) : (⋃₀ (L '' K)).ncard ≤ K.ncard * c := by
  induction K, K.toFinite using Set.Finite.induction_on with
  | empty => simp
  | @insert q S fresh _ ih =>
    rw [Set.image_insert_eq, Set.sUnion_insert,Set.ncard_insert_of_notMem fresh,
      Nat.succ_mul,Nat.add_comm _ c]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add
      (a.size q (sub (Set.mem_insert _ _))).le (ih ((Set.subset_insert _ _).trans sub)))

omit [Fintype 𝕜] in
theorem used_bound {m : ℕ} (a : Assigned U Y (tests P) L c) (sub : Q ⊆ P)
    (few : Q.ncard ≤ m) : (used L Q).ncard ≤ (m*m)*c := by
  have inc : tests Q ⊆ tests P := fun _ p ↦ ⟨sub p.1,sub p.2.1,p.2.2⟩
  have pairs : tests Q ⊆ Q ×ˢ Q := fun _ p ↦ ⟨p.1,p.2.1⟩
  refine (size a _ inc).trans (Nat.mul_le_mul_right _ ((Set.ncard_le_ncard pairs).trans ?_))
  rw [Set.ncard_prod]
  exact Nat.mul_le_mul few few

end Masks
end

section

variable [Fintype 𝕜]

namespace Cells

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {P Q : Set (Set E)} {I : Set E}

/-- Restrict the dual words to the union of the selected circuits and the
test columns. In the primal this pins all other circuit labels. -/
theorem rank (dir : Direct U P) (sub : Q ⊆ P) (off : Disjoint (⋃₀ P) I) :
    rk (center (Binary.dual U) ((⋃₀ P) ∪ I)ᶜ) ((⋃₀ Q) ∪ I) ≤ Q.ncard + I.ncard := by
  let A := ⋃₀ (P \ Q)
  have union : A ∪ ⋃₀ Q = ⋃₀ P := by
    unfold A
    rw [← Set.sUnion_union,Set.sdiff_union_of_subset sub]
  have sep : Disjoint A (⋃₀ Q) := by
    apply Set.disjoint_left.mpr
    rintro i ⟨C,⟨c,nq⟩,ic⟩ ⟨D,d,id⟩
    exact Set.disjoint_left.mp (dir.apart C c D (sub d) (fun eq ↦ nq (eq.symm ▸ d))) ic id
  have dis := Set.disjoint_union_right.mpr
    ⟨sep,off.mono_left (show A ⊆ ⋃₀ P from Set.sUnion_mono Set.sdiff_subset)⟩
  have proj := projectedNullity U A ((⋃₀ Q) ∪ I) dis
  rw [← Set.union_assoc,union] at proj
  rw [← proj]
  let V := center U A
  have kept : Direct V Q := by
    have pin := (pinDirect U P dir).2 (P \ Q) Set.sdiff_subset
    have eq : P \ (P \ Q) = Q := by
      ext C
      have : C ∈ Q → C ∈ P := fun c ↦ sub c
      simp only [Set.mem_sdiff]
      tauto
    rwa [eq] at pin
  have base := Few.whole_bound kept.toPieces kept.bundle.whole
  have mono := Linking.mono V (show (⋃₀ Q) ⊆ (⋃₀ Q) ∪ I from Set.subset_union_left)
  have total := Set.ncard_union_le (⋃₀ Q) I
  change nullity V _ ≤ _
  unfold nullity at base ⊢
  omega

end Cells
end

section

namespace Cells

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {P Q : Set (Set E)}
    {I A S : Set E} {M : E → E → 𝕜} {a : ℕ}

theorem word (dep : Dep U S) (sub : S ⊆ A) :
    ∃ y ∈ center (Binary.dual U) Aᶜ, ∀ i, y i ≠ 0 ↔ i ∈ S := by
  obtain ⟨y,hy,support⟩ := dep.word
  refine ⟨y,⟨hy,LinearMap.mem_ker.mpr ?_⟩,support⟩
  funext i
  change y i = 0
  by_contra nz
  exact i.property (sub ((support i).mp nz))

variable [Fintype 𝕜]

omit [Fintype 𝕜] in
theorem same_signs (desc : Describes U (⋃₀ P) I M) {i j : E}
    (hi : i ∈ ⋃₀ P) (hj : j ∈ ⋃₀ P)
    (same : ∀ x ∈ center (Binary.dual U) ((⋃₀ P) ∪ I)ᶜ, x i = x j) :
    signsAt M I i = signsAt M I j := by
  obtain ⟨d,⟨live,zero⟩,read⟩ := desc
  let Y := ⋃₀ P
  have hd : Y.indicator d ∈ center (Binary.dual U) (Y ∪ I)ᶜ := by
    refine mem_center_iff.mpr ⟨mem_dual.mpr (fun x hx ↦
      (response_eq_dot d x Y).symm.trans (zero x hx)),fun e he ↦ ?_⟩
    exact Set.indicator_of_notMem (fun h ↦ he (.inl h)) _
  have eq : d i = d j := by simpa [Y,hi,hj] using same _ hd
  funext e
  by_cases he : e ∈ I
  · have ei : i ≠ e := fun h ↦ (read e he).1 (h ▸ hi)
    have ej : j ≠ e := fun h ↦ (read e he).1 (h ▸ hj)
    let t (l : E) := d l * M e l
    have hy : Y.indicator t - Pi.single e 1 ∈ center (Binary.dual U) (Y ∪ I)ᶜ := by
      refine mem_center_iff.mpr ⟨mem_dual.mpr ?_,fun l hl ↦ ?_⟩
      · intro x hx
        rw [dotProduct_sub,dotProduct_single,mul_one,← response_eq_dot,
          (read e he).2 x hx]
        simp only [response,t,weight,mul_assoc,sub_self,Y]
      have miss : l ∉ Y := fun h ↦ hl (.inl h)
      have ne : l ≠ e := fun a ↦ hl (.inr (a.symm ▸ he))
      simp [miss,ne]
    have h := same _ hy
    simp [Y,hi,hj,ei,ej,t,eq] at h
    simp [signsAt,he,h.resolve_right (live j hj)]
  simp [signsAt,he]

/-- Pick one label per selected pattern. Equality of dual readings first
identifies the circuit, then the pattern within that circuit. -/
theorem labels (dir : Direct U P) (desc : Describes U (⋃₀ P) I M)
    (sub : Q ⊆ P) (many : ∀ C ∈ Q, a < (patternsAt M I C).ncard) :
    ∃ f : Q × Fin (a+1) → E, (∀ i, f i ∈ i.1.val) ∧
      ∀ i j, (∀ x ∈ center (Binary.dual U) ((⋃₀ P) ∪ I)ᶜ, x (f i) = x (f j)) → i = j := by
  have choice (C : Q) : Nonempty (Fin (a+1) ↪ ↥(patternsAt M I C.val)) := by
    apply Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact many C.val C.property
  let patternOf (C : Q) := Classical.choice (choice C)
  choose rep inside eq using fun (C : Q) (i : Fin (a+1)) ↦
    (show ∃ x ∈ C.val, signsAt M I x = (patternOf C i).val from (patternOf C i).property)
  refine ⟨fun i ↦ rep i.1 i.2,fun i ↦ inside _ _,?_⟩
  rintro ⟨C,i⟩ ⟨D,j⟩ same
  have c := sub C.property
  have d := sub D.property
  obtain ⟨y,hy,hit⟩ := word (dir.circuit _ c).dependency
    (show C.val ⊆ (⋃₀ P) ∪ I from (Set.subset_sUnion_of_mem c).trans Set.subset_union_left)
  have live := (hit _).mpr (inside C i)
  change ∀ x ∈ center (Binary.dual U) ((⋃₀ P) ∪ I)ᶜ, x (rep C i) = x (rep D j) at same
  rw [same y hy] at live
  have sameCircuit : C = D := by
    apply Subtype.ext
    by_contra ne
    exact Set.disjoint_left.mp (dir.apart _ c _ d ne) ((hit _).mp live) (inside D j)
  subst D
  have signs := same_signs desc (Set.subset_sUnion_of_mem c (inside C i))
    (Set.subset_sUnion_of_mem c (inside C j)) same
  rw [eq,eq] at signs
  have ij := (patternOf C).injective (Subtype.ext signs)
  rw [ij]

end Cells
end

section

variable [Fintype 𝕜]

theorem cellDensity : CellDensity 𝕜 := by
  intro n a sparse E _ U P I M excluded dir desc
  let Q := {C ∈ P | a < (patternsAt M I C).ncard}
  have sub : Q ⊆ P := fun _ c ↦ c.1
  have off : Disjoint (⋃₀ P) I := Set.disjoint_left.mpr fun _ hp hi ↦ desc.off hi hp
  let W := center (Binary.dual U) ((⋃₀ P) ∪ I)ᶜ
  have exc : OmitBoth n W := (paddedExclusion n _ _ excluded.dual).1
  obtain ⟨f,inside,separate⟩ := Cells.labels (a := a) dir desc sub (fun _ c ↦ c.2)
  have inj : Injective f := fun i j eq ↦ separate i j fun x _ ↦ congrArg x eq
  have size : (Set.range f).ncard = Q.ncard * (a + 1) := by
    rw [← Set.image_univ,Set.ncard_image_of_injective _ inj,Set.ncard_univ,
      Nat.card_prod,Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_fin]
  have inc : Set.range f ⊆ (⋃₀ Q) ∪ I := by
    rintro _ ⟨i,rfl⟩
    exact .inl ⟨_,i.1.property,inside i⟩
  have rank := (Linking.mono W inc).trans (Cells.rank dir sub off)
  have live : ∀ e ∈ Set.range f, ∃ x ∈ W, x e ≠ 0 := by
    rintro _ ⟨i,rfl⟩
    have c := sub i.1.property
    obtain ⟨x,hx,hit⟩ := Cells.word (dir.circuit _ c).dependency
      (show i.1.val ⊆ (⋃₀ P) ∪ I from (Set.subset_sUnion_of_mem c).trans Set.subset_union_left)
    exact ⟨x,hx,(hit _).mpr (inside i)⟩
  have unique : ∀ e ∈ Set.range f, ∀ i ∈ Set.range f, (∀ x ∈ W, x e = x i) → e = i := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ same
    exact congrArg f (separate i j same)
  have bound := (labelDensity n a sparse W _ exc live unique).trans (Nat.mul_le_mul_left a rank)
  rw [size,Nat.mul_succ,mul_comm Q.ncard a,Nat.mul_add] at bound
  exact Nat.le_of_add_le_add_left bound

end

section

variable [Fintype 𝕜]

theorem invisibleCount : InvisibleCount 𝕜 := by
  intro E _ U Y C L I M sub desc ind
  let A := {e ∈ L | ¬ Visible M I C e}
  choose rep mem val using fun s : patternsAt M I C ↦
    (show ∃ x ∈ C, signsAt M I x = s.val from s.property)
  let code (e : A) (s : patternsAt M I C) := M e (rep s)
  have agrees (e : A) (i) (hi : i ∈ C) :
      M e i = code e ⟨_,i,hi,rfl⟩ := by
    let s : patternsAt M I C := ⟨_,i,hi,rfl⟩
    by_contra ne
    exact e.property.2 ⟨s,s.property,i,⟨hi,rfl⟩,rep s,⟨mem s,val s⟩,ne⟩
  obtain ⟨d,_,read⟩ := desc
  have inj : Injective code := by
    intro e j eq
    have same (x) (hx : x ∈ center U (Y \ C)) : x e = x j := by
      rw [(read _ e.property.1).2 x hx.1,(read _ j.property.1).2 x hx.1]
      apply sum_congr rfl
      intro i hi
      by_cases ic : i ∈ C
      · rw [agrees e i ic,eq,← agrees j i ic]
      simp [weight,(mem_center_iff.mp hx).2 i ⟨Set.mem_toFinset.mp hi,ic⟩]
    apply Subtype.ext
    by_contra ne
    have full : project (center U (Y \ C)) L = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
      exact ind
    have mem : restrictCoords 𝕜 L (Pi.single e.val 1) ∈ project (center U (Y \ C)) L :=
      full.ge Submodule.mem_top
    obtain ⟨x,hx,h⟩ := mem_project.mp mem
    have a : x e = (Pi.single e.val 1 : E → 𝕜) e := congrFun h ⟨_,e.property.1⟩
    have b : x j = (Pi.single e.val 1 : E → 𝕜) j := congrFun h ⟨_,j.property.1⟩
    simpa [a,b,Ne.symm ne] using same x hx
  have bound := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fun,← Nat.card_eq_fintype_card (α := ↥A),Nat.card_coe_set_eq,
    ← Nat.card_eq_fintype_card (α := ↥(patternsAt M I C)),Nat.card_coe_set_eq] at bound
  exact bound

end

section

variable [Fintype 𝕜]

namespace Choice

variable {T : Type} [Fintype T] {n d : ℕ} {P : Set T}

def values (x : Fin n → P) : Set T := Set.range fun i ↦ (x i).val

omit [Fintype T] in
theorem count (x : Fin n → P) : (values x).ncard ≤ n := by
  unfold values
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_le_card_of_surjective (Set.rangeFactorization _)
    Set.rangeFactorization_surjective).trans_eq (Nat.card_fin _)

theorem avoid (bad : (Fin n → P) → Set T) (bound : ∀ y, (bad y).ncard ≤ d)
    (large : (n+1)*d < P.ncard) :
    ∃ x : Fin (n+1) → P, ∀ i, (x i).val ∉ bad (x ∘ i.succAbove) := by
  by_contra! no
  choose atPos fails using no
  have index (y : Fin n → P) : Nonempty (bad y ↪ Fin d) := by
    apply Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact bound y
  let idx := fun y ↦ (index y).some
  have compat {u v : Fin n → P} (eq : u = v) (t : T) (hu : t ∈ bad u) (hv : t ∈ bad v) :
      idx u ⟨t,hu⟩ = idx v ⟨t,hv⟩ := by subst v; rfl
  let tag (i : Fin (n+1)) (x : Fin (n+1) → P) (h : (x i).val ∈ bad (x ∘ i.succAbove)) :=
    idx (x ∘ i.succAbove) ⟨(x i).val,h⟩
  have decode (i : Fin (n+1)) (x y : Fin (n+1) → P)
      (hx : (x i).val ∈ bad (x ∘ i.succAbove))
      (hy : (y i).val ∈ bad (y ∘ i.succAbove))
      (rest : x ∘ i.succAbove = y ∘ i.succAbove) (same : tag i x hx = tag i y hy) : x = y := by
    funext j
    by_cases eq : j = i
    · subst j
      have mem : (x i).val ∈ bad (y ∘ i.succAbove) := rest ▸ hx
      unfold tag at same
      rw [compat rest _ hx mem] at same
      have base := Subtype.ext_iff.mp ((idx _).injective same)
      exact Subtype.ext base
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq eq
    exact congrFun rest k
  let code (x : Fin (n+1) → P) :=
    (atPos x, x ∘ (atPos x).succAbove, tag (atPos x) x (fails x))
  have inj : Injective code := by
    intro x y eq
    have same : atPos x = atPos y := congrArg Prod.fst eq
    have mem : (x (atPos y)).val ∈ bad (x ∘ (atPos y).succAbove) := same ▸ fails x
    have reform : code x = (atPos y,x ∘ (atPos y).succAbove,tag (atPos y) x mem) := by
      simp only [code,same]
    rw [reform] at eq
    exact decode _ _ _ mem (fails y) (congrArg (fun v ↦ v.2.1) eq)
      (congrArg (fun v ↦ v.2.2) eq)
  have le := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, pow_succ] at le
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at large
  have pos : 0 < Fintype.card P := by omega
  exact (Nat.mul_lt_mul_of_pos_left large (pow_pos pos n)).not_ge
    (le.trans_eq (by ring))

end Choice
end

section

variable [Fintype 𝕜]

open Choice

theorem avoidChoice : AvoidChoice := by
  intro T _ P B m d bound large
  cases m with
  | zero => exact ⟨∅,Set.empty_subset _,Set.ncard_empty _,fun _ h ↦ h.elim⟩
  | succ n =>
    let bad (y : Fin n → P) := values y ∪ B (values y)
    have small (y : Fin n → P) : (bad y).ncard ≤ n+1+d := by
      have sub : values y ⊆ P := Set.range_subset_iff.mpr fun i ↦ (y i).property
      have size := (Choice.count y).trans (Nat.le_succ _)
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add size (bound _ sub size))
    obtain ⟨x,good⟩ := Choice.avoid bad small large
    have fresh (i) : (x i).val ∉ values (x ∘ i.succAbove) :=
      fun hit ↦ good i (.inl hit)
    have inj : Function.Injective (fun i ↦ (x i).val) := by
      intro i j eq
      by_contra ne
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq (Ne.symm ne)
      exact fresh i ⟨k,eq.symm⟩
    refine ⟨values x,Set.range_subset_iff.mpr fun i ↦ (x i).property,?_,?_⟩
    · rw [values,Set.ncard_range_of_injective inj,Nat.card_fin]
    rintro _ ⟨i,rfl⟩
    have eq : values x \ {(x i).val} = values (x ∘ i.succAbove) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨⟨j,rfl⟩,out⟩
        have ne : j ≠ i := fun same ↦ out (by rw [same]; exact rfl)
        obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq ne
        exact ⟨k,rfl⟩
      rintro _ ⟨k,rfl⟩
      exact ⟨⟨i.succAbove k,rfl⟩,fun same ↦ i.succAbove_ne k (inj same)⟩
    rw [eq]
    exact fun hit ↦ good i (.inr hit)

end

section

variable [Fintype 𝕜]

theorem masksSmall : MasksSmall 𝕜 := by
  intro n a c m sparse
  let d := a * (m*m*c)
  refine ⟨m*(m+d)+1,?_⟩
  intro E _ U P L M exc dir assign desc many
  let bad (S : Set (Set E)) := {C ∈ P | a < (patternsAt M (used L S) C).ncard}
  have small (S : Set (Set E)) (sub : S ⊆ P) (few : S.ncard ≤ m) : (bad S).ncard ≤ d :=
    (cellDensity n a sparse U P _ M exc dir (desc.subset (used_mono L sub))).trans
      (Nat.mul_le_mul_left a (Masks.used_bound assign sub few))
  obtain ⟨Q,inc,num,ok⟩ := avoidChoice P bad m d small many
  exact ⟨Q,inc,num,fun C hc ↦ le_of_not_gt fun lt ↦ ok C hc ⟨inc hc,lt⟩⟩

theorem seeBoth : SeeBoth 𝕜 := by
  intro E _ U P Q L M a c assign desc sub few large C hc D hd ne
  have pair : (C,D) ∈ tests P := ⟨sub hc,sub hd,ne⟩
  have cols := assign.cols _ pair
  have inc : L (C,D) ⊆ used L P :=
    Set.subset_sUnion_of_mem (Set.mem_image_of_mem L pair)
  let bad (A : Set E) := {e ∈ L (C,D) | ¬ Visible M (nonincident L Q A) A e}
  have size (A : Set E) (ha : A ∈ Q)
      (ind : rk (center U ((⋃₀ P) \ A)) (L (C,D)) = (L (C,D)).ncard) :
      (bad A).ncard ≤ Fintype.card 𝕜 ^ a :=
    (invisibleCount U _ A _ (nonincident L Q A) M (Set.subset_sUnion_of_mem (sub ha))
      (desc.subset inc) ind).trans (Nat.pow_le_pow_right Fintype.card_pos (few A ha))
  have low := (Set.ncard_union_le (bad C) (bad D)).trans
    (Nat.add_le_add (size C hc cols.first) (size D hd cols.last))
  have miss : ¬ L (C,D) ⊆ bad C ∪ bad D := by
    intro cover
    have limit := (Set.ncard_le_ncard cover).trans low
    rw [assign.size _ pair,← two_mul] at limit
    exact large.not_ge limit
  obtain ⟨e,he,out⟩ := Set.not_subset.mp miss
  exact ⟨e,he,by_contra fun fail ↦ out (.inl ⟨he,fail⟩),
    by_contra fun fail ↦ out (.inr ⟨he,fail⟩)⟩

end

section

variable [Fintype 𝕜]

theorem Thinning.common {T K : Type} [Fintype T] [Fintype K] [Nonempty K]
    (P : Set T) (color : T → K) (d : ℕ) (many : Fintype.card K * d ≤ P.ncard) :
    ∃ A ⊆ P, A.ncard = d ∧ ∃ i, ∀ x ∈ A, color x = i := by
  have size : (univ : Finset K).card * d ≤ P.toFinset.card := by
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,card_univ]
    exact many
  obtain ⟨i,_,large⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := color) (fun _ _ ↦ mem_univ _) univ_nonempty size
  obtain ⟨A,sub,num⟩ := exists_subset_card_eq large
  exact ⟨A,fun _ hx ↦ Set.mem_toFinset.mp (mem_filter.mp (sub hx)).1,
    (Set.ncard_coe_finset _).trans num,i,fun _ hx ↦ (mem_filter.mp (sub hx)).2⟩

theorem rectangle : Rectangle := by
  intro a l r pos _ _
  let _ : Nonempty (Fin a) := ⟨⟨0,pos⟩⟩
  refine ⟨a*l + a^(a*l)*r,?_⟩
  intro T _ P color many
  obtain ⟨X,sub,count⟩ := Set.exists_subset_card_eq (show a*l ≤ P.ncard by omega)
  let vector := fun y (x : X) ↦ color x.val y
  have size : Fintype.card (X → Fin a) * r ≤ (P \ X).ncard := by
    rw [Fintype.card_fun,Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,count]
    have parts := Set.ncard_inter_add_ncard_sdiff_eq_ncard P X
    rw [Set.inter_eq_right.mpr sub] at parts
    omega
  obtain ⟨B,rest,num,v,agree⟩ := Thinning.common _ vector _ size
  let pick := fun x ↦ if h : x ∈ X then v ⟨x,h⟩ else (⟨0,pos⟩ : Fin a)
  obtain ⟨A,inside,card,i,same⟩ := Thinning.common X pick l (by rw [Fintype.card_fin,count])
  refine ⟨A,inside.trans sub,B,rest.trans Set.sdiff_subset,?_,card,num,i,?_⟩
  · exact Set.disjoint_left.mpr fun _ ha hb ↦ (rest hb).2 (inside ha)
  intro x hx y hy
  have eq := same x hx
  rw [show pick x = v ⟨x,inside hx⟩ from dite_eq_left (inside hx)] at eq
  exact (congrFun (agree y hy) ⟨x,inside hx⟩).trans eq

end

section

variable [Fintype 𝕜]

namespace Picking

variable {E : Type} [Fintype E] {M : E → E → 𝕜} {L : Set E × Set E → Set E}
    {Q : Set (Set E)} {a : ℕ}

theorem codes (small : FewCells M L Q a) :
    ∃ s : Set E → Fin a → (E → 𝕜), ∀ C ∈ Q, ∀ e, Visible M (nonincident L Q C) C e →
      ∃ i, varies M (cellAt M (nonincident L Q C) C (s C i)) e := by
  have one (C : Set E) : ∃ s : Fin a → (E → 𝕜), C ∈ Q →
      ∀ e, Visible M (nonincident L Q C) C e →
        ∃ i, varies M (cellAt M (nonincident L Q C) C (s i)) e := by
    by_cases c : C ∈ Q
    · let T := patternsAt M (nonincident L Q C) C
      have existsIndex : Nonempty (T ↪ Fin a) := by
        apply Embedding.nonempty_of_card_le
        rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
        exact small C c
      obtain ⟨index⟩ := existsIndex
      refine ⟨extend index Subtype.val (fun _ ↦ 0),?_⟩
      rintro _ e ⟨t,ht,hit⟩
      exact ⟨index ⟨t,ht⟩,by rw [index.injective.extend_apply]; exact hit⟩
    exact ⟨fun _ ↦ 0,fun h ↦ (c h).elim⟩
  choose s ok using one
  exact ⟨s,ok⟩

omit [Fintype E] [Fintype 𝕜] in
theorem constant {C I : Set E} {s : E → 𝕜} {e : E} (he : e ∈ I) :
    ¬ varies M (cellAt M I C s) e := by
  rintro ⟨x,⟨_,hx⟩,y,⟨_,hy⟩,ne⟩
  exact ne (by simpa [signsAt,he] using congrFun (hx.trans hy.symm) e)

end Picking

theorem pickCells : PickCells 𝕜 := by
  intro a l r pos hl hr
  obtain ⟨m,pick⟩ := rectangle (a*a) l r (Nat.mul_pos pos pos) hl hr
  refine ⟨m,?_⟩
  intro E _ Q M L many small visible
  obtain ⟨s,encode⟩ := Picking.codes small
  let cell := fun C i ↦ cellAt M (nonincident L Q C) C (s C i)
  have colorable (C D : Set E) : ∃ p : Fin a × Fin a, (C,D) ∈ tests Q →
      ∃ e ∈ L (C,D), varies M (cell C p.1) e ∧ varies M (cell D p.2) e := by
    by_cases h : (C,D) ∈ tests Q
    · obtain ⟨e,he,left,right⟩ := visible C h.1 D h.2.1 h.2.2
      obtain ⟨i,hi⟩ := encode C h.1 e left
      obtain ⟨j,hj⟩ := encode D h.2.1 e right
      exact ⟨(i,j),fun _ ↦ ⟨e,he,hi,hj⟩⟩
    exact ⟨(⟨0,pos⟩,⟨0,pos⟩),fun pair ↦ (h pair).elim⟩
  choose tag witnesses using colorable
  obtain ⟨A,aq,B,bq,sep,left,right,k,same⟩ :=
    pick Q (fun C D ↦ finProdFinEquiv (tag C D)) many
  let p : Fin a × Fin a := finProdFinEquiv.symm k
  let code := fun C ↦ if C ∈ A then p.1 else p.2
  let W := fun C ↦ cell C (code C)
  have edges (C : Set E) (c : C ∈ A) (D : Set E) (d : D ∈ B) :
      ∃ e ∈ used L Q, varies M (W C) e ∧ varies M (W D) e ∧
        ∀ J ∈ A ∪ B, J ≠ C → J ≠ D → ¬ varies M (W J) e := by
    have pair : (C,D) ∈ tests Q := ⟨aq c,bq d,fun eq ↦
      Set.disjoint_left.mp sep c ((show D = C from eq.symm) ▸ d)⟩
    have eq : tag C D = p := finProdFinEquiv.injective
      ((same C c D d).trans (finProdFinEquiv.apply_symm_apply k).symm)
    obtain ⟨e,he,vc,vd⟩ := witnesses C D pair
    rw [eq] at vc vd
    have lc : code C = p.1 := ite_eq_left c
    have rd : code D = p.2 := ite_eq_right (Set.disjoint_right.mp sep d)
    refine ⟨e,⟨L (C,D),⟨(C,D),pair,rfl⟩,he⟩,?_,?_,?_⟩
    · unfold W
      rwa [lc]
    · unfold W
      rwa [rd]
    intro J _ jc jd
    have test : (C,D) ∈ tests (Q \ {J}) := ⟨⟨aq c,jc.symm⟩,⟨bq d,jd.symm⟩,pair.2.2⟩
    exact Picking.constant (show e ∈ nonincident L Q J from ⟨L (C,D),⟨(C,D),test,rfl⟩,he⟩)
  refine ⟨A,B,W,left,right,Set.union_subset aq bq,sep,?_,edges⟩
  intro C c
  refine ⟨fun _ hx ↦ hx.1,?_⟩
  rcases c with c|c
  · obtain ⟨D,d⟩ := (Set.ncard_pos B.toFinite).mp (by omega)
    obtain ⟨_,_,v,_⟩ := edges C c D d
    obtain ⟨x,hx,_⟩ := v
    exact ⟨x,hx⟩
  obtain ⟨D,d⟩ := (Set.ncard_pos A.toFinite).mp (by omega)
  obtain ⟨_,_,_,v,_⟩ := edges D d C c
  obtain ⟨x,hx,_⟩ := v
  exact ⟨x,hx⟩

end

section

variable [Fintype 𝕜]

variable {E : Type}

def splits (C : Set E) (M : E → 𝕜) : Prop :=
  ∃ x ∈ C, ∃ y ∈ C, M x ≠ M y

structure Bipartite [Fintype E] (U : Space 𝕜 E) (A B : Set (Set E)) : Prop where
  sep : Disjoint A B
  direct : Direct U (A ∪ B)
  data : ∃ d : E → 𝕜, (∀ C ∈ A ∪ B, Normal U C d) ∧
    ∀ C ∈ A, ∀ D ∈ B, ∃ (e : E) (M N : E → 𝕜), splits C M ∧ splits D N ∧
      ∀ x ∈ U, x e = response M (weight d x) C + response N (weight d x) D

def SliceCircuits (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P Q : Set (Set E)) (W : Set E → Set E),
    Direct U P → Q ⊆ P → (∀ C ∈ Q, W C ⊆ C ∧ (W C).Nonempty) →
    let K := ⋃₀ (W '' Q)
    Set.InjOn W Q ∧ K ⊆ ⋃₀ P ∧ (∀ C ∈ Q, C ∩ K = W C) ∧
      Direct (center U ((⋃₀ P) \ K)) (W '' Q)

def CellMinor (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P Q A B : Set (Set E)) (M : E → E → 𝕜)
    (I : Set E) (W : Set E → Set E),
    Direct U P → Q ⊆ P → Describes U (⋃₀ P) I M → CellChoice M I Q A B W →
    ∃ J, Bipartite (center U J) (W '' A) (W '' B) ∧
      (W '' A).ncard = A.ncard ∧ (W '' B).ncard = B.ncard

def ForceBipartite (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ n l r : ℕ, 4 ≤ n → 1 ≤ l → 1 ≤ r → ∃ m h : ℕ, 2 ≤ m ∧ 1 ≤ h ∧
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set (Set E)),
      OmitBoth n U → Direct U P → P.ncard = m → PairLinks U P h →
      ∃ (V : Space 𝕜 E) (A B : Set (Set E)), OmitBoth n V ∧ Bipartite V A B ∧
        A.ncard = l ∧ B.ncard = r

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {P : Set (Set E)}

theorem Direct.dep_union (dir : Direct U P) : Dep U (⋃₀ P) := by
  induction P, P.toFinite using Set.Finite.induction_on with
  | empty =>
    rw [Set.sUnion_empty]
    exact Dep.empty _
  | @insert C P fresh _ ih =>
    have c : C ∈ insert C P := Set.mem_insert _ _
    have sep : Disjoint C (⋃₀ P) := by
      apply Set.disjoint_left.mpr
      rintro i hi ⟨D,d,id⟩
      exact Set.disjoint_left.mp (dir.apart C c D (Set.mem_insert_of_mem _ d)
        (fun eq ↦ fresh (eq.symm ▸ d))) hi id
    rw [Set.sUnion_insert]
    exact (dir.circuit C c).dependency.add (ih (dir.subset (Set.subset_insert _ _))) sep

variable [Fintype 𝕜]

theorem sliceCircuits : SliceCircuits 𝕜 := by
  intro E _ U P Q W dir sub choose
  let K := ⋃₀ (W '' Q)
  let J := (⋃₀ P) \ K
  have inj : Set.InjOn W Q := by
    intro C c D d eq
    obtain ⟨i,hi⟩ := (choose C c).2
    by_contra ne
    exact Set.disjoint_left.mp (dir.apart C (sub c) D (sub d) ne)
      ((choose C c).1 hi) ((choose D d).1 (eq.subset hi))
  have inside : K ⊆ ⋃₀ P := by
    rintro i ⟨_,⟨C,c,rfl⟩,hi⟩
    exact ⟨C,sub c,(choose C c).1 hi⟩
  have cut (C : Set E) (c : C ∈ Q) : C ∩ K = W C := by
    refine Set.Subset.antisymm ?_ (fun i hi ↦ ⟨(choose C c).1 hi,W C,⟨C,c,rfl⟩,hi⟩)
    rintro i ⟨ic,_,⟨D,d,rfl⟩,id⟩
    have eq : C = D := by
      by_contra ne
      exact Set.disjoint_left.mp (dir.apart C (sub c) D (sub d) ne) ic ((choose D d).1 id)
    rwa [eq]
  have remain (C : Set E) (c : C ∈ Q) : C \ J = W C := by
    rw [← cut C c]
    ext i
    have : i ∈ C → i ∈ ⋃₀ P := fun h ↦ ⟨C,sub c,h⟩
    simp only [J,Set.mem_sdiff,Set.mem_inter_iff]
    tauto
  refine ⟨inj,inside,cut,Reserve.direct ?_ ?_⟩
  · apply (pinBundle U P J dir.bundle Set.sdiff_subset).1.subset
    rintro _ ⟨C,c,rfl⟩
    obtain ⟨i,hi⟩ := (choose C c).2
    have m := (remain C c).symm.subset hi
    exact ⟨C,⟨sub c,fun le ↦ m.2 (le m.1)⟩,remain C c⟩
  rintro _ ⟨C,c,rfl⟩
  rw [← remain C c]
  exact (dir.circuit C (sub c)).dependency.pin J

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {K I Y J C D : Set E} {e : E}
    {P Q A B : Set (Set E)} {M : E → E → 𝕜}

theorem Pieces.split_response (h : Pieces P) (c : C ∈ P) (d x : E → 𝕜) :
    response d x (⋃₀ P) = response d x C + response d x (⋃₀ (P \ {C})) := by
  apply Last.split_sum
  · have eq : P = insert C (P \ {C}) := by ext D; simp; grind
    exact (congrArg Set.sUnion eq).trans (Set.sUnion_insert _ _)
  apply Set.disjoint_left.mpr
  rintro i hi ⟨D,⟨hd,ne⟩,id⟩
  exact Set.disjoint_left.mp (h.apart D hd C c ne) id hi

theorem Direct.normal_piece (h : Direct U P) (c : C ∈ P) {d : E → 𝕜}
    (norm : Normal U (⋃₀ P) d) : Normal U C d := by
  refine ⟨fun i hi ↦ norm.1 i ⟨C,c,hi⟩,fun x hx ↦ ?_⟩
  have mem : restrictCoords 𝕜 C x ∈ project (center U (⋃₀ (P \ {C}))) C :=
    (project_center_of_overlap (h.skew C c)).ge (mem_project.mpr ⟨x,hx,rfl⟩)
  obtain ⟨y,hy,eq⟩ := mem_project.mp mem
  have zero := norm.2 y hy.1
  rwa [h.toPieces.split_response c, Last.vanish d y _ (mem_center_iff.mp hy).2,add_zero,
    Last.equal d y x C (fun i hi ↦ congrFun eq ⟨i,hi⟩)] at zero

theorem Direct.clear (h : Direct U P) {d : E → 𝕜}
    (norm : ∀ H ∈ P, Normal U H d) (m : E → 𝕜) (rest : ∀ H ∈ P, ¬ splits H m)
    {x : E → 𝕜} (hx : x ∈ U) : response m (weight d x) (⋃₀ P) = 0 := by
  induction P, P.toFinite using Set.Finite.induction_on with
  | empty => simp [response]
  | @insert C P fresh _ ih =>
    have c : C ∈ insert C P := Set.mem_insert _ _
    have sub := Set.subset_insert C P
    obtain ⟨i,hi⟩ := h.nonempty C c
    have eq : insert C P \ {C} = P := by ext; simp; grind
    rw [h.toPieces.split_response c,eq,ih (h.subset sub) (fun H a ↦ norm H (sub a))
      (fun H a ↦ rest H (sub a)),add_zero]
    refine Eq.trans (b := response d x C * m i) ?_ (by rw [(norm C c).2 x hx,zero_mul])
    unfold response
    rw [sum_mul]
    exact sum_congr rfl fun j hj ↦ congrArg (weight d x j * ·)
      (by_contra fun ne ↦ rest C c ⟨j,Set.mem_toFinset.mp hj,i,hi,ne⟩)

variable [Fintype 𝕜]

theorem cellMinor_of_slice (slice : SliceCircuits 𝕜) : CellMinor 𝕜 := by
  intro E _ U P Q A B M I W dir sub desc choice
  let L := W '' (A ∪ B)
  let K := ⋃₀ L
  let J := (⋃₀ P) \ K
  obtain ⟨inj,inside,_,res⟩ := slice U P (A ∪ B) W dir (choice.sub.trans sub) choice.cells
  have sep : Disjoint (W '' A) (W '' B) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨C,c,rfl⟩ ⟨D,d,eq⟩
    exact Set.disjoint_left.mp choice.sep c ((inj (.inr d) (.inl c) eq) ▸ d)
  refine ⟨J,⟨sep,by rwa [← Set.image_union],?_⟩,(inj.mono Set.subset_union_left).ncard_image,
    (inj.mono Set.subset_union_right).ncard_image⟩
  rw [← Set.image_union]
  obtain ⟨d,normal,read⟩ := desc
  have norm : Normal (center U J) K d := by
    refine ⟨fun i hi ↦ normal.1 i (inside hi),fun x hx ↦ ?_⟩
    have eq := Last.restrict d x (S := ⋃₀ P) (C := K) (mem_center_iff.mp hx).2
    rwa [Set.inter_eq_right.mpr inside,normal.2 x hx.1] at eq
  have all (H) (h : H ∈ L) := res.normal_piece h norm
  refine ⟨d,all,?_⟩
  rintro _ ⟨C,c,rfl⟩ _ ⟨D,b,rfl⟩
  obtain ⟨e,he,first,last,rest⟩ := choice.edges C c D b
  have wc : W C ∈ L := Set.mem_image_of_mem W (show C ∈ A ∪ B from .inl c)
  have wd : W D ∈ L \ {W C} :=
    ⟨Set.mem_image_of_mem W (show D ∈ A ∪ B from .inr b),fun eq ↦
      Set.disjoint_left.mp choice.sep c ((inj (.inr b) (.inl c) eq) ▸ b)⟩
  refine ⟨e,M e,M e,first,last,fun x hx ↦ ?_⟩
  have eq := Last.restrict (M e) (weight d x) (S := ⋃₀ P) (C := K)
    (fun i hi ↦ by simp [weight,(mem_center_iff.mp hx).2 i hi])
  rw [Set.inter_eq_right.mpr inside] at eq
  have rem := res.subset (Set.sdiff_subset (s := L) (t := {W C}))
  rw [(read _ he).2 _ hx.1,← eq,res.toPieces.split_response wc,rem.toPieces.split_response wd]
  have sub : (L \ {W C}) \ {W D} ⊆ L := Set.sdiff_subset.trans Set.sdiff_subset
  rw [(res.subset sub).clear (d := d) (fun H h ↦ all H (sub h)) (M e) _ hx,add_zero]
  rintro _ ⟨⟨⟨T,t,rfl⟩,nc⟩,nd⟩
  exact rest T t (fun eq ↦ nc (congrArg W eq)) (fun eq ↦ nd (congrArg W eq))

end

section

variable [Fintype 𝕜]

theorem cellMinor : CellMinor 𝕜 := cellMinor_of_slice sliceCircuits

theorem forceBipartite : ForceBipartite 𝕜 := by
  intro n l r hn hl hr
  obtain ⟨a,ha,sparse⟩ := vectorDensity (𝕜 := 𝕜) n hn
  let c := 2 * Fintype.card 𝕜 ^ a + 1
  obtain ⟨m,pick⟩ := pickCells (𝕜 := 𝕜) a l r ha hl hr
  obtain ⟨k,thin⟩ := masksSmall n a c m sparse
  have two : 2 ≤ c := by
    have pos : 0 < Fintype.card 𝕜 ^ a := by positivity
    unfold c
    omega
  obtain ⟨h,hh,pairs⟩ := allPairs (𝕜 := 𝕜) n c (k+2) hn two
  refine ⟨k+2,h,by omega,hh,?_⟩
  intro E _ U P exc dir count links
  obtain ⟨V,L,omits,direct,ass⟩ := pairs U P exc dir count links
  obtain ⟨M,des⟩ := ass.describe direct.dep_union
  obtain ⟨Q,sub,sz,few⟩ := thin V P L M omits direct ass des (by omega)
  have both := seeBoth V P Q L M a c ass des sub few (Nat.lt_succ_self _)
  obtain ⟨A,B,W,al,br,choice⟩ := pick Q M L sz.ge few both
  obtain ⟨J,bic,left,right⟩ := cellMinor V P Q A B M (used L Q) W direct sub
    (des.subset (used_mono _ sub)) choice
  exact ⟨_,_,_,(paddedExclusion n V J omits).1,bic,left.trans al,right.trans br⟩

end

section

variable [Fintype 𝕜]

variable {E T : Type}

/- GGW (2007), Lemma 10.3, Claims 10.3.1 and 10.3.2.
Minimize a set on which each of the chosen linear forms is nonconstant.
If this set is large, every position is distinguished from all the others
by a form that becomes constant when that position is removed. Otherwise
the finite field bounds the number of possible restrictions. -/

/-- The same pair distinguishes every mask, or there is a distinct
witness for each mask, with a common value at all other witnesses. -/
def ConstantPair (C : Set E) (M : T → E → 𝕜) (B : Set T) : Prop :=
  ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ ∀ i ∈ B, M i x ≠ M i y

def DistinctUnits (C : Set E) (M : T → E → 𝕜) (B : Set T) : Prop :=
  ∃ p : T → E, Set.MapsTo p B C ∧ Set.InjOn p B ∧
    ∀ i ∈ B, ∃ a, M i (p i) ≠ a ∧ ∀ j ∈ B, i ≠ j → M i (p j) = a

def Uniform (C : Set E) (M : T → E → 𝕜) (B : Set T) (common : Bool) : Prop :=
  if common then ConstantPair C M B else DistinctUnits C M B

def OneSide (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E T : Type} [Fintype E] [Fintype T] (C : Set E) (M : T → E → 𝕜) (B : Set T) (b : ℕ),
    3 ≤ b → b * Fintype.card 𝕜 ^ b ≤ B.ncard → (∀ i ∈ B, splits C (M i)) →
    ∃ Q ⊆ B, Q.ncard = b ∧ ∃ common, Uniform C M Q common

def BothSides (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ l b : ℕ, 1 ≤ l → 3 ≤ b → ∃ r : ℕ, 1 ≤ r ∧
    ∀ {E T : Type} [Fintype E] [Fintype T] (A : Set (Set E)) (B : Set T)
      (M : Set E → T → E → 𝕜),
      A.ncard = 2*l → B.ncard = r → (∀ C ∈ A, ∀ i ∈ B, splits C (M C i)) →
      ∃ L ⊆ A, ∃ Q ⊆ B, L.ncard = l ∧ Q.ncard = b ∧
        ∃ common, ∀ C ∈ L, Uniform C (M C) Q common

def TwoMasks (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} (C : Set E) (S T : E → 𝕜), splits C S → splits C T →
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ S x ≠ S y ∧ T x ≠ T y

end

section

variable {E T : Type} {C : Set E} {M : T → E → 𝕜} {A B : Set T} {u : Bool}

omit [Field 𝕜] in
theorem Uniform.mono (h : Uniform C M B u) (sub : A ⊆ B) : Uniform C M A u := by
  cases u <;> simp only [Uniform,Bool.false_eq_true,↓reduceIte] at h ⊢
  · obtain ⟨p,mem,inj,diff⟩ := h
    refine ⟨p,fun _ i ↦ mem (sub i),inj.mono sub,?_⟩
    intro k i
    obtain ⟨a,d,h⟩ := diff k (sub i)
    exact ⟨a,d,fun _ j ↦ h _ (sub j)⟩
  obtain ⟨x,hx,y,hy,ne,diff⟩ := h
  exact ⟨x,hx,y,hy,ne,fun _ i ↦ diff _ (sub i)⟩

variable [Fintype 𝕜]

theorem twoMasks : TwoMasks 𝕜 := by
  intro E C S T s t
  obtain ⟨x,hx,y,hy,diff⟩ := s
  by_cases eq : T x = T y
  · have other : ∃ z ∈ C, T x ≠ T z := by
      by_contra! same
      obtain ⟨u,hu,v,hv,ne⟩ := t
      exact ne ((same u hu).symm.trans (same v hv))
    obtain ⟨z,hz,ne⟩ := other
    by_cases h : S x = S z
    · exact ⟨y,hy,z,hz,fun a ↦ ne (eq.trans (congrArg T a)),
        fun a ↦ diff (h.trans a.symm),fun a ↦ ne (eq.trans a)⟩
    exact ⟨x,hx,z,hz,fun a ↦ ne (congrArg T a),h,ne⟩
  exact ⟨x,hx,y,hy,fun a ↦ eq (congrArg T a),diff,eq⟩

namespace Thinning

omit [Field 𝕜] [Fintype 𝕜] in
theorem essential {S : Set E} {R : E → 𝕜} {x : E} (both : splits S R)
    (lost : ¬ splits (S \ {x}) R) :
    ∃ a, R x ≠ a ∧ ∀ y ∈ S, y ≠ x → R y = a := by
  obtain ⟨u,hu,v,hv,diff⟩ := both
  have ex : ∃ i ∈ S, i ≠ x := by
    by_cases e : u = x
    · exact ⟨v,hv,fun h ↦ diff (congrArg R (e.trans h.symm))⟩
    exact ⟨u,hu,e⟩
  obtain ⟨i,hi,ne⟩ := ex
  have eq (y) (hy : y ∈ S) (n : y ≠ x) : R y = R i :=
    by_contra fun h ↦ lost ⟨y,⟨hy,n⟩,i,⟨hi,ne⟩,h⟩
  refine ⟨R i,fun h ↦ ?_,eq⟩
  have all (y) (hy : y ∈ S) : R y = R i := by
    by_cases b : y = x
    · rwa [b]
    exact eq y hy b
  exact diff ((all u hu).trans (all v hv).symm)

end Thinning
end

section

variable [Fintype 𝕜]

namespace Thinning

variable {E T : Type} [Fintype E] [Fintype T] {C S : Set E} {M : T → E → 𝕜}
    {B : Set T} {b : ℕ}

theorem small (sub : S ⊆ C) (all : ∀ i ∈ B, splits S (M i)) (pos : 3 ≤ b)
    (many : b * Fintype.card 𝕜 ^ b ≤ B.ncard) (few : S.ncard < b) :
    ∃ Q ⊆ B, Q.ncard = b ∧ ConstantPair C M Q := by
  let code (i : T) := fun x : S ↦ M i x.val
  have size : Fintype.card (S → 𝕜) * b ≤ B.ncard := by
    rw [Fintype.card_fun,← Nat.card_eq_fintype_card (α := ↥S),Nat.card_coe_set_eq,mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos few.le)).trans many
  obtain ⟨Q,qb,count,k,color⟩ := common B code b size
  obtain ⟨i,hi⟩ := (Set.ncard_pos Q.toFinite).mp (by omega)
  obtain ⟨x,xs,y,ys,ne⟩ := all i (qb hi)
  refine ⟨Q,qb,count,x,sub xs,y,sub ys,fun eq ↦ ne (congrArg _ eq),?_⟩
  intro j hj
  have same := (color i hi).trans (color j hj).symm
  exact fun h ↦ ne ((congrFun same ⟨x,xs⟩).trans (h.trans (congrFun same ⟨y,ys⟩).symm))

omit [Fintype T] [Field 𝕜] [Fintype 𝕜] in
theorem large (sub : S ⊆ C) (pos : 3 ≤ b) (big : b ≤ S.ncard)
    (unique : ∀ x : S, ∃ i ∈ B, ∃ a, M i x.val ≠ a ∧ ∀ y ∈ S, y ≠ x.val → M i y = a) :
    ∃ Q ⊆ B, Q.ncard = b ∧ DistinctUnits C M Q := by
  choose f fb a neAt diff using unique
  have inj : Injective f := by
    intro x y eq
    apply Subtype.ext
    by_contra ne
    have outside : ¬ S ⊆ {x.val,y.val} := by
      intro le
      have count := (Set.ncard_le_ncard le).trans (Set.ncard_insert_le _ _)
      rw [Set.ncard_singleton] at count
      omega
    obtain ⟨z,zs,miss⟩ := Set.not_subset.mp outside
    have xy := diff x y.val y.property (fun h ↦ ne h.symm)
    have xz := diff x z zs (fun h ↦ miss (.inl h))
    have yz := diff y z zs (fun h ↦ miss (.inr h))
    rw [eq] at xy xz
    exact neAt y (xy.trans (xz.symm.trans yz))
  have count : b ≤ (Set.range f).ncard := by
    rw [Set.ncard_range_of_injective inj,Nat.card_coe_set_eq]
    exact big
  obtain ⟨Q,inside,size⟩ := Set.exists_subset_card_eq count
  obtain ⟨x₀,hx⟩ := (Set.ncard_pos S.toFinite).mp (by omega)
  let p : T → E := extend f Subtype.val (fun _ ↦ x₀)
  have read (x : S) : p (f x) = x.val := inj.extend_apply _ _ x
  have qb : Q ⊆ B := by
    intro i hi
    obtain ⟨x,rfl⟩ := inside hi
    exact fb x
  refine ⟨Q,qb,size,p,?_,?_,?_⟩
  · intro i hi
    obtain ⟨x,rfl⟩ := inside hi
    rw [read]
    exact sub x.property
  · intro i hi j hj eq
    obtain ⟨x,rfl⟩ := inside hi
    obtain ⟨y,rfl⟩ := inside hj
    rw [read,read] at eq
    exact congrArg f (Subtype.ext eq)
  intro i hi
  obtain ⟨x,rfl⟩ := inside hi
  rw [read]
  refine ⟨a x,neAt x,?_⟩
  intro j hj ne
  obtain ⟨y,rfl⟩ := inside hj
  rw [read]
  exact diff x y.val y.property (fun eq ↦ ne (congrArg f (Subtype.ext eq.symm)))

end Thinning

theorem oneSide : OneSide 𝕜 := by
  intro E T _ _ C M B b pos many proper
  let family := {S | S ⊆ C ∧ ∀ i ∈ B, splits S (M i)}
  have start : C ∈ family := ⟨Set.Subset.rfl,proper⟩
  obtain ⟨S,⟨sub,all⟩,least⟩ := Set.exists_min_image family Set.ncard family.toFinite ⟨_,start⟩
  rcases lt_or_ge S.ncard b with few|big
  · obtain ⟨Q,qb,num,pair⟩ := Thinning.small sub all pos many few
    exact ⟨Q,qb,num,true,pair⟩
  have unique (x : S) : ∃ i ∈ B, ∃ a, M i x.val ≠ a ∧ ∀ y ∈ S, y ≠ x.val → M i y = a := by
    have fail : ¬ ∀ i ∈ B, splits (S \ {x.val}) (M i) := by
      intro keep
      have strict : S \ {x.val} ⊂ S := ⟨Set.sdiff_subset,fun le ↦ (le x.property).2 rfl⟩
      exact (Set.ncard_lt_ncard strict).not_ge (least _ ⟨strict.1.trans sub,keep⟩)
    push Not at fail
    obtain ⟨i,hi,bad⟩ := fail
    exact ⟨i,hi,Thinning.essential (all i hi) bad⟩
  obtain ⟨Q,qb,num,units⟩ := Thinning.large sub pos big unique
  exact ⟨Q,qb,num,false,units⟩

end

section

variable [Fintype 𝕜]

namespace Thinning

/-- Process a left circuit, then recurse on the remaining circuits.
The first circuit's outcome persists under all further restrictions. -/
theorem repeat_choice (m b : ℕ) (pos : 3 ≤ b) :
    ∃ r : ℕ, b ≤ r ∧
      ∀ {E T : Type} [Fintype E] [Fintype T] (A : Set (Set E)) (B : Set T)
        (M : Set E → T → E → 𝕜),
        A.ncard = m → B.ncard = r → (∀ C ∈ A, ∀ i ∈ B, splits C (M C i)) →
        ∃ Q ⊆ B, Q.ncard = b ∧ ∀ C ∈ A, ∃ u, Uniform C (M C) Q u := by
  induction m with
  | zero =>
    refine ⟨b,le_rfl,?_⟩
    intro E T _ _ A B M empty count _
    refine ⟨B,Set.Subset.rfl,count,?_⟩
    intro C c
    have := (Set.ncard_pos A.toFinite).mpr ⟨C,c⟩
    omega
  | succ m ih =>
    obtain ⟨r,br,more⟩ := ih
    refine ⟨r * Fintype.card 𝕜 ^ r,br.trans (Nat.le_mul_of_pos_right _ (by positivity)),?_⟩
    intro E T _ _ A B M size count proper
    obtain ⟨C,c⟩ := (Set.ncard_pos A.toFinite).mp (by omega)
    obtain ⟨R,rb,num,u,uniform⟩ := oneSide C (M C) B r (pos.trans br) count.ge (proper C c)
    have left : (A \ {C}).ncard = m := by
      rw [Set.ncard_sdiff_singleton_of_mem c,size]
      omega
    obtain ⟨Q,qr,out,all⟩ := more (A \ {C}) R M left num
      (fun D d i hi ↦ proper D d.1 i (rb hi))
    refine ⟨Q,qr.trans rb,out,?_⟩
    intro D d
    by_cases eq : D = C
    · subst D
      exact ⟨u,uniform.mono qr⟩
    exact all D ⟨d,eq⟩

end Thinning

theorem bothSides : BothSides 𝕜 := by
  intro l b _ pos
  obtain ⟨r,br,choose⟩ := Thinning.repeat_choice (𝕜 := 𝕜) (2*l) b pos
  refine ⟨r,by omega,?_⟩
  intro E T _ _ A B M size count proper
  obtain ⟨Q,qb,num,all⟩ := choose A B M size count proper
  choose! color good using all
  obtain ⟨L,la,n,u,same⟩ := Thinning.common A color l (by rw [Fintype.card_bool,size])
  refine ⟨L,la,Q,qb,n,num,u,?_⟩
  intro C c
  rw [← same C c]
  exact good C (la c)

end

section

variable [Fintype 𝕜]

variable {E T : Type} [Fintype E] [Fintype T]

def Mode (common : Bool) (y : T → 𝕜) : Prop :=
  if common then ∀ i j, y i = y j else ∑ i, y i = 0

/-- A word with sum zero supported inside the retained part of a circuit.
No condition is imposed outside this circuit. -/
def Allows (C K : Set E) (x : E → 𝕜) : Prop :=
  (∑ i ∈ C.toFinset, x i) = 0 ∧ ∀ i ∈ C \ K, x i = 0

structure Gate (C K : Set E) (N : T → E → 𝕜) (p : T → E) (common : Bool) : Prop where
  inside : K ⊆ C
  spot : ∀ i, p i ∈ K
  eval : ∀ i, ∃ a : 𝕜, a ≠ 0 ∧ ∀ x : E → 𝕜, Allows C K x → response (N i) x C = x (p i) * a
  mode : ∀ x : E → 𝕜, Allows C K x → Mode common (x ∘ p)
  realize : ∀ y, Mode common y → ∃ x : E → 𝕜, Allows C K x ∧ ∀ i, x (p i) = y i

def LeftGate (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E T : Type} [Fintype E] [Fintype T] (C : Set E) (M : T → E → 𝕜) (Q : Set T)
    (common : Bool) {k : ℕ} (d : Fin k → T), Uniform C M Q common →
    Injective d → (∀ i, d i ∈ Q) → (∀ i, splits C (M (d i))) →
    ∃ (K : Set E) (p : Fin k → E), Gate C K (M ∘ d) p common

def RightGate (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (C : Set E) (S T : E → 𝕜), splits C S → splits C T →
    ∃ K ⊆ C, ∃ x ∈ K, ∃ a b : 𝕜, a ≠ 0 ∧ b ≠ 0 ∧
      (∀ w : E → 𝕜, Allows C K w → response S w C = w x * a ∧ response T w C = w x * b) ∧
      ∀ b : 𝕜, ∃ w, Allows C K w ∧ w x = b

def Patching (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {I E : Type} [Fintype I] [Fintype E] (U : Space 𝕜 E) (C K : I → Set E),
    Injective C → Direct U (Set.range C) → ∀ d, (∀ i, Normal U (C i) d) → ∃ J : Set E,
    (∀ x ∈ center U J, ∀ i, Allows (C i) (K i) (weight d x)) ∧
    (∀ data : I → (E → 𝕜), (∀ i, Allows (C i) (K i) (data i)) →
      ∃ x ∈ center U J, ∀ i, ∀ e ∈ C i, weight d x e = data i e)

end

section

variable [Fintype 𝕜]

namespace Gates

variable {E : Type} [Fintype E] {C K : Set E} {i j : E} {x : E → 𝕜}

def totalOn (C : Set E) (x : E → 𝕜) := ∑ i ∈ C.toFinset, x i

omit [Fintype 𝕜] in
theorem restrict (sub : K ⊆ C) (zero : ∀ i ∈ C \ K, x i = 0) :
    ∑ i ∈ C.toFinset, x i = totalOn K x := by
  have h := Last.restrict (fun _ ↦ (1 : 𝕜)) x zero
  rw [Set.inter_eq_right.mpr sub] at h
  simpa [response,totalOn] using h.symm

omit [Fintype 𝕜] in
theorem read (m : E → 𝕜) (b : 𝕜) (allow : Allows C K x) (hi : i ∈ C)
    (same : ∀ j ∈ K, i ≠ j → m j = b) : response m x C = x i * (m i - b) := by
  calc
    _ = ∑ j ∈ C.toFinset, x j * (m j - b) := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,allow.1,zero_mul,sub_zero,response]
    _ = _ := by
      apply sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi)
      intro j hj ne
      by_cases h : j ∈ K
      · rw [same j h ne.symm,sub_self,mul_zero]
      rw [allow.2 j ⟨Set.mem_toFinset.mp hj,h⟩,zero_mul]

omit [Fintype 𝕜] in
theorem pair_read (m : E → 𝕜) (allow : Allows C {i,j} x) (hi : i ∈ C) :
    response m x C = x i * (m i - m j) := by
  apply read m _ allow hi
  rintro k (rfl|mem) ne
  · exact (ne rfl).elim
  exact congrArg m (show k = j from mem)

omit [Fintype E] in
theorem pair_inside (hi : i ∈ C) (hj : j ∈ C) : ({i,j} : Set E) ⊆ C :=
  Set.insert_subset hi (Set.singleton_subset_iff.mpr hj)

omit [Fintype 𝕜] in
theorem realize_pair (hi : i ∈ C) (hj : j ∈ C) (ne : i ≠ j) (b : 𝕜) :
    ∃ x : E → 𝕜, Allows C {i,j} x ∧ x i = b := by
  let x : (E → 𝕜) := Pi.single i b - Pi.single j b
  have off : ∀ k ∈ C \ {i,j}, x k = 0 := by
    rintro k ⟨_,h⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at h
    simp [x,h.1,h.2]
  have xi : x i = b := by simp [x,ne]
  have xj : x j = -b := by simp [x,ne.symm]
  refine ⟨x,⟨?_,off⟩,xi⟩
  rw [restrict (pair_inside hi hj) off]
  trans ∑ e ∈ ({i,j} : Finset E), x e
  · apply sum_congr _ (fun _ _ ↦ rfl)
    ext
    simp
  rw [sum_pair ne,xi,xj,add_neg_cancel]

end Gates
end

section

namespace Gates

variable {E : Type} [Fintype E] {C : Set E} {k : ℕ} {p : Fin k → E}

theorem sum_range (inj : Injective p) (x : E → 𝕜) :
    totalOn (Set.range p) x = ∑ i, x (p i) := by
  unfold totalOn
  trans ∑ e ∈ univ.image p, x e
  · apply sum_congr _ (fun _ _ ↦ rfl)
    ext
    simp
  exact sum_image inj.injOn

theorem realize_range (sub : Set.range p ⊆ C) (inj : Injective p)
    (y : Fin k → 𝕜) (zero : ∑ i, y i = 0) :
    ∃ x : E → 𝕜, Allows C (Set.range p) x ∧ ∀ i, x (p i) = y i := by
  let x : (E → 𝕜) := Function.extend p y 0
  have eq (i) : x (p i) = y i := inj.extend_apply _ _ _
  have off : ∀ e ∈ C \ Set.range p, x e = 0 := by
    intro e he
    exact Function.extend_apply' _ _ _ he.2
  refine ⟨x,⟨?_,off⟩,eq⟩
  rw [restrict sub off,sum_range inj]
  simp only [eq,zero]

theorem constant (y : Fin k → 𝕜) (same : ∀ i j, y i = y j) :
    ∃ b, ∀ i, b = y i := by
  by_cases ne : Nonempty (Fin k)
  · exact ⟨y ne.some,same ne.some⟩
  exact ⟨0,fun i ↦ (ne ⟨i⟩).elim⟩

end Gates

variable [Fintype 𝕜]

theorem leftGate : LeftGate 𝕜 := by
  intro E T _ _ C M Q common k d uni inj mem part
  cases common with
  | false =>
    have units : DistinctUnits C M Q := uni
    obtain ⟨p,into,unique,diff⟩ := units
    have sub : Set.range (p ∘ d) ⊆ C := Set.range_subset_iff.mpr fun i ↦ into (mem i)
    have one : Injective (p ∘ d) := fun i j eq ↦ inj (unique (mem i) (mem j) eq)
    refine ⟨_,p ∘ d,sub,fun i ↦ Set.mem_range_self i,?_,?_,?_⟩
    · intro i
      obtain ⟨a,ne,same⟩ := diff _ (mem i)
      refine ⟨_,sub_ne_zero.mpr ne,fun x allow ↦ Gates.read _ _ allow (into (mem i)) ?_⟩
      rintro _ ⟨j,rfl⟩ h
      exact same _ (mem j) (fun eq ↦ h (congrArg p eq))
    · intro x allow
      change ∑ i, x ((p ∘ d) i) = 0
      rw [← Gates.sum_range one, ← Gates.restrict sub allow.2]
      exact allow.1
    exact fun y zero ↦ Gates.realize_range sub one y zero
  | true =>
    have pair : ConstantPair C M Q := uni
    obtain ⟨a,ha,b,hb,ne,diff⟩ := pair
    refine ⟨{a,b},fun _ ↦ a,Gates.pair_inside ha hb,fun _ ↦ Set.mem_insert _ _,?_,?_,?_⟩
    · exact fun i ↦ ⟨_,sub_ne_zero.mpr (diff _ (mem i)),fun _ allow ↦ Gates.pair_read _ allow ha⟩
    · exact fun _ _ _ _ ↦ rfl
    intro y same
    obtain ⟨v,eq⟩ := Gates.constant y same
    obtain ⟨x,allow,read⟩ := Gates.realize_pair ha hb ne v
    exact ⟨x,allow,fun i ↦ read.trans (eq i)⟩

theorem rightGate_of_twoMasks (h : TwoMasks 𝕜) : RightGate 𝕜 := by
  intro E _ C S T s t
  obtain ⟨a,ha,b,hb,ne,left,right⟩ := h C S T s t
  exact ⟨{a,b},Gates.pair_inside ha hb,a,Set.mem_insert _ _,
    _,_,sub_ne_zero.mpr left,sub_ne_zero.mpr right,
    fun _ allow ↦ ⟨Gates.pair_read _ allow ha,Gates.pair_read _ allow ha⟩,
    Gates.realize_pair ha hb ne⟩

end

section

variable [Fintype 𝕜]

theorem rightGate : RightGate 𝕜 := rightGate_of_twoMasks twoMasks

end

section

variable {E I : Type} [Fintype E] {U : Space 𝕜 E}

/-- The single weighted equation cuts out the projection to a circuit. -/
theorem Circuit.realize {C : Set E} (c : Circuit U C) {d x : E → 𝕜} (norm : Normal U C d) (even : response d x C = 0) :
    restrictCoords 𝕜 C x ∈ project U C := by
  obtain ⟨e,he⟩ := c.nonempty
  have strict : C \ {e} ⊂ C := ⟨Set.sdiff_subset,fun sub ↦ (sub he).2 rfl⟩
  have full : project U (C \ {e}) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact c.minimal _ strict
  obtain ⟨y,hy,same⟩ := mem_project.mp
    (show restrictCoords 𝕜 (C \ {e}) x ∈ project U (C \ {e}) from full.ge Submodule.mem_top)
  have other (i : E) (hi : i ∈ C) (ne : i ≠ e) : y i = x i :=
    congrFun same ⟨i,hi,ne⟩
  have total : (∑ i ∈ C.toFinset, (y i * d i - x i * d i)) = 0 := by
    rw [sum_sub_distrib]
    change response d y C - response d x C = 0
    rw [norm.2 y hy,even,sub_self]
  rw [sum_eq_single_of_mem e (Set.mem_toFinset.mpr he)
    (fun i hi ne ↦ sub_eq_zero.mpr (congrArg (· * d i) (other i (Set.mem_toFinset.mp hi) ne)))] at total
  refine mem_project.mpr ⟨y,hy,?_⟩
  funext i
  change y i.val = x i.val
  rcases eq_or_ne i.val e with eq|ne
  · rw [eq,mul_right_cancel₀ (norm.1 e he) (sub_eq_zero.mp total)]
  exact other i i.property ne

/-- Zero overlap lets each individual lift vanish on all other summands. -/
theorem Direct.patch [Fintype I] {C : I → Set E} (dir : Direct U (Set.range C))
    (inj : Injective C) {d : E → 𝕜} (norm : ∀ i, Normal U (C i) d) (data : I → E → 𝕜)
    (even : ∀ i, response d (data i) (C i) = 0) :
    ∃ x ∈ U, ∀ i, ∀ e ∈ C i, x e = data i e := by
  let rest (i : I) := ⋃₀ (Set.range C \ {C i})
  have lift (i : I) : ∃ y ∈ center U (rest i),
      restrictCoords 𝕜 (C i) y = restrictCoords 𝕜 (C i) (data i) := by
    apply mem_project.mp
    rw [show project (center U (rest i)) (C i) = project U (C i) from
      project_center_of_overlap (dir.skew _ (Set.mem_range_self i))]
    exact (dir.circuit _ (Set.mem_range_self i)).realize (norm i) (even i)
  choose y pin same using lift
  refine ⟨∑ i, y i,U.sum_mem fun i _ ↦ (pin i).1,?_⟩
  intro i e he
  rw [Finset.sum_apply,sum_eq_single_of_mem i (mem_univ _)]
  · exact congrFun (same i) ⟨e,he⟩
  intro j _ ne
  have mem : e ∈ rest j := ⟨C i,⟨Set.mem_range_self _,fun eq ↦ ne (inj eq).symm⟩,he⟩
  exact congrFun (LinearMap.mem_ker.mp (pin j).2) ⟨e,mem⟩

variable [Fintype 𝕜]

theorem patching : Patching 𝕜 := by
  intro I E _ _ U C K inj dir d norm
  let J := ⋃ i, C i \ K i
  refine ⟨J,?_,?_⟩
  · intro x hx i
    refine ⟨(norm i).2 x hx.1,fun e he ↦ ?_⟩
    rw [weight,(mem_center_iff.mp hx).2 _ (Set.mem_iUnion.mpr ⟨i,he⟩),zero_mul]
  intro data ok
  let raw (i : I) (e : E) := data i e / d e
  have eq (i) (e) (he : e ∈ C i) : raw i e * d e = data i e :=
    div_mul_cancel₀ _ ((norm i).1 _ he)
  have good (i) : response d (raw i) (C i) = 0 :=
    (sum_congr rfl (fun e he ↦ eq i e (Set.mem_toFinset.mp he))).trans (ok i).1
  obtain ⟨x,hx,same⟩ := dir.patch inj norm raw good
  refine ⟨x,mem_center_iff.mpr ⟨hx,?_⟩,fun i e he ↦ ?_⟩
  · intro e he
    obtain ⟨i,h⟩ := Set.mem_iUnion.mp he
    simp only [same i e h.1,raw,(ok i).2 e h,zero_div]
  rw [weight,same i e he,eq i e he]

end

section

variable [Fintype 𝕜]

variable {E : Type} [Fintype E] {k : ℕ}

/- GGW (2007), §10. We use a complete bipartite graph with k vertices
on each side. In either case of Lemma 10.3 we obtain k² distinct nonzero
columns of rank at most 2k in a minor of the space or its dual. The
coefficients can depend on the edge. -/

abbrev Board (k : ℕ) := Fin k × Fin k

def Fits (common : Bool) (a b : Board k → 𝕜) : Prop :=
  (∀ i, Mode common (fun j ↦ a (i,j))) ∧ (∀ j, Mode common (fun i ↦ b (i,j)))

/-- Two labels per edge, each joining its own endpoint to a free coordinate.
All assignments satisfying the local zero-sum or equality conditions lift. -/
def HasCode (U : Space 𝕜 E) (k : ℕ) (common : Bool) : Prop :=
  ∃ r p q : Board k → E, ∃ A B C D : Board k → 𝕜,
    (∀ z, A z ≠ 0) ∧ (∀ z, B z ≠ 0) ∧ (∀ z, C z ≠ 0) ∧ (∀ z, D z ≠ 0) ∧
    (∀ x ∈ U, ∃ a b, Fits common a b ∧ ∀ z,
      x (p z) = a z * A z + x (r z) * B z ∧ x (q z) = b z * C z + x (r z) * D z) ∧
    (∀ a b u : Board k → 𝕜, Fits common a b → ∃ x ∈ U, ∀ z,
      x (r z) = u z ∧ x (p z) = a z * A z + u z * B z ∧ x (q z) = b z * C z + u z * D z)

def ForceCode (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ n k : ℕ, 4 ≤ n → 3 ≤ k → ∃ m h : ℕ, 2 ≤ m ∧ 1 ≤ h ∧
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set (Set E)),
      OmitBoth n U → Direct U P → P.ncard = m → PairLinks U P h →
      ∃ (V : Space 𝕜 E) (common : Bool), OmitBoth n V ∧ HasCode V k common

def CodeDensity (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ n a k : ℕ, Sparse 𝕜 n a → ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (common : Bool),
    OmitBoth n U → HasCode U k common → k * k ≤ a * (2*k)

end

section

variable [Fintype 𝕜]

variable {E : Type} [Fintype E] {k : ℕ}

abbrev Ends (k : ℕ) := Fin k ⊕ Fin k

def edge (v : Ends k) (t : Fin k) : Board k := Sum.elim (fun i ↦ (i,t)) (fun j ↦ (t,j)) v

/-- Disjoint circuits indexed by vertices and by edges. Each incidence
label reads a linear combination of values on the two incident circuits. -/
structure Ports (U : Space 𝕜 E) (common : Bool) (C : Ends k → Set E) (D : Board k → Set E)
    (K : Ends k → Set E) (L : Board k → Set E) (p : Ends k → Fin k → E)
    (r : Board k → E) (e : Ends k → Fin k → E) (d : E → 𝕜) : Prop where
  inj : Injective (Sum.elim C D)
  dir : Direct U (Set.range (Sum.elim C D))
  norm : ∀ i, Normal U (Sum.elim C D i) d
  left : ∀ v t, p v t ∈ C v
  right : ∀ z, r z ∈ D z
  mode : ∀ v (x : E → 𝕜), Allows (C v) (K v) x → Mode common (x ∘ p v)
  read : ∀ v t, ∃ a b : 𝕜, a ≠ 0 ∧ b ≠ 0 ∧ ∀ x ∈ U,
    Allows (C v) (K v) (weight d x) → Allows (D (edge v t)) (L (edge v t)) (weight d x) →
    x (e v t) = weight d x (p v t) * a + x (r (edge v t)) * b
  realize : ∀ v y, Mode common y → ∃ x : E → 𝕜, Allows (C v) (K v) x ∧ ∀ t, x (p v t) = y t
  free : ∀ z (b : 𝕜), ∃ x : E → 𝕜, Allows (D z) (L z) x ∧ x (r z) = b

def PortSelection (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ b : ℕ, 1 ≤ b ∧
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (A B : Set (Set E)),
      Bipartite U A B → A.ncard = 2 * (2*k) → B.ncard = b →
      ∃ (common : Bool) (C : Ends k → Set E), ∃ D K L p r e d, Ports U common C D K L p r e d

def PortProjection (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] {k : ℕ} (U : Space 𝕜 E) (common : Bool) (C : Ends k → Set E)
    D K L p r e d, Ports U common C D K L p r e d → ∃ J : Set E, HasCode (center U J) k common

end

section

variable [Fintype 𝕜]

variable {k : ℕ}

theorem edge_injective (v : Ends k) : Injective (edge v) := by
  cases v with
  | inl i => exact fun _ _ eq ↦ congrArg Prod.snd eq
  | inr j => exact fun _ _ eq ↦ congrArg Prod.fst eq

theorem name_set {T I : Type} [Fintype T] [Fintype I] (P : Set T)
    (cnt : P.ncard = Fintype.card I) : ∃ f : I → T, Injective f ∧ ∀ i, f i ∈ P := by
  let g : P ≃ I := Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,cnt])
  exact ⟨fun i ↦ (g.symm i).val,Subtype.val_injective.comp g.symm.injective,
    fun i ↦ (g.symm i).property⟩

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {A B : Set (Set E)} {k : ℕ}

theorem Bipartite.indexed (bic : Bipartite U A B) {C : Ends k → Set E} {D : Board k → Set E}
    (cl : Injective C) (dr : Injective D) (ca : ∀ v, C v ∈ A) (db : ∀ z, D z ∈ B) :
    Injective (Sum.elim C D) ∧ Direct U (Set.range (Sum.elim C D)) := by
  have diff (v z) : C v ≠ D z :=
    fun eq ↦ Set.disjoint_left.mp bic.sep (ca v) (eq.symm ▸ db z)
  constructor
  · rintro (v|z) (w|t) eq
    · exact congrArg Sum.inl (cl eq)
    · exact (diff _ _ eq).elim
    · exact (diff _ _ eq.symm).elim
    exact congrArg Sum.inr (dr eq)
  apply bic.direct.subset
  rintro _ ⟨v|z,rfl⟩
  · exact .inl (ca v)
  exact .inr (db z)

variable [Fintype 𝕜]

theorem portSelection_of_gates (thin : BothSides 𝕜) (left : LeftGate 𝕜) (right : RightGate 𝕜) :
    PortSelection 𝕜 := by
  intro k hk
  obtain ⟨b,hb,sel⟩ := thin (2*k) (k*k) (by omega) (by nlinarith)
  refine ⟨b,hb,?_⟩
  intro E _ U A B bic ha h
  obtain ⟨C₀,c₀⟩ := (Set.ncard_pos A.toFinite).mp (by omega)
  obtain ⟨i,_⟩ := bic.direct.nonempty _ (Or.inl c₀)
  let _ : Nonempty E := ⟨i⟩
  obtain ⟨d,normal,given⟩ := bic.data
  choose! e M N ms ns sums using given
  obtain ⟨F,fa,Q,qb,hf,hq,u,uni⟩ := sel A B M ha h ms
  obtain ⟨C,cl,cf⟩ := name_set (I := Ends k) F (by simp [Ends,hf,two_mul])
  obtain ⟨D,dr,dq⟩ := name_set (I := Board k) Q (by simp [Board,hq])
  have ca (v) := fa (cf v)
  have db (z) := qb (dq z)
  have row (v : Ends k) := left (C v) (M (C v)) Q u (D ∘ edge v)
    (uni _ (cf v)) (dr.comp (edge_injective v)) (fun t ↦ dq _) (fun t ↦ ms _ (ca v) _ (db _))
  choose K p gate using row
  have col (z : Board k) := right (D z) (N (C (.inl z.1)) (D z)) (N (C (.inr z.2)) (D z))
    (ns _ (ca _) _ (db z)) (ns _ (ca _) _ (db z))
  choose L sub r spot a b liveA liveB pair free using col
  obtain ⟨inj,direct⟩ := bic.indexed cl dr ca db
  have norm (i : Ends k ⊕ Board k) : Normal U (Sum.elim C D i) d := by
    cases i with
    | inl v => exact normal _ (.inl (ca v))
    | inr z => exact normal _ (.inr (db z))
  refine ⟨u,C,D,K,L,p,r,fun v t ↦ e (C v) (D (edge v t)),d,inj,direct,norm,
    fun v t ↦ (gate v).inside ((gate v).spot t),fun z ↦ sub z (spot z),
    fun v ↦ (gate v).mode,?_,fun v ↦ (gate v).realize,free⟩
  intro v t
  obtain ⟨s,hs,ev⟩ := (gate v).eval t
  have nz (z) : d (r z) ≠ 0 := (norm (.inr z)).1 _ (sub z (spot z))
  cases v with
  | inl i =>
    refine ⟨s,d (r (i,t)) * a (i,t),hs,mul_ne_zero (nz _) (liveA _),?_⟩
    intro x hx cv dz
    refine (sums _ (ca _) _ (db (i,t)) x hx).trans (congrArg₂ (· + ·) (ev _ cv) ?_)
    exact ((pair (i,t) _ dz).1).trans (mul_assoc _ _ _)
  | inr j =>
    refine ⟨s,d (r (t,j)) * b (t,j),hs,mul_ne_zero (nz _) (liveB _),?_⟩
    intro x hx cv dz
    refine (sums _ (ca _) _ (db (t,j)) x hx).trans (congrArg₂ (· + ·) (ev _ cv) ?_)
    exact ((pair (t,j) _ dz).2).trans (mul_assoc _ _ _)

end

section

variable [Fintype 𝕜]

theorem portProjection : PortProjection 𝕜 := by
  intro E _ k U common C D K L p r e d ports
  obtain ⟨J,allowed,patch⟩ :=
    patching U (Sum.elim C D) (Sum.elim K L) ports.inj ports.dir d ports.norm
  choose A B liveA liveB val using ports.read
  have read (x : E → 𝕜) (hx : x ∈ center U J) (v : Ends k) (t : Fin k) :
      x (e v t) = weight d x (p v t) * A v t + x (r (edge v t)) * B v t :=
    val v t x hx.1 (allowed x hx (.inl v)) (allowed x hx (.inr (edge v t)))
  refine ⟨J,r,fun z ↦ e (.inl z.1) z.2,fun z ↦ e (.inr z.2) z.1,
    fun z ↦ A (.inl z.1) z.2,fun z ↦ B (.inl z.1) z.2,
    fun z ↦ A (.inr z.2) z.1,fun z ↦ B (.inr z.2) z.1,
    fun z ↦ liveA _ _,fun z ↦ liveB _ _,fun z ↦ liveA _ _,fun z ↦ liveB _ _,?_,?_⟩
  · intro x hx
    refine ⟨fun z ↦ weight d x (p (.inl z.1) z.2),fun z ↦ weight d x (p (.inr z.2) z.1),⟨?_,?_⟩,?_⟩
    · exact fun i ↦ ports.mode (.inl i) _ (allowed x hx (.inl (.inl i)))
    · exact fun j ↦ ports.mode (.inr j) _ (allowed x hx (.inl (.inr j)))
    rintro ⟨i,j⟩
    exact ⟨read x hx (.inl i) j,read x hx (.inr j) i⟩
  intro a b u fits
  let endpoint : Ends k → (Fin k → 𝕜) :=
    Sum.elim (fun i j ↦ a (i,j)) (fun j i ↦ b (i,j))
  have mode (v : Ends k) : Mode common (endpoint v) := by
    cases v with
    | inl i => exact fits.1 i
    | inr j => exact fits.2 j
  choose left okLeft value using fun v ↦ ports.realize v (endpoint v) (mode v)
  choose right okRight valueRight using fun z ↦ ports.free z (u z * d (r z))
  have ok (i : Ends k ⊕ Board k) :
      Allows (Sum.elim C D i) (Sum.elim K L i) (Sum.elim left right i) := by
    cases i with
    | inl v => exact okLeft v
    | inr z => exact okRight z
  obtain ⟨x,hx,same⟩ := patch (Sum.elim left right) ok
  have free (z : Board k) : x (r z) = u z :=
    mul_right_cancel₀ ((ports.norm (.inr z)).1 _ (ports.right z))
      ((same (.inr z) _ (ports.right z)).trans (valueRight z))
  have eval (v : Ends k) (t : Fin k) : x (e v t) = endpoint v t * A v t + u (edge v t) * B v t := by
    have val : weight d x (p v t) = endpoint v t :=
      (same (.inl v) _ (ports.left v t)).trans (value v t)
    rw [read x hx,val,free]
  refine ⟨x,hx,?_⟩
  rintro ⟨i,j⟩
  exact ⟨free (i,j),eval (.inl i) j,eval (.inr j) i⟩

end

section

variable [Fintype 𝕜]

theorem portSelection : PortSelection 𝕜 := portSelection_of_gates bothSides leftGate rightGate

theorem forceCode : ForceCode 𝕜 := by
  intro n k hn hk
  obtain ⟨b,hb,select⟩ := portSelection (𝕜 := 𝕜) k hk
  obtain ⟨m,h,hm,hh,force⟩ := forceBipartite (𝕜 := 𝕜) n (2 * (2*k)) b hn (by omega) hb
  refine ⟨m,h,hm,hh,?_⟩
  intro E _ U P exc dir count links
  obtain ⟨V,A,B,omits,bic,ca,cb⟩ := force U P exc dir count links
  obtain ⟨u,C,D,K,L,p,r,e,d,ports⟩ := select V A B bic ca cb
  obtain ⟨J,proj⟩ := portProjection V u C D K L p r e d ports
  exact ⟨_,u,(paddedExclusion n V J omits).1,proj⟩

end

section

variable [Fintype 𝕜]

namespace Code

variable {k : ℕ} (A B : Board k → 𝕜)

def sums : ((Fin k → 𝕜) × (Fin k → 𝕜)) →ₗ[𝕜] (Board k → 𝕜) where
  toFun p z := p.1 z.1 * A z + p.2 z.2 * B z
  map_add' _ _ := by ext; simp [add_mul,add_add_add_comm]
  map_smul' _ _ := by ext; simp [mul_add,mul_assoc]

def stars : Space 𝕜 (Board k) := LinearMap.range (sums A B)

omit [Fintype 𝕜] in
theorem eval (x y : Fin k → 𝕜) (z : Board k) :
    sums A B (x,y) z = x z.1 * A z + y z.2 * B z := rfl

omit [Fintype 𝕜] in
theorem dot (x y : Fin k → 𝕜) (u : Board k → 𝕜) :
    sums A B (x,y) ⬝ᵥ u =
      x ⬝ᵥ (fun i ↦ ∑ j, A (i,j) * u (i,j)) + y ⬝ᵥ (fun j ↦ ∑ i, B (i,j) * u (i,j)) := by
  unfold dotProduct
  rw [Fintype.sum_prod_type]
  simp only [eval,add_mul,sum_add_distrib,Finset.mul_sum,mul_assoc]
  exact congrArg (_ + ·) (Finset.sum_comm)

omit [Fintype 𝕜] in
theorem mem_dual_stars (u : Board k → 𝕜) :
    u ∈ Binary.dual (stars A B) ↔ Fits false (fun z ↦ A z * u z) (fun z ↦ B z * u z) := by
  rw [mem_dual]
  simp only [Fits,Mode,Bool.false_eq_true,↓reduceIte]
  constructor
  · intro orth
    constructor
    · intro i
      have h := orth _ (show sums A B (Pi.single i 1,0) ∈ stars A B from ⟨_,rfl⟩)
      simpa only [dot,single_dotProduct,one_mul,zero_dotProduct,add_zero] using h
    intro j
    have h := orth _ (show sums A B (0,Pi.single j 1) ∈ stars A B from ⟨_,rfl⟩)
    simpa only [dot,single_dotProduct,one_mul,zero_dotProduct,zero_add] using h
  rintro ⟨rows,cols⟩ _ ⟨⟨x,y⟩,rfl⟩
  rw [dot]
  simp [rows,cols,dotProduct]

theorem bound {n a : ℕ} (sparse : Sparse 𝕜 n a) (ha : ∀ z, A z ≠ 0) (hb : ∀ z, B z ≠ 0)
    (exc : OmitBoth n (stars A B)) : k * k ≤ a * (2*k) := by
  have rank : rk (stars A B) Set.univ ≤ 2*k := by
    rw [rank_univ,stars,two_mul]
    have h := LinearMap.finrank_range_le (sums A B)
    rw [finrank_prod,finrank_pi,Fintype.card_fin] at h
    exact h
  have live (z : Board k) (_ : z ∈ Set.univ) : ∃ u ∈ stars A B, u z ≠ 0 :=
    ⟨sums A B (Pi.single z.1 1,0),⟨_,rfl⟩,by simp [eval,ha]⟩
  have sep (z : Board k) (_ : z ∈ Set.univ) (w : Board k) (_ : w ∈ Set.univ)
      (same : ∀ u ∈ stars A B, u z = u w) : z = w := by
    apply Prod.ext
    · by_contra ne
      have h := same (sums A B (Pi.single w.1 1,0)) ⟨_,rfl⟩
      simp [eval,ne,Ne.symm (ha w)] at h
    by_contra ne
    have h := same (sums A B (0,Pi.single w.2 1)) ⟨_,rfl⟩
    simp [eval,ne,Ne.symm (hb w)] at h
  have h := labelDensity n a sparse _ _ exc live sep
  rw [Set.ncard_univ,Nat.card_prod,Nat.card_fin] at h
  exact h.trans (Nat.mul_le_mul_left _ rank)

end Code
end

section

variable [Fintype 𝕜]

open Replication

namespace Code

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {n k : ℕ}

omit [Fintype 𝕜] in
theorem read_omit (exc : OmitBoth n U) (J : Set E) (f : Board k → E)
    (free : ∀ u : Board k → 𝕜, ∃ x ∈ U, ∀ z, x (f z) = u z) :
    OmitBoth n (Replication.copies (center U J) f) := by
  have inj : Injective f := by
    intro z w eq
    obtain ⟨x,_,hx⟩ := free (Pi.single w 1)
    by_contra ne
    have bad := hx z
    rw [eq,hx w] at bad
    simp [ne] at bad
  have pin := (paddedExclusion n U J exc).1
  exact pin.hasMinor ((Minor.refl (U := center U J)).has.read_inj inj)

omit [Fintype 𝕜] in
theorem solve {a : 𝕜} (ha : a ≠ 0) (b x y : 𝕜) :
    x * a + y * b = 0 ↔ x = (-b / a) * y := by
  rw [div_mul_eq_mul_div,eq_div_iff ha,neg_mul,mul_comm b,eq_neg_iff_add_eq_zero]

/-- GGW (2007), Lemma 10.3, Case 2 and Lemma 10.2.
Pin the first incidence of each edge. Its second incidence then reads
a weighted sum of two independent vertex coordinates. -/
theorem common {l : ℕ} (sparse : Sparse 𝕜 n l) (exc : OmitBoth n U) (code : HasCode U k true) :
    k * k ≤ l * (2*k) := by
  obtain ⟨r,p,q,A,B,C,D,ha,hb,hc,hd,readout,lift⟩ := code
  let G (z) := -A z / B z
  let H (z) := G z * D z
  have omitQ := read_omit exc (Set.range p) q (by
    intro u
    obtain ⟨x,hx,eq⟩ := lift 0 0 (fun z ↦ u z / D z) (by simp [Fits,Mode])
    exact ⟨x,hx,fun z ↦ by simpa [div_mul_cancel₀ _ (hd z)] using (eq z).2.2⟩)
  have image : Replication.copies (center U (Set.range p)) q = stars H C := by
    ext u
    constructor
    · intro mem
      obtain ⟨x,hx,rfl⟩ := mem_copies.mp mem
      obtain ⟨a,b,fit,eq⟩ := readout x hx.1
      simp only [Fits,Mode,↓reduceIte] at fit
      have pin (z : Board k) : x (r z) = G z * a z := by
        apply (solve (hb z) _ _ _).mp
        rw [add_comm,← (eq z).1]
        exact (mem_center_iff.mp hx).2 _ (Set.mem_range_self z)
      refine ⟨(fun i ↦ a (i,i),fun j ↦ b (j,j)),?_⟩
      funext z
      obtain ⟨i,j⟩ := z
      rw [eval,read_apply,(eq _).2,pin]
      change a (i,i) * H (i,j) + b (j,j) * C (i,j) =
        b (i,j) * C (i,j) + G (i,j) * a (i,j) * D (i,j)
      rw [fit.1 i i j,fit.2 j j i]
      unfold H
      ring
    rintro ⟨⟨a,b⟩,rfl⟩
    obtain ⟨x,hx,eq⟩ := lift (fun z ↦ a z.1) (fun z ↦ b z.2) (fun z ↦ G z * a z.1)
      (by simp [Fits,Mode])
    refine mem_copies.mpr ⟨x,mem_center_iff.mpr ⟨hx,?_⟩,?_⟩
    · rintro _ ⟨z,rfl⟩
      rw [(eq z).2.1,add_comm]
      exact (solve (hb z) _ _ _).mpr rfl
    funext z
    rw [read_apply,(eq z).2.2,eval]
    unfold H
    ring
  rw [image] at omitQ
  exact bound H C sparse (fun z ↦ mul_ne_zero (div_ne_zero (neg_ne_zero.mpr (ha z)) (hb z))
    (hd z)) hc omitQ

/-- GGW (2007), Lemma 10.3, Case 1 and Lemma 10.1.
Contract both incidences and use the surviving edge labels in the dual. -/
theorem distinct {l : ℕ} (sparse : Sparse 𝕜 n l) (exc : OmitBoth n U) (code : HasCode U k false) :
    k * k ≤ l * (2*k) := by
  obtain ⟨r,p,q,A,B,C,D,ha,hb,hc,hd,readout,lift⟩ := code
  let J := Set.range p ∪ Set.range q
  let G (z) := -B z / A z
  let H (z) := -D z / C z
  have omitR := read_omit exc J r (by
    intro u
    obtain ⟨x,hx,eq⟩ := lift 0 0 u (by simp [Fits,Mode])
    exact ⟨x,hx,fun z ↦ (eq z).1⟩)
  have image : Replication.copies (center U J) r = Binary.dual (stars G H) := by
    ext u
    rw [mem_dual_stars]
    constructor
    · intro mem
      obtain ⟨x,hx,rfl⟩ := mem_copies.mp mem
      obtain ⟨a,b,fit,eq⟩ := readout x hx.1
      have pin := (mem_center_iff.mp hx).2
      have left : a = fun z ↦ G z * Replication.read 𝕜 r x z := funext fun z ↦ (solve (ha z) _ _ _).mp
        ((eq z).1.symm.trans (pin _ (.inl (Set.mem_range_self z))))
      have right : b = fun z ↦ H z * Replication.read 𝕜 r x z := funext fun z ↦ (solve (hc z) _ _ _).mp
        ((eq z).2.symm.trans (pin _ (.inr (Set.mem_range_self z))))
      rwa [left,right] at fit
    intro fit
    obtain ⟨x,hx,eq⟩ := lift _ _ u fit
    refine mem_copies.mpr ⟨x,mem_center_iff.mpr ⟨hx,?_⟩,funext fun z ↦ (eq z).1⟩
    rintro _ (⟨z,rfl⟩|⟨z,rfl⟩)
    · exact (eq z).2.1.trans ((solve (ha z) _ _ _).mpr rfl)
    exact (eq z).2.2.trans ((solve (hc z) _ _ _).mpr rfl)
  rw [image] at omitR
  apply bound G H sparse (fun z ↦ div_ne_zero (neg_ne_zero.mpr (hb z)) (ha z))
    (fun z ↦ div_ne_zero (neg_ne_zero.mpr (hd z)) (hc z))
  simpa only [dual_dual] using omitR.dual

end Code

theorem codeDensity : CodeDensity 𝕜 := by
  intro n a k sparse E _ U mode exc code
  cases mode with
  | false => exact Code.distinct sparse exc code
  | true => exact Code.common sparse exc code

theorem noCircuitFamily : NoCircuitFamily 𝕜 := by
  intro n hn
  obtain ⟨a,ha,sparse⟩ := vectorDensity (𝕜 := 𝕜) n hn
  obtain ⟨m,h,hm,hh,force⟩ := forceCode (𝕜 := 𝕜) n (2*a+1) hn (by omega)
  refine ⟨m,h,hm,hh,?_⟩
  intro E _ U P exc dir count links
  obtain ⟨V,u,omits,code⟩ := force U P exc dir count links
  have := codeDensity n a _ sparse V u omits code
  nlinarith

/-- GGW (2007), Theorem 2.2 in the finite-field setting, using
Lemmas 9.2 and 10.3 to rule out large families of skew circuits. -/
theorem linkedBound : LinkedBound 𝕜 := linkedBound_of_obstruction noCircuitFamily

end
end GroupOptimization.DeltaModularIP.Shared.geelenGerardsWhittle_aux_GGW

namespace GroupOptimization.DeltaModularIP

open Module Function Cliques Shared
open Shared.geelenGerardsWhittle_aux_GGW
open scoped Classical

/-- Theorem 7.12 (Geelen, Gerards and Whittle, Theorem 1.1). Over each
finite field, sufficiently large branch-width forces a minor isomorphic to
the cycle matroid of the grid on (m + 1)² vertices. U is the row space of
any representation of the input matroid. -/
theorem geelenGerardsWhittle (K : Type) [Field K] [Fintype K] (m : ℕ) (hm : 1 ≤ m) :
    ∃ ω : ℕ, ∀ (E : Type) [Fintype E] (U : Submodule K (E → K)),
      ω ≤ branchWidth U → GridMatroidMinor U (m + 1) := by
  obtain ⟨w,binary⟩ := geelenGerardsWhittle_aux_binary m
  obtain ⟨r,large⟩ := grid_of_linkedBound (𝕜 := K) linkedBound (m+2) (by omega)
  refine ⟨max w r,fun E _ U high ↦ ?_⟩
  by_cases h : ∃ V : BinarySpace E, ∀ X, finrank K (proj U X) = finrank (ZMod 2) (proj V X)
  · obtain ⟨V,same⟩ := h
    exact binary U V same ((le_max_left _ _).trans high)
  rw [branchWidth_eq] at high
  have grid := large U ((le_max_right _ _).trans high)
  obtain ⟨A,a,same⟩ := grid.trans (Grid.gradient_minor (m := m) (by omega))
  exact ⟨A,(coordinateMinor_iff_hasMinor U A).mpr a,fun S ↦ same S⟩

end GroupOptimization.DeltaModularIP
end

import GroupOptimization.DeltaModularIP.Shared.Device.Extract
import GroupOptimization.DeltaModularIP.Shared.PortCut.Squares
import GroupOptimization.DeltaModularIP.Shared.PotentialTable.TableRecovery
import GroupOptimization.DeltaModularIP.Shared.TableCluster.TableEnlarge

/-! # Rank available to an off-diagonal rectangle after reserving the pivots -/

namespace GroupOptimization.DeltaModularIP.Shared.PortCut

open Binary Relations TableEdit Mark Replication Module
open scoped Classical

/-- Reading the retained pivots is onto. The cross rectangle is contained
in its kernel because it uses only the complementary input coordinates. -/
theorem crossRank :
    open Finset Matrix Function Cap Saturation in
    open TableCut PotentialTable TableRegion in
    ∀ {E I : Type} [Fintype E] [Fintype I] (p : I → E) (f : Chart I E) (L : Set E),
      Identity p f →
        finrank (ZMod 2) (LinearMap.range (cross p f L)) + (p ⁻¹' L).ncard ≤ rk (LinearMap.range f) L := by
  intro E I _ _ p f L identity
  let D := p ⁻¹' L
  let r := read (ZMod 2) (fun i : D ↦ p i)
  let U := (LinearMap.range f).map (Device.keep L)
  have pivot (x : Bits I) (i : D) : r (Device.keep L (f x)) i = x i :=
    (Set.indicator_of_mem (show p i ∈ L from i.property) (f x)).trans (identity x i)
  have full : U.map r = ⊤ := by
    apply top_unique
    intro y _
    let x := Function.extend (Subtype.val : D → I) y 0
    exact ⟨_,⟨_,⟨x,rfl⟩,rfl⟩,funext fun i ↦
      (pivot x i).trans (Subtype.val_injective.extend_apply y 0 i)⟩
  have sub : LinearMap.range (cross p f L) ≤ U ⊓ LinearMap.ker r := by
    rintro _ ⟨x,rfl⟩
    refine ⟨⟨_,⟨mask Dᶜ x,rfl⟩,rfl⟩,LinearMap.mem_ker.mpr ?_⟩
    funext i
    exact (pivot (mask Dᶜ x) i).trans
      (Set.indicator_of_notMem (show i.val ∉ Dᶜ from fun h ↦ h i.property) x)
  have rank := finrank_map_add_finrank_inf_ker U r
  rw [full,finrank_top,finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at rank
  rw [rk,← Device.finrank_keep,add_comm]
  exact (Nat.add_le_add_left (Submodule.finrank_mono sub) _).trans_eq rank

end GroupOptimization.DeltaModularIP.Shared.PortCut

/-! # Cost and support of erasing the two cross rectangles -/

namespace GroupOptimization.DeltaModularIP.Shared.PortCut

open Module Relations TableEdit
open scoped Classical

variable {E I : Type} {p : I → E} {f : Chart I E}

theorem eraseCost :
    open Finset Matrix Binary Function Cap Saturation in
    open TableCut PotentialTable TableRegion Mark Replication in
    ∀ {E I : Type} [Fintype E] [Fintype I] (p : I → E) (f : Chart I E) (L R : Set E) (m : ℕ),
      Identity p f → Set.range p ⊆ L ∪ R →
      rk (LinearMap.range f) L + rk (LinearMap.range f) R ≤ finrank (ZMod 2) (LinearMap.range f) + m →
        loss f (rectified p f L R) ≤ m := by
  intro E I _ _ p f L R m id cover budget
  have pivot : (p ⁻¹' L) ∪ (p ⁻¹' R) = Set.univ :=
    Set.eq_univ_of_forall fun i ↦ cover (Set.mem_range_self i)
  have size := Set.ncard_union_le (p ⁻¹' L) (p ⁻¹' R)
  rw [pivot,Set.ncard_univ,Nat.card_eq_fintype_card] at size
  have dim := LinearMap.finrank_range_le f
  rw [finrank_pi] at dim
  have left := crossRank p f L id
  have right := crossRank p f R id
  rw [loss,rectified,sub_sub_cancel]
  have sub : LinearMap.range (cross p f L + cross p f R) ≤
      LinearMap.range (cross p f L) ⊔ LinearMap.range (cross p f R) := by
    rintro _ ⟨x,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,rfl⟩
  apply (Submodule.finrank_mono sub).trans
  have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (cross p f L))
    (LinearMap.range (cross p f R))
  omega

private theorem pivot_zero (id : Identity p f) (L : Set E) (x : Bits I) (i : I) :
    cross p f L x (p i) = 0 := by
  change L.indicator (f ((p ⁻¹' L)ᶜ.indicator x)) (p i) = 0
  by_cases h : p i ∈ L
  · rw [Set.indicator_of_mem h,id,Set.indicator_of_notMem (by simpa using h)]
  exact Set.indicator_of_notMem h _

private theorem cross_apply (p : I → E) (f : Chart I E) (L : Set E) (i : I) (e : E) :
    entry (cross p f L) i e = if e ∈ L ∧ p i ∉ L then entry f i e else 0 := by
  have single : (mask (p ⁻¹' L)ᶜ) (Pi.single i 1) =
      if p i ∈ L then 0 else Pi.single i 1 := by
    funext j
    by_cases eq : j = i
    · subst j
      by_cases h : p i ∈ L <;> simp [mask,h]
    by_cases h : p i ∈ L <;> by_cases h' : p j ∈ L <;>
      simp [mask,h,h',Pi.single_eq_of_ne eq]
  simp only [entry,cross,LinearMap.comp_apply,single]
  by_cases a : e ∈ L <;> by_cases b : p i ∈ L <;> simp [mask,a,b]

theorem eraseEntries :
    open Finset Matrix Binary Function Cap Saturation in
    open TableCut PotentialTable TableRegion Mark Replication in
    ∀ {E I : Type} (p : I → E) (f : Chart I E) (L R : Set E), Identity p f → Disjoint L R →
      Identity p (rectified p f L R) ∧
      ∀ i e, entry (rectified p f L R) i e ≠ 0 →
        entry f i e ≠ 0 ∧ (e ∈ L → p i ∈ L) ∧ (e ∈ R → p i ∈ R) := by
  intro E I p f L R id dis
  constructor
  · intro x i
    simp only [rectified,LinearMap.sub_apply,LinearMap.add_apply,Pi.sub_apply,Pi.add_apply,
      pivot_zero id,id x i,add_zero,sub_zero]
  intro i e hit
  change entry f i e - (entry (cross p f L) i e + entry (cross p f R) i e) ≠ 0 at hit
  rw [cross_apply,cross_apply] at hit
  by_cases l : e ∈ L
  · have r := Set.disjoint_left.mp dis l
    by_cases a : p i ∈ L <;> simp [l,r,a] at hit ⊢
    exact hit
  by_cases r : e ∈ R
  · by_cases a : p i ∈ R <;> simp [l,r,a] at hit ⊢
    exact hit
  simpa [l,r] using hit

end GroupOptimization.DeltaModularIP.Shared.PortCut

/-! # Refining the physical tags while preserving old contacts -/

namespace GroupOptimization.DeltaModularIP.Shared.PortCut

open Finset Relations TableEdit TableRegion PotentialTable
open scoped Classical

variable {F V I H : Type} {p : I → F} {f : Chart I (F ⊕ V)} {q : F → H}

/-- Keeping a pivot's tag preserves all pivot entries of that row, hence
its entire physical part. -/
private theorem physical_tag (ident : Identity (Sum.inl ∘ p) f)
    (parts : Supports (LinearMap.range f) q) (i : I) (e : F)
    (hit : entry f i (.inl e) ≠ 0) : q (p i) = q e := by
  obtain ⟨_,⟨y,rfl⟩,eq⟩ := parts (q (p i)) (entry f i) (LinearMap.mem_range_self f _)
  have same : y = Pi.single i 1 := by
    funext j
    rw [← ident y j]
    refine (congrFun eq (p j)).trans ?_
    by_cases mem : p j ∈ q ⁻¹' {q (p i)}
    · rw [Set.indicator_of_mem mem]
      exact ident _ j
    have ne : j ≠ i := by rintro rfl; exact mem rfl
    rw [Set.indicator_of_notMem mem,Pi.single_eq_of_ne ne]
  subst y
  by_contra ne
  exact hit ((congrFun eq e).trans (Set.indicator_of_notMem
    (show e ∉ q ⁻¹' {q (p i)} from Ne.symm ne) _))

private theorem pivot_contact [Fintype I] {h : H} {v : V}
    (ident : Identity (Sum.inl ∘ p) f) (hit : meets (LinearMap.range f) q h v) :
    ∃ i, q (p i) = h ∧ entry f i (.inr v) ≠ 0 := by
  obtain ⟨_,⟨x,rfl⟩,off,live⟩ := hit
  have units : (∑ i, x i • (Pi.single i 1 : Bits I)) = x := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  by_contra! miss
  apply live
  rw [← units,map_sum,Finset.sum_apply]
  refine sum_eq_zero fun i _ ↦ ?_
  rw [map_smul,Pi.smul_apply]
  by_cases eq : q (p i) = h
  · exact (congrArg (x i • ·) (miss i eq)).trans (smul_zero _)
  have zero : x i = 0 := (ident x i).symm.trans (off _ eq)
  rw [zero,zero_smul]

theorem refineCut :
    open Matrix Module Binary Function Cap Saturation in
    open TableCut Mark Replication in
    ∀ {F V W H I : Type} [Fintype F] [Fintype V] [Fintype I]
      (own : V → W) (X : Set W) (Y : Set V) (k : ℕ) (o : V)
      (q : F → H) (p : I → F) (f : Chart I (F ⊕ V)) B L R,
      Identity (Sum.inl ∘ p) f → Supports (LinearMap.range f) q →
      Isolates (LinearMap.range f) own X Y k B L R →
        ∃ (g : Chart I (F ⊕ V)) (t : F → H × Bool),
          Identity (Sum.inl ∘ p) g ∧ EvenMarks (LinearMap.range g) ∧ loss f g ≤ k + 1 ∧
          Keeps (LinearMap.range f) (LinearMap.range g) q t o ∧
          Separates (LinearMap.range g) t own (X \ B) Y o := by
  intro F V W H I _ _ _ own X Y k o q p f B L R ident parts cut
  obtain ⟨_,_,dis,cover,left,right,budget⟩ := cut
  let d := rectified (Sum.inl ∘ p) f L R
  let t : F → H × Bool := fun e ↦ (q e,decide (Sum.inl e ∈ L))
  have cost : loss f d ≤ k :=
    eraseCost _ _ L R k ident (by rintro _ ⟨i,rfl⟩; exact cover ⟨p i,rfl⟩) budget
  obtain ⟨idD,entries⟩ := eraseEntries _ _ L R ident dis
  obtain ⟨g,idG,even,one,away⟩ := parityFix o p d idD
  have agree (i e) (ne : e ≠ Sum.inr o) (live : entry g i e ≠ 0) :=
    entries i e (fun zero ↦ live ((away _ e ne).trans zero))
  have physTag (i e) (live : entry g i (.inl e) ≠ 0) : t (p i) = t e := by
    obtain ⟨old,inL,inR⟩ := agree i _ Sum.inl_ne_inr live
    refine Prod.ext (physical_tag ident parts i e old) ?_
    change decide (Sum.inl (p i) ∈ L) = decide (Sum.inl e ∈ L)
    rcases cover (show Sum.inl e ∈ physical F V from ⟨e,rfl⟩) with l | r
    · exact (decide_eq_true (inL l)).trans (decide_eq_true l).symm
    exact (decide_eq_false (Set.disjoint_right.mp dis (inR r))).trans
      (decide_eq_false (Set.disjoint_right.mp dis r)).symm
  have supports : Supports (LinearMap.range g) t :=
    (toParts own ∅ ∅ (fun _ _ ↦ True) ∅ p g t idG
      ⟨physTag,fun _ _ _ _ _ _ _ _ _ _ _ ↦ trivial⟩).1
  refine ⟨g,t,idG,even,(loss_triangle f d g).trans (Nat.add_le_add cost one),
    ⟨supports,fun _ ↦ rfl,?_⟩,?_⟩
  · intro j v ne touch
    obtain ⟨i,rfl,live⟩ := pivot_contact idG touch
    have old := (agree i _ (fun eq ↦ ne (Sum.inr.inj eq)) live).1
    refine ⟨entry f i,LinearMap.mem_range_self f _,?_,old⟩
    intro e diff
    exact by_contra fun nz ↦ diff (physical_tag ident parts i e nz).symm
  intro j v ne touch
  obtain ⟨i,rfl,live⟩ := pivot_contact idG touch
  obtain ⟨_,inL,inR⟩ := agree i _ (fun eq ↦ ne (Sum.inr.inj eq)) live
  exact ⟨fun hv ↦ decide_eq_true (inL (left ⟨v,hv,rfl⟩)),fun hv ↦
    decide_eq_false (Set.disjoint_right.mp dis (inR (right ⟨v,hv,rfl⟩)))⟩

end GroupOptimization.DeltaModularIP.Shared.PortCut

/-! # From common pins to lower bounds and unions of demand lists -/

namespace GroupOptimization.DeltaModularIP.Shared.PortCut

open Binary Relations Mark TableCut PotentialTable

theorem lowerTest :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open TableEdit TableRegion Replication in
    ∀ {F V W : Type} [Fintype F] [Fintype V] (T : Relations.Rel F V)
      (own : V → W) (X : Set W) (Y : Set V) (k : ℕ),
      Spans T (physical F V) →
      (RankTest T own X Y k ↔
        ∀ A C m, Allowed F own X Y A C → Lower T (physical F V) A C m → m ≤ k) := by
  intro F V W _ _ T own X Y k full
  constructor
  · intro test A C m allowed lower
    have spans (S : Set (F ⊕ V)) : Spans T (physical F V ∪ S) :=
      le_antisymm (finrank_project_le T _) (full.ge.trans (Linking.mono T Set.subset_union_left))
    obtain ⟨n,opt⟩ := exactOrder T _ A C (spans A) (spans C)
    obtain ⟨H,pins⟩ := expose T _ A C n (spans A) (spans C) opt
    obtain ⟨A',ha,C',hc,sa,sc,shows⟩ := witnesses T _ _ _ H n pins
    have small := test A' C' H n
      ⟨⟨ha.trans allowed.1.1,fun u v hu hv ↦ allowed.1.2 u v (ha hu) (ha hv)⟩,
        hc.trans allowed.2⟩ sa sc shows
    obtain ⟨D,sub,eq⟩ := opt.2
    have le := lower D sub
    rw [eq] at le
    omega
  intro bound A C H m allowed _ _ pins
  exact bound A C m allowed (converse T _ _ _ H m pins)

/-- Restricting the right list loses at most one unit of cost per deleted demand. -/
private theorem reduce {E : Type} [Fintype E] {U : Space E} {P A C : Set E}
    (lower : Lower U P A C C.ncard) (S : Set E) :
    Lower U P A (C ∩ S) (C ∩ S).ncard := by
  intro D sub
  have cover : C ∪ (P \ D) ⊆ (C ∩ S ∪ (P \ D)) ∪ (C \ S) := by
    rintro v (hv | hv)
    · by_cases hit : v ∈ S
      · exact .inl (.inl ⟨hv,hit⟩)
      exact .inr ⟨hv,hit⟩
    exact .inl (.inr hv)
  have rank := (Linking.mono U cover).trans
    ((Grid.Capacity.subadd U _ _).trans (Nat.add_le_add_left (Grid.Capacity.card U _) _))
  have bound := lower D sub
  have size := Set.ncard_inter_add_ncard_sdiff_eq_ncard C S
  unfold cost at bound ⊢
  omega

private theorem union_bound {E J : Type} [Finite E] [Fintype J] {k : ℕ}
    (S : J → Set E) (small : ∀ j, (S j).ncard ≤ k) (T : Set J) :
    (⋃ j ∈ T, S j).ncard ≤ T.ncard * k := by
  induction T, Set.toFinite T using Set.Finite.induction_on with
  | empty => simp
  | @insert j T hj _ ih =>
    rw [Set.biUnion_insert,Set.ncard_insert_of_notMem hj,Nat.succ_mul,add_comm (T.ncard * k)]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (small j) ih)

theorem unionTest :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open TableEdit TableRegion Replication in
    ∀ {F V W J : Type} [Fintype F] [Fintype V] [Fintype J] (T : Relations.Rel F V)
      (own : V → W) (X : Set W) (Y : J → Set V) (k : ℕ),
      Spans T (physical F V) → (∀ j, RankTest T own X (Y j) k) →
        RankTest T own X (⋃ j, Y j) (Fintype.card J * k) := by
  intro F V W J _ _ _ T own X Y k full tests A C H m allowed _ card pins
  rw [← card] at pins ⊢
  have lower := converse T _ A C H _ pins
  let S (j : J) : Set (F ⊕ V) := C ∩ Sum.inr '' Y j
  have small (j : J) : (S j).ncard ≤ k :=
    (lowerTest T own X (Y j) k full).mp (tests j) A (S j) _
      ⟨allowed.1,Set.inter_subset_right⟩ (reduce lower _)
  have cover : C ⊆ ⋃ j ∈ Set.univ, S j := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := allowed.2 hv
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_biUnion (Set.mem_univ j) ⟨hv,Set.mem_image_of_mem _ hj⟩
  have bound := (Set.ncard_le_ncard cover).trans (union_bound S small Set.univ)
  rwa [Set.ncard_univ,Nat.card_eq_fintype_card] at bound

end GroupOptimization.DeltaModularIP.Shared.PortCut

/-! # Combining the path tests for marks owned by a bounded set of sites -/

namespace GroupOptimization.DeltaModularIP.Shared.PortCut

open Tracks Wall
open scoped Classical

/-- For each possible initial site there is at most one outgoing link along
each of the two axes. -/
private theorem outgoing {r : ℕ} (B : Set (Site r)) :
    Fintype.card ↥(lo r ⁻¹' B) ≤ Fintype.card B * 2 := by
  let axis (e : Link r) : Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true) e.val
  have uniq (e d : Link r) (same : lo r e = lo r d) (dir : axis e = axis d) : e = d := by
    rcases e with ⟨(⟨i,j⟩|⟨i,j⟩),he⟩ <;> rcases d with ⟨(⟨k,l⟩|⟨k,l⟩),hd⟩ <;>
      simp [axis] at dir <;> simp [lo,Interior.left] at same ⊢ <;> exact same
  let code : ↥(lo r ⁻¹' B) → B × Bool := fun e ↦ (⟨lo r e,e.property⟩,axis e)
  have inj : Function.Injective code := by
    intro e d eq
    exact Subtype.ext (uniq _ _ (congrArg Subtype.val (congrArg Prod.fst eq))
      (congrArg Prod.snd eq))
  simpa using Fintype.card_le_of_injective code inj

theorem joinPaths :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations TableEdit TableCut PotentialTable TableRegion Replication in
    open BoxGrid Subdivision Perimeter in
    ∀ {F : Type} [Fintype F] (r k h : ℕ) (D : Link r → ℕ)
      (T : Relations.Rel F (Mark D)) (B X : Set (Site r)),
      Spans T (physical F (Mark D)) → B.ncard ≤ k →
      (∀ e : Link r, lo r e ∈ B → RankTest T (owner D) X (internalMarks D e) h) →
        RankTest T (owner D) X (owner D ⁻¹' B) (joint k h) := by
  intro F _ r k h D T B X full size test
  let J := ↥B ⊕ ↥(lo r ⁻¹' B)
  let sets : J → Set (Mark D) := Sum.elim
    (fun P ↦ {Sum.inl P.val}) (fun e ↦ internalMarks D e.val)
  have bound : Fintype.card J ≤ k * 3 := by
    have le := outgoing B
    unfold J
    rw [Fintype.card_sum]
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at size
    omega
  have each (j : J) : RankTest T (owner D) X (sets j) (h+1) := by
    intro A C H m ok ca cc pins
    rcases j with P | e
    · have le := Set.ncard_le_ncard ok.2
      simp only [sets,Sum.elim_inl,Set.image_singleton,Set.ncard_singleton,cc] at le
      omega
    exact Nat.le_succ_of_le (test e e.property A C H m ok ca cc pins)
  have cover : owner D ⁻¹' B ⊆ ⋃ j, sets j := by
    rintro (P|⟨e,i⟩) hit
    · exact Set.mem_iUnion.mpr ⟨.inl ⟨P,hit⟩,rfl⟩
    exact Set.mem_iUnion.mpr ⟨.inr ⟨e,hit⟩,i,rfl⟩
  intro A C H m ok ca cc pins
  have le := unionTest T (owner D) X sets (h+1) full each A C H m
    ⟨ok.1,ok.2.trans (Set.image_mono cover)⟩ ca cc pins
  exact le.trans (Nat.mul_le_mul_right _ bound)

theorem groupTest :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations TableEdit TableCut PotentialTable TableRegion Replication in
    open BoxGrid Subdivision Perimeter in
    ∀ {F : Type} [Fintype F] (r k h x y n : ℕ) (D : Link r → ℕ)
      (T : Relations.Rel F (Mark D)) (B : Set (Site r)),
      Spans T (physical F (Mark D)) → B.ncard ≤ k → 1 ≤ n →
      room r x y (4*n) → square r x y (4*n) ⊆ window r →
      (∀ P ∈ B, ∀ Q ∈ square r x y (4*n), ¬ far 1 P Q) → PathTest D T h →
        RankTest T (owner D) (square r (x+n) (y+n) (2*n)) (owner D ⁻¹' B) (joint k h) := by
  intro F _ r k h x y n D T B full size pos space sub sep test
  refine joinPaths r k h D T B _ full size (fun e he ↦ test x y n pos space sub e ?_ ?_)
  · intro inside
    apply sep _ he _ inside
    unfold far within close
    omega
  intro inside
  apply sep _ he _ inside
  have step := (wallSteps r _ _).mp ⟨e,rfl,rfl⟩
  unfold far within close
  omega

end GroupOptimization.DeltaModularIP.Shared.PortCut

/-! # Selecting a cut from a rank test on representative marks -/

namespace GroupOptimization.DeltaModularIP.Shared.PortCut

open Binary Mark Relations TableCut PotentialTable

variable {F V W : Type} {own : V → W} {X B : Set W} {Y : Set V}
    {S C L R D : Set (F ⊕ V)}

private theorem addSample [Fintype F] [Fintype V] (old : Sample F own X S)
    (used : ∀ v, Sum.inr v ∈ S → own v ∈ B)
    (fresh : L ⊆ Sum.inr '' (own ⁻¹' (X \ B))) (one : L.ncard ≤ 1) :
    Sample F own X (S ∪ L) := by
  have new (v : V) (hv : Sum.inr v ∈ L) : own v ∈ X \ B := by
    obtain ⟨w,hw,eq⟩ := fresh hv
    exact Sum.inr.inj eq ▸ hw
  refine ⟨Set.union_subset old.1 (fresh.trans (Set.image_mono (fun _ h ↦ h.1))),?_⟩
  rintro u v (hu|hu) (hv|hv) eq
  · exact old.2 u v hu hv eq
  · exact ((new v hv).2 (eq ▸ used u hu)).elim
  · exact ((new u hu).2 (eq.symm ▸ used v hv)).elim
  exact Sum.inr.inj (Set.ncard_le_one_iff_subsingleton.mp one hu hv)

private theorem separate (dis : Disjoint (own ⁻¹' X) Y)
    (left : L ⊆ Sum.inr '' (own ⁻¹' X)) (right : R ⊆ Sum.inr '' Y)
    (sub : D ⊆ physical F V) :
    Disjoint (L ∪ D) (R ∪ (physical F V \ D)) := by
  apply Set.disjoint_left.mpr
  rintro x (l|l) (r|r)
  · obtain ⟨u,hu,rfl⟩ := left l
    obtain ⟨v,hv,eq⟩ := right r
    exact Set.disjoint_left.mp dis hu (Sum.inr.inj eq ▸ hv)
  · obtain ⟨v,_,rfl⟩ := left l
    obtain ⟨_,eq⟩ := r.1
    cases eq
  · obtain ⟨v,_,rfl⟩ := right r
    obtain ⟨_,eq⟩ := sub l
    cases eq
  exact r.2 l

theorem findCut :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open TableEdit TableRegion Replication in
    ∀ {F V W : Type} [Fintype F] [Fintype V] (T : Relations.Rel F V)
      (own : V → W) (X : Set W) (Y : Set V) (k : ℕ),
      Spans T (physical F V) → Disjoint (own ⁻¹' X) Y → RankTest T own X Y k →
        ∃ B L R, Isolates T own X Y k B L R := by
  intro F V W _ _ T own X Y k spans dis test
  let P := physical F V
  let allow := Allowed F own X Y
  have empty : allow ∅ ∅ := by simp [allow,Allowed,Sample]
  have closed : ∀ A C, allow A C → ∀ S ⊆ A, ∀ R ⊆ C, allow S R := by
    intro A C old S sa R rc
    exact ⟨⟨sa.trans old.1.1, fun u v hu hv ↦ old.1.2 u v (sa hu) (sa hv)⟩,
      rc.trans old.2⟩
  obtain ⟨S,C,m,record⟩ := best T P allow spans empty closed
  have more (A : Set (F ⊕ V)) : Spans T (P ∪ A) :=
    le_antisymm (finrank_project_le T _) (spans.ge.trans (Linking.mono T Set.subset_union_left))
  obtain ⟨H,showing⟩ := expose T P S C m (more S) (more C) record.2.2.2.1
  have bound := test S C H m record.1 record.2.1 record.2.2.1 showing
  let B := own '' (Sum.inr ⁻¹' S)
  have sub : B ⊆ X := by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨w,hw,eq⟩ := record.1.1.1 hv
    exact Sum.inr.inj eq ▸ hw
  have few : B.ncard ≤ k := by
    have card : (Sum.inr ⁻¹' S).ncard ≤ S.ncard := by
      rw [← Set.ncard_image_of_injective _ (Sum.inr_injective (α := F))]
      exact Set.ncard_le_ncard (Set.image_preimage_subset _ _)
    exact le_trans Set.ncard_image_le (card.trans (record.2.1.trans_le bound))
  let L := (Sum.inr '' (own ⁻¹' (X \ B)) : Set (F ⊕ V))
  let R := (Sum.inr '' Y : Set (F ⊕ V))
  have accept : Accept T P S C m L R := by
    apply fullAssignment T P S C L R allow m spans record
    intro l hl one r hr _
    exact ⟨addSample (B := B) record.1.1 (fun v hv ↦ ⟨v,hv,rfl⟩) hl one,
      Set.union_subset record.1.2 hr⟩
  obtain ⟨D,dsub,costEq⟩ := accept
  have left : S ∪ L ⊆ Sum.inr '' (own ⁻¹' X) :=
    Set.union_subset record.1.1.1 (Set.image_mono (fun _ h ↦ h.1))
  have right : C ∪ R ⊆ Sum.inr '' Y := Set.union_subset record.1.2 Set.Subset.rfl
  refine ⟨B,(S ∪ L) ∪ D,(C ∪ R) ∪ (P \ D),sub,few,separate dis left right dsub,?_,
    fun _ h ↦ .inl (.inr h),fun _ h ↦ .inl (.inr h),costEq.trans_le (Nat.add_le_add_left bound _)⟩
  intro e he
  by_cases hd : e ∈ D
  · exact .inl (.inr hd)
  exact .inr (.inr ⟨he,hd⟩)

end GroupOptimization.DeltaModularIP.Shared.PortCut

/-! # A single cut for all the exceptional coordinates -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortCut

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations TableEdit TableCut PotentialTable TableRegion Mark Replication

variable {E F V I J W H : Type} {T : Relations.Rel F V} {k m n b : ℕ}
    {P S L R D : Set E} {p : I → E} {f g : Chart I E}
    {own : V → W} {X B : Set W} {Y : Set V} {A C : Set (F ⊕ V)}

theorem spans [Fintype F] [Fintype V] (faith : Faithful T) : Spans T (physical F V) := by
  obtain ⟨I,inst,p,f,_,id,rfl⟩ := pivots T faith
  exact TableCluster.pivotSpan _ _ _ id (by rintro _ ⟨i,rfl⟩; exact ⟨p i,rfl⟩)

theorem remove :
    ∀ {F V W H : Type} [Fintype F] [Fintype V] (T : Relations.Rel F V)
      (q : F → H) (own : V → W) (X : Set W) (Y : Set V) (k : ℕ) (o : V),
        Faithful T → Supports T q → Disjoint (own ⁻¹' X) Y → RankTest T own X Y k →
        ∃ (T' : Relations.Rel F V) (t : F → H × Bool) (B : Set W),
          Faithful T' ∧ EvenMarks T' ∧ distance T T' ≤ k + 1 ∧ B ⊆ X ∧ B.ncard ≤ k ∧
          Keeps T T' q t o ∧ Separates T' t own (X \ B) Y o := by
  intro F V W H _ _ T q own X Y k o faith support sep test
  obtain ⟨B,L,R,good⟩ := findCut T own X Y k (spans faith) sep test
  obtain ⟨I,inst,p,f,_,id,rfl⟩ := pivots T faith
  obtain ⟨g,t,id',ev,cost,keeps,split⟩ := refineCut own X Y k o q p f B L R id support good
  exact ⟨_,t,B,full p g id',ev,(spaceCost f g).trans cost,good.1,good.2.1,keeps,split⟩

end GroupOptimization.DeltaModularIP.Shared.PortCut

end

/-! # A large square with only a single remote vertex -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortCut

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations TableEdit TableCut PotentialTable TableRegion Replication
open BoxGrid Subdivision Tracks Wall Perimeter

variable {F H : Type} {r x y n s k h b : ℕ} {P Q : Site r} {D : Link r → ℕ}
    {T T' : Relations.Rel F (Mark D)} {q : F → H} {t : F → H × Bool}
    {B C X Y : Set (Site r)} {o : Site r}

theorem second :
    ∀ {F H : Type} [Fintype F] (r k b h : ℕ) (D : Link r → ℕ)
      (U : Relations.Rel F (Steps D)) (T : Relations.Rel F (Mark D))
      (q : F → H) (B : Set (Site r)),
      10 ≤ r → scale k (joint k h) ≤ r →
      Faithful T → B.ncard ≤ k → distance U (wallSpace D T) ≤ b →
      LocalParts D T q B k → PathTest D T h →
        ∃ (T' : Relations.Rel F (Mark D)) (t : F → H × Bool) (o : Site r) (x y n : ℕ),
          r ≤ scale k (joint k h) * n ∧ distance U (wallSpace D T') ≤ b + (joint k h + 1) ∧
          (insert o B).ncard ≤ k + 1 ∧ Good D T' t (insert o B) o k x y n := by
  intro F H _ r k b h D U T q B tall big faith few cost loc test
  obtain ⟨o,c,r₁,away⟩ := corner r tall
  obtain ⟨x,y,n,pos,space,inside,clear,again⟩ := twoSquares r k (joint k h) big B few
  have group := groupTest r k h x y n D T B (spans faith) few pos space inside clear test
  let X := square r (x+n) (y+n) (2*n)
  have inner : X ⊆ square r x y (4*n) := by
    intro P hp
    simp only [X,square,Set.mem_ofPred_eq] at hp ⊢
    omega
  have apart : Disjoint X B := by
    refine Set.disjoint_left.mpr fun P hp bp ↦ clear P bp P (inner hp) ?_
    unfold far within close
    omega
  obtain ⟨T',t,C,faith',ev,change,_,small,keep,sep⟩ :=
    PortCut.remove T q (owner D) X (owner D ⁻¹' B) (joint k h) (.inl o) faith loc.1
      (Set.disjoint_left.mpr fun _ ha hb ↦ Set.disjoint_left.mp apart ha hb) group
  obtain ⟨a,d,s,hs,size,fits,subset,disj⟩ := again C small
  have sub : square r a d s ⊆ X \ C :=
    fun _ hu ↦ ⟨subset hu,Set.disjoint_left.mp disj hu⟩
  have win := subset.trans (inner.trans inside)
  have exc := apart.mono_left subset
  have pair := preserve r k D T T' q t B (square r a d s) o loc ⟨c,r₁,away⟩ win exc keep
    (fun j v ne act ↦ ⟨fun hv ↦ (sep j v ne act).1 (sub hv),(sep j v ne act).2⟩)
  refine ⟨T',t,o,a,d,s,size,?_,?_,faith',ev,pair.1,⟨c,r₁,away⟩,hs,fits,win,?_,pair.2⟩
  · have bound : distance (wallSpace D T) (wallSpace D T') ≤ joint k h + 1 :=
      (stability _ _ T T').trans change
    exact (distance_triangle _ _ _).trans (Nat.add_le_add cost bound)
  · exact (Set.ncard_insert_le o B).trans (Nat.add_le_add_right few 1)
  refine Set.disjoint_left.mpr fun P hp hb ↦ ?_
  rcases Set.mem_insert_iff.mp hb with rfl | bp
  · exact away (win hp)
  exact Set.disjoint_left.mp exc hp bp

end GroupOptimization.DeltaModularIP.Shared.PortCut

end

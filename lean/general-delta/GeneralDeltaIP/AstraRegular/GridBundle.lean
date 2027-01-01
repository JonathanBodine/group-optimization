import GeneralDeltaIP.AstraRegular.GridBlocks
import GeneralDeltaIP.TangleClosure.Cut

/-! # Bundles and restrictions to whole strands -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked)

variable {𝕜 : Type} [Field 𝕜]

section

variable {E : Type} {U : Space 𝕜 E} {A B S C D : Set E} {P Q : Set (Set E)}

theorem Pieces.subset (p : Pieces P) (sub : Q ⊆ P) : Pieces Q :=
  ⟨fun C c ↦ p.nonempty C (sub c),fun C c D d ↦ p.apart C (sub c) D (sub d)⟩

theorem Pieces.rest (p : Pieces P) (c : C ∈ P) : Disjoint C (⋃₀ (P \ {C})) := by
  refine Set.disjoint_left.mpr ?_
  rintro x xc ⟨D,⟨d,ne⟩,xd⟩
  exact Set.disjoint_left.mp (p.apart D d C c ne) xd xc

theorem Pieces.without (p : Pieces P) (c : C ∈ P) :
    ⋃₀ (P \ {C}) = (⋃₀ P) \ C := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    exact ⟨Set.sUnion_mono Set.sdiff_subset hx,fun hc ↦ Set.disjoint_left.mp (p.rest c) hc hx⟩
  · rintro x ⟨⟨D,d,xd⟩,out⟩
    exact ⟨D,⟨d,fun eq ↦ out ((show D = C from eq) ▸ xd)⟩,xd⟩

variable [Fintype E]

theorem Bundle.subset (h : Bundle U P) (sub : Q ⊆ P) : Bundle U Q :=
  ⟨h.toPieces.subset sub,fun _ a d _ c ↦ h.whole _ (a.trans (Set.sUnion_mono sub)) d _ (sub c),
    fun _ c _ d ↦ h.pair _ (sub c) _ (sub d)⟩

theorem Blocks.one (h : Blocks U A P) (c : C ∈ P) : overlap U A C ≤ 1 :=
  (overlap_mono U Set.Subset.rfl (Set.subset_sUnion_of_mem c)).trans h.price

theorem Blocks.zero (h : Blocks U A P) (c : C ∈ P) (z : overlap U A C = 0) :
    Circuit U C := by
  have rank (S : Set E) (s : S ⊆ C) : rk (center U A) S = rk U S := by
    have l := Nat.eq_zero_of_le_zero ((overlap_mono U Set.Subset.rfl s).trans_eq z)
    have r := Outside.pin_rank U A S
    rw [Set.union_comm,(overlap_zero_iff _ _ _).mp l] at r
    omega
  have circ := h.circuit C c
  refine ⟨by rw [← rank C Set.Subset.rfl]; exact circ.dep,fun S s ↦ ?_⟩
  rw [← rank S s.1]
  exact circ.minimal S s

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {A B S C D : Set E} {P : Set (Set E)}

theorem isolate (support : CircuitSupport 𝕜) (s : S ⊆ ⋃₀ P) (d : Dep U S) (sep : Skew U P)
    (c : C ∈ P) : Dep U (S ∩ C) := by
  have sub : S \ C ⊆ ⋃₀ (P \ {C}) := by
    rintro x ⟨xs,xc⟩
    obtain ⟨D,hd,xd⟩ := s xs
    exact ⟨D,⟨hd,fun eq ↦ xc ((show D = C from eq) ▸ xd)⟩,xd⟩
  have dis : Disjoint (S ∩ C) (S \ C) := Set.disjoint_left.mpr fun _ a b ↦ b.2 a.2
  have eq := Nat.eq_zero_of_le_zero
    ((overlap_mono U (Set.inter_subset_right (s := S)) sub).trans_eq (sep C c))
  exact ((support U (S ∩ C)).2.2 _ dis eq (by rwa [Set.inter_union_sdiff])).1

theorem circuit_part (support : CircuitSupport 𝕜) (circ : Circuit U C) (d : Dep U (S ∩ C)) :
    S ∩ C = ∅ ∨ C ⊆ S := by
  rcases (S ∩ C).eq_empty_or_nonempty with eq|ne
  · exact Or.inl eq
  obtain ⟨D,sub,h⟩ := (support U _).2.1 d ne
  right
  refine Set.Subset.trans ?_ (sub.trans Set.inter_subset_left)
  by_contra bad
  have rank := circ.minimal D ⟨sub.trans Set.inter_subset_right,bad⟩
  exact h.dep.ne rank

theorem blockBundle : BlockBundle 𝕜 := by
  intro E _ U A P ε h same
  refine ⟨h.toPieces,?_,?_⟩
  · intro S sub dep C c
    have d := dep.pin A
    have eq : S \ A = S := Set.Subset.antisymm Set.sdiff_subset
      fun _ s ↦ ⟨s,Set.disjoint_left.mp h.outside.symm (sub s)⟩
    rw [eq] at d
    exact circuit_part circuitSupport (h.circuit C c) (isolate circuitSupport sub d h.skew c)
  · intro C c D d ne
    have l := same C c
    have r := same D d
    by_cases z : ε = 0
    · exact (h.zero c (l.trans z)).dependency.add (h.zero d (r.trans z)).dependency (h.apart C c D d ne)
    have := h.one c
    exact (h.pair_pos c d ne (by omega) (by omega)).dependency

end

section

theorem bundleExtraction [Fintype 𝕜] : BundleExtraction 𝕜 := by
  intro n d hn hd
  let m := 2*d - 1
  obtain ⟨r,order⟩ := orderedCircuits (𝕜 := 𝕜) n (1 + (m-1)*m) hn
  refine ⟨r+1,by omega,?_⟩
  intro E _ U exc big
  have pos : 0 < (Set.univ : Set E).ncard := by unfold nullity at big; omega
  obtain ⟨e,_⟩ := (Set.ncard_pos (Set.toFinite _)).mp pos
  obtain ⟨C,h⟩ := order U e exc (by omega)
  obtain ⟨A,P,size,p⟩ := extractBlocks U C e m (by unfold m; omega) h
  obtain ⟨Q,_,count,b,ε,_,same⟩ := levelBlocks U A P d p (by unfold m at size; omega)
  exact ⟨Q,count,blockBundle U A Q ε b same⟩

end

section

variable {E : Type}

/-- Empty strands are discarded after pinning. -/
def shorten (P : Set (Set E)) (J : Set E) := (fun C ↦ C \ J) '' {C ∈ P | ¬ C ⊆ J}

def straddling (P : Set (Set E)) (A : Set E) :=
  {C ∈ P | (C ∩ A).Nonempty ∧ (C \ A).Nonempty}

def PinBundle (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set (Set E)) (J : Set E),
    Bundle U P → J ⊆ ⋃₀ P →
    Bundle (center U J) (shorten P J) ∧ ⋃₀ (shorten P J) = (⋃₀ P) \ J ∧
      (shorten P J).ncard + {C ∈ P | C ⊆ J}.ncard = P.ncard

def DeleteBundle (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set (Set E)) (J : Set E),
    Bundle U P → Disjoint (⋃₀ P) J → (Bundle (free U J) P)

def CrossCount (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set (Set E)) (A : Set E),
    Bundle U P → (straddling P A).ncard ≤ cutOrder U A + 1

end

section

variable {E : Type} {P : Set (Set E)} {J S : Set E} {U : Space 𝕜 E}

theorem Pieces.shorten_inj (h : Pieces P) (J : Set E) :
    Set.InjOn (fun C ↦ C \ J) {C ∈ P | ¬ C ⊆ J} := by
  rintro C ⟨c,live⟩ D ⟨d,_⟩ same
  by_contra ne
  obtain ⟨x,xc,xj⟩ := Set.not_subset.mp live
  have xd : x ∈ D \ J := (show C \ J = D \ J from same).subset ⟨xc,xj⟩
  exact Set.disjoint_left.mp (h.apart C c D d ne) xc xd.1

theorem Pieces.shortened (h : Pieces P) (J : Set E) : Pieces (shorten P J) := by
  constructor
  · rintro _ ⟨C,⟨_,live⟩,rfl⟩
    obtain ⟨x,xc,xj⟩ := Set.not_subset.mp live
    exact ⟨x,xc,xj⟩
  rintro _ ⟨C,⟨c,_⟩,rfl⟩ _ ⟨D,⟨d,_⟩,rfl⟩ ne
  exact (h.apart C c D d (fun eq ↦ ne (congrArg (fun X ↦ X \ J) eq))).mono
    Set.sdiff_subset Set.sdiff_subset

theorem sUnion_shorten (P : Set (Set E)) (J : Set E) :
    ⋃₀ (shorten P J) = (⋃₀ P) \ J := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨_,⟨C,⟨c,_⟩,rfl⟩,xc,xj⟩
    exact ⟨⟨C,c,xc⟩,xj⟩
  rintro x ⟨⟨C,c,xc⟩,xj⟩
  exact ⟨C \ J,⟨C,⟨c,fun sub ↦ xj (sub xc)⟩,rfl⟩,xc,xj⟩

variable [Fintype E]

theorem Pieces.ncard_shorten (h : Pieces P) (J : Set E) :
    (shorten P J).ncard + {C ∈ P | C ⊆ J}.ncard = P.ncard := by
  rw [shorten,(h.shorten_inj J).ncard_image,add_comm]
  exact Set.ncard_inter_add_ncard_sdiff_eq_ncard P {C | C ⊆ J}

theorem pinBundle : PinBundle 𝕜 := by
  intro E _ U P J h sub
  refine ⟨⟨h.toPieces.shortened J,?_,?_⟩,sUnion_shorten P J,h.toPieces.ncard_shorten J⟩
  · rintro S inside dep _ ⟨C,⟨c,_⟩,rfl⟩
    rw [sUnion_shorten] at inside
    have dis := Set.disjoint_left.mpr (show ∀ ⦃x⦄, x ∈ S → x ∉ J from
      fun _ hx ↦ (inside hx).2)
    obtain ⟨D,ds,lift⟩ := dep.unpin dis
    have inc := Set.union_subset (inside.trans Set.sdiff_subset) (ds.trans sub)
    rcases h.whole _ inc lift C c with empty|full
    · left
      exact Set.eq_empty_of_subset_empty ((Set.inter_subset_inter
        Set.subset_union_left Set.sdiff_subset).trans empty.subset)
    right
    rintro x ⟨xc,xj⟩
    exact (full xc).resolve_right (fun xd ↦ xj (ds xd))
  rintro _ ⟨C,⟨c,_⟩,rfl⟩ _ ⟨D,⟨d,_⟩,rfl⟩ ne
  have diff : C ≠ D := fun eq ↦ ne (congrArg (fun X ↦ X \ J) eq)
  have eq : (C ∪ D) \ J = (C \ J) ∪ (D \ J) := by
    ext x
    simp only [Set.mem_sdiff,Set.mem_union]
    tauto
  rw [← eq]
  exact (h.pair C c D d diff).pin J

theorem Dep.free_iff (dis : Disjoint S J) : Dep (free U J) S ↔ Dep U S := by
  rw [Dep,free,dual_dual]
  constructor
  · rintro ⟨x,hx,eq⟩
    exact ⟨x,hx.1,eq⟩
  rintro ⟨x,hx,eq⟩
  refine ⟨x,⟨hx,LinearMap.mem_ker.mpr ?_⟩,eq⟩
  funext i
  change x i = 0
  by_contra nz
  exact Set.disjoint_left.mp dis (eq.subset ⟨Set.mem_univ _,nz⟩) i.property

theorem deleteBundle : DeleteBundle 𝕜 := by
  intro E _ U P J h dis
  refine ⟨h.toPieces,fun S sub dep ↦ h.whole S sub ((Dep.free_iff
    (dis.mono_left sub)).mp dep),?_⟩
  intro C c D d ne
  exact (Dep.free_iff (dis.mono_left (Set.union_subset (Set.subset_sUnion_of_mem c)
    (Set.subset_sUnion_of_mem d)))).mpr (h.pair C c D d ne)

end

section

variable {E : Type}

def LiftCircuit (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (D F : Set E),
    Circuit (center U D) F → Disjoint D F →
    ∃ C : Set E, Circuit U C ∧ F ⊆ C ∧ C ⊆ F ∪ D

def JoinCircuits (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (C F : Set E),
    Circuit U C → Circuit U F → Disjoint C F → overlap U C F = 0 →
    Connects U C F 1 →
    ∃ G : Set E, Circuit U G ∧ (G ∩ C).Nonempty ∧ C.ncard + F.ncard < 2 * G.ncard

def ConnectedPart (U : Space 𝕜 E) (A : Set E) : Prop :=
  cutOrder U A = 0 ∧ ∀ S ⊂ A, S.Nonempty → 0 < cutOrder U S

def Shorter (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (C A : Set E),
    ConnectedPart U A → C ⊆ A → Circuit U C → 2 ≤ C.ncard →
    (∀ D ⊆ A, Circuit U D → D.ncard ≤ C.ncard) →
    ∀ F ⊆ A, Circuit (center U C) F → F.ncard < C.ncard

def Balanced (U : Space 𝕜 E) (W : Set E) (p k : ℕ) : Prop :=
  ∀ S : Set E, p ≤ (W ∩ S).ncard → p ≤ (W \ S).ncard → k ≤ cutOrder U S

def LongCircuit (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (W : Set E) (p a : ℕ),
    1 ≤ p → 3*p ≤ W.ncard → Balanced U W p (a^2 + 1) →
    ∃ C : Set E, Circuit U C ∧ a < C.ncard

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {A B W S : Set E} {p k : ℕ}

omit [Fintype E] in
theorem rank_cut (U : Space 𝕜 E) (A : Set E) :
    overlap U A Aᶜ = cutOrder U A := by
  rw [overlap,Set.union_compl_self,rank_univ]
  rfl

theorem cut_add_nullity (U : Space 𝕜 E) (A : Set E) :
    cutOrder U A + nullity U A = rk (dual U) A := by
  rw [← rank_cut,overlap_add_nullity]

theorem find_circuit (h : rk U S < S.ncard) : ∃ C ⊆ S, Circuit U C := by
  let F := {C | C ⊆ S ∧ rk U C < C.ncard}
  obtain ⟨C,⟨sub,dep⟩,minC⟩ :=
    Set.exists_min_image F Set.ncard F.toFinite ⟨S,Set.Subset.rfl,h⟩
  refine ⟨C,sub,dep,fun D d ↦ le_antisymm (Capacity.card _ _) ?_⟩
  exact le_of_not_gt fun bad ↦ (Set.ncard_lt_ncard d).not_ge (minC D ⟨d.1.trans sub,bad⟩)

theorem ConnectedPart.longest (h : ConnectedPart U A) (big : 2 ≤ A.ncard) :
    ∃ C ⊆ A, Circuit U C ∧ 2 ≤ C.ncard ∧
      ∀ D ⊆ A, Circuit U D → D.ncard ≤ C.ncard := by
  obtain ⟨x,xA⟩ := (Set.ncard_pos A.toFinite).mp (by omega)
  have s := Set.singleton_subset_iff.mpr xA
  have one := Set.ncard_singleton x
  have pos := h.2 {x} ⟨s,fun le ↦ by have := Set.ncard_le_ncard le; omega⟩ ⟨x,rfl⟩
  have le := Linking.mono (dual U) s
  rw [← cut_add_nullity,← cut_add_nullity,h.1] at le
  obtain ⟨D,d,c⟩ := find_circuit (U := U) (S := A) (by unfold nullity at le; omega)
  let F := {C | C ⊆ A ∧ Circuit U C}
  obtain ⟨C,⟨sub,circ⟩,maxC⟩ :=
    Set.exists_max_image F Set.ncard F.toFinite ⟨D,d,c⟩
  refine ⟨C,sub,circ,?_,fun B b i ↦ maxC B ⟨b,i⟩⟩
  by_contra! small
  have cp := h.2 C ⟨sub,fun le ↦ by have := Set.ncard_le_ncard le; omega⟩ circ.nonempty
  have rank : cutOrder U C ≤ rk U C := cutOrder_le_finrank_project _ _
  have := circ.dep
  omega

theorem Balanced.majority (bal : Balanced U W p k) (kp : 0 < k) (many : 3*p ≤ W.ncard)
    (cut : cutOrder U S = 0) (large : p ≤ (W ∩ S).ncard) :
    2*p < (W ∩ S).ncard := by
  have eq := Set.ncard_inter_add_ncard_sdiff_eq_ncard W S
  by_contra! no
  have := bal S large (by omega)
  omega

theorem Balanced.component (bal : Balanced U W p k) (kp : 0 < k) (many : 3*p ≤ W.ncard)
    (cut : cutOrder U A = 0) (large : p ≤ (W ∩ A).ncard) :
    ∃ B ⊆ A, ConnectedPart U B ∧ 2*p < (W ∩ B).ncard := by
  let F := {B | B ⊆ A ∧ cutOrder U B = 0 ∧ p ≤ (W ∩ B).ncard}
  obtain ⟨B,⟨sub,zero,big⟩,least⟩ :=
    Set.exists_min_image F Set.ncard F.toFinite ⟨A,Set.Subset.rfl,cut,large⟩
  have high := bal.majority kp many zero big
  refine ⟨B,sub,⟨zero,?_⟩,high⟩
  intro S ss ne
  by_contra! bad
  have low : (W ∩ S).ncard < p := lt_of_not_ge fun count ↦
    (Set.ncard_lt_ncard ss).not_ge
      (least S ⟨ss.1.trans sub,Nat.eq_zero_of_le_zero bad,count⟩)
  have z : cutOrder U (B \ S) = 0 := by
    have := cutOrder_diff_le U B S
    omega
  have count : p ≤ (W ∩ (B \ S)).ncard := by
    have eq := Set.ncard_inter_add_ncard_sdiff_eq_ncard (W ∩ B) S
    rw [Set.inter_assoc,Set.inter_eq_right.mpr ss.1] at eq
    have : W ∩ (B \ S) = (W ∩ B) \ S := by ext; simp; tauto
    rw [this]
    omega
  have strict : B \ S ⊂ B := by
    obtain ⟨x,xS⟩ := ne
    exact ⟨Set.sdiff_subset,fun le ↦ (le (ss.1 xS)).2 xS⟩
  exact (Set.ncard_lt_ncard strict).not_ge (least _ ⟨strict.1.trans sub,z,count⟩)

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {P : Set (Set E)} {S : Set E}

theorem Bundle.independent (h : Bundle U P) (sub : S ⊆ ⋃₀ P) (miss : ∀ C ∈ P, ¬ C ⊆ S) :
    rk U S = S.ncard := by
  refine le_antisymm (Capacity.card U S) (le_of_not_gt ?_)
  intro dep
  obtain ⟨T,ts,circ⟩ := find_circuit dep
  obtain ⟨i,hi⟩ := circ.nonempty
  obtain ⟨C,c,ic⟩ := sub (ts hi)
  rcases h.whole T (ts.trans sub) circ.dependency C c with empty|full
  · exact empty.subset ⟨hi,ic⟩
  exact miss C c (full.trans ts)

/-- After one strand is present, each additional strand supplies a new
dependency, witnessed by pinning the earlier strands. -/
theorem Bundle.size (h : Bundle U P) : P.ncard ≤ nullity U (⋃₀ P) + 1 := by
  induction P, P.toFinite using Set.Finite.induction_on with
  | empty => simp
  | @insert C P fresh _ ih =>
    rw [Set.ncard_insert_of_notMem fresh,Set.sUnion_insert]
    rcases P.eq_empty_or_nonempty with rfl | ⟨D,d⟩
    · simp
    have rest := ih (h.subset (Set.subset_insert _ _))
    have c : C ∈ insert C P := Set.mem_insert _ _
    have apart : Disjoint C (⋃₀ P) := by
      apply Set.disjoint_left.mpr
      rintro i ic ⟨T,t,it⟩
      exact Set.disjoint_left.mp (h.apart C c T (Set.mem_insert_of_mem _ t)
        (fun eq ↦ fresh (eq ▸ t))) ic it
    have dep := (h.pair C c D (Set.mem_insert_of_mem _ d)
      (fun eq ↦ fresh (eq ▸ d))).pin (⋃₀ P)
    have eq : (C ∪ D) \ (⋃₀ P) = C := by
      refine Set.Subset.antisymm ?_ (fun i hi ↦ ⟨.inl hi,Set.disjoint_left.mp apart hi⟩)
      rintro i ⟨mem,out⟩
      exact mem.resolve_right (fun id ↦ out (Set.subset_sUnion_of_mem d id))
    rw [eq] at dep
    obtain ⟨T,sub,circ⟩ := dep.exists_circuit (h.nonempty C c)
    have pos := nullity_mono (center U (⋃₀ P)) sub
    rw [circ.nullity_eq] at pos
    have rank := Outside.pin_rank U (⋃₀ P) C
    have card := Capacity.card U (⋃₀ P)
    unfold nullity at rest pos ⊢
    rw [Set.ncard_union_eq apart]
    omega

theorem crossCount : CrossCount 𝕜 := by
  intro E _ U P A h
  let Q := straddling P A
  let W := ⋃₀ Q
  have b : Bundle U Q := h.subset fun _ hc ↦ hc.1
  have left : rk U (W ∩ A) = (W ∩ A).ncard := by
    apply b.independent Set.inter_subset_left
    rintro C hc sub
    obtain ⟨i,ic,ia⟩ := hc.2.2
    exact ia (sub ic).2
  have right : rk U (W \ A) = (W \ A).ncard := by
    apply b.independent Set.sdiff_subset
    rintro C hc sub
    obtain ⟨i,ic,ia⟩ := hc.2.1
    exact (sub ic).2 ia
  have rank : overlap U (W ∩ A) (W \ A) = nullity U W := by
    rw [overlap,left,right,Set.inter_union_sdiff,Set.ncard_inter_add_ncard_sdiff_eq_ncard]
    rfl
  refine b.size.trans (Nat.add_le_add_right ?_ 1)
  rw [← rank_cut,← rank]
  exact overlap_mono _ Set.inter_subset_right (fun _ hi ↦ hi.2)

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

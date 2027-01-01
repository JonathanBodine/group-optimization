import GeneralDeltaIP.Paper3.WallTangle
import GeneralDeltaIP.Paper3.WallTurn
import GeneralDeltaIP.WallRegionSupports.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.WallWidth

open Binary Relations Device Function Replication BlockWidth
open scoped Classical

variable {E M C : Type} {U Y : Space E} {V : Space M}
    {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M}


open WallRegion Subdivision Wall Block Tracks

theorem cutCopies [Fintype E] [Fintype M] (U : Space E) (g : M → E) (A : Set E) :
    cutOrder (copies U g) (g ⁻¹' A) ≤ cutOrder U A := by
  have sides (S : Set E) : (Pair.onSet U S).map (read (ZMod 2) g) ≤
      Pair.onSet (copies U g) (g ⁻¹' S) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨mem,sub⟩ := Pair.mem_onSet.mp hx
    exact Pair.mem_onSet.mpr ⟨⟨_,mem,rfl⟩,fun _ hi ↦ sub hi⟩
  refine mapOrder (f := read (ZMod 2) g) _ _ ?_
  rw [Device.Cuts.sides,Device.Cuts.sides,Submodule.map_sup,← Set.preimage_compl]
  exact sup_le_sup (sides _) (sides _)

theorem cutInside [Fintype E] {L : Space E} {A D : Set E} (pol : Polarity U L)
    (sub : A ⊆ D) (apart : WallRegion.Apart U A Dᶜ) (S : Set E) :
    cutOrder (project U A) (Subtype.val ⁻¹' S) ≤
      cutOrder (project L D) (Subtype.val ⁻¹' S) := by
  rcases pol with rfl|rfl
  · have eq : copies (project L D) (Set.inclusion sub) = project L A :=
      copies_comp L Subtype.val (Set.inclusion sub)
    rw [← eq]
    exact cutCopies _ (Set.inclusion sub) (Subtype.val ⁻¹' S)
  have eq : copies (sectionSpace U D) (Set.inclusion sub) = project U A := by
    apply le_antisymm
    · rintro _ ⟨z,hz,rfl⟩
      obtain ⟨x,hx,_,rfl⟩ := mem_sectionSpace.mp hz
      exact mem_project.mpr ⟨x,hx,rfl⟩
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,agree,zero⟩ := apart x hx
    exact mem_copies.mpr ⟨_,mem_sectionSpace.mpr
      ⟨y,hy,funext fun i ↦ zero i i.property,rfl⟩,funext fun i ↦ agree i i.property⟩
  rw [← eq,← cutOrder_dual (project (dual U) D),dual_project,dual_dual]
  exact cutCopies _ (Set.inclusion sub) (Subtype.val ⁻¹' S)

variable {a m n : ℕ} {P : WallRegion.Panel a m n}

theorem linkIn (W : Window P) (i : Steps (P.D ∘ W.l)) :
    ∃ j : Steps P.lengths, P.steps j = W.edges i ∧ P.l j.1 = W.l i.1 := by
  rcases W.keep i with ⟨_,_,h⟩ | ⟨_,⟨k,rfl⟩,h⟩
  · contradiction
  exact ⟨k,Subtype.ext h,congrArg Sigma.fst (Sum.inr.inj h)⟩

theorem smallInside {A : Set P.Labels} (W : Window P) (sub : W.streets ⊆ A)
    {S : Set P.Labels} {k : ℕ} (small : Brick.Small (Brick.strands P.steps) k S) :
    Brick.Small (Brick.strands (fun i : Steps (P.D ∘ W.l) ↦ (⟨W.edges i,sub (Set.mem_range_self _)⟩ : A))) k
      (Subtype.val ⁻¹' S) := by
  choose g eq using fun i : Link W.h ↦
    (show ∃ j : Link (12*n), P.l j = W.l i from by
      obtain ⟨j,_,h⟩ := linkIn W ⟨i,0⟩
      exact ⟨j.1,h⟩)
  have inj : Injective g := by
    intro i j h
    apply W.placed.links
    rw [← eq,← eq,h]
  apply le_trans _ small
  apply Set.ncard_le_ncard_of_injOn g _ inj.injOn
  rintro i ⟨_,⟨j,hj,rfl⟩,mem⟩
  obtain ⟨l,hl,link⟩ := linkIn W j
  refine ⟨W.edges j,⟨l,?_,hl⟩,mem⟩
  change l.1 = g i
  apply P.shift.links
  rw [link,eq,show j.1 = i from hj]

theorem windowWidth [Fintype M] {L : Space P.Labels} {z : P.Labels → P.Labels}
    {s : M → P.Labels} {f : Bits P.Labels →ₗ[ZMod 2] Bits M}
    (W : Window P) (model : Brick.Model P.R L P.lengths P.steps z s f)
    (X : Set P.Labels) (b w : ℕ) (big : 10 ≤ b) (high : Brick.height (b + 3*w + 1) ≤ W.h)
    (incl : P.touches W.tiles ⊆ z ⁻¹' X) :
    w < branchWidth (project (L.map f) (s ⁻¹' X)) := by
  obtain ⟨inj,eq,_,inc,_⟩ := drawn a m n P W
  let A := P.withinSet W.tiles
  let g : Steps (P.D ∘ W.l) → A := fun i ↦ ⟨W.edges i,inc (Set.mem_range_self _)⟩
  have tg := (Brick.wallTangle (project P.R A) W.h (b + 3*w + 1) _ g (by omega) high
    (fun i j h ↦ inj (congrArg Subtype.val h)) ((copies_comp P.R Subtype.val g).trans eq)).1
  let u := z ∘ (Subtype.val : A → P.Labels)
  have tiny (i) : Brick.Small (Brick.strands g) (Brick.allowance (b + 3*w + 1))
      (u ⁻¹' {i}) := by
    have h := smallInside W inc (model.small i).2
    exact le_trans h (by unfold Brick.allowance Brick.limit; gcongr <;> omega)
  have follow : Follows u (within s X) (project P.R A) (project (L.map f) (s ⁻¹' X)) := by
    intro B
    have safe := shield incl
    apply le_trans (cutInside model.polarity safe.1 (primal a m n P A _ safe.2) (z ⁻¹' B))
    change cutOrder (project L (z ⁻¹' X)) (within z X ⁻¹' B) ≤ _
    rw [withinCut,withinCut]
    exact ((QuotientDevice.both L z s f model.shows).1 _ _
      (disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right)).le
  have fr := QuotientDevice.frameOn L z s f model.clean model.shows
  refine wide tg tiny follow (triangles _ _ (withinCells _ _ _ ?_)) (by omega)
  exact fun i ↦ (fr.shape i).mono (Submodule.map_mono (QuotientDevice.le_product L z))

def MarkedDisk : Prop :=
  ∀ a m t (P : WallRegion.Panel a m t) {M : Type} [Fintype M] (L : Space P.Labels)
    (z : P.Labels → P.Labels) (s : M → P.Labels) (f : Bits P.Labels →ₗ[ZMod 2] Bits M)
    (c : Site P.r) (b w d : ℕ),
    Brick.Model P.R L P.lengths P.steps z s f → P.central c → 10 ≤ b →
    base a m b w ≤ d → 81*d ≤ t →
    ∃ X, P.encloses z X (ball c d) (ball c (80*d)) ∧
      X ⊆ Brick.free z P.B ∧ P.sites (z ⁻¹' X) ⊆ ball c (81*d) ∧
      Together (L.map f) (s ⁻¹' X) (s ⁻¹' X) ∧ w < branchWidth (project (L.map f) (s ⁻¹' X))

theorem markedDisk : MarkedDisk := by
  intro a m t P M _ L z s f c b w d model mid bbig size room
  unfold base at size
  have deep := (clearance a m t P c mid).1 c (by simp [far,Tracks.within,close])
  have core := (disk a m t P L c d (z ⁻¹' P.blocks z (ball c (80*d)))
    (show start a m ≤ d by omega) (deep.mono (by omega)) model.polarity
    (fun e he ↦ ⟨e,he,rfl⟩)).1
  obtain ⟨X,inner,outer,joined⟩ := components L z s f model.clean model.shows _ _
    (coherent L z _ _ core)
  obtain ⟨free,bounds⟩ := central a m t P L z s f model c mid (80*d) (by omega) _ Set.Subset.rfl
  have safe := outer.trans free
  refine ⟨X,⟨inner,outer⟩,safe,?_,joined,?_⟩
  · intro v hv
    have near : far (80*d + reach a m) c v := bounds (sites_mono (Set.preimage_mono outer) hv)
    change far (81*d) c v
    unfold far Tracks.within close at near ⊢
    omega
  let k := start a m + Brick.height (b + 3*w + 1)
  have fits : 80*k ≤ d := by unfold k; omega
  have sub : P.touches (ball c (80*k)) ⊆ z ⁻¹' X := by
    rintro e ⟨v,hv,near⟩
    apply inner
    refine ⟨e,⟨v,hv,?_⟩,rfl⟩
    simp only [ball,Set.mem_ofPred_eq,far,Tracks.within,close] at near ⊢
    omega
  obtain ⟨W,high,_,outer',_⟩ := frame a m t P c (8*k) (by unfold k Brick.height; omega)
    (deep.mono (by omega))
  apply windowWidth W model X b w (by omega) (by unfold k at high; omega)
  rintro e ⟨v,hv,atTile⟩
  apply sub
  exact ⟨v,hv,show far (80*k) c v by
    have near := outer' _ atTile
    unfold far Tracks.within close at near ⊢
    omega⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.WallWidth

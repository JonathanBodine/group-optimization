import GroupOptimization.DeltaModularIP.Shared.QuotientDevice.QuotientRank
import GroupOptimization.DeltaModularIP.Shared.WallRegion.Band

/-! # Live marks and indivisible cells in a panel -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Binary Relations Block QuotientDevice
open scoped Classical

theorem cells :
    open Finset Matrix Module Function Cap Saturation in
    open Replication in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E)
      (t : E → C) (s : M → C) (f : Bits E →ₗ[ZMod 2] Bits M),
      QuotientDevice.Clean U t → Shows U t s f → CellMark (U.map f) s := by
  intro E M C _ _ _ U t s f clean shows
  have fr := frameOn U t s f clean shows
  have sub := le_product U t
  refine ⟨?_,fun i ↦ (fr.shape i).mono (Submodule.map_mono sub)⟩
  intro j
  obtain ⟨y,hy,nz⟩ := fr.live j
  have blocks := hy
  rw [product,Submodule.mem_iInf] at blocks
  obtain ⟨x,hx,eq⟩ := blocks (s j)
  have same : (t ⁻¹' {s j}).indicator x = (t ⁻¹' {s j}).indicator y := by
    funext i
    by_cases hit : i ∈ t ⁻¹' {s j}
    · rw [Set.indicator_of_mem hit,Set.indicator_of_mem hit]
      exact congrFun eq ⟨i,hit⟩
    rw [Set.indicator_of_notMem hit,Set.indicator_of_notMem hit]
  have read := congrArg f same
  rw [fr.blockMap _ _ (sub hx),fr.blockMap _ _ hy] at read
  have value := congrFun read j
  have here : j ∈ s ⁻¹' {s j} := rfl
  rw [Set.indicator_of_mem here,Set.indicator_of_mem here] at value
  exact ⟨f x,⟨x,hx,rfl⟩,value ▸ nz⟩

variable {M : Type} {V : Space M} {D S : Set M} {e : Fin 3 → M}

private theorem complement_mask (mask : Mask V D S) : Mask V D Sᶜ := by
  intro x hx
  obtain ⟨y,hy,eq⟩ := mask x hx
  refine ⟨x-y,V.sub_mem hx hy,?_⟩
  intro i hi
  rw [Pi.sub_apply,eq i hi]
  by_cases mem : i ∈ S <;> simp [mem]

private theorem vote_of_hit (live : Live V) (even : ∀ z ∈ V, Device.parity e z = 0)
    (sub : Set.range e ⊆ D) (mask : Mask V D S) (i : Fin 3) (hi : e i ∈ S) :
    Mark.votes e S := by
  obtain ⟨x,hx,nz⟩ := live (e i)
  obtain ⟨y,hy,eq⟩ := mask x hx
  have same (j : Fin 3) := eq (e j) (sub ⟨j,rfl⟩)
  have sum := even y hy
  rw [Device.parity,same,same,same] at sum
  refine Device.Cuts.vote (x := S.indicator x) (e := e) sum ?_ i ?_
  · intro k hk
    exact by_contra fun h ↦ hk (Set.indicator_of_notMem h _)
  rwa [Set.indicator_of_mem hi]

theorem triangle :
    open Finset Matrix Module Function Cap Saturation in
    open Replication in
    ∀ {M : Type} (V : Space M) (D A : Set M), Live V → Device.Shape V A → A ⊆ D →
      Together V D A := by
  intro M V D A live shape sub
  refine ⟨sub,?_⟩
  intro S mask
  rcases shape with small|⟨e,_,rfl,even⟩
  · by_cases hit : ∃ i ∈ A, i ∈ S
    · obtain ⟨i,hi,mem⟩ := hit
      exact .inl fun j hj ↦ (small hi hj) ▸ mem
    exact .inr fun i hi mem ↦ hit ⟨i,hi,mem⟩
  by_cases vote : Mark.votes e S
  · left
    rintro _ ⟨i,rfl⟩
    by_contra out
    exact (Mark.Thinning.votes_compl e S).mp
      (vote_of_hit live even sub (complement_mask mask) i out) vote
  right
  rintro _ ⟨i,rfl⟩ hit
  exact vote (vote_of_hit live even sub mask i hit)

theorem follows :
    open Finset Matrix Module Function Cap Saturation in
    open Replication in
    ∀ {M C : Type} (V : Space M) (s : M → C), CellMark V s →
      ∀ X S, Mask V (s ⁻¹' X) S →
        ∃ Y : Set C, ∀ i ∈ s ⁻¹' X, (i ∈ S ↔ s i ∈ Y) := by
  intro M C V s cells X S mask
  refine ⟨s '' S,?_⟩
  intro i hi
  refine ⟨fun h ↦ ⟨i,h,rfl⟩,?_⟩
  rintro ⟨j,hj,eq⟩
  have sub : fiber s (s i) ⊆ s ⁻¹' X := by
    intro k hk
    change s k ∈ X
    rw [show s k = s i from hk]
    exact hi
  rcases (triangle V _ _ cells.1 (cells.2 (s i)) sub).2 S mask with inside | outside
  · exact inside (show i ∈ fiber s (s i) from rfl)
  exact (outside (show j ∈ fiber s (s i) from eq) hj).elim

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # Reflection of connectedness and independent projections on the marks -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Binary Relations QuotientDevice
open scoped Classical

theorem reflect :
    open Finset Matrix Module Function Cap Saturation in
    open Replication Block in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E)
      (t : E → C) (s : M → C) (f : Bits E →ₗ[ZMod 2] Bits M),
      QuotientDevice.Clean U t → Shows U t s f → Reflects U (U.map f) t s := by
  intro E M C _ _ _ U t s f clean shows
  have marks := cells U t s f clean shows
  obtain ⟨pr,du⟩ := both U t s f shows
  refine ⟨marks.1,?_,?_,fun X Y dis ↦ (sameApart _ _ _ _ pr X Y dis).mp,
    fun X Y dis ↦ (sameApart _ _ _ _ du X Y dis).mp⟩
  · rintro _ ⟨j,rfl⟩
    by_contra out
    have empty : t ⁻¹' {s j} = ∅ :=
      Set.eq_empty_of_forall_notMem fun i hi ↦ out ⟨i,hi⟩
    have fr := frameOn U t s f clean shows
    obtain ⟨y,hy,nz⟩ := fr.live j
    have eq := fr.blockMap {s j} y hy
    rw [empty,Set.indicator_empty] at eq
    change f 0 = _ at eq
    rw [map_zero] at eq
    have here : j ∈ s ⁻¹' {s j} := rfl
    exact nz ((Set.indicator_of_mem here (f y)).symm.trans (congrFun eq.symm j))
  intro X conn
  refine ⟨Set.Subset.rfl,?_⟩
  intro S mask
  obtain ⟨Y,assign⟩ := follows _ _ marks X S mask
  have lifted : Mask (U.map f) (s ⁻¹' X) (s ⁻¹' Y) := by
    intro x hx
    obtain ⟨y,hy,eq⟩ := mask x hx
    refine ⟨y,hy,?_⟩
    intro i hi
    rw [eq i hi]
    simp only [Set.indicator,Set.mem_preimage,assign i hi]
  rcases conn.2 Y ((sameMask _ _ _ _ pr X Y).mpr lifted) with sub | sub
  · exact .inl fun i hi ↦ (assign i hi).mpr (sub hi)
  exact .inr fun i hi hit ↦ sub hi ((assign i hi).mp hit)

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # Transferring a connected family of pieces to the marked list -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem components :
    open Relations Replication Block QuotientDevice in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E)
      (t : E → C) (s : M → C) (f : Bits E →ₗ[ZMod 2] Bits M),
      QuotientDevice.Clean U t → Shows U t s f → ∀ X Y, Joins U t X Y →
      ∃ Z, Y ⊆ Z ∧ Z ⊆ X ∧ Together (U.map f) (s ⁻¹' Z) (s ⁻¹' Z) := components_of_reflect reflect

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # A marked band separates the central disk from peripheral labels -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Tracks Wall
open scoped Classical

theorem barrier_of_remote (sep : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Replication PotentialTable TableRegion Subdivision PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t) {M : Type} [Fintype M] (L : Space P.Labels)
      (z : P.Labels → P.Labels) (s : M → P.Labels) (f : Bits P.Labels →ₗ[ZMod 2] Bits M)
      (c : Site P.r) (u : ℕ) (X Y : Set P.Labels),
      Brick.Model P.R L P.lengths P.steps z s f → P.central c →
      start a m ≤ u → 8*u ≤ t →
      (∀ v ∈ P.sites (z ⁻¹' X), far u c v) → (∀ v ∈ P.sites (z ⁻¹' Y), ¬ far (8*u) c v) →
        Apart (L.map f) (s ⁻¹' X) (s ⁻¹' Y) ∧ Splits (L.map f) (s ⁻¹' X) (s ⁻¹' Y))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Replication PotentialTable TableRegion Subdivision PortCut Perimeter in
    open Patchwork Fringe Block in
    ∀ a m t (P : Panel a m t) {M : Type} [Fintype M] (L : Space P.Labels)
      (z : P.Labels → P.Labels) (s : M → P.Labels) (f : Bits P.Labels →ₗ[ZMod 2] Bits M)
      (c : Site P.r) (u : ℕ) (X Y : Set P.Labels),
      Brick.Model P.R L P.lengths P.steps z s f → P.central c →
      80*start a m + 2*reach a m ≤ u → 129*u ≤ t →
      P.sites (z ⁻¹' X) ⊆ ball c (u/2) →
      P.encloses z Y (ring c (2*u) (96*u)) (ring c u (128*u)) →
      P.sites (z ⁻¹' Y) ⊆ ring c (u/2) (129*u) →
        Separates (L.map f) (s ⁻¹' X) (s ⁻¹' Y) (P.peripheral z s) := by
  intro a m t P M _ L z s f c u X Y model mid large room disk encloses belt
  let B := P.blocks z (ball c (2*u))
  let I := B \ Y
  let O := (B ∪ Y)ᶜ
  obtain ⟨free,closeB⟩ := central a m t P L z s f model c mid (2*u) (by omega)
    (ball c (2*u)) Set.Subset.rfl
  have freeY : Y ⊆ Brick.free z P.B := encloses.2.trans
    (central a m t P L z s f model c mid (128*u) (by omega)
      (ring c u (128*u)) (fun _ h ↦ h.1)).1
  -- A block outside the band cannot meet the annulus that the band encloses.
  have near : ∀ v ∈ P.sites (z ⁻¹' I), far (2*u) c v := by
    intro v hv
    rw [sites] at hv
    obtain ⟨e,he,loc⟩ := Set.mem_iUnion₂.mp hv
    have bound : far (2*u + reach a m) c v := closeB
      (loc_le_sites (P := P) (S := z ⁻¹' B) (e := e) he.1 loc)
    by_contra miss
    apply he.2
    apply encloses.1
    refine ⟨e,⟨v,loc,?_,miss⟩,rfl⟩
    unfold far within close at bound ⊢
    omega
  have away : ∀ v ∈ P.sites (z ⁻¹' O), ¬ far (8*(2*u)) c v := by
    intro v hv inside
    rw [sites] at hv
    obtain ⟨e,he,loc⟩ := Set.mem_iUnion₂.mp hv
    apply he
    by_cases hit : far (2*u) c v
    · exact .inl ⟨e,⟨v,loc,hit⟩,rfl⟩
    right
    apply encloses.1
    refine ⟨e,⟨v,loc,?_,hit⟩,rfl⟩
    unfold far within close at inside ⊢
    omega
  have split := (sep a m t P L z s f c (2*u) I O model mid
    (by omega) (by omega) near away).2
  refine ⟨s ⁻¹' I,s ⁻¹' O,?_,?_,?_,?_,split⟩
  · exact Set.disjoint_left.mpr fun _ hi ho ↦ ho (.inl hi.1)
  · ext j
    simp only [I,O,Set.mem_preimage,Set.mem_union,Set.mem_sdiff,Set.mem_compl_iff]
    tauto
  · intro j hj
    obtain ⟨e,eq⟩ := (reflect L z s f model.clean model.shows).uses (Set.mem_range_self j)
    obtain ⟨v,loc⟩ := (located a m t P e).1
    have here : far (u/2) c v := disk (loc_le_sites
      (show e ∈ z ⁻¹' X from (show z e ∈ X by rw [eq]; exact hj)) loc)
    refine ⟨⟨e,⟨v,loc,?_⟩,eq⟩,?_⟩
    · change far (2*u) c v
      unfold far within close at here ⊢
      omega
    intro hy
    exact (belt (loc_le_sites
      (show e ∈ z ⁻¹' Y from (show z e ∈ Y by rw [eq]; exact hy)) loc)).2 here
  intro j peripheral hit
  exact peripheral (show s j ∈ Brick.free z P.B from hit.elim (fun h ↦ free h) (fun h ↦ freeY h))

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # Connected mark supports on disks and square annuli -/

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Binary Block Tracks
open scoped Classical

theorem markedDisk :
    open Finset Matrix Module Function Cap Saturation in
    open Relations Replication PotentialTable TableRegion Subdivision Wall PortCut Perimeter in
    open Patchwork Fringe in
    ∀ a m t (P : Panel a m t) {M : Type} [Fintype M] (L : Space P.Labels)
      (z : P.Labels → P.Labels) (s : M → P.Labels) (f : Bits P.Labels →ₗ[ZMod 2] Bits M)
      (c : Site P.r) (b w d : ℕ),
      Brick.Model P.R L P.lengths P.steps z s f → P.central c → P.broad z s L (L.map f) b →
      base a m b w ≤ d → 81*d ≤ t →
      ∃ X, P.encloses z X (ball c d) (ball c (80*d)) ∧
        X ⊆ Brick.free z P.B ∧ P.sites (z ⁻¹' X) ⊆ ball c (81*d) ∧
        Together (L.map f) (s ⁻¹' X) (s ⁻¹' X) ∧ w < branchWidth (project (L.map f) (s ⁻¹' X)) := by
  intro a m t P M _ L z s f c b w d model mid broad size room
  unfold base at size
  have deep := (clearance a m t P c mid).1 c (by simp [far,within,close])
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
    unfold far within close at near ⊢
    omega
  let k := start a m + Brick.height (b + 3*w + 1)
  have fits : 80*k ≤ d := by unfold k; omega
  have sub : P.touches (ball c (80*k)) ⊆ z ⁻¹' X := by
    rintro e ⟨v,hv,near⟩
    apply inner
    refine ⟨e,⟨v,hv,?_⟩,rfl⟩
    simp only [ball,Set.mem_ofPred_eq,far,within,close] at near ⊢
    omega
  have lower := (disk a m t P L c k _ (show start a m ≤ k from Nat.le_add_right _ _)
    (deep.mono (by omega)) model.polarity sub).2 (b+3*w+1) (by omega) (by unfold k; omega)
  have upper := broad X safe
  omega

theorem markedBand :
    open Finset Matrix Module Function Cap Saturation in
    open Relations Replication PotentialTable TableRegion Subdivision Wall PortCut Perimeter in
    open Patchwork Fringe in
    ∀ a m t (P : Panel a m t) {M : Type} [Fintype M] (L : Space P.Labels)
      (z : P.Labels → P.Labels) (s : M → P.Labels) (f : Bits P.Labels →ₗ[ZMod 2] Bits M)
      (c : Site P.r) (u : ℕ),
      Brick.Model P.R L P.lengths P.steps z s f → P.central c →
      80*start a m + 2*reach a m ≤ u → 129*u ≤ t →
      ∃ X, P.encloses z X (ring c (2*u) (96*u)) (ring c u (128*u)) ∧
        X ⊆ Brick.free z P.B ∧ P.sites (z ⁻¹' X) ⊆ ring c (u/2) (129*u) ∧
        Together (L.map f) (s ⁻¹' X) (s ⁻¹' X) := by
  intro a m t P M _ L z s f c u model mid size room
  have clear := (clearance a m t P c mid).1
  have deep := clear c (by simp [far,within,close])
  let A := ring c u (128*u)
  have core := band a m t P L c u (z ⁻¹' P.blocks z A) (by omega)
    (deep.mono (by omega)) model.polarity (fun e he ↦ ⟨e,he,rfl⟩)
  obtain ⟨X,inner,outer,joined⟩ := components L z s f model.clean model.shows _ _
    (coherent L z _ _ core)
  have free := (central a m t P L z s f model c mid (128*u) (by omega) A
    (fun _ h ↦ h.1)).1
  refine ⟨X,⟨inner,outer⟩,outer.trans free,?_,joined⟩
  rw [sites]
  intro v hv
  obtain ⟨e,he,loc⟩ := Set.mem_iUnion₂.mp hv
  obtain ⟨i,⟨w,hw,mem⟩,eq⟩ := outer (show z e ∈ X from he)
  have near := mem.1
  have away := mem.2
  have inside := clear w (by unfold far within close at near ⊢; omega)
  have dist := diameter a m t P L z s f model (z e) w
    (loc_le_sites (show i ∈ fiber z (z e) from eq) hw) (inside.mono (by omega))
    v (loc_le_sites (show e ∈ fiber z (z e) from rfl) loc)
  simp only [ring,Set.mem_ofPred_eq,far,within,close] at near away dist ⊢
  omega

end GroupOptimization.DeltaModularIP.Shared.WallRegion

/-! # Independence of the marks on opposite sides of an annulus -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

variable {M : Type} {L : Space P.Labels} {z : P.Labels → P.Labels}
    {s : M → P.Labels} {f : Bits P.Labels →ₗ[ZMod 2] Bits M}

theorem remote :
    ∀ a m t (P : Panel a m t) {M : Type} [Fintype M] (L : Space P.Labels)
      (z : P.Labels → P.Labels) (s : M → P.Labels) (f : Bits P.Labels →ₗ[ZMod 2] Bits M)
      (c : Site P.r) (u : ℕ) (X Y : Set P.Labels),
      Brick.Model P.R L P.lengths P.steps z s f → P.central c →
      start a m ≤ u → 8*u ≤ t →
      (∀ v ∈ P.sites (z ⁻¹' X), far u c v) → (∀ v ∈ P.sites (z ⁻¹' Y), ¬ far (8*u) c v) →
        Apart (L.map f) (s ⁻¹' X) (s ⁻¹' Y) ∧ Splits (L.map f) (s ⁻¹' X) (s ⁻¹' Y) := by
  intro a m t P M _ L z s f c u X Y model mid big room left right
  have gap : P.gap c u (z ⁻¹' X) (z ⁻¹' Y) := ⟨left,right⟩
  have deep := (clearance a m t P c mid).1 c (by simp [far,within,close])
  obtain ⟨pri,du⟩ := annulus a m t P c u _ _ big (deep.mono room) gap
  have both : Apart L (z ⁻¹' X) (z ⁻¹' Y) ∧ Apart (dual L) (z ⁻¹' X) (z ⁻¹' Y) := by
    rcases model.polarity with rfl|rfl
    · exact ⟨pri,du⟩
    exact ⟨du,by rwa [dual_dual]⟩
  have dis := (gap_disjoint gap).2
  have bridge := reflect L z s f model.clean model.shows
  have sep : Disjoint (s ⁻¹' X) (s ⁻¹' Y) := by
    apply Set.disjoint_left.mpr
    intro j hx hy
    obtain ⟨e,eq⟩ := bridge.uses (Set.mem_range_self j)
    have first : z e ∈ X := eq.symm ▸ (show s j ∈ X from hx)
    have last : z e ∈ Y := eq.symm ▸ (show s j ∈ Y from hy)
    exact Set.disjoint_left.mp dis first last
  have zs : z ⁻¹' (X \ Y) = z ⁻¹' X := by
    exact Set.Subset.antisymm (fun _ h ↦ h.1)
      (fun _ h ↦ ⟨h,Set.disjoint_left.mp dis h⟩)
  have ss : s ⁻¹' (X \ Y) = s ⁻¹' X := by
    exact Set.Subset.antisymm (fun _ h ↦ h.1)
      (fun _ h ↦ ⟨h,Set.disjoint_left.mp sep h⟩)
  have misses : Disjoint (X \ Y) Y := Set.disjoint_left.mpr fun _ he hy ↦ he.2 hy
  have direct := bridge.forward _ _ misses
  have rev := bridge.backward _ _ misses
  rw [zs,ss] at direct rev
  have h := (dualSplit (dual (L.map f)) _ _ sep).mp (rev both.2)
  rw [dual_dual] at h
  exact ⟨direct both.1,h⟩

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

/-! # Every physical piece has a mark -/


/-! # Concentric separated bands in the graph of marked coordinates -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

variable {M : Type} {L : Space P.Labels} {z : P.Labels → P.Labels}
    {s : M → P.Labels} {f : Bits P.Labels →ₗ[ZMod 2] Bits M}

theorem Apart.symm [Fintype E] {U : Space E} {A B : Set E} (h : Apart U A B) :
    Apart U B A := by
  rw [zeroOverlap,Grid.overlap_comm,← zeroOverlap]
  exact h

private theorem scales (d n : ℕ) :
    ∃ t₀ : ℕ, 81*d ≤ t₀ ∧ ∃ u : Fin n → ℕ,
      (∀ i, 4096*d ≤ u i ∧ 129*u i ≤ t₀) ∧ (∀ i j, i < j → 4096*u i ≤ u j) := by
  let v := fun k : ℕ ↦ d * 4096^(k+1)
  have mono : Monotone v := fun i j ij ↦
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ ij))
  have first : 4096*d = v 0 := by simp [v,Nat.mul_comm]
  refine ⟨129*v n,?_,fun i ↦ v i,?_,?_⟩
  · have step := mono (Nat.zero_le n)
    omega
  · intro i
    exact ⟨first.le.trans (mono (Nat.zero_le _)),Nat.mul_le_mul_left _ (mono i.isLt.le)⟩
  intro i j ij
  have next : 4096 * v i = v (i.val+1) := by
    unfold v
    rw [pow_succ _ (i.val+1)]
    ring
  exact next.le.trans (mono (show i.val+1 ≤ j.val from ij))

theorem surround_of_regions (diskOut : (
    ∀ a m t (P : Panel a m t) {M : Type} [Fintype M] (L : Space P.Labels)
      (z : P.Labels → P.Labels) (s : M → P.Labels) (f : Bits P.Labels →ₗ[ZMod 2] Bits M)
      (c : Site P.r) (b w d : ℕ),
      Brick.Model P.R L P.lengths P.steps z s f → P.central c → P.broad z s L (L.map f) b →
      base a m b w ≤ d → 81*d ≤ t →
      ∃ X, P.encloses z X (ball c d) (ball c (80*d)) ∧
        X ⊆ Brick.free z P.B ∧ P.sites (z ⁻¹' X) ⊆ ball c (81*d) ∧
        Together (L.map f) (s ⁻¹' X) (s ⁻¹' X) ∧ w < branchWidth (project (L.map f) (s ⁻¹' X)))) (bandOut : (
    ∀ a m t (P : Panel a m t) {M : Type} [Fintype M] (L : Space P.Labels)
      (z : P.Labels → P.Labels) (s : M → P.Labels) (f : Bits P.Labels →ₗ[ZMod 2] Bits M)
      (c : Site P.r) (u : ℕ),
      Brick.Model P.R L P.lengths P.steps z s f → P.central c →
      80*start a m + 2*reach a m ≤ u → 129*u ≤ t →
      ∃ X, P.encloses z X (ring c (2*u) (96*u)) (ring c u (128*u)) ∧
        X ⊆ Brick.free z P.B ∧ P.sites (z ⁻¹' X) ⊆ ring c (u/2) (129*u) ∧
        Together (L.map f) (s ⁻¹' X) (s ⁻¹' X)))
    (cut : (
    ∀ a m t (P : Panel a m t) {M : Type} [Fintype M] (L : Space P.Labels)
      (z : P.Labels → P.Labels) (s : M → P.Labels) (f : Bits P.Labels →ₗ[ZMod 2] Bits M)
      (c : Site P.r) (u : ℕ) (X Y : Set P.Labels),
      Brick.Model P.R L P.lengths P.steps z s f → P.central c →
      80*start a m + 2*reach a m ≤ u → 129*u ≤ t →
      P.sites (z ⁻¹' X) ⊆ ball c (u/2) →
      P.encloses z Y (ring c (2*u) (96*u)) (ring c u (128*u)) →
      P.sites (z ⁻¹' Y) ⊆ ring c (u/2) (129*u) →
        Separates (L.map f) (s ⁻¹' X) (s ⁻¹' Y) (P.peripheral z s))) (sep : (
    ∀ a m t (P : Panel a m t) {M : Type} [Fintype M] (L : Space P.Labels)
      (z : P.Labels → P.Labels) (s : M → P.Labels) (f : Bits P.Labels →ₗ[ZMod 2] Bits M)
      (c : Site P.r) (u : ℕ) (X Y : Set P.Labels),
      Brick.Model P.R L P.lengths P.steps z s f → P.central c →
      start a m ≤ u → 8*u ≤ t →
      (∀ v ∈ P.sites (z ⁻¹' X), far u c v) → (∀ v ∈ P.sites (z ⁻¹' Y), ¬ far (8*u) c v) →
        Apart (L.map f) (s ⁻¹' X) (s ⁻¹' Y) ∧ Splits (L.map f) (s ⁻¹' X) (s ⁻¹' Y))) :
    ∀ a m b n w : ℕ, ∃ t₀, ∀ t, t₀ ≤ t → ∀ (P : Panel a m t)
      {M : Type} [Fintype M] (L : Space P.Labels) (z : P.Labels → P.Labels)
      (s : M → P.Labels) (f : Bits P.Labels →ₗ[ZMod 2] Bits M),
      Brick.Model P.R L P.lengths P.steps z s f → P.broad z s L (L.map f) b →
        Nonempty (Bands (L.map f) (P.peripheral z s) n w) := by
  intro a m b n w
  let d := base a m b w
  have defD : d = 80*(start a m + Brick.height (b + 3*w + 1) + reach a m) := rfl
  obtain ⟨t₀,td,u,sizes,spaced⟩ := scales d n
  refine ⟨t₀,?_⟩
  intro t large P M _ L z s f model width
  obtain ⟨c,mid⟩ := hub a m t P
  obtain ⟨X,_,free,inside,joins,wide⟩ := diskOut a m t P L z s f c b w d model mid
    width le_rfl (td.trans large)
  have high (i) : 80*start a m + 2*reach a m ≤ u i := by have := (sizes i).1; omega
  have low (i) : 129*u i ≤ t := (sizes i).2.trans large
  choose Y encl _free loc linked using fun i ↦
    bandOut a m t P L z s f c (u i) model mid (high i) (low i)
  have ref := reflect L z s f model.clean model.shows
  have conn := whole _ _ z s ref (universal a m t P L
    (show start a m ≤ t by omega) model.polarity)
  have dis : Disjoint (s ⁻¹' X) (P.peripheral z s) :=
    Set.disjoint_left.mpr fun _ hx hp ↦ hp (free hx)
  have farOut (j) (k : ℕ) (le : 8*k ≤ u j/2) :
      ∀ v ∈ P.sites (z ⁻¹' Y j), ¬ far (8*k) c v := by
    intro v hv near
    apply (loc j hv).2
    unfold far within close at near ⊢
    omega
  refine ⟨⟨s ⁻¹' X,fun i ↦ s ⁻¹' Y i,ref.lives,conn,wide,joins,dis,linked,?_,?_,?_⟩⟩
  · intro i
    have first := (sizes i).1
    refine cut a m t P L z s f c (u i) X (Y i) model mid (high i) (low i) ?_ (encl i) (loc i)
    intro v hv
    have dist : far (81*d) c v := inside hv
    change far (u i / 2) c v
    unfold far within close at dist ⊢
    omega
  · intro i
    have first := (sizes i).1
    have room := low i
    exact (sep a m t P L z s f c (81*d) X (Y i) model mid (by omega) (by omega)
      (fun _ hv ↦ inside hv) (farOut i _ (by omega))).1
  have earlier (i j) (lt : i < j) : Apart (L.map f) (s ⁻¹' Y i) (s ⁻¹' Y j) := by
    have step := spaced i j lt
    have room := low j
    have first := high i
    exact (sep a m t P L z s f c (129*u i) (Y i) (Y j) model mid (by omega) (by omega)
      (fun _ hv ↦ (loc i hv).1) (farOut j _ (by omega))).1
  intro i j ne
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact earlier i j lt
  exact (earlier j i lt).symm

theorem barrier :
    ∀ a m t (P : Panel a m t) {M : Type} [Fintype M] (L : Space P.Labels)
      (z : P.Labels → P.Labels) (s : M → P.Labels) (f : Bits P.Labels →ₗ[ZMod 2] Bits M)
      (c : Site P.r) (u : ℕ) (X Y : Set P.Labels),
      Brick.Model P.R L P.lengths P.steps z s f → P.central c →
      80*start a m + 2*reach a m ≤ u → 129*u ≤ t →
      P.sites (z ⁻¹' X) ⊆ ball c (u/2) →
      P.encloses z Y (ring c (2*u) (96*u)) (ring c u (128*u)) →
      P.sites (z ⁻¹' Y) ⊆ ring c (u/2) (129*u) →
        Separates (L.map f) (s ⁻¹' X) (s ⁻¹' Y) (P.peripheral z s) := barrier_of_remote remote

theorem surround :
    ∀ a m b n w : ℕ, ∃ t₀, ∀ t, t₀ ≤ t → ∀ (P : Panel a m t)
      {M : Type} [Fintype M] (L : Space P.Labels) (z : P.Labels → P.Labels)
      (s : M → P.Labels) (f : Bits P.Labels →ₗ[ZMod 2] Bits M),
      Brick.Model P.R L P.lengths P.steps z s f → P.broad z s L (L.map f) b →
        Nonempty (Bands (L.map f) (P.peripheral z s) n w) := surround_of_regions markedDisk markedBand barrier remote

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end

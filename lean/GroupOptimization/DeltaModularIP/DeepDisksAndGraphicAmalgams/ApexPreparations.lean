import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.CompressionStability
import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.GraphicStructure
import GroupOptimization.DeltaModularIP.DeepDisksAndGraphicAmalgams.ApexPreparationsHelpers.Supported

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter GroupSFM.Machine
open scoped Classical
open PlaneWall (Sphere)

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

variable {G : Graph U E}

section

open scoped PlaneWall
open PlaneWall (Central Pieces Supports NoClique)
open Shared (HasMinor Minor)
open BinaryReduction (cliqueCut ExcludesClique)

private theorem findingRuralCompassWithApex_aux_excl {n : ℕ} {V : BinarySpace E} :
    NoClique V n ↔ ¬ HasMinor V (cliqueCut n) := by
  have eq : cliqueCut n = (clique n).cut := by
    unfold cliqueCut Graph.cut
    congr 1
    apply LinearMap.ext
    intro a
    funext i
    change a i.val.1 + a i.val.2 = a i.val.2 - a i.val.1
    rw [CharTwo.sub_eq_add,add_comm]
  rw [eq,← coordinateMinor_iff_hasMinor]
  rfl

private theorem findingRuralCompassWithApex_aux_smaller {m n : ℕ} (h : n ≤ m) :
    HasMinor (cliqueCut m) (cliqueCut n) := by
  let a := Fin.castLE h
  have inj : Injective a := fun i j e ↦ Fin.ext (congrArg (Fin.val (n := m)) e)
  let f : CliqueEdge n → CliqueEdge m := fun e ↦ ⟨(a e.val.1,a e.val.2),e.property⟩
  have fi : Injective f := fun _ _ e ↦ Subtype.ext
    (Prod.ext (inj (congrArg (fun x ↦ x.val.1) e)) (inj (congrArg (fun x ↦ x.val.2) e)))
  have eq : Shared.Replication.copies (cliqueCut m) f = cliqueCut n := by
    ext x
    constructor
    · rintro ⟨_,⟨p,rfl⟩,rfl⟩
      exact ⟨p ∘ a,rfl⟩
    rintro ⟨p,rfl⟩
    refine ⟨_,⟨extend a p 0,rfl⟩,?_⟩
    funext i
    change extend a p 0 (a i.val.1) + extend a p 0 (a i.val.2) = p i.val.1 + p i.val.2
    rw [inj.extend_apply,inj.extend_apply]
  rw [← eq]
  exact Minor.refl.has.read_inj fi

-- Apply stability first to the original edit and then to the full
-- device compression. Restriction to the central labels commutes with
-- duality when projection is exchanged for section.
private theorem findingRuralCompassWithApex_aux_exclusion (p b : ℕ) (hp : 5 ≤ p) :
    ∃ p', ∀ {α : ℕ} (A : Central p b α) (P : Pieces A), NoClique P.bar p' := by
  obtain ⟨m,edit,_⟩ := compressionStability.2.2 b p (by omega)
  obtain ⟨p',_,compress⟩ := compressionStability.2.2 0 (max m 3) (le_max_right _ _)
  refine ⟨p',?_⟩
  intro α A P
  have no : ExcludesClique A.V p := by
    unfold ExcludesClique
    simp only [coordinateMinor_iff_hasMinor,← findingRuralCompassWithApex_aux_excl]
    exact A.exclusion
  have forbid := (edit _ _ A.close).2 no
  rw [findingRuralCompassWithApex_aux_excl]
  intro bad
  have h := (compress _ _ _ (apexDeviceCompression P).2).1 ((coordinateMinor_iff_hasMinor _ _).mpr bad)
  have mnr := ((coordinateMinor_iff_hasMinor _ _).mp h).trans (findingRuralCompassWithApex_aux_smaller (le_max_left m 3))
  rcases P.polarity with h|h <;> rw [h] at mnr
  · exact forbid.1 ((coordinateMinor_iff_hasMinor _ _).mpr ((Minor.refl.has.project A.R).trans mnr))
  change HasMinor (dual (proj A.Att A.R)) _ at mnr
  rw [(dualProjectionRank A.Att A.R).1] at mnr
  exact forbid.2 ((coordinateMinor_iff_hasMinor _ _).mpr ((Minor.refl.has.sectionSpace A.R).trans mnr))

end

section

open scoped PlaneWall
open PlaneWall (Central Pieces Supports NoClique Admissible Region center diskB band bands box coord scale theta)

-- Band radii have the same variable term as the disk radius, and their
-- remaining terms are bounded independently of the wall order.
private theorem findingRuralCompassWithApex_aux_fit (p b α p' : ℕ) (ha : 1 ≤ α) :
    ∀ᶠ h in atTop, ∀ (A : Central p b α), A.Hc.h = h →
      ∀ U ∈ insert (diskB h) (bands h α p'),
        U.points h ⊆ box h (1/4) ∧ Admissible A U := by
  let n := (p'.choose 2).choose 2 + 1
  let g := 2 * theta α + 9 * scale α
  let t := 3 * (theta α + 3 * scale α)
  have pos : 0 < α := ha
  have hs : 0 < scale α := by unfold scale; positivity
  have ht : 0 < theta α := by unfold theta; positivity
  have hg : 0 < g := by unfold g; positivity
  have ht' : 0 < t := by unfold t; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (100 * (1 + n*g + n*t + 3 * scale α))
  filter_upwards [eventually_ge_atTop N] with h big
  intro A eq U hu
  have high := hN.trans_le (show (N : ℝ) ≤ h by exact_mod_cast big)
  have lo : (h : ℝ) < 100 * ((h / 100 : ℕ) : ℝ) + 100 := by
    exact_mod_cast (show h < 100 * (h / 100) + 100 by omega)
  have hi : 100 * ((h / 100 : ℕ) : ℝ) ≤ (h : ℝ) := by
    exact_mod_cast (show 100 * (h / 100) ≤ h by omega)
  have ng : 0 ≤ (n : ℝ)*g := by positivity
  have nt : 0 ≤ (n : ℝ)*t := by positivity
  have fit : U.c = center h ∧ U.outer + scale α ≤ ((h : ℝ)-1)/8 ∧
      (match U.inner with
      | none => 3 * scale α ≤ U.outer
      | some r => scale α ≤ r ∧ 3 * scale α ≤ U.outer - r) := by
    rcases hu with rfl|⟨k,⟨hk,kn⟩,rfl⟩
    · exact ⟨rfl,by dsimp [diskB]; linarith,by dsimp [diskB]; linarith⟩
    have kn' : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n from kn)
    have kg := mul_le_mul_of_nonneg_right kn' hg.le
    have kt := mul_le_mul_of_nonneg_right kn' ht'.le
    have first := le_mul_of_one_le_left hg.le (show (1 : ℝ) ≤ k by exact_mod_cast hk)
    have gap : scale α ≤ g := by unfold g; linarith
    have thick : 3 * scale α ≤ t := by unfold t; linarith
    have prev : ((k-1 : ℕ) : ℝ) * t = k*t - t := by rw [Nat.cast_sub hk]; simp [sub_mul]
    change _ ∧ ((h / 100 : ℕ) : ℝ) + k*g + k*t + scale α ≤ _ ∧
      scale α ≤ ((h / 100 : ℕ) : ℝ) + k*g + ((k-1 : ℕ) : ℝ)*t ∧
      3 * scale α ≤ ((h / 100 : ℕ) : ℝ) + k*g + k*t -
        (((h / 100 : ℕ) : ℝ) + k*g + ((k-1 : ℕ) : ℝ)*t)
    have nonneg : 0 ≤ ((k-1 : ℕ) : ℝ)*t := by positivity
    exact ⟨rfl,by linarith,by linarith,by linarith⟩
  obtain ⟨cent,bound,thick⟩ := fit
  have close (x : ℝ × ℝ) (hx : ‖x - U.c‖ ≤ U.outer + scale α) :
      |x.1 - (center h).1| ≤ ((h:ℝ)-1)/8 ∧ |x.2 - (center h).2| ≤ ((h:ℝ)-1)/8 := by
    rw [cent,Prod.norm_def,max_le_iff] at hx
    simpa only [Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs] using
      And.intro (hx.1.trans bound) (hx.2.trans bound)
  constructor
  · intro u hu
    obtain ⟨a,b⟩ := close (coord u) (hu.1.2.trans (le_add_of_nonneg_right hs.le))
    exact ⟨hu.1.1,by linarith,by linarith⟩
  refine ⟨thick,?_⟩
  rw [eq]
  intro x hx
  obtain ⟨a,b⟩ := close x hx
  exact ⟨by linarith,by linarith⟩

private theorem findingRuralCompassWithApex_aux_supports (p b α p' : ℕ) (ha : 1 ≤ α)
    (forbid : ∀ (A : Central p b α) (P : Pieces A), NoClique P.bar p') :
    ∀ᶠ h in atTop, ∀ (A : Central p b α), A.Hc.h = h →
      ∀ P : Pieces A, Nonempty (Supports P p') := by
  filter_upwards [findingRuralCompassWithApex_aux_fit p b α p' ha] with h fit
  intro A eq P
  obtain ⟨V,f,Γ,ne,cut⟩ := (apexDeviceCompression P).1
  let _ := f
  exact ⟨⟨V,Γ,ne,cut,forbid A P,by rw [eq]; exact fit A eq⟩⟩

end

section

open Set
open scoped PlaneWall
open PlaneWall (Central ConnectedSpace GraphicTests)
open BinaryReduction (SectionSum GraphicReadings)

variable {p b α : ℕ}

private theorem findingRuralCompassWithApex_aux_sum [Fintype I] (V : BinarySpace E) (S : I → Set E) (D : BinarySpace E)
    (sep : Pairwise (Disjoint on S)) (hs : SectionSum V S D) :
    (⨆ T ∈ range S, V ⊓ LinearMap.ker (read (ZMod 2) (Subtype.val : ↥(Tᶜ) → E))) = D := by
  apply le_antisymm
  · refine iSup_le fun T ↦ iSup_le ?_
    rintro ⟨i,rfl⟩ x ⟨hx,hz⟩
    have zero (a : E) (ha : a ∉ S i) : x a = 0 :=
      congrFun (LinearMap.mem_ker.mp hz) ⟨a,ha⟩
    refine (hs x).mpr ⟨fun a ha ↦ mem_iUnion.mpr ⟨i,by_contra fun h ↦ ha (zero a h)⟩,?_⟩
    intro j
    by_cases h : j = i
    · subst j
      have e : (S i).indicator x = x := by
        funext a
        by_cases ha : a ∈ S i
        · exact indicator_of_mem ha _
        exact (indicator_of_notMem ha _).trans (zero a ha).symm
      rwa [e]
    have e : (S j).indicator x = 0 := by
      funext a
      by_cases ha : a ∈ S j
      · exact (indicator_of_mem ha _).trans (zero a (disjoint_left.mp (sep h) ha))
      exact indicator_of_notMem ha _
    rw [e]
    exact V.zero_mem
  intro x hx
  obtain ⟨sub,each⟩ := (hs x).mp hx
  have eq : ∑ i, (S i).indicator x = x := by
    funext a
    rw [Finset.sum_apply]
    by_cases hz : x a = 0
    · simp [indicator,hz]
    obtain ⟨i,hi⟩ := mem_iUnion.mp (sub (show a ∈ support x from hz))
    rw [Fintype.sum_eq_single i,indicator_of_mem hi]
    exact fun j ne ↦ indicator_of_notMem (disjoint_left.mp (sep ne.symm) hi) _
  rw [← eq]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem (S i)
    (Submodule.mem_iSup_of_mem (mem_range_self i) ?_)
  exact ⟨each i,LinearMap.mem_ker.mpr (funext fun a ↦ indicator_of_notMem a.property _)⟩

private theorem findingRuralCompassWithApex_aux_graphic [Fintype I] [Fintype E]
    (V : BinarySpace E) (S : I → Set E) (D : BinarySpace E)
    (sep : Pairwise (Disjoint on S)) (hs : SectionSum V S D) (gr : GraphicReadings V D) :
    GraphicTests V (range S) := by
  unfold GraphicTests PlaneWall.tests
  rw [findingRuralCompassWithApex_aux_sum V S D sep hs]
  obtain ⟨Θ,f,a,b,h⟩ := gr
  let G : PlaneWall.Graph Θ {z // Elementary (dual D) z} := fun j s ↦ if s then a j else b j
  have eq : PlaneWall.gradient G = LinearMap.pi fun z ↦
      (LinearMap.proj (a z) : (Θ → ZMod 2) →ₗ[ZMod 2] ZMod 2) + LinearMap.proj (b z) := by
    apply LinearMap.ext
    intro x
    funext i
    exact CharTwo.sub_eq_add (x (a i)) (x (b i))
  refine ⟨Θ,f,G,fun y ↦ ?_⟩
  rw [PlaneWall.cut,eq,← h]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,fun t ↦ dotProduct_comm t.val x⟩
  rintro ⟨x,hx,h⟩
  exact ⟨x,hx,funext fun t ↦ (dotProduct_comm t.val x).trans (h t).symm⟩

end

section

open Set
open scoped PlaneWall
open PlaneWall (Central ConnectedSpace GraphicTests Component PieceClasses PieceDevice coset PiecesOf)
open Shared.Binary (mem_sectionSpace cutOrder_dual cutOrder_eq_distance
  sectionSpace_le_project cutOrder_eq_zero_iff)

variable {p b α : ℕ}

private theorem findingRuralCompassWithApex_aux_closed [Fintype E] (V : BinarySpace E) (Y : Set E) :
    conn V Y = 0 ↔ ∀ x ∈ V, Y.indicator x ∈ V := by
  rw [conn_eq,cutOrder_eq_zero_iff]
  constructor
  · intro h x hx
    obtain ⟨y,hy,hy',he⟩ := mem_sectionSpace.mp
      (h.symm ▸ (show Shared.Binary.restrictCoords (ZMod 2) Y x ∈
        Shared.Binary.project V Y from ⟨x,hx,rfl⟩))
    have eq : Y.indicator x = y := by
      funext i
      by_cases hi : i ∈ Y
      · exact (indicator_of_mem hi _).trans (congrFun he ⟨i,hi⟩).symm
      exact (indicator_of_notMem hi _).trans (congrFun hy' ⟨i,hi⟩).symm
    rwa [eq]
  intro h
  refine le_antisymm (sectionSpace_le_project _ _) ?_
  rintro _ ⟨x,hx,rfl⟩
  exact mem_sectionSpace.mpr ⟨_,h x hx,funext fun i ↦ indicator_of_notMem i.property _,
    funext fun i ↦ indicator_of_mem i.property _⟩

private theorem findingRuralCompassWithApex_aux_groups (A : Central p b α) (high : 130 < A.Hc.h-1)
    (large : 3*130^2 < (A.Hc.h-1)^2) (hc : PlaneWall.ConnectedSpace A.checkV) :
    ∃ (V : BinarySpace A.R) (groups : Set (Set A.R)), (V = A.checkV ∨ V = dual A.checkV) ∧
      PlaneWall.ConnectedSpace V ∧ groups.PairwiseDisjoint id ∧
      (∀ S ∈ groups, conn A.checkV S ≤ 2 ∧ A.Hc.Small 10 (Subtype.val '' S)) ∧
      GraphicTests V groups := by
  let _ : Nonempty ↥A.R := ⟨hc.1.choose⟩
  obtain ⟨V,I,fin,S,D,pol,dis,small,hs,graphic⟩ :=
    graphicStructure A.checkV A.checkV 0 11 (findingRuralCompassWithApex_aux_inner A).2 (by rw [dist,inf_idem]; simp)
      (by decide) _ (findingRuralCompassWithApex_aux_designation A 10 le_rfl high large)
  refine ⟨V,range S,pol,?_,?_,?_,findingRuralCompassWithApex_aux_graphic V S D dis hs graphic⟩
  · rcases pol with rfl'|rfl'
    · rwa [rfl']
    rw [rfl']
    refine ⟨hc.1,fun x hx ↦ by simpa using hx,fun Y sub hy closed ↦ hc.2.2 Y sub hy ?_⟩
    apply (findingRuralCompassWithApex_aux_closed _ _).mp
    rw [conn_eq,← cutOrder_dual,← dual_eq,← conn_eq,findingRuralCompassWithApex_aux_closed]
    exact closed
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
    exact dis (fun eq ↦ ne (congrArg S eq))
  rintro _ ⟨i,rfl⟩
  exact ⟨(small i).2.1,(small i).1.2⟩

private theorem findingRuralCompassWithApex_aux_device [Fintype E] (V : BinarySpace E) (Y : Set E) (few : conn V Y ≤ 2) :
    ∃ (D : Device Y) (π : (Fin 2 → ZMod 2) →ₗ[ZMod 2] PieceClasses V Y),
      PieceDevice V Y D π := by
  let L := proj V Y
  let W := sect V Y
  have rank : finrank (ZMod 2) (PieceClasses V Y) ≤ finrank (ZMod 2) (Fin 2 → ZMod 2) := by
    rw [finrank_pi,Fintype.card_fin]
    have h := (W.comap L.subtype).finrank_quotient_add_finrank
    have le : W ≤ L := sectionSpace_le_project _ _
    rw [← Submodule.finrank_map_subtype_eq L,Submodule.map_comap_subtype,inf_eq_right.mpr le] at h
    change finrank (ZMod 2) (PieceClasses V Y) + finrank (ZMod 2) W = finrank (ZMod 2) L at h
    change finrank (ZMod 2) L - finrank (ZMod 2) W ≤ 2 at few
    omega
  obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp rank
  obtain ⟨π,inv⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  let R : Submodule (ZMod 2) ((Fin 2 → ZMod 2) × (Y → ZMod 2)) :=
    { carrier := {a | ∃ hx : a.2 ∈ L, coset L W ⟨a.2,hx⟩ = π a.1}
      zero_mem' := ⟨L.zero_mem,(map_zero (coset L W)).trans (map_zero π).symm⟩
      add_mem' := by
        rintro a b ⟨ha,h⟩ ⟨hb,k⟩
        exact ⟨L.add_mem ha hb,(map_add (coset L W) ⟨_,ha⟩ ⟨_,hb⟩).trans
          ((congrArg₂ (· + ·) h k).trans (map_add π _ _).symm)⟩
      smul_mem' := by
        rintro c a ⟨ha,h⟩
        exact ⟨L.smul_mem c ha,(map_smul (coset L W) c ⟨_,ha⟩).trans
          ((congrArg (c • ·) h).trans (map_smul π c _).symm)⟩ }
  refine ⟨⟨R,?_⟩,π,fun z ↦ ⟨f z,DFunLike.congr_fun inv z⟩,fun _ _ ↦ Iff.rfl⟩
  intro z
  obtain ⟨x,eq⟩ := (W.comap L.subtype).mkQ_surjective (π z)
  exact ⟨x.val,x.property,eq⟩

end

section

open Set
open scoped PlaneWall
open PlaneWall (Central ConnectedSpace GraphicTests Component PieceClasses PieceDevice coset PiecesOf
  Exposes Pieces deviceSet)

variable {p b α : ℕ}

private theorem findingRuralCompassWithApex_aux_cellsMeet {V : BinarySpace E} {g : Set (Set E)} (sep : g.PairwiseDisjoint id)
    {Y Z : Set E} (hy : Y ∈ findingRuralCompassWithApex_aux_cells V g) (hz : Z ∈ findingRuralCompassWithApex_aux_cells V g)
    {x : E} (hx : x ∈ Y) (hx' : x ∈ Z) : Y = Z := by
  obtain ⟨S,hs,sub,a⟩ := findingRuralCompassWithApex_aux_cell hy
  obtain ⟨T,ht,sub',b⟩ := findingRuralCompassWithApex_aux_cell hz
  have eq : S = T := by_contra fun ne ↦ disjoint_left.mp (sep hs ht ne) (sub hx) (sub' hx')
  subst T
  have same := findingRuralCompassWithApex_aux_compEq a b (x := ⟨x,sub hx⟩) hx hx'
  ext u
  by_cases hu : u ∈ S
  · exact Set.ext_iff.mp same ⟨u,hu⟩
  exact iff_of_false (fun h ↦ hu (sub h)) (fun h ↦ hu (sub' h))

private theorem findingRuralCompassWithApex_aux_tags [Fintype E] (V : BinarySpace E) (g : Set (Set E))
    (sep : g.PairwiseDisjoint id) :
    ∃ (n : ℕ) (tag : E → Option (Fin n)),
      BijOn (fun i ↦ tag ⁻¹' {some i}) univ (findingRuralCompassWithApex_aux_cells V g) ∧
      ∀ x, tag x = none ↔ x ∉ ⋃₀ g := by
  let T := findingRuralCompassWithApex_aux_cells V g
  let σ := (Fintype.equivFin T).symm
  have belongs (x : E) (hx : x ∈ ⋃₀ g) : ∃ i, x ∈ (σ i).val := by
    obtain ⟨S,hs,hx⟩ := hx
    obtain ⟨tag,_,comp⟩ := Shared.Clique.splitComponents (sect V S)
    let y : S := ⟨x,hx⟩
    let Y := tag ⁻¹' {tag y}
    have sub : Subtype.val '' Y ⊆ S := by simp
    have h : Subtype.val '' Y ∈ T := by
      refine ⟨.inl ⟨S,hs,sub,?_⟩,sub.trans (subset_sUnion_of_mem hs)⟩
      rw [preimage_image_eq _ Subtype.val_injective]
      exact comp y
    obtain ⟨i,eq⟩ := σ.surjective ⟨_,h⟩
    exact ⟨i,by rw [eq]; exact ⟨y,rfl,rfl⟩⟩
  let tag := fun x ↦ if h : x ∈ ⋃₀ g then some (belongs x h).choose else none
  have eq (i) : tag ⁻¹' {some i} = (σ i).val := by
    ext x
    change tag x = some i ↔ _
    by_cases h : x ∈ ⋃₀ g
    · rw [show tag x = some (belongs x h).choose from dite_eq_left h,Option.some.injEq]
      have mem := (belongs x h).choose_spec
      exact ⟨fun e ↦ e ▸ mem,fun hx ↦ σ.injective (Subtype.ext
        (findingRuralCompassWithApex_aux_cellsMeet sep (σ _).property (σ i).property mem hx))⟩
    rw [show tag x = none from dite_eq_right h]
    exact iff_of_false (by simp) (fun hx ↦ h ((σ i).property.2 hx))
  refine ⟨_,tag,⟨?_,?_,?_⟩,?_⟩
  · intro i _
    change tag ⁻¹' {some i} ∈ T
    rw [eq]
    exact (σ i).property
  · intro i _ j _ he
    exact σ.injective (Subtype.ext ((eq i).symm.trans (he.trans (eq j))))
  · intro Y hy
    obtain ⟨i,hi⟩ := σ.surjective ⟨Y,hy⟩
    exact ⟨i,trivial,(eq i).trans (congrArg Subtype.val hi)⟩
  intro x
  by_cases h : x ∈ ⋃₀ g
  · rw [show tag x = some (belongs x h).choose from dite_eq_left h]
    exact iff_of_false (by simp) (fun k ↦ k h)
  exact iff_of_true (dite_eq_right h) h

end

section

open scoped PlaneWall
open PlaneWall (Central Pieces Exposes deviceSet coset PieceClasses)

variable {p b α : ℕ}

private def findingRuralCompassWithApex_aux_bar (V : BinarySpace E) (D : Compression E J)
    (π : ∀ i, (Fin 2 → ZMod 2) →ₗ[ZMod 2] PieceClasses V (deviceSet D i)) : BinarySpace J where
  carrier := {y | ∃ x ∈ V, Exposes V D π x y}
  zero_mem' := by
    refine ⟨0,V.zero_mem,fun _ ↦ rfl,fun i ↦ ?_⟩
    exact ⟨Submodule.zero_mem _,0,(map_zero (coset _ _)).trans (map_zero (π i)).symm,
      fun j ↦ (map_zero j.val).symm⟩
  add_mem' := by
    rintro y z ⟨a,ha,af,ad⟩ ⟨b,hb,bf,bd⟩
    refine ⟨a+b,V.add_mem ha hb,fun i ↦ congrArg₂ (· + ·) (af i) (bf i),fun i ↦ ?_⟩
    obtain ⟨u,x,hx,ex⟩ := ad i
    obtain ⟨w,t,ht,et⟩ := bd i
    refine ⟨Submodule.add_mem _ u w,x+t,?_,fun j ↦ ?_⟩
    · exact (map_add (coset _ _) ⟨_,u⟩ ⟨_,w⟩).trans
        ((congrArg₂ (· + ·) hx ht).trans (map_add (π i) x t).symm)
    exact (congrArg₂ (· + ·) (ex j) (et j)).trans (map_add j.val x t).symm
  smul_mem' := by
    rintro c y ⟨a,ha,af,ad⟩
    refine ⟨c • a,V.smul_mem c ha,fun i ↦ congrArg (c • ·) (af i),fun i ↦ ?_⟩
    obtain ⟨u,x,hx,ex⟩ := ad i
    refine ⟨Submodule.smul_mem _ c u,c • x,?_,fun j ↦ ?_⟩
    · exact (map_smul (coset _ _) c ⟨_,u⟩).trans
        ((congrArg (c • ·) hx).trans (map_smul (π i) c x).symm)
    exact (congrArg (c • ·) (ex j)).trans (map_smul j.val c x).symm

private theorem findingRuralCompassWithApex_aux_pieces (p b α : ℕ) :
    ∀ᶠ h in atTop, ∀ (A : Central p b α), A.Hc.h = h → Nonempty (Pieces A) := by
  filter_upwards [(connectivityOfRegion p b α).2,eventually_ge_atTop 300] with h hc big
  intro A eq
  have high : 130 < A.Hc.h-1 := by omega
  have large : 3*130^2 < (A.Hc.h-1)^2 :=
    lt_of_lt_of_le (by decide : 3*130^2 < 299^2) (Nat.pow_le_pow_left (by omega) _)
  obtain ⟨V,g,pol,connV,sep,small,gr⟩ := findingRuralCompassWithApex_aux_groups A high large (hc A eq)
  obtain ⟨n,tag,bijection,free⟩ := findingRuralCompassWithApex_aux_tags V g sep
  let Y (i : Fin n) := tag ⁻¹' {some i}
  have few (i) : conn V (Y i) ≤ 2 := by
    obtain ⟨S,hs,sub,comp⟩ := findingRuralCompassWithApex_aux_cell (bijection.1 (Set.mem_univ i))
    apply (findingRuralCompassWithApex_aux_pieceBound V sub comp).trans
    have order := (small S hs).1
    rcases pol with a|a
    · rwa [a]
    rwa [a,conn_eq,dual_eq,Shared.Binary.cutOrder_dual,← conn_eq]
  choose d π rel using fun i ↦ findingRuralCompassWithApex_aux_device V (Y i) (few i)
  let J := {x // tag x = none} ⊕ (Σ i, ↥(d i).marks)
  let D : Compression A.R J := ⟨n,tag,d,Equiv.refl _⟩
  let _ (i : Fin n) : Fintype ↥(d i).marks :=
    Fintype.ofInjective (fun z : (d i).marks ↦ (z.val : (Fin 2 → ZMod 2) → ZMod 2))
      (DFunLike.coe_injective.comp Subtype.val_injective)
  let _ : Fintype J := by unfold J; infer_instance
  exact ⟨⟨V,pol,connV,⟨high,large⟩,g,sep,small,gr,J,D,bijection,free,π,rel,findingRuralCompassWithApex_aux_bar V D π,
    fun _ ↦ Iff.rfl⟩⟩

end

section

open Set
open PlaneWall (sites links coord)

variable {X : Type} {Γ : PlaneWall.Graph U X} {K' : PlaneWall.Wall Γ}
  {e : E ↪ X} {H : Wall G r}

private theorem findingRuralCompassWithApex_aux_route (R : findingRuralCompassWithApex_aux_partial H (Equiv.refl U) e K')
    (i : ↥(H.omittedᶜ)) : apexCompasses_aux_pair i.val ∈ links K'.h \ K'.omitted := by
  rw [R.size,R.omitted]
  refine ⟨apexCompasses_aux_linkMem _,?_⟩
  rintro ⟨j,hj,h⟩
  have eq : j = i.val := Subtype.ext (Prod.ext
    (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))
  exact i.property (eq ▸ hj)

private theorem findingRuralCompassWithApex_aux_unroute (R : findingRuralCompassWithApex_aux_partial H (Equiv.refl U) e K')
    {l} (hl : l ∈ links K'.h \ K'.omitted) :
    ∃ i : ↥(H.omittedᶜ), apexCompasses_aux_pair i.val = l := by
  rw [R.size,R.omitted] at hl
  exact findingRuralCompassWithApex_aux_partialIndex hl

private theorem findingRuralCompassWithApex_aux_wall (whole : H.whole) (e : E ↪ X) :
    ∃ (Γ : PlaneWall.Graph U X) (K' : PlaneWall.Wall Γ),
      findingRuralCompassWithApex_aux_partial H (Equiv.refl U) e K' ∧
      K'.edges = range e ∧ K'.vertices = univ ∧ PlaneWall.Linked Γ K'.edges K'.vertices ∧
      (∀ j, Γ (e j) false = G.tail j) ∧ ∀ j, Γ (e j) true = G.head j := by
  have hr := H.order
  let a : Point r := ⟨(2,1),by simp only [ne_eq,Prod.mk.injEq]; omega⟩
  let b : Point r := ⟨(3,1),by simp only [ne_eq,Prod.mk.injEq]; omega⟩
  let Γ : PlaneWall.Graph U X := extend e (fun j t ↦ if t then G.head j else G.tail j)
    (fun _ _ ↦ H.vertex a)
  have ends (j) : Γ (e j) = fun t ↦ if t then G.head j else G.tail j :=
    e.injective.extend_apply _ _ _
  have tail (j) : Γ (e j) false = G.tail j := congrFun (ends j) false
  have head (j) : Γ (e j) true = G.head j := congrFun (ends j) true
  obtain ⟨P,⟨ha,hb⟩,_⟩ := findingRuralCompassWithApex_aux_path (whole.2.2.2 (H.vertex a) trivial (H.vertex b) trivial)
  have len : 0 < P.len := by
    by_contra! he
    have bad := ha.symm.trans ((congrArg P.v (show 0 = Fin.last P.len by
      apply Fin.ext; simp; omega)).trans hb)
    exact absurd (congrArg Subtype.val (H.vertex.injective bad)) (by simp [a,b])
  have step (j : E) : ∃ i, j ∈ range (H.route i).e :=
    mem_iUnion.mp (show j ∈ H.steps by rw [whole.2.1]; trivial)
  obtain ⟨i,_⟩ := step (P.e ⟨0,len⟩)
  obtain ⟨K',R⟩ := findingRuralCompassWithApex_aux_any (Γ := Γ) H (Equiv.refl U) e tail head i
  have edges : K'.edges = range e := by
    ext x
    constructor
    · intro h
      obtain ⟨l,_,hl,j,hj,rfl⟩ := mem_iUnion₂.mp h
      obtain ⟨m,rfl⟩ := findingRuralCompassWithApex_aux_unroute R hl
      rw [R.len] at hj
      exact ⟨_,(R.step m ⟨j,hj⟩).symm⟩
    rintro ⟨j,rfl⟩
    obtain ⟨m,k,rfl⟩ := step j
    exact mem_iUnion₂.mpr ⟨_,(findingRuralCompassWithApex_aux_route R m).1,findingRuralCompassWithApex_aux_route R m,k.val,
      (R.len m).symm ▸ k.isLt,R.step m k⟩
  have vertices : K'.vertices = univ := by
    apply eq_univ_of_forall
    intro x
    have hx : x ∈ H.vertices := by rw [whole.1]; trivial
    rcases hx with ⟨j,rfl⟩|hx
    · exact .inl ⟨_,R.size.symm ▸ apexCompasses_aux_site j,R.orig j⟩
    obtain ⟨m,⟨k,rfl⟩,hk⟩ := mem_iUnion.mp hx
    have lt : k.val < (H.route m).len := by
      by_contra! bad
      exact hk (.inr (congrArg (H.route m).v (Fin.ext (show k.val = (H.route m).len by omega))))
    right
    rw [edges]
    let j : Fin (H.route m).len := ⟨k.val,lt⟩
    have h : j.castSucc = k := Fin.ext rfl
    refine mem_iUnion₂.mpr ⟨_,mem_range_self ((H.route m).e j),?_⟩
    rcases (H.route m).step j with ⟨s,_⟩|⟨_,s⟩
    · exact ⟨false, (tail _).trans (s.trans (congrArg _ h))⟩
    exact ⟨true, (head _).trans (s.trans (congrArg _ h))⟩
  refine ⟨Γ,K',R,edges,vertices,?_,tail,head⟩
  rw [vertices,edges]
  refine ⟨whole.2.2.1,fun x hx y hy ↦ ⟨hx,hy,?_⟩⟩
  refine Relation.ReflTransGen.mono ?_ _ _ (whole.2.2.2 x hx y hy).2.2
  rintro u v ⟨hu,hv,j,_,hj⟩
  refine ⟨hu,hv,_,mem_range_self j,?_⟩
  rcases hj with ⟨s,t⟩|⟨s,t⟩
  · exact ⟨false,(tail _).trans s,(head _).trans t⟩
  exact ⟨true,(head _).trans t,(tail _).trans s⟩

private theorem findingRuralCompassWithApex_aux_owns (R : findingRuralCompassWithApex_aux_partial H (Equiv.refl U) e K')
    {u : U} {x : PlaneWall.Point} (h : u ∈ K'.owns x) :
    ∃ i : Point r, i.val = x ∧ H.owns i u := by
  rcases h with ⟨hx,he|⟨l,hl,rfl,j,hj,lt,rfl⟩⟩
  · rw [R.size] at hx
    obtain ⟨i,rfl⟩ := findingRuralCompassWithApex_aux_orig hx
    exact ⟨i,rfl,.inl (he.trans (R.orig i))⟩
  obtain ⟨i,rfl⟩ := findingRuralCompassWithApex_aux_unroute R hl
  rw [R.len] at lt
  exact ⟨_,rfl,.inr ⟨i,rfl,(R.node i ⟨j,by omega⟩).symm ▸ findingRuralCompassWithApex_aux_mid _ j hj lt⟩⟩

end

section

open Set
open PlaneWall (sites links coord parts squareLabels)
open Shared.Replication (copies)

variable {X : Type} [Fintype X] [Fintype E] [Fintype F] [Fintype U]
  {Γ : PlaneWall.Graph U X} {K' : PlaneWall.Wall Γ}
  {H : Wall G r} {α b p : ℕ}

private def findingRuralCompassWithApex_aux_baseEdge (l : E ⊕ F ≃ X) : E ↪ X :=
  ⟨fun j ↦ l (.inl j),l.injective.comp Sum.inl_injective⟩

private def findingRuralCompassWithApex_aux_ext (l : E ⊕ F ≃ X) : Bits F →ₗ[ZMod 2] Bits X :=
  (read (ZMod 2) l.symm).comp (LinearMap.pi (Sum.elim (fun _ ↦ 0) LinearMap.proj))

omit [Fintype X] [Fintype E] [Fintype F] in
private theorem findingRuralCompassWithApex_aux_left (l : E ⊕ F ≃ X) (z : Bits F) (i : E) :
    findingRuralCompassWithApex_aux_ext l z (l (.inl i)) = 0 := by
  change Sum.elim (fun _ ↦ (0 : Bits F →ₗ[ZMod 2] ZMod 2)) LinearMap.proj
    (l.symm (l (.inl i))) z = 0
  rw [l.symm_apply_apply]; rfl

omit [Fintype X] [Fintype E] [Fintype F] in
private theorem findingRuralCompassWithApex_aux_right (l : E ⊕ F ≃ X) (z : Bits F) (i : F) :
    findingRuralCompassWithApex_aux_ext l z (l (.inr i)) = z i := by
  change Sum.elim (fun _ ↦ (0 : Bits F →ₗ[ZMod 2] ZMod 2)) LinearMap.proj
    (l.symm (l (.inr i))) z = z i
  rw [l.symm_apply_apply]; rfl

private theorem findingRuralCompassWithApex_aux_dot (l : E ⊕ F ≃ X) (x : Bits X) (z : Bits F) :
    x ⬝ᵥ findingRuralCompassWithApex_aux_ext l z = (fun i ↦ x (l (.inr i))) ⬝ᵥ z := by
  unfold dotProduct
  rw [← Equiv.sum_comp l, Fintype.sum_sum_type]
  simp only [findingRuralCompassWithApex_aux_left,findingRuralCompassWithApex_aux_right,mul_zero,Finset.sum_const_zero,zero_add]

omit [Fintype X] [Fintype E] [Fintype F] in
private theorem findingRuralCompassWithApex_aux_charge (l : E ⊕ F ≃ X) (A : Readings (ZMod 2) U F) :
    ∃ P : Bits X →ₗ[ZMod 2] Bits U, ∀ z : A.T, P (findingRuralCompassWithApex_aux_ext l z.val) = A.P z := by
  let f := (findingRuralCompassWithApex_aux_ext l).comp A.T.subtype
  have inj : Injective f := by
    intro a b he
    apply Subtype.ext
    funext j
    exact (findingRuralCompassWithApex_aux_right l a.val j).symm.trans ((congrFun he _).trans (findingRuralCompassWithApex_aux_right l b.val j))
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨A.P.comp g,fun z ↦ congrArg A.P ?_⟩
  exact DFunLike.congr_fun hg z

private theorem findingRuralCompassWithApex_aux_readings (l : E ⊕ F ≃ X) (A : Readings (ZMod 2) U F)
    (W : BinarySpace (E ⊕ F)) (att : Attached G A W)
    (P : Bits X →ₗ[ZMod 2] Bits U) (hP : ∀ z : A.T, P (findingRuralCompassWithApex_aux_ext l z.val) = A.P z)
    (tail : ∀ j, Γ (l (.inl j)) false = G.tail j)
    (head : ∀ j, Γ (l (.inl j)) true = G.head j) (x : Bits X) :
    x ∈ copies W l.symm ↔ ∃ a, EqOn x (PlaneWall.gradient Γ a) (range (findingRuralCompassWithApex_aux_baseEdge l)) ∧
      ∀ z ∈ A.T.map (findingRuralCompassWithApex_aux_ext l), x ⬝ᵥ z = a ⬝ᵥ P z := by
  have mem : x ∈ copies W l.symm ↔ read (ZMod 2) l x ∈ W := by
    constructor
    · rintro ⟨y,hy,rfl⟩
      have eq : read (ZMod 2) l (Shared.Replication.read (ZMod 2) l.symm y) = y :=
        funext fun j ↦ congrArg y (l.symm_apply_apply j)
      rw [eq]
      exact hy
    exact fun h ↦ ⟨_,h,funext fun j ↦ congrArg x (l.apply_symm_apply j)⟩
  rw [mem,att.2]
  apply exists_congr
  intro a
  apply and_congr
  · constructor
    · rintro ha _ ⟨j,rfl⟩
      change x (l (.inl j)) = a (Γ (l (.inl j)) true) - a (Γ (l (.inl j)) false)
      rw [tail,head]
      exact congrFun ha j
    intro ha
    funext j
    have eq := ha (mem_range_self j)
    change x (l (.inl j)) = a (Γ (l (.inl j)) true) - a (Γ (l (.inl j)) false) at eq
    rw [tail,head] at eq
    exact eq
  constructor
  · rintro h _ ⟨z,hz,rfl⟩
    rw [findingRuralCompassWithApex_aux_dot,hP ⟨z,hz⟩]
    exact h ⟨z,hz⟩
  intro h z
  have eq := h _ ⟨z.val,z.property,rfl⟩
  rw [findingRuralCompassWithApex_aux_dot,hP z] at eq
  exact eq

end

section

open Set
open PlaneWall (sites links coord parts squareLabels)

variable {X : Type} {Γ : PlaneWall.Graph U X} {K' : PlaneWall.Wall Γ}
  {H : Wall G r} {α b p : ℕ}

private theorem findingRuralCompassWithApex_aux_refine (l : E ⊕ F ≃ X) {T : BinarySpace F} {Q : Set (Set F)}
    (split : Parts T Q) (edges : K'.edges = range (findingRuralCompassWithApex_aux_baseEdge l))
    {B} (hB : B ∈ parts K' (T.map (findingRuralCompassWithApex_aux_ext l))) :
    ∃ q ∈ Q, B ⊆ (fun j ↦ l (.inr j)) '' q := by
  obtain ⟨x,hx⟩ := hB.2.1
  obtain ⟨s,rfl⟩ := l.surjective x
  cases s with
  | inl j => exact False.elim (hB.1 hx (by rw [edges]; exact mem_range_self j))
  | inr j =>
    obtain ⟨q,⟨hq,hj⟩,_⟩ := split.2.1 j
    let Z := (fun j ↦ l (.inr j)) '' q
    have closed (y) (hy : y ∈ T.map (findingRuralCompassWithApex_aux_ext l)) : Z.indicator y ∈ T.map (findingRuralCompassWithApex_aux_ext l) := by
      obtain ⟨z,hz,rfl⟩ := hy
      refine ⟨q.indicator z,split.2.2 q hq z hz,?_⟩
      funext x
      obtain ⟨s,rfl⟩ := l.surjective x
      cases s with
      | inl i => simp [Z,indicator,findingRuralCompassWithApex_aux_left]
      | inr i => simp [Z,indicator,findingRuralCompassWithApex_aux_right]
    have eq := hB.2.2.2 (B ∩ Z) inter_subset_left ⟨_,hx,j,hj,rfl⟩ (by
      intro y hy
      rw [← indicator_indicator]
      exact hB.2.2.1 _ (closed y hy))
    exact ⟨q,hq,fun x h ↦ (show x ∈ B ∩ Z from eq.symm ▸ h).2⟩

private theorem findingRuralCompassWithApex_aux_active [Fintype U] {l : E ⊕ F ≃ X}
    (R : findingRuralCompassWithApex_aux_partial H (Equiv.refl U) (findingRuralCompassWithApex_aux_baseEdge l) K')
    (A : Readings (ZMod 2) U F) (P : Bits X →ₗ[ZMod 2] Bits U)
    (hP : ∀ z : A.T, P (findingRuralCompassWithApex_aux_ext l z.val) = A.P z)
    {B : Set X} {q} (sub : B ⊆ (fun j ↦ l (.inr j)) '' q) {Z : Set U} {x}
    (h : x ∈ PlaneWall.active K' (A.T.map (findingRuralCompassWithApex_aux_ext l)) P B Z) :
    ∃ i : Point r, i.val = x ∧ i ∈ active H A.P q Z := by
  obtain ⟨_,u,hu,⟨_,⟨z,hz,rfl⟩,hs,ne⟩,off⟩ := h
  obtain ⟨i,hi,owns⟩ := findingRuralCompassWithApex_aux_owns R hu
  refine ⟨i,hi,u,off,owns,⟨z,hz⟩,?_,?_⟩
  · intro j hj
    obtain ⟨m,hm,eq⟩ := sub (hs (show l (.inr j) ∈ support (findingRuralCompassWithApex_aux_ext l z) by
      rw [mem_support,findingRuralCompassWithApex_aux_right]; exact hj))
    exact Sum.inr.inj (l.injective eq) ▸ hm
  rw [hP ⟨z,hz⟩] at ne
  exact ne

private theorem findingRuralCompassWithApex_aux_coord {x y : Point r} (d : wallDist x y ≤ α) :
    ‖coord x.val - coord y.val‖ ≤ (α : ℝ) := by
  simp only [wallDist,Nat.dist,max_le_iff] at d
  simp only [coord,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_le_iff,abs_le,
    neg_le_sub_iff_le_add,sub_le_iff_le_add]
  norm_cast
  omega

private theorem findingRuralCompassWithApex_aux_position {x : Point r} (h : x ∈ central r 100) :
    ‖coord x.val - ((r : ℝ), (r : ℝ)/2)‖ ≤ (r : ℝ)/100 := by
  simp only [central,mem_ofPred_eq,Nat.dist] at h
  have a : 100 * (x.val.1 : ℝ) ≤ 101*r := by norm_cast; omega
  have b : 99*(r : ℝ) ≤ 100 * x.val.1 := by norm_cast; omega
  have c : 100 * (x.val.2 : ℝ) ≤ 51*r := by norm_cast; omega
  have d : 49*(r : ℝ) ≤ 100 * x.val.2 := by norm_cast; omega
  simp only [coord,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_le_iff,abs_le]
  constructor <;> constructor <;> linarith

end

section

open Set
open PlaneWall (sites links coord parts squareLabels NoClique)
open Shared

variable {X : Type} {α b p : ℕ}

/-- The input data on the original ground set, after splitting the parts. -/
private structure findingRuralCompassWithApex_aux_base (p b α r n : ℕ) {X : Type} [Fintype X] (V : BinarySpace X) where
  U : Type
  [fin : Fintype U]
  Γ : PlaneWall.Graph U X
  H : PlaneWall.Wall Γ
  order : H.h = r
  vertices : H.vertices = univ
  few : H.omitted.ncard ≤ α
  connected : PlaneWall.Linked Γ H.edges H.vertices
  exclusion : NoClique V p ∧ NoClique (dual V) p
  T : BinarySpace X
  off : ∀ z ∈ T, support z ⊆ H.edgesᶜ
  P : Bits X →ₗ[ZMod 2] Bits U
  even : ∀ z ∈ T, ∑ v, P z v = 0
  Att : BinarySpace X
  readings : ∀ x, x ∈ Att ↔ ∃ a, EqOn x (PlaneWall.gradient Γ a) H.edges ∧
    ∀ z ∈ T, x ⬝ᵥ z = a ⬝ᵥ P z
  close : dist V Att ≤ b
  S : Set PlaneWall.Point
  square : PlaneWall.Square H.h n S
  position : ∀ u ∈ S, ‖coord u - ((H.h : ℝ), (H.h : ℝ)/2)‖ ≤ (H.h : ℝ)/100
  avoids : ∀ l ∈ H.omitted, l.1 ∉ S ∧ l.2 ∉ S
  o : PlaneWall.Point
  corner : o ∈ sites H.h ∧ ∃ j, ‖coord o - coord (PlaneWall.corners H.h j)‖ ≤ (α : ℝ)
  diameter : ∀ B ∈ parts H T, (PlaneWall.active H T P B ∅ ∩ S).Nonempty →
    ∀ u ∈ PlaneWall.active H T P B {H.vertex o}, ∀ v ∈ PlaneWall.active H T P B {H.vertex o},
      ‖coord u - coord v‖ ≤ (α : ℝ)
  regular : Regular (proj Att (squareLabels H T P S))

open scoped ApexInput

/-- Data preserved when splitting the supplied parts and changing labels to X. -/
private structure findingRuralCompassWithApex_aux_matches [Fintype X] {V : BinarySpace X}
    (D : ApexInput V b α r n) (B : findingRuralCompassWithApex_aux_base p b α r n V) : Prop where
  vertices : B.U = D.U
  omitted : B.H.omitted = apexCompasses_aux_pair '' D.H.omitted
  original : ∀ u : Point r, HEq (B.H.vertex u.val) (D.H.vertex u)
  ends : ∀ e, HEq (B.Γ (D.label (.inl e)))
    (fun b : Bool ↦ if b then D.G.head e else D.G.tail e)
  routes : ∀ i : ↥(D.H.omittedᶜ),
    let l := apexCompasses_aux_pair i.val
    let path := D.H.route i
    B.H.length l = path.len ∧
      (∀ j : Fin (path.len + 1), HEq (B.H.atStep l j.val) (path.v j)) ∧
      ∀ j : Fin path.len, HEq (B.H.edge l j.val) (D.label (.inl (path.e j)))
  attached : B.Att = D.W.map (read (ZMod 2) D.label.symm)
  tests : B.T = D.R.T.map D.zeroExtend
  readings : ∀ z : D.R.T, HEq (B.P (D.zeroExtend z.val)) (D.R.P z)
  grounded : B.o = D.v.val
  refines : ∀ M ∈ parts B.H B.T, ∃ q ∈ D.Q, M ⊆ (fun j ↦ D.label (.inr j)) '' q
  square : B.S = Subtype.val '' D.S.points

private theorem findingRuralCompassWithApex_aux_input [Fintype X] {V : BinarySpace X}
    (hc : excludes V p ∧ excludes (dual V) p) (src : ApexInput V b α r n) :
    ∃ B, findingRuralCompassWithApex_aux_matches (p := p) src B := by
  obtain @⟨U,E,F,fU,fE,fF,G,H,l,A,W,Q,S,v,whole,few,att,near,split,size,cent,avoid,
    corner,regular⟩ := src
  obtain ⟨c,hc',dist'⟩ := corner
  obtain ⟨diam,reg⟩ := regular
  obtain ⟨Γ,K',R,edges,verts,conn,tail,head⟩ := findingRuralCompassWithApex_aux_wall whole (findingRuralCompassWithApex_aux_baseEdge l)
  obtain ⟨P,hP⟩ := findingRuralCompassWithApex_aux_charge l A
  let D := A.T.map (findingRuralCompassWithApex_aux_ext l)
  let S' : Set PlaneWall.Point := Subtype.val '' S.points
  have meet {B : Set X} {q : Set F} (sub : B ⊆ (fun j ↦ l (.inr j)) '' q)
      (hit : (PlaneWall.active K' D P B ∅ ∩ S').Nonempty) :
      (active H A.P q ∅ ∩ S.points).Nonempty := by
    obtain ⟨_,hu,i,hi,rfl⟩ := hit
    obtain ⟨j,hj,act⟩ := findingRuralCompassWithApex_aux_active R A P hP sub hu
    exact ⟨j,act,(show j = i from Subtype.ext hj).symm ▸ hi⟩
  refine ⟨⟨U,Γ,K',R.size,verts,?_,conn,⟨hc.1 (fun _ ↦ false),hc.2 (fun _ ↦ false)⟩,
    D,?_,P,?_,Replication.copies W l.symm,?_,?_,S',?_,?_,?_,v.val,?_,?_,?_⟩,?_⟩
  · rw [R.omitted]
    have inj : Injective (apexCompasses_aux_pair (h := r)) := fun _ _ h ↦ Subtype.ext (Prod.ext
      (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))
    rw [ncard_image_of_injective _ inj]
    exact few
  · rintro _ ⟨z,hz,rfl⟩ x hx he
    rw [edges] at he
    obtain ⟨j,rfl⟩ := he
    exact hx (findingRuralCompassWithApex_aux_left l z j)
  · rintro _ ⟨z,hz,rfl⟩
    rw [hP ⟨z,hz⟩]
    exact A.zeroSum _
  · rw [edges]
    exact findingRuralCompassWithApex_aux_readings l A W att P hP tail head
  · have cost := (Binary.distance_map_le _ _ (Replication.read (ZMod 2) l.symm)).trans near
    change Binary.distance (Replication.copies (Replication.copies V l) l.symm) _ ≤ b at cost
    rw [Replication.copies_leftInverse _ l.apply_symm_apply] at cost
    exact cost
  · rw [R.size,← size]
    refine ⟨(S.x,S.y),S.fits.1,S.fits.2.2.1,S.fits.2.1,S.fits.2.2.2,?_⟩
    ext x
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨apexCompasses_aux_site i,hi⟩
    rintro ⟨h,hx⟩
    obtain ⟨i,rfl⟩ := findingRuralCompassWithApex_aux_orig h
    exact ⟨i,hx,rfl⟩
  · rintro _ ⟨i,hi,rfl⟩
    rw [R.size]
    exact findingRuralCompassWithApex_aux_position (cent hi)
  · rw [R.omitted]
    rintro _ ⟨j,hj,rfl⟩
    constructor
    · rintro ⟨i,hi,eq⟩
      exact (avoid j hj).1 ((show i = j.val.1 from Subtype.ext eq) ▸ hi)
    rintro ⟨i,hi,eq⟩
    exact (avoid j hj).2 ((show i = j.val.2 from Subtype.ext eq) ▸ hi)
  · rw [R.size]
    refine ⟨apexCompasses_aux_site _,?_⟩
    have h := findingRuralCompassWithApex_aux_coord dist'
    rcases hc' with a|a|a|a
    · rw [a] at h
      exact ⟨0,h⟩
    · rw [a] at h
      exact ⟨1,h⟩
    · refine ⟨3,?_⟩
      simp only [a,Nat.even_iff] at h
      exact h
    refine ⟨2,?_⟩
    simp only [a,Nat.even_iff] at h
    exact h
  · intro B hB hit x hx y hy
    obtain ⟨q,hq,sub⟩ := findingRuralCompassWithApex_aux_refine l split edges hB
    rw [R.orig] at hx hy
    obtain ⟨i,rfl,hi⟩ := findingRuralCompassWithApex_aux_active R A P hP sub hx
    obtain ⟨j,rfl,hj⟩ := findingRuralCompassWithApex_aux_active R A P hP sub hy
    exact findingRuralCompassWithApex_aux_coord (diam q hq (meet sub hit) i hi j hj)
  · apply findingRuralCompassWithApex_aux_regular _ _ (regularPatches_aux_regular l.symm W _ ((regular_iff _).mp reg))
    intro x hx
    change l.symm x ∈ patchElements H A.P Q S
    rcases hx with h|h
    · obtain ⟨m,⟨_,i,hi,eq⟩,hm,j,hj,rfl⟩ := mem_iUnion₂.mp h
      obtain ⟨k,rfl⟩ := findingRuralCompassWithApex_aux_unroute R hm
      rw [R.len] at hj
      have hl : K'.edge (apexCompasses_aux_pair k.val) j = l (.inl ((H.route k).e ⟨j,hj⟩)) :=
        R.step k ⟨j,hj⟩
      rw [hl,l.symm_apply_apply]
      exact .inl ⟨k,(show i = k.val.val.1 from Subtype.ext eq) ▸ hi,_,mem_range_self _,rfl⟩
    obtain ⟨B,⟨hB,hit⟩,hx⟩ := h
    obtain ⟨q,hq,sub⟩ := findingRuralCompassWithApex_aux_refine l split edges hB
    obtain ⟨j,hj,rfl⟩ := sub hx
    exact .inr ⟨q,hq,meet sub hit,j,hj,(l.symm_apply_apply _).symm⟩
  refine ⟨rfl,R.omitted,fun u ↦ heq_of_eq (R.orig u),?_,?_,rfl,rfl,
    fun z ↦ heq_of_eq (hP z),rfl,fun _ h ↦ findingRuralCompassWithApex_aux_refine l split edges h,rfl⟩
  · intro e
    apply heq_of_eq
    funext b
    cases b
    · exact tail e
    exact head e
  intro i
  exact ⟨R.len i,fun j ↦ heq_of_eq (R.node i j),fun j ↦ heq_of_eq (R.step i j)⟩

end

section

open Set
open PlaneWall (sites links coord Subwall box center)

variable {Γ : PlaneWall.Graph U E} {H : PlaneWall.Wall Γ} {d : PlaneWall.Point}

private theorem findingRuralCompassWithApex_aux_insert (h : ℕ) (hh : 2 ≤ h)
    (even : Even d.1 ∧ Even d.2)
    (fits : d.1 + 2*h ≤ 2*H.h ∧ d.2 + h ≤ H.h)
    (inside : ∀ u ∈ sites h, d + u ∈ sites H.h)
    (clear : ∀ l ∈ links h, (d + l.1,d + l.2) ∉ H.omitted) :
    ∃ K, Subwall K H d ∧ K.h = h := by
  let f (l : PlaneWall.Point × PlaneWall.Point) := (d + l.1,d + l.2)
  have fi : Injective f := fun _ _ eq ↦ Prod.ext
    (add_left_cancel (congrArg Prod.fst eq)) (add_left_cancel (congrArg Prod.snd eq))
  have shift {l} (hl : l ∈ links h) : f l ∈ links H.h \ H.omitted := by
    refine ⟨⟨inside _ hl.1,inside _ hl.2.1,?_⟩,clear _ hl⟩
    rcases hl.2.2 with he|⟨he,ho⟩
    · left
      simp [f,he,Prod.ext_iff,Nat.add_assoc]
    right
    refine ⟨by simp [f,he,Prod.ext_iff,Nat.add_assoc],?_⟩
    obtain ⟨a,b⟩ := even
    simp only [Nat.even_iff] at a b
    rw [Nat.odd_iff] at ho ⊢
    simp only [f,Prod.fst_add,Prod.snd_add]
    omega
  refine ⟨⟨h,hh,∅,empty_subset _,fun u ↦ H.vertex (d+u),?_,H.length ∘ f,H.atStep ∘ f,
    H.edge ∘ f,fun l hl ↦ H.positive _ (shift hl.1),
    fun l hl ↦ H.start _ (shift hl.1),fun l hl ↦ H.finish _ (shift hl.1),
    ?_,?_,?_,fun l hl ↦ H.incident _ (shift hl.1)⟩,
    ⟨rfl,even.1,even.2,fits.1,fits.2,fun _ _ ↦ rfl,fun l hl ↦
      ⟨clear l hl,rfl,fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩⟩,rfl⟩
  · exact fun _ hx _ hy eq ↦ add_left_cancel (H.distinct (inside _ hx) (inside _ hy) eq)
  · rintro l hl i hi hi' ⟨u,hu,he⟩
    exact H.fresh _ (shift hl.1) i hi hi' ⟨_,inside u hu,he⟩
  · rintro ⟨l,i⟩ ⟨hl,hi,hi'⟩ ⟨m,j⟩ ⟨hm,hj,hj'⟩ he
    have eq : (f l,i) = (f m,j) := by
      apply H.privateVertices
      · exact ⟨shift hl.1,hi,hi'⟩
      · exact ⟨shift hm.1,hj,hj'⟩
      exact he
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    exact Prod.ext (fi a) b
  rintro ⟨l,i⟩ ⟨hl,hi⟩ ⟨m,j⟩ ⟨hm,hj⟩ he
  have eq : (f l,i) = (f m,j) := by
    apply H.privateEdges
    · exact ⟨shift hl.1,hi⟩
    · exact ⟨shift hm.1,hj⟩
    exact he
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  exact Prod.ext (fi a) b

private theorem findingRuralCompassWithApex_aux_margin {S : Set PlaneWall.Point} (sq : PlaneWall.Square H.h n S)
    (avoid : ∀ l ∈ H.omitted, l.1 ∉ S ∧ l.2 ∉ S) (large : 32 ≤ n) :
    ∃ (K : PlaneWall.Wall Γ) (d : PlaneWall.Point), Subwall K H d ∧ K.h = n / 4 ∧
      ∀ u ∈ Icc (1,1) (2*K.h,K.h), d + u ∈ S ∧
        ∀ v ∈ sites H.h \ S, (n : ℝ)/8 ≤ ‖coord (d+u) - coord v‖ := by
  obtain ⟨a,hx,hy,hx',hy',rfl⟩ := sq
  let d : PlaneWall.Point := (2*((a.1+n/4)/2),2*((a.2+n/4)/2))
  have room (u : PlaneWall.Point) (hu : u ∈ Icc (1,1) (2*(n/4),n/4)) :
      a.1+n/4 ≤ (d+u).1 ∧ (d+u).1+n/4 ≤ a.1+n ∧
      a.2+n/4 ≤ (d+u).2 ∧ (d+u).2+n/4 ≤ a.2+n := by
    obtain ⟨⟨j,k⟩,l,m⟩ := hu
    simp only [d,Prod.fst_add,Prod.snd_add]
    omega
  have inside (u) (hu : u ∈ Icc (1,1) (2*(n/4),n/4)) :
      d+u ∈ sites H.h ∧ a.1 ≤ (d+u).1 ∧ (d+u).1 < a.1+n ∧
      a.2 ≤ (d+u).2 ∧ (d+u).2 < a.2+n := by
    have ok := room u hu
    simp only [sites,mem_ofPred_eq,ne_eq,Prod.ext_iff]
    omega
  have sit {u} (hu : u ∈ sites (n/4)) : u ∈ Icc (1,1) (2*(n/4),n/4) :=
    ⟨⟨hu.1,hu.2.2.1⟩,hu.2.1,hu.2.2.2.1⟩
  obtain ⟨K,sub,eq⟩ := findingRuralCompassWithApex_aux_insert (H := H) (d := d) (n/4) (by omega)
    ⟨even_two_mul _,even_two_mul _⟩ (by dsimp [d]; omega)
    (fun _ h ↦ (inside _ (sit h)).1) (fun _ hl bad ↦ (avoid _ bad).1 (inside _ (sit hl.1)))
  refine ⟨K,d,sub,eq,?_⟩
  rw [eq]
  intro u hu
  refine ⟨inside u hu,?_⟩
  rintro v ⟨hv,out⟩
  have h := room u hu
  have part : 8 * ((n/4:ℕ):ℝ) ≥ (n : ℝ) := by
    have g : n ≤ 8*(n/4) := by omega
    exact_mod_cast g
  by_contra! lt
  simp only [Prod.norm_def,coord,Prod.fst_sub,Prod.snd_sub,max_lt_iff,Real.norm_eq_abs,abs_lt] at lt
  have diff (x y : ℕ) (h : -(n:ℝ)/8 < (x:ℝ)-y ∧ (x:ℝ)-y < n/8) :
      x < y+n/4 ∧ y < x+n/4 := by
    have h₁ : (x:ℝ) < (y:ℝ) + ((n/4:ℕ):ℝ) := by linarith
    have h₂ : (y:ℝ) < (x:ℝ) + ((n/4:ℕ):ℝ) := by linarith
    exact_mod_cast And.intro h₁ h₂
  have x := diff (d+u).1 v.1 (by constructor <;> linarith [lt.1.1,lt.1.2])
  have y := diff (d+u).2 v.2 (by constructor <;> linarith [lt.2.1,lt.2.2])
  exact out ⟨hv,by omega⟩

end

section

open Set
open PlaneWall (sites links coord Subwall box center)

variable {Γ : PlaneWall.Graph U E} {H K' : PlaneWall.Wall Γ} {d : PlaneWall.Point}

private theorem findingRuralCompassWithApex_aux_fresh {o} (ho : o ∈ sites H.h) {x} (h : H.vertex o ∈ H.owns x) :
    x = o := by
  rcases h with ⟨hx,eq|⟨l,hl,_,i,hi,lt,he⟩⟩
  · exact H.distinct hx ho eq.symm
  exact False.elim (H.fresh _ hl _ hi lt ⟨o,ho,he.symm⟩)

private theorem findingRuralCompassWithApex_aux_owned {v x} (h : v ∈ H.owns x) : v ∈ H.vertices := by
  rcases h with ⟨hx,eq|⟨l,hl,_,i,_,hi,rfl⟩⟩
  · exact .inl ⟨x,hx,eq.symm⟩
  obtain ⟨c,hc,_⟩ := H.incident _ hl _ hi
  exact .inr (mem_iUnion₂.mpr ⟨_,mem_iUnion₂.mpr ⟨_,hl.1,hl,i,hi,rfl⟩,c,hc⟩)

private theorem findingRuralCompassWithApex_aux_stays (sub : Subwall K' H d) {u : PlaneWall.Point}
    (inside : 2 < u.1 ∧ u.1+1 < 2*K'.h ∧ 1 < u.2 ∧ u.2 < K'.h)
    {v} (h : v ∈ H.owns (d+u)) : v ∈ K'.vertices := by
  have hu : u ∈ sites K'.h := by simp only [sites,mem_ofPred_eq,ne_eq,Prod.ext_iff]; omega
  apply findingRuralCompassWithApex_aux_owned (x := u)
  refine ⟨hu,?_⟩
  rcases h.2 with eq|⟨l,hl,eq,i,pos,lt,atv⟩
  · exact .inl (eq.trans (sub.2.2.2.2.2.1 _ hu).symm)
  obtain ⟨m,hm,rfl⟩ := findingRuralCompassWithApex_aux_pull sub inside hl.1 (.inl eq.symm)
  obtain ⟨_,len,nodes,_⟩ := sub.2.2.2.2.2.2 m hm
  have hi : i < K'.length m := len.symm ▸ lt
  exact .inr ⟨m,⟨hm,by simp [sub.1]⟩,add_left_cancel eq,i,pos,hi,(nodes _ hi.le).trans atv⟩

end

section

open Set
open PlaneWall (sites links coord Subwall box center parts Central)

variable {Γ : PlaneWall.Graph U E} {H K' : PlaneWall.Wall Γ} {d : PlaneWall.Point}
  {X : Type} [Fintype X] {V : BinarySpace X} {p b α : ℕ}

private theorem findingRuralCompassWithApex_aux_out (B : findingRuralCompassWithApex_aux_base p b α r n V) (large : 4*α+32 ≤ r) :
    B.o ∉ B.S := by
  intro ho
  have h := B.position _ ho
  obtain ⟨j,hj⟩ := B.corner.2
  rw [B.order] at h hj
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_le_iff,abs_le] at h hj
  have high : 4*(α:ℝ)+32 ≤ r := by exact_mod_cast large
  have y := h.2
  have z := hj.2
  fin_cases j <;> simp [PlaneWall.corners,coord] at y z <;> linarith

/-- A subsquare with at least three sites per side has a column avoiding the two
missing corners. Its first and last rows bound its side by that of the ambient square. -/
private theorem findingRuralCompassWithApex_aux_side {S T : Set PlaneWall.Point} {k : ℕ}
    (outer : PlaneWall.Square r n T) (inner : PlaneWall.Square r k S)
    (sub : S ⊆ T) (big : 3 ≤ k) : k ≤ n := by
  obtain ⟨x,hx,hy,fx,fy,rfl⟩ := inner
  obtain ⟨y,_,_,_,_,rfl⟩ := outer
  have col (j : ℕ) (lo : x.2 ≤ j) (hi : j < x.2+k) : y.2 ≤ j ∧ j < y.2+n := by
    have site : (x.1+1,j) ∈ sites r := by
      simp only [sites,mem_ofPred_eq,ne_eq,Prod.mk.injEq]
      split_ifs <;> omega
    exact (sub (a := (x.1+1,j)) ⟨site,by omega,by omega,lo,hi⟩).2.2.2
  have := col x.2 le_rfl (by omega)
  have := col (x.2+k-1) (by omega) (by omega)
  omega

private def findingRuralCompassWithApex_aux_base.oddSites
    (B : findingRuralCompassWithApex_aux_base p b α r n V) :=
  ⋃ Q ∈ {Q ∈ parts B.H B.T | B.H.vertex B.o ∈ PlaneWall.readsPart B.T B.P Q},
    PlaneWall.active B.H B.T B.P Q ∅

private theorem findingRuralCompassWithApex_aux_central
    {src : ApexInput V b α r n} {B : findingRuralCompassWithApex_aux_base p b α r n V}
    (same : findingRuralCompassWithApex_aux_matches src B)
    (hp : 5 ≤ p) (hb : 1 ≤ b) (ha : 1 ≤ α) (large : 4*α+32 ≤ r)
    (k a : ℕ) (hk : 8*α+32 ≤ k/4) (ha' : α ≤ a)
    (S : Set PlaneWall.Point) (sub : S ⊆ B.S) (sq : PlaneWall.Square B.H.h k S)
    (sparse : Bool) (kn : k ≤ n)
    (selected : if sparse then
      a = α ∧ Disjoint S B.oddSites ∧
        ∀ j T, T ⊆ B.S → PlaneWall.Square r j T → T.Nonempty → Disjoint T B.oddSites → j ≤ k
      else S = B.S ∧ k = n ∧
        ∀ T ⊆ B.S, PlaneWall.Square r a T → T.Nonempty → (T ∩ B.oddSites).Nonempty) :
    ∃ A : Central p b a, src.RefinedBy A sparse ∧ A.Hc.h = k/4 := by
  let := B.fin
  have choice : PlaneWall.ChargeCase B.H B.T B.P (B.H.vertex B.o) S a := by
    split at selected
    · exact .inl selected.2.1
    right
    intro T subT sqT
    rw [B.order] at sqT
    exact selected.2.2 T (subT.trans sub) sqT
  have off (l) (hl : l ∈ B.H.omitted) : l.1 ∉ S ∧ l.2 ∉ S :=
    ⟨fun h ↦ (B.avoids _ hl).1 (sub h),fun h ↦ (B.avoids _ hl).2 (sub h)⟩
  obtain ⟨K,d,copy,eq,margin⟩ := findingRuralCompassWithApex_aux_margin sq off (by omega)
  have within (u) (hu : u ∈ sites K.h) : d+u ∈ B.S :=
    sub (margin _ ⟨⟨hu.1,hu.2.2.1⟩,hu.2.1,hu.2.2.2.1⟩).1
  have shift (u) (hu : u ∈ sites K.h) : d+u ∈ sites B.H.h := by
    have x := within u hu
    obtain ⟨_,_,_,_,_,h⟩ := B.square
    rw [h] at x
    exact x.1
  have notIn : B.H.vertex B.o ∉ K.vertices := by
    intro mem
    obtain ⟨u,hu⟩ := findingRuralCompassWithApex_aux_owner mem
    have same := findingRuralCompassWithApex_aux_fresh B.corner.1 (findingRuralCompassWithApex_aux_up copy shift hu)
    exact findingRuralCompassWithApex_aux_out B large (same ▸ within u hu.1)
  have up : (α:ℝ) ≤ a := by exact_mod_cast ha'
  refine ⟨⟨X,B.U,⟨hp,hb,ha.trans ha'⟩,B.Γ,B.H,B.vertices,B.few.trans ha',B.connected,V,
    B.exclusion,B.T,B.off,B.P,B.even,B.Att,B.readings,B.close,k,S,sq,
    fun _ hu ↦ B.position _ (sub hu),off,B.o,⟨B.corner.1,?_⟩,?_,?_,choice,K,d,
    copy,eq,margin,notIn,?_⟩,
    ⟨rfl,HEq.rfl,same.vertices,B.order,same.omitted,same.original,?_,same.routes,
      heq_of_eq same.attached,heq_of_eq same.tests,?_,same.grounded,?_,?_⟩,eq⟩
  · obtain ⟨j,hj⟩ := B.corner.2
    exact ⟨j,hj.trans up⟩
  · rintro Q hQ ⟨x,hx,hs⟩ u hu v hv
    exact (B.diameter Q hQ ⟨x,hx,sub hs⟩ u hu v hv).trans up
  · apply findingRuralCompassWithApex_aux_regular _ _ B.regular
    rintro x (h|⟨Q,⟨hQ,y,hy,hs⟩,hx⟩)
    · obtain ⟨l,⟨hl,hs⟩,hx⟩ := mem_iUnion₂.mp h
      exact .inl (mem_iUnion₂.mpr ⟨l,⟨hl,sub hs⟩,hx⟩)
    exact .inr ⟨Q,⟨hQ,y,hy,sub hs⟩,hx⟩
  · intro Q hQ u hu hit v hv
    obtain ⟨x,hx⟩ := findingRuralCompassWithApex_aux_owner (show v ∈ B.H.vertices by rw [B.vertices]; trivial)
    have act : d+u ∈ PlaneWall.active B.H B.T B.P Q {B.H.vertex B.o} := by
      obtain ⟨y,hy,read,_⟩ := hit.2
      refine ⟨hit.1,y,hy,read,?_⟩
      intro e
      change y = B.H.vertex B.o at e
      subst y
      exact findingRuralCompassWithApex_aux_out B large ((findingRuralCompassWithApex_aux_fresh B.corner.1 hy) ▸ within u hu.1)
    have close := B.diameter Q hQ ⟨_,hit,within u hu.1⟩ _ act x ⟨hx.1,v,hx,hv⟩
    obtain ⟨w,rfl,deep⟩ := findingRuralCompassWithApex_aux_inside (by rw [eq]; exact hk) hu close
    exact findingRuralCompassWithApex_aux_stays copy deep hx
  · intro e
    exact same.ends e
  · intro z
    exact same.readings z
  · intro M hM
    obtain ⟨q,hq,contained⟩ := same.refines M hM
    exact ⟨q,hq,Set.image_subset_iff.mpr contained⟩
  unfold ApexInput.SquareChoice
  rw [← same.square]
  exact ⟨sub,kn,selected⟩

end

open scoped PlaneWall in
/-- Theorem 8.14 (Finding a rural compass with an apex), Appendix D.7, Steps 1–3, 6–8 and 10–12.
Construct the standing data for (L) and Claims 1–10. One charge case and one locality
constant work on the subsequence. At index i, `RefinedBy.ground` identifies the coordinates
of A i with X (s i), so `RefinedBy.space` expresses equality with V (s i) by `HEq`.
The clique exclusion bound p′ and the host heights depend only on p and b, independently of α.
For either fixed polarity and each even h ≥ 2, eventually a host of order hHost h + 1
has four flat dividing subwalls of height h and a band meets at most one deleted vertex. -/
theorem apexPreparations (p b : ℕ) (hp : 5 ≤ p) (hb : 1 ≤ b) :
    ∃ (p' : ℕ) (hHost : ℕ → ℕ),
      (∀ h, 2 ≤ h → Even h → FourSubwallHeight p' h (hHost h)) ∧
      (∀ α : ℕ, 1 ≤ α → ∀ {X : ℕ → Type} [∀ i, Fintype (X i)] (V : ∀ i, BinarySpace (X i))
        (r t : ℕ → ℕ), Tendsto r atTop atTop → Tendsto t atTop atTop →
        (∀ i, excludes (V i) p ∧ excludes (dual (V i)) p) →
        ∀ D : ∀ i, ApexInput (V i) b α (r i) (t i),
        ∃ (s : ℕ → ℕ) (a : ℕ) (A : ℕ → PlaneWall.Central p b a) (sparse : Bool),
          α ≤ a ∧ StrictMono s ∧ Tendsto (fun i ↦ (A i).Hc.h) atTop atTop ∧
          -- The same wall of order r (s i) and grounded vertex are used in both cases.
          -- Only the sparse case permits shrinking the supplied square of side t (s i).
          ∀ i, (D (s i)).RefinedBy (A i) sparse) ∧
      (∀ a : ℕ, 1 ≤ a → ∀ᶠ h in atTop, ∀ A : PlaneWall.Central p b a, A.Hc.h = h →
        Nonempty (PlaneWall.Pieces A) ∧
        ∀ P : PlaneWall.Pieces A, Nonempty (PlaneWall.Supports P p')) ∧
      ∀ {a : ℕ} (A : ℕ → PlaneWall.Central p b a) (P : ∀ i, PlaneWall.Pieces (A i))
        (S : ∀ i, PlaneWall.Supports (P i) p'),
        ((∀ i, (P i).U = (A i).checkV) ∨ (∀ i, (P i).U = dual (A i).checkV)) →
        Tendsto (fun i ↦ (A i).Hc.h) atTop atTop →
        ∀ h : ℕ, 2 ≤ h → Even h → ∀ᶠ i in atTop,
          ∃ F : PlaneWall.FlatWalls (S i), F.h = h ∧ F.H'.h = hHost h + 1 := by
  obtain ⟨p',forbid⟩ := findingRuralCompassWithApex_aux_exclusion p b hp
  choose host height using findingRuralCompassWithApex_aux_height p'
  refine ⟨p',host,height,?_,?_,?_⟩
  · intro α hα X inst V r t hr ht hc D
    choose B same using fun i ↦ findingRuralCompassWithApex_aux_input (hc i) (D i)
    let free := fun i k ↦ ∃ S ⊆ (B i).S,
      PlaneWall.Square (r i) k S ∧ S.Nonempty ∧ Disjoint S (B i).oddSites
    suffices ∃ (a : ℕ) (sparse : Bool), α ≤ a ∧ ∀ w : ℕ, ∃ᶠ i in atTop,
        ∃ A : PlaneWall.Central p b a, (D i).RefinedBy A sparse ∧ w ≤ A.Hc.h by
      obtain ⟨a,sparse,le,ha⟩ := this
      obtain ⟨τ,hτ,data⟩ := extraction_forall_of_frequently ha
      choose A matched large using data
      exact ⟨τ,a,A,sparse,le,hτ,tendsto_atTop_mono large tendsto_id,matched⟩
    have high := hr.eventually (eventually_ge_atTop (4*α+32))
    by_cases sparse : ∀ a, α ≤ a → ∃ᶠ i in atTop, free i a
    · refine ⟨α,true,le_rfl,fun w ↦ ?_⟩
      let k := 4*(w+8*α+32)
      apply ((sparse k (by unfold k; omega)).and_eventually high).mono
      rintro i ⟨hit,hi⟩
      have bound (j) (hj : free i j) : j ≤ r i := by
        obtain ⟨_,_,⟨_,_,_,_,fit,_⟩,_⟩ := hj
        omega
      let m := Nat.findGreatest (free i) (r i)
      have km : k ≤ m := Nat.le_findGreatest (bound k hit) hit
      obtain ⟨S,sub,sq,_,dis⟩ := show free i m from Nat.findGreatest_spec (bound k hit) hit
      have big : 3 ≤ m := by unfold k at km; omega
      rw [← (B i).order] at sq
      have le := findingRuralCompassWithApex_aux_side (B i).square sq sub big
      have maximal (j T) (inc : T ⊆ (B i).S) (ht : PlaneWall.Square (r i) j T)
          (ne : T.Nonempty) (off : Disjoint T (B i).oddSites) : j ≤ m := by
        have h : free i j := ⟨T,inc,ht,ne,off⟩
        exact Nat.le_findGreatest (bound j h) h
      obtain ⟨A,matched,eq⟩ := findingRuralCompassWithApex_aux_central (same i) hp hb hα hi m α
        (by unfold k at km; omega) le_rfl S sub sq true le ⟨rfl,dis,maximal⟩
      exact ⟨A,matched,by unfold k at km; omega⟩
    push Not at sparse
    obtain ⟨a,ha,dense⟩ := sparse
    have no : ∀ᶠ i in atTop, ¬ free i a := by simpa only [not_frequently] using dense
    refine ⟨a,false,ha,fun w ↦ Eventually.frequently ?_⟩
    filter_upwards [high,no,ht.eventually (eventually_ge_atTop (4*(w+8*α+32)))] with i hi noFree tall
    change 4*(w+8*α+32) ≤ t i at tall
    obtain ⟨A,matched,eq⟩ := findingRuralCompassWithApex_aux_central (same i) hp hb hα hi (t i) a
      (by omega) ha _ Set.Subset.rfl (B i).square false le_rfl
      ⟨rfl,rfl,fun S sub sq ne ↦ Set.not_disjoint_iff.mp (fun dis ↦ noFree ⟨S,sub,sq,ne,dis⟩)⟩
    exact ⟨A,matched,by omega⟩
  · intro a ha
    filter_upwards [findingRuralCompassWithApex_aux_pieces p b a,
      findingRuralCompassWithApex_aux_supports p b a p' ha forbid] with h pieces supports
    exact fun A eq ↦ ⟨pieces A eq,supports A eq⟩
  intro a A P S pol grow h hh ev
  filter_upwards [findingRuralCompassWithApex_aux_families A P S pol grow h (host h)
    (height h hh ev)] with i family
  exact findingRuralCompassWithApex_aux_walls family

end GroupOptimization.DeltaModularIP.Disk
end

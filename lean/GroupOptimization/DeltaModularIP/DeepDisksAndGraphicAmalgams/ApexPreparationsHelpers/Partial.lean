import GroupOptimization.DeltaModularIP.DeepDisksAndGraphicAmalgams.FlatDividingSubwalls
import GroupOptimization.DeltaModularIP.DeepDisksAndGraphicAmalgams.WallsOrBoundedBranchWidth
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ApexCompasses
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ApexDiskWidth

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter GroupSFM.Machine
open scoped Classical
open PlaneWall (Sphere)

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

variable {G : Graph U E}

namespace ApexInput

variable {X : Type} {V : BinarySpace X} {p b α a t : ℕ} (D : ApexInput V b α r t)

/-- Theorem 8.14 (Finding a rural compass with an apex), Appendix D.7, Step 1.
Extend a test on F by zero on the wall and use the original labels in X. -/
def zeroExtend : Bits D.F →ₗ[ZMod 2] Bits X :=
  (read (ZMod 2) D.label.symm).comp (LinearMap.pi (Sum.elim (fun _ ↦ 0) LinearMap.proj))

/-- Theorem 8.14 (Finding a rural compass with an apex), Appendix D.7, Step 2.
A refined part Q has an odd charge iff the full support of P(T_Q) contains v₀.
Grounding removes v₀ from the vertices Q reads. Only subsquares containing a wall vertex
count. In the sparse case take a largest one avoiding all activity of parts with odd charges.
In the dense case keep S and require every such subsquare of side a to meet this activity. -/
def SquareChoice (A : PlaneWall.Central p b a) (sparse : Bool) : Prop :=
  let original := Subtype.val '' D.S.points
  let oddSites := ⋃ B ∈ {B ∈ PlaneWall.parts A.H A.T |
      A.H.vertex A.o ∈ PlaneWall.readsPart A.T A.P B}, PlaneWall.active A.H A.T A.P B ∅
  A.S ⊆ original ∧ A.n ≤ t ∧
    if sparse then
      a = α ∧ Disjoint A.S oddSites ∧
        ∀ k S, S ⊆ original → PlaneWall.Square r k S → S.Nonempty → Disjoint S oddSites → k ≤ A.n
    else
      A.S = original ∧ A.n = t ∧
        ∀ S ⊆ original, PlaneWall.Square r a S → S.Nonempty → (S ∩ oddSites).Nonempty

/-- Theorem 8.14 (Finding a rural compass with an apex), Appendix D.7, Steps 1–3.
The label map embeds wall edges and extra coordinates into X.
After transporting along `ground : A.E = X` and `vertices : A.Vtx = D.U`, each `HEq`
is equality on the original labels. In particular the routes agree step by step,
and the readings agree on every test extended by zero on the wall. -/
structure RefinedBy (A : PlaneWall.Central p b a) (sparse : Bool) : Prop where
  ground : A.E = X
  space : HEq A.V V
  vertices : A.Vtx = D.U
  order : A.H.h = r
  omitted : A.H.omitted = (fun e : WallEdge r ↦ (e.val.1.val, e.val.2.val)) '' D.H.omitted
  original : ∀ u : Point r, HEq (A.H.vertex u.val) (D.H.vertex u)
  ends : ∀ e, HEq (A.G (cast ground.symm (D.label (.inl e))))
    (fun b : Bool ↦ if b then D.G.head e else D.G.tail e)
  routes : ∀ i : ↥(D.H.omittedᶜ),
    let l := (i.val.val.1.val, i.val.val.2.val)
    let path := D.H.route i
    A.H.length l = path.len ∧
      (∀ j : Fin (path.len + 1), HEq (A.H.atStep l j.val) (path.v j)) ∧
      ∀ j : Fin path.len, HEq (A.H.edge l j.val) (D.label (.inl (path.e j)))
  attached : HEq A.Att (D.W.map (read (ZMod 2) D.label.symm))
  tests : HEq A.T (D.R.T.map D.zeroExtend)
  readings : ∀ z : D.R.T,
    HEq (A.P (read (ZMod 2) (cast ground) (D.zeroExtend z.val))) (D.R.P z)
  grounded : A.o = D.v.val
  refines : ∀ B ∈ PlaneWall.parts A.H A.T, ∃ q ∈ D.Q,
    (cast ground) '' B ⊆ (fun j ↦ D.label (.inr j)) '' q
  square : D.SquareChoice A sparse

end ApexInput

/-- Theorem 8.14 (Finding a rural compass with an apex). The nearby wall condition
is exactly the existence of the data supplied to the preparations in Appendix D.7. -/
theorem nearWall_iff {X : Type} (V : BinarySpace X) (b α r t : ℕ) :
    nearWall V b α r t ↔ Nonempty (ApexInput V b α r t) := Iff.rfl

/-- Theorem 8.14 (Finding a rural compass with an apex), Appendix D.7, Step 12.
Apply Theorem 8.9 with four subwalls of height h and prescribed host height r.
The same program and bounds work for every graph and supplied host of that height. -/
def FourSubwallHeight (p h r : ℕ) : Prop :=
  Even r ∧ p^2+2 ≤ r ∧
    ∃ (q : Program) (code : List GraphRAM.Instruction) (c d e : ℕ),
      ∀ {u m : ℕ} {Γ : Graph (Fin u) (Fin m)} (H : Wall Γ (r+1)), fullWall H →
        graphRun q code c d e u m
          (.pair (graphCode Γ) (wallCode H)) (flatAnswer H p 4 h)

theorem findingRuralCompassWithApex_aux_height (p h : ℕ) :
    ∃ r, 2 ≤ h → Even h → FourSubwallHeight p h r := by
  by_cases valid : 2 ≤ h ∧ Even h
  · obtain ⟨r,q,code,c,d,e,ev,large,run⟩ := flatDividingSubwalls p 4 h valid.1 valid.2
    exact ⟨r,fun _ _ ↦ ⟨ev,large,q,code,c,d,e,run⟩⟩
  exact ⟨0,fun hh ev ↦ (valid ⟨hh,ev⟩).elim⟩

section

open Set
open PlaneWall (Central Pieces Supports FlatWalls)

variable {p b α p' : ℕ}

-- The branch sets returned by the wall algorithm give a coordinate minor
-- of the binary cut space. Orientation does not affect these cuts.
private theorem findingRuralCompassWithApex_aux_clique {B : Fin p → Set U} (model : Model G (clique p) B) :
    CoordinateMinor G.cut (clique p).cut := by
  have g : G.gradient (ZMod 2) = Shared.Clique.cuts G.tail G.head := by
    ext a e
    change a (G.head e) - a (G.tail e) = a (G.tail e) + a (G.head e)
    rw [sub_eq_add_neg,CharTwo.neg_eq,add_comm]
  have c : (clique p).gradient (ZMod 2) = Shared.Clique.difference p := by
    apply LinearMap.ext
    intro a
    funext e
    change a e.val.2 - a e.val.1 = a e.val.1 - a e.val.2
    rw [sub_eq_add_neg,sub_eq_add_neg,CharTwo.neg_eq,CharTwo.neg_eq,add_comm]
  have bridge (i j : Fin p) (lt : i < j) : Shared.BoxGrid.Bridge G.tail G.head (B i) (B j) := by
    obtain ⟨e,x,y,hx,hy,eq⟩ := model.2.2 ⟨(i,j),lt⟩
    change x ∈ B i at hx
    change y ∈ B j at hy
    rcases eq with ⟨h,k⟩ | ⟨h,k⟩
    · exact ⟨e,.inl ⟨h.symm ▸ hx,k.symm ▸ hy⟩⟩
    exact ⟨e,.inr ⟨h.symm ▸ hy,k.symm ▸ hx⟩⟩
  rw [coordinateMinor_iff_hasMinor,Graph.cut,Graph.cut,g,c]
  apply Shared.BoxGrid.cliqueMinor G.tail G.head B
  · exact fun i j _ hi hj ↦ by_contra fun ne ↦ Set.disjoint_left.mp (model.1 ne) hi hj
  · exact fun i ↦ (model.2.1 i).1
  · intro i w hw x hx y hy
    have path := ((model.2.1 i).2 x hx y hy).2.2
    clear hy
    induction path with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨hu,hv,e,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := step
      · exact ih.trans (hw e hu hv)
      exact ih.trans (hw e hv hu).symm
  intro i j ne
  rcases lt_or_gt_of_ne ne with h|h
  · exact bridge _ _ h
  obtain ⟨e,he⟩ := bridge _ _ h
  exact ⟨e,he.symm⟩

private theorem findingRuralCompassWithApex_aux_include {Z : Set E}
    (H : Wall (⟨G.tail ∘ Subtype.val,G.head ∘ Subtype.val⟩ : Graph U Z) (h+1))
    (hf : fullWall H) : ∃ K : Wall G (h+1), fullWall K ∧ K.steps ⊆ Z := by
  let K : Wall G (h+1) :=
    { order := H.order
      vertex := H.vertex
      omitted := H.omitted
      route := fun i ↦ ⟨(H.route i).len,(H.route i).v,
        (H.route i).e.trans (Embedding.subtype _), (H.route i).step⟩
      ends := H.ends
      fresh := H.fresh
      apart := H.apart
      separate := by
        intro i j ne
        apply Set.disjoint_left.mpr
        rintro _ ⟨k,rfl⟩ ⟨l,eq⟩
        exact Set.disjoint_left.mp (H.separate ne) ⟨k,rfl⟩ ⟨l,Subtype.ext eq⟩ }
  refine ⟨K,hf,fun e he ↦ ?_⟩
  obtain ⟨i,j,rfl⟩ := Set.mem_iUnion.mp he
  exact ((H.route i).e j).property

-- Steps 11 and 12. Request the height for four subwalls before taking
-- the width threshold. This avoids requiring an effective height bound.
private theorem findingRuralCompassWithApex_aux_numbered (p h r : ℕ)
    (host : FourSubwallHeight p h r) :
    ∃ w : ℕ, ∀ {u m : ℕ} (Γ : Graph (Fin u) (Fin m)) (Z : Set (Fin m)),
      (¬ CoordinateMinor Γ.cut (clique p).cut) → w < branchWidth (proj Γ.cut Z) →
      ∃ (H : Wall Γ (r+1)) (X : Set (Fin u)) (W : Fin 4 → Wall Γ (h+1)),
        fullWall H ∧ p^2+2 ≤ r ∧ H.steps ⊆ Z ∧ flatFamily H p 4 h X W := by
  obtain ⟨ev,large,q,code,c,d,e,run⟩ := host
  obtain ⟨w,wall⟩ := wallsOrBoundedBranchWidth r (by omega) ev
  refine ⟨w,?_⟩
  intro u m Γ Z excl width
  let Γ' : Graph (Fin u) Z := ⟨Γ.tail ∘ Subtype.val,Γ.head ∘ Subtype.val⟩
  have eq : proj Γ.cut Z = Γ'.cut := by
    rw [Graph.cut,proj,← LinearMap.range_comp]
    rfl
  rw [eq] at width
  obtain ⟨big,small⟩ := wall Γ'
  have enough : 2 ≤ Fintype.card Z := by
    by_contra! few
    have := (small (by omega)).1
    omega
  obtain ⟨H',hf⟩ := (big enough).resolve_right fun h ↦ width.not_ge h.2
  obtain ⟨H,full,sub⟩ := findingRuralCompassWithApex_aux_include (G := Γ) H' hf
  obtain ⟨_,_,_,_,_,_,_,_,⟨B,model,_⟩|⟨X,W,fam,_⟩⟩ := run H full
  · exact (excl (findingRuralCompassWithApex_aux_clique model)).elim
  exact ⟨H,X,W,full,large,sub,fam⟩

end

section

open Set
open PlaneWall (Central Pieces Supports FlatWalls Region scale theta band bands ends)

variable {p b α p' : ℕ}

-- Every pair of deleted vertices can rule out at most one band.
private theorem findingRuralCompassWithApex_aux_band [Finite U] (a : 1 ≤ α) (X : Set U)
    (small : X.ncard < p'.choose 2) (V : Region → Set U)
    (apart : ∀ A ∈ bands h α p', ∀ B ∈ bands h α p', A ≠ B → (V A ∩ V B).ncard ≤ 1) :
    ∃ A ∈ bands h α p', (V A ∩ X).ncard ≤ 1 := by
  have hs : 0 < scale α := by
    have : 0 < α := a
    unfold scale
    positivity
  have ht : 0 < theta α := by unfold theta; positivity
  have inj : Injective (band h α) := by
    intro i j eq
    have out := congrArg Region.outer eq
    let d := (2 * theta α + 9 * scale α) + 3 * (theta α + 3 * scale α)
    have hd : 0 < d := by unfold d; positivity
    have he : (i : ℝ) * d = j * d := by
      dsimp [band] at out
      unfold d
      linear_combination out
    exact_mod_cast mul_right_cancel₀ hd.ne' he
  by_contra! bad
  let N := (p'.choose 2).choose 2
  have pair (i : Fin (N+1)) : ∃ Y ⊆ V (band h α (i.val+1)) ∩ X, Y.ncard = 2 :=
    Set.exists_subset_card_eq (bad _ ⟨_,⟨by omega,i.isLt⟩,rfl⟩)
  choose f sub card using pair
  let Q := {Y ⊆ X | Y.ncard = 2}
  have finj : Injective f := by
    intro i j eq
    by_contra ne
    have diff : band h α (i.val+1) ≠ band h α (j.val+1) :=
      inj.ne (by omega)
    have few := apart _ ⟨_,⟨by omega,i.isLt⟩,rfl⟩ _ ⟨_,⟨by omega,j.isLt⟩,rfl⟩ diff
    have both : f i ⊆ V (band h α (i.val+1)) ∩ V (band h α (j.val+1)) :=
      fun _ hy ↦ ⟨(sub i hy).1,(sub j (eq ▸ hy)).1⟩
    have bound := (Set.ncard_le_ncard both).trans few
    rw [card] at bound
    omega
  have bound := Set.ncard_le_ncard (show range f ⊆ Q by
    rintro _ ⟨i,rfl⟩
    exact ⟨fun _ hy ↦ (sub i hy).2,card i⟩)
  rw [Set.ncard_range_of_injective finj,Nat.card_fin,show Q.ncard = X.ncard.choose 2 from
    Set.ncard_powerset_ncard (toFinite X) 2] at bound
  exact Nat.not_succ_le_self N (bound.trans (Nat.choose_le_choose 2 small.le))

-- Number both ends and edge labels of the entire ambient graph.
private def findingRuralCompassWithApex_aux_graph (Γ : PlaneWall.Graph U E) (v : I ≃ U) (e : J ≃ E) : Graph I J :=
  ⟨fun j ↦ v.symm (Γ (e j) false), fun j ↦ v.symm (Γ (e j) true)⟩

private theorem findingRuralCompassWithApex_aux_cut (Γ : PlaneWall.Graph U E) (v : I ≃ U) (e : J ≃ E) :
    (findingRuralCompassWithApex_aux_graph Γ v e).cut = (PlaneWall.cut Γ).map (read (ZMod 2) e) := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,⟨x ∘ v.symm,rfl⟩,rfl⟩
  rintro ⟨_,⟨x,rfl⟩,rfl⟩
  refine ⟨x ∘ v,?_⟩
  funext j
  change x (v (v.symm _)) - x (v (v.symm _)) = x _ - x _
  simp

private theorem findingRuralCompassWithApex_aux_width [Fintype E] [Fintype J]
    (Γ : PlaneWall.Graph U E) (v : I ≃ U) (e : J ≃ E) (Z : Set E) :
    branchWidth (proj (findingRuralCompassWithApex_aux_graph Γ v e).cut (e ⁻¹' Z)) = branchWidth (proj (PlaneWall.cut Γ) Z) := by
  let r : ↥(e ⁻¹' Z) ≃ Z :=
    ⟨fun j ↦ ⟨_,j.property⟩,fun i ↦ ⟨e.symm i.val,by simp⟩,
      fun j ↦ Subtype.ext (e.symm_apply_apply _),fun i ↦ Subtype.ext (e.apply_symm_apply _)⟩
  rw [findingRuralCompassWithApex_aux_cut,branchWidth_eq,branchWidth_eq,
    ← Shared.Binary.branchWidth_equiv r (proj (PlaneWall.cut Γ) Z)]
  unfold Shared.Replication.copies proj
  rw [← Submodule.map_comp,← Submodule.map_comp]
  rfl

end

section

open scoped PlaneWall
open PlaneWall (Central Pieces Supports FlatWalls Region bands ends diskB)

variable {p b α p' : ℕ} {A : Central p b α} {P : Pieces A}

def findingRuralCompassWithApex_aux_family (S : Supports P p') (h r : ℕ) :=
  ∃ (u m : ℕ) (v : Fin u ≃ S.W) (e : Fin m ≃ P.J)
    (H : Wall (findingRuralCompassWithApex_aux_graph S.Γ v e) (r+1)) (X : Set (Fin u))
    (W : Fin 4 → Wall (findingRuralCompassWithApex_aux_graph S.Γ v e) (h+1)) (B : Region),
    fullWall H ∧ p'^2+2 ≤ r ∧ H.steps ⊆ e ⁻¹' P.supportEdges (diskB A.Hc.h) ∧
    flatFamily H p' 4 h X W ∧ B ∈ bands A.Hc.h α p' ∧
    (ends S.Γ (P.supportEdges B) ∩ v '' X).ncard ≤ 1

private theorem findingRuralCompassWithApex_aux_familyAt (p b α p' h host : ℕ)
    (height : FourSubwallHeight p' h host) :
    ∃ w : ℕ, ∀ᶠ r in atTop, ∀ (A : Central p b α), A.Hc.h = r →
      ∀ (P : Pieces A) (S : Supports P p'), w < P.diskWidth →
        findingRuralCompassWithApex_aux_family S h host := by
  obtain ⟨w,run⟩ := findingRuralCompassWithApex_aux_numbered p' h host height
  refine ⟨w,?_⟩
  filter_upwards [apexRegionSupports p b α p'] with r sup
  intro A hr P S wide
  subst r
  let v := (Fintype.equivFin S.W).symm
  let e := (Fintype.equivFin P.J).symm
  let Z := P.supportEdges (diskB A.Hc.h)
  have no : ¬ CoordinateMinor (findingRuralCompassWithApex_aux_graph S.Γ v e).cut (clique p').cut := by
    intro hmin
    rw [findingRuralCompassWithApex_aux_cut,← S.represents,coordinateMinor_iff_hasMinor] at hmin
    apply S.exclusion
    apply (coordinateMinor_iff_hasMinor _ (clique p').cut).mpr
    exact (Shared.Minor.refl.has.read_inj e.injective).trans hmin
  have width : w < branchWidth (proj (findingRuralCompassWithApex_aux_graph S.Γ v e).cut (e ⁻¹' Z)) := by
    rw [findingRuralCompassWithApex_aux_width,← S.represents]
    exact wide
  obtain ⟨H,X,W,full,large,inside,flat⟩ := run _ _ no width
  have small : (v '' X).ncard < p'.choose 2 := by
    rw [Set.ncard_image_of_injective X v.injective]
    exact flat.1
  obtain ⟨B,hB,few⟩ := findingRuralCompassWithApex_aux_band (h := A.Hc.h) A.parameters.2.2 _ small
    (fun U ↦ ends S.Γ (P.supportEdges U)) (fun U hu V hv ne ↦
      ((sup A rfl P S).2.2 U (.inr hu) V (.inr hv) ne).2)
  exact ⟨_,_,v,e,H,X,W,B,full,large,inside,flat,hB,few⟩

theorem findingRuralCompassWithApex_aux_families (A : ℕ → Central p b α) (P : ∀ i, Pieces (A i))
    (S : ∀ i, Supports (P i) p')
    (pol : (∀ i, (P i).U = (A i).checkV) ∨ (∀ i, (P i).U = dual (A i).checkV))
    (grow : Tendsto (fun i ↦ (A i).Hc.h) atTop atTop) (h r : ℕ)
    (host : FourSubwallHeight p' h r) :
    ∀ᶠ i in atTop, findingRuralCompassWithApex_aux_family (S i) h r := by
  obtain ⟨w,hw⟩ := findingRuralCompassWithApex_aux_familyAt p b α p' h r host
  filter_upwards [grow.eventually hw,
    (apexDiskWidth A P S pol grow).2.eventually (eventually_gt_atTop w)] with i hS width
  exact hS (A i) rfl (P i) (S i) width

end

section

open Set
open PlaneWall (links sites)

variable {Γ : PlaneWall.Graph U E} {v : I ≃ U} {e : J ≃ E}

-- Recover a subdivision with its original labels from the numbered output.
theorem findingRuralCompassWithApex_aux_orig {u : PlaneWall.Point} (hu : u ∈ sites r) :
    ∃ i : Point r, i.val = u :=
  ⟨apexCompasses_aux_point u hu,rfl⟩

private theorem findingRuralCompassWithApex_aux_index {G : Graph I J} {H : Wall G r} (full : H.omitted = ∅)
    {l : PlaneWall.Point × PlaneWall.Point} (hl : l ∈ links r) :
    ∃ i : ↥(H.omittedᶜ), apexCompasses_aux_pair i.val = l := by
  obtain ⟨x,hx⟩ := findingRuralCompassWithApex_aux_orig hl.1
  obtain ⟨y,hy⟩ := findingRuralCompassWithApex_aux_orig hl.2.1
  have step := hl.2.2
  rw [← hx,← hy] at step
  exact ⟨⟨⟨(x,y),step⟩,by simp [full]⟩,Prod.ext hx hy⟩

private theorem findingRuralCompassWithApex_aux_pos {G : Graph I J} (H : Wall G r) (i : ↥(H.omittedᶜ)) :
    0 < (H.route i).len := by
  by_contra! he
  have eq : Fin.last (H.route i).len = 0 := Fin.ext (show (H.route i).len = 0 by omega)
  have same := H.vertex.injective ((H.ends i).1.symm.trans
    ((congrArg (H.route i).v eq.symm).trans (H.ends i).2))
  have bad := congrArg Subtype.val same
  have step := i.val.property
  dsimp at step
  rcases step with a|⟨a,_⟩ <;> rw [a] at bad <;>
    have hx := congrArg Prod.fst bad <;> have hy := congrArg Prod.snd bad <;> omega

theorem findingRuralCompassWithApex_aux_mid {G : Graph I J} (P : Path G) (j : ℕ) (h : 0 < j) (k : j < P.len) :
    P.v ⟨j,by omega⟩ ∈ P.internal := by
  refine ⟨⟨_,rfl⟩,?_⟩
  rintro (a|a)
  · exact h.ne' (congrArg Fin.val (P.v.injective a))
  exact k.ne (congrArg Fin.val (P.v.injective a))

private structure findingRuralCompassWithApex_aux_copy (H : Wall (findingRuralCompassWithApex_aux_graph Γ v e) r) (K : PlaneWall.Wall Γ) : Prop where
  size : K.h = r
  full : K.omitted = ∅
  orig : ∀ i, K.vertex i.val = v (H.vertex i)
  len : ∀ i, K.length (apexCompasses_aux_pair i.val) = (H.route i).len
  node : ∀ i (j : Fin ((H.route i).len+1)), K.atStep (apexCompasses_aux_pair i.val) j.val = v ((H.route i).v j)
  step : ∀ i (j : Fin (H.route i).len), K.edge (apexCompasses_aux_pair i.val) j.val = e ((H.route i).e j)

theorem findingRuralCompassWithApex_aux_partialIndex {G : Graph I J} {H : Wall G r}
    {l : PlaneWall.Point × PlaneWall.Point} (hl : l ∈ links r \ apexCompasses_aux_pair '' H.omitted) :
    ∃ i : ↥(H.omittedᶜ), apexCompasses_aux_pair i.val = l := by
  obtain ⟨x,hx⟩ := findingRuralCompassWithApex_aux_orig hl.1.1
  obtain ⟨y,hy⟩ := findingRuralCompassWithApex_aux_orig hl.1.2.1
  have step := hl.1.2.2
  rw [← hx,← hy] at step
  exact ⟨⟨⟨(x,y),step⟩,fun h ↦ hl.2 ⟨_,h,Prod.ext hx hy⟩⟩,Prod.ext hx hy⟩

structure findingRuralCompassWithApex_aux_partial {G : Graph I J} (H : Wall G r)
    (v : I ≃ U) (e : J ↪ E) (K : PlaneWall.Wall Γ) : Prop where
  size : K.h = r
  omitted : K.omitted = apexCompasses_aux_pair '' H.omitted
  orig : ∀ i, K.vertex i.val = v (H.vertex i)
  len : ∀ i, K.length (apexCompasses_aux_pair i.val) = (H.route i).len
  node : ∀ i (j : Fin ((H.route i).len+1)), K.atStep (apexCompasses_aux_pair i.val) j.val = v ((H.route i).v j)
  step : ∀ i (j : Fin (H.route i).len), K.edge (apexCompasses_aux_pair i.val) j.val = e ((H.route i).e j)

theorem findingRuralCompassWithApex_aux_any {G : Graph I J} (H : Wall G r) (v : I ≃ U) (e : J ↪ E)
    (tail : ∀ j, Γ (e j) false = v (G.tail j)) (head : ∀ j, Γ (e j) true = v (G.head j))
    (i₀ : ↥(H.omittedᶜ)) : ∃ K, findingRuralCompassWithApex_aux_partial H v e (Γ := Γ) K := by
  have hr := H.order
  let a : Point r := i₀.val.val.1
  let d := (H.route i₀).e ⟨0,findingRuralCompassWithApex_aux_pos H i₀⟩
  let x := extend (Subtype.val : Point r → _) (v ∘ H.vertex) (fun _ ↦ v (H.vertex a))
  have hx (p : Point r) : x p.val = v (H.vertex p) :=
    Subtype.val_injective.extend_apply _ _ _
  let f (i : ↥(H.omittedᶜ)) := apexCompasses_aux_pair i.val
  have fi : Injective f := fun _ _ h ↦ Subtype.ext (Subtype.ext (Prod.ext
    (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))))
  let Q := extend f H.route (fun _ ↦ H.route i₀)
  have hq (i) : Q (apexCompasses_aux_pair i.val) = H.route i := fi.extend_apply _ _ _
  let z (l) (j : ℕ) := if h : j < (Q l).len+1 then v ((Q l).v ⟨j,h⟩) else x a.val
  let w (l) (j : ℕ) := if h : j < (Q l).len then e ((Q l).e ⟨j,h⟩) else e d
  have hz (i) (j : Fin ((H.route i).len+1)) :
      z (apexCompasses_aux_pair i.val) j.val = v ((H.route i).v j) := by
    unfold z
    rw [hq,dite_eq_left j.isLt]
  have hw (i) (j : Fin (H.route i).len) :
      w (apexCompasses_aux_pair i.val) j.val = e ((H.route i).e j) := by
    unfold w
    rw [hq,dite_eq_left j.isLt]
  refine ⟨⟨r,hr,apexCompasses_aux_pair '' H.omitted,by rintro _ ⟨i,_,rfl⟩; exact apexCompasses_aux_linkMem i,x,?_,fun l ↦ (Q l).len,z,w,?_,?_,?_,?_,?_,?_,?_⟩,
    rfl,rfl,hx,fun i ↦ congrArg Path.len (hq i),hz,hw⟩
  · intro u hu u' hu' he
    obtain ⟨p,rfl⟩ := findingRuralCompassWithApex_aux_orig hu
    obtain ⟨q,rfl⟩ := findingRuralCompassWithApex_aux_orig hu'
    rw [hx,hx] at he
    exact congrArg Subtype.val (H.vertex.injective (v.injective he))
  · intro l hl
    obtain ⟨i,rfl⟩ := findingRuralCompassWithApex_aux_partialIndex hl
    rw [hq]
    exact findingRuralCompassWithApex_aux_pos H i
  · intro l hl
    obtain ⟨i,rfl⟩ := findingRuralCompassWithApex_aux_partialIndex hl
    exact (hz i 0).trans ((congrArg v (H.ends i).1).trans (hx _).symm)
  · intro l hl
    obtain ⟨i,rfl⟩ := findingRuralCompassWithApex_aux_partialIndex hl
    rw [hq]
    exact (hz i (Fin.last _)).trans ((congrArg v (H.ends i).2).trans (hx _).symm)
  · rintro l hl j hj hj' ⟨p,hp,eq⟩
    obtain ⟨i,rfl⟩ := findingRuralCompassWithApex_aux_partialIndex hl
    obtain ⟨p,rfl⟩ := findingRuralCompassWithApex_aux_orig hp
    rw [hq] at hj'
    rw [hx,← show (⟨j,by omega⟩ : Fin ((H.route i).len+1)).val = j from rfl,hz] at eq
    exact disjoint_left.mp (H.fresh i) (findingRuralCompassWithApex_aux_mid _ _ hj hj') ⟨p,v.injective eq⟩
  · rintro ⟨l,j⟩ ⟨hl,hj,hj'⟩ ⟨m,k⟩ ⟨hm,hk,hk'⟩ eq
    obtain ⟨i,rfl⟩ := findingRuralCompassWithApex_aux_partialIndex hl
    obtain ⟨a',rfl⟩ := findingRuralCompassWithApex_aux_partialIndex hm
    dsimp only at hj' hk' eq
    rw [hq] at hj' hk'
    have same := v.injective (((hz i ⟨j,by omega⟩).symm.trans eq).trans (hz a' ⟨k,by omega⟩))
    have hi : i = a' := by
      by_contra ne
      exact disjoint_left.mp (H.apart ne) (findingRuralCompassWithApex_aux_mid _ _ hj hj') (same.symm ▸ findingRuralCompassWithApex_aux_mid _ _ hk hk')
    subst a'
    exact Prod.ext rfl (congrArg Fin.val ((H.route i).v.injective same))
  · rintro ⟨l,j⟩ ⟨hl,hj⟩ ⟨m,k⟩ ⟨hm,hk⟩ eq
    obtain ⟨i,rfl⟩ := findingRuralCompassWithApex_aux_partialIndex hl
    obtain ⟨a',rfl⟩ := findingRuralCompassWithApex_aux_partialIndex hm
    dsimp only at hj hk eq
    rw [hq] at hj hk
    have same := e.injective (((hw i ⟨j,hj⟩).symm.trans eq).trans (hw a' ⟨k,hk⟩))
    have hi : i = a' := by
      by_contra ne
      exact disjoint_left.mp (H.separate ne) ⟨_,same⟩ ⟨_,rfl⟩
    subst a'
    exact Prod.ext rfl (congrArg Fin.val ((H.route i).e.injective same))
  intro l hl j hj
  obtain ⟨i,rfl⟩ := findingRuralCompassWithApex_aux_partialIndex hl
  rw [hq] at hj
  let k : Fin (H.route i).len := ⟨j,hj⟩
  change ∃ b, Γ (w _ k.val) b = z _ k.castSucc.val ∧ Γ (w _ k.val) (!b) = z _ k.succ.val
  rw [hw,hz,hz]
  rcases (H.route i).step k with ⟨s,t⟩|⟨t,s⟩
  · exact ⟨false,(tail _).trans (congrArg v s),
      (head _).trans (congrArg v t)⟩
  exact ⟨true,(head _).trans (congrArg v s),
    (tail _).trans (congrArg v t)⟩

private theorem findingRuralCompassWithApex_aux_convert (H : Wall (findingRuralCompassWithApex_aux_graph Γ v e) r) (full : H.omitted = ∅) :
    ∃ K, findingRuralCompassWithApex_aux_copy H K := by
  have hr := H.order
  let a : Point r := ⟨(2,1),by simp only [ne_eq,Prod.mk.injEq]; omega⟩
  let b : Point r := ⟨(3,1),by simp only [ne_eq,Prod.mk.injEq]; omega⟩
  let i₀ : ↥(H.omittedᶜ) := ⟨⟨(a,b),Or.inl rfl⟩,by simp [full]⟩
  obtain ⟨K,hK⟩ := findingRuralCompassWithApex_aux_any (Γ := Γ) H v e.toEmbedding
    (fun _ ↦ (v.apply_symm_apply _).symm) (fun _ ↦ (v.apply_symm_apply _).symm) i₀
  exact ⟨K,hK.size,by rw [hK.omitted,full,image_empty],hK.orig,hK.len,hK.node,hK.step⟩

end

section

open Set
open PlaneWall (links sites ends)

variable {Γ : PlaneWall.Graph U E} {v : I ≃ U} {e : J ≃ E}
  {H : Wall (findingRuralCompassWithApex_aux_graph Γ v e) r} {K : PlaneWall.Wall Γ}

private theorem findingRuralCompassWithApex_aux_sub (R : findingRuralCompassWithApex_aux_copy H K)
    {W : Wall (findingRuralCompassWithApex_aux_graph Γ v e) (h+1)} {T : PlaneWall.Wall Γ}
    (L : findingRuralCompassWithApex_aux_copy W T) (sub : subwall H W) : ∃ d, PlaneWall.Subwall T K d := by
  obtain ⟨hf,a,b,ha,hb,ax,by',orig,paths⟩ := sub
  let d := (a,b)
  have point (p : Point (h+1)) : T.vertex p.val = K.vertex (d+p.val) := by
    obtain ⟨q,hq,eq⟩ := orig p
    have hd : d+p.val = q.val := by rw [hq]; exact Prod.ext (add_comm _ _) (add_comm _ _)
    rw [L.orig,hd,R.orig,eq]
  refine ⟨d,L.full,ha,hb,by rw [L.size,R.size]; exact ax,
    by rw [L.size,R.size]; exact by',?_,?_⟩
  · intro u hu
    rw [L.size] at hu
    obtain ⟨p,rfl⟩ := findingRuralCompassWithApex_aux_orig hu
    exact point p
  intro l hl
  rw [L.size] at hl
  obtain ⟨i,rfl⟩ := findingRuralCompassWithApex_aux_index hf.2.2 hl
  obtain ⟨j,hj⟩ := paths i
  have start := congrArg (fun P ↦ Path.v P 0) hj
  have stop := congrArg (fun P ↦ Path.v P (Fin.last _)) hj
  rw [(W.ends _).1,(H.ends _).1] at start
  rw [(W.ends _).2,(H.ends _).2] at stop
  have matchPt (p : Point (h+1)) (q : Point r) (eq : W.vertex p = H.vertex q) :
      d + p.val = q.val := by
    obtain ⟨y,hy,he⟩ := orig p
    obtain rfl := H.vertex.injective (eq.symm.trans he)
    rw [hy]
    exact Prod.ext (add_comm _ _) (add_comm _ _)
  have pair : (d+(apexCompasses_aux_pair i.val).1,d+(apexCompasses_aux_pair i.val).2) = apexCompasses_aux_pair j.val :=
    Prod.ext (matchPt _ _ start) (matchPt _ _ stop)
  dsimp only
  change (d+_,d+_) ∉ K.omitted ∧ _
  rw [pair]
  refine ⟨by simp [R.full],by rw [L.len,R.len,hj],?_,?_⟩
  · intro n hn
    rw [L.len] at hn
    have m := L.node i
    rw [hj] at m hn
    exact (m ⟨n,by omega⟩).trans (R.node j _).symm
  intro n hn
  rw [L.len] at hn
  have m := L.step i
  rw [hj] at m hn
  exact (m ⟨n,hn⟩).trans (R.step j _).symm

private theorem findingRuralCompassWithApex_aux_steps (full : H.omitted = ∅) (R : findingRuralCompassWithApex_aux_copy H K) :
    K.edges = e '' H.steps := by
  ext y
  constructor
  · intro hy
    obtain ⟨l,hl,_,i,hi,rfl⟩ := mem_iUnion₂.mp hy
    rw [R.size] at hl
    obtain ⟨a,rfl⟩ := findingRuralCompassWithApex_aux_index full hl
    rw [R.len] at hi
    exact ⟨_,mem_iUnion.mpr ⟨a,⟨i,hi⟩,rfl⟩,(R.step a ⟨i,hi⟩).symm⟩
  rintro ⟨x,hx,rfl⟩
  obtain ⟨a,j,rfl⟩ := mem_iUnion.mp hx
  have valid : apexCompasses_aux_pair a.val ∈ links K.h := by rw [R.size]; exact apexCompasses_aux_linkMem a.val
  exact mem_iUnion₂.mpr ⟨_,valid,⟨valid,by simp [R.full]⟩,j.val,
    by rw [R.len]; exact j.isLt,R.step a j⟩

private theorem findingRuralCompassWithApex_aux_ends (Z : Set J) :
    ends Γ (e '' Z) = v '' ((findingRuralCompassWithApex_aux_graph Γ v e).tail '' Z ∪ (findingRuralCompassWithApex_aux_graph Γ v e).head '' Z) := by
  ext x
  constructor
  · intro hx
    obtain ⟨_,⟨y,hy,rfl⟩,b,rfl⟩ := mem_iUnion₂.mp hx
    cases b
    · exact ⟨_,.inl ⟨_,hy,rfl⟩,v.apply_symm_apply _⟩
    exact ⟨_,.inr ⟨_,hy,rfl⟩,v.apply_symm_apply _⟩
  rintro ⟨_,⟨y,hy,rfl⟩|⟨y,hy,rfl⟩,rfl⟩
  · exact mem_iUnion₂.mpr ⟨_,⟨_,hy,rfl⟩,false,(v.apply_symm_apply _).symm⟩
  exact mem_iUnion₂.mpr ⟨_,⟨_,hy,rfl⟩,true,(v.apply_symm_apply _).symm⟩

private theorem findingRuralCompassWithApex_aux_vertices (full : H.omitted = ∅) (R : findingRuralCompassWithApex_aux_copy H K) :
    K.vertices = v '' H.vertices := by
  let G := findingRuralCompassWithApex_aux_graph Γ v e
  have vertex (i : ↥(H.omittedᶜ)) (j) : (H.route i).v j ∈ H.vertices := by
    by_cases h : (H.route i).v j ∈ ({(H.route i).v 0,(H.route i).v (Fin.last _)} : Set I)
    · rcases h with h|h
      · exact .inl ⟨_,((show _ = _ from h).trans (H.ends i).1).symm⟩
      exact .inl ⟨_,((show _ = _ from h).trans (H.ends i).2).symm⟩
    exact .inr (mem_iUnion.mpr ⟨i,⟨j,rfl⟩,h⟩)
  have both (x : J) (hx : x ∈ H.steps) : G.tail x ∈ H.vertices ∧ G.head x ∈ H.vertices := by
    obtain ⟨i,j,rfl⟩ := mem_iUnion.mp hx
    rcases (H.route i).step j with ⟨a,b⟩|⟨a,b⟩ <;> rw [show G.tail _ = _ from a,
      show G.head _ = _ from b] <;> exact ⟨vertex _ _,vertex _ _⟩
  unfold PlaneWall.Wall.vertices
  rw [findingRuralCompassWithApex_aux_steps full R,findingRuralCompassWithApex_aux_ends (v := v)]
  apply Subset.antisymm
  · rintro _ (⟨x,hx,rfl⟩|⟨_,⟨y,hy,rfl⟩|⟨y,hy,rfl⟩,rfl⟩)
    · rw [R.size] at hx
      obtain ⟨x,rfl⟩ := findingRuralCompassWithApex_aux_orig hx
      exact ⟨_,.inl ⟨x,rfl⟩,(R.orig x).symm⟩
    · exact ⟨_,(both y hy).1,rfl⟩
    exact ⟨_,(both y hy).2,rfl⟩
  rintro _ ⟨_,⟨p,rfl⟩|hm,rfl⟩
  · exact .inl ⟨p.val,by rw [R.size]; exact apexCompasses_aux_site _,R.orig _⟩
  obtain ⟨i,⟨j,rfl⟩,off⟩ := mem_iUnion.mp hm
  cases j using Fin.lastCases with
  | last => exact (off (.inr rfl)).elim
  | cast j =>
    right
    refine ⟨_,?_,rfl⟩
    have mem : (H.route i).e j ∈ H.steps := mem_iUnion.mpr ⟨i,j,rfl⟩
    rcases (H.route i).step j with ⟨a,_⟩|⟨_,b⟩
    · exact .inl ⟨_,mem,a⟩
    exact .inr ⟨_,mem,b⟩

end

section

open Set
open PlaneWall (links sites ends brickLinks Brick brickSites)

variable {Γ : PlaneWall.Graph U E} {v : I ≃ U} {e : J ≃ E}
  {H : Wall (findingRuralCompassWithApex_aux_graph Γ v e) r} {K : PlaneWall.Wall Γ}

-- A border link is incident with only one brick. An original border
-- vertex lies on such a link even at the two trimmed corners.
private theorem findingRuralCompassWithApex_aux_border [Fintype U] [Fintype E] (K : PlaneWall.Wall Γ)
    (full : K.omitted = ∅) {l : PlaneWall.Point × PlaneWall.Point} (hl : l ∈ links K.h)
    (bd : (l.1.2 = l.2.2 ∧ (l.1.2 = 1 ∨ l.1.2 = K.h)) ∨ l.2.1 ≤ 2 ∨ 2*K.h ≤ l.1.1+1)
    {x : U} {i} (hi : i ≤ K.length l) (eq : K.atStep l i = x) : x ∈ K.perimeter := by
  have ok : l ∈ links K.h \ K.omitted := ⟨hl,by simp [full]⟩
  have edge : ∃ f ∈ K.path l, x ∈ range (Γ f) := by
    rcases hi.eq_or_lt with rfl|lt
    · have pos := K.positive l ok
      have less : K.length l - 1 < K.length l := by omega
      obtain ⟨b,_,h⟩ := K.incident _ ok _ less
      rw [Nat.sub_add_cancel pos] at h
      exact ⟨_,⟨ok,_,less,rfl⟩,!b,h.trans eq⟩
    obtain ⟨b,h,_⟩ := K.incident _ ok _ lt
    exact ⟨_,⟨ok,_,lt,rfl⟩,b,h.trans eq⟩
  obtain ⟨f,hf,hx⟩ := edge
  have mem : f ∈ K.edges := mem_iUnion₂.mpr ⟨_,hl,hf⟩
  obtain ⟨b,hb⟩ := (brickIncidences K full).1 f mem
  have brick (c : Brick K.h) (hc : f ∈ K.brick c) : l ∈ brickLinks c := by
    obtain ⟨m,hm,hm',j,hj,he⟩ := mem_iUnion₂.mp hc
    obtain ⟨hl',k,hk,he'⟩ := hf
    have same : (m,j) = (l,k) := K.privateEdges (x₁ := (m,j)) (x₂ := (l,k))
      ⟨hm',hj⟩ ⟨hl',hk⟩ (he.trans he'.symm)
    rwa [← show m = l from congrArg Prod.fst same]
  refine mem_iUnion₂.mpr ⟨f,⟨mem,b,hb,?_⟩,hx⟩
  intro c hc
  have p := (brick b hb).2
  have q := (brick c hc).2
  simp only [brickSites,Set.mem_prod,Set.mem_Icc] at p q
  rcases hl.2.2 with a | ⟨a,odd⟩ <;> rw [a] at p q bd
  · exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  rw [Nat.odd_iff] at odd
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private theorem findingRuralCompassWithApex_aux_rim [Fintype U] [Fintype E] (hh : 3 ≤ r) (R : findingRuralCompassWithApex_aux_copy H K) :
    v '' H.rim ⊆ K.perimeter := by
  rintro _ ⟨z,hz,rfl⟩
  rcases hz with ⟨u,hu,rfl⟩|⟨i,⟨⟨j,rfl⟩,off⟩,bd⟩
  · change u.val.2 = 1 ∨ u.val.2 = r ∨ u.val.1 ≤ 2 ∨ 2*r ≤ u.val.1+1 at hu
    rw [← R.orig]
    have site : u.val ∈ sites K.h := by rw [R.size]; exact apexCompasses_aux_site _
    rw [← R.size] at hh
    have out : u.val.2 = 1 ∨ u.val.2 = K.h ∨ u.val.1 ≤ 2 ∨ 2*K.h ≤ u.val.1+1 := by
      rwa [R.size]
    generalize u.val = p at site out ⊢
    rcases p with ⟨x,y⟩
    let i := if (x ≤ 2 ∧ (x = 1 ∨ y = 1 ∨ y = K.h)) ∨
      (x+1 = 2*K.h ∧ 1 < y ∧ y < K.h) then x else x-1
    let l := ((i,y),(i+1,y))
    have hl : l ∈ links K.h := by
      refine ⟨?_,?_,.inl rfl⟩ <;>
        simp only [l,i,sites,Set.mem_ofPred_eq,ne_eq,Prod.mk.injEq] at site ⊢ <;>
        split_ifs at site ⊢ <;> omega
    have ok : l ∈ links K.h \ K.omitted := ⟨hl,by simp [R.full]⟩
    have bd : (l.1.2 = l.2.2 ∧ (l.1.2 = 1 ∨ l.1.2 = K.h)) ∨
        l.2.1 ≤ 2 ∨ 2*K.h ≤ l.1.1+1 := by
      dsimp at out
      simp only [sites,Set.mem_ofPred_eq] at site
      dsimp [l,i]
      split_ifs <;> omega
    by_cases eq : x = i
    · exact findingRuralCompassWithApex_aux_border K R.full hl bd (Nat.zero_le _) ((K.start _ ok).trans
        (congrArg K.vertex (Prod.ext eq.symm rfl)))
    have next : i+1 = x := by
      have : 1 ≤ x := site.1
      unfold i at eq ⊢
      split_ifs at eq ⊢ <;> omega
    exact findingRuralCompassWithApex_aux_border K R.full hl bd le_rfl ((K.finish _ ok).trans
      (congrArg K.vertex (Prod.ext next rfl)))
  have hl : apexCompasses_aux_pair i.val ∈ links K.h := by rw [R.size]; exact apexCompasses_aux_linkMem _
  refine findingRuralCompassWithApex_aux_border K R.full hl ?_ (show j.val ≤ K.length (apexCompasses_aux_pair i.val) by rw [R.len]; omega) (R.node i j)
  rw [R.size]
  exact bd

end

section

open Set
open PlaneWall (Joined)

variable {Γ : PlaneWall.Graph U E} {v : I ≃ U} {e : J ≃ E}
  {H : Wall (findingRuralCompassWithApex_aux_graph Γ v e) r} {K : PlaneWall.Wall Γ}

private theorem findingRuralCompassWithApex_aux_reach {X : Set U} {Y : Set J} {x y : U}
    (walk : Joined Γ (e '' Y) X x y) :
    (findingRuralCompassWithApex_aux_graph Γ v e).reaches (v ⁻¹' X) Y (v.symm x) (v.symm y) := by
  have inside (u) (h : u ∈ X) : v.symm u ∈ v ⁻¹' X := by simpa using h
  refine ⟨inside _ walk.1,inside _ walk.2.1,?_⟩
  have p := walk.2.2
  clear walk
  induction p with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨a,b,_,⟨f,hf,rfl⟩,t,rfl,rfl⟩ := step
    refine ih.tail ⟨inside _ a,inside _ b,f,hf,?_⟩
    cases t
    · exact .inl ⟨rfl,rfl⟩
    exact .inr ⟨rfl,rfl⟩

private theorem findingRuralCompassWithApex_aux_compass {Y : Set J} (verts : K.vertices = v '' H.vertices)
    (rim : v '' H.rim ⊆ K.perimeter) :
    v ⁻¹' K.compass (e '' Y) ⊆ H.compass Y := by
  have wall (x : I) (hx : v x ∈ K.vertices) : x ∈ H.vertices := by
    obtain ⟨y,hy,h⟩ := verts.subset hx
    exact v.injective h ▸ hy
  intro x h
  rcases h with hx|⟨u,hu,walk⟩
  · have mem : v x ∈ K.vertices := by
      obtain ⟨f,hf,hx⟩ := mem_iUnion₂.mp hx
      exact .inr (mem_iUnion₂.mpr ⟨f,hf.1,hx⟩)
    by_cases b : x ∈ H.rim
    · exact .inl b
    exact .inr ⟨x,⟨wall x mem,b⟩,b,b,.refl⟩
  have sub : v ⁻¹' K.perimeterᶜ ⊆ H.rimᶜ := fun i hi hi' ↦ hi (rim ⟨i,hi',rfl⟩)
  have path := findingRuralCompassWithApex_aux_reach (v := v) walk
  rw [v.symm_apply_apply] at path
  refine .inr ⟨_,⟨wall _ (by simpa using hu.1),sub path.1⟩,sub path.1,sub path.2.1,?_⟩
  refine Relation.ReflTransGen.mono ?_ _ _ path.2.2
  exact fun _ _ s ↦ ⟨sub s.1,sub s.2.1,s.2.2⟩

end

section

open Set
open PlaneWall (Joined corners)

variable {Γ : PlaneWall.Graph U E} {v : I ≃ U} {e : J ≃ E}
  {H : Wall (findingRuralCompassWithApex_aux_graph Γ v e) r} {K : PlaneWall.Wall Γ}

private theorem findingRuralCompassWithApex_aux_flat [Fintype U] [Fintype E] {Y : Set J}
    (full : H.omitted = ∅) (hh : 3 ≤ r) (R : findingRuralCompassWithApex_aux_copy H K) (flat : H.flat Y) :
    K.Flat (e '' Y) := by
  rintro ⟨D,hd,T,ht,off,l,q⟩
  let c := v.symm ∘ K.vertex ∘ corners K.h
  have hc : H.corners c := by
    intro i
    have site : corners r i ∈ PlaneWall.sites r := by
      fin_cases i <;> simp [corners,PlaneWall.sites] <;> (try split_ifs) <;> omega
    obtain ⟨p,hp⟩ := findingRuralCompassWithApex_aux_orig site
    refine ⟨p,?_,by rw [hp]; simp only [corners,Nat.even_iff]⟩
    change v.symm (K.vertex (corners K.h i)) = _
    rw [R.size,← hp,R.orig,v.symm_apply_apply]
  obtain ⟨P,hp,sub,es⟩ := findingRuralCompassWithApex_aux_path (findingRuralCompassWithApex_aux_reach (v := v) l)
  obtain ⟨Q,hq,sub',es'⟩ := findingRuralCompassWithApex_aux_path (findingRuralCompassWithApex_aux_reach (v := v) q)
  have both := findingRuralCompassWithApex_aux_compass (Y := Y) (findingRuralCompassWithApex_aux_vertices full R) (findingRuralCompassWithApex_aux_rim hh R)
  exact flat ⟨c,P,Q,hc,hp,hq,(off.preimage v).mono sub sub',
    union_subset (sub.trans ((preimage_mono hd).trans both))
      (sub'.trans ((preimage_mono ht).trans both)),union_subset es es'⟩

private theorem findingRuralCompassWithApex_aux_dividing [Fintype U] [Fintype E] {Y : Set J}
    (full : H.omitted = ∅) (R : findingRuralCompassWithApex_aux_copy H K)
    {W : Wall (findingRuralCompassWithApex_aux_graph Γ v e) (h+1)} {T : PlaneWall.Wall Γ}
    (hf : fullWall W) (L : findingRuralCompassWithApex_aux_copy W T) (divide : dividing H W Y) :
    PlaneWall.Dividing T K (e '' Y) := by
  intro x hx y hy path
  rw [findingRuralCompassWithApex_aux_vertices full R] at hy path
  rw [findingRuralCompassWithApex_aux_vertices hf.2.2 L] at hx hy
  rw [findingRuralCompassWithApex_aux_steps full R,← image_sdiff e.injective] at path
  have rim := findingRuralCompassWithApex_aux_rim (by have := hf.1; omega) L
  obtain ⟨P,⟨a,b⟩,sub,es⟩ := findingRuralCompassWithApex_aux_path (findingRuralCompassWithApex_aux_reach (v := v) path)
  apply divide
  refine ⟨P,?_,?_,?_,es⟩
  · rw [a]
    refine ⟨?_,fun he ↦ hx.2 (rim ⟨_,he,v.apply_symm_apply _⟩)⟩
    obtain ⟨u,hu,h⟩ := hx.1
    rwa [← h,v.symm_apply_apply]
  · rw [b]
    refine ⟨?_,fun he ↦ hy.2 ⟨_,he,v.apply_symm_apply _⟩⟩
    obtain ⟨u,hu,h⟩ := hy.1
    rwa [← h,v.symm_apply_apply]
  refine disjoint_left.mpr fun u hu hw ↦ ?_
  rcases sub hu.1 with off|inPair
  · exact off ⟨u,hw,rfl⟩
  apply hu.2
  rw [a,b]
  exact inPair.imp (fun h ↦ (v.eq_symm_apply.mpr h)) (fun h ↦ v.eq_symm_apply.mpr h)

private theorem findingRuralCompassWithApex_aux_allowed (R : findingRuralCompassWithApex_aux_copy H K) (full : H.omitted = ∅) (X : Set I) :
    e '' ((findingRuralCompassWithApex_aux_graph Γ v e).induced Xᶜ ∪ H.steps) =
      PlaneWall.induced Γ univ (v '' X)ᶜ ∪ K.edges := by
  rw [image_union,findingRuralCompassWithApex_aux_steps full R]
  congr 1
  ext f
  obtain ⟨j,rfl⟩ := e.surjective f
  rw [e.injective.mem_set_image]
  have h (x : U) : x ∈ v '' X ↔ v.symm x ∈ X := by
    rw [← v.injective.mem_set_image (a := v.symm x),v.apply_symm_apply]
  change (v.symm (Γ (e j) false) ∉ X ∧ v.symm (Γ (e j) true) ∉ X) ↔
    e j ∈ (univ : Set E) ∧ range (Γ (e j)) ⊆ (v '' X)ᶜ
  simp only [range_subset_iff,mem_compl_iff,h,Bool.forall_bool,mem_univ,true_and]

end

section

open scoped PlaneWall
open Set
open PlaneWall (Central Pieces Supports FlatWalls Region bands ends diskB)

variable {p b α p' : ℕ} {A : Central p b α} {P : Pieces A} {S : Supports P p'}

theorem findingRuralCompassWithApex_aux_walls
    (data : findingRuralCompassWithApex_aux_family S h r) :
    ∃ F : FlatWalls S, F.h = h ∧ F.H'.h = r + 1 := by
  obtain ⟨u,m,v,e,H,X,W,B,full,large,sub,flat,band,few⟩ := data
  obtain ⟨K,R⟩ := findingRuralCompassWithApex_aux_convert H full.2.2
  have hf (i) : fullWall (W i) := (flat.2.2 i).1.1
  choose T L using fun i ↦ findingRuralCompassWithApex_aux_convert (W i) (hf i).2.2
  refine ⟨⟨K,R.full,?_,?_,v '' X,?_,h,⟨(hf 0).1,(hf 0).2.1⟩,T,
    fun i ↦ ⟨(L i).size,findingRuralCompassWithApex_aux_sub R (L i) (flat.2.2 i).1⟩,?_,?_,?_,?_,B,band,few⟩,rfl,R.size⟩
  · rw [R.size,Nat.add_sub_cancel]
    exact ⟨full.2.1,large⟩
  · rw [findingRuralCompassWithApex_aux_steps full.2.2 R]
    exact image_subset_iff.mpr sub
  · rw [ncard_image_of_injective _ v.injective]
    exact flat.1
  · intro i j ne
    rw [findingRuralCompassWithApex_aux_vertices (hf i).2.2 (L i),findingRuralCompassWithApex_aux_vertices (hf j).2.2 (L j)]
    exact disjoint_image_of_injective v.injective (flat.2.1 ne)
  · intro i
    rw [findingRuralCompassWithApex_aux_vertices (hf i).2.2 (L i)]
    exact disjoint_image_of_injective v.injective (flat.2.2 i).2.1.symm
  · intro i
    rw [← findingRuralCompassWithApex_aux_allowed R full.2.2]
    exact findingRuralCompassWithApex_aux_flat (hf i).2.2 (Nat.succ_le_succ (hf i).1) (L i) (flat.2.2 i).2.2.1
  intro i
  rw [← findingRuralCompassWithApex_aux_allowed R full.2.2]
  exact findingRuralCompassWithApex_aux_dividing full.2.2 R (hf i) (L i) (flat.2.2 i).2.2.2

-- Conclusion of the selection step, with the incidences required for
-- partial compression. The height is specified before passing to a tail.
def findingRuralCompassWithApex_aux_selected (F : FlatWalls S) (j : Fin 4) :=
  let H := F.H j
  let D := H.compass F.remaining
  let K := PlaneWall.induced S.Γ F.remaining D
  H.Flat F.remaining ∧ PlaneWall.Rural S.Γ D K (H.vertex ∘ PlaneWall.corners H.h) ∧
  D ⊆ F.Vin ∧ ∀ e, (range (S.Γ e) ∩ D).Nonempty → e ∈ P.exposed (P.inner F.bandA)

private theorem findingRuralCompassWithApex_aux_pick (A : ℕ → Central p b α) (P : ∀ i, Pieces (A i))
    (S : ∀ i, Supports (P i) p')
    (pol : (∀ i, (P i).U = (A i).checkV) ∨ (∀ i, (P i).U = dual (A i).checkV))
    (grow : Tendsto (fun i ↦ (A i).Hc.h) atTop atTop) (h : ℕ) (hh : 2 ≤ h) (ev : Even h) :
    ∀ᶠ i in atTop, ∃ F : FlatWalls (S i), F.h = h ∧ ∃ j, findingRuralCompassWithApex_aux_selected F j := by
  obtain ⟨r,host⟩ := findingRuralCompassWithApex_aux_height p' h
  filter_upwards [findingRuralCompassWithApex_aux_families A P S pol grow h r (host hh ev),
    grow.eventually (apexCompasses p b α p')] with i family compass
  obtain ⟨F,size,_⟩ := findingRuralCompassWithApex_aux_walls family
  obtain ⟨_,_,⟨j,off⟩,claim⟩ := compass (A i) rfl (P i) (S i) F
  exact ⟨F,size,j,(claim j off).2.2⟩

end

section

open scoped PlaneWall
open Set
open PlaneWall (Central links sites squareLabels)

variable {p b α : ℕ} (A : Central p b α)

theorem findingRuralCompassWithApex_aux_regular [Fintype E] (V : BinarySpace E) {X Y : Set E}
    (sub : X ⊆ Y) (reg : Regular (proj V Y)) : Regular (proj V X) := by
  let Z := (Subtype.val : Y → E) ⁻¹' X
  let f : X ≃ Z :=
    ⟨fun x ↦ ⟨⟨x.val,sub x.property⟩,x.property⟩,fun z ↦ ⟨z.val.val,z.property⟩,
      fun _ ↦ rfl,fun _ ↦ rfl⟩
  have small : Shared.Binary.Regular (proj (proj V Y) Z) :=
    ((regular_iff _).mp reg).project Z
  have g := (Shared.Binary.regular_copies_equiv_iff f _).mpr small
  unfold Shared.Replication.copies proj at g
  rw [← Submodule.map_comp,← Submodule.map_comp] at g
  exact g

theorem findingRuralCompassWithApex_aux_inner :
    A.Hc.edges ⊆ A.H.edges ∧ Regular A.checkV := by
  have shifted {u} (hu : u ∈ sites A.Hc.h) : A.d + u ∈ A.S :=
    (A.margin u ⟨⟨hu.1,hu.2.2.1⟩,hu.2.1,hu.2.2.2.1⟩).1
  have orig {u} (hu : u ∈ sites A.Hc.h) : A.d + u ∈ sites A.H.h := by
    have h := shifted hu
    obtain ⟨_,_,_,_,_,eq⟩ := A.square
    rw [eq] at h
    exact h.1
  have path (e) (he : e ∈ A.Hc.edges) :
      ∃ l ∈ links A.H.h, l.1 ∈ A.S ∧ e ∈ A.H.path l := by
    obtain ⟨l,hl,_,i,hi,rfl⟩ := mem_iUnion₂.mp he
    obtain ⟨off,len,_,edge⟩ := A.subwall.2.2.2.2.2.2 l hl
    have ok : (A.d+l.1,A.d+l.2) ∈ links A.H.h := by
      refine ⟨orig hl.1,orig hl.2.1,?_⟩
      rcases hl.2.2 with h | ⟨h,ho⟩
      · left
        rw [h]
        exact Prod.ext (Nat.add_assoc _ _ _).symm rfl
      right
      rw [h]
      refine ⟨Prod.ext rfl (Nat.add_assoc _ _ _).symm,?_⟩
      simp only [Prod.fst_add,Prod.snd_add]
      obtain ⟨a,ha⟩ := A.subwall.2.1
      obtain ⟨b,hb⟩ := A.subwall.2.2.1
      rw [Nat.odd_iff] at ho ⊢
      omega
    exact ⟨_,ok,shifted hl.1,⟨ok,off⟩,i,hi.trans_eq len,(edge i hi).symm⟩
  constructor
  · intro e he
    obtain ⟨l,hl,_,h⟩ := path e he
    exact mem_iUnion₂.mpr ⟨l,hl,h⟩
  refine findingRuralCompassWithApex_aux_regular A.Att ?_ A.regular
  rintro e (he|⟨Q,hq,he⟩)
  · obtain ⟨l,hl,hs,h⟩ := path e he
    exact .inl (mem_iUnion₂.mpr ⟨l,⟨hl,hs⟩,h⟩)
  obtain ⟨u,hu,active⟩ := hq.2
  exact .inr ⟨Q,⟨hq.1,_,active,shifted hu.1⟩,he⟩

-- Restoring unrestricted coordinates outside the central ground set
-- preserves the orders of cuts supported on the original coordinates.
def findingRuralCompassWithApex_aux_restore {X : Set E} (V : BinarySpace X) : BinarySpace E :=
  V.comap (read (ZMod 2) Subtype.val)

private theorem findingRuralCompassWithApex_aux_restoreProj {X : Set E} (V : BinarySpace X) :
    sect (findingRuralCompassWithApex_aux_restore V) X = V ∧ proj (findingRuralCompassWithApex_aux_restore V) X = V := by
  have small : proj (findingRuralCompassWithApex_aux_restore V) X ≤ V := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx
  have large : V ≤ sect (findingRuralCompassWithApex_aux_restore V) X := by
    intro x hx
    let y (e : E) := if h : e ∈ X then x ⟨e,h⟩ else 0
    have eq : read (ZMod 2) (Subtype.val : X → E) y = x := by
      funext e
      simp [read,y]
    refine ⟨y,⟨?_,LinearMap.mem_ker.mpr ?_⟩,eq⟩
    · exact Submodule.mem_comap.mpr (eq.symm ▸ hx)
    funext e
    exact dite_eq_right e.property
  have le : sect (findingRuralCompassWithApex_aux_restore V) X ≤ proj (findingRuralCompassWithApex_aux_restore V) X :=
    Shared.Binary.sectionSpace_le_project _ _
  exact ⟨le_antisymm (le.trans small) large,le_antisymm small (large.trans le)⟩

private theorem findingRuralCompassWithApex_aux_restoreConn [Fintype E] {X : Set E} (V : BinarySpace X) (Y : Set X) :
    conn (findingRuralCompassWithApex_aux_restore V) (Subtype.val '' Y) = conn V Y := by
  obtain ⟨a,b⟩ := findingRuralCompassWithApex_aux_restoreProj V
  have split : PlaneWall.Splits (findingRuralCompassWithApex_aux_restore V) X := by
    rw [PlaneWall.Splits,conn,a,b,Nat.sub_self]
  have miss : (Subtype.val : ↥(Xᶜ) → E) ⁻¹' (Subtype.val '' Y) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro u ⟨i,_,eq⟩
    exact u.property (eq ▸ i.property)
  rw [(projectionRanks _ _).2.2.2 X split,a,preimage_image_eq _ Subtype.val_injective,miss]
  simp [conn_eq]

private theorem findingRuralCompassWithApex_aux_cycles (y : A.E → ZMod 2) (_ : y ≠ 0) (sub : support y ⊆ A.Hc.edges) :
    y ∈ dual (findingRuralCompassWithApex_aux_restore A.checkV) ↔ PlaneWall.odd A.G y = 0 := by
  let x := read (ZMod 2) (Subtype.val : A.R → A.E) y
  have zero (u) (hu : u ∉ A.Hc.edges) : y u = 0 := by_contra fun h ↦ hu (sub h)
  have ext : A.extend x = y := by
    funext i
    by_cases h : i ∈ A.R
    · simp [PlaneWall.Central.extend,h,x,read]
    simp only [PlaneWall.Central.extend,dite_eq_right h,zero i (fun hi ↦ h (.inl hi))]
  have pol : y ∈ dual (findingRuralCompassWithApex_aux_restore A.checkV) ↔ x ∈ dual A.checkV := by
    have main := (dualProjectionRank (findingRuralCompassWithApex_aux_restore A.checkV) A.R).1
    rw [(findingRuralCompassWithApex_aux_restoreProj A.checkV).2] at main
    rw [main]
    constructor
    · intro h
      exact ⟨y,⟨h,LinearMap.mem_ker.mpr (funext fun u ↦ zero _ (fun hu ↦ u.property (.inl hu)))⟩,rfl⟩
    rintro ⟨w,⟨hw,hz⟩,eq⟩
    have same : w = y := by
      funext i
      by_cases hi : i ∈ A.R
      · exact congrFun eq ⟨i,hi⟩
      exact (congrFun (LinearMap.mem_ker.mp hz) ⟨i,hi⟩).trans (zero i (fun h ↦ hi (.inl h))).symm
    rwa [← same]
  have off : A.FR.indicator y = 0 := by
    funext i
    by_cases h : i ∈ A.FR
    · obtain ⟨Q,hq,hq'⟩ := h
      rw [indicator_of_mem (show i ∈ A.FR from ⟨Q,hq,hq'⟩)]
      exact zero _ (fun hi ↦ hq.1.1 hq' ((findingRuralCompassWithApex_aux_inner A).1 hi))
    exact indicator_of_notMem h _
  have wall : A.Hc.edges.indicator y = y := by
    funext i
    by_cases hi : i ∈ A.Hc.edges
    · exact indicator_of_mem hi _
    exact (indicator_of_notMem hi y).trans (zero i hi).symm
  rw [pol,(apexCentralSpaces A).2]
  dsimp only
  rw [ext,off,wall]
  simp [PlaneWall.Central.TR,PlaneWall.Central.charge]

end

section

open Set
open scoped PlaneWall
open PlaneWall (Central Brick brickLinks brickSites links)

variable {Γ : PlaneWall.Graph U E} {H : PlaneWall.Wall Γ}

private theorem findingRuralCompassWithApex_aux_alive (full : H.omitted = ∅) (hh : 3 ≤ H.h) (j : Brick H.h) :
    (H.brick j).Nonempty := by
  have hit : ∃ l, l ∈ brickLinks j := by
    by_cases h : j.2.val + 1 < H.h-1
    · obtain ⟨l,hl,_⟩ := (brickArray H.h H.order j (j.1,⟨_,h⟩)).1 rfl rfl
      exact ⟨_,hl.1⟩
    let i : Fin (H.h-1) := ⟨j.2.val-1,by omega⟩
    obtain ⟨l,hl,_⟩ := (brickArray H.h H.order (j.1,i) j).1 rfl
      (show j.2.val-1+1 = j.2.val by omega)
    exact ⟨_,hl.2⟩
  obtain ⟨l,hl⟩ := hit
  have ok : l ∈ links H.h \ H.omitted := ⟨hl.1,by simp [full]⟩
  exact ⟨_,mem_iUnion₂.mpr ⟨l,hl,ok,0,H.positive l ok,rfl⟩⟩

private theorem findingRuralCompassWithApex_aux_smallMono {X Y : Set E} {k : ℕ} (hx : H.Small k X)
    (sub : ∀ f ∈ H.edges, f ∈ Y → f ∈ X) : H.Small k Y := by
  constructor
  · refine le_trans (ncard_le_ncard ?_) hx.1
    rintro j ⟨f,hf,hy⟩
    refine ⟨f,hf,sub _ ?_ hy⟩
    obtain ⟨l,hl,h⟩ := mem_iUnion₂.mp hf
    exact mem_iUnion₂.mpr ⟨l,hl.1,h⟩
  have fin : (links H.h).Finite := Set.finite_coe_iff.mp inferInstance
  have res : {l ∈ links H.h | (H.path l ∩ X).Nonempty}.Finite := fin.subset fun _ h ↦ h.1
  refine le_trans (ncard_le_ncard ?_ res) hx.2
  rintro l ⟨hl,f,hf,hy⟩
  exact ⟨hl,f,hf,sub f (mem_iUnion₂.mpr ⟨l,hl,hf⟩) hy⟩

private theorem findingRuralCompassWithApex_aux_single [Fintype U] [Fintype E] (H : PlaneWall.Wall Γ)
    (full : H.omitted = ∅) (x : E) : H.Small 10 {x} := by
  by_cases hx : x ∈ H.edges
  swap
  · have small : H.Small 10 ∅ := by simp [PlaneWall.Wall.Small]
    exact findingRuralCompassWithApex_aux_smallMono small (by rintro f hf rfl; exact (hx hf).elim)
  obtain ⟨l,hl,ok,i,hi,rfl⟩ := mem_iUnion₂.mp hx
  have same {m} (hm : H.edge l i ∈ H.path m) : m = l := by
    obtain ⟨k,j,hj,eq⟩ := hm
    exact congrArg Prod.fst (H.privateEdges (x₁ := (m,j)) (x₂ := (l,i)) ⟨k,hj⟩ ⟨ok,hi⟩ eq)
  constructor
  · have few := (brickIncidences H full).2.1 _ hl.1
    refine le_trans (ncard_le_ncard ?_) (few.trans (by decide : 3 ≤ (13*10)^2))
    rintro b ⟨_,hb,rfl⟩
    obtain ⟨m,hm,h⟩ := mem_iUnion₂.mp hb
    exact same h ▸ hm.2.1
  have sub : {m ∈ links H.h | (H.path m ∩ {H.edge l i}).Nonempty} ⊆ {l} := by
    rintro _ ⟨_,_,h,rfl⟩
    exact same h
  exact (ncard_le_ncard sub).trans (by simp)

end

section

open scoped PlaneWall
open Set
open PlaneWall (Central Brick)
open BinaryReduction (SmallSideDesignation)

variable {p b α : ℕ} (A : Central p b α)

def findingRuralCompassWithApex_aux_small (k : ℕ) (Y : Set A.R) :=
  conn A.checkV Y < k+1 ∧ A.Hc.Small k (Subtype.val '' Y)

private theorem findingRuralCompassWithApex_aux_avoid {k : ℕ} (hh : 3 ≤ A.Hc.h) (large : 3*(13*k)^2 < (A.Hc.h-1)^2)
    (X Y Z : Set A.R) (hx : findingRuralCompassWithApex_aux_small A k X) (hy : findingRuralCompassWithApex_aux_small A k Y) (hz : findingRuralCompassWithApex_aux_small A k Z) :
    X ∪ Y ∪ Z ≠ univ := by
  intro cov
  let meets (D : Set A.R) := {j | (A.Hc.brick j ∩ Subtype.val '' D).Nonempty}
  have le : (univ : Set (Brick A.Hc.h)) ⊆ meets X ∪ meets Y ∪ meets Z := by
    intro j _
    obtain ⟨e,he⟩ := findingRuralCompassWithApex_aux_alive A.subwall.1 hh j
    have wall : e ∈ A.Hc.edges := by
      obtain ⟨l,hl,h⟩ := mem_iUnion₂.mp he
      exact mem_iUnion₂.mpr ⟨l,hl.1,h⟩
    let u : A.R := ⟨e,.inl wall⟩
    have hit (D) (h : u ∈ D) : j ∈ meets D := ⟨e,he,u,h,rfl⟩
    rcases cov.symm.subset (mem_univ u) with (h|h)|h
    · exact .inl (.inl (hit _ h))
    · exact .inl (.inr (hit _ h))
    exact .inr (hit _ h)
  have few := (ncard_le_ncard le).trans ((ncard_union_le _ _).trans
    (Nat.add_le_add ((ncard_union_le _ _).trans (Nat.add_le_add hx.2.1 hy.2.1)) hz.2.1))
  rw [ncard_univ,Brick,Nat.card_prod,Nat.card_fin,← sq] at few
  omega

theorem findingRuralCompassWithApex_aux_designation (k : ℕ) (hk : 10 ≤ k) (high : (13*k) < A.Hc.h-1)
    (large : 3*(13*k)^2 < (A.Hc.h-1)^2) : SmallSideDesignation A.checkV (k+1) (findingRuralCompassWithApex_aux_small A k) := by
  have avoid := findingRuralCompassWithApex_aux_avoid A (by omega) large
  refine ⟨fun _ h ↦ h.1,?_,?_,avoid⟩
  · intro Y h
    constructor
    · intro a b'
      exact avoid _ _ _ a b' a (by simp)
    intro miss
    let X := Subtype.val '' Y
    have bound : conn (findingRuralCompassWithApex_aux_restore A.checkV) X ≤ k := by
      unfold X
      rw [findingRuralCompassWithApex_aux_restoreConn]
      exact Nat.le_of_lt_succ h
    -- The small-shore conclusion of Lemma D.15 for this cut.
    obtain ⟨W,hW,hw⟩ : ∃ W ∈ ({X,Xᶜ} : Set (Set _)), A.Hc.Small k W := by
      exact ((mixedBricks A.Hc A.subwall.1 _ (findingRuralCompassWithApex_aux_cycles A) X k bound).2.1
        (by omega)).1
    rcases hW with eq|eq
    · rw [show W = X from eq] at hw
      exact ⟨h,hw⟩
    have small : A.Hc.Small k Xᶜ := (show W = Xᶜ from eq) ▸ hw
    exfalso
    apply miss
    refine ⟨?_,findingRuralCompassWithApex_aux_smallMono small ?_⟩
    · rwa [conn_eq,Shared.Binary.cutOrder_compl,← conn_eq]
    rintro _ _ ⟨i,hi,rfl⟩
    exact fun h' ↦ hi (Subtype.val_injective.mem_set_image.mp h')
  intro e he
  refine ⟨he,?_⟩
  rw [image_singleton]
  have sm := findingRuralCompassWithApex_aux_single A.Hc A.subwall.1 e.val
  have le := Nat.pow_le_pow_left (Nat.mul_le_mul_left 13 hk) 2
  exact ⟨sm.1.trans le,sm.2.trans (Nat.mul_le_mul_left _ le)⟩

end

section

open Set
open scoped PlaneWall
open PlaneWall (Central ConnectedSpace GraphicTests Component PieceClasses PieceDevice coset PiecesOf)
open Shared.Binary (mem_sectionSpace cutOrder_dual cutOrder_eq_distance
  sectionSpace_le_project cutOrder_eq_zero_iff)

variable {p b α : ℕ}

theorem findingRuralCompassWithApex_aux_pieceBound [Fintype E] (V : BinarySpace E)
    {Y S : Set E} (sub : Y ⊆ S) (comp : Component (sect V S) (Subtype.val ⁻¹' Y)) :
    conn V Y ≤ conn V S := by
  let f := read (ZMod 2) (Set.inclusion sub)
  have projEq : (proj V S).map f = proj V Y := by rw [proj,← Submodule.map_comp]; rfl
  have sectEq : (sect V S).map f = sect V Y := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨u,hu,hz,eq⟩ := mem_sectionSpace.mp (comp.2.1 x hx)
      refine mem_sectionSpace.mpr ⟨_,hu,?_,?_⟩
      · funext i
        by_cases h : i.val ∈ S
        · exact (congrFun eq ⟨i.val,h⟩).trans (indicator_of_notMem
            (show (⟨i.val,h⟩ : S) ∉ Subtype.val ⁻¹' Y from i.property) x)
        exact congrFun hz ⟨i.val,h⟩
      exact funext fun i ↦ (congrFun eq (Set.inclusion sub i)).trans
        (indicator_of_mem (show Set.inclusion sub i ∈ Subtype.val ⁻¹' Y from i.property) x)
    intro x hx
    obtain ⟨u,hu,hz,rfl⟩ := mem_sectionSpace.mp hx
    exact ⟨_,mem_sectionSpace.mpr ⟨u,hu,funext fun i ↦
      congrFun hz ⟨i.val,fun hy ↦ i.property (sub hy)⟩,rfl⟩,rfl⟩
  rw [conn_eq,conn_eq,cutOrder_eq_distance,cutOrder_eq_distance,← sect_eq,← proj_eq,← sectEq,← projEq]
  exact Shared.Binary.distance_map_le _ _ f

end

section

open Set
open scoped PlaneWall
open PlaneWall (Central ConnectedSpace GraphicTests Component PieceClasses PieceDevice coset PiecesOf
  Exposes Pieces deviceSet)

variable {p b α : ℕ}

theorem findingRuralCompassWithApex_aux_compEq {V : BinarySpace E} {A B : Set E} (a : Component V A)
    (b : Component V B) {x : E} (h : x ∈ A) (k : x ∈ B) : A = B := by
  have both (y) (hy : y ∈ V) : (A ∩ B).indicator y ∈ V := by
    rw [← indicator_indicator]
    exact a.2.1 _ (b.2.1 _ hy)
  exact (a.2.2 _ inter_subset_left ⟨x,h,k⟩ both).symm.trans
    (b.2.2 _ inter_subset_right ⟨x,h,k⟩ both)

def findingRuralCompassWithApex_aux_cells (V : BinarySpace E) (g : Set (Set E)) :=
  {Y ∈ PiecesOf V g | Y ⊆ ⋃₀ g}

theorem findingRuralCompassWithApex_aux_cell {V : BinarySpace E} {g : Set (Set E)} {Y : Set E}
    (hy : Y ∈ findingRuralCompassWithApex_aux_cells V g) :
    ∃ S ∈ g, Y ⊆ S ∧ Component (sect V S) (Subtype.val ⁻¹' Y) := by
  rcases hy.1 with h|⟨e,he,rfl⟩
  · exact h
  exact (he (hy.2 (mem_singleton _))).elim

end

section

open scoped PlaneWall
open PlaneWall (Central Pieces Supports FlatWalls)

variable {p b α p' : ℕ}

def findingRuralCompassWithApex_aux_ready {A : Central p b α} {P : Pieces A}
    {S : Supports P p'} (F : FlatWalls S) (j : Fin 4) :=
  findingRuralCompassWithApex_aux_selected F j ∧
  (∀ Y ∈ P.family, (Y ∩ A.fringe).Nonempty → Y ∈ P.outer F.bandA) ∧
  PlaneWall.ends S.Γ (P.exposed (P.inner F.bandA)) ∩
    PlaneWall.ends S.Γ (P.exposed (P.outer F.bandA)) ⊆
    PlaneWall.ends S.Γ (P.supportEdges F.bandA)

-- The polarity is chosen once for the sequence. After this choice the
-- disk widths diverge, so each prescribed even height is eventually available.
theorem findingRuralCompassWithApex_aux_selection (A : ℕ → Central p b α)
    (grow : Tendsto (fun i ↦ (A i).Hc.h) atTop atTop)
    (sup : ∀ᶠ h in atTop, ∀ Z : Central p b α, Z.Hc.h = h →
      Nonempty (Pieces Z) ∧ ∀ P : Pieces Z, Nonempty (Supports P p')) :
    ∃ (s : ℕ → ℕ) (pol : Bool)
      (P : ∀ i, Pieces (A (s i))) (S : ∀ i, Supports (P i) p')
      (F : ∀ i, FlatWalls (S i)) (j : ℕ → Fin 4),
      StrictMono s ∧ ∀ i, (P i).U =
        (if pol then dual (A (s i)).checkV else (A (s i)).checkV) ∧
        (F i).h = 2*(i+1) ∧ findingRuralCompassWithApex_aux_ready (F i) (j i) := by
  obtain ⟨τ,hτ,all⟩ := extraction_of_eventually_atTop (grow.eventually sup)
  let P (i) := Classical.choice ((all i (A (τ i)) rfl).1)
  let S (i) := Classical.choice ((all i (A (τ i)) rfl).2 (P i))
  have one : ∃ z : Bool, ∃ᶠ i in atTop, (P i).U =
      if z then dual (A (τ i)).checkV else (A (τ i)).checkV := by
    rcases frequently_or_distrib.mp
      (Eventually.of_forall (f := atTop) fun i ↦ (P i).polarity).frequently with h|h
    · exact ⟨false,h⟩
    exact ⟨true,h⟩
  obtain ⟨z,freq⟩ := one
  obtain ⟨σ,hσ,chosen⟩ := extraction_of_frequently_atTop freq
  let B := A ∘ τ ∘ σ
  have pol : (∀ i, (P (σ i)).U = (B i).checkV) ∨
      (∀ i, (P (σ i)).U = dual (B i).checkV) := by
    cases z
    · exact .inl chosen
    exact .inr chosen
  have big : Tendsto (fun i ↦ (B i).Hc.h) atTop atTop :=
    grow.comp (hτ.comp hσ).tendsto_atTop
  have heights (n : ℕ) : ∀ᶠ i in atTop, ∃ F : FlatWalls (S (σ i)),
      F.h = 2*(n+1) ∧ ∃ j, findingRuralCompassWithApex_aux_ready F j := by
    filter_upwards [findingRuralCompassWithApex_aux_pick B (fun i ↦ P (σ i)) (fun i ↦ S (σ i)) pol big
        (2*(n+1)) (by omega) (even_two_mul _),
      big.eventually (apexBandSeparation p b α p')] with i pick sep
    obtain ⟨F,h,j,r⟩ := pick
    obtain ⟨_,_,fringe,_,border⟩ := sep (B i) rfl (P (σ i)) (S (σ i)) F
    exact ⟨F,h,j,r,fringe,border⟩
  obtain ⟨ρ,hρ,walls⟩ := extraction_forall_of_eventually heights
  choose F size hit using walls
  choose j ready using hit
  exact ⟨τ ∘ σ ∘ ρ,z,fun i ↦ P (σ (ρ i)),fun i ↦ S (σ (ρ i)),F,j,
    hτ.comp (hσ.comp hρ),fun i ↦ ⟨chosen _,size i,ready i⟩⟩

end

section

open Set
open scoped PlaneWall
open PlaneWall (Central Pieces deviceSet)
open Shared.Binary (cutOrder project cutOrder_add_finrank cutOrder_dual cutOrder_le_card
  finrank_project_submodular branchAtMost_width)

-- Deleting a whole piece costs at most its connectivity in lifting a cut.
-- The rank of the omitted labels cancels against the loss in total rank.
private theorem findingRuralCompassWithApex_aux_liftCut [Fintype E] (V : BinarySpace E) (Y : Set E) (X : Set ↥(Yᶜ)) :
    cutOrder V (Subtype.val '' X) ≤ cutOrder (project V Yᶜ) X + cutOrder V Y := by
  let i := (Subtype.val : ↥(Yᶜ) → E)
  have rank (Z : Set ↥(Yᶜ)) :
      finrank (ZMod 2) (project V (i '' Z)) = finrank (ZMod 2) (project (project V Yᶜ) Z) := by
    have image : i '' Z = range (i ∘ (Subtype.val : Z → ↥(Yᶜ))) := by
      ext x
      exact ⟨fun ⟨a,ha,h⟩ ↦ ⟨⟨a,ha⟩,h⟩,fun ⟨a,h⟩ ↦ ⟨a.val,a.property,h⟩⟩
    rw [image,Shared.Trace.finrank_project_range,project,project,← Submodule.map_comp]
    rfl
  have cover : (i '' X)ᶜ = i '' Xᶜ ∪ Y := by
    ext e
    constructor
    · intro he
      by_cases hy : e ∈ Y
      · exact Or.inr hy
      exact Or.inl ⟨⟨e,hy⟩,fun ha ↦ he ⟨_,ha,rfl⟩,rfl⟩
    rintro (⟨a,ha,rfl⟩|hy) ⟨b,hb,eq⟩
    · exact ha (Subtype.val_injective eq ▸ hb)
    exact b.property (show i b ∈ Y from eq.symm ▸ hy)
  have left := cutOrder_add_finrank V (i '' X)
  rw [cover,rank] at left
  have right := cutOrder_add_finrank (project V Yᶜ) X
  have sub := finrank_project_submodular V (i '' Xᶜ) Y
  rw [rank] at sub
  have total := cutOrder_add_finrank V Y
  change cutOrder V (i '' X) ≤ _
  omega

private theorem findingRuralCompassWithApex_aux_liftLayout [Fintype E] {V : BinarySpace E} {Y : Set E} {X : Set ↥(Yᶜ)}
    {w k : ℕ} (tree : Shared.Binary.Layout (project V Yᶜ) w X) (cost : w + cutOrder V Y ≤ k) :
    Shared.Binary.Layout V k (Subtype.val '' X) := by
  have bound (Z) (hz : cutOrder (project V Yᶜ) Z ≤ w) :=
    (findingRuralCompassWithApex_aux_liftCut V Y Z).trans ((Nat.add_le_add_right hz _).trans cost)
  induction tree with
  | leaf size cut =>
    apply Shared.Binary.Layout.leaf _ (bound _ cut)
    rw [Nat.card_coe_set_eq] at size ⊢
    exact le_trans Set.ncard_image_le size
  | fork dis _ _ cut ih it =>
    rw [image_union]
    exact Shared.Binary.Layout.fork (disjoint_image_of_injective Subtype.val_injective dis)
      ih it (by rw [← image_union]; exact bound _ cut)

private theorem findingRuralCompassWithApex_aux_shore [Fintype E] {V : BinarySpace E} {Y : Set E} {k : ℕ}
    {small : Set E → Prop} (tangle : Shared.Flag.Tangle V k small) (tree : Shared.Binary.Layout V k Y) : small Y := by
  induction tree with
  | @leaf S size _ =>
    rcases S.eq_empty_or_nonempty with eq|⟨i,hi⟩
    · exact eq.symm ▸ tangle.empty
    rw [Nat.card_coe_set_eq,ncard_le_one_iff_subsingleton] at size
    rw [size.eq_singleton_of_mem hi]
    exact tangle.single i
  | fork _ left right cut ih it => exact tangle.union left.cut_le right.cut_le ih it cut

theorem findingRuralCompassWithApex_aux_wide {p b α : ℕ} (A : Central p b α) (P : Pieces A)
    (k : ℕ) (hk : 10 ≤ k) (high : 13*k < A.Hc.h-1) (large : 3*(13*k)^2 < (A.Hc.h-1)^2)
    (i : Fin P.D.count) : k < branchWidth (proj P.U (deviceSet P.D i)ᶜ) + 2 := by
  have d := findingRuralCompassWithApex_aux_designation A k hk high large
  have order (S) : cutOrder P.U S = conn A.checkV S := by
    rw [conn_eq]
    rcases P.polarity with eq|eq
    · rw [eq]
    rw [eq,dual_eq,cutOrder_dual]
  have tangle : Shared.Flag.Tangle P.U k (findingRuralCompassWithApex_aux_small A k) := by
    refine ⟨fun S hs ↦ d.orient S ?_,fun X Y Z _ _ _ ↦ d.avoid X Y Z,fun e ↦ d.single e ?_⟩
    · rw [order] at hs
      exact Nat.lt_succ_of_le hs
    rw [← order]
    have le := cutOrder_le_card P.U {e}
    simp only [Fintype.card_unique] at le
    omega
  let Y := deviceSet P.D i
  obtain ⟨S,hs,sub,comp⟩ := findingRuralCompassWithApex_aux_cell (V := P.U) (g := P.groups) (P.devices.1 (mem_univ i))
  obtain ⟨low,sm⟩ := P.small S hs
  have few : cutOrder P.U Y ≤ 2 := by
    rw [← conn_eq]
    exact (findingRuralCompassWithApex_aux_pieceBound P.U sub comp).trans ((conn_eq _ _).le.trans ((order S).le.trans low))
  have small : findingRuralCompassWithApex_aux_small A k Y := by
    refine ⟨by rw [← order]; omega,?_⟩
    have shrunk := findingRuralCompassWithApex_aux_smallMono (Y := Subtype.val '' Y) sm (fun _ _ h ↦ image_mono sub h)
    have inc := Nat.pow_le_pow_left (Nat.mul_le_mul_left 13 hk) 2
    exact ⟨shrunk.1.trans inc,shrunk.2.trans (Nat.mul_le_mul_left _ inc)⟩
  rw [branchWidth_eq,proj_eq]
  by_contra! bd
  have tree := findingRuralCompassWithApex_aux_liftLayout (V := P.U) (Y := Y) (X := univ) (branchAtMost_width (project P.U Yᶜ))
    ((Nat.add_le_add_left few _).trans bd)
  rw [image_univ,Subtype.range_coe] at tree
  exact tangle.not_compl (few.trans (by omega)) small (findingRuralCompassWithApex_aux_shore tangle tree)

end
end GroupOptimization.DeltaModularIP.Disk
end

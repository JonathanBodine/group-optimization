import GroupOptimization.DeltaModularIP.GraphicAmalgamAtADeepDisk.Definitions
import GroupOptimization.DeltaModularIP.GraphicAmalgamAtADeepDisk.PinnedResponse
import GroupOptimization.DeltaModularIP.GraphicReadouts
import GroupOptimization.DeltaModularIP.Shared.Scenery.Divide

noncomputable section

namespace GroupOptimization.DeltaModularIP.DiskAmalgam

open Function Matrix
open Set (range)
open scoped Classical

variable {E F V Θ Θ₁ R J : Type} {d n : ℕ}

open GraphicReadouts (Relation)
open BinaryCharts (spd CoordinateBasis)
open GraphicReadouts renaming EvenRelation → EvenOutputs

variable {Γ : Multigraph V E}

variable {k : ℕ}

open UniqueMinor renaming pathWidth → pw

/-! ## Statements in Appendix D.24 -/

open Shared

/-! ## Responses in the proof of Theorem 9.10 -/

variable {𝓘 : Type}

private theorem finalSystemAfterStrip_aux_identify (S : System E Θ) (p : Θ → Θ₁) :
    identify S p = Exterior.restrictTo p S := by
  unfold identify Exterior.restrictTo
  congr 1
  ext x i
  cases i <;> rfl

private theorem finalSystemAfterStrip_aux_commute (S : System E Θ) (p : Θ → Θ₁)
    (P : Set E) (q : J → E) :
    (pin (identify S p) (Sum.inl '' P)).map (read (ZMod 2) (Sum.map q id)) =
      identify ((pin S (Sum.inl '' P)).map (read (ZMod 2) (Sum.map q id))) p := by
  rw [finalSystemAfterStrip_aux_identify, finalSystemAfterStrip_aux_identify]
  have eq := Exterior.commute S Pᶜ q p
  rw [Exterior.observe, Exterior.observe, compl_compl] at eq
  exact eq

/-- A potential descends to the quotient precisely when all contracted
edge differences vanish. The extra readings are evaluated on its pullback. -/
private theorem finalSystemAfterStrip_aux_contract (G : Readings E V) (θ : Θ ↪ V)
    (Fh : Set E) (sub : Fh ⊆ G.edges) :
    let pull := read (ZMod 2) (G.Γ.imageVertex Fh)
    LinearMap.range ((G.readings G.edges θ).comp (pull.prodMap LinearMap.id)) =
      pin (G.exterior ∅ θ) (Sum.inl '' Fh) := by
  intro pull
  rw [Readings.exterior, Set.sdiff_empty]
  have edge (a : Bits V) (z : G.free) (e : E) (he : e ∈ Fh) :
      G.readings G.edges θ (a,z) (.inl e) = a (G.Γ.left e) + a (G.Γ.right e) := by
    simp [Readings.readings,sub he]
  apply le_antisymm
  · rintro _ ⟨⟨a,z⟩,rfl⟩
    refine PairRepair.mem_cut.mpr ⟨⟨(pull a,z),rfl⟩,?_⟩
    rintro _ ⟨e,he,rfl⟩
    have same : G.Γ.imageVertex Fh (G.Γ.left e) = G.Γ.imageVertex Fh (G.Γ.right e) :=
      Quot.sound ⟨e,he,Or.inl ⟨rfl,rfl⟩⟩
    change G.readings G.edges θ (pull a,z) (.inl e) = 0
    rw [edge _ _ _ he,show pull a (G.Γ.left e) = pull a (G.Γ.right e) from congrArg a same,
      CharTwo.add_self_eq_zero]
  intro x hx
  obtain ⟨⟨⟨a,z⟩,rfl⟩,zero⟩ := PairRepair.mem_cut.mp hx
  have equal (e : E) (he : e ∈ Fh) : a (G.Γ.left e) = a (G.Γ.right e) := by
    have off := zero _ ⟨e,he,rfl⟩
    rw [edge _ _ _ he] at off
    exact (eq_neg_of_add_eq_zero_left off).trans (CharTwo.neg_eq _)
  have desc (u v : V) (h : ∃ e ∈ Fh, G.Γ.Joins e u v) : a u = a v := by
    obtain ⟨e,he,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := h
    · exact equal e he
    exact (equal e he).symm
  exact ⟨(Quot.lift a desc,z),rfl⟩

/-- Read Q after the horizontal pins and the surviving pins. All the
coordinates needed for the second set of pins survive the deletions. -/
private theorem finalSystemAfterStrip_aux_retain (S : System E Θ)
    (P Fh U Q : Set E) (sub : Fh ⊆ P) (live : P \ Fh ⊆ U)
    (q : Q → U) (hq : ∀ i, (q i).val = i.val) :
    (pin (projectTo (pin S (Sum.inl '' Fh)) U)
      (Sum.inl '' (Subtype.val ⁻¹' (P \ Fh) : Set U))).map (read (ZMod 2) (Sum.map q id)) =
        projectTo (pin S (Sum.inl '' P)) Q := by
  have eq (x : Bits (E ⊕ Θ)) :
      read (ZMod 2) (Sum.map q id)
        (read (ZMod 2) (Sum.map (Subtype.val : U → E) id) x) =
      read (ZMod 2) (Sum.map (Subtype.val : Q → E) id) x := by
    funext i
    cases i with
    | inl i => exact congrArg (fun e ↦ x (.inl e)) (hq i)
    | inr i => rfl
  apply le_antisymm
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨⟨x,hx,rfl⟩,rest⟩ := PairRepair.mem_cut.mp hy
    obtain ⟨mem,first⟩ := PairRepair.mem_cut.mp hx
    refine ⟨x,PairRepair.mem_cut.mpr ⟨mem,?_⟩,(eq x).symm⟩
    rintro _ ⟨e,he,rfl⟩
    by_cases h : e ∈ Fh
    · exact first _ ⟨e,h,rfl⟩
    exact rest _ ⟨⟨e,live ⟨he,h⟩⟩,⟨he,h⟩,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨mem,off⟩ := PairRepair.mem_cut.mp hx
  have first : x ∈ pin S (Sum.inl '' Fh) := by
    apply PairRepair.mem_cut.mpr
    exact ⟨mem,fun _ h ↦ off _ (Set.image_mono sub h)⟩
  refine ⟨_,PairRepair.mem_cut.mpr ⟨⟨x,first,rfl⟩,?_⟩,eq x⟩
  rintro _ ⟨e,he,rfl⟩
  exact off _ ⟨e.val,he.1,rfl⟩

private theorem finalSystemAfterStrip_aux_chart [Fintype E] [Fintype Θ] [Fintype R]
    (S : System E Θ) (p : Θ → Θ₁) (A : Matrix R E (ZMod 2)) (N : Matrix R Θ (ZMod 2))
    (h : Presents S A N) (I Q : Set E) (hi : ColumnBasis A I) (hq : Q ⊆ I) :
    (projectTo (pin (identify S p) (Sum.inl '' Iᶜ)) Q : Set (Bits (Q ⊕ Θ₁))) =
      range fun a : Bits Θ₁ ↦ Sum.elim ((chart A N I hi *ᵥ (a ∘ p)) ∘ Set.inclusion hq) a := by
  have obs : projectTo (pin S (Sum.inl '' Iᶜ)) Q =
      (pinTo S I).map (read (ZMod 2) (Sum.map (Set.inclusion hq) id)) := by
    rw [pinTo,exteriorSystems_aux_pins,projectTo,projectTo,← Submodule.map_comp]
    congr 1
    ext x i
    cases i <;> rfl
  have spec : projectTo (pin (identify S p) (Sum.inl '' Iᶜ)) Q =
      identify (projectTo (pin S (Sum.inl '' Iᶜ)) Q) p :=
    finalSystemAfterStrip_aux_commute S p Iᶜ (Subtype.val : Q → E)
  rw [spec,obs]
  have law := (exteriorSystems_aux_chart S A N h I hi).2
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨y,hy,eq⟩ := Submodule.mem_comap.mp hz
    let a := Relations.marks Q Θ₁ z
    have pot : Relations.marks I Θ y = a ∘ p := funext fun j ↦ congrFun eq (.inr j)
    change y ∈ pinTo S I at hy
    rw [← exteriorSystems_aux_split y,law,pot] at hy
    refine ⟨a,?_⟩
    funext i
    cases i with
    | inl i => exact (congrFun hy (Set.inclusion hq i)).symm.trans (congrFun eq (.inl i))
    | inr j => rfl
  rintro _ ⟨a,rfl⟩
  exact Submodule.mem_comap.mpr ⟨_,(law _ (a ∘ p)).mpr rfl,funext fun i ↦ by cases i <;> rfl⟩

private theorem finalSystemAfterStrip_aux_inputs (G : Readings E V) (θ : Θ ↪ V)
    (p : Θ → Θ₁) :
    Free (identify (G.exterior ∅ θ) p) ∧ TranslationInvariant (identify (G.exterior ∅ θ) p) := by
  let H : Scenery.Scene E V :=
    ⟨G.Γ.left, G.Γ.right, G.edges, G.boundary, G.extra, G.free, G.extra_zero,
      G.free_zero, G.invariant⟩
  have inputs := Scenery.viewInputs H (G.edges \ ∅) id θ
  have free : PairRepair.freeInput (G.exterior ∅ θ) := inputs.2 θ.injective
  have lift (w : Bits E) (a : Bits Θ₁) :
      Sum.elim w a ∈ identify (G.exterior ∅ θ) p ↔
        Sum.elim w (a ∘ p) ∈ G.exterior ∅ θ := by
    rw [identify,Submodule.mem_comap]
    have eq : read (ZMod 2) (Sum.map id p) (Sum.elim w a) = Sum.elim w (a ∘ p) :=
      funext fun i ↦ by cases i <;> rfl
    rw [eq]
  constructor
  · intro a
    have mem : a ∘ p ∈ (G.exterior ∅ θ).map (Relations.marks E Θ) :=
      free.symm ▸ Submodule.mem_top
    obtain ⟨x,hx,eq⟩ := mem
    refine ⟨Relations.phys E Θ x,(lift _ _).mpr ?_⟩
    rwa [← eq,exteriorSystems_aux_split]
  exact (lift _ _).mpr inputs.1

/-- Lift the input, prescribe the coordinates off I, and solve on the basis columns.
A change of lift contributes zero to the right hand side. -/
private theorem finalSystemAfterStrip_aux_basis [Fintype E] [Fintype Θ]
    (S : System E Θ) (p : Θ → Θ₁) (ι : Bits Θ₁ →ₗ[ZMod 2] Bits 𝓘)
    (onto : Surjective ι) (shift : ∀ a, ι a = 0 → Sum.elim (0 : Bits E) a ∈ identify S p)
    (A : Matrix R E (ZMod 2)) (N : Matrix R Θ (ZMod 2))
    (h : Presents S A N) (I : Set E) (hi : ColumnBasis A I) :
    CoordinateBasis (specializedExterior (identify S p) ι) (range Sum.inr ∪ (Sum.inl '' Iᶜ)) := by
  let X := specializedExterior (identify S p) ι
  let B : Set (E ⊕ 𝓘) := range Sum.inr ∪ (Sum.inl '' Iᶜ)
  have eqn (w : Bits E) (a : Bits Θ₁) :
      Sum.elim w a ∈ identify S p ↔ A *ᵥ w = N *ᵥ (a ∘ p) := by
    rw [identify,Submodule.mem_comap,← h]
    have eq : read (ZMod 2) (Sum.map id p) (Sum.elim w a) = Sum.elim w (a ∘ p) :=
      funext fun i ↦ by cases i <;> rfl
    rw [eq]
  have vanish (z : Bits (E ⊕ 𝓘)) (hz : z ∈ X) (zero : ∀ i ∈ B, z i = 0) : z = 0 := by
    obtain ⟨x,hx,rfl⟩ := hz
    let w := Relations.phys E Θ₁ x
    let a := Relations.marks E Θ₁ x
    have off (i) (he : i ∉ I) : w i = 0 := zero _ (.inr ⟨i,he,rfl⟩)
    have null : ι a = 0 := funext fun j ↦ zero _ (.inl ⟨j,rfl⟩)
    have pure := (eqn 0 a).mp (shift a null)
    have mem : Sum.elim w a ∈ identify S p := by
      dsimp only [w,a]
      rwa [exteriorSystems_aux_split]
    have kill : A *ᵥ w = 0 := ((eqn w a).mp mem).trans (pure.symm.trans (mulVec_zero _))
    have onI : (fun i : I ↦ w i.val) = 0 := by
      apply hi.1
      rw [map_zero, mulVecLin_apply]
      exact (exteriorSystems_aux_restrict A I _ w off (fun _ ↦ rfl)).trans kill
    funext i
    cases i with
    | inl e =>
      by_cases he : e ∈ I
      · exact congrFun onI ⟨e,he⟩
      exact off e he
    | inr j => exact congrFun null j
  constructor
  · intro x y eq
    apply Subtype.ext
    apply sub_eq_zero.mp
    exact vanish _ (X.sub_mem x.property y.property)
      (fun i hi ↦ sub_eq_zero.mpr (congrFun eq ⟨i,hi⟩))
  intro data
  obtain ⟨a,ha⟩ := onto (fun j ↦ data ⟨.inr j,Or.inl ⟨j,rfl⟩⟩)
  let v : Bits E := fun e ↦ if he : e ∈ I then 0 else data ⟨.inl e,Or.inr ⟨e,he,rfl⟩⟩
  obtain ⟨b,hb⟩ := hi.2 (N *ᵥ (a ∘ p) - A *ᵥ v)
  let u : Bits E := fun e ↦ if he : e ∈ I then b ⟨e,he⟩ else 0
  have off (i) (he : i ∉ I) : u i = 0 := by simp [u,he]
  have onI (i : I) : u i = b i := by simp [u,i.property]
  have mem : Sum.elim (u+v) a ∈ identify S p := by
    rw [eqn,mulVec_add,← exteriorSystems_aux_restrict A I b u off onI]
    rw [mulVecLin_apply] at hb
    rw [hb,sub_add_cancel]
  refine ⟨⟨_,Sum.elim (u+v) a,mem,rfl⟩,?_⟩
  funext j
  rcases j with ⟨i,⟨j,rfl⟩ | ⟨k,hk,rfl⟩⟩
  · exact congrFun ha j
  change (u+v) k = _
  rw [Pi.add_apply,off k hk,zero_add]
  simp [v,show k ∉ I from hk]

/-- Theorem 9.10, assertion (F). The inputs and the physical elements outside I form a
coordinate basis B₀ of the specialized exterior. Let B be any coordinate basis that contains
all inputs, misses Q and has the same response on Q as B₀. Contract the horizontal edges in B
and delete the vertical edges outside B. Specialize along p, pin the remaining physical elements
of B and project onto Q. The result is the graph of the original chart on Q evaluated at a ∘ p.
This gives P' u_J(a) on the runs and 𝒩' ι(a) at the apex since the chart kills constants. -/
theorem finalSystemAfterStrip [Fintype E] [Fintype V] [Fintype Θ] [Fintype Θ₁]
    [Fintype R] [Fintype 𝓘] (G : Readings E V) (θ : Θ ↪ V)
    (p : Θ → Θ₁) (hp : Surjective p)
    (ι : Bits Θ₁ →ₗ[ZMod 2] Bits 𝓘) (honto : Surjective ι)
    (hker : ∀ a, ι a = 0 ↔ ∃ c, ∀ i, a i = c)
    (ℛ : Matrix R E (ZMod 2)) (𝒩 : Matrix R Θ (ZMod 2))
    -- G is now the outside graph alone. E lists its physical labels, so the inside edge set is ∅.
    (hpres : Presents (G.exterior ∅ θ) ℛ 𝒩)
    (I Q : Set E) (hI : ColumnBasis ℛ I) (hQ : Q ⊆ I)
    (Eh Ev : Set E) (hedges : Eh ∪ Ev ⊆ G.edges) (hdisj : Disjoint Eh Ev)
    (hoff : Disjoint Q (Eh ∪ Ev)) :
    let Ssp := identify (G.exterior ∅ θ) p
    let X := specializedExterior Ssp ι
    let B₀ : Set (E ⊕ 𝓘) := range Sum.inr ∪ (Sum.inl '' Iᶜ)
    ∃ h₀ : CoordinateBasis X B₀, ∀ (B : Set (E ⊕ 𝓘)) (hB : CoordinateBasis X B),
      range Sum.inr ⊆ B → Disjoint B (Sum.inl '' Q) →
      basisResponse Q hB = basisResponse Q h₀ →
      let P : Set E := Sum.inl ⁻¹' B
      let Fh := P ∩ Eh
      let Fv := Ev \ P
      let U := (Fh ∪ Fv)ᶜ
      -- Pull potentials back from the contracted graph. They agree across every edge of Fh.
      let pull := read (ZMod 2) (G.Γ.imageVertex Fh)
      -- Keep the free readings and the original interface, dropping Fh and Fv from the labels.
      let Sstar := projectTo (LinearMap.range
        ((G.readings G.edges θ).comp (pull.prodMap LinearMap.id))) U
      -- Index the remaining pins by surviving labels in U. No deleted edge belongs to P.
      let remaining : Set U := Subtype.val ⁻¹' (P \ Fh)
      -- Every observation survives by hoff, so q includes Q into U without changing labels.
      let q : Q → U := fun i ↦ ⟨i.val, fun h ↦
        Set.disjoint_left.mp hoff i.property (h.imp And.right And.left)⟩
      let T := chart ℛ 𝒩 I hI
      let Sfin := range fun a : Bits Θ₁ ↦ Sum.elim ((T *ᵥ (a ∘ p)) ∘ Set.inclusion hQ) a
      ((pin (identify Sstar p) (Sum.inl '' remaining)).map
        (read (ZMod 2) (Sum.map q id)) : Set (Bits (Q ⊕ Θ₁))) = Sfin := by
  intro Ssp X B₀
  obtain ⟨free,inv⟩ := finalSystemAfterStrip_aux_inputs G θ p
  have h₀ : CoordinateBasis X B₀ := finalSystemAfterStrip_aux_basis (G.exterior ∅ θ) p ι
    honto (pinnedResponse_aux_shift Ssp inv ι hker) ℛ 𝒩 hpres I hI
  refine ⟨h₀,?_⟩
  intro B hB inputs miss same P Fh Fv U pull Sstar remaining q T Sfin
  have chosen := pinnedResponse Ssp free inv ι honto hker Q B hB inputs miss
  have initial := pinnedResponse Ssp free inv ι honto hker Q B₀ h₀ Set.subset_union_left (by
    apply Set.disjoint_left.mpr
    rintro _ h ⟨e,he,rfl⟩
    rcases h with ⟨j,eq⟩ | ⟨j,hj,eq⟩
    · cases eq
    exact hj ((Sum.inl.inj eq).symm ▸ hQ he))
  have initialPins : Sum.inl ⁻¹' B₀ = Iᶜ := by
    ext e
    simp [B₀]
  change (projectTo (pin Ssp (Sum.inl '' (Sum.inl ⁻¹' B₀))) Q : Set (Bits (Q ⊕ Θ₁))) = _ at initial
  rw [initialPins] at initial
  change (projectTo (pin Ssp (Sum.inl '' P)) Q : Set (Bits (Q ⊕ Θ₁))) = _ at chosen
  rw [same,← initial] at chosen
  have base : (projectTo (pin Ssp (Sum.inl '' P)) Q : Set (Bits (Q ⊕ Θ₁))) = Sfin :=
    chosen.trans (finalSystemAfterStrip_aux_chart _ p ℛ 𝒩 hpres I Q hI hQ)
  have live : P \ Fh ⊆ U := by
    intro e he gone
    exact gone.elim he.2 (fun hv ↦ hv.2 he.1)
  have moves : (pin Sstar (Sum.inl '' remaining)).map (read (ZMod 2) (Sum.map q id)) =
      projectTo (pin (G.exterior ∅ θ) (Sum.inl '' P)) Q := by
    have contracted := finalSystemAfterStrip_aux_contract G θ Fh
      (fun _ he ↦ hedges (Or.inl he.2))
    dsimp only [Sstar,pull]
    dsimp only at contracted
    rw [contracted]
    exact finalSystemAfterStrip_aux_retain _ P Fh U Q Set.inter_subset_left live q (fun _ ↦ rfl)
  rw [finalSystemAfterStrip_aux_commute,moves]
  have comm : projectTo (pin Ssp (Sum.inl '' P)) Q =
      identify (projectTo (pin (G.exterior ∅ θ) (Sum.inl '' P)) Q) p :=
    finalSystemAfterStrip_aux_commute _ p P (Subtype.val : Q → E)
  rw [← comm]
  exact base

end GroupOptimization.DeltaModularIP.DiskAmalgam
end

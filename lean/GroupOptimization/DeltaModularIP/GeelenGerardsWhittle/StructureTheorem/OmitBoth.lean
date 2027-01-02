import Challenges.DeltaModularIP.Shared.Frames
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.CoordinateMinors
import GroupOptimization.DeltaModularIP.Shared.Grid.Masks

/-! # Section 7.5. The grid theorem of Geelen, Gerards and Whittle -/

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Function Cliques Shared
open scoped Classical
local notation "𝔽₂" => ZMod 2

section

variable {K L E I : Type} [Field K] [Field L] [Fintype E] [Fintype I]

private theorem geelenGerardsWhittle_aux_layout (U : Submodule K (E → K)) (V : Submodule L (E → L))
    (eq : ∀ X, finrank K (proj U X) = finrank L (proj V X)) {w : ℕ} {S : Set E}
    (h : Layout U w S) : Layout V w S := by
  have all : finrank K U = finrank L V := by
    have rank {R : Type} [Field R] (W : Submodule R (E → R)) :
        finrank R (proj W Set.univ) = finrank R W := by
      have inj : Injective (read R (Subtype.val : ↥(Set.univ : Set E) → E)) := by
        intro x y e
        exact funext fun i ↦ congrFun e ⟨i,Set.mem_univ _⟩
      exact (W.equivMapOfInjective _ inj).finrank_eq.symm
    rw [← rank U,← rank V,eq]
  have co (T : Set E) : conn U T = conn V T := by
    rw [conn_eq,conn_eq,Binary.cutOrder,Binary.cutOrder,← proj_eq,← proj_eq,← proj_eq,← proj_eq,
      eq,eq,all]
  induction h with
  | leaf small order => exact .leaf small (by rwa [← co])
  | fork dis _ _ order l r => exact .fork dis l r (by rwa [← co])

omit [Fintype I] in
private theorem geelenGerardsWhittle_aux_rank (U : Submodule K (E → K)) (P : Set E)
    (f : I → E) (S : Set I) :
    finrank K (proj (Grid.pinRead U P f) S) =
      finrank K (proj U (P ∪ f '' S)) - finrank K (proj U P) := by
  let mask (T : Set E) := read K (Subtype.val : T → E)
  let A := U ⊓ LinearMap.ker (mask P)
  let r := (read K (Subtype.val : S → I)).comp (read K f)
  have eq : A ⊓ LinearMap.ker r = U ⊓ LinearMap.ker (mask (P ∪ f '' S)) := by
    ext x
    simp only [A, Submodule.mem_inf,LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨mem,zero⟩,z⟩
      refine ⟨mem,funext ?_⟩
      rintro ⟨e,he|⟨i,hi,rfl⟩⟩
      · exact congrFun zero ⟨e,he⟩
      exact congrFun z ⟨i,hi⟩
    rintro ⟨mem,zero⟩
    exact ⟨⟨mem,funext fun i ↦ congrFun zero ⟨i.val,.inl i.property⟩⟩,
      funext fun i ↦ congrFun zero ⟨_,.inr ⟨i.val,i.property,rfl⟩⟩⟩
  have a := Binary.finrank_map_add_finrank_inf_ker U (mask P)
  have b := Binary.finrank_map_add_finrank_inf_ker U (mask (P ∪ f '' S))
  have c := Binary.finrank_map_add_finrank_inf_ker A r
  rw [eq] at c
  change finrank K ((A.map (read K f)).map (read K (Subtype.val : S → I))) =
    finrank K (U.map (mask (P ∪ f '' S))) - finrank K (U.map (mask P))
  rw [← Submodule.map_comp]
  unfold A r at *
  omega

/-- Transfer the binary grid theorem across equality of all projection
ranks. The representing fields need not agree. -/
theorem geelenGerardsWhittle_aux_binary (m : ℕ) :
    ∃ ω, ∀ {K E : Type} [Field K] [Fintype E] (U : Submodule K (E → K))
      (V : BinarySpace E), (∀ S, finrank K (proj U S) = finrank 𝔽₂ (proj V S)) →
      ω ≤ branchWidth U → GridMatroidMinor U (m+1) := by
  obtain ⟨w,bound⟩ := Grid.binaryGrid (m+3) (by omega)
  refine ⟨w+1,?_⟩
  intro K E _ _ U V same hi
  have width : branchWidth U = branchWidth V := by
    unfold branchWidth
    congr 1
    ext n
    exact ⟨geelenGerardsWhittle_aux_layout U V same, geelenGerardsWhittle_aux_layout V U (fun X ↦ (same X).symm)⟩
  have big : HasMinor V (Grid.gradient (m+3)) := by
    by_contra no
    have le := bound V no
    rw [← branchWidth_eq,← width] at le
    omega
  have h := big.trans (Grid.gradient_minor (m := m) (by omega))
  obtain ⟨P,f,inj,off,eq⟩ := (Grid.readMinor _ _).mp h
  let g : Grid.Edge m ↪ ↥(Pᶜ : Set E) :=
    ⟨fun j ↦ ⟨f j,off j⟩,fun _ _ e ↦ inj (congrArg Subtype.val e)⟩
  refine ⟨Grid.pinRead U P f,⟨P,g,?_⟩,?_⟩
  · rw [sect,compl_compl,proj,← Submodule.map_comp]
    rfl
  intro X
  change finrank K (proj (Grid.pinRead U P f) X) = finrank 𝔽₂ (proj (Grid.gradient m) X)
  rw [← eq,geelenGerardsWhittle_aux_rank,geelenGerardsWhittle_aux_rank,same,same]

end
end GroupOptimization.DeltaModularIP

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

abbrev Space (𝕜 E : Type) [Field 𝕜] := Submodule 𝕜 (E → 𝕜)

def rk {E : Type} (U : Space 𝕜 E) (S : Set E) := finrank 𝕜 (project U S)

def center {E : Type} (U : Space 𝕜 E) (S : Set E) :=
  U ⊓ LinearMap.ker (restrictCoords 𝕜 S)

def free {E : Type} [Fintype E] (U : Space 𝕜 E) (S : Set E) := Binary.dual (center (Binary.dual U) S)

def Controlled {E : Type} (U : Space 𝕜 E) (g : ℕ → ℕ) : Prop :=
  ∀ X : Set E, min (Nat.card X) (Nat.card ↥(Xᶜ : Set E)) ≤ g (cutOrder U X)

section

variable {E I J : Type} [Fintype E] [Fintype I] [Fintype J]
  {U : Space 𝕜 E} {V : Space (ZMod 2) I} {W : Space (ZMod 2) J} {n : ℕ}

omit [Fintype E] in
theorem rank_univ (U : Space 𝕜 E) : rk U Set.univ = finrank 𝕜 U := by
  have inj : Injective (restrictCoords 𝕜 (Set.univ : Set E)) :=
    fun _ _ h ↦ funext fun i ↦ congrFun h ⟨i,Set.mem_univ _⟩
  exact (Submodule.equivMapOfInjective _ inj U).finrank_eq.symm

/-- Comparison of the column matroids even when the fields differ. -/
def Same (U : Space 𝕜 I) (V : Space (ZMod 2) I) := ∀ S, rk U S = rk V S

def Contains (U : Space 𝕜 E) (V : Space (ZMod 2) I) :=
  ∃ A : Space 𝕜 I, HasMinor U A ∧ Same A V

/-- GGW (2007), §2. The two uniform exclusions are automatic for
representations over a field of the prescribed size. -/
def OmitBoth (n : ℕ) (U : Space 𝕜 E) : Prop :=
  ¬ Contains U (Grid.gradient n) ∧ ¬ Contains (Binary.dual U) (Grid.gradient n)

theorem Same.dual {A : Space 𝕜 I} (h : Same A V) : Same (Binary.dual A) (Binary.dual V) := by
  intro S
  have eq := h Set.univ
  rw [rank_univ,rank_univ] at eq
  have a := finrank_project_dual_add_finrank A S
  have b := finrank_project_dual_add_finrank V S
  have c := h Sᶜ
  unfold rk at c ⊢
  omega

omit [Fintype E] [Fintype J] in
theorem Contains.trans (h : Contains U V) (m : HasMinor V W) : Contains U W := by
  obtain ⟨A,a,same⟩ := h
  obtain ⟨P,f,inj,off,rfl⟩ := (Grid.readMinor _ _).mp m
  refine ⟨Grid.pinRead A P f,a.trans ((Grid.readMinor _ _).mpr ⟨P,f,inj,off,rfl⟩),?_⟩
  intro S
  exact (DeltaModularIP.geelenGerardsWhittle_aux_rank A P f S).trans
    ((congrArg₂ Nat.sub (same _) (same _)).trans
      (DeltaModularIP.geelenGerardsWhittle_aux_rank V P f S).symm)

theorem Contains.dual (h : Contains U V) : Contains (Binary.dual U) (Binary.dual V) := by
  obtain ⟨A,m,same⟩ := h
  exact ⟨_,m.dual,same.dual⟩

omit [Fintype E] [Fintype I] [Fintype J] in
theorem Contains.lift {A : Space 𝕜 J} (h : Contains A V) (m : HasMinor U A) : Contains U V := by
  obtain ⟨B,b,same⟩ := h
  exact ⟨_,m.trans b,same⟩

theorem OmitBoth.dual (h : OmitBoth n U) : OmitBoth n (Binary.dual U) :=
  ⟨h.2,by rw [dual_dual]; exact h.1⟩

theorem OmitBoth.hasMinor {A : Space 𝕜 I} (h : OmitBoth n U) (m : HasMinor U A) : OmitBoth n A :=
  ⟨fun g ↦ h.1 (g.lift m),fun g ↦ h.2 (g.lift m.dual)⟩

/-- GGW (2007), Theorem 1.1 from Theorem 2.2. The dual of the larger
grid has the smaller grid as a minor. -/
theorem bothPolarities (h : ¬ Contains U (Grid.gradient n)) : OmitBoth (n+1) U := by
  refine ⟨fun m ↦ h (m.trans (Grid.gradient_minor (Nat.le_succ n))),fun m ↦ h ?_⟩
  have d := m.dual
  rw [dual_dual] at d
  exact d.trans (Grid.dualGrid n)

omit [Fintype I] in
theorem Same.live {A : Space 𝕜 I} (h : Same A V) (i : I) (live : ∃ x ∈ V, x i ≠ 0) :
    ∃ x ∈ A, x i ≠ 0 := by
  classical
  by_contra! zero
  have bot : project A {i} = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨x,hx,rfl⟩
    rw [Submodule.mem_bot]
    funext j
    exact (congrArg x (show j.val = i from j.property)).trans (zero x hx)
  have r := (h {i}).symm
  unfold rk at r
  rw [bot,finrank_bot] at r
  obtain ⟨x,hx,nz⟩ := live
  have mem : restrictCoords (ZMod 2) {i} x ∈ project V {i} := ⟨x,hx,rfl⟩
  rw [Submodule.finrank_eq_zero.mp r,Submodule.mem_bot] at mem
  exact nz (congrFun mem ⟨i,rfl⟩)

omit [Fintype E] [Fintype I] in
theorem unpin_minor {V : Space 𝕜 I} {D : Set E} (live : ∀ i, ∃ x ∈ V, x i ≠ 0) (m : HasMinor (center U D) V) :
    HasMinor U V := by
  obtain ⟨P,f,inj,off,eq⟩ := (Grid.readMinor _ _).mp m
  have avoid (i : I) : f i ∉ D := by
    obtain ⟨x,hx,nz⟩ := live i
    rw [← eq] at hx
    obtain ⟨y,hy,_,rfl⟩ := Grid.mem_pinRead.mp hx
    exact fun hit ↦ nz (congrFun (LinearMap.mem_ker.mp hy.2) ⟨_,hit⟩)
  refine (Grid.readMinor _ _).mpr ⟨D ∪ P,f,inj,fun i h ↦ h.elim (avoid i) (off i),?_⟩
  rw [← eq]
  ext x
  rw [Grid.mem_pinRead,Grid.mem_pinRead]
  constructor
  · rintro ⟨y,hy,pin,rfl⟩
    exact ⟨y,⟨hy,LinearMap.mem_ker.mpr (funext fun i ↦ pin i (.inl i.property))⟩,
      fun i hi ↦ pin i (.inr hi),rfl⟩
  rintro ⟨y,hy,pin,rfl⟩
  exact ⟨y,hy.1,fun i hi ↦ hi.elim (fun h ↦
    congrFun (LinearMap.mem_ker.mp hy.2) ⟨i,h⟩) (pin i),rfl⟩

theorem omit_center (excluded : OmitBoth n U) (D : Set E) :
    OmitBoth n (center U D) := by
  constructor
  · rintro ⟨A,m,same⟩
    exact excluded.1 ⟨A,unpin_minor (fun e ↦ same.live e (Grid.gridLive n e).1) m,same⟩
  rintro ⟨A,m,same⟩
  have d := m.dual
  rw [dual_dual] at d
  have lift := (unpin_minor (fun e ↦ same.dual.live e (Grid.gridLive n e).2) d).dual
  rw [dual_dual] at lift
  exact excluded.2 ⟨A,lift,same⟩

theorem paddedExclusion (n : ℕ) (U : Space 𝕜 E) (D : Set E) (excluded : OmitBoth n U) :
    OmitBoth n (center U D) ∧ OmitBoth n (free U D) :=
  ⟨omit_center excluded D,(omit_center excluded.dual D).dual⟩

end

/- GGW (2007), §8, in particular Lemma 8.3. To obtain a bound on
small shores, minimize the ground set with a fixed number of fully
linked terminals. The trace on a shore records all representations on
the target labels, so replacement preserves exclusion up to matroid
isomorphism. -/

section

open Replication
open Grid (FullyLinked cutData minorData liftMinor liftLinks shortSide boundarySplit)

variable {I E F : Type} [Fintype E] [Fintype F]
    {U : Space 𝕜 E} {V : Space (ZMod 2) I} {T S : Set E}

structure Fewest (V : Space (ZMod 2) I) (U : Space 𝕜 E) (T : Set E) : Prop where
  omitted : ¬ Contains U V
  linked : FullyLinked U T
  least : ∀ {F : Type} [Fintype F] (W : Space 𝕜 F) (R : Set F),
    ¬ Contains W V → Nat.card R = Nat.card T → FullyLinked W R → Nat.card E ≤ Nat.card F

omit [Fintype E] [Fintype F] in
theorem Fewest.relabel (h : Fewest V U T) (e : F ≃ E) :
    Fewest V (copies U e) (e ⁻¹' T) := by
  refine ⟨fun m ↦ h.omitted (m.lift ((Minor.refl (U := U)).has.relabel e)), h.linked.relabel e,?_⟩
  intro G _ W R excluded eq link
  have card : Nat.card ↥(e ⁻¹' T) = Nat.card T :=
    Nat.card_congr (e.subtypeEquivOfSubtype (p := (· ∈ T)))
  exact (Nat.card_congr e).trans_le (h.least W R excluded (eq.trans card) link)

theorem fewest (excluded : ¬ Contains U V) (link : FullyLinked U T) :
    ∃ (G : Type) (_ : Fintype G) (W : Submodule 𝕜 (G → 𝕜)) (R : Set G),
      Nat.card R = Nat.card T ∧ Fewest V W R := by
  let P (n : ℕ) := ∃ (G : Type) (_ : Fintype G) (W : Submodule 𝕜 (G → 𝕜)) (R : Set G),
    ¬ Contains W V ∧ Nat.card R = Nat.card T ∧ FullyLinked W R ∧ Nat.card G = n
  have ex : ∃ n, P n := ⟨_,E,inferInstance,U,T,excluded,rfl,link,rfl⟩
  obtain ⟨G,iG,W,R,no,eq,links,sz⟩ := Nat.find_spec ex
  refine ⟨G,iG,W,R,eq,no,links,?_⟩
  intro J iJ Z B hn hc hl
  exact sz.trans_le (Nat.find_min' ex ⟨J,iJ,Z,B,hn,hc.trans eq,hl,rfl⟩)

theorem Fewest.exchange {X X' Y Z : Type} [Fintype X] [Fintype X'] [Fintype Y] [Fintype Z]
    {A : Trace.Side 𝕜 X Z} {A' : Trace.Side 𝕜 X' Z} {B : Trace.Side 𝕜 Y Z}
    {R : Set Y} (h : Fewest V (Trace.glue A B) (Sum.inr '' R))
    (cuts : cutData A' = cutData A) (reads : minorData I A' = minorData I A) :
    Nat.card X ≤ Nat.card X' := by
  have excluded : ¬ Contains (Trace.glue A' B) V := by
    rintro ⟨W,m,r⟩
    exact h.omitted ⟨W,liftMinor A A' B W (fun H ↦ (congrFun reads H).subset) m,r⟩
  have count : Nat.card ↥((Sum.inr : Y → X' ⊕ Y) '' R) =
      Nat.card ↥((Sum.inr : Y → X ⊕ Y) '' R) := by
    rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,Set.ncard_image_of_injective _ Sum.inr_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective]
  have small := h.least _ _ excluded count (liftLinks A A' B R cuts.subset h.linked)
  simpa only [Nat.card_sum,add_le_add_iff_right] using small

variable [Fintype 𝕜] [Fintype I]

theorem terminalFree (V : Space (ZMod 2) I) (q : ℕ) :
    ∃ b : ℕ, ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (T S : Set E),
      Fewest V U T → Disjoint S T → cutOrder U S = q → Nat.card S ≤ b := by
  obtain ⟨b,short⟩ := shortSide (K := 𝕜) (I := I) q
  refine ⟨b,?_⟩
  intro E _ U T S h no ord
  let e := Equiv.Set.sumCompl S
  let R : Set ↥(Sᶜ : Set E) := Subtype.val ⁻¹' T
  have sides : e ⁻¹' S = Set.range Sum.inl := by
    ext z
    cases z with
    | inl i => exact iff_of_true i.property ⟨i,rfl⟩
    | inr i =>
      exact iff_of_false i.property (by rintro ⟨_,eq⟩; contradiction)
  have marks : e ⁻¹' T = Sum.inr '' R := by
    ext z
    cases z with
    | inl i =>
      exact iff_of_false (Set.disjoint_left.mp no i.property) (by rintro ⟨_,_,eq⟩; contradiction)
    | inr i =>
      exact ⟨fun hi ↦ ⟨i,hi,rfl⟩,by rintro ⟨j,hj,eq⟩; cases eq; exact hj⟩
  have order := (cutOrder_equiv e U S).trans ord
  rw [sides] at order
  obtain ⟨A,B,eq⟩ := boundarySplit _ q order
  have hh := h.relabel e
  rw [eq,marks] at hh
  obtain ⟨X',iX',A',small,cuts,reads⟩ := short A
  exact (hh.exchange cuts reads).trans small

open Finset

theorem fewestControlled (V : Space (ZMod 2) I) :
    ∃ g : ℕ → ℕ, Monotone g ∧ (∀ t, 0 < g t) ∧
      ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (T : Set E),
        Fewest V U T → Controlled U g := by
  choose b bound using terminalFree (𝕜 := 𝕜) V
  let H (q : ℕ) := (range (2*q+1)).sup b
  have mono : Monotone H := by
    intro p q le
    apply Finset.sup_le
    intro i hi
    exact Finset.le_sup (f := b) (mem_range.mpr ((mem_range.mp hi).trans_le (by omega)))
  let g (q : ℕ) := 1 + q + H q
  refine ⟨g, fun _ _ le ↦ Nat.add_le_add (Nat.add_le_add_left le _) (mono le),
    fun q ↦ by unfold g; omega, ?_⟩
  intro E _ U T few X
  have shore (S : Set E) (small : Nat.card ↥(T ∩ S) ≤ cutOrder U S) :
      Nat.card S ≤ g (cutOrder U S) := by
    rw [Set.inter_comm] at small
    have cost := cutOrder_le_card U (S ∩ T)
    rw [← Nat.card_eq_fintype_card] at cost
    have order := cutOrder_diff_le U S (S ∩ T)
    rw [show S \ (S ∩ T) = S \ T by ext; simp] at order
    have low : cutOrder U (S \ T) ∈ range (2 * cutOrder U S + 1) :=
      mem_range.mpr (by omega)
    have size : Nat.card ↥(S \ T) ≤ H (cutOrder U S) :=
      (bound _ U T (S \ T) few (Set.disjoint_left.mpr fun _ hi ↦ hi.2) rfl).trans
        (Finset.le_sup (f := b) low)
    have total := Set.ncard_inter_add_ncard_sdiff_eq_ncard S T
    rw [Nat.card_coe_set_eq] at size small ⊢
    unfold g
    omega
  rcases min_le_iff.mp (few.linked X) with left | right
  · exact (min_le_left ..).trans (shore X left)
  have other := shore Xᶜ (by rw [cutOrder_compl]; exact right)
  rw [cutOrder_compl] at other
  exact (min_le_right ..).trans other

/-- The fully linked form of the bound suffices for GGW (2007), Theorem 2.2. -/
def LinkedBound (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ (n : ℕ) (g : ℕ → ℕ), 4 ≤ n → Monotone g → (∀ t, 0 < g t) → ∃ b : ℕ,
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (T : Set E),
      OmitBoth n U → Controlled U g → FullyLinked U T → Nat.card T ≤ b

theorem grid_of_linkedBound (bound : LinkedBound 𝕜) (m : ℕ) (hm : 3 ≤ m) :
    ∃ w : ℕ, ∀ {E : Type} [Fintype E] (U : Space 𝕜 E),
      w ≤ Binary.branchWidth U → Contains U (Grid.gradient m) := by
  obtain ⟨g,mono,pos,controlled⟩ := fewestControlled (𝕜 := 𝕜) (Grid.gradient m)
  obtain ⟨b,limit⟩ := bound (m+1) g (by omega) mono pos
  refine ⟨b+5,?_⟩
  intro E _ U high
  by_contra excluded
  obtain ⟨T,size,linked⟩ := Grid.manyTerminals U (b+4) (by omega) (by omega)
  obtain ⟨F,iF,W,R,count,h⟩ := fewest excluded linked
  have upper := limit W R (bothPolarities h.omitted) (controlled W R h) h.linked
  omega

end
open Finset Matrix
open Grid (FullyLinked)

/- GGW (2007), Theorems 4.1 and 4.2, Lemmas 4.3 and 4.4.
An independent linking set realizing a given order can be found by
minimizing the pins in the linking inequality. -/

section

variable {ι : Type}

def Holds (B : Submodule 𝕜 (ι → 𝕜)) (X Q H : Set ι) (k : ℕ) : Prop :=
  k + rk B H + rk B ((Q ∪ Xᶜ) ∪ H) ≤ rk B (Q ∪ H) + rk B (Xᶜ ∪ H)

def Link (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : Submodule 𝕜 (ι → 𝕜)) (X Q : Set ι) (k : ℕ),
    Q ⊆ X → (∀ S, Q ⊆ S → S ⊆ X → k ≤ cutOrder B S) →
      ∃ H ⊆ X \ Q, Holds B X Q H k

end

section

namespace Linking

variable {ι : Type} [Fintype ι] (B : Submodule 𝕜 (ι → 𝕜))

theorem mono {S T : Set ι} (h : S ⊆ T) : rk B S ≤ rk B T := by
  have ker : LinearMap.ker (restrictCoords 𝕜 T) ≤
      LinearMap.ker (restrictCoords 𝕜 S) := by
    intro x hx
    exact LinearMap.mem_ker.mpr (funext fun i ↦
      congrFun (LinearMap.mem_ker.mp hx) ⟨i,h i.property⟩)
  have := Submodule.finrank_mono (inf_le_inf_left B ker)
  have := finrank_map_add_finrank_inf_ker B (restrictCoords 𝕜 S)
  have := finrank_map_add_finrank_inf_ker B (restrictCoords 𝕜 T)
  unfold rk project
  omega

/-- Q and Z are the terminals, M the remaining free labels, and H the
labels already contracted. -/
def Bound (Q Z M H : Set ι) (k : ℕ) : Prop :=
  ∀ A C : Set ι, Q ⊆ A → Z ⊆ C → H ⊆ A → H ⊆ C → M ⊆ A ∪ C →
    k + rk B H + rk B (Q ∪ Z ∪ (M ∪ H)) ≤ rk B A + rk B C

variable {B} {Q Z M H : Set ι} {k : ℕ}

theorem Bound.step {e : ι} (h : Bound B Q Z (insert e M) H k) :
    Bound B Q Z M H k ∨ Bound B Q Z M (insert e H) k := by
  by_contra fail
  unfold Bound at fail
  push Not at fail
  obtain ⟨⟨A,C,qa,zc,ha,hc,ac,del⟩,⟨D,F,qd,zf,hd,hf,df,con⟩⟩ := fail
  have cover : insert e M ⊆ (A ∩ D) ∪ (C ∪ F) := by
    rintro x (rfl | hx)
    · exact .inr (.inr (hf (Set.mem_insert _ _)))
    rcases ac hx with a | c
    · rcases df hx with d | f
      · exact .inl ⟨a,d⟩
      · exact .inr (.inr f)
    exact .inr (.inl c)
  have other : insert e M ⊆ (A ∪ D) ∪ (C ∩ F) := by
    rintro x (rfl | hx)
    · exact .inl (.inr (hd (Set.mem_insert _ _)))
    rcases ac hx with a | c
    · exact .inl (.inl a)
    rcases df hx with d | f
    · exact .inl (.inr d)
    exact .inr ⟨c,f⟩
  have a := h _ _ (Set.subset_inter qa qd) (zc.trans Set.subset_union_left)
    (Set.subset_inter ha ((Set.subset_insert _ _).trans hd)) (hc.trans Set.subset_union_left) cover
  have b := h _ _ (qa.trans Set.subset_union_left) (Set.subset_inter zc zf)
    (ha.trans Set.subset_union_left) (Set.subset_inter hc ((Set.subset_insert _ _).trans hf)) other
  have eq : M ∪ insert e H = insert e M ∪ H := by ext; simp; tauto
  rw [eq] at con
  have total := mono B (show Q ∪ Z ∪ (M ∪ H) ⊆ Q ∪ Z ∪ (insert e M ∪ H) from
    Set.union_subset_union_right _ (Set.union_subset_union_left _ (Set.subset_insert e M)))
  have pin : rk B (insert e H) ≤ rk B H + 1 := Saturation.finrank_project_insert_le B H e
  have left : rk B (A ∪ D) + rk B (A ∩ D) ≤ rk B A + rk B D :=
    finrank_project_submodular B A D
  have right : rk B (C ∪ F) + rk B (C ∩ F) ≤ rk B C + rk B F :=
    finrank_project_submodular B C F
  omega

end Linking
end

section

namespace Linking

variable {ι : Type} [Fintype ι] {B : Submodule 𝕜 (ι → 𝕜)}
  {Q Z X M H : Set ι} {k : ℕ}

theorem start (sub : Q ⊆ X) (order : ∀ S, Q ⊆ S → S ⊆ X → k ≤ cutOrder B S) :
    Bound B Q Xᶜ (X \ Q) ∅ k := by
  intro A C qa zc _ _ cover
  have left := order (X ∩ A) (Set.subset_inter sub qa) Set.inter_subset_left
  have right : (X ∩ A)ᶜ ⊆ C := by
    intro i hi
    by_cases hx : i ∈ X
    · have na : i ∉ A := fun h ↦ hi ⟨hx,h⟩
      exact (cover ⟨hx,fun h ↦ na (qa h)⟩).resolve_left na
    exact zc hx
  have empty : rk B ∅ = 0 := by
    have bot : project B ∅ = ⊥ := by
      refine eq_bot_iff.mpr (fun x _ ↦ ?_)
      rw [Submodule.mem_bot]
      exact funext fun i ↦ i.property.elim
    rw [rk,bot,finrank_bot]
  rw [empty,add_zero]
  refine (Nat.add_le_add left (finrank_project_le B _)).trans ?_
  rw [cutOrder_add_finrank]
  exact Nat.add_le_add (mono B Set.inter_subset_right) (mono B right)

theorem Bound.finish (h : Bound B Q Z M H k) :
    ∃ P ⊆ M ∪ H, Bound B Q Z ∅ P k := by
  induction M, Set.toFinite M using Set.Finite.induction_on generalizing H with
  | empty => exact ⟨H,Set.subset_union_right,h⟩
  | @insert e M _ _ ih =>
    rcases h.step with del | con
    · obtain ⟨P,hp,ok⟩ := ih del
      exact ⟨P,hp.trans (Set.union_subset_union_left _ (Set.subset_insert e M)),ok⟩
    obtain ⟨P,hp,ok⟩ := ih con
    rw [show M ∪ insert e H = insert e M ∪ H by ext; simp; tauto] at hp
    exact ⟨P,hp,ok⟩

end Linking

theorem link : Link 𝕜 := by
  intro ι _ B X Q k sub order
  obtain ⟨H,hH,ok⟩ := (Linking.start sub order).finish
  rw [Set.union_empty] at hH
  refine ⟨H,hH,?_⟩
  have res := ok (Q ∪ H) (Xᶜ ∪ H) Set.subset_union_left Set.subset_union_left
    Set.subset_union_right Set.subset_union_right (Set.empty_subset _)
  rwa [Set.empty_union] at res

end

section

namespace Outside

variable {ι : Type} (B : Submodule 𝕜 (ι → 𝕜))

variable [Fintype ι]

theorem pin_rank (H S : Set ι) : rk (center B H) S + rk B H = rk B (S ∪ H) := by
  have kernel : center B H ⊓ LinearMap.ker (restrictCoords 𝕜 S) =
      center B (S ∪ H) := by
    ext x
    constructor
    · rintro ⟨⟨hx,hh⟩,hs⟩
      refine ⟨hx,LinearMap.mem_ker.mpr ?_⟩
      funext i
      rcases i.property with hi | hi
      · exact congrFun (LinearMap.mem_ker.mp hs) ⟨i,hi⟩
      exact congrFun (LinearMap.mem_ker.mp hh) ⟨i,hi⟩
    rintro ⟨hx,hz⟩
    have zero := LinearMap.mem_ker.mp hz
    exact ⟨⟨hx,LinearMap.mem_ker.mpr (funext fun i ↦ congrFun zero ⟨i,.inr i.property⟩)⟩,
      LinearMap.mem_ker.mpr (funext fun i ↦ congrFun zero ⟨i,.inl i.property⟩)⟩
  have rank (D : Set ι) : rk B D + finrank 𝕜 (center B D) = finrank 𝕜 B :=
    finrank_map_add_finrank_inf_ker B (restrictCoords 𝕜 D)
  have h := finrank_map_add_finrank_inf_ker (center B H) (restrictCoords 𝕜 S)
  rw [kernel] at h
  change rk (center B H) S + _ = _ at h
  have := rank H
  have := rank (S ∪ H)
  omega

end Outside
end

section

variable {E : Type}

def Connects (U : Space 𝕜 E) (S T : Set E) (k : ℕ) : Prop :=
  ∀ A : Set E, S ⊆ A → Disjoint A T → k ≤ cutOrder U A

def overlap (U : Space 𝕜 E) (S T : Set E) := rk U S + rk U T - rk U (S ∪ T)

def capacity (U : Space 𝕜 E) (S T J : Set E) := overlap (center U J) S T

def nullity (U : Space 𝕜 E) (X : Set E) := X.ncard - rk U X

structure LinkingSet (U : Space 𝕜 E) (S T J : Set E) : Prop where
  off : Disjoint (S ∪ T) J
  ind : rk U J = J.ncard
  left : rk U (S ∪ J) = rk U S + J.ncard
  right : rk U (T ∪ J) = rk U T + J.ncard

def Shrink (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (S T : Set E) (g : ℕ),
    Disjoint S T → Connects U S T g → ∃ X ⊆ S, X.ncard = g ∧ Connects U X T g

def SharedTerminal (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (S T X : Set E) (g : ℕ),
    Disjoint S T → Disjoint (S ∪ T) X → 2*g ≤ X.ncard + 1 →
    Connects U S X X.ncard → Connects U T X X.ncard → Connects U S T g

def MaximumLink (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (S T : Set E) (k : ℕ),
    Disjoint S T → Connects U S T k → ∃ J : Set E, LinkingSet U S T J ∧ k ≤ capacity U S T J

def CommonBasis (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (S T : Set E),
    Disjoint S T → S.ncard = T.ncard → Connects U S T S.ncard →
      ∃ C : Set E, Disjoint (S ∪ T) C ∧
        rk U (S ∪ C) = (S ∪ C).ncard ∧ rk U (T ∪ C) = (T ∪ C).ncard ∧
        rk U (S ∪ C) = finrank 𝕜 U ∧ rk U (T ∪ C) = finrank 𝕜 U

end

section

def FreeRank (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (D S : Set E),
    rk (free U D) S = rk U (S \ D) + (S ∩ D).ncard

def Outward (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (S T D : Set E) (k : ℕ),
    Connects (free U D) S T k → Connects U S T k

end

section

namespace Maximum

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {S T H J : Set E} {k : ℕ}

/-- Select a basis of the added labels relative to a given set. -/
theorem basis (U : Space 𝕜 E) (S H : Set E) :
    ∃ J ⊆ H, rk U (S ∪ J) = rk U (S ∪ H) ∧ rk U (S ∪ J) = rk U S + J.ncard := by
  induction H, Set.toFinite H using Set.Finite.induction_on with
  | empty => exact ⟨∅,Set.Subset.rfl,rfl,by simp⟩
  | @insert e H fresh _ ih =>
    obtain ⟨J,sub,same,ind⟩ := ih
    by_cases eq : rk U (S ∪ H) = rk U (S ∪ insert e H)
    · exact ⟨J,sub.trans (Set.subset_insert _ _),same.trans eq,ind⟩
    have lo := Linking.mono U (show S ∪ H ⊆ S ∪ insert e H from
      Set.union_subset_union_right _ (Set.subset_insert e H))
    have hi : rk U (S ∪ insert e H) ≤ rk U (S ∪ H) + 1 := by
      rw [Set.union_insert]
      exact Saturation.finrank_project_insert_le U _ _
    let A := S ∪ insert e J
    have un : A ∪ (S ∪ H) = S ∪ insert e H := by
      ext x
      have h := @sub x
      simp only [A,Set.mem_union,Set.mem_insert_iff]
      tauto
    have inside : S ∪ J ⊆ A ∩ (S ∪ H) :=
      Set.subset_inter (Set.union_subset_union_right _ (Set.subset_insert e J))
        (Set.union_subset_union_right _ sub)
    have order : rk U (A ∪ (S ∪ H)) + rk U (A ∩ (S ∪ H)) ≤ rk U A + rk U (S ∪ H) :=
      finrank_project_submodular U _ _
    rw [un] at order
    have low := Linking.mono U inside
    have high := Linking.mono U (show A ⊆ S ∪ insert e H from
      Set.union_subset_union_right _ (Set.insert_subset_insert sub))
    have off : e ∉ J := fun h ↦ fresh (sub h)
    refine ⟨insert e J,Set.insert_subset_insert sub,?_,?_⟩
    · change rk U A = _
      omega
    rw [Set.ncard_insert_of_notMem off]
    change rk U A = _
    omega

def Attains (U : Space 𝕜 E) (S T H : Set E) (k : ℕ) : Prop :=
  k + rk U H + rk U (S ∪ T ∪ H) ≤ rk U (S ∪ H) + rk U (T ∪ H)

omit [Fintype E] in
theorem Attains.swap (ok : Attains U S T H k) : Attains U T S H k := by
  unfold Attains at *
  rw [Set.union_comm T S,add_comm (rk U (T ∪ H))]
  exact ok

theorem Attains.restrict (ok : Attains U S T H k) (sub : J ⊆ H)
    (same : rk U (S ∪ J) = rk U (S ∪ H)) : Attains U S T J k := by
  have bound : rk U (T ∪ J ∪ H) + rk U ((T ∪ J) ∩ H) ≤ rk U (T ∪ J) + rk U H :=
    finrank_project_submodular U _ _
  rw [Set.union_assoc,Set.union_eq_self_of_subset_left sub] at bound
  have pins := Linking.mono U (Set.subset_inter (show J ⊆ T ∪ J from Set.subset_union_right) sub)
  have all := Linking.mono U (Set.union_subset_union_right (S ∪ T) sub)
  unfold Attains at *
  omega

theorem additive (ok : Attains U S T H k)
    (least : ∀ J ⊆ H, Attains U S T J k → H.ncard ≤ J.ncard) :
    rk U (S ∪ H) = rk U S + H.ncard := by
  obtain ⟨J,sub,same,ind⟩ := basis U S H
  have eq := Set.eq_of_subset_of_ncard_le sub (least J sub (ok.restrict sub same))
  exact eq ▸ ind

end Maximum

theorem maximumLink : MaximumLink 𝕜 := by
  intro E _ U S T k dis con
  obtain ⟨H,off,ok⟩ := link U Tᶜ S k (fun _ h ↦ Set.disjoint_left.mp dis h)
    (fun A sub out ↦ con A sub (Set.disjoint_left.mpr fun _ h ↦ out h))
  unfold Holds at ok
  rw [compl_compl] at ok
  let F := {J : Set E | J ⊆ H ∧ Maximum.Attains U S T J k}
  have start : H ∈ F := ⟨Set.Subset.rfl,ok⟩
  obtain ⟨J,⟨sub,att⟩,least⟩ := Set.exists_min_image F Set.ncard F.toFinite ⟨_,start⟩
  have left := Maximum.additive att (fun I h m ↦ least _ ⟨h.trans sub,m⟩)
  have right := Maximum.additive att.swap (fun I h m ↦ least _ ⟨h.trans sub,m.swap⟩)
  have away : Disjoint (S ∪ T) J := by
    apply Set.disjoint_left.mpr
    intro x h hx
    exact h.elim (off (sub hx)).2 (off (sub hx)).1
  have bound : rk U (S ∪ J) + rk U (S ∩ J) ≤ rk U S + rk U J :=
    finrank_project_submodular U _ _
  have card : rk U J ≤ J.ncard := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,← finrank_pi (R := 𝕜)]
    exact (project U J).finrank_le
  refine ⟨J,⟨away,by omega,left,right⟩,?_⟩
  have l := Outside.pin_rank U J S
  have r := Outside.pin_rank U J T
  have all := Outside.pin_rank U J (S ∪ T)
  unfold Maximum.Attains at att
  unfold capacity overlap
  omega

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {S T J : Set E} {k : ℕ}

namespace Capacity

theorem submod (U : Space 𝕜 E) (S T : Set E) :
    rk U (S ∪ T) + rk U (S ∩ T) ≤ rk U S + rk U T :=
  finrank_project_submodular U S T

theorem subadd (U : Space 𝕜 E) (S T : Set E) : rk U (S ∪ T) ≤ rk U S + rk U T :=
  (Nat.le_add_right ..).trans (submod U S T)

theorem card (U : Space 𝕜 E) (S : Set E) : rk U S ≤ S.ncard := by
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,← finrank_pi (R := 𝕜)]
  exact Submodule.finrank_le _

theorem cut_pin (U : Space 𝕜 E) (J A : Set E) :
    cutOrder (center U J) A ≤ cutOrder U A := by
  have split := subadd U (A ∩ J) (Aᶜ ∩ J)
  rw [← Set.union_inter_distrib_right,Set.union_compl_self,Set.univ_inter] at split
  have left := submod U A J
  have right := submod U Aᶜ J
  have l := Outside.pin_rank U J A
  have r := Outside.pin_rank U J Aᶜ
  have total : rk U J + finrank 𝕜 (center U J) = finrank 𝕜 U :=
    finrank_map_add_finrank_inf_ker U (restrictCoords 𝕜 J)
  have cut (V : Space 𝕜 E) : cutOrder V A + finrank 𝕜 V = rk V A + rk V Aᶜ :=
    cutOrder_add_finrank V A
  rw [← @Nat.add_le_add_iff_right _ _ (finrank 𝕜 U),cut U,← total,
    add_comm (rk U J),← add_assoc,cut (center U J)]
  omega

theorem mono_left (U : Space 𝕜 E) (T : Set E) {A : Set E} (sub : S ⊆ A) :
    overlap U S T ≤ overlap U A T := by
  have h := submod U (S ∪ T) A
  have le := Linking.mono U (show S ⊆ (S ∪ T) ∩ A from Set.subset_inter Set.subset_union_left sub)
  have eq : (S ∪ T) ∪ A = A ∪ T := by
    rw [Set.union_right_comm,Set.union_eq_self_of_subset_left sub]
  rw [eq] at h
  unfold overlap
  omega

theorem connects_overlap (U : Space 𝕜 E) (S T : Set E) : Connects U S T (overlap U S T) := by
  intro A sub dis
  have other : T ⊆ Aᶜ := fun _ ht ha ↦ Set.disjoint_left.mp dis ha ht
  have h := mono_left U A other
  unfold overlap at h
  rw [Set.union_comm T A,Set.union_comm Aᶜ A,add_comm (rk U T),add_comm (rk U Aᶜ)] at h
  refine (mono_left U T sub).trans (h.trans ?_)
  have full : project U Set.univ = U.map (restrictCoords 𝕜 Set.univ) := rfl
  have dim : rk U Set.univ = finrank 𝕜 U := by
    have inj : Function.Injective (restrictCoords 𝕜 (Set.univ : Set E)) :=
      fun _ _ eq ↦ funext fun i ↦ congrFun eq ⟨i,Set.mem_univ _⟩
    rw [rk,full]
    exact (Submodule.equivMapOfInjective _ inj U).finrank_eq.symm
  rw [Set.union_compl_self,dim]
  exact le_rfl

end Capacity

theorem Connects.unpin (h : Connects (center U J) S T k) : Connects U S T k :=
  fun A sub dis ↦ (h A sub dis).trans (Capacity.cut_pin U J A)

theorem connects_capacity (U : Space 𝕜 E) (S T J : Set E) :
    Connects U S T (capacity U S T J) :=
  (Capacity.connects_overlap (center U J) S T).unpin

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {S T X Y J C A B : Set E}
    {g h k n : ℕ}

theorem rank_gain (U : Space 𝕜 E) (C : Set E) (sub : S ⊆ T) :
    rk U (T ∪ C) + rk U S ≤ rk U (S ∪ C) + rk U T := by
  have h : rk U (S ∪ C ∪ T) + rk U ((S ∪ C) ∩ T) ≤ rk U (S ∪ C) + rk U T :=
    finrank_project_submodular U _ _
  rw [Set.union_right_comm,Set.union_eq_self_of_subset_left sub] at h
  exact (Nat.add_le_add le_rfl (Linking.mono U (Set.subset_inter Set.subset_union_left sub))).trans h

theorem rank_extend (U : Space 𝕜 E) (S T : Set E) :
    ∃ C ⊆ T, Disjoint S C ∧ rk U (S ∪ C) = rk U (S ∪ T) ∧
      rk U (S ∪ C) = rk U S + C.ncard := by
  obtain ⟨C,sub,eq,add⟩ := Maximum.basis U S (T \ S)
  have union : S ∪ (T \ S) = S ∪ T := by ext; simp
  rw [union] at eq
  exact ⟨C,sub.trans Set.sdiff_subset,Set.disjoint_left.mpr fun _ h j ↦ (sub j).2 h,eq,add⟩

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {S T X Y J C A B : Set E}
    {g h k n : ℕ}

theorem commonBasis : CommonBasis 𝕜 := by
  intro E _ U S T off card linked
  obtain ⟨J,link,high⟩ := maximumLink U S T _ off linked
  have boundS := Capacity.card U S
  have boundT := Capacity.card U T
  have ind := link.ind
  have left := link.left
  have right := link.right
  have a := Outside.pin_rank U J S
  have b := Outside.pin_rank U J T
  have c := Outside.pin_rank U J (S ∪ T)
  have ls : S ∪ J ⊆ S ∪ T ∪ J := Set.union_subset_union_left _ Set.subset_union_left
  have rs : T ∪ J ⊆ S ∪ T ∪ J := Set.union_subset_union_left _ Set.subset_union_right
  have lo := Linking.mono U ls
  have ro := Linking.mono U rs
  have sum := Capacity.subadd (center U J) S T
  unfold capacity overlap at high
  have ht : rk U (S ∪ T ∪ J) = S.ncard + J.ncard := by omega
  obtain ⟨C,_,dis,whole,add⟩ := rank_extend U (S ∪ T ∪ J) Set.univ
  rw [Set.union_univ,rank_univ] at whole
  have l := rank_gain U C ls
  have r := rank_gain U C rs
  have lmax := Linking.mono U (Set.union_subset_union_left C ls)
  have rmax := Linking.mono U (Set.union_subset_union_left C rs)
  have dl := dis.mono_left ls
  have dr := dis.mono_left rs
  obtain ⟨sj,tj⟩ := Set.disjoint_union_left.mp link.off
  refine ⟨J ∪ C,Set.disjoint_union_right.mpr ⟨link.off,dis.mono_left Set.subset_union_left⟩,?_⟩
  rw [← Set.union_assoc,← Set.union_assoc T,Set.ncard_union_eq dl,Set.ncard_union_eq dr,
    Set.ncard_union_eq sj,Set.ncard_union_eq tj]
  omega

end

section

namespace Padded

variable {E : Type} [Fintype E]

theorem dual_rank (U : Space 𝕜 E) (S : Set E) :
    rk (Binary.dual U) S + finrank 𝕜 U = S.ncard + rk U Sᶜ := by
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  exact finrank_project_dual_add_finrank U S

theorem dimension (U : Space 𝕜 E) (D : Set E) :
    rk U D + finrank 𝕜 (center U D) = finrank 𝕜 U :=
  finrank_map_add_finrank_inf_ker U (restrictCoords 𝕜 D)

theorem loss (U : Space 𝕜 E) (D S : Set E) :
    cutOrder U S ≤ cutOrder (center U D) S + D.ncard := by
  have cut (V : Space 𝕜 E) : cutOrder V S + finrank 𝕜 V = rk V S + rk V Sᶜ :=
    cutOrder_add_finrank V S
  have l := Linking.mono U (show S ⊆ S ∪ D from Set.subset_union_left)
  have r := Linking.mono U (show Sᶜ ⊆ Sᶜ ∪ D from Set.subset_union_left)
  rw [← Outside.pin_rank] at l r
  have dim := dimension U D
  have size := Capacity.card U D
  rw [← @Nat.add_le_add_iff_right _ _ (finrank 𝕜 U),cut U,← dim,
    add_comm (rk U D),← add_assoc,add_right_comm (cutOrder (center U D) S),
    cut (center U D)]
  omega

end Padded

theorem freeRank : FreeRank 𝕜 := by
  intro E _ U D S
  have read := Padded.dual_rank (center (Binary.dual U) D) S
  have dim := Padded.dimension (Binary.dual U) D
  have pin := Outside.pin_rank (Binary.dual U) D Sᶜ
  have eq : (S \ D)ᶜ = Sᶜ ∪ D := by ext; simp; tauto
  have dualRank := Padded.dual_rank (Binary.dual U) (S \ D)
  rw [dual_dual,eq] at dualRank
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard S D
  have total := congrArg (fun r ↦ r + rk (Binary.dual U) D) read
  rw [add_assoc,add_assoc,add_comm _ (rk (Binary.dual U) D),dim,pin] at total
  unfold free
  omega

theorem outward : Outward 𝕜 := by
  intro E _ U S T D k h A sub dis
  have bound := h A sub dis
  rw [free,cutOrder_dual] at bound
  exact (bound.trans (Capacity.cut_pin (Binary.dual U) D A)).trans_eq (cutOrder_dual U A)

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {S T J H : Set E}

namespace Capacity

theorem sub_ind (hj : rk U J = J.ncard) (sub : H ⊆ J) : rk U H = H.ncard := by
  have h := subadd U H (J \ H)
  rw [Set.union_sdiff_cancel sub] at h
  have a := card U H
  have b := card U (J \ H)
  have c := Set.ncard_inter_add_ncard_sdiff_eq_ncard J H
  rw [Set.inter_eq_right.mpr sub] at c
  omega

theorem sub_skew (hj : rk U J = J.ncard) (add : rk U (S ∪ J) = rk U S + J.ncard)
    (sub : H ⊆ J) : rk U (S ∪ H) = rk U S + H.ncard := by
  have hi := sub_ind hj sub
  have le := mono_left U S sub
  unfold overlap at le
  rw [Set.union_comm H S, Set.union_comm J S] at le
  have := subadd U S H
  omega

end Capacity

theorem LinkingSet.subset (h : LinkingSet U S T J) (sub : H ⊆ J) : LinkingSet U S T H :=
  ⟨h.off.mono_right sub, Capacity.sub_ind h.ind sub,
    Capacity.sub_skew h.ind h.left sub, Capacity.sub_skew h.ind h.right sub⟩

theorem LinkingSet.formula (h : LinkingSet U S T H) :
    capacity U S T H = overlap U S T + nullity (center U (S ∪ T)) H := by
  have a := Outside.pin_rank U H S
  have b := Outside.pin_rank U H T
  have c := Outside.pin_rank U H (S ∪ T)
  have d := Outside.pin_rank U (S ∪ T) H
  rw [Set.union_comm H] at d
  have := Capacity.subadd U S T
  have := Capacity.card (center U (S ∪ T)) H
  have := h.ind
  have := h.left
  have := h.right
  unfold capacity overlap nullity
  omega

end

section

variable {E : Type}

def hull (U : Space 𝕜 E) (S : Set E) := {i | rk U (insert i S) = rk U S}

def Flat (U : Space 𝕜 E) (F : Set E) := hull U F = F

def Points (U : Space 𝕜 E) (F : Set E) :=
  {P : Set E | Flat U P ∧ rk U P = 1 ∧ P ⊆ hull U F}

def pts (U : Space 𝕜 E) (F : Set E) := (Points U F).ncard

def Density (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∃ a : ℕ, 1 ≤ a ∧ ∀ {E : Type} [Fintype E] (U : Space 𝕜 E),
    OmitBoth n U → ∀ F : Set E, pts U F ≤ a * rk U F

end

section

variable {E : Type} (U : Space 𝕜 E)

theorem sub_hull (S : Set E) : S ⊆ hull U S := by
  intro i hi
  change rk U (insert i S) = rk U S
  rw [Set.insert_eq_of_mem hi]

variable [Fintype E]

theorem mem_hull (S : Set E) (i : E) :
    i ∈ hull U S ↔ ∀ x ∈ center U S, x i = 0 := by
  change rk U (insert i S) = rk U S ↔ _
  rw [rk,rk,Saturation.finrank_project_insert,Nat.add_eq_left,Submodule.finrank_eq_zero]
  constructor
  · intro eq x hx
    have mem := Submodule.mem_map_of_mem
      (f := (LinearMap.proj i : (E → 𝕜) →ₗ[𝕜] 𝕜)) hx
    unfold center at mem
    rw [eq] at mem
    exact mem
  intro zero
  apply eq_bot_iff.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact zero x hx

theorem hull_mono : Monotone (hull U) := by
  intro S T sub i hi
  apply (mem_hull U T i).mpr
  intro x hx
  exact (mem_hull U S i).mp hi x ⟨hx.1,LinearMap.mem_ker.mpr
    (funext fun j ↦ congrFun (LinearMap.mem_ker.mp hx.2) ⟨j,sub j.property⟩)⟩

theorem center_hull (S : Set E) : center U (hull U S) = center U S := by
  apply le_antisymm
  · intro x hx
    exact ⟨hx.1,LinearMap.mem_ker.mpr
      (funext fun i ↦ congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,sub_hull U S i.property⟩)⟩
  intro x hx
  exact ⟨hx.1,LinearMap.mem_ker.mpr
    (funext fun i ↦ (mem_hull U S i).mp i.property x hx)⟩

theorem flat_hull (S : Set E) : Flat U (hull U S) := by
  unfold Flat
  ext i
  rw [mem_hull,center_hull,← mem_hull]

theorem rank_hull (S : Set E) : rk U (hull U S) = rk U S := by
  have h := Padded.dimension U (hull U S)
  rw [center_hull,← Padded.dimension U S] at h
  exact Nat.add_right_cancel h

theorem hull_center (D S : Set E) : hull (center U D) S = hull U (S ∪ D) := by
  ext i
  change rk (center U D) (insert i S) = rk (center U D) S ↔
    rk U (insert i (S ∪ D)) = rk U (S ∪ D)
  rw [← Set.insert_union,← Outside.pin_rank,← Outside.pin_rank]
  exact Nat.add_right_cancel_iff.symm

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {F G P : Set E} {i j : E}

theorem Flat.contains_hull (flat : Flat U F) (sub : G ⊆ F) : hull U G ⊆ F :=
  (hull_mono U sub).trans (show hull U F = F from flat).subset

theorem points_mono (U : Space 𝕜 E) : Monotone (Points U) :=
  fun _ _ sub _ hp ↦ ⟨hp.1,hp.2.1,hp.2.2.trans (hull_mono U sub)⟩

theorem pts_mono (U : Space 𝕜 E) : Monotone (pts U) :=
  fun _ _ sub ↦ Set.ncard_le_ncard (points_mono U sub)

theorem rank_empty (U : Space 𝕜 E) : rk U ∅ = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using Capacity.card U ∅)

theorem rank_one_iff : rk U {i} = 1 ↔ i ∉ hull U ∅ := by
  change rk U {i} = 1 ↔ ¬ rk U (insert i ∅) = rk U ∅
  have le := Capacity.card U {i}
  rw [Set.ncard_singleton] at le
  rw [rank_empty,show insert i (∅ : Set E) = {i} by ext; simp]
  omega

theorem singleton_point (inside : i ∈ hull U F) (live : i ∉ hull U ∅) :
    hull U {i} ∈ Points U F :=
  ⟨flat_hull U _,(rank_hull U _).trans (rank_one_iff.mpr live),
    (flat_hull U _).contains_hull (Set.singleton_subset_iff.mpr inside)⟩

theorem point_eq_hull (hp : P ∈ Points U F) (hi : i ∈ P) (live : i ∉ hull U ∅) :
    hull U {i} = P := by
  have sub := Set.singleton_subset_iff.mpr hi
  apply Set.Subset.antisymm (Flat.contains_hull hp.1 sub)
  intro j hj
  change rk U (insert j {i}) = rk U {i}
  exact le_antisymm ((Linking.mono U (Set.insert_subset hj sub)).trans_eq
    (hp.2.1.trans (rank_one_iff.mpr live).symm)) (Linking.mono U (Set.subset_insert _ _))

theorem point_generator (hp : P ∈ Points U F) :
    ∃ i ∈ P, i ∉ hull U ∅ ∧ hull U {i} = P := by
  have no : ¬ P ⊆ hull U ∅ := by
    intro sub
    have le := Linking.mono U sub
    rw [hp.2.1,rank_hull,rank_empty] at le
    contradiction
  obtain ⟨i,hi,live⟩ := Set.not_subset.mp no
  exact ⟨i,hi,live,point_eq_hull hp hi live⟩

theorem hull_singleton_eq (same : ∀ x ∈ U, x i = x j) : hull U {i} = hull U {j} := by
  have mem {a b : E} (eq : ∀ x ∈ U, x a = x b) : hull U {a} ⊆ hull U {b} := by
    apply (flat_hull U _).contains_hull
    apply Set.singleton_subset_iff.mpr
    apply (mem_hull U _ _).mpr
    intro x hx
    rw [eq x hx.1]
    exact congrFun (LinearMap.mem_ker.mp hx.2) ⟨b,rfl⟩
  exact Set.Subset.antisymm (mem same) (mem fun x hx ↦ (same x hx).symm)

theorem Flat.contains_of_points (hg : Flat U G) (sub : Points U F ⊆ Points U G) :
    F ⊆ G := by
  intro i hi
  by_cases loop : i ∈ hull U ∅
  · exact hg.contains_hull (Set.empty_subset G) loop
  have point := singleton_point (sub_hull U F hi) loop
  exact hg.contains_hull Set.Subset.rfl ((sub point).2.2 (sub_hull U {i} rfl))

end

section

variable {E : Type} [Fintype E] (U : Space 𝕜 E) (F : Set E)

theorem point_reps :
    ∃ r : Points U F → E, (∀ P, r P ∈ P.val ∧ hull U {r P} = P.val) ∧
      hull U (Set.range r) = hull U F := by
  choose r mem _live eq using fun P : Points U F ↦ point_generator P.property
  refine ⟨r,fun P ↦ ⟨mem P,eq P⟩,Set.Subset.antisymm ?_ ?_⟩
  · apply (flat_hull U F).contains_hull
    rintro _ ⟨P,rfl⟩
    exact P.property.2.2 (mem P)
  intro i hi
  by_cases loop : i ∈ hull U ∅
  · exact hull_mono U (Set.empty_subset _) loop
  let P : Points U F := ⟨hull U {i},singleton_point hi loop⟩
  have sub := hull_mono U (Set.singleton_subset_iff.mpr (Set.mem_range_self (f := r) P))
  rw [eq P] at sub
  exact sub (sub_hull U {i} rfl)

variable [Fintype 𝕜]

theorem pts_le_pow : pts U F ≤ Fintype.card 𝕜 ^ rk U F := by
  obtain ⟨r,rep,_⟩ := point_reps U F
  let H := hull U F
  let V := project U H
  let label (P : Points U F) : H := ⟨r P,P.property.2.2 (rep P).1⟩
  let col (P : Points U F) : V →ₗ[𝕜] 𝕜 := (LinearMap.proj (label P)).comp V.subtype
  have inj : Injective col := by
    intro P Q same
    apply Subtype.ext
    rw [← (rep P).2,← (rep Q).2]
    apply hull_singleton_eq
    intro x hx
    exact DFunLike.congr_fun same ⟨_,mem_project.mpr ⟨x,hx,rfl⟩⟩
  let _ := Fintype.ofInjective (fun f : V →ₗ[𝕜] 𝕜 ↦ (f : V → 𝕜))
    DFunLike.coe_injective
  have le := Fintype.card_le_of_injective col inj
  rw [Module.card_eq_pow_finrank (K := 𝕜) (V := V →ₗ[𝕜] 𝕜),
    Module.finrank_linearMap,Module.finrank_self,mul_one,
    show finrank 𝕜 V = rk U F from rank_hull U F] at le
  rw [pts,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  exact le

omit [Fintype 𝕜] in
theorem flats_le_pow :
    {G : Set E | Flat U G ∧ G ⊆ hull U F}.ncard ≤ 2 ^ pts U F := by
  let A := {G : Set E | Flat U G ∧ G ⊆ hull U F}
  let code (G : A) := {P : Points U F | P.val ∈ Points U G.val}
  have sub (G : A) : Points U G.val ⊆ Points U F := by
    intro P hp
    exact ⟨hp.1,hp.2.1,hp.2.2.trans ((flat_hull U _).contains_hull G.property.2)⟩
  have incl (G L : A) (le : code G ⊆ code L) : G.val ⊆ L.val := by
    refine Flat.contains_of_points L.property.1 ?_
    exact fun P hp ↦ le (show (⟨P,sub G hp⟩ : Points U F) ∈ code G from hp)
  have inj : Injective code := fun G L eq ↦
    Subtype.ext (Set.Subset.antisymm (incl G L eq.subset) (incl L G eq.symm.subset))
  have le := Fintype.card_le_of_injective code inj
  rw [Fintype.card_set] at le
  rw [pts,← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  exact le

end

section

variable [Fintype 𝕜]

variable {E : Type}

structure Layer (U : Space 𝕜 E) (P Q : Set E) : Prop where
  low : Flat U P
  high : Flat U Q
  sub : P ⊆ Q
  rise : rk U Q = rk U P + 1
  span : rk U (Q \ P) = rk U Q

structure Ladder (U : Space 𝕜 E) (F : ℕ → Set E) (t : ℕ) : Prop where
  start : Flat U (F 0)
  step : ∀ i < t, Layer U (F i) (F (i+1))

def Good (U : Space 𝕜 E) (P : Set E) :=
  ∃ (F : ℕ → Set E) (t : ℕ), Ladder U F t ∧ rk U (F 0) = 1 ∧ F t = P

def LayerGrowth (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (n : ℕ) (U : Space 𝕜 E) (P Q : Set E),
    OmitBoth n U → Layer U P Q → (n+1)^2 ≤ rk U Q →
    ∃ e ∈ Q \ P, pts U P < pts (center U {e}) Q

def LayerBound (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (n : ℕ) (U : Space 𝕜 E) (F : ℕ → Set E) (t : ℕ),
    OmitBoth n U → Ladder U F t → (n+1)^2 ≤ rk U (F 0) → t ≤ Fintype.card 𝕜 ^ ((n+1)^2)

def GoodLimit (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (n : ℕ) (U : Space 𝕜 E) (P : Set E),
    OmitBoth n U → Good U P → rk U P ≤ (n+1)^2 + Fintype.card 𝕜 ^ ((n+1)^2)

def GoodCover (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P A B : Set E),
    Good U P → Flat U A → Flat U B → P ⊆ A ∪ B → P ⊆ A ∨ P ⊆ B

def GoodProjection (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set E) (e : E),
    Good U P → e ∉ P → Good (center U {e}) (hull (center U {e}) P)

end

section

namespace Height

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {F : ℕ → Set E}
    {P Q D : Set E} {t i : ℕ}

theorem pinned_rank (U : Space 𝕜 E) (sub : D ⊆ P) :
    rk (center U D) P + rk U D = rk U P := by
  rw [Outside.pin_rank,Set.union_eq_self_of_subset_right sub]

theorem pinned_flat (flat : Flat U P) (sub : D ⊆ P) : Flat (center U D) P := by
  rw [Flat,hull_center,Set.union_eq_self_of_subset_right sub]
  exact flat

theorem pinned_layer (step : Layer U P Q) (sub : D ⊆ P) : Layer (center U D) P Q := by
  have total := pinned_rank U (sub.trans step.sub)
  refine ⟨pinned_flat step.low sub,pinned_flat step.high (sub.trans step.sub),step.sub,?_,?_⟩
  · have := pinned_rank U sub
    have := step.rise
    omega
  have inc : Q \ P ⊆ (Q \ P) ∪ D := Set.subset_union_left
  have high := Linking.mono U (Set.union_subset (show Q \ P ⊆ Q from Set.sdiff_subset)
    (sub.trans step.sub))
  have low := Linking.mono U inc
  rw [step.span] at low
  have := Outside.pin_rank U D (Q \ P)
  omega

omit [Fintype E] in
theorem at_index (lad : Ladder U F t) (le : i ≤ t) :
    F 0 ⊆ F i ∧ Flat U (F i) ∧ rk U (F i) = rk U (F 0) + i := by
  induction i with
  | zero => exact ⟨Set.Subset.rfl,lad.start,rfl⟩
  | succ i ih =>
    obtain ⟨sub,_,dim⟩ := ih (by omega)
    have layer := lad.step i le
    exact ⟨sub.trans layer.sub,layer.high,by rw [layer.rise,dim]; omega⟩

theorem pinned (lad : Ladder U F t) (sub : D ⊆ F 0) : Ladder (center U D) F t :=
  ⟨pinned_flat lad.start sub,fun i lt ↦
    pinned_layer (lad.step i lt) (sub.trans (at_index lad lt.le).1)⟩

omit [Fintype E] in
theorem tail (lad : Ladder U F t) (le : i ≤ t) :
    Ladder U (fun j ↦ F (i+j)) (t-i) :=
  ⟨(at_index lad le).2.1,fun j lt ↦ lad.step (i+j) (by omega)⟩

theorem normalize {b : ℕ} (U : Space 𝕜 E) (P : Set E) (low : b ≤ rk U P) :
    ∃ D ⊆ P, rk (center U D) P = b := by
  obtain ⟨A,sub,_,span,ind⟩ := rank_extend U ∅ P
  rw [Set.empty_union,Set.empty_union] at span
  rw [Set.empty_union,rank_empty,zero_add] at ind
  obtain ⟨D,ds,num⟩ := Set.exists_subset_card_eq (show rk U P - b ≤ A.ncard by omega)
  have dim := Capacity.sub_ind ind ds
  have eq := pinned_rank U (ds.trans sub)
  exact ⟨D,ds.trans sub,by omega⟩

end Height
end

section

variable {E : Type} {U : Space 𝕜 E} {P Q : Set E} {F : ℕ → Set E} {t i j : ℕ}

theorem Ladder.flatAt (h : Ladder U F t) (hi : i ≤ t) : Flat U (F i) := by
  cases i with
  | zero => exact h.start
  | succ i => exact (h.step i hi).high

theorem Ladder.monoAt (h : Ladder U F t) (hij : i ≤ j) (hj : j ≤ t) : F i ⊆ F j := by
  induction j, hij using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ j _ ih => exact (ih (by omega)).trans (h.step j hj).sub

theorem Good.one (flat : Flat U P) (one : rk U P = 1) : Good U P :=
  ⟨fun _ ↦ P,0,⟨flat,fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩,one,rfl⟩

theorem Good.extend (h : Good U P) (layer : Layer U P Q) : Good U Q := by
  obtain ⟨F,t,lad,one,rfl⟩ := h
  let G := fun i ↦ if i ≤ t then F i else Q
  have eq (i : ℕ) (hi : i ≤ t) : G i = F i := ite_eq_left hi
  have last : G (t+1) = Q := ite_eq_right (by omega)
  refine ⟨G,t+1,⟨?_,?_⟩,?_,last⟩
  · rw [eq 0 (Nat.zero_le _)]
    exact lad.start
  · intro i hi
    rw [eq i (by omega)]
    by_cases old : i < t
    · rw [eq (i+1) old]
      exact lad.step i old
    have : i = t := by omega
    rw [this,last]
    exact layer
  · rw [eq 0 (Nat.zero_le _),one]

variable [Fintype E] {S : Set E} {e a : E}

/-- A spanning subset of a flat has that flat as its hull. -/
theorem Flat.hull_eq_of_rank (h : Flat U P) (sub : S ⊆ P) (rank : rk U S = rk U P) :
    hull U S = P := by
  refine Set.Subset.antisymm (h.contains_hull sub) ?_
  intro i hi
  change rk U (insert i S) = rk U S
  exact le_antisymm ((Linking.mono U (Set.insert_subset hi sub)).trans_eq rank.symm)
    (Linking.mono U (Set.subset_insert _ _))

/-- An external contraction preserves the rank of every subset of the flat. -/
theorem Flat.rank_project (h : Flat U P) (he : e ∉ P) (sub : S ⊆ P) :
    rk (center U {e}) S = rk U S := by
  have ne : rk U (insert e S) ≠ rk U S := fun eq ↦ he (h.contains_hull sub eq)
  have lo := Linking.mono U (Set.subset_insert e S)
  have hi := Capacity.subadd U S {e}
  have one := Capacity.card U {e}
  rw [Set.ncard_singleton] at one
  have pin := Outside.pin_rank U {e} S
  rw [Set.union_comm,Set.singleton_union] at hi pin
  omega

theorem Flat.mem_project (h : Flat U P) (he : e ∉ P) (sub : S ⊆ P) (ha : a ∈ P) :
    a ∈ hull (center U {e}) S ↔ a ∈ hull U S := by
  change rk _ (insert a S) = rk _ S ↔ rk _ (insert a S) = rk _ S
  rw [h.rank_project he (Set.insert_subset ha sub),h.rank_project he sub]

theorem Layer.project (h : Layer U P Q) (he : e ∉ Q) :
    Layer (center U {e}) (hull (center U {e}) P) (hull (center U {e}) Q) := by
  let V := center U {e}
  refine ⟨flat_hull _ _,flat_hull _ _,hull_mono _ h.sub,?_,?_⟩
  · rw [rank_hull,rank_hull,h.high.rank_project he Set.Subset.rfl,
      h.high.rank_project he h.sub,h.rise]
  have sub : Q \ P ⊆ hull V Q \ hull V P := by
    rintro a ⟨ha,hp⟩
    exact ⟨sub_hull V Q ha,fun mem ↦ hp (h.low.contains_hull Set.Subset.rfl
      ((h.high.mem_project he h.sub ha).mp mem))⟩
  refine le_antisymm (Linking.mono _ Set.sdiff_subset) (le_trans ?_ (Linking.mono V sub))
  unfold V
  rw [rank_hull,h.high.rank_project he Set.Subset.rfl,
    h.high.rank_project he Set.sdiff_subset,h.span]

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {P Q A B : Set E}

/-- Once the low flat is on one side of a cover, either that side spans
the high flat or the other side contains the whole spanning difference. -/
private theorem cover_step (h : Layer U P Q) (fa : Flat U A) (fb : Flat U B)
    (cov : Q ⊆ A ∪ B) (low : P ⊆ A) : Q ⊆ A ∨ Q ⊆ B := by
  by_cases sub : Q \ P ⊆ B
  · right
    exact (h.high.hull_eq_of_rank Set.sdiff_subset h.span).symm.subset.trans (fb.contains_hull sub)
  obtain ⟨e,⟨eq,ep⟩,eb⟩ := Set.not_subset.mp sub
  have ea := (cov eq).resolve_right eb
  have neq : rk U (insert e P) ≠ rk U P :=
    fun mem ↦ ep (h.low.contains_hull Set.Subset.rfl mem)
  have inside := Set.insert_subset eq h.sub
  have rank : rk U (insert e P) = rk U Q := by
    have := Linking.mono U (Set.subset_insert e P)
    have := Linking.mono U inside
    have := h.rise
    omega
  left
  exact (h.high.hull_eq_of_rank inside rank).symm.subset.trans
    (fa.contains_hull (Set.insert_subset ea low))

theorem goodCover : GoodCover 𝕜 := by
  intro E _ U P A B good fa fb
  obtain ⟨F,t,lad,one,rfl⟩ := good
  induction t with
  | zero =>
    intro cov
    have pt : F 0 ∈ Points U (F 0) := ⟨lad.start,one,sub_hull _ _⟩
    obtain ⟨e,he,_,eq⟩ := point_generator pt
    rcases cov he with ha | hb
    · exact Or.inl (eq.symm.subset.trans (fa.contains_hull (Set.singleton_subset_iff.mpr ha)))
    · exact Or.inr (eq.symm.subset.trans (fb.contains_hull (Set.singleton_subset_iff.mpr hb)))
  | succ t ih =>
    intro cov
    have step := lad.step t (by omega)
    have before : Ladder U F t := ⟨lad.start,fun i hi ↦ lad.step i (by omega)⟩
    rcases ih before (step.sub.trans cov) with ha | hb
    · exact cover_step step fa fb cov ha
    · exact (cover_step step fb fa (cov.trans (Set.union_comm _ _).subset) hb).symm

theorem Ladder.project {F : ℕ → Set E} {t : ℕ} {e : E} (h : Ladder U F t) (he : e ∉ F t) :
    Ladder (center U {e}) (fun i ↦ hull (center U {e}) (F i)) t :=
  ⟨flat_hull _ _,fun i hi ↦ (h.step i hi).project (fun mem ↦ he (h.monoAt hi le_rfl mem))⟩

theorem goodProjection : GoodProjection 𝕜 := by
  intro E _ U P e good
  obtain ⟨F,t,lad,one,rfl⟩ := good
  intro he
  refine ⟨_,_,lad.project he,?_,rfl⟩
  rw [rank_hull,(lad.flatAt le_rfl).rank_project he (lad.monoAt (Nat.zero_le _) le_rfl),one]

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {P Q R S T F J : Set E}
    {i j e : E} {n b t : ℕ}

namespace Growth

theorem restrict_hull (hp : Flat U P) (sub : P ⊆ S) (hs : Flat U S) (off : i ∉ S) :
    hull (center U {i}) P ∩ S = P := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (sub_hull _ _) sub)
  intro j hj
  exact (show hull U P = P from hp).subset ((hs.mem_project off sub hj.2).mp hj.1)

theorem all_old (hp : Flat U P) (sub : P ⊆ Q) (off : i ∉ P)
    (small : pts (center U {i}) Q ≤ pts U P) :
    Points (center U {i}) Q = hull (center U {i}) '' Points U P := by
  have inside {R : Set E} (h : R ∈ Points U P) : R ⊆ P :=
    h.2.2.trans (show hull U P = P from hp).subset
  have inj : Set.InjOn (hull (center U {i})) (Points U P) := by
    intro R hr S hs same
    rw [← restrict_hull hr.1 (inside hr) hp off,same,restrict_hull hs.1 (inside hs) hp off]
  symm
  refine Set.eq_of_subset_of_ncard_le ?_ ?_
  · rintro _ ⟨R,hr,rfl⟩
    refine ⟨flat_hull _ _,?_,hull_mono _ ((inside hr).trans sub)⟩
    rw [rank_hull,hp.rank_project off (inside hr),hr.2.1]
  rw [inj.ncard_image]
  exact small

end Growth
end

section

namespace Growth

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {P Q R S T F J : Set E}
    {i j e : E} {n b t : ℕ}

theorem live_pair (ind : rk U J = J.ncard) (hi : i ∈ J) (hj : j ∈ J) (ne : i ≠ j) :
    j ∉ hull (center U {i}) ∅ := by
  rw [hull_center,Set.empty_union]
  have rk2 := Capacity.sub_ind ind (Set.insert_subset hj (Set.singleton_subset_iff.mpr hi))
  rw [Set.ncard_insert_of_notMem (show j ∉ ({i} : Set E) from ne.symm),Set.ncard_singleton] at rk2
  have rk1 := Capacity.sub_ind ind (Set.singleton_subset_iff.mpr hi)
  rw [Set.ncard_singleton] at rk1
  change rk U (insert j {i}) ≠ rk U {i}
  omega

end Growth
end

/- GGW (2007), §2 and Lemma 5.2. Test incidence by equalities of
potentials. This is invariant under nonzero scalings of individual
columns. A single inequality of potentials can always be witnessed
by a two-valued potential. -/

section

open Grid (Vertex Edge)
open Grid.GridBasis (start finish different distinguish)

variable {E I : Type} [Fintype E] [Fintype I] {n : ℕ}

theorem same_of_hull (A : Space 𝕜 I) (B : Space (ZMod 2) I)
    (same : ∀ S, hull A S = hull B S) : Same A B := by
  intro S
  induction S, Set.toFinite S using Set.Finite.induction_on with
  | empty => rw [rank_empty,rank_empty]
  | @insert i S _ _ ih =>
    have test : rk A (insert i S) = rk A S ↔ rk B (insert i S) = rk B S :=
      Set.ext_iff.mp (same S) i
    have := Linking.mono A (Set.subset_insert i S)
    have := Linking.mono B (Set.subset_insert i S)
    have ha : rk A (insert i S) ≤ rk A S + 1 := Saturation.finrank_project_insert_le A S i
    have hb : rk B (insert i S) ≤ rk B S + 1 := Saturation.finrank_project_insert_le B S i
    omega

omit [Fintype E] in
theorem contains_grid (U : Space 𝕜 E) (f : Edge n → E)
    (realize : ∀ p : Vertex n → 𝕜, ∃ x ∈ U, ∀ i, x (f i) = 0 ↔ p (Grid.GridBasis.start i) = p (finish i))
    (read : ∀ x ∈ U, ∃ p : Vertex n → 𝕜, ∀ i, x (f i) = 0 ↔ p (Grid.GridBasis.start i) = p (finish i)) :
    Contains U (Grid.gradient n) := by
  let embed (a : ZMod 2) : 𝕜 := if a = 0 then 0 else 1
  have inj : Injective embed := by
    intro a b h
    have test : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b := by decide
    apply test
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [embed,ha,hb] at h ⊢
  have diff (p : Vertex n → ZMod 2) (i : Edge n) :
      Grid.difference n p i = 0 ↔ p (Grid.GridBasis.start i) = p (finish i) := by
    cases i <;> exact sub_eq_zero
  have lift (p : Vertex n → ZMod 2) :
      ∃ x ∈ U, ∀ i, x (f i) = 0 ↔ Grid.difference n p i = 0 := by
    obtain ⟨x,hx,eq⟩ := realize (embed ∘ p)
    exact ⟨x,hx,fun i ↦ (eq i).trans (inj.eq_iff.trans (diff p i).symm)⟩
  have mono : Injective f := by
    intro i j eq
    apply distinguish
    intro p
    obtain ⟨x,_,h⟩ := lift p
    apply (by decide : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b)
    rw [← h,← h,eq]
  refine ⟨_,(Minor.refl (U := U)).has.read_inj mono,same_of_hull _ _ ?_⟩
  intro S
  ext i
  rw [mem_hull,mem_hull]
  constructor
  · rintro hi _ ⟨⟨p,rfl⟩,zero⟩
    obtain ⟨x,hx,h⟩ := lift p
    exact (h i).mp (hi _ ⟨⟨x,hx,rfl⟩,LinearMap.mem_ker.mpr (funext fun e ↦
      (h e).mpr (congrFun (LinearMap.mem_ker.mp zero) e))⟩)
  rintro hi _ ⟨⟨x,hx,rfl⟩,zero⟩
  obtain ⟨p,h⟩ := read x hx
  let g (a : 𝕜) : ZMod 2 := if a = p (Grid.GridBasis.start i) then 1 else 0
  have van : Grid.difference n (g ∘ p) i = 0 := by
    refine hi _ ⟨⟨_,rfl⟩,LinearMap.mem_ker.mpr (funext fun e ↦ (diff _ _).mpr ?_)⟩
    exact congrArg g ((h e).mp (congrFun (LinearMap.mem_ker.mp zero) e))
  apply (h i).mpr
  by_contra ne
  simpa [g,Ne.symm ne] using (diff _ _).mp van

theorem gridBasis (n : ℕ) (U : Space 𝕜 E) (J : Set E) (z : E → 𝕜)
    (rank : rk U J = J.ncard) (size : (n+1)^2 ≤ J.ncard) (nz : ∀ i ∈ J, z i ≠ 0)
    (pairSum : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∃ e, ∀ x ∈ U, x e = 0 ↔ x i / z i = x j / z j) :
    Contains U (Grid.gradient n) := by
  have enough : Nonempty (Vertex n ↪ J) := by
    apply Embedding.nonempty_of_card_le
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at size
    simpa [Vertex,pow_two] using size
  obtain ⟨v⟩ := enough
  have full : project U J = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact rank
  let pot (x : E → 𝕜) (i : Vertex n) := x (v i) / z (v i)
  have lift (p : Vertex n → 𝕜) : ∃ x ∈ U, pot x = p := by
    let y (i : Vertex n) := p i * z (v i)
    have mem : extend v y 0 ∈ project U J := full.ge Submodule.mem_top
    obtain ⟨x,hx,h⟩ := mem_project.mp mem
    refine ⟨x,hx,funext fun i ↦ ?_⟩
    have eq : x (v i) = y i := (congrFun h (v i)).trans (v.injective.extend_apply y 0 i)
    exact (congrArg (· / z (v i)) eq).trans (mul_div_cancel_right₀ _ (nz _ (v i).property))
  have edge (e : Edge n) : ∃ a, ∀ x ∈ U, x a = 0 ↔ pot x (Grid.GridBasis.start e) = pot x (finish e) :=
    pairSum _ (v (Grid.GridBasis.start e)).property _ (v (finish e)).property
      (fun eq ↦ different e (v.injective (Subtype.ext eq)))
  choose f hf using edge
  refine contains_grid U f ?_ (fun x hx ↦ ⟨pot x,fun e ↦ hf e x hx⟩)
  intro p
  obtain ⟨x,hx,rfl⟩ := lift p
  exact ⟨x,hx,fun e ↦ hf e x hx⟩

end

/- GGW (2007), Theorem 3.2 and Corollary 3.3. In a spanning layer
the complementary hyperplane has a single defining functional.
Normalize the new columns on that functional. If no contraction
increases the point count then every pair of normalized columns
has its difference represented on the hyperplane. -/
section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {P Q : Set E}

theorem Growth.normal (layer : Layer U P Q) (a : E) (ha : a ∈ Q \ P) :
    ∃ z ∈ center U P, ∀ i ∈ Q \ P, z i ≠ 0 := by
  have off : a ∉ hull U P := fun h ↦ ha.2 ((show hull U P = P from layer.low).subset h)
  rw [mem_hull] at off
  push Not at off
  obtain ⟨z,hz,nz⟩ := off
  refine ⟨z,hz,?_⟩
  rintro i ⟨hi,out⟩ zero
  have ne : rk U (insert i P) ≠ rk U P :=
    fun eq ↦ out ((show hull U P = P from layer.low).subset eq)
  have sub := Set.insert_subset hi layer.sub
  have lo := Linking.mono U (Set.subset_insert i P)
  have up := Linking.mono U sub
  have rise := layer.rise
  have eq := layer.high.hull_eq_of_rank sub (by omega)
  have mem : a ∈ hull U (insert i P) := eq.symm.subset ha.1
  refine nz ((mem_hull U _ _).mp mem z ⟨hz.1,LinearMap.mem_ker.mpr ?_⟩)
  funext j
  rcases j with ⟨j,rfl|h⟩
  · exact zero
  exact congrFun (LinearMap.mem_ker.mp hz.2) ⟨j,h⟩

theorem Growth.lift_pair {i j e : E} {z : E → 𝕜} (hz : z ∈ center U P)
    (ni : z i ≠ 0) (nj : z j ≠ 0) (he : e ∈ P)
    (image : hull (center U {i}) {e} = hull (center U {i}) {j}) :
    ∀ x ∈ U, x e = 0 ↔ x i / z i = x j / z j := by
  intro x hx
  let y := x - (x i / z i) • z
  have pin : y ∈ center U {i} := by
    refine ⟨U.sub_mem hx (U.smul_mem _ hz.1),LinearMap.mem_ker.mpr ?_⟩
    funext r
    have a : r.val = i := r.property
    change y r.val = 0
    simp [y,a,div_mul_cancel₀ _ ni]
  have go {a b : E} (h : a ∈ hull (center U {i}) {b}) (zero : y b = 0) : y a = 0 :=
    (mem_hull _ _ _).mp h y ⟨pin,LinearMap.mem_ker.mpr (funext fun u ↦
      (congrArg y (show u.val = b from u.property)).trans zero)⟩
  have eq : y e = 0 ↔ y j = 0 :=
    ⟨go (image.symm.subset (sub_hull _ _ rfl)),go (image.subset (sub_hull _ _ rfl))⟩
  have zero : z e = 0 := congrFun (LinearMap.mem_ker.mp hz.2) ⟨e,he⟩
  simpa only [y,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,zero,mul_zero,sub_zero,
    sub_eq_zero,eq_div_iff nj,eq_comm (a := x j)] using eq

variable [Fintype 𝕜]

theorem layerGrowth : LayerGrowth 𝕜 := by
  intro E _ n U P Q excluded layer big
  obtain ⟨J,sub,_,same,add⟩ := rank_extend U ∅ (Q \ P)
  rw [Set.empty_union,Set.empty_union,layer.span] at same
  rw [Set.empty_union,rank_empty,zero_add] at add
  by_contra! small
  apply excluded.1
  have pos : 0 < J.ncard := (by positivity : 0 < (n+1)^2).trans_le (big.trans (same.symm.trans add).le)
  obtain ⟨a,ha⟩ := (Set.ncard_pos J.toFinite).mp pos
  obtain ⟨z,hz,nz⟩ := Growth.normal layer a (sub ha)
  refine gridBasis n U J z add (big.trans (same.symm.trans add).le) (fun i hi ↦ nz i (sub hi)) ?_
  intro i hi j hj ne
  let V := center U {i}
  have old := Growth.all_old layer.low layer.sub (sub hi).2 (small i (sub hi))
  have hit := singleton_point (sub_hull V Q (sub hj).1) (Growth.live_pair add hi hj ne)
  rw [old] at hit
  obtain ⟨R,point,eq⟩ := hit
  obtain ⟨e,he,live,_⟩ := point_generator point
  have inside : R ⊆ P := point.2.2.trans (show hull U P = P from layer.low).subset
  have ht : e ∉ hull V ∅ := fun h ↦ live
    ((layer.low.mem_project (sub hi).2 (Set.empty_subset P) (inside he)).mp h)
  have image : hull V {e} = hull V {j} :=
    point_eq_hull (singleton_point (sub_hull V Q (sub hj).1) (Growth.live_pair add hi hj ne))
      (eq ▸ sub_hull V R he) ht
  exact ⟨e,Growth.lift_pair hz (nz _ (sub hi)) (nz _ (sub hj)) (inside he) image⟩

end

section

variable {E : Type}

structure Simplifies (U : Space 𝕜 E) (D : Set E) : Prop where
  live : ∀ i ∈ D, ∃ x ∈ U, x i ≠ 0
  distinct : ∀ i ∈ D, ∀ j ∈ D, hull U {i} = hull U {j} → i = j
  cover : ∀ i, (∀ x ∈ U, x i = 0) ∨ ∃ j ∈ D, hull U {i} = hull U {j}

theorem representatives [Fintype E] (U : Space 𝕜 E) : ∃ D, Simplifies U D := by
  choose r mem live eq using fun P : Points U Set.univ ↦ point_generator P.property
  refine ⟨Set.range r,?_,?_,?_⟩
  · rintro _ ⟨P,rfl⟩
    have h := live P
    rw [mem_hull] at h
    push Not at h
    obtain ⟨x,hx,nz⟩ := h
    exact ⟨_,hx.1,nz⟩
  · rintro _ ⟨P,rfl⟩ _ ⟨Q,rfl⟩ he
    rw [eq,eq] at he
    exact congrArg r (Subtype.ext he)
  intro i
  by_cases loop : i ∈ hull U ∅
  · exact .inl fun x hx ↦ (mem_hull _ _ _).mp loop x
      ⟨hx,LinearMap.mem_ker.mpr (funext fun j ↦ j.property.elim)⟩
  let P : Points U Set.univ :=
    ⟨hull U {i},singleton_point (sub_hull _ _ (Set.mem_univ _)) loop⟩
  exact .inr ⟨r P,Set.mem_range_self _,(eq P).symm⟩

end

section

variable [Fintype 𝕜]

variable {E : Type}

def Level (U : Space 𝕜 E) (j : ℕ) (F : Set (Set E)) :=
  ∀ P ∈ F, Flat U P ∧ rk U P = j

def Quality (U : Space 𝕜 E) (j : ℕ) (F : Set (Set E)) :=
  Level U j F ∧ ∀ P ∈ F, Good U P

def above (U : Space 𝕜 E) (j : ℕ) (F : Set (Set E)) :=
  {Q | Flat U Q ∧ rk U Q = j+1 ∧ ∃ P ∈ F, ∃ R ∈ F, P ≠ R ∧ P ⊆ Q ∧ R ⊆ Q ∧ ¬ Q ⊆ P ∪ R}

def reduceAt (U : Space 𝕜 E) (F : Set (Set E)) (e : E) :=
  hull (center U {e}) '' {P ∈ F | e ∉ P}

def overFlat (U : Space 𝕜 E) (F : Set (Set E)) (e : E) (Q : Set E) :=
  {P ∈ F | e ∉ P ∧ hull (center U {e}) P = Q}

def totalLoss [Fintype E] (U : Space 𝕜 E) (F : Set (Set E)) (D : Set E) :=
  ∑ e ∈ D.toFinset, (F.ncard - (reduceAt U F e).ncard)

def flatCost (𝕜 : Type) [Fintype 𝕜] (j : ℕ) := Fintype.card 𝕜 ^ j * 2 ^ (Fintype.card 𝕜 ^ j)

def UpperQuality (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (j : ℕ) (F : Set (Set E)),
    Quality U j F → Quality U (j+1) (above U j F) ∧
      ∀ e, Quality (center U {e}) j (reduceAt U F e) ∧
        reduceAt U (above U j F) e ⊆ above (center U {e}) j (reduceAt U F e)

def Collide (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (j : ℕ) (F : Set (Set E)) (D : Set E),
    Level U j F → Simplifies U D → ∀ Q,
      Q ∈ above U j F ↔ ∃ e ∈ D, 2 ≤ (overFlat U F e Q).ncard

def LossFormula (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (j : ℕ) (F : Set (Set E)) (e : E),
    Level U j F → e ∉ hull U ∅ →
    F.ncard = (reduceAt U F e).ncard + {P ∈ F | e ∈ P}.ncard +
      ∑ Q ∈ (above U j F).toFinset, ((overFlat U F e Q).ncard - 1)

def LossBounds (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (j : ℕ) (F : Set (Set E)) (D : Set E),
    Level U j F → Simplifies U D →
      (above U j F).ncard ≤ totalLoss U F D ∧
      totalLoss U F D ≤ Fintype.card 𝕜 ^ j * F.ncard + flatCost 𝕜 (j+1) * (above U j F).ncard

def GrowthBound (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ j : ℕ, 1 ≤ j → ∃ c : ℕ,
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (F : Set (Set E)),
      OmitBoth n U → Quality U j F → (above U j F).ncard ≤ c * F.ncard

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {D F : Set E} {i j : E}

theorem rep_live (rep : Simplifies U D) (hi : i ∈ D) : i ∉ hull U ∅ := by
  intro loop
  obtain ⟨x,hx,nz⟩ := rep.live _ hi
  exact nz ((mem_hull U ∅ i).mp loop x ⟨hx,LinearMap.mem_ker.mpr
    (funext fun e ↦ e.property.elim)⟩)

theorem reps_in_flat (rep : Simplifies U D) (flat : Flat U F) :
    (D ∩ F).ncard = pts U F := by
  let f (e : ↥(D ∩ F)) : Points U F :=
    ⟨hull U {e.val},singleton_point (sub_hull U _ e.property.2) (rep_live rep e.property.1)⟩
  have inj : Injective f := by
    intro e d eq
    exact Subtype.ext (rep.distinct _ e.property.1 _ d.property.1
      (congrArg Subtype.val eq))
  have onto : Surjective f := by
    rintro ⟨P,hp⟩
    obtain ⟨x,_,live,eq⟩ := point_generator hp
    rcases rep.cover x with dead|⟨e,he,same⟩
    · exact (live ((mem_hull U ∅ x).mpr fun z hz ↦ dead z hz.1)).elim
    have read := same.symm.trans eq
    have mem := read.subset (sub_hull U {e} rfl)
    have inside : e ∈ F := (show hull U F = F from flat).subset (hp.2.2 mem)
    exact ⟨⟨e,he,inside⟩,Subtype.ext read⟩
  rw [pts,← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)

variable [Fintype 𝕜]

theorem reps_bound (rep : Simplifies U D) (flat : Flat U F) :
    (D ∩ F).ncard ≤ Fintype.card 𝕜 ^ rk U F :=
  (reps_in_flat rep flat).trans_le (pts_le_pow U F)

end

section

variable [Fintype 𝕜]

namespace Height

theorem count (growth : LayerGrowth 𝕜) {E : Type} [Fintype E] {n t : ℕ}
    {U : Space 𝕜 E} {F : ℕ → Set E} (excluded : OmitBoth n U) (lad : Ladder U F t)
    (dim : rk U (F 0) = (n+1)^2) : pts U (F 0) + t ≤ Fintype.card 𝕜 ^ ((n+1)^2) := by
  induction t generalizing U F with
  | zero =>
    rw [add_zero,← dim]
    exact pts_le_pow U _
  | succ t ih =>
    have layer := lad.step 0 (Nat.succ_pos _)
    have rise : rk U (F 1) = (n+1)^2 + 1 := layer.rise.trans (by rw [dim])
    obtain ⟨e,he,more⟩ := growth n U (F 0) (F 1) excluded layer (by omega)
    have live : rk U {e} = 1 := rank_one_iff.mpr fun loop ↦
      he.2 (layer.low.contains_hull (Set.empty_subset _) loop)
    have hit : {e} ⊆ F 1 := Set.singleton_subset_iff.mpr he.1
    have rank := pinned_rank U hit
    have next : Ladder U (fun j ↦ F (1+j)) t := tail (i := 1) lad (by omega)
    have total := ih (paddedExclusion n U {e} excluded).1 (pinned next hit)
      (show rk (center U {e}) (F 1) = (n+1)^2 by omega)
    change pts (center U {e}) (F 1) + t ≤ _ at total
    omega

end Height

theorem layerBound_of_growth (h : LayerGrowth 𝕜) : LayerBound 𝕜 := by
  intro E _ n U F t excluded lad low
  obtain ⟨D,sub,rank⟩ := Height.normalize U (F 0) low
  exact (Nat.le_add_left ..).trans (Height.count h (paddedExclusion n U D excluded).1
    (Height.pinned lad sub) rank)

theorem goodLimit_of_bound (h : LayerBound 𝕜) : GoodLimit 𝕜 := by
  rintro E _ n U P excluded ⟨F,t,lad,start,rfl⟩
  have dim := (Height.at_index lad le_rfl).2.2
  let b := (n+1)^2
  by_cases le : b-1 ≤ t
  · have low := (Height.at_index lad le).2.2
    have limit := h n U _ _ excluded (Height.tail lad le)
      (show b ≤ rk U (F (b-1)) by omega)
    have pos : 0 < (n+1)^2 := by positivity
    unfold b at limit le
    omega
  unfold b at le
  rw [dim, start]
  exact (show 1 + t ≤ (n+1)^2 by omega).trans (Nat.le_add_right ..)

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {F : Set (Set E)} {j : ℕ}

/-- The second witness lies in the closure of the difference from the first.
An extra point outside both witnesses then raises the rank to the full level. -/
theorem Quality.upper (h : Quality U j F) : Quality U (j+1) (above U j F) := by
  refine ⟨fun _ hq ↦ ⟨hq.1,hq.2.1⟩,?_⟩
  rintro Q ⟨fq,rq,P,hp,R,hr,ne,pq,rqsub,out⟩
  obtain ⟨fp,rp⟩ := h.1 P hp
  obtain ⟨fr,rr⟩ := h.1 R hr
  have sub : R ⊆ hull U (Q \ P) := by
    have cov : R ⊆ P ∪ hull U (Q \ P) := by
      intro i hi
      by_cases hin : i ∈ P
      · exact .inl hin
      exact .inr (sub_hull U _ ⟨rqsub hi,hin⟩)
    refine (goodCover U R P _ (h.2 R hr) fp (flat_hull _ _) cov).resolve_left ?_
    intro incl
    exact ne ((fp.hull_eq_of_rank incl (rr.trans rp.symm)).symm.trans fr)
  obtain ⟨e,eq,miss⟩ := Set.not_subset.mp out
  obtain ⟨ep,er⟩ := not_or.mp miss
  have less : rk U R < rk U (insert e R) :=
    lt_of_le_of_ne (Linking.mono U (Set.subset_insert e R))
      (fun same ↦ er (fr.contains_hull Set.Subset.rfl same.symm))
  have more := Linking.mono U (Set.insert_subset (sub_hull U (Q \ P) ⟨eq,ep⟩) sub)
  rw [rank_hull] at more
  refine (h.2 P hp).extend ⟨fp,fq,pq,by omega,?_⟩
  exact le_antisymm (Linking.mono U Set.sdiff_subset) (by omega)

theorem Quality.reduced (h : Quality U j F) (e : E) :
    Quality (center U {e}) j (reduceAt U F e) := by
  constructor
  · rintro _ ⟨P,⟨hp,off⟩,rfl⟩
    obtain ⟨fp,rp⟩ := h.1 P hp
    refine ⟨flat_hull _ _,?_⟩
    rw [rank_hull,fp.rank_project off Set.Subset.rfl,rp]
  rintro _ ⟨P,⟨hp,off⟩,rfl⟩
  exact goodProjection U P e (h.2 P hp) off

/-- Intersecting the two projected witnesses with Q recovers the witnesses.
This preserves both their distinctness and the point outside their union. -/
theorem Level.reduce_above (h : Level U j F) (e : E) :
    reduceAt U (above U j F) e ⊆ above (center U {e}) j (reduceAt U F e) := by
  rintro _ ⟨Q,⟨⟨fq,rq,P,hp,R,hr,ne,pq,rqsub,out⟩,off⟩,rfl⟩
  have p := Growth.restrict_hull (h P hp).1 pq fq off
  have r := Growth.restrict_hull (h R hr).1 rqsub fq off
  refine ⟨flat_hull _ _,?_,_,⟨P,⟨hp,fun mem ↦ off (pq mem)⟩,rfl⟩,
    _,⟨R,⟨hr,fun mem ↦ off (rqsub mem)⟩,rfl⟩,?_,hull_mono _ pq,hull_mono _ rqsub,?_⟩
  · rw [rank_hull,fq.rank_project off Set.Subset.rfl,rq]
  · intro same
    rw [same,r] at p
    exact ne p.symm
  intro cover
  apply out
  intro i hi
  rcases cover (sub_hull _ _ hi) with mem | mem
  · exact .inl (p.subset ⟨mem,hi⟩)
  exact .inr (r.subset ⟨mem,hi⟩)

variable [Fintype 𝕜]

theorem upperQuality : UpperQuality 𝕜 := by
  intro E _ U j F h
  exact ⟨h.upper,fun e ↦ ⟨h.reduced e,h.1.reduce_above e⟩⟩

end

section

variable [Fintype 𝕜]

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {D : Set E} {e : E}
    {F G : Set (Set E)} {n j c : ℕ}

theorem layerBound : LayerBound 𝕜 := layerBound_of_growth layerGrowth

theorem goodLimit : GoodLimit 𝕜 := goodLimit_of_bound layerBound

namespace Averaging

omit [Fintype 𝕜] in
theorem small_pin (U : Space 𝕜 E) (live : e ∉ hull U ∅) :
    finrank 𝕜 (center U {e}) < finrank 𝕜 U := by
  have eq := Padded.dimension U {e}
  rw [rank_one_iff.mpr live] at eq
  omega

omit [Fintype 𝕜] in
theorem projected_le (U : Space 𝕜 E) (F : Set (Set E)) (e : E) :
    (reduceAt U F e).ncard ≤ F.ncard := by
  unfold reduceAt
  exact (Set.ncard_image_le (Set.toFinite _)).trans (Set.ncard_le_ncard (fun _ h ↦ h.1))

omit [Fintype 𝕜] in
theorem strict (U : Space 𝕜 E) (nonempty : D.Nonempty) (fail : c * F.ncard < G.ncard)
    (small : ∀ e ∈ D, (reduceAt U G e).ncard ≤ c * (reduceAt U F e).ncard) :
    c * totalLoss U F D < totalLoss U G D := by
  unfold totalLoss
  rw [Finset.mul_sum]
  apply Finset.sum_lt_sum_of_nonempty (Set.toFinset_nonempty.mpr nonempty)
  intro e he
  have bound := small e (Set.mem_toFinset.mp he)
  have le := Nat.mul_le_mul_left c (projected_le U F e)
  rw [Nat.mul_sub]
  omega

theorem upper (loss : LossBounds 𝕜) (rep : Simplifies U D) (lvl : Level U j F)
    (next : (above U j F).ncard ≤ c * F.ncard) :
    totalLoss U F D ≤ (Fintype.card 𝕜 ^ j + flatCost 𝕜 (j+1) * c) * F.ncard := by
  refine (loss U j F D lvl rep).2.trans ?_
  rw [add_mul,mul_assoc]
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ next)

end Averaging
end

section

variable [Fintype 𝕜]

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {D : Set E} {e : E}
    {F G : Set (Set E)} {n j c : ℕ}

namespace Averaging

def GrowthAt (𝕜 : Type) [Field 𝕜] (n j c : ℕ) :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (F : Set (Set E)),
    OmitBoth n U → Quality U j F → (above U j F).ncard ≤ c * F.ncard

theorem lower (loss : LossBounds 𝕜) (next : GrowthAt 𝕜 n (j+1) c) {U : Space 𝕜 E} {F : Set (Set E)}
    (excluded : OmitBoth n U)
    (family : Quality U j F) :
    (above U j F).ncard ≤ (Fintype.card 𝕜 ^ (j+1) + flatCost 𝕜 (j+2) * c) * F.ncard := by
  obtain ⟨D,rep⟩ := representatives U
  obtain ⟨up,small⟩ := upperQuality U j F family
  have bound := upper loss rep up.1 (next U _ excluded up)
  have large := (loss U j F D family.1 rep).1
  by_contra! fail
  have ne : D.Nonempty := by
    by_contra! empty
    have none : totalLoss U F D = 0 := by simp [totalLoss,empty]
    omega
  have bad := strict U ne fail (fun e he ↦ (Set.ncard_le_ncard (small e).2).trans
    (lower loss next (paddedExclusion n U {e} excluded).1 (small e).1))
  exact bad.not_ge (bound.trans (Nat.mul_le_mul_left _ large))
termination_by finrank 𝕜 U
decreasing_by exact small_pin U (rep_live rep he)

theorem descend (loss : LossBounds 𝕜) (n j : ℕ) : ∃ c, GrowthAt 𝕜 n j c := by
  let K := (n+1)^2 + Fintype.card 𝕜 ^ ((n+1)^2)
  by_cases high : K ≤ j
  · refine ⟨0,?_⟩
    intro E _ U F excluded family
    have empty : above U j F = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro Q h
      have le := goodLimit n U Q excluded ((upperQuality U j F family).1.2 Q h)
      rw [h.2.1] at le
      exact (not_lt.mpr high) le
    simp [empty]
  obtain ⟨c,next⟩ := descend loss n (j+1)
  exact ⟨_,fun _ _ excl fam ↦ lower loss next excl fam⟩
termination_by ((n+1)^2 + Fintype.card 𝕜 ^ ((n+1)^2)) - j
decreasing_by unfold K at high; omega

end Averaging

theorem growthBound_of_loss (loss : LossBounds 𝕜) : GrowthBound 𝕜 := by
  intro n _ j _
  exact Averaging.descend loss n j

end

section

variable [Fintype 𝕜]

namespace Loss

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {D Q : Set E} {F : Set (Set E)} {j : ℕ}

theorem card {α : Type} (S : Set α) [Fintype S] : S.toFinset.card = S.ncard := by
  rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]

theorem incidences (D : Set E) (F : Set (Set E)) :
    ∑ e ∈ D.toFinset, {P ∈ F | e ∈ P}.ncard = ∑ P ∈ F.toFinset, (D ∩ P).ncard := by
  have count (e : E) : {P ∈ F | e ∈ P}.ncard =
      ∑ P ∈ F.toFinset, if e ∈ P then 1 else 0 := by
    rw [Set.ncard_eq_toFinset_card,sum_boole,Nat.cast_id]
    congr 1
    ext
    simp
  simp_rw [count]
  rw [sum_comm]
  refine sum_congr rfl fun P _ ↦ ?_
  rw [sum_boole,Nat.cast_id,Set.ncard_eq_toFinset_card]
  congr 1
  ext
  simp

theorem fiber_bound (level : Level U j F) (rep : Simplifies U D)
    (hq : Q ∈ above U j F) :
    (∑ e ∈ D.toFinset, ((overFlat U F e Q).ncard - 1)) ≤ flatCost 𝕜 (j+1) := by
  have inside {e P} (hp : P ∈ overFlat U F e Q) : P ⊆ Q ∧ e ∈ Q := by
    rw [← hp.2.2,hull_center]
    exact ⟨Set.subset_union_left.trans (sub_hull U _),sub_hull U _ (.inr rfl)⟩
  have limit (e : E) : (overFlat U F e Q).ncard ≤ 2 ^ (Fintype.card 𝕜 ^ (j+1)) := by
    have sub : overFlat U F e Q ⊆ {P : Set E | Flat U P ∧ P ⊆ hull U Q} :=
      fun _ hp ↦ ⟨(level _ hp.1).1,(inside hp).1.trans (sub_hull U _)⟩
    have pts := pts_le_pow U Q
    rw [hq.2.1] at pts
    exact (Set.ncard_le_ncard sub).trans ((flats_le_pow U Q).trans
      (Nat.pow_le_pow_right (by decide) pts))
  have size := reps_bound rep hq.1
  rw [hq.2.1] at size
  calc
    _ ≤ ∑ _e ∈ (D ∩ Q).toFinset, 2 ^ (Fintype.card 𝕜 ^ (j+1)) := by
      rw [← sum_subset (s₁ := (D ∩ Q).toFinset) (s₂ := D.toFinset) ?sub ?away]
      · exact sum_le_sum fun e _ ↦ (Nat.sub_le _ _).trans (limit e)
      case sub => exact fun e he ↦ Set.mem_toFinset.mpr (Set.mem_toFinset.mp he).1
      case away =>
        intro e he off
        have empty : overFlat U F e Q = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ hp ↦
            off (Set.mem_toFinset.mpr ⟨Set.mem_toFinset.mp he,(inside hp).2⟩)
        simp [empty]
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,card,flatCost]
      exact Nat.mul_le_mul_right _ size

end Loss

theorem lossBounds_of_formula (h : Collide 𝕜) (l : LossFormula 𝕜) : LossBounds 𝕜 := by
  intro E _ U j F D level rep
  let A := above U j F
  let c (Q : Set E) := ∑ e ∈ D.toFinset, ((overFlat U F e Q).ncard - 1)
  have formula : totalLoss U F D =
      (∑ P ∈ F.toFinset, (D ∩ P).ncard) + ∑ Q ∈ A.toFinset, c Q := by
    rw [← Loss.incidences]
    unfold c
    rw [sum_comm (s := A.toFinset),← sum_add_distrib]
    refine sum_congr rfl fun e he ↦ ?_
    have eq := l U j F e level (rep_live rep (Set.mem_toFinset.mp he))
    unfold A
    omega
  have lo (Q) (hq : Q ∈ A.toFinset) : 1 ≤ c Q := by
    obtain ⟨e,he,big⟩ := (h U j F D level rep Q).mp (Set.mem_toFinset.mp hq)
    exact (show 1 ≤ (overFlat U F e Q).ncard - 1 by omega).trans
      (single_le_sum (f := fun i ↦ (overFlat U F i Q).ncard - 1)
        (fun _ _ ↦ Nat.zero_le _) (Set.mem_toFinset.mpr he))
  rw [formula]
  constructor
  · refine le_trans ?_ (Nat.le_add_left _ _)
    simpa only [sum_const,smul_eq_mul,mul_one,Loss.card,A]
      using sum_le_sum lo
  refine Nat.add_le_add ?_ ?_
  · have up (P) (hP : P ∈ F.toFinset) : (D ∩ P).ncard ≤ Fintype.card 𝕜 ^ j := by
      obtain ⟨flat,rank⟩ := level _ (Set.mem_toFinset.mp hP)
      exact (reps_bound rep flat).trans_eq (by rw [rank])
    simpa only [sum_const,smul_eq_mul,Loss.card,mul_comm]
      using sum_le_sum up
  have up (Q) (hq : Q ∈ A.toFinset) : c Q ≤ flatCost 𝕜 (j+1) :=
    Loss.fiber_bound level rep (Set.mem_toFinset.mp hq)
  simpa only [sum_const,smul_eq_mul,Loss.card,mul_comm,A]
    using sum_le_sum up

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {F : Set (Set E)} {e : E}
  {P Q : Set E} {j : ℕ}

theorem overFlat_bounds (hp : P ∈ overFlat U F e Q) : e ∈ Q ∧ P ⊆ Q := by
  rw [← hp.2.2, hull_center]
  exact ⟨sub_hull U _ (.inr rfl), fun _ h ↦ sub_hull U _ (.inl h)⟩

namespace Collision

theorem rise (hp : Flat U P) (out : e ∉ P) :
    rk U (P ∪ {e}) = rk U P + 1 := by
  rw [← Outside.pin_rank, hp.rank_project out Set.Subset.rfl, rank_one_iff.mpr]
  exact fun h ↦ out (hp.contains_hull (Set.empty_subset _) h)

theorem above_of_many (level : Level U j F) (many : 2 ≤ (overFlat U F e Q).ncard) :
    Q ∈ above U j F := by
  have two : ¬ (overFlat U F e Q).Subsingleton :=
    fun one ↦ (Nat.not_lt_of_ge (Set.ncard_le_one_iff_subsingleton.mpr one)) many
  obtain ⟨P,hp,R,hr,ne⟩ := Set.not_subsingleton_iff.mp two
  obtain ⟨eq,sub⟩ := overFlat_bounds hp
  refine ⟨?_,?_,P,hp.1,R,hr.1,ne,sub,(overFlat_bounds hr).2,?_⟩
  · rw [← hp.2.2, hull_center]
    exact flat_hull _ _
  · obtain ⟨flat,rank⟩ := level P hp.1
    rw [← hp.2.2, hull_center, rank_hull, rise flat hp.2.1, rank]
  · exact fun cover ↦ (cover eq).elim hp.2.1 hr.2.1

theorem over_of_mem (level : Level U j F) (flat : Flat U Q) (rank : rk U Q = j+1)
    (hp : P ∈ F) (sub : P ⊆ Q) (inside : e ∈ Q) (out : e ∉ P) :
    P ∈ overFlat U F e Q := by
  refine ⟨hp,out,?_⟩
  rw [hull_center]
  apply flat.hull_eq_of_rank (Set.union_subset sub (Set.singleton_subset_iff.mpr inside))
  rw [rise (level P hp).1 out, (level P hp).2, rank]

end Collision

variable [Fintype 𝕜]

theorem collide : Collide 𝕜 := by
  intro E _ U j F D level simple Q
  constructor
  · rintro ⟨flat,rank,P,hp,R,hr,ne,sub,sub',miss⟩
    obtain ⟨a,ha,out⟩ := Set.not_subset.mp miss
    have live : ¬ ∀ x ∈ U, x a = 0 := by
      intro zero
      exact out (.inl ((level P hp).1.contains_hull Set.Subset.rfl
        ((mem_hull U P a).mpr fun x hx ↦ zero x hx.1)))
    obtain ⟨e,he,same⟩ := (simple.cover a).resolve_left live
    have iff (S : Set E) (fs : Flat U S) : a ∈ S ↔ e ∈ S := by
      have eq := same
      constructor
      · intro h
        exact fs.contains_hull (Set.singleton_subset_iff.mpr h)
          (eq.symm.subset (sub_hull U {e} rfl))
      · intro h
        exact fs.contains_hull (Set.singleton_subset_iff.mpr h)
          (eq.subset (sub_hull U {a} rfl))
    have inside := (iff Q flat).mp ha
    have left := Collision.over_of_mem level flat rank hp sub inside
      (fun h ↦ out (.inl ((iff P (level P hp).1).mpr h)))
    have right := Collision.over_of_mem level flat rank hr sub' inside
      (fun h ↦ out (.inr ((iff R (level R hr).1).mpr h)))
    refine ⟨e,he,?_⟩
    by_contra! small
    exact ne (Set.ncard_le_one_iff_subsingleton.mp (Nat.le_of_lt_succ small) left right)
  · rintro ⟨e,_,many⟩
    exact Collision.above_of_many level many

end

section

variable [Fintype 𝕜]

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {F : Set (Set E)} {e : E} {j : ℕ}

namespace Collision

omit [Fintype E] in
private theorem card (A : Set (Set E)) [Fintype A] : A.toFinset.card = A.ncard := by
  rw [Set.toFinset_card, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

omit [Fintype 𝕜] in
theorem count (U : Space 𝕜 E) (F : Set (Set E)) (e : E) :
    {P ∈ F | e ∉ P}.ncard =
    (reduceAt U F e).ncard +
      ∑ Q ∈ (reduceAt U F e).toFinset, ((overFlat U F e Q).ncard - 1) := by
  let A := {P ∈ F | e ∉ P}
  let f := hull (center U {e})
  have maps : ∀ P ∈ A.toFinset, f P ∈ (reduceAt U F e).toFinset :=
    fun P hp ↦ Set.mem_toFinset.mpr ⟨P,Set.mem_toFinset.mp hp,rfl⟩
  calc
    _ = ∑ _P ∈ A.toFinset, (1 : ℕ) := by
      rw [sum_const,smul_eq_mul,mul_one,card]
    _ = ∑ Q ∈ (reduceAt U F e).toFinset, (1 + ((overFlat U F e Q).ncard - 1)) := by
      rw [← sum_fiberwise_of_maps_to maps]
      refine sum_congr rfl fun Q hq ↦ ?_
      have eq : A.toFinset.filter (fun P ↦ f P = Q) = (overFlat U F e Q).toFinset := by
        ext P
        rw [mem_filter, Set.mem_toFinset, Set.mem_toFinset]
        exact and_assoc
      obtain ⟨P,⟨hp,out⟩,same⟩ := Set.mem_toFinset.mp hq
      have pos : 0 < (overFlat U F e Q).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨P,hp,out,same⟩
      rw [sum_const,smul_eq_mul,mul_one,eq,card]
      omega
    _ = _ := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, card]

omit [Fintype 𝕜] in
theorem excess (level : Level U j F) (e : E) :
    ∑ Q ∈ (reduceAt U F e).toFinset, ((overFlat U F e Q).ncard - 1) =
    ∑ Q ∈ (above U j F).toFinset, ((overFlat U F e Q).ncard - 1) := by
  have sum_eq (A : Set (Set E)) (sub : ∀ Q, 2 ≤ (overFlat U F e Q).ncard → Q ∈ A) :
      ∑ Q ∈ A.toFinset, ((overFlat U F e Q).ncard - 1) =
      ∑ Q, ((overFlat U F e Q).ncard - 1) := by
    refine sum_subset (subset_univ _) fun Q _ out ↦ ?_
    have := mt (sub Q) (mt Set.mem_toFinset.mpr out)
    omega
  refine (sum_eq _ ?_).trans (sum_eq _ (fun _ ↦ above_of_many level)).symm
  intro Q many
  obtain ⟨P,mem,out,same⟩ := (Set.ncard_pos (overFlat U F e Q).toFinite).mp (by omega)
  exact ⟨P,⟨mem,out⟩,same⟩

end Collision

theorem lossFormula : LossFormula 𝕜 := by
  intro E _ U j F e level _
  have split : {P ∈ F | e ∈ P}.ncard + {P ∈ F | e ∉ P}.ncard = F.ncard :=
    Set.ncard_inter_add_ncard_sdiff_eq_ncard F {P | e ∈ P}
  rw [Collision.count U, Collision.excess level] at split
  omega

end

section

variable [Fintype 𝕜]

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {D : Set E} {e : E}
    {F G : Set (Set E)} {n j c : ℕ}

theorem lossBounds : LossBounds 𝕜 := lossBounds_of_formula collide lossFormula

theorem growthBound : GrowthBound 𝕜 := growthBound_of_loss lossBounds

namespace Averaging

omit [Fintype E] [Fintype 𝕜] in
theorem quality_points (U : Space 𝕜 E) (X : Set E) : Quality U 1 (Points U X) :=
  ⟨fun _ h ↦ ⟨h.1,h.2.1⟩,fun _ h ↦ Good.one h.1 h.2.1⟩

omit [Fintype 𝕜] in
theorem pick {X : Set E} {a : ℕ} (pos : 0 < pts U X) (flat : Flat U X)
    (rep : Simplifies U D) (bound : totalLoss U (Points U X) D ≤ a * pts U X) :
    ∃ e ∈ D ∩ X, pts U X ≤ a + (reduceAt U (Points U X) e).ncard := by
  have count := reps_in_flat rep flat
  generalize eq : D ∩ X = R at count ⊢
  have nonempty : R.toFinset.Nonempty := by
    rw [← count,← Loss.card] at pos
    exact Finset.card_pos.mp pos
  have inc : R.toFinset ⊆ D.toFinset :=
    fun _ h ↦ Set.mem_toFinset.mpr (eq.symm.subset (Set.mem_toFinset.mp h)).1
  have sum : totalLoss U (Points U X) R ≤ totalLoss U (Points U X) D :=
    Finset.sum_le_sum_of_subset inc
  by_contra! bad
  have lt : (∑ _e ∈ R.toFinset, a) < totalLoss U (Points U X) R := by
    apply Finset.sum_lt_sum_of_nonempty nonempty
    intro e he
    exact Nat.lt_sub_iff_add_lt.mpr (bad e (Set.mem_toFinset.mp he))
  rw [Finset.sum_const,smul_eq_mul,Loss.card,count,mul_comm] at lt
  exact lt.not_ge (sum.trans bound)

theorem flat_density (bound : GrowthAt 𝕜 n 1 c) {U : Space 𝕜 E} {X : Set E}
    (excluded : OmitBoth n U) (flat : Flat U X) :
    pts U X ≤ (Fintype.card 𝕜 ^ 1 + flatCost 𝕜 2 * c) * rk U X := by
  by_cases pos : 0 < pts U X
  · obtain ⟨D,rep⟩ := representatives U
    have level := quality_points U X
    obtain ⟨e,⟨hd,hx⟩,le⟩ := pick pos flat rep
      (upper lossBounds rep level.1 (bound U _ excluded level))
    have preserve : Flat (center U {e}) X := by
      rw [Flat,hull_center,Set.union_singleton,Set.insert_eq_of_mem hx]
      exact flat
    have subset : reduceAt U (Points U X) e ⊆ Points (center U {e}) X := by
      intro P hp
      obtain ⟨f,r⟩ := (level.reduced e).1 _ hp
      refine ⟨f,r,?_⟩
      obtain ⟨R,⟨hr,_⟩,rfl⟩ := hp
      exact hull_mono _ (hr.2.2.trans (show hull U X = X from flat).subset)
    have small := flat_density bound (paddedExclusion n U {e} excluded).1 preserve
    have dim := Outside.pin_rank U {e} X
    rw [rank_one_iff.mpr (rep_live rep hd),Set.union_singleton,Set.insert_eq_of_mem hx] at dim
    have count := (Set.ncard_le_ncard subset).trans small
    rw [← dim,mul_add,mul_one,add_comm]
    exact le.trans (Nat.add_le_add le_rfl count)
  exact (Nat.eq_zero_of_not_pos pos).trans_le (Nat.zero_le _)
termination_by finrank 𝕜 U
decreasing_by exact small_pin U (rep_live rep hd)

end Averaging
end
end GroupOptimization.DeltaModularIP.Shared.geelenGerardsWhittle_aux_GGW
end

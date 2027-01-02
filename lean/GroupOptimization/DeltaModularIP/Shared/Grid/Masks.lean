import GroupOptimization.DeltaModularIP.Shared.Binary.WidthBalanced
import GroupOptimization.DeltaModularIP.Shared.Grid.Dual

/-! # Choosing a binary expression for every outside column in the span -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {Y I C L : Set E} {e : E}

theorem mask_exists (out : e ∉ Y) (span : e ∈ hull U Y) :
    ∃ S ⊆ Y, Dep U (insert e S) := by
  let V := center (dual U) (insert e Y)ᶜ
  have rank : rk V {e} = 1 := by
    have a := nullity_add_dual_rank U (insert e Y)
    have b := nullity_add_dual_rank U Y
    have c := Outside.pin_rank (dual U) (insert e Y)ᶜ {e}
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
  have mem := Wing.mem_center_iff.mp hx.1
  refine ⟨activeOn Y x,fun _ m ↦ m.1,x,mem.1,?_⟩
  ext i
  simp only [activeOn,Set.mem_insert_iff,Set.mem_ofPred_eq,Set.mem_univ,true_and]
  by_cases hit : i = e
  · simp [hit,nz]
  by_cases hi : i ∈ Y
  · simp [hit,hi]
  simp [hit,hi,mem.2 i (by simp [hi,hit])]

theorem columnMasks :
    ∀ {E : Type} [Fintype E] (U : Space E) (Y I : Set E),
      Disjoint Y I → I ⊆ hull U Y → ∃ M, Describes U Y I M := by
  intro E _ U Y I off span
  have get (e) (he : e ∈ I) := mask_exists (Set.disjoint_left.mp off.symm he) (span he)
  choose! M sub dep using get
  exact ⟨M,fun e he ↦ ⟨Set.disjoint_left.mp off.symm he,sub e he,dep e he⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Labels used by a family of tests

Restricting the circuits only removes tests, so a single choice of masks
works on every subfamily. An ordered pair uses at most c columns.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Relations
open scoped Classical

variable {E : Type} {P Q : Set (Set E)} {U : Space E} {Y I J : Set E}
    {M : E → Set E} {L : Set E × Set E → Set E} {c : ℕ}

theorem used_mono (L : Set E × Set E → Set E) (sub : Q ⊆ P) : used L Q ⊆ used L P :=
  Set.sUnion_mono (Set.image_mono (fun _ p ↦ ⟨sub p.1,sub p.2.1,p.2.2⟩))

variable [Fintype E]

theorem Describes.subset (h : Describes U Y I M) (sub : J ⊆ I) : Describes U Y J M :=
  fun _ m ↦ h _ (sub m)

theorem Assigned.describe (a : Assigned U Y (tests P) L c) :
    ∃ M, Describes U Y (used L P) M := by
  apply columnMasks
  · apply Set.disjoint_left.mpr
    rintro e ey ⟨_,⟨q,hq,rfl⟩,he⟩
    exact Set.disjoint_left.mp (a.cols q hq).off ey he
  rintro e ⟨_,⟨q,hq,rfl⟩,he⟩
  exact (a.cols q hq).span he

namespace Masks

theorem size (a : Assigned U Y (tests P) L c) (K : Set (Set E × Set E))
    (sub : K ⊆ tests P) : (⋃₀ (L '' K)).ncard ≤ K.ncard * c := by
  induction K, K.toFinite using Set.Finite.induction_on with
  | empty => simp
  | @insert q S fresh _ ih =>
    rw [Set.image_insert_eq, Set.sUnion_insert,Set.ncard_insert_of_notMem fresh,
      Nat.succ_mul,Nat.add_comm _ c]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add
      (a.size q (sub (Set.mem_insert _ _))).le (ih ((Set.subset_insert _ _).trans sub)))

theorem used_bound {m : ℕ} (a : Assigned U Y (tests P) L c) (sub : Q ⊆ P)
    (few : Q.ncard ≤ m) : (used L Q).ncard ≤ (m*m)*c := by
  have inc : tests Q ⊆ tests P := fun _ p ↦ ⟨sub p.1,sub p.2.1,p.2.2⟩
  have pairs : tests Q ⊆ Q ×ˢ Q := fun _ p ↦ ⟨p.1,p.2.1⟩
  refine (size a _ inc).trans (Nat.mul_le_mul_right _ ((Set.ncard_le_ncard pairs).trans ?_))
  rw [Set.ncard_prod]
  exact Nat.mul_le_mul few few

end Masks

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Small cell partitions and simultaneous visibility

For fixed other circuits the density bound limits the number of
forbidden extensions. Once these have been avoided, the invisible
columns at both ends together cannot exhaust a pair's list.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Relations
open scoped Classical

theorem masksSmall :
    open Finset Matrix Module Binary Function Mark Block in
    ∀ n a c m : ℕ, Sparse n a → ∃ k : ℕ, ∀ {E : Type} [Fintype E] (U : Space E)
      (P : Set (Set E)) (L : Set E × Set E → Set E) (M : E → Set E),
      OmitBoth n U → Direct U P → Assigned U (⋃₀ P) (tests P) L c →
      Describes U (⋃₀ P) (used L P) M → k ≤ P.ncard →
      ∃ Q ⊆ P, Q.ncard = m ∧ FewCells M L Q a := by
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

theorem seeBoth :
    open Finset Matrix Module Binary Function Mark Block in
    ∀ {E : Type} [Fintype E] (U : Space E) (P Q : Set (Set E)) (L : Set E × Set E → Set E)
      (M : E → Set E) (a c : ℕ),
      Assigned U (⋃₀ P) (tests P) L c → Describes U (⋃₀ P) (used L P) M →
      Q ⊆ P → FewCells M L Q a → 2 * 2^a < c → VisiblePairs M L Q := by
  intro E _ U P Q L M a c assign desc sub few large C hc D hd ne
  have pair : (C,D) ∈ tests P := ⟨sub hc,sub hd,ne⟩
  have cols := assign.cols _ pair
  have inc : L (C,D) ⊆ used L P :=
    Set.subset_sUnion_of_mem (Set.mem_image_of_mem L pair)
  let bad (A : Set E) := {e ∈ L (C,D) | ¬ Visible M (nonincident L Q A) A e}
  have size (A : Set E) (ha : A ∈ Q)
      (ind : Mark.rk (Block.center U ((⋃₀ P) \ A)) (L (C,D)) = (L (C,D)).ncard) :
      (bad A).ncard ≤ 2^a :=
    (invisibleCount U _ A _ (nonincident L Q A) M (Set.subset_sUnion_of_mem (sub ha))
      (desc.subset inc) ind).trans (Nat.pow_le_pow_right (by decide) (few A ha))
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

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Forcing two disjoint sides with a column at every cross pair -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

theorem cellMinor :
    ∀ {E : Type} [Fintype E] (U : Space E) (P Q A B : Set (Set E)) (M : E → Set E)
      (I : Set E) (W : Set E → Set E),
      Direct U P → Q ⊆ P → Describes U (⋃₀ P) I M → CellChoice M I Q A B W →
      ∃ J, Bipartite (center U J) (W '' A) (W '' B) ∧
        (W '' A).ncard = A.ncard ∧ (W '' B).ncard = B.ncard := cellMinor_of_slice sliceCircuits removeWhole

theorem forceBipartite :
    ∀ n l r : ℕ, 4 ≤ n → 1 ≤ l → 1 ≤ r → ∃ m h : ℕ, 2 ≤ m ∧ 1 ≤ h ∧
      ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)),
        OmitBoth n U → Direct U P → P.ncard = m → PairLinks U P h →
        ∃ (V : Space E) (A B : Set (Set E)), OmitBoth n V ∧ Bipartite V A B ∧
          A.ncard = l ∧ B.ncard = r := by
  intro n l r hn hl hr
  obtain ⟨a,ha,sparse⟩ := density n hn
  let c := 2 * 2^a + 1
  obtain ⟨m,pick⟩ := pickCells a l r ha hl hr
  obtain ⟨k,thin⟩ := masksSmall n a c m sparse
  have two : 2 ≤ c := by
    have pos : 0 < 2^a := by positivity
    unfold c
    omega
  obtain ⟨h,hh,pairs⟩ := allPairs n c (k+2) hn two
  refine ⟨k+2,h,by omega,hh,?_⟩
  intro E _ U P exc dir count links
  obtain ⟨V,L,omits,direct,ass⟩ := pairs U P exc dir count links
  obtain ⟨M,des⟩ := ass.describe
  obtain ⟨Q,sub,sz,few⟩ := thin V P L M omits direct ass des (by omega)
  have both := seeBoth V P Q L M a c ass des sub few (Nat.lt_succ_self _)
  obtain ⟨A,B,W,al,br,choice⟩ := pick Q M L sz.ge few both
  obtain ⟨J,bic,left,right⟩ := cellMinor V P Q A B M (used L Q) W direct sub
    (des.subset (used_mono _ sub)) choice
  exact ⟨_,_,_,(paddedExclusion n V J omits).1,bic,left.trans al,right.trans br⟩

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Coordinates for the obstruction to gluing two local words

Inside the direct sum of the two projections, the original space has
codimension equal to the order of the cut. Use coordinates on the image
of this direct sum in the ambient quotient by the original space.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid.BoundarySplit

open Binary Module Replication

variable {K X Y : Type} [Field K]

def envelope (U : Submodule K (X ⊕ Y → K)) :=
  directSum (Replication.copies U Sum.inl) (Replication.copies U Sum.inr)

theorem le_envelope (U : Submodule K (X ⊕ Y → K)) : U ≤ envelope U :=
  fun x hx ↦ mem_directSum.mpr ⟨⟨x,hx,rfl⟩,x,hx,rfl⟩

theorem obstruction [Fintype X] [Fintype Y] (U : Submodule K (X ⊕ Y → K)) (t : ℕ)
    (ord : cutOrder U (Set.range Sum.inl) = t) :
    ∃ f : (X ⊕ Y → K) →ₗ[K] (Fin t → K),
      (∀ x ∈ envelope U, f x = 0 ↔ x ∈ U) ∧
      ∀ z, ∃ x ∈ envelope U, f x = z := by
  let P := (envelope U).map U.mkQ
  have rank : finrank K P = t := by
    have eq : (Set.range (Sum.inl : X → X ⊕ Y))ᶜ = Set.range Sum.inr := by
      ext i
      cases i <;> simp
    have total := cutOrder_add_finrank U (Set.range Sum.inl)
    rw [ord,eq,Trace.finrank_project_range,Trace.finrank_project_range,
      ← Binary.finrank_directSum] at total
    have dim := finrank_map_add_finrank_inf_ker (envelope U) U.mkQ
    rw [Submodule.ker_mkQ,inf_eq_right.mpr (le_envelope U)] at dim
    exact Nat.add_right_cancel (dim.trans total.symm)
  let e : P ≃ₗ[K] (Fin t → K) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [rank,finrank_pi,Fintype.card_fin])
  obtain ⟨g,hg⟩ := e.toLinearMap.exists_extend
  refine ⟨g.comp U.mkQ,?_,?_⟩
  · intro x hx
    let y : P := ⟨U.mkQ x,⟨x,hx,rfl⟩⟩
    have val : g (U.mkQ x) = e y := DFunLike.congr_fun hg y
    rw [LinearMap.comp_apply,val,map_eq_zero_iff _ e.injective]
    exact (show y = 0 ↔ U.mkQ x = 0 from Subtype.ext_iff).trans
      (by rw [← LinearMap.mem_ker,Submodule.ker_mkQ])
  intro z
  obtain ⟨y,rfl⟩ := e.surjective z
  obtain ⟨x,hx,h⟩ := y.property
  exact ⟨x,hx,by rw [LinearMap.comp_apply,h]; exact DFunLike.congr_fun hg y⟩

end GroupOptimization.DeltaModularIP.Shared.Grid.BoundarySplit

/-! # Reading a cut by two surjective linear traces

Evaluate the quotient map on the left word padded with zeros, and on the
negative of the padded right word. Each quotient value is attained by a
single original word on both sides: take the difference of two original
words that lift the left and right parts of a representative.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Replication BoundarySplit

theorem boundarySplit :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    ∀ {K X Y : Type} [Field K] [Fintype X] [Fintype Y] (U : Submodule K (X ⊕ Y → K))
      (t : ℕ), cutOrder U (Set.range Sum.inl) = t →
      ∃ (A : Trace.Side K X (Fin t)) (B : Trace.Side K Y (Fin t)), U = Trace.glue A B := by
  intro K X Y _ _ _ U t ord
  obtain ⟨f,ker,onto⟩ := obstruction U t ord
  let L := f.comp ((joinWords K X Y).comp (LinearMap.inl K (X → K) (Y → K)))
  let R := -(f.comp ((joinWords K X Y).comp (LinearMap.inr K (X → K) (Y → K))))
  have value (x : X ⊕ Y → K) : L (x ∘ Sum.inl) - R (x ∘ Sum.inr) = f x := by
    change f (Sum.elim (x ∘ Sum.inl) (0 : Y → K)) -
      -f (Sum.elim (0 : X → K) (x ∘ Sum.inr)) = f x
    rw [sub_neg_eq_add,← map_add]
    congr 1
    funext i
    cases i <;> simp
  have same (x) (hx : x ∈ U) : L (x ∘ Sum.inl) = R (x ∘ Sum.inr) :=
    sub_eq_zero.mp ((value x).trans ((ker x (le_envelope U hx)).mpr hx))
  have realize (z) : ∃ x ∈ U, L (x ∘ Sum.inl) = z := by
    obtain ⟨r,hr,rfl⟩ := onto z
    obtain ⟨⟨x,hx,l⟩,⟨y,hy,k⟩⟩ := mem_directSum.mp hr
    change x ∘ Sum.inl = r ∘ Sum.inl at l
    change y ∘ Sum.inr = r ∘ Sum.inr at k
    refine ⟨x-y,U.sub_mem hx hy,?_⟩
    change L (x ∘ Sum.inl - y ∘ Sum.inl) = _
    rw [map_sub,l,same y hy,k,value]
  have left : (Replication.copies U Sum.inl).map L = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨x,hx,hz⟩ := realize z
    exact ⟨_,⟨x,hx,rfl⟩,hz⟩
  have right : (Replication.copies U Sum.inr).map R = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨x,hx,hz⟩ := realize z
    exact ⟨_,⟨x,hx,rfl⟩,(same x hx).symm.trans hz⟩
  refine ⟨⟨_,L,left⟩,⟨_,R,right⟩,?_⟩
  ext x
  rw [Trace.mem_glue]
  constructor
  · exact fun hx ↦ ⟨⟨x,hx,rfl⟩,⟨x,hx,rfl⟩,same x hx⟩
  rintro ⟨hx,hy,eq⟩
  exact (ker x (mem_directSum.mpr ⟨hx,hy⟩)).mp ((value x).symm.trans (sub_eq_zero.mpr eq))

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # From a terminal-free bound to a bound on the smaller shore -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Finset
open scoped Classical

theorem fewestControlled_of_terminalFree (h : (
    open Matrix Module Function Cap Saturation in
    ∀ {K I : Type} [Field K] [Fintype K] [Fintype I] (V : Submodule K (I → K))
      (q : ℕ), ∃ b : ℕ, ∀ {E : Type} [Fintype E] (U : Submodule K (E → K)) (T S : Set E),
        Fewest V U T → Disjoint S T → cutOrder U S = q → Nat.card S ≤ b)) :
    open Matrix Module Function Cap Saturation in
    ∀ {I : Type} [Fintype I] (V : Submodule (ZMod 2) (I → ZMod 2)),
      ∃ g : ℕ → ℕ, Monotone g ∧ (∀ t, 0 < g t) ∧
        ∀ {E : Type} [Fintype E] (U : Submodule (ZMod 2) (E → ZMod 2)) (T : Set E),
          Fewest V U T → Minimum.Controlled U g := by
  intro I _ V
  choose b bound using h V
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

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Minimizing across all spaces omitting one represented minor -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Replication

variable {K I E F : Type} [Field K] [Fintype E] [Fintype F]
    {U : Submodule K (E → K)} {V : Submodule K (I → K)} {T S : Set E}

omit [Fintype E] [Fintype F] in
theorem FullyLinked.relabel (h : FullyLinked U T) (e : F ≃ E) :
    FullyLinked (Replication.copies U e) (e ⁻¹' T) := by
  intro S
  have eq : S = e ⁻¹' (e '' S) := (Set.preimage_image_eq _ e.injective).symm
  have card (D : Set E) : Nat.card ↥(e ⁻¹' D) = Nat.card D :=
    Nat.card_congr (e.subtypeEquivOfSubtype (p := (· ∈ D)))
  rw [eq,cutOrder_equiv,← Set.preimage_inter,← Set.preimage_sdiff,card,card]
  exact h _

theorem Fewest.relabel (h : Fewest V U T) (e : F ≃ E) :
    Fewest V (Replication.copies U e) (e ⁻¹' T) := by
  refine ⟨fun m ↦ h.omitted (((Minor.refl (U := U)).has.relabel e).trans m), h.linked.relabel e,?_⟩
  intro G _ W R excluded eq link
  have card : Nat.card ↥(e ⁻¹' T) = Nat.card T :=
    Nat.card_congr (e.subtypeEquivOfSubtype (p := (· ∈ T)))
  exact (Nat.card_congr e).trans_le (h.least W R excluded (eq.trans card) link)

theorem fewest (excluded : ¬ HasMinor U V) (link : FullyLinked U T) :
    ∃ (G : Type) (_ : Fintype G) (W : Submodule K (G → K)) (R : Set G),
      Nat.card R = Nat.card T ∧ Fewest V W R := by
  let P (n : ℕ) := ∃ (G : Type) (_ : Fintype G) (W : Submodule K (G → K)) (R : Set G),
    ¬ HasMinor W V ∧ Nat.card R = Nat.card T ∧ FullyLinked W R ∧ Nat.card G = n
  have ex : ∃ n, P n := ⟨_,E,inferInstance,U,T,excluded,rfl,link,rfl⟩
  obtain ⟨G,iG,W,R,no,eq,links,sz⟩ := Nat.find_spec ex
  refine ⟨G,iG,W,R,eq,no,links,?_⟩
  intro J iJ Z B hn hc hl
  exact sz.trans_le (Nat.find_min' ex ⟨J,iJ,Z,B,hn,hc.trans eq,hl,rfl⟩)

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Replacing a terminal-free shore in a smallest excluded-minor witness -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Replication

variable {K I E F : Type} [Field K] [Fintype E] [Fintype F]
    {U : Submodule K (E → K)} {V : Submodule K (I → K)} {T S : Set E}

theorem Fewest.exchange {X X' Y Z : Type} [Fintype X] [Fintype X'] [Fintype Y] [Fintype Z]
    {A : Trace.Side K X Z} {A' : Trace.Side K X' Z} {B : Trace.Side K Y Z}
    {R : Set Y} (h : Fewest V (Trace.glue A B) (Sum.inr '' R))
    (cuts : cutData A' = cutData A) (reads : minorData I A' = minorData I A) :
    Nat.card X ≤ Nat.card X' := by
  have excluded : ¬ HasMinor (Trace.glue A' B) V := by
    intro m
    apply h.omitted
    exact liftMinor A A' B V (fun H ↦ (congrFun reads H).subset) m
  have count : Nat.card ↥((Sum.inr : Y → X' ⊕ Y) '' R) =
      Nat.card ↥((Sum.inr : Y → X ⊕ Y) '' R) := by
    rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,Set.ncard_image_of_injective _ Sum.inr_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective]
  have small := h.least _ _ excluded count (liftLinks A A' B R cuts.subset h.linked)
  simpa only [Nat.card_sum,add_le_add_iff_right] using small

theorem terminalFree :
    ∀ {K I : Type} [Field K] [Fintype K] [Fintype I] (V : Submodule K (I → K))
      (q : ℕ), ∃ b : ℕ, ∀ {E : Type} [Fintype E] (U : Submodule K (E → K)) (T S : Set E),
        Fewest V U T → Disjoint S T → cutOrder U S = q → Nat.card S ≤ b := by
  intro K I _ _ _ V q
  obtain ⟨b,short⟩ := shortSide (K := K) (I := I) q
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

theorem fewestControlled :
    ∀ {I : Type} [Fintype I] (V : Submodule (ZMod 2) (I → ZMod 2)),
      ∃ g : ℕ → ℕ, Monotone g ∧ (∀ t, 0 < g t) ∧
        ∀ {E : Type} [Fintype E] (U : Submodule (ZMod 2) (E → ZMod 2)) (T : Set E),
          Fewest V U T → Minimum.Controlled U g := fewestControlled_of_terminalFree terminalFree

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # From arbitrary width to a controlled witness in an excluded-minor class -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem linkedReduction_of_both (both : (
    ∀ {E : Type} [Fintype E] (n : ℕ) (U : Submodule (ZMod 2) (E → ZMod 2)),
      ¬ HasMinor U (gradient n) → OmitBoth (n+1) U)) :
    LinkedBound → BinaryGrid := by
  intro bound n hn
  obtain ⟨g,mono,pos,controlled⟩ := fewestControlled (gradient n)
  obtain ⟨b,limit⟩ := bound (n+1) g (by omega) mono pos
  refine ⟨b+4,?_⟩
  intro E _ U excluded
  by_contra! wide
  obtain ⟨T,size,linked⟩ := manyTerminals U (b+4) (by omega) wide
  obtain ⟨F,iF,W,R,count,h⟩ := fewest excluded linked
  have upper := limit W R (both _ W h.omitted) (controlled W R h) h.linked
  omega

theorem rational_of_binary (binary : BinaryGrid) : ExcludedBound := by
  intro D _ n hn
  obtain ⟨w,h⟩ := binary n hn
  exact ⟨w,fun L _ ↦ h (modTwo L)⟩

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Excluding a grid in both polarities

Restricting a larger square to its initial rows and columns gives the
smaller gradient space. The dual-grid minor handles the other polarity.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Replication Function

theorem gradient_minor {m n : ℕ} (le : m ≤ n) : HasMinor (gradient n) (gradient m) := by
  let a := Fin.castLE le
  let b := Fin.castLE (Nat.succ_le_succ le)
  have ia : Injective a := fun _ _ eq ↦ Fin.ext (congrArg (Fin.val (n := n)) eq)
  have ib : Injective b := fun _ _ eq ↦ Fin.ext (congrArg (Fin.val (n := n+1)) eq)
  let v : Vertex m → Vertex n := Prod.map b b
  let f : Edge m → Edge n := Sum.map (Prod.map a b) (Prod.map b a)
  have iv : Injective v := ib.prodMap ib
  have inj : Injective f := (ia.prodMap ib).sumMap (ib.prodMap ia)
  have read_edge (p : Vertex n → ZMod 2) :
      read (ZMod 2) f (difference n p) = difference m (p ∘ v) := by
    funext i
    cases i <;> rfl
  have eq : Replication.copies (gradient n) f = gradient m := by
    ext x
    constructor
    · rintro ⟨_,⟨p,rfl⟩,rfl⟩
      exact ⟨_,(read_edge p).symm⟩
    rintro ⟨p,rfl⟩
    have ext : extend v p 0 ∘ v = p := funext (iv.extend_apply p 0)
    exact ⟨_,⟨extend v p 0,rfl⟩,by rw [read_edge,ext]⟩
  rw [← eq]
  exact (Minor.refl (U := gradient n)).has.read_inj inj

theorem bothPolarities_of_dual (h : (
    open Finset Matrix Module Cap Saturation in
    open scoped Classical in
    ∀ n : ℕ, HasMinor (dual (gradient (n+1))) (gradient n))) :
    open Finset Matrix Module Cap Saturation in
    open scoped Classical in
    ∀ {E : Type} [Fintype E] (n : ℕ) (U : Submodule (ZMod 2) (E → ZMod 2)),
      ¬ HasMinor U (gradient n) → OmitBoth (n+1) U := by
  intro E _ n U excluded
  refine ⟨fun g ↦ excluded (g.trans (gradient_minor (Nat.le_succ n))),?_⟩
  intro g
  have opp := g.dual
  rw [dual_dual] at opp
  exact excluded (opp.trans (h n))

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Only the linked-set bound remains in the grid argument -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem bothPolarities :
    ∀ {E : Type} [Fintype E] (n : ℕ) (U : Submodule (ZMod 2) (E → ZMod 2)),
      ¬ HasMinor U (gradient n) → OmitBoth (n+1) U := bothPolarities_of_dual dualGrid

theorem linkedReduction :
    LinkedBound → BinaryGrid := linkedReduction_of_both bothPolarities

theorem rationalReduction :
    LinkedBound → ExcludedBound := fun h ↦ rational_of_binary (linkedReduction h)

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Projecting the patched circuit words onto a bipartite code -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Relations Block
open scoped Classical

theorem portProjection :
    open Finset Matrix Module Binary Function Mark in
    ∀ {E : Type} [Fintype E] {k : ℕ} (U : Space E) (common : Bool) (C : Ends k → Set E)
      D K L p r e, Ports U common C D K L p r e → ∃ J : Set E, HasCode (center U J) k common := by
  intro E _ k U common C D K L p r e ports
  obtain ⟨J,allowed,patch⟩ :=
    patching U (Sum.elim C D) (Sum.elim K L) ports.inj ports.dir
  have read (x : Bits E) (hx : x ∈ center U J) (v : Ends k) (t : Fin k) :
      x (e v t) = x (p v t) + x (r (edge v t)) :=
    ports.read v t x hx.1 (allowed x hx (.inl v)) (allowed x hx (.inr (edge v t)))
  refine ⟨J,r,fun z ↦ e (.inl z.1) z.2,fun z ↦ e (.inr z.2) z.1,?_,?_⟩
  · intro x hx
    refine ⟨fun z ↦ x (p (.inl z.1) z.2),fun z ↦ x (p (.inr z.2) z.1),⟨?_,?_⟩,?_⟩
    · exact fun i ↦ ports.mode (.inl i) x (allowed x hx (.inl (.inl i)))
    · exact fun j ↦ ports.mode (.inr j) x (allowed x hx (.inl (.inr j)))
    rintro ⟨i,j⟩
    exact ⟨read x hx (.inl i) j,read x hx (.inr j) i⟩
  intro a b u fits
  let endpoint : Ends k → Bits (Fin k) :=
    Sum.elim (fun i j ↦ a (i,j)) (fun j i ↦ b (i,j))
  have mode (v : Ends k) : Mode common (endpoint v) := by
    cases v with
    | inl i => exact fits.1 i
    | inr j => exact fits.2 j
  choose left okLeft value using fun v ↦ ports.realize v (endpoint v) (mode v)
  choose right okRight bit using fun z ↦ ports.free z (u z)
  have ok (i : Ends k ⊕ Board k) :
      Allows (Sum.elim C D i) (Sum.elim K L i) (Sum.elim left right i) := by
    cases i with
    | inl v => exact okLeft v
    | inr z => exact okRight z
  obtain ⟨x,hx,same⟩ := patch (Sum.elim left right) ok
  have free (z : Board k) : x (r z) = u z :=
    (same (.inr z) _ (ports.right z)).trans (bit z)
  have eval (v : Ends k) (t : Fin k) : x (e v t) = endpoint v t + u (edge v t) := by
    have val : x (p v t) = endpoint v t :=
      (same (.inl v) _ (ports.left v t)).trans (value v t)
    rw [read x hx,val,free]
  refine ⟨x,hx,?_⟩
  rintro ⟨i,j⟩
  exact ⟨free (i,j),eval (.inl i) j,eval (.inr j) i⟩

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Paired circuits force too many points in one polarity -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

theorem portSelection :
    ∀ k : ℕ, 3 ≤ k → ∃ b : ℕ, 1 ≤ b ∧
      ∀ {E : Type} [Fintype E] (U : Space E) (A B : Set (Set E)),
        Bipartite U A B → A.ncard = 2 * (2*k) → B.ncard = b →
        ∃ (common : Bool) (C : Ends k → Set E), ∃ D K L p r e, Ports U common C D K L p r e := portSelection_of_gates bothSides leftGate rightGate

theorem forceCode :
    ∀ n k : ℕ, 4 ≤ n → 3 ≤ k → ∃ m h : ℕ, 2 ≤ m ∧ 1 ≤ h ∧
      ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)),
        OmitBoth n U → Direct U P → P.ncard = m → PairLinks U P h →
        ∃ (V : Space E) (common : Bool), OmitBoth n V ∧ HasCode V k common := by
  intro n k hn hk
  obtain ⟨b,hb,select⟩ := portSelection k hk
  obtain ⟨m,h,hm,hh,force⟩ := forceBipartite n (2 * (2*k)) b hn (by omega) hb
  refine ⟨m,h,hm,hh,?_⟩
  intro E _ U P exc dir count links
  obtain ⟨V,A,B,omits,bic,ca,cb⟩ := force U P exc dir count links
  obtain ⟨u,C,D,K,L,p,r,e,ports⟩ := select V A B bic ca cb
  obtain ⟨J,proj⟩ := portProjection V u C D K L p r e ports
  exact ⟨_,u,(paddedExclusion n V J omits).1,proj⟩

theorem noCircuitFamily : NoCircuitFamily := by
  intro n hn
  obtain ⟨a,ha,sparse⟩ := density n hn
  obtain ⟨m,h,hm,hh,force⟩ := forceCode n (2*a+1) hn (by omega)
  refine ⟨m,h,hm,hh,?_⟩
  intro E _ U P exc dir count links
  obtain ⟨V,u,omits,code⟩ := force U P exc dir count links
  have := codeDensity n a _ sparse V u omits code
  nlinarith

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # The binary grid theorem and its saturated rational specialization -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem linkedBound : LinkedBound := linkedBound_of_obstruction noCircuitFamily

theorem binaryGrid : BinaryGrid := linkedReduction linkedBound

theorem excludedBound : ExcludedBound := rationalReduction linkedBound

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Applying the grid exclusion bound in both polarities -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Cap Saturation

theorem extraction :
    open Triangular in
    ExcludedBound → LargeGrids := by
  intro h hb
  obtain ⟨D,g,hD,hg,hp,hf⟩ := branchFamily hb
  refine ⟨D,g,hD,hg,hp,?_⟩
  intro k n hn
  obtain ⟨w,hw⟩ := h D (by omega) n hn
  obtain ⟨ι,i,L,hL,hU⟩ := hf (k+w+1)
  refine ⟨ι,i,L,hL,?_⟩
  intro U hu
  obtain ⟨hd,ht,hc,hl⟩ := hU U hu
  refine ⟨by omega,ht,hc,by omega,?_⟩
  by_contra hx
  have hh : branchWidth U ≤ w := by
    rcases hu with rfl | hu
    · exact hw L hL hx
    rw [Set.mem_singleton_iff,← modTwo_dual] at hu
    rw [hu] at hx ⊢
    exact hw (dual L) (by rwa [rho_dual]) hx
  omega

end GroupOptimization.DeltaModularIP.Shared.Grid

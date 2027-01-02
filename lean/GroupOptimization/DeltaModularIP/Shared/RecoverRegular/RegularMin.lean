import GroupOptimization.DeltaModularIP.Shared.Device.StarSlots
import GroupOptimization.DeltaModularIP.Shared.OddPivot.OddProgress
import GroupOptimization.DeltaModularIP.Shared.PathSlots.SlotUniform
import GroupOptimization.DeltaModularIP.Shared.RecoverRegular.RegularRelation
import GroupOptimization.DeltaModularIP.Shared.SignTable.SignStages

/-! # Extracting independent integral rows before saturated reduction -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Matrix Polyhedra IP Module GroupSFM GroupSFM.Machine GroupConstrainedIP BinaryCode
open scoped Classical

variable {r n : ℕ}

private def independent (H : Matrix (Fin r) (Fin n) ℤ) :
    Matrix (Fin (overQ H).rank) (Fin n) ℤ :=
  H.submatrix (Greedy.order (overQ H) ∅ rfl) id

private theorem sameRows (H : Matrix (Fin r) (Fin n) ℤ) :
    Cap.Presents (independent H) (Cap.rowSpace H) := by
  have li : LinearIndependent ℚ (overQ (independent H)).row :=
    (Greedy.order_spec (overQ H) ∅ rfl).2
  refine ⟨li,Submodule.eq_of_le_of_finrank_le (Submodule.span_mono ?_) ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨Greedy.order (overQ H) ∅ rfl i,rfl⟩
  change finrank ℚ (Submodule.span ℚ (Set.range (overQ H).row)) ≤
    finrank ℚ (Submodule.span ℚ (Set.range (overQ (independent H)).row))
  rw [finrank_span_eq_card li,Fintype.card_fin,← rank_eq_finrank_span_row]

private theorem bit_nonzero (q : ℚ) :
    ((OddPivot.bit q : ℚ) ≠ 0) ↔ ((OddPivot.bit q : ZMod 2) ≠ 0) := by
  have h : OddPivot.bit q = 0 ∨ OddPivot.bit q = 1 := by
    unfold OddPivot.bit
    omega
  rcases h with h | h <;> simp [h]

private theorem encode {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℚ}
    (h : SP E (fun i ↦ .integerMatrix (OddPivot.reduce (A i)))) :
    SP E (fun i ↦ matrix ((OddPivot.reduce (A i)).map (Int.castRingHom (ZMod 2)))) := by
  refine h.len.vec fun _ l j ↦ ?_
  have row := (h.pull l).get (i := fun i ↦ i.2) j
  refine row.len.vec fun F t k ↦ ?_
  exact (((row.pull t).entry k).eqQ (Run.zeroQ F)).neg.iff fun i ↦
    bit_nonzero (A i.1.1 i.1.2 i.2)

/-- Computing a basis after saturation, allowing redundant or empty input rows. -/
theorem saturatedCode :
    open Saturation in
    ∀ (D : ℕ) {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
      {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ},
      SP E (fun i ↦ OddPivot.input (H i)) →
      (∀ i, Cap.AtMost (Cap.rowSpace (H i)) D) →
      ∃ A : ∀ i, Matrix (Fin (overQ (H i)).rank) (Fin (n i)) (ZMod 2),
        SP E (fun i ↦ matrix (A i)) ∧ ∀ i, space (A i) = modTwo (Cap.rowSpace (H i)) := by
  intro D Ω E r n H data cap
  have mat : SP E (fun i ↦ .mat (overQ (H i))) := data.snd
  have ids := mat.greedyOrder mat.len.empty (fun _ ↦ rfl)
  have selected : SP E (fun i ↦ OddPivot.input (independent (H i))) :=
    data.fst.both (mat.pickRows ids)
  have bound (i) : Cap.rho (Cap.rowSpace (independent (H i))) ≤ D := by
    rw [(sameRows _).2,Cap.rho_le_iff]
    exact cap i
  obtain ⟨J,code,cert⟩ := OddPivot.compute D selected (fun i ↦ (sameRows (H i)).1) bound
  refine ⟨_,encode (A := fun i ↦ OddPivot.chart (independent (H i)) (J i)) code.snd.snd,?_⟩
  intro i
  rw [← (sameRows (H i)).2]
  exact (cert i).span

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Projecting and taking sections on fixed shores -/

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Binary Block.Replacement
open scoped Classical

variable {n : ℕ} {U : Space n} {S : Finset (Fin n)} {x : Fin n → ZMod 2}

theorem mem_lower : x ∈ lower U S ↔ x ∈ U ∧ ∀ i ∉ S, x i = 0 := by
  constructor
  · intro hx
    exact ⟨on_section U (↑S) hx,pad_on (↑S : Set (Fin n)) (sectionSpace U (↑S)) x hx⟩
  rintro ⟨hx,zero⟩
  exact mem_pad.mpr ⟨mem_sectionSpace.mpr ⟨x,hx,funext fun i ↦ zero i.val i.property,rfl⟩,zero⟩

theorem mem_upper : x ∈ upper U S ↔ ∃ y ∈ U, x = PathCube.keep S y := by
  change x ∈ pad (↑S) (project U (↑S)) ↔ _
  rw [mem_pad,mem_project]
  constructor
  · rintro ⟨⟨y,hy,eq⟩,zero⟩
    refine ⟨y,hy,?_⟩
    funext i
    unfold PathCube.keep
    split
    · next hi => exact (congrFun eq ⟨i,hi⟩).symm
    · next hi => exact zero i hi
  rintro ⟨y,hy,rfl⟩
  refine ⟨⟨y,hy,?_⟩,fun i hi ↦ ite_eq_right hi⟩
  funext i
  exact (ite_eq_left i.property).symm

theorem shores :
    open Finset Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode in
    ∀ {n : ℕ} (U : Space n) (S : Finset (Fin n)),
      onSet (upper U S) S ∧ onSet (lower U S) S ∧
      lower U S ≤ U ∧ lower U S ≤ upper U S ∧
      codimSum (lower U S) (upper U S) = order U S ∧
      (Regular U → clear U S) := by
  intro n U S
  refine ⟨pad_on (↑S : Set (Fin n)) (project U (↑S)),
    pad_on (↑S : Set (Fin n)) (sectionSpace U (↑S)),on_section U (↑S),?_,?_,?_⟩
  · intro x hx
    obtain ⟨mem,zero⟩ := mem_lower.mp hx
    refine mem_upper.mpr ⟨x,mem,?_⟩
    funext i
    by_cases hi : i ∈ S
    · exact (ite_eq_left hi).symm
    exact (zero i hi).trans (ite_eq_right hi).symm
  · rw [lower,upper,codimSum_cutSum,codimSum_self,add_zero,codimSum_section_project]
    rfl
  · intro reg
    exact ⟨(reg.project _).cutSum regular_bot,(reg.sectionSpace _).cutSum regular_bot⟩

theorem shoreCost :
    open Finset Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode in
    ∀ {n : ℕ} (U W : Space n) (S : Finset (Fin n)),
      codimSum (lower U S) (lower W S) + codimSum (upper U Sᶜ) (upper W Sᶜ) ≤ codimSum U W := by
  intro n U W S
  unfold lower upper
  rw [Finset.coe_compl,codimSum_cutSum,codimSum_cutSum,codimSum_self,codimSum_self,add_zero,add_zero]
  exact codimSum_section_project_le U W (↑S)

theorem shoreRestriction :
    open Finset Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode in
    ∀ {n : ℕ} (U : Space n) (S T : Finset (Fin n)), T ⊆ S →
      upper (upper U S) T = upper U T ∧ lower (lower U S) T = lower U T := by
  intro n U S T sub
  have nested (y : Fin n → ZMod 2) : PathCube.keep T (PathCube.keep S y) = PathCube.keep T y := by
    funext i
    by_cases hi : i ∈ T
    · simp [PathCube.keep,hi,sub hi]
    simp [PathCube.keep,hi]
  constructor
  · ext x
    rw [mem_upper,mem_upper]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨z,hz,rfl⟩ := mem_upper.mp hy
      exact ⟨z,hz,nested z⟩
    rintro ⟨y,hy,rfl⟩
    exact ⟨_,mem_upper.mpr ⟨y,hy,rfl⟩,(nested y).symm⟩
  ext x
  simp only [mem_lower]
  exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,fun i hi ↦ h.2 i (mt (@sub i) hi)⟩,h.2⟩⟩

private theorem upperCost (U W : Space n) (S : Finset (Fin n)) :
    codimSum (upper U S) (upper W S) + codimSum (lower U Sᶜ) (lower W Sᶜ) ≤ codimSum U W := by
  simpa only [compl_compl,add_comm] using shoreCost U W Sᶜ

private theorem equal_of_zero {U W : Space n} (zero : codimSum U W = 0) : U = W :=
  (distance_eq_zero_iff _ _).mp (Nat.eq_zero_of_le_zero ((distance_le_codimSum _ _).trans_eq zero))

theorem decrease :
    open Finset Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode in
    ∀ {n b : ℕ} (U W : Space n) (S : Finset (Fin n)), Regular W → codimSum U W ≤ b+1 →
      ¬ same U W Sᶜ → ∀ T ⊆ S, cheap U b T := by
  intro n b U W S reg bound diff T sub
  obtain ⟨up,lo⟩ := (shores W T).2.2.2.2.2 reg
  obtain ⟨upU,loU⟩ := shoreRestriction U S T sub
  obtain ⟨upW,loW⟩ := shoreRestriction W S T sub
  by_cases h : upper U Sᶜ = upper W Sᶜ
  · have pos : codimSum (lower U Sᶜ) (lower W Sᶜ) ≠ 0 := fun z ↦ diff ⟨h,equal_of_zero z⟩
    have budget := (upperCost U W S).trans bound
    have cut := upperCost (upper U S) (upper W S) T
    rw [upU,upW] at cut
    exact .inl ((regularCost_le _ up).trans (by omega))
  have pos : codimSum (upper U Sᶜ) (upper W Sᶜ) ≠ 0 := fun z ↦ h (equal_of_zero z)
  have budget := (shoreCost U W S).trans bound
  have cut := shoreCost (lower U S) (lower W S) T
  rw [loU,loW] at cut
  exact .inr ((regularCost_le _ lo).trans (by omega))

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

/-! # Joining disjoint regular pieces -/

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Binary Block.Replacement Module
open scoped Classical

variable {n : ℕ} {U V W : Space n} {S T : Finset (Fin n)}

private theorem upper_le (U V : Space n) (S : Finset (Fin n)) :
    codimSum (upper U S) (upper V S) ≤ codimSum U V := by
  have h := shoreCost U V Sᶜ
  rw [compl_compl] at h
  exact (Nat.le_add_left _ _).trans h

private theorem upper_fixed (h : onSet V S) : upper V S = V := by
  have fix (x) (hx : x ∈ V) : PathCube.keep S x = x := by
    funext i
    by_cases hi : i ∈ S
    · exact ite_eq_left hi
    exact (ite_eq_right hi).trans (h x hx i hi).symm
  ext x
  rw [mem_upper]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [fix y hy]
  exact fun hx ↦ ⟨x,hx,(fix x hx).symm⟩

theorem sectionPiece :
    open Finset Matrix Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode in
    ∀ {n h : ℕ} (U V : Space n) (S : Finset (Fin n)), Regular V →
      (codimSum (upper U S) V ≤ h ∨ codimSum (lower U S) V ≤ h) →
        piece U S (h + order U S) (upper V S) := by
  intro n h U V S reg approx
  refine ⟨((shores V S).2.2.2.2.2 reg).1,(shores V S).1,?_⟩
  have fixed := upper_fixed (shores U S).2.1
  apply le_trans _ (show codimSum (lower U S) V ≤ h + order U S from ?_)
  · simpa only [fixed] using upper_le (lower U S) V S
  rcases approx with hi | lo
  · have triangle := codimSum_triangle (lower U S) (upper U S) V
    rw [(shores U S).2.2.2.2.1] at triangle
    omega
  exact lo.trans (Nat.le_add_right _ _)

private theorem sumCost {A B : Space n} (d : Disjoint S T)
    (ha : onSet A S) (hb : onSet B T) (hv : onSet V S) (hw : onSet W T) :
    codimSum (A ⊔ B) (V ⊔ W) ≤ codimSum A V + codimSum B W := by
  have ds : Disjoint (↑S : Set (Fin n)) (↑T : Set (Fin n)) := Finset.disjoint_coe.mpr d
  rw [On.cut ha hb ds,On.cut hv hw ds,codimSum_cutSum]
  apply Nat.add_le_add
  · have h := codimSum_section_project_le A V (↑S : Set (Fin n))ᶜ
    rw [compl_compl] at h
    exact (Nat.le_add_left _ _).trans h
  exact (Nat.le_add_left _ _).trans (codimSum_section_project_le B W (↑S))

private theorem sub_lower (U : Space n) (h : S ⊆ T) : lower U S ≤ lower U T := by
  intro x hx
  obtain ⟨mem,zero⟩ := mem_lower.mp hx
  exact mem_lower.mpr ⟨mem,fun i hi ↦ zero i (fun hs ↦ hi (h hs))⟩

/-- Projection of the section on the union to the first shore has kernel
contained in the second section. Thus only the first cut order is charged. -/
private theorem sectionGap (U : Space n) (d : Disjoint S T) :
    codimSum (lower U (S ∪ T)) (lower U S ⊔ lower U T) ≤ order U S := by
  let L := lower U (S ∪ T)
  let f := restrictCoords (ZMod 2) (↑S : Set (Fin n))
  have ker : L ⊓ LinearMap.ker f ≤ lower U T := by
    intro x hx
    obtain ⟨mem,zero⟩ := mem_lower.mp hx.1
    refine mem_lower.mpr ⟨mem,?_⟩
    intro i hi
    by_cases hs : i ∈ S
    · exact congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,hs⟩
    exact zero i (by simp [hi,hs])
  have inc : lower U S ⊔ lower U T ≤ L :=
    sup_le (sub_lower U Finset.subset_union_left) (sub_lower U Finset.subset_union_right)
  have ds : Disjoint (↑S : Set (Fin n)) (↑T : Set (Fin n)) := Finset.disjoint_coe.mpr d
  have sum := On.rank (P := lower U S) (Q := lower U T)
    (shores U S).2.1 (shores U T).2.1 ds
  have proj : L.map f ≤ project U (↑S) := project_mono (shores U (S ∪ T)).2.2.1 _
  have cost : order U S + finrank (ZMod 2) (lower U S) = finrank (ZMod 2) (project U (↑S)) := by
    unfold lower order
    rw [finrank_cutSum,finrank_bot,add_zero,cutOrder_add_finrank_sectionSpace]
  rw [codimSum_comm,codimSum_of_le inc,sum]
  have := finrank_map_add_finrank_inf_ker L f
  have := Submodule.finrank_mono proj
  have := Submodule.finrank_mono ker
  omega

theorem unionPiece :
    open Finset Matrix Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode in
    ∀ {n a b : ℕ} {U V W : Space n} {S T : Finset (Fin n)},
      Disjoint S T → piece U S a V → piece U T b W →
      piece U (S ∪ T) (a + b + order U S) (V ⊔ W) := by
  intro n a b U V W S T d left right
  obtain ⟨rv,hv,cv⟩ := left
  obtain ⟨rw,hw,cw⟩ := right
  have ds : Disjoint (↑S : Set (Fin n)) (↑T : Set (Fin n)) := Finset.disjoint_coe.mpr d
  have vs : On V (↑S : Set (Fin n)) := hv
  have wt : On W (↑T : Set (Fin n)) := hw
  refine ⟨vs.regular wt ds rv rw,?_,?_⟩
  · have h := vs.sup wt
    rw [← Finset.coe_union] at h
    exact h
  have together := sumCost d (shores U S).2.1 (shores U T).2.1 hv hw
  have gap := sectionGap U d
  apply (codimSum_triangle _ (lower U S ⊔ lower U T) _).trans
  omega

theorem bothSides :
    open Finset Matrix Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode in
    ∀ {n a b : ℕ} {U V W : Space n} {S : Finset (Fin n)},
      piece U S a V → piece U Sᶜ b W →
      Regular (V ⊔ W) ∧ codimSum U (V ⊔ W) ≤ a + b + order U S := by
  intro n a b U V W S left right
  obtain ⟨reg,_,cost⟩ := unionPiece disjoint_compl_right left right
  have eq : lower U Finset.univ = U := by
    ext x
    simp [mem_lower]
  rw [show S ∪ Sᶜ = Finset.univ by ext i; simp,eq] at cost
  exact ⟨reg,cost⟩

theorem split_ok :
    open Finset Matrix Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode in
    ∀ {n a b c : ℕ} {U V W X : Space n} {S Y : Finset (Fin n)},
      S ⊆ Y → piece U S a V → piece U (Y \ S) b W → piece U Yᶜ c X →
      Regular ((V ⊔ W) ⊔ X) ∧
        codimSum U ((V ⊔ W) ⊔ X) ≤ a + b + c + order U S + order U Y := by
  intro n a b c U V W X S Y sub left right other
  have joined := unionPiece Finset.disjoint_sdiff left right
  rw [Finset.union_sdiff_of_subset sub] at joined
  obtain ⟨reg,cost⟩ := bothSides joined other
  exact ⟨reg,by omega⟩

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

/-! # Removing a certified smaller-budget region whenever both shores differ -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

variable {n r p b k : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V W : Space n} {B C : Mat n} {S T : Finset (Fin n)}

theorem complement (U : Space n) (S : Finset (Fin n)) : RecoverRegular.order U Sᶜ = RecoverRegular.order U S := by
  rw [RecoverRegular.order,coe_compl,cutOrder_compl]
  rfl

theorem empty_same (U W : Space n) : same U W ∅ := by
  have zero (V : Space n) : upper V ∅ = ⊥ := by
    refine bot_unique fun x hx ↦ ?_
    obtain ⟨y,_,rfl⟩ := mem_upper.mp hx
    simp [PathCube.keep,funext_iff]
  have sec (V : Space n) : lower V ∅ = ⊥ :=
    bot_unique ((shores V ∅).2.2.2.1.trans_eq (zero V))
  exact ⟨(zero U).trans (zero W).symm,(sec U).trans (sec W).symm⟩

theorem mismatch_side {m : ℕ} (bad : mismatched U W m) (H : Finset (Fin n)) :
    ∃ P, RecoverRegular.order U P ≤ m ∧ ¬ same U W Pᶜ ∧ H.card ≤ 2 * (H ∩ P).card := by
  obtain ⟨P,hp,left,right⟩ := bad
  by_cases large : H.card ≤ 2 * (H ∩ P).card
  · exact ⟨P,hp,right,large⟩
  have count := card_sdiff_add_card_inter H P
  rw [sdiff_eq_inter_compl] at count
  exact ⟨Pᶜ,by rwa [complement],by rwa [compl_compl],by omega⟩

theorem peel :
    ∀ {n b m d : ℕ} {U W : Space n} (B : Mat n) (L : Fin d → Finset (Fin n)),
      0 < m → Bᵀ = B → Shown U B → lists U m (6*m) L → Regular W → codimSum U W ≤ b+1 →
      mismatched U W m → ∀ Y, order U Y ≤ 6*m → 6*m < Y.card →
        ∃ i, narrow U m Y (Y ∩ L i) ∧ cheap U b (Y ∩ L i) := by
  intro n b m d U W B L pos sym showU list reg e bad Y small big
  obtain ⟨H,span,count⟩ := mark B Y (by rwa [showU]) big.le
  obtain ⟨P,bound,diff,enough⟩ := mismatch_side bad H
  have out : (Pᶜ : Finset (Fin n)).Nonempty :=
    nonempty_iff_ne_empty.mpr (fun h ↦ diff (h.symm ▸ empty_same U W))
  have live : (H ∩ P).Nonempty := card_pos.mp (by omega)
  obtain ⟨i,inside,sub⟩ := list.2 P out bound (H ∩ P) inter_subset_right live
    ((card_le_card inter_subset_left).trans_eq count)
  have hle := list.1 i
  refine ⟨i,⟨inter_subset_left,live.mono (subset_inter
    (inter_subset_left.trans span.1) inside),?_,?_⟩,decrease U W P reg e diff _
      (inter_subset_right.trans sub)⟩
  · have h := crossBound B Y (L i)
    rw [showU,showU,showU] at h
    omega
  have h := markBound B Y H (L i)ᶜ sym span
  rw [showU,showU,complement] at h
  have enough' : (H ∩ P).card ≤ (H ∩ L i).card :=
    card_le_card (subset_inter inter_subset_left inside)
  have card := card_sdiff_add_card_inter H (L i)
  rw [sdiff_eq_inter_compl] at card
  rw [show Y \ (Y ∩ L i) = Y ∩ (L i)ᶜ by ext; simp]
  omega

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Small cuts shared by a stalled input and its regular comparison -/

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Binary Finset
open scoped Classical

variable {n b : ℕ} {U W : Space n} {S : Finset (Fin n)}

theorem order_compl (U : Space n) (S : Finset (Fin n)) : order U Sᶜ = order U S :=
  complement U S

theorem small_compl (h : small U S) : small U Sᶜ := by
  rw [small,order_compl,compl_compl]
  exact ⟨h.1,h.2.2,h.2.1⟩

theorem least_compl (h : least U S) : least U Sᶜ :=
  ⟨small_compl h.1,fun T ht ↦ (order_compl U S).trans_le (h.2 T ht)⟩

theorem same.order_eq (h : same U W S) : order U S = order W S := by
  rw [← (shores U S).2.2.2.2.1,← (shores W S).2.2.2.2.1,h.1,h.2]

private theorem common_order (stop : stuck U b) (reg : Regular W) (cost : codimSum U W ≤ b+1)
    (short : order U S ≤ 2 ∨ order W S ≤ 2) :
    order U S = order W S ∧ (same U W S ∨ same U W Sᶜ) := by
  have limit : order U S ≤ width (b+1) := by
    have near := (distance_le_codimSum _ _).trans cost
    have bound : order U S ≤ order W S + 2 * distance U W :=
      cutOrder_le_add_two_mul_distance U W (↑S)
    unfold width
    omega
  have either : same U W S ∨ same U W Sᶜ := by
    by_contra! no
    exact stop W reg cost ⟨S,limit,no⟩
  refine ⟨?_,either⟩
  rcases either with h|h
  · exact h.order_eq
  exact (order_compl U S).symm.trans (h.order_eq.trans (order_compl W S))

private theorem connected (large : 11 ≤ n) (none : ¬ ∃ S, small W S) : InternalFour W := by
  refine ⟨by rw [Fintype.card_fin]; omega,?_⟩
  intro A
  let S := A.toFinset
  have left : Nat.card A = S.card := by rw [Nat.card_eq_fintype_card,← Set.toFinset_card]
  have right : Nat.card ↥(Aᶜ : Set (Fin n)) = Sᶜ.card := by
    rw [Nat.card_eq_fintype_card,← Set.toFinset_card]
    exact congrArg Finset.card (by ext; simp [S])
  have cut : cutOrder W A = order W S := by simp [order,S]
  rw [left,right,cut]
  have bad : ¬ small W S := fun h ↦ none ⟨S,h⟩
  unfold small at bad
  by_cases low : order W S ≤ 2
  · generalize order W S = t at *
    interval_cases t <;> simp only [pow_zero,pow_one,pow_two] at bad <;> omega
  omega

theorem minTransfer :
    open GroupSFM GroupSFM.Machine GroupConstrainedIP BinaryCode in
    ∀ {n b : ℕ} {U W : Space n}, stuck U b → Regular W → codimSum U W ≤ b+1 →
      (∀ S, (small U S ↔ small W S) ∧
        (small U S → order U S = order W S ∧ (same U W S ∨ same U W Sᶜ)) ∧
        (least U S ↔ least W S)) ∧
      ((¬ ∃ S, small U S) → either U (b+1)) := by
  intro n b U W stop reg cost
  have both (S) : small U S ↔ small W S := by
    constructor
    · intro hs
      rw [small,← (common_order stop reg cost (Or.inl hs.1)).1]
      exact hs
    intro hs
    rw [small,(common_order stop reg cost (Or.inr hs.1)).1]
    exact hs
  constructor
  · intro S
    refine ⟨both S,fun hs ↦ common_order stop reg cost (.inl hs.1),?_⟩
    constructor
    · rintro ⟨hs,minimal⟩
      refine ⟨(both S).mp hs,fun T ht ↦ ?_⟩
      rw [← (common_order stop reg cost (Or.inl hs.1)).1,
        ← (common_order stop reg cost (Or.inr ht.1)).1]
      exact minimal T ((both T).mpr ht)
    rintro ⟨hs,minimal⟩
    refine ⟨(both S).mpr hs,fun T ht ↦ ?_⟩
    rw [(common_order stop reg cost (Or.inr hs.1)).1,
      (common_order stop reg cost (Or.inl ht.1)).1]
    exact minimal T ((both T).mp ht)
  intro none
  by_cases tiny : n ≤ 10
  · exact .inl tiny
  have conn : InternalFour W := connected (by omega) fun ⟨S,h⟩ ↦ none ⟨S,(both S).mpr h⟩
  obtain ⟨v,G,g|g⟩ := Mark.classify W reg conn (by rw [Fintype.card_fin]; omega)
  · exact .inr (.inl ⟨W,⟨v,G.tail,G.head,g⟩,cost⟩)
  exact .inr (.inr ⟨dual W,⟨v,G.tail,G.head,g⟩,(dualCost U W).trans_le cost⟩)

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

/-! # The symmetric display of all binary cut orders -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

theorem display :
    ∀ {n r : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
      Shown (space A) (boundary A) ∧ (boundary A)ᵀ = boundary A := by
  intro n r A
  obtain ⟨normal,eq⟩ := sweep A
  constructor
  · intro S
    rw [← eq,cutFormula _ normal,← crossing _ normal]
    rfl
  rw [boundary,transpose_add,transpose_transpose,add_comm]

theorem boundaryCode :
    ∀ {Ω : Type} {E : Env Ω} {r n : Ω → ℕ} {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)},
      SP E (fun i ↦ SignTable.source (A i)) → SP E (fun i ↦ matrix (boundary (A i))) := by
  intro Ω E r n A arg
  have mat := tableCode (A := A) arg.snd.fst arg.snd.snd
  have tr := transposeCode mat arg.snd.fst
  refine mat.len.vec fun _ t j ↦ ?_
  have d := difference ((mat.pull t).get (i := fun i ↦ i.2) j)
    ((tr.pull t).get (i := fun i ↦ i.2) j)
  refine d.congr fun i ↦ ?_
  rw [sub_eq_add_neg,PathCube.minus]
  rfl

theorem rectCode :
    ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {B : ∀ i, Mat (n i)} {S T : ∀ i, Finset (Fin (n i))},
      SP E (fun i ↦ matrix (B i)) → SP E (fun i ↦ .mask (S i)) → SP E (fun i ↦ .mask (T i)) →
      SP E (fun i ↦ matrix (subrect (B i) (S i) (T i))) ∧
      SP E (fun i ↦ .idx (rect (B i) (S i) (T i)).rank) := by
  intro Ω E n B S T mat hs ht
  have h : SP E (fun i ↦ matrix (subrect (B i) (S i) (T i))) := by
    refine mat.len.vec fun _ t i ↦ ?_
    have row := (mat.pull t).get (i := fun i ↦ i.2) i
    have inside := (hs.pull t).mem i
    refine row.len.vec fun _ l j ↦ ?_
    have bit := (row.pull l).get (i := fun i ↦ i.2) j
    have marked := (inside.pull l).conj ((ht.pull (l.trans t)).mem j)
    refine (marked.conj bit).iff fun w ↦ ?_
    simp only [subrect,of_apply]
    split <;> grind
  have dim := (basisCode (A := fun i ↦ subrect (B i) (S i) (T i)) mat.len h).1
  exact ⟨h,dim.congr fun _ ↦ congrArg Value.idx (rectangle ..)⟩

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Square binary presentations for shores and sums -/

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset Matrix GroupSFM GroupSFM.Machine BinaryCode Binary
open scoped Classical

variable {n : ℕ}

private theorem spaceUp (B : Mat n) (S : Finset (Fin n)) :
    space (up B S) = upper (space B) S := by
  let f : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := PathCube.keep S
      map_add' := by
        intro x y
        funext i
        by_cases hi : i ∈ S <;> simp [PathCube.keep,hi]
      map_smul' := by
        intro a x
        funext i
        by_cases hi : i ∈ S <;> simp [PathCube.keep,hi] }
  have rows : (up B S).row = f ∘ B.row := by
    funext i j
    change (if i ∈ (univ : Finset (Fin n)) ∧ j ∈ S then B i j else 0) =
      if j ∈ S then B i j else 0
    simp
  have eq : upper (space B) S = (space B).map f := by
    ext x
    rw [mem_upper,Submodule.mem_map]
    exact exists_congr fun y ↦ and_congr_right fun _ ↦ eq_comm
  rw [eq,space,space,Submodule.map_span,rows,Set.range_comp]

private theorem keep_dot (S : Finset (Fin n)) (x y : Fin n → ZMod 2) :
    PathCube.keep S x ⬝ᵥ y = x ⬝ᵥ PathCube.keep S y := by
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [PathCube.keep,hi]

private theorem lowerDual (U : Space n) (S : Finset (Fin n)) :
    upper (Binary.dual (upper (Binary.dual U) S)) S = lower U S := by
  ext x
  rw [mem_upper,mem_lower]
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨?_,fun i hi ↦ ite_eq_right hi⟩
    rw [← dual_dual U]
    exact mem_dual.mpr fun z hz ↦ (keep_dot S z y).symm.trans
      (mem_dual.mp hy _ (mem_upper.mpr ⟨z,hz,rfl⟩))
  rintro ⟨hx,zero⟩
  have kept : PathCube.keep S x = x := by
    funext i
    by_cases hi : i ∈ S
    · exact ite_eq_left hi
    exact (ite_eq_right hi).trans (zero i hi).symm
  refine ⟨x,mem_dual.mpr ?_,kept.symm⟩
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_upper.mp hy
  rw [keep_dot,kept,dotProduct_comm]
  exact mem_dual.mp hz x hx

theorem shoreMatrices :
    open Module Function in
    open GroupConstrainedIP PathTest in
    ∀ {n : ℕ} (B : Mat n) S, space (up B S) = upper (space B) S ∧
      space (down B S) = lower (space B) S := by
  intro n B S
  refine ⟨spaceUp B S,?_⟩
  rw [down,spaceUp,BinaryCode.dual,spaceUp,BinaryCode.dual,lowerDual]

theorem combine_ok :
    open Module Function in
    open GroupConstrainedIP PathTest in
    ∀ {n : ℕ} (B C : Mat n), space (combine B C) = space B ⊔ space C := by
  intro n B C
  have eq : Set.range (Fin.append B.row C.row) = Set.range B.row ∪ Set.range C.row := by
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      cases j using Fin.addCases with
      | left j => exact Or.inl ⟨j,(Fin.append_left ..).symm⟩
      | right j => exact Or.inr ⟨j,(Fin.append_right ..).symm⟩
    rintro (⟨j,rfl⟩|⟨j,rfl⟩)
    · exact ⟨j.castAdd n,Fin.append_left ..⟩
    exact ⟨j.natAdd n,Fin.append_right ..⟩
  rw [combine,(sweep _).2]
  change Submodule.span (ZMod 2) (Set.range (Fin.append B.row C.row)) = _
  rw [eq,Submodule.span_union]
  rfl

theorem shoreCode :
    open Module Function in
    open GroupConstrainedIP PathTest in
    ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {B : ∀ i, Mat (n i)} {S : ∀ i, Finset (Fin (n i))},
      SP E (fun i ↦ matrix (B i)) → SP E (fun i ↦ .mask (S i)) →
      SP E (fun i ↦ matrix (up (B i) (S i))) ∧ SP E (fun i ↦ matrix (down (B i) (S i))) := by
  intro Ω E n B S mat mask
  have all : SP E (fun i ↦ .mask (univ : Finset (Fin (n i)))) :=
    mat.len.mask fun F _ _ ↦ (Run.yes F).congr fun _ ↦ by simp
  have first := (rectCode (dualCode mat.len mat) all mask).1
  exact ⟨(rectCode mat all mask).1,(rectCode (dualCode mat.len first) all mask).1⟩

theorem combineCode :
    open Module Function in
    open GroupConstrainedIP PathTest in
    ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {B : ∀ i, Mat (n i)} {C : ∀ i, Mat (n i)},
      SP E (fun i ↦ matrix (B i)) → SP E (fun i ↦ matrix (C i)) →
      SP E (fun i ↦ matrix (combine (B i) (C i))) := by
  intro Ω E n B C left right
  have both : SP E (fun i ↦ matrix (Matrix.of (Fin.append (B i).row (C i).row))) :=
    Run.concat (U := fun i ↦ Fin (n i) → ZMod 2) (encode := fun _ ↦ BinaryCode.vector)
      (x := fun i ↦ (B i).row) (y := fun i ↦ (C i).row) left right
  exact tableCode left.len both

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

/-! # Checking short equations by inclusion of projected spaces -/

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset Matrix Module GroupSFM GroupSFM.Machine BinaryCode Binary Stable
open scoped Classical

/-- Every pattern on at most k labels from the comparison occurs in the input. -/
theorem coverage :
    open GroupConstrainedIP in
    ∀ {n : ℕ} (k : ℕ) (U R : Space n), Binary.Covers k U R ↔
      ∀ S : Finset (Fin n), S.card ≤ k → upper R S ≤ upper U S := by
  intro n k U R
  constructor
  · intro ok S card x hx
    obtain ⟨r,hr,rfl⟩ := mem_upper.mp hx
    rw [← dual_dual (upper U S)]
    refine mem_dual.mpr fun y hy ↦ ?_
    let f : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun v ↦ PathCube.keep S v ⬝ᵥ y
        map_add' := by
          intro a b
          have h : PathCube.keep S (a+b) = PathCube.keep S a + PathCube.keep S b := by
            funext j
            by_cases hj : j ∈ S <;> simp [PathCube.keep,hj]
          rw [h,add_dotProduct]
        map_smul' := by
          intro c a
          have h : PathCube.keep S (c • a) = c • PathCube.keep S a := by
            funext j
            by_cases hj : j ∈ S <;> simp [PathCube.keep,hj]
          rw [h,smul_dotProduct]
          rfl }
    have sparse : SparseEquation k f := by
      refine ⟨S,card,fun v zero ↦ ?_⟩
      have hv : PathCube.keep S v = 0 := by
        funext j
        by_cases hj : j ∈ S
        · exact (ite_eq_left hj).trans (zero j hj)
        exact ite_eq_right hj
      change PathCube.keep S v ⬝ᵥ y = 0
      rw [hv,zero_dotProduct]
    have valid : U ≤ LinearMap.ker f := fun u hu ↦
      LinearMap.mem_ker.mpr (mem_dual.mp hy _ (mem_upper.mpr ⟨u,hu,rfl⟩))
    rw [dotProduct_comm]
    exact LinearMap.mem_ker.mp (ok f sparse valid hr)
  rintro agree f ⟨S,card,zero⟩ valid x hx
  obtain ⟨y,hy,eq⟩ := mem_upper.mp (agree S card (mem_upper.mpr ⟨x,hx,rfl⟩))
  have vanish : f (x-y) = 0 := by
    apply zero
    intro j hj
    exact sub_eq_zero.mpr (by simpa [PathCube.keep,hj] using congrFun eq j)
  rw [map_sub,LinearMap.mem_ker.mp (valid hy),sub_zero] at vanish
  exact LinearMap.mem_ker.mpr vanish

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {A B : ∀ i, Mat (n i)}

private theorem inclusionCode (a : SP E (fun i ↦ matrix (A i)))
    (b : SP E (fun i ↦ matrix (B i))) :
    SP E (fun i ↦ .bit (decide (space (B i) ≤ space (A i)))) := by
  have together := (basisCode a.len (combineCode a b)).1
  have first := (basisCode a.len a).1
  refine (together.le first).iff fun i ↦ ?_
  have rank_eq (M : Mat (n i)) : M.rank = finrank (ZMod 2) (space M) :=
    rank_eq_finrank_span_row M
  rw [rank_eq,rank_eq,combine_ok]
  constructor
  · intro bound
    exact le_sup_right.trans (Submodule.eq_of_le_of_finrank_le le_sup_left bound).ge
  intro sub
  rw [sup_eq_left.mpr sub]

theorem smallMaskCode (k : ℕ) {a : ∀ i, Fin ((n i+1)^k)}
    (dim : SP E (fun i ↦ .idx (n i))) (idx : SP E (fun i ↦ .idx (a i).val)) :
    SP E (fun i ↦ .mask (smallSet (Numbering.fin (n i)) k (a i))) := by
  have data := smallCode k (L := fun i ↦ Numbering.fin (n i)) (a := a) dim idx
  refine data.congr fun i ↦ ?_
  unfold Numbering.bits Numbering.table Numbering.fin Value.mask
  congr 1
  funext j
  exact congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)

theorem coverageCode :
    open GroupConstrainedIP in
    ∀ (k : ℕ) {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {A B : ∀ i, Mat (n i)},
      SP E (fun i ↦ matrix (A i)) → SP E (fun i ↦ matrix (B i)) →
      SP E (fun i ↦ .bit (decide (Binary.Covers k (space (A i)) (space (B i))))) := by
  intro k Ω E n A B a b
  let sets := fun i ↦ smallSet (Numbering.fin (n i)) k
  refine ((smallCount k a.len).all (R := fun i j ↦
    upper (space (B i)) (sets i j) ≤ upper (space (A i)) (sets i j)) ?_).iff fun i ↦ ?_
  · intro _ l j
    have mask := smallMaskCode k (a := fun i ↦ i.2) (a.len.pull l) j
    have left := (shoreCode (a.pull l) mask).1
    have right := (shoreCode (b.pull l) mask).1
    exact (inclusionCode left right).iff fun _ ↦ by
      rw [(shoreMatrices _ _).1,(shoreMatrices _ _).1]
  rw [coverage]
  constructor
  · intro all S hs
    obtain ⟨j,rfl⟩ := smallSet_covers (Numbering.fin (n i)) k S hs
    exact all j
  exact fun all j ↦ all _ (smallSet_card _ k j)

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

/-! # Selecting a small set of pins enforcing the terminal equations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset GroupSFM GroupSFM.Machine GroupConstrainedIP BinaryCode Binary Stable
open TrimodularIP.Margin
open scoped Classical

variable {n h : ℕ} {A B : Mat n}

private def candidate (B : Mat n) (k : ℕ) (j : Fin ((n+1)^k)) :=
  down B (smallSet (Numbering.fin n) k j)ᶜ

private theorem spaceCandidate (B : Mat n) (k : ℕ) (j : Fin ((n+1)^k)) :
    space (candidate B k j) = pin (space B) (smallSet (Numbering.fin n) k j) := by
  rw [candidate,(shoreMatrices _ _).2]
  ext x
  simp only [mem_lower,mem_pin,Finset.mem_compl,not_not]

private theorem candidateClose (ok : close (space A) h B) (j : Fin ((n+1)^(3*h))) :
    close (space A) (4*h) (candidate B (3*h) j) := by
  rw [close,spaceCandidate]
  refine ⟨ok.1.pin _,?_⟩
  let S := smallSet (Numbering.fin n) (3*h) j
  have card : S.card ≤ 3*h := smallSet_card _ _ _
  have left := deficit_pin_le (space A) (space B) S
  have right := deficit_mono (pin_le (space B) S) (space A)
  have bound := ok.2
  change codimSum (space A) (pin (space B) S) ≤ 4*h
  unfold codimSum at bound ⊢
  omega

private theorem candidateExists (ok : close (space A) h B) :
    ∃ j, Covers 3 (space A) (space (candidate B (3*h) j)) := by
  let F := {f : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 |
    SparseEquation 3 f ∧ space A ≤ LinearMap.ker f}
  obtain ⟨S,card,_,_,all,_⟩ := sparseRepair (space A) (space B) 3 F ok.1 (fun _ p ↦ p)
  have bound : deficit (space B) (space A) ≤ h := (Nat.le_add_left _ _).trans ok.2
  obtain ⟨j,eq⟩ := smallSet_covers (Numbering.fin n) (3*h) S
    (card.trans (Nat.mul_le_mul_left 3 bound))
  change Fin ((n+1)^(3*h)) at j
  refine ⟨j,?_⟩
  rw [spaceCandidate,eq]
  exact fun f sparse valid ↦ all f ⟨sparse,valid⟩

private theorem candidateCode (k : ℕ) {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {B : ∀ i, Mat (n i)} {j : ∀ i, Fin ((n i+1)^k)}
    (data : SP E (fun i ↦ matrix (B i))) (idx : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ matrix (candidate (B i) k (j i))) := by
  have mask := smallMaskCode k (a := j) data.len idx
  have other : SP E (fun i ↦ .mask (smallSet (Numbering.fin (n i)) k (j i))ᶜ) := by
    refine mask.len.mask fun _ l u ↦ ?_
    exact ((mask.pull l).mem u).neg.iff fun _ ↦ Finset.mem_compl.symm
  exact (shoreCode data other).2

/-- A uniform procedure preserving the equations needed for subsequent expansions. -/
theorem enforce :
    ∀ (h : ℕ) {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {A B : ∀ i, Mat (n i)},
      BitData src (fun i ↦ SignTable.source (A i)) → BitData src (fun i ↦ matrix (B i)) →
      (∀ i, close (space (A i)) h (B i)) →
      BitRun src (fun i y ↦ ∃ C : Mat (n i), close (space (A i)) (4*h) C ∧
        Binary.Covers 3 (space (A i)) (space C) ∧ y = matrix C) := by
  intro h Ω src n A B input mat ok
  have arg := bitData_iff.mp input
  have data := bitData_iff.mp mat
  let R := fun i j ↦ Covers 3 (space (A i)) (space (candidate (B i) (3*h) j))
  have existsGood (i) : ∃ j, R i j := candidateExists (ok i)
  let choice := fun i ↦ Machine.pick (existsGood i)
  have result : Binary src (fun i ↦ matrix (candidate (B i) (3*h) (choice i))) := by
    refine Binary.map arg.fst (arg.snd.snd.pair data) fun E input ↦ ?_
    have count := smallCount (3*h) input.snd.len
    refine candidateCode (3*h) (j := choice) input.snd ?_
    refine count.selectIndex (R := R) existsGood fun D l j ↦ ?_
    have c := candidateCode (3*h) (E := D) (n := fun i ↦ n i.1) (B := fun i ↦ B i.1)
      (j := fun i ↦ i.2) (input.snd.pull l) j
    exact (coverageCode 3 (input.fst.pull l) c).iff fun _ ↦ Iff.rfl
  exact result.result fun i ↦ ⟨_,candidateClose (ok i) (choice i),
    Machine.pick_spec (existsGood i),rfl⟩

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Computing coordinates on the upper shore modulo the supported section -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset Matrix Module BinaryCode GroupSFM GroupSFM.Machine
open scoped Classical

variable {n : ℕ}

private def residues (A : Mat n) (S : Finset (Fin n)) :=
  up A S * (checks (down A S))ᵀ

private def coordinates (A : Mat n) (S : Finset (Fin n)) :=
  ((checks (down A S)).submatrix (BinaryCode.order (residues A S)) id)ᵀ

private theorem residue_space (A : Mat n) (S : Finset (Fin n)) :
    space (residues A S) =
      (upper (space A) S).map (checks (down A S)).mulVecLin := by
  rw [← (shoreMatrices A S).1]
  ext y
  rw [residues,mem_space_iff,Submodule.mem_map]
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨_,(mem_space_iff _ _).mpr ⟨c,rfl⟩,by
      rw [mulVecLin_apply,← vecMul_transpose,vecMul_vecMul]⟩
  rintro ⟨x,hx,rfl⟩
  obtain ⟨c,rfl⟩ := (mem_space_iff _ _).mp hx
  exact ⟨c,by rw [mulVecLin_apply,← vecMul_transpose,vecMul_vecMul]⟩

private theorem residue_kernel (A : Mat n) (S : Finset (Fin n)) :
    LinearMap.ker (checks (down A S)).mulVecLin = lower (space A) S := by
  ext x
  rw [LinearMap.mem_ker,mulVecLin_apply,← mem_dual_space,BinaryCode.dual,
    Binary.dual_dual,(shoreMatrices A S).2]

private theorem residue_count (A : Mat n) (S : Finset (Fin n)) :
    (keys (residues A S)).card = order (space A) S := by
  have le := (shores (space A) S).2.2.2.1
  have eq := Binary.finrank_map_add_finrank_inf_ker (upper (space A) S)
    (checks (down A S)).mulVecLin
  rw [residue_kernel,inf_eq_right.mpr le] at eq
  rw [(basisResult _).2.2.2,← rank_space,residue_space,← (shores (space A) S).2.2.2.2.1,
    Binary.codimSum_of_le le,← eq,Nat.add_sub_cancel]

private theorem coordinate_value (A : Mat n) (S : Finset (Fin n)) (x : Fin n → ZMod 2) :
    x ᵥ* coordinates A S = ((checks (down A S)).mulVecLin x) ∘ BinaryCode.order (residues A S) := by
  rw [coordinates,vecMul_transpose]
  rfl

private theorem coordinate_kernel (A : Mat n) (S : Finset (Fin n))
    (x : Fin n → ZMod 2) (hx : x ∈ upper (space A) S) :
    x ᵥ* coordinates A S = 0 ↔ x ∈ lower (space A) S := by
  rw [coordinate_value,← residue_kernel,LinearMap.mem_ker]
  constructor
  · intro eq
    have mem : (checks (down A S)).mulVecLin x ∈ space (residues A S) := by
      rw [residue_space]
      exact ⟨x,hx,rfl⟩
    exact congrArg Subtype.val ((SignTable.order_bijective (residues A S)).1
      (a₁ := ⟨_,mem⟩) (a₂ := 0) eq)
  intro eq
  rw [eq]
  rfl

private theorem coordinate_image (A : Mat n) (S : Finset (Fin n))
    (y : Fin (keys (residues A S)).card → ZMod 2) :
    ∃ x ∈ upper (space A) S, x ᵥ* coordinates A S = y := by
  obtain ⟨⟨z,hz⟩,eq⟩ := (SignTable.order_bijective (residues A S)).2 y
  change z ∘ BinaryCode.order (residues A S) = y at eq
  rw [residue_space] at hz
  obtain ⟨x,hx,rfl⟩ := hz
  exact ⟨x,hx,(coordinate_value A S x).trans eq⟩

private def arity (t : ℕ) := if t = 2 then 3 else t

private def expand (t : ℕ) : Box t (arity t) :=
  Matrix.of fun i j ↦ if i.val = j.val ∨ j.val = 2 then 1 else 0

private theorem expand_one (x : Fin 1 → ZMod 2) : x ᵥ* expand 1 = x := by
  funext j
  fin_cases j
  simp [vecMul,dotProduct,expand]
  rfl

private theorem expand_two (x : Fin 2 → ZMod 2) :
    x ᵥ* expand 2 = ![x 0,x 1,x 0 + x 1] := by
  funext j
  fin_cases j <;> simp [vecMul,dotProduct,Fin.sum_univ_two,expand] <;> rfl

private theorem expand_kernel {t : ℕ} (few : t ≤ 2) (x : Fin t → ZMod 2) :
    x ᵥ* expand t = 0 ↔ x = 0 := by
  refine ⟨fun eq ↦ ?_,by rintro rfl; rw [zero_vecMul]⟩
  interval_cases t
  · exact Subsingleton.elim _ _
  · exact (expand_one x).symm.trans eq
  rw [expand_two] at eq
  funext j
  fin_cases j
  · exact congrFun eq (0 : Fin 3)
  exact congrFun eq (1 : Fin 3)

private theorem expand_image {t : ℕ} (few : t ≤ 2) (y : Fin (arity t) → ZMod 2) :
    (∃ x, x ᵥ* expand t = y) ↔ parity y := by
  interval_cases t
  · exact iff_of_true ⟨0,funext fun j ↦ Fin.elim0 j⟩ (fun h ↦ absurd h (by decide))
  · exact iff_of_true ⟨y,expand_one y⟩ (fun h ↦ absurd h (by decide))
  change (∃ x, x ᵥ* (expand 2 : Box 2 3) = y) ↔ @parity 3 y
  constructor
  · rintro ⟨x,rfl⟩
    rw [expand_two]
    exact fun _ ↦ rfl
  intro h
  refine ⟨![y (0 : Fin 3),y (1 : Fin 3)],?_⟩
  rw [expand_two]
  funext j
  fin_cases j
  · rfl
  · rfl
  exact (h rfl).symm

private theorem ports_ok (A : Mat n) (S : Finset (Fin n)) (small : order (space A) S ≤ 2) :
    Ports (space A) S (coordinates A S * expand (keys (residues A S)).card) := by
  have few := (residue_count A S).trans_le small
  refine ⟨?_,?_,?_⟩
  · rw [residue_count]
    generalize order (space A) S = t at small ⊢
    interval_cases t <;> rfl
  · intro x hx
    rw [← vecMul_vecMul,expand_kernel few,coordinate_kernel A S x hx]
  · intro y
    rw [← expand_image few]
    constructor
    · rintro ⟨x,_,rfl⟩
      exact ⟨x ᵥ* coordinates A S,vecMul_vecMul ..⟩
    rintro ⟨z,rfl⟩
    obtain ⟨x,hx,eq⟩ := coordinate_image A S z
    exact ⟨x,hx,by rw [← vecMul_vecMul,eq]⟩

private theorem expand_code {Ω : Type} {E : Env Ω} {t : Ω → ℕ}
    (ht : SP E (fun i ↦ .idx (t i))) :
    SP E (fun i ↦ .idx (arity (t i))) ∧ SP E (fun i ↦ matrix (expand (t i))) := by
  have size : SP E (fun i ↦ .idx (arity (t i))) := by
    refine ((ht.eq (Run.const E 2)).ite (Run.const E 3) ht).congr fun i ↦ ?_
    unfold arity
    split <;> rfl
  refine ⟨size,?_⟩
  refine ht.vec fun _ l j ↦ (size.pull l).vec fun F q u ↦ ?_
  refine (((j.pull q).eq u).disj (u.eq (Run.const F 2))).iff fun i ↦ ?_
  simp [expand]
  tauto

theorem portCode :
    open Function in
    open GroupConstrainedIP PathTest Binary in
    ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {A : ∀ i, Mat (n i)}
      {S : ∀ i, Finset (Fin (n i))},
      SP E (fun i ↦ SignTable.source (A i)) → SP E (fun i ↦ .mask (S i)) →
      (∀ i, order (space (A i)) (S i) ≤ 2) →
      ∃ (p : Ω → ℕ) (F : ∀ i, Box (n i) (p i)),
        (∀ i, Ports (space (A i)) (S i) (F i)) ∧
        SP E (fun i ↦ .idx (p i)) ∧ SP E (fun i ↦ matrix (F i)) := by
  intro Ω E n A S data mask low
  let t := fun i ↦ (keys (residues (A i) (S i))).card
  refine ⟨fun i ↦ arity (t i),fun i ↦ coordinates (A i) (S i) * expand (t i),
    fun i ↦ ports_ok _ _ (low i),?_⟩
  have size := data.snd.fst
  obtain ⟨upData,downData⟩ := shoreCode (B:=A) (S:=S) data.snd.snd mask
  have checked := dualCode size downData
  have res : SP E (fun i ↦ matrix (residues (A i) (S i))) :=
    product upData (transposeCode checked size) size
  have ids := (basisCode (A := fun i ↦ residues (A i) (S i)) size res).2.1
  have code : SP E (fun i ↦ matrix ((checks (down (A i) (S i))).submatrix
         (BinaryCode.order (residues (A i) (S i))) id)) := by
    refine ids.len.vec fun _ l j ↦ ?_
    have tag := (ids.pull l).get (i := fun i ↦ i.2) j
    exact (checked.pull l).get (i := fun i ↦ BinaryCode.order (residues (A i.1) (S i.1)) i.2) tag
  obtain ⟨p,transform⟩ := expand_code (t:=t) ids.len
  exact ⟨p,product (transposeCode code size) transform p⟩

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Three ways to finish the search after removing one region -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

variable {n r p b k : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V W : Space n} {B C : Mat n} {S T : Finset (Fin n)}
variable {h : ℕ} {Y : Finset (Fin n)}

private theorem allowance (b h : ℕ) :
    4*h + 100*width (b+1) ≤ terminal (b+1) h :=
  (le_max_right ..).trans (le_max_right ..)

theorem tinyRegion (hr : ready (space B) b Y) (hs : Y.card ≤ 6*width (b+1)) :
    close (space B) (terminal (b+1) h) (down B Yᶜ) := by
  rw [close,(shoreMatrices _ _).2,codimSum_comm,
    codimSum_of_le (shores (space B) Yᶜ).2.2.1]
  refine ⟨hr.2.2,?_⟩
  have rank : finrank (ZMod 2) (lower (space B) Yᶜ) + finrank (ZMod 2)
      (project (space B) (↑Y)) = finrank (ZMod 2) (space B) := by
    unfold lower
    rw [coe_compl]
    have key := Block.Replacement.pad_rank (↑Y : Set (Fin n))ᶜ
      (sectionSpace (space B) (↑Y : Set (Fin n))ᶜ)
    unfold Block.Replacement.pad at key
    rw [key]
    have rel := finrank_sectionSpace_add_finrank_project (space B) ((↑Y : Set (Fin n))ᶜ)
    have eq := congrArg (fun D : Set (Fin n) ↦ finrank (ZMod 2) (project (space B) D))
      (compl_compl (↑Y : Set (Fin n)))
    exact (congrArg (_ + ·) eq.symm).trans rel
  have bound : finrank (ZMod 2) (project (space B) (↑Y)) ≤ Y.card := by
    simpa using (project (space B) (↑Y)).finrank_le
  have := allowance b h
  omega

theorem clearPiece (hc : clear (space B) S) :
    piece (space B) S 0 (space (down B S)) := by
  rw [(shoreMatrices _ _).2]
  exact ⟨hc.2,(shores _ _).2.1,le_of_eq (codimSum_self _)⟩

theorem decreaseRegion (hs : narrow U (width (b+1)) Y S)
    (hc : clear U (Y \ S)ᶜ) :
    ready U b (Y \ S) ∧ (Y \ S).card < Y.card := by
  refine ⟨⟨hs.2.2.2,hc⟩,?_⟩
  rw [card_sdiff_of_subset hs.1]
  have := card_le_card hs.1
  have := hs.2.1.card_pos
  omega

theorem threeParts {D : Mat n} (hr : ready (space B) b Y)
    (hs : narrow (space B) (width (b+1)) Y S)
    (good : piece (space B) S (h + order (space B) S) (space D))
    (hc : clear (space B) (Y \ S)) :
    close (space B) (terminal (b+1) h) (combine (combine D (down B (Y \ S))) (down B Yᶜ)) := by
  rw [close,combine_ok,combine_ok]
  obtain ⟨reg,cost⟩ := split_ok hs.1 good (clearPiece hc) (clearPiece hr.2)
  refine ⟨reg,cost.trans ?_⟩
  have := allowance b h
  have := hr.1
  have := hs.2.2.1
  omega

theorem twoParts (hs : order U S ≤ 6*width (b+1))
    (a : piece U S (h + order U S) (space B))
    (c : piece U Sᶜ (h + order U Sᶜ) (space C)) :
    close U (terminal (b+1) h) (combine B C) := by
  rw [close,combine_ok]
  obtain ⟨reg,cost⟩ := bothSides a c
  refine ⟨reg,cost.trans ?_⟩
  have eq : order U Sᶜ = order U S := by rw [order,coe_compl,cutOrder_compl]; rfl
  have := allowance b h
  omega

theorem failedShore (hc : ¬ clear U Sᶜ) (hs : ¬ cheap U b S) : stuck U b := by
  intro W reg cost
  have neq : ¬ same U W Sᶜ := by
    rintro ⟨a,c⟩
    apply hc
    rw [clear,a,c]
    exact (shores W Sᶜ).2.2.2.2.2 reg
  exact (hs (decrease U W S reg cost neq S le_rfl)).elim

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Listing closures of small sets under bounded-rank predictions -/

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open GroupSFM GroupSFM.Machine Stable Graphic.Grid BinaryCode
open scoped Classical

private theorem smallMask (h : ℕ) {Ω : Type} {D : Env Ω} {n : Ω → ℕ}
    {a : ∀ i, Fin ((n i + 1)^h)} (size : SP D (fun i ↦ .idx (n i)))
    (idx : SP D (fun i ↦ .idx (a i).val)) :
    SP D (fun i ↦ .mask (smallSet (Numbering.fin (n i)) h (a i))) := by
  have code := smallCode h (L := fun i ↦ Numbering.fin (n i)) (a := a) size idx
  refine code.congr fun i ↦ ?_
  apply congrArg (Value.vec (n i))
  funext j
  exact congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)

private theorem prediction_rank {n m : ℕ} (B : Mat n) (a c : Fin m → Fin n) (F : Mat m) :
    (predict B a c F).rank ≤ m := by
  unfold predict
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans
    (F.rank_le_card_width.trans (Fintype.card_fin _).le))

theorem closedList_of (pred : (
    open Finset Matrix Module Function in
    open GroupConstrainedIP PathTest Binary in
    ∀ {n m : ℕ} (B : Mat n) (S T : Finset (Fin n)), S.Nonempty → T.Nonempty →
      (rect B S T).rank ≤ m →
        ∃ (a c : Fin m → Fin n) (F : Mat m),
          (∀ i, a i ∈ S) ∧ (∀ i, c i ∈ T) ∧
          ∀ i ∈ S, ∀ j ∈ T, B i j = predict B a c F i j)) (propagate : (
    open Finset Matrix Module Function in
    open GroupConstrainedIP PathTest Binary in
    ∀ {n : ℕ} (B C : Mat n) (X : Finset (Fin n)),
      X ⊆ flood B C X ∧
      (rect B (flood B C X) (flood B C X)ᶜ).rank ≤ C.rank ∧
      ∀ S : Finset (Fin n), X ⊆ S →
        (∀ i ∈ S, ∀ j ∈ Sᶜ, B i j = C i j) → flood B C X ⊆ S)) (pc : (
    open Finset Matrix Module Function in
    open GroupConstrainedIP PathTest Binary in
    ∀ {m : ℕ} {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {B : ∀ i, Mat (n i)}
      {a c : ∀ i, Fin m → Fin (n i)} {F : Ω → Mat m},
      SP E (fun i ↦ matrix (B i)) → (∀ j, SP E (fun i ↦ .idx (a i j).val)) →
      (∀ j, SP E (fun i ↦ .idx (c i j).val)) →
      SP E (fun i ↦ .idx ((Fintype.equivFin (Mat m)) (F i)).val) →
      SP E (fun i ↦ matrix (predict (B i) (a i) (c i) (F i)))))
    (fc : (
    open Finset Matrix Module Function in
    open GroupConstrainedIP PathTest Binary in
    ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {B : ∀ i, Mat (n i)} {C : ∀ i, Mat (n i)} {X : ∀ i, Finset (Fin (n i))},
      SP E (fun i ↦ matrix (B i)) → SP E (fun i ↦ matrix (C i)) → SP E (fun i ↦ .mask (X i)) →
      SP E (fun i ↦ .mask (flood (B i) (C i) (X i))))) :
    open Finset Matrix Module Function in
    open GroupConstrainedIP PathTest Binary in
    ∀ (m h : ℕ) {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {B : ∀ i, Mat (n i)} {U : ∀ i, Space (n i)},
      SP E (fun i ↦ matrix (B i)) → (∀ i, Shown (U i) (B i)) →
      ∃ (d : Ω → ℕ) (L : ∀ i, Fin (d i) → Finset (Fin (n i))),
        (∀ i, lists (U i) m h (L i)) ∧ SP E (fun i ↦ .vec (d i) fun j ↦ .mask (L i j)) := by
  intro m h Ω E n B U data shown
  obtain ⟨e,read⟩ := PathSlots.roster (Fin m)
  let M := Fintype.card (Fin m)
  let cnt := fun i ↦ (n i ^ M * n i ^ M) * (Fintype.card (Mat m) * (n i + 1)^h)
  let a := fun i (j : Fin (cnt i)) ↦ e (n i) (row (row j))
  let c := fun i (j : Fin (cnt i)) ↦ e (n i) (col (row j))
  let F := fun i (j : Fin (cnt i)) ↦ (Fintype.equivFin (Mat m)).symm (row (col j))
  let X := fun i (j : Fin (cnt i)) ↦ smallSet (Numbering.fin (n i)) h (col (col j))
  let C := fun i j ↦ predict (B i) (a i j) (c i j) (F i j)
  let L := fun i j ↦ flood (B i) (C i j) (X i j)
  refine ⟨cnt,L,fun i ↦ ⟨?_,?_⟩,?_⟩
  · intro j
    rw [← shown i]
    exact (propagate (B i) (C i j) (X i j)).2.1.trans (prediction_rank _ _ _ _)
  · intro S nonempty bound Y sub live small
    rw [← shown i] at bound
    obtain ⟨u,v,H,_,_,ok⟩ := pred (B i) S Sᶜ (live.mono sub) nonempty bound
    obtain ⟨t,eq⟩ := smallSet_covers (Numbering.fin (n i)) h Y small
    change Fin ((n i + 1)^h) at t
    let left := pack ((e (n i)).symm u) ((e (n i)).symm v)
    let right := pack ((Fintype.equivFin (Mat m)) H) t
    have same : L i (pack left right) = flood (B i) (predict (B i) u v H) Y := by
      dsimp only [L,C,X,F,a,c]
      erw [row_pack left right,col_pack left right]
      unfold left right
      erw [row_pack,col_pack,row_pack,col_pack,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
        Equiv.symm_apply_apply,eq]
    refine ⟨pack left right,?_⟩
    rw [same]
    have laws := propagate (B i) (predict (B i) u v H) Y
    exact ⟨laws.1,laws.2.2 S sub ok⟩
  have size : SP E (fun i ↦ .idx (n i)) := data.len
  have digits := PathSlots.power M size
  have matrices := Run.const E (Fintype.card (Mat m))
  have sets := smallCount h size
  have left := digits.mul digits
  have right := matrices.mul sets
  have total : SP E (fun i ↦ .idx (cnt i)) := left.mul right
  refine total.vec fun D l j ↦ ?_
  have x := (left.pull l).gridRow (right.pull l) j
  have y := (right.pull l).unpackVertex (left.pull l) j
  have first := (digits.pull l).gridRow (digits.pull l) x
  have second := (digits.pull l).unpackVertex (digits.pull l) x
  have mat : SP D (fun i ↦ .idx ((Fintype.equivFin (Mat m)) (F i.1 i.2)).val) := by
    refine ((matrices.pull l).gridRow (sets.pull l) y).congr fun i ↦ ?_
    simp only [F,Equiv.apply_symm_apply]
    rfl
  have seed := (sets.pull l).unpackVertex (matrices.pull l) y
  have guess := pc (Ω := Steps cnt) (B := fun i ↦ B i.1)
    (a := fun i ↦ a i.1 i.2) (c := fun i ↦ c i.1 i.2) (F := fun i ↦ F i.1 i.2)
    (data.pull l) (read (j := fun i : Steps cnt ↦ row (row i.2)) (size.pull l) first)
    (read (j := fun i : Steps cnt ↦ col (row i.2)) (size.pull l) second) mat
  exact fc (data.pull l) guess
    (smallMask h (a := fun i : Steps cnt ↦ col (col i.2)) (size.pull l) seed)

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

/-! # Searching small separations with prescribed inside labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

theorem closedList :
    ∀ (m h : ℕ) {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {B : ∀ i, Mat (n i)} {U : ∀ i, Space (n i)},
      SP E (fun i ↦ matrix (B i)) → (∀ i, Shown (U i) (B i)) →
      ∃ (d : Ω → ℕ) (L : ∀ i, Fin (d i) → Finset (Fin (n i))),
        (∀ i, lists (U i) m h (L i)) ∧ SP E (fun i ↦ .vec (d i) fun j ↦ .mask (L i j)) := closedList_of predict_ok flood_ok predictCode floodCode

theorem cutList :
    ∀ (m h : ℕ) {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
      {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)},
      SP E (fun i ↦ SignTable.source (A i)) →
      ∃ (d : Ω → ℕ) (L : ∀ i, Fin (d i) → Finset (Fin (n i))),
        (∀ i, lists (space (A i)) m h (L i)) ∧ SP E (fun i ↦ .vec (d i) fun j ↦ .mask (L i j)) := by
  intro m h Ω E r n A arg
  exact closedList m h (B := fun i ↦ boundary (A i)) (boundaryCode arg)
    (fun i ↦ (display (A i)).1)

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Finding a least small cut from the three lists of bounded-order closures -/

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset GroupSFM GroupSFM.Machine GroupConstrainedIP BinaryCode
open TrimodularIP.Margin
open scoped Classical

private def largeSides {n : ℕ} (k : ℕ) (S : Finset (Fin n)) :=
  2^k ≤ S.card ∧ 2^k ≤ Sᶜ.card

private theorem hit {n d k : ℕ} {U : Space n} {L : Fin d → Finset (Fin n)}
    (list : lists U k (2^k) L) (S : Finset (Fin n)) (ok : small U S)
    (eq : order U S = k) : ∃ j, largeSides k (L j) := by
  obtain ⟨_,left,right⟩ := ok
  rw [eq] at left right
  obtain ⟨X,sub,size⟩ := exists_subset_card_eq left
  have pos : 0 < 2^k := by positivity
  obtain ⟨j,inside,inc⟩ := list.2 S (card_pos.mp (pos.trans_le right)) eq.le X sub
    (card_pos.mp (pos.trans_eq size.symm)) size.le
  exact ⟨j,size.symm.trans_le (card_le_card inside),
    right.trans (card_le_card (compl_le_compl inc))⟩

private theorem small_of_largeSides {n d k : ℕ} {U : Space n} {L : Fin d → Finset (Fin n)}
    (list : lists U k (2^k) L) (few : k ≤ 2) {j : Fin d} (ok : largeSides k (L j)) :
    small U (L j) := by
  have bound := list.1 j
  have short : 2 ^ order U (L j) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) bound
  exact ⟨bound.trans few,short.trans ok.1,short.trans ok.2⟩

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {A : ∀ i, Mat (n i)}

private theorem largeCode (k : ℕ) {S : ∀ i, Finset (Fin (n i))}
    (data : SP E (fun i ↦ .mask (S i))) :
    SP E (fun i ↦ .bit (decide (largeSides k (S i)))) := by
  have rest : SP E (fun i ↦ .mask (S i)ᶜ) := by
    refine data.len.mask fun _ l j ↦ ?_
    exact ((data.pull l).mem j).neg.iff fun _ ↦ mem_compl.symm
  have num := Run.const E (2^k)
  exact ((num.le data.card).conj (num.le rest.card)).iff fun _ ↦ Iff.rfl

private theorem tryAt (k : ℕ) (few : k ≤ 2)
    (arg : SP E (fun i ↦ SignTable.source (A i))) :
    ∃ (C : Ω → Prop) (v : Ω → Value),
      SP E (fun i ↦ .bit (decide (C i))) ∧ SP E v ∧
      (∀ i, C i → ∃ S, small (space (A i)) S ∧ order (space (A i)) S ≤ k ∧
        v i = withResult (.mask S)) ∧
      ∀ i, ∀ S, small (space (A i)) S → order (space (A i)) S = k → C i := by
  obtain ⟨d,L,list,data⟩ := cutList k (2^k) (A := A) arg
  let R := fun i j ↦ largeSides k (L i j)
  let C := fun i ↦ ∃ j, R i j
  let v := fun i ↦ if h : C i then withResult (.mask (L i (Machine.pick h))) else noResult
  have check : SP E (fun i ↦ .bit (decide (C i))) := by
    refine (data.len.any (R := R) ?_).iff fun _ ↦ Iff.rfl
    intro _ l j
    exact largeCode k ((data.pull l).get (i := fun i ↦ i.2) j)
  refine ⟨C,v,check.congr (fun _ ↦ congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)),
    ?_,?_,fun i ↦ hit (list i)⟩
  · refine check.branchOn ?_ ?_
    · intro F l
      have masks := data.pull l
      have idx := masks.len.selectIndex
        (R := fun (i : {i // C i}) j ↦ R i.val j) (fun i ↦ i.property)
        (fun _ t j ↦ largeCode k ((masks.pull t).get (i := fun i ↦ i.2) j))
      have selected := masks.get (i := fun i ↦ Machine.pick i.property) idx
      refine ((Run.yes F).both selected).congr fun i ↦ ?_
      rw [show v i.val = _ from dite_eq_left i.property]
      rfl
    intro F _
    exact ((Run.no F).both (Run.no F)).congr fun i ↦ by
      simp only [v,dite_eq_right i.property]; rfl
  intro i h
  exact ⟨L i (Machine.pick h),small_of_largeSides (list i) few (pick_spec h),
    (list i).1 _,dite_eq_left h⟩

theorem minCut :
    open Binary in
    ∀ {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {A : ∀ i, Mat (n i)},
      BitData src (fun i ↦ SignTable.source (A i)) →
      BitRun src (fun i y ↦
        ((¬ ∃ S, small (space (A i)) S) ∧ y = noResult) ∨
        ∃ S, least (space (A i)) S ∧ y = withResult (.mask S)) := by
  intro Ω src n A input
  have arg := bitData_iff.mp input
  apply Procedure.iff_binary.mpr
  refine Gain.Reading.Core.chooseAct (P := fun i y ↦
    ((¬ ∃ S, small (space (A i)) S) ∧ y = noResult) ∨
      ∃ S, least (space (A i)) S ∧ y = withResult (.mask S))
    arg.fst arg fun E data ↦ ?_
  obtain ⟨C₀,y₀,b₀,c₀,ok₀,hit₀⟩ := tryAt 0 (by decide) (A := A) data
  obtain ⟨C₁,y₁,b₁,c₁,ok₁,hit₁⟩ := tryAt 1 (by decide) (A := A) data
  obtain ⟨C₂,y₂,b₂,c₂,ok₂,hit₂⟩ := tryAt 2 (by decide) (A := A) data
  have no : SP E (fun _ ↦ noResult) := (Run.no E).both (Run.no E)
  refine ⟨_,b₀.ite c₀ (b₁.ite c₁ (b₂.ite c₂ no)),fun i ↦ ?_⟩
  by_cases h₀ : C₀ i
  · obtain ⟨S,ok,le,eq⟩ := ok₀ i h₀
    exact .inr ⟨S,⟨ok,fun _ _ ↦ le.trans (Nat.zero_le _)⟩,by simp [h₀,eq]⟩
  have nz (T) (ht : small (space (A i)) T) := mt (hit₀ i T ht) h₀
  by_cases h₁ : C₁ i
  · obtain ⟨S,ok,le,eq⟩ := ok₁ i h₁
    exact .inr ⟨S,⟨ok,fun T ht ↦ le.trans (Nat.one_le_iff_ne_zero.mpr (nz T ht))⟩,
      by simp [h₀,h₁,eq]⟩
  have two (T) (ht : small (space (A i)) T) : order (space (A i)) T = 2 := by
    have := nz T ht
    have := mt (hit₁ i T ht) h₁
    have := ht.1
    omega
  by_cases h₂ : C₂ i
  · obtain ⟨S,ok,le,eq⟩ := ok₂ i h₂
    exact .inr ⟨S,⟨ok,fun T ht ↦ le.trans_eq (two T ht).symm⟩,by simp [h₀,h₁,h₂,eq]⟩
  exact .inl ⟨fun ⟨T,ht⟩ ↦ h₂ (hit₂ i T ht (two T ht)),by simp [h₀,h₁,h₂]⟩

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

/-! # Regularity of boundary-marked projections

Clear private slots on the opposite shore. All marked readings then
have coordinate representatives, except for identically zero readings.
-/

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Binary Block Wing Module
open scoped Classical

variable {n p : ℕ} {W : Space n} {S : Finset (Fin n)}

theorem least_three (h : least W S) (ho : order W S = 2) : ThreeConnected W := by
  have size := h.1.2.1
  rw [ho] at size
  constructor
  · exact size.trans (Finset.card_le_univ S)
  intro D
  by_contra! low
  have bad : small W D.toFinset := by
    rw [small,order,Set.coe_toFinset,← Set.toFinset_compl,Set.toFinset_card,Set.toFinset_card,
      ← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
    rcases (show cutOrder W D = 0 ∨ cutOrder W D = 1 by omega) with eq | eq <;>
      rw [eq] <;> omega
  have high := h.2 _ bad
  rw [ho,order,Set.coe_toFinset] at high
  omega

private theorem exposeSmall (D : Set (Fin n)) (small : cutOrder W D ≤ 1) :
    ∃ J, J ⊆ D ∧ Private W D J ∧ Shows (center W J) D D := by
  obtain ⟨P⟩ := chart_exists W D
  refine ⟨P.slots,P.inside,P.basis,?_⟩
  rintro g reads ⟨x,hx,ne⟩
  obtain ⟨K,le,eq⟩ := reads.sparse
  have bound := le.trans (P.rank.trans_le small)
  have pos : 0 < K.card := by
    apply Finset.card_pos.mpr
    by_contra! empty
    exact ne (by simp [eq x hx,empty])
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show K.card = 1 by omega)
  exact ⟨i,i.property,fun y hy ↦ by simpa using (eq y hy).symm⟩

private theorem expose (D : Set (Fin n)) (low : cutOrder W D ≤ 2)
    (good : cutOrder W D = 2 → ThreeConnected W ∧ 4 ≤ Nat.card D) :
    ∃ J, J ⊆ D ∧ Private W D J ∧ Shows (center W J) D D := by
  by_cases two : cutOrder W D = 2
  · obtain ⟨hc,size⟩ := good two
    have gap := (simple_connected hc).rank_gap (X := D) (by rw [two]; exact size)
    have := cutOrder_add_finrank_sectionSpace W D
    exact exposure W D hc ⟨by omega,two,by omega⟩ size
  exact exposeSmall D (by omega)

theorem augment :
    ∀ {n p : ℕ} (W : Space n) (S : Finset (Fin n))
      (f : Fin p → ((Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2)),
      Regular W → order W S ≤ 2 →
      (order W S = 2 → ThreeConnected W ∧ 4 ≤ Sᶜ.card) →
      (∀ x ∈ W, (∀ i, f i x = 0) ↔
        restrictCoords (ZMod 2) (↑S : Set (Fin n)) x ∈ sectionSpace W (↑S : Set (Fin n))) →
      Regular (W.map (marking S f)) := by
  intro n p W S f reg low good kernel
  let D := (↑S : Set (Fin n))ᶜ
  have ord : cutOrder W D = order W S := cutOrder_compl W _
  have size : Nat.card D = Sᶜ.card := by
    rw [Nat.card_eq_fintype_card,← Set.toFinset_card]
    simp [D]
  obtain ⟨J,inside,priv,shown⟩ := expose D (ord.trans_le low) (fun h ↦ by
    rw [size]
    exact good (ord.symm.trans h))
  have same : W.map (marking S f) = (center W J).map (marking S f) := by
    refine le_antisymm ?_ (Submodule.map_mono inf_le_left)
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,supp,matchJ⟩ := (priv x).exists
    have off (i) (hi : i ∈ S) : z i = 0 := by_contra fun ne ↦ supp ne hi
    have zero : restrictCoords (ZMod 2) (↑S : Set (Fin n)) z = 0 :=
      funext fun i ↦ off i i.property
    have vanish := (kernel z hz).mpr (by rw [zero]; exact Submodule.zero_mem _)
    refine ⟨x - z,mem_center_iff.mpr ⟨W.sub_mem hx hz,
      fun i hi ↦ sub_eq_zero.mpr (matchJ i ⟨inside hi,hi⟩).symm⟩,?_⟩
    rw [map_sub]
    apply sub_eq_self.mpr
    funext i
    cases i with
    | inl i => exact off i i.property
    | inr j => exact vanish j
  have cleared : Regular (center W J) := regularDistance_eq_zero_iff.mp
    (Nat.eq_zero_of_le_zero ((center_distance _ J).trans_eq reg.zero))
  rw [same]
  apply Device.copyBits _ _ cleared
  rintro (i | j)
  · exact .inr ⟨i.val,fun _ _ ↦ rfl⟩
  have reads : Reads (center W J) D (f j) := by
    intro x hx zero
    exact (kernel x hx.1).mpr (mem_sectionSpace.mpr
      ⟨x,hx.1,funext fun i ↦ zero i i.property,rfl⟩) j
  by_cases live : ∃ x ∈ center W J, f j x ≠ 0
  · obtain ⟨i,_,eq⟩ := shown _ reads live
    exact .inr ⟨i,fun x hx ↦ (eq x hx).symm⟩
  push Not at live
  exact .inl live

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

/-! # Exact regular recovery and extraction of totally unimodular witnesses -/

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates BinaryCode Binary
open TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

private theorem exactProcedure {Ω : Type} {src : Ω → Value} {r n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
    (arg : Binary src (fun i ↦ SignTable.source (A i))) :
    Procedure src (fun i ↦ output (space (A i)) 0 0) := by
  have test := SignTable.answerCode (A := A) arg
  have data := Binary.map arg.fst arg.snd fun _ h ↦ tableCode (A := A) h.fst h.snd
  refine Procedure.branch (C := fun i ↦ Regular (space (A i))) test.fst ?_ ?_
  · have yes : Binary src (fun _ ↦ .bit true) := Act.bool arg.snd.fst true
    refine ((yes.pair data).pull Subtype.val).result fun i ↦ .inr ⟨table (A i.val),?_,rfl⟩
    rw [close,(sweep _).2,codimSum_self]
    exact ⟨i.property,le_rfl⟩
  have no : Binary src (fun _ ↦ .bit false) := Act.bool arg.snd.fst false
  refine ((no.pair no).pull Subtype.val).result fun i ↦ .inl ⟨fun h ↦ i.property ?_,rfl⟩
  exact regularDistance_eq_zero_iff.mp
    (Nat.eq_zero_of_le_zero ((regularDistance_le_regularCost _).trans h))

theorem exact_ok :
    open Finset Matrix Module Function in
    open PathTest in
    At 0 0 := by
  have arg : Binary SignTable.Request.data SignTable.Request.data := Act.arg _ rfl
  obtain ⟨_,code,ok⟩ := Procedure.iff_binary.mp
    (exactProcedure (A := SignTable.Request.A) arg)
  obtain ⟨q,d,e,run⟩ := SignTable.finish code
  refine ⟨q,d,e,fun {r n} A ↦ ?_⟩
  obtain ⟨time,v,h,s,steps,bits,rfl⟩ := run ⟨r,n,A⟩
  exact ⟨time,_,h,s,steps,bits,ok ⟨r,n,A⟩⟩

private theorem readMatrix {b k n : ℕ} {U : Space n} {y : Value}
    (near : regularDistance U ≤ b) (ans : output U (2*b) k y) :
    ∃ B, close U k B ∧ y = withResult (matrix B) := by
  exact ans.resolve_left fun miss ↦ miss.1
    ((regularCost_le_twice_regularDistance U).trans (Nat.mul_le_mul_left 2 near))

theorem readTU :
    open Finset Matrix Module Function in
    open PathTest in
    ∀ b k, At (2*b) k → TUAt b k := by
  intro b k solve
  let Ω := {i : SignTable.Request // regularDistance (space i.A) ≤ b}
  let src := fun i : Ω ↦ i.val.data
  let dim := fun i : Ω ↦ i.val.dim
  have arg : Binary src src := Act.arg _ rfl
  have rows : Binary src (fun i ↦ .idx i.val.r) :=
    Binary.map arg.fst arg.snd.snd fun _ h ↦ h.len
  have bound := (indexBound rows).add (indexBound arg.snd.fst)
  obtain ⟨_,_,_,run⟩ := solve
  obtain ⟨y,code,ans⟩ := subroutine arg bound fun i ↦ run i.val.A
  choose B near eq using fun i : Ω ↦ readMatrix i.property (ans i)
  have mat := ((show Binary src y from code).congr eq).snd
  have out := (SignTable.answerCode (A := B) (arg.fst.pair (arg.snd.fst.pair mat))).snd
  have time : Time dim (fun i ↦ size (src i)) :=
    SignTable.sourceTime (A := fun i : Ω ↦ i.val.A) (Small.base.mono fun _ ↦ Nat.le_add_right ..)
      (Small.base.mono fun _ ↦ Nat.le_add_left ..)
  have words : Time dim (fun i ↦ (src i).words) := time.mono fun _ ↦ Nat.le_add_right ..
  have active : Act (make dim src words) (fun i ↦ .integerMatrix (SignTable.witness (B i))) :=
    out.rescale time
  obtain ⟨q,d,e,exec⟩ := Act.finish active
    (accept := fun i z ↦ z = .integerMatrix (SignTable.witness (B i))) (fun _ ↦ rfl)
  refine ⟨q,d,e,fun {r n} A h ↦ ?_⟩
  let i : Ω := ⟨⟨r,n,A⟩,h⟩
  obtain ⟨t,v,step,state,steps,bits,rfl⟩ := exec i
  have good := (SignTable.witness_ok (B i)).mp (near i).1
  refine ⟨t,_,step,state,steps,bits,_,SignTable.witness (B i),?_,?_,rfl⟩
  · rw [good.2.2]
    exact good
  rw [good.2.2]
  exact (distance_le_codimSum _ _).trans (near i).2

theorem explicitOfRecovery :
    open Finset Matrix Module Function in
    open PathTest in
    Recovery → Explicit :=
  fun recover a ↦ readTU a _ (recover (2*a))

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

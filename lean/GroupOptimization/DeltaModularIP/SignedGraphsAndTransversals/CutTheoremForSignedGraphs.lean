import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.DifferenceOfBoundedRank
import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.FewMixedObjects
import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.RankStableGraph
import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.ThreeTerminalsAndTheMinorSetHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine ResiduePatterns GainGraphs
open scoped Classical
open SignedCycles

namespace cutTheoremForSignedGraphs_aux_cut

open Cut Cut.PortGraph Module
open private GainGraphs.independent_column_selection from GroupOptimization.EP.CharacterCut

variable {I J K L V E R G : Type}

private lemma minor [Field K] [Fintype I] (M : Matrix I I K) :
    ∃ u v : Fin M.rank → I, (M.submatrix u v).det ≠ 0 := by
  let n := M.rank
  obtain ⟨u,hu⟩ := GainGraphs.independent_column_selection n (fun _ ↦ M) (fun _ ↦ le_rfl)
  let C := (M.submatrix id u)ᵀ
  have hC : n ≤ C.rank := by
    have hi : LinearIndependent K C.row := hu
    simpa using hi.rank_matrix.ge
  obtain ⟨v,hv⟩ := GainGraphs.independent_column_selection n (fun _ ↦ C) (fun _ ↦ hC)
  exact ⟨v,u,((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hv)).ne_zero⟩

private lemma rank_map [Field K] [Field L] [Fintype I]
    (f : K →+* L) (M : Matrix I I K) : (M.map f).rank = M.rank := by
  have det {n : ℕ} (u v : Fin n → I) :
      ((M.map f).submatrix u v).det ≠ 0 ↔ (M.submatrix u v).det ≠ 0 := by
    change (f.mapMatrix (M.submatrix u v)).det ≠ 0 ↔ _
    rw [← f.map_det,map_ne_zero_iff _ f.injective]
  have bound {F : Type} [Field F] (A : Matrix I I F) {n : ℕ}
      (u v : Fin n → I) (h : (A.submatrix u v).det ≠ 0) : n ≤ A.rank := by
    have eq := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr h))
    rw [Fintype.card_fin] at eq
    exact eq.ge.trans (A.rank_submatrix_le u v)
  apply le_antisymm
  · obtain ⟨u,v,h⟩ := minor (M.map f)
    exact bound M u v ((det u v).mp h)
  obtain ⟨u,v,h⟩ := minor M
  exact bound _ u v ((det u v).mpr h)

private lemma inverse [Field K] [Field L] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (f : K →+* L) (A : Matrix I I K) (B : Matrix J J L)
    (e : I ≃ J) (h : ∀ i j, f (A i j) = B (e i) (e j)) (i j : I) :
    f (A⁻¹ i j) = B⁻¹ (e i) (e j) := by
  have eq : A.map f = B.submatrix e e := Matrix.ext h
  have inv : (A⁻¹).map f = (A.map f)⁻¹ := by
    by_cases u : IsUnit A.det
    · symm
      apply Matrix.inv_eq_right_inv
      rw [← Matrix.map_mul,A.mul_nonsing_inv u,Matrix.map_one _ (map_zero _) (map_one _)]
    have zero : A.det = 0 := not_not.mp (mt isUnit_iff_ne_zero.mpr u)
    have z' : (A.map f).det = 0 := by
      change (f.mapMatrix A).det = 0
      rw [← f.map_det,zero,map_zero]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ u,
      Matrix.nonsing_inv_apply_not_isUnit _ (by rw [z']; simp)]
    ext; exact map_zero f
  rw [eq,Matrix.inv_submatrix_equiv] at inv
  exact congrArg (fun M ↦ M i j) inv

section Restriction

variable (H : PortGraph V E R G) (O : Set (Object E R))

private abbrev Edges := {e : E // Sum.inl e ∉ O}

private abbrev Ports := {f : R // Sum.inr f ∉ O}

private abbrev Obj := Object (Edges O) (Ports O)

private abbrev N := Node (Edges O) (Ports O)

private def obj : Obj O → Object E R := Sum.map Subtype.val Subtype.val

private lemma inj : Function.Injective (obj O) := by
  rintro (e|f) (e'|f') <;> simp [obj,Subtype.val_inj]

private lemma out (x : Obj O) : obj O x ∉ O := by
  cases x with
  | inl e => exact e.property
  | inr f => exact f.property

private lemma onto (x : Object E R) (h : x ∉ O) : ∃ y, obj O y = x := by
  cases x with
  | inl e => exact ⟨.inl ⟨e,h⟩,rfl⟩
  | inr f => exact ⟨.inr ⟨f,h⟩,rfl⟩

private def node (x : N O) : Node E R := (obj O x.1,x.2)

private lemma node_inj : Function.Injective (node O) :=
  fun _ _ h ↦ Prod.ext (inj O (congrArg Prod.fst h)) (congrArg (fun z : Node E R ↦ z.2) h)

private def del : PortGraph V (Edges O) (Ports O) G where
  left e := H.left e.val
  right e := H.right e.val
  ε e := H.ε e.val
  ε' e := H.ε' e.val
  loopless e := H.loopless e.val
  portAt f := H.portAt f.val
  portSign f := H.portSign f.val
  A := Subtype.val ⁻¹' H.A
  γ := H.γ ∘ obj O
  firstLabel e := H.firstLabel e.val

private lemma vertex (x : N O) : H.vertex (node O x) = (del H O).vertex x := by
  rcases x with ⟨_|_,_|_⟩ <;> rfl

private lemma sign (x : N O) : H.sign (node O x) = (del H O).sign x := by
  rcases x with ⟨_|_,_|_⟩ <;> rfl

private lemma isEnd (x : N O) : IsEnd (node O x) ↔ IsEnd x := by
  rcases x with ⟨e|f,_|_⟩ <;> simp [IsEnd,node,obj,leaf,Set.mem_range]

private lemma turn (x y : N O) : H.Turn (node O x) (node O y) ↔ (del H O).Turn x y := by
  simp only [Turn,isEnd,vertex,sign]

private lemma transition (x y : N O) :
    H.Transition (node O x) (node O y) ↔ (del H O).Transition x y := by
  simp only [Transition,turn,sign]

private lemma link (x y : N O) : H.IsLink (node O x) (node O y) ↔ (del H O).IsLink x y := by
  have a : mate (node O x) = node O (mate x) := rfl
  rw [IsLink,IsLink,transition,a,(node_inj O).eq_iff]
  rfl

private def liftLink (a : (del H O).Link) : H.Link :=
  ⟨(node O a.val.1,node O a.val.2),(link H O _ _).mpr a.property⟩

private lemma link_inj : Function.Injective (liftLink H O) :=
  fun _ _ h ↦ Subtype.ext (Prod.ext
    (node_inj O (congrArg (fun a : H.Link ↦ a.val.1) h))
    (node_inj O (congrArg (fun a : H.Link ↦ a.val.2) h)))

variable [AddCommGroup G]

private lemma label (a : (del H O).Link) :
    H.linkLabel (liftLink H O a) = (del H O).linkLabel a := by
  have eq (x : N O) : H.nodeLabel (node O x) = (del H O).nodeLabel x := by
    rcases x with ⟨_|_,_|_⟩ <;> rfl
  simp only [linkLabel,liftLink,transition,eq]

omit [AddCommGroup G] in
private lemma liftField :
    ∃ f : (del H O).𝔽 →+* H.𝔽,
      (∀ a, f (z ℂ a) = z ℂ (liftLink H O a)) ∧
      (∀ t, f (algebraMap ℂ (del H O).𝔽 t) = algebraMap ℂ H.𝔽 t) := by
  let j := liftLink H O
  let g := (algebraMap (MvPolynomial H.Link ℂ) H.𝔽).comp
    (MvPolynomial.rename (R := ℂ) j).toRingHom
  have inc : Function.Injective g := (IsFractionRing.injective _ _).comp
    (MvPolynomial.rename_injective j (link_inj H O))
  let l : (del H O).𝔽 →+* H.𝔽 := IsFractionRing.lift inc
  have hg (a : MvPolynomial (del H O).Link ℂ) :
      l (algebraMap _ _ a) = algebraMap (MvPolynomial H.Link ℂ) H.𝔽 (MvPolynomial.rename j a) :=
    IsFractionRing.lift_algebraMap inc _
  refine ⟨l,fun a ↦ ?_,fun t ↦ ?_⟩
  · rw [z,hg,MvPolynomial.rename_X]; rfl
  rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (del H O).Link ℂ) (del H O).𝔽,hg]
  change algebraMap _ _ (MvPolynomial.rename j (MvPolynomial.C t)) = _
  rw [MvPolynomial.rename_C]
  exact (IsScalarTower.algebraMap_apply ℂ (MvPolynomial H.Link ℂ) H.𝔽 t).symm

private lemma transferT (f : (del H O).𝔽 →+* H.𝔽)
    (hz : ∀ a, f (z ℂ a) = z ℂ (liftLink H O a))
    (hc : ∀ t, f (algebraMap ℂ (del H O).𝔽 t) = algebraMap ℂ H.𝔽 t)
    (χ : AddChar G ℂ) (x y : N O) :
    f ((del H O).T χ x y) = H.T χ (node O x) (node O y) := by
  simp only [T,Matrix.of_apply]
  by_cases h : (del H O).IsLink x y
  · rw [dite_eq_left h,dite_eq_left ((link H O x y).mpr h),map_mul,hz,hc]
    rw [← label H O ⟨(x,y),h⟩]; rfl
  rw [dite_eq_right h,dite_eq_right (mt (link H O x y).mp h)]
  by_cases k : (del H O).IsLink y x
  · rw [dite_eq_left k,dite_eq_left ((link H O y x).mpr k),map_neg,map_mul,hz,hc]
    rw [← label H O ⟨(y,x),k⟩]; rfl
  rw [dite_eq_right k,dite_eq_right (mt (link H O y x).mp k),map_zero]

private def index : N O ≃ Remaining O :=
  Equiv.ofBijective (fun x ↦ ⟨node O x,out O x.1⟩)
    ⟨fun _ _ h ↦ node_inj O (congrArg Subtype.val h),by
      rintro ⟨⟨o,b⟩,ho⟩
      obtain ⟨y,rfl⟩ := onto O o ho
      exact ⟨(y,b),rfl⟩⟩

private abbrev plus (P : Set (Obj O)) := O ∪ obj O '' P

omit [AddCommGroup G] in
private lemma plus_out (P : Set (Obj O)) (o : Obj O) :
    obj O o ∉ plus O P ↔ o ∉ P := by
  rw [plus,Set.mem_union,(inj O).mem_set_image]
  exact not_congr (or_iff_right (out O o))

private def index₂ (P : Set (Obj O)) : Remaining P ≃ Remaining (plus O P) :=
  Equiv.ofBijective (fun x ↦ ⟨node O x.val,(plus_out O P _).mpr x.property⟩)
    ⟨fun _ _ h ↦ Subtype.ext (node_inj O (congrArg Subtype.val h)),by
      rintro ⟨⟨o,b⟩,ho⟩
      change o ∉ plus O P at ho
      obtain ⟨y,rfl⟩ := onto O o (fun h ↦ ho (Or.inl h))
      exact ⟨⟨(y,b),(plus_out O P y).mp ho⟩,rfl⟩⟩

private def ports₂ (P : Set (Obj O)) : Ports P ≃ Ports (plus O P) :=
  Equiv.ofBijective (fun f ↦ ⟨f.val.val,(plus_out O P (.inr f.val)).mpr f.property⟩)
    ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x : Ports (plus O P) ↦ x.val) h)),by
      rintro ⟨f,hf⟩
      let y : Ports O := ⟨f,fun h ↦ hf (Or.inl h)⟩
      exact ⟨⟨y,(plus_out O P (.inr y)).mp hf⟩,rfl⟩⟩

variable [Fintype E] [Fintype R] (ψ : AddChar G ℂ) (ω : ℂˣ)

private lemma rank_sub {E' R' : Type} [Fintype E'] [Fintype R'] (H' : PortGraph V E' R' G)
    (f : H'.𝔽 →+* H.𝔽)
    (hc : ∀ t, f (algebraMap ℂ H'.𝔽 t) = algebraMap ℂ H.𝔽 t)
    (e : Node E' R' ≃ Remaining O) (j : R' ≃ Ports O)
    (leaves : ∀ i, e (leaf i) = keptLeaf O (j i))
    (lists : ∀ i, i ∈ H'.A ↔ (j i).val ∈ H.A)
    (transfer : ∀ χ x y, f (H'.T χ x y) = H.TAfter χ O (e x) (e y)) :
    (H'.Y ψ ω).rank = (H.YAfter ψ ω O).rank := by
  have entry (χ) (x y : R') :
      f (H'.Ψ χ x y) = H.ΨAfter χ O (j x) (j y) := by
    have h := inverse f (H'.T χ) (H.TAfter χ O) e (transfer χ) (leaf x) (leaf y)
    rw [leaves,leaves] at h
    exact h
  have eq : (H'.Y ψ ω).map f = (H.YAfter ψ ω O).submatrix j j := by
    apply Matrix.ext
    intro x y
    rw [Matrix.map_apply,Matrix.submatrix_apply,Cut.rankStableGraph_aux_entry,Y,S,Matrix.sub_apply,
      Matrix.mul_diagonal,Matrix.diagonal_mul,map_sub,map_mul,map_mul,entry,entry,hc,hc]
    simp only [lists]
  rw [← rank_map f,eq,Matrix.rank_submatrix]

private lemma rank_sub₂ {E' R' : Type} [Fintype E'] [Fintype R'] (H' : PortGraph V E' R' G)
    (P : Set (Object E' R')) (f : H'.𝔽 →+* H.𝔽)
    (hc : ∀ t, f (algebraMap ℂ H'.𝔽 t) = algebraMap ℂ H.𝔽 t)
    (e : Remaining P ≃ Remaining O) (j : Ports P ≃ Ports O)
    (leaves : ∀ i, e (keptLeaf P i) = keptLeaf O (j i))
    (lists : ∀ i, i.val ∈ H'.A ↔ (j i).val ∈ H.A)
    (transfer : ∀ χ x y, f (H'.TAfter χ P x y) = H.TAfter χ O (e x) (e y)) :
    (H'.YAfter ψ ω P).rank = (H.YAfter ψ ω O).rank := by
  have entry (χ) (x y : Ports P) :
      f (H'.ΨAfter χ P x y) = H.ΨAfter χ O (j x) (j y) := by
    have h := inverse f (H'.TAfter χ P) (H.TAfter χ O) e (transfer χ)
      (keptLeaf P x) (keptLeaf P y)
    rw [leaves,leaves] at h
    exact h
  have eq : (H'.YAfter ψ ω P).map f = (H.YAfter ψ ω O).submatrix j j := by
    apply Matrix.ext
    intro x y
    rw [Matrix.map_apply,Matrix.submatrix_apply,Cut.rankStableGraph_aux_entry,
      Cut.rankStableGraph_aux_entry,map_sub,map_mul,map_mul,entry,entry,hc,hc]
    simp only [lists]
  rw [← rank_map f,eq,Matrix.rank_submatrix]

private lemma rank_del : ((del H O).Y ψ ω).rank = (H.YAfter ψ ω O).rank := by
  obtain ⟨f,hz,hc⟩ := liftField H O
  exact rank_sub H O ψ ω (del H O) f hc (index O) (Equiv.refl _)
    (fun _ ↦ rfl) (fun _ ↦ Iff.rfl) (transferT H O f hz hc)

private lemma rank_del₂ (P : Set (Obj O)) :
    ((del H O).YAfter ψ ω P).rank = (H.YAfter ψ ω (plus O P)).rank := by
  obtain ⟨f,hz,hc⟩ := liftField H O
  refine (rank_sub₂ H (plus O P) ψ ω (del H O) P f hc (index₂ O P) (ports₂ O P)
    (fun _ ↦ rfl) (fun _ ↦ Iff.rfl) (fun χ x y ↦ transferT H O f hz hc χ x.val y.val)).trans ?_
  exact congrArg (fun inst ↦ @Matrix.rank _ _ _ inst _ (H.YAfter ψ ω (plus O P)))
    (Subsingleton.elim _ _)

omit [Fintype E] [Fintype R] [AddCommGroup G] in
private lemma pack {q : ℕ} (h : H.PackingAtMost q) : (del H O).PackingAtMost q := by
  rintro ⟨C,hc,hd⟩
  let f : Edges O ↪ E := ⟨_,Subtype.val_injective⟩
  let C' : Fin (q+1) → H.toSignedGraph.Cycle := fun i ↦
    ⟨(C i).length,(C i).positive,(C i).vertex,(C i).edge.trans f,(C i).follows⟩
  exact h ⟨C',hc,hd⟩

omit [Fintype E] [Fintype R] in
private lemma missing [Fintype G] {ρ : G} (h : H.Missing ρ) : (del H O).Missing ρ := by
  intro D sel equal small
  let B := D.image (obj O)
  have port (f : R) : f ∈ ports B ↔ ∃ i : Ports O, i.val = f ∧ i ∈ ports D := by
    change Sum.inr f ∈ D.image (obj O) ↔ _
    rw [Finset.mem_image]
    constructor
    · rintro ⟨e|i,hx,eq⟩
      · contradiction
      exact ⟨i,Sum.inr.inj eq,hx⟩
    rintro ⟨i,rfl,hi⟩
    exact ⟨.inr i,hi,rfl⟩
  have card (T : Set R) :
      (ports B ∩ T).ncard = (ports D ∩ Subtype.val ⁻¹' T).ncard := by
    have eq : ports B ∩ T = Subtype.val '' (ports D ∩ Subtype.val ⁻¹' T) := by
      ext f
      rw [Set.mem_inter_iff,port]
      constructor
      · rintro ⟨⟨i,rfl,hi⟩,hf⟩
        exact ⟨i,⟨hi,hf⟩,rfl⟩
      rintro ⟨i,⟨hi,hf⟩,rfl⟩
      exact ⟨⟨i,rfl,hi⟩,hf⟩
    rw [eq,Set.ncard_image_of_injective _ Subtype.val_injective]
  have sol : H.Selection B := by
    intro v
    unfold B
    rw [Finset.sum_image (inj O).injOn]
    apply Eq.trans _ (sel v)
    refine Finset.sum_congr rfl fun o _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    change (if IsEnd (node O (o,b)) ∧ H.vertex (node O (o,b)) = v then
      (H.sign (node O (o,b)) : ℤ) else 0) = _
    rw [isEnd,vertex,sign]
  have ne := h B sol (by rw [card,card]; exact equal) (by rw [card]; exact small)
  unfold B at ne
  rw [Finset.sum_image (inj O).injOn] at ne
  exact ne

end Restriction

private def charge (H : PortGraph V E R G) (x : Node E R) : ℤ :=
  match x.1 with
  | .inl _ => 0
  | .inr f => if f ∈ H.A then 1 else -1

private def total [AddCommGroup G] (H : PortGraph V E R G) (C : List (List (Node E R))) : G :=
  (C.flatten.map fun x ↦ H.γ x.1).sum

private lemma pullList (f : I → J) (L : List J) (h : ∀ x ∈ L, ∃ y, f y = x) :
    ∃ M : List I, M.map f = L := by
  induction L with
  | nil => exact ⟨[],rfl⟩
  | cons x l ih =>
    obtain ⟨y,rfl⟩ := h x List.mem_cons_self
    obtain ⟨m,hm⟩ := ih (fun z hz ↦ h _ (List.mem_cons_of_mem _ hz))
    exact ⟨y::m,by rw [List.map_cons,hm]⟩

section Collections

variable (H : PortGraph V E R G) (O : Set (Object E R)) (X : Set V)

private lemma pullWalk (w : List (N O))
    (surv : H.Survives (O ∪ H.atVertices X) (w.map (node O))) :
    (del H O).Survives ((del H O).atVertices X) w := by
  obtain ⟨⟨⟨a,first⟩,⟨b,last⟩,chain⟩,avoid⟩ := surv
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [List.head?_map] at first
    obtain ⟨x,hx,he⟩ := Option.map_eq_some_iff.mp first
    have ha : Sum.inr a ∉ O := by
      rw [show Sum.inr a = obj O x.1 from (congrArg Prod.fst he).symm]
      exact out O _
    exact ⟨⟨a,ha⟩,hx.trans (congrArg some (node_inj O he))⟩
  · rw [List.getLast?_map] at last
    obtain ⟨x,hx,he⟩ := Option.map_eq_some_iff.mp last
    have hb : Sum.inr b ∉ O := by
      rw [show Sum.inr b = obj O x.1 from (congrArg Prod.fst he).symm]
      exact out O _
    exact ⟨⟨b,hb⟩,hx.trans (congrArg some (node_inj O he))⟩
  · rw [List.isChain_map] at chain
    exact chain.imp fun x y h ↦ (turn H O x (mate y)).mp h
  intro x hx
  rintro ⟨b,endx,hv⟩
  exact avoid (node O x) (List.mem_map_of_mem hx) (Or.inr
    ⟨b,(isEnd O (x.1,b)).mpr endx,show H.vertex (node O (x.1,b)) ∈ X by rw [vertex]; exact hv⟩)

variable [AddCommGroup G]

private lemma pullCollection (C : List (List (Node E R)))
    (h : H.Balanced (O ∪ H.atVertices X) C) :
    ∃ B, (del H O).Balanced ((del H O).atVertices X) B ∧ total (del H O) B = total H C := by
  have each (w) (hw : w ∈ C) : ∃ m, List.map (node O) m = w := by
    refine pullList (node O) w ?_
    rintro ⟨o,b⟩ hmem
    obtain ⟨y,rfl⟩ := onto O o (fun h' ↦ (h.1 w hw).2 _ hmem (Or.inl h'))
    exact ⟨(y,b),rfl⟩
  obtain ⟨B,rfl⟩ := pullList (List.map (node O)) C each
  refine ⟨B,⟨fun w hw ↦ pullWalk H O X w (h.1 _ (List.mem_map_of_mem hw)),?_⟩,?_⟩
  · have eq : charge H ∘ node O = charge (del H O) := by
      funext x
      rcases x with ⟨_|_,_⟩ <;> rfl
    have bal : (((B.map (List.map (node O))).flatten).map (charge H)).sum = 0 := h.2
    rw [← List.map_flatten,List.map_map,eq] at bal
    exact bal
  unfold total
  rw [← List.map_flatten,List.map_map]
  rfl

end Collections

section Family

variable [Field K] [Fintype I]

private lemma projected (W : Submodule K (I → K)) [Fintype J] (v : J → I → K)
    (dim : finrank K (W ⊔ Submodule.span K (Set.range v) : Submodule K (I → K)) =
      finrank K W + Fintype.card J) :
    LinearIndependent K (fun j ↦ W.mkQ (v j)) := by
  let U := W ⊔ Submodule.span K (Set.range v)
  let f := W.mkQ.domRestrict U
  have sub : LinearMap.range f ≤ Submodule.span K (Set.range (fun j ↦ W.mkQ (v j))) := by
    rw [show f = W.mkQ.domRestrict U from rfl,LinearMap.range_domRestrict]
    unfold U
    rw [Submodule.map_sup,Submodule.map_span,← Set.range_comp]
    refine sup_le ?_ le_rfl
    rintro _ ⟨w,hw,rfl⟩
    rw [show W.mkQ w = 0 from (Submodule.Quotient.mk_eq_zero W).mpr hw]
    exact Submodule.zero_mem _
  let i := U.subtype.comp (LinearMap.ker f).subtype
  have mem (x : LinearMap.ker f) : i x ∈ W :=
    (Submodule.Quotient.mk_eq_zero W).mp (LinearMap.mem_ker.mp x.property)
  have le : finrank K (LinearMap.ker f) ≤ finrank K W :=
    LinearMap.finrank_le_finrank_of_injective (f := i.codRestrict W mem)
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : W ↦ z.val) h))
  apply linearIndependent_iff_card_le_finrank_span.mpr
  refine le_trans ?_ (Submodule.finrank_mono sub)
  have eq := f.finrank_range_add_finrank_ker
  change finrank K U = _ at dim
  omega

omit [Fintype I] in
private lemma ind_mono (W U : Submodule K (I → K)) (le : W ≤ U) (x y : I → K)
    (hi : LinearIndependent K ![U.mkQ x,U.mkQ y]) :
    LinearIndependent K ![W.mkQ x,W.mkQ y] := by
  apply LinearIndependent.pair_iff.mpr
  intro a b eq
  rw [← map_smul,← map_smul,← map_add] at eq
  apply LinearIndependent.pair_iff.mp hi
  rw [← map_smul,← map_smul,← map_add]
  exact (Submodule.Quotient.mk_eq_zero U).mpr (le ((Submodule.Quotient.mk_eq_zero W).mp eq))

private def hull (W : Submodule K (I → K)) (v : J × Bool → I → K) (A : Finset J) :=
  W ⊔ Submodule.span K (Set.range (fun x : ↥A × Bool ↦ v (x.1.val,x.2)))

omit [Fintype I] in
private lemma hull_insert (W : Submodule K (I → K)) (v : J × Bool → I → K) (A : Finset J) (x : J) :
    hull W v (insert x A) = hull W v A ⊔ Shared.Flow.Equality.plane K (v (x,false)) (v (x,true)) := by
  rw [hull,hull,Shared.Flow.Equality.plane,sup_assoc,← Submodule.span_union]
  congr 2
  ext u
  constructor
  · rintro ⟨⟨⟨j,hj⟩,b⟩,rfl⟩
    rcases Finset.mem_insert.mp hj with rfl|mem
    · right
      cases b <;> simp
    exact Or.inl ⟨(⟨j,mem⟩,b),rfl⟩
  rintro (⟨⟨⟨j,hj⟩,b⟩,rfl⟩|rfl|h)
  · exact ⟨(⟨j,Finset.mem_insert_of_mem hj⟩,b),rfl⟩
  · exact ⟨(⟨x,Finset.mem_insert_self ..⟩,false),rfl⟩
  exact ⟨(⟨x,Finset.mem_insert_self ..⟩,true),h.symm⟩

private lemma maximal [Fintype J] (W : Submodule K (I → K)) (v : J × Bool → I → K) (mix : J → Prop) :
    ∃ (A : Finset J) (U : Submodule K (I → K)), (∀ j ∈ A, mix j) ∧
      LinearIndependent K (fun x : ↥A × Bool ↦ W.mkQ (v (x.1.val,x.2))) ∧ W ≤ U ∧
      finrank K U = finrank K W + 2 * A.card ∧
      ∀ j, LinearIndependent K ![U.mkQ (v (j,false)),U.mkQ (v (j,true))] → ¬ mix j := by
  let good := fun A : Finset J ↦ (∀ j ∈ A, mix j) ∧ finrank K (hull W v A) = finrank K W + 2 * A.card
  have base : (Finset.univ.filter good).Nonempty := by
    have zero : Set.range (fun x : ↥(∅ : Finset J) × Bool ↦ v (x.1.val,x.2)) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨x,_⟩
      exact Finset.notMem_empty _ x.1.property
    refine ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ h ↦ (Finset.notMem_empty _ h).elim,?_⟩⟩
    rw [hull,zero,Submodule.span_empty,sup_bot_eq,Finset.card_empty,mul_zero,add_zero]
  obtain ⟨A,mem,best⟩ := Finset.exists_max_image _ Finset.card base
  obtain ⟨mixA,dim⟩ := (Finset.mem_filter.mp mem).2
  refine ⟨A,hull W v A,mixA,?_,le_sup_left,dim,?_⟩
  · apply projected W (fun x : ↥A × Bool ↦ v (x.1.val,x.2))
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,Nat.mul_comm A.card]
    exact dim
  intro j hi hm
  have fresh : Shared.Flow.Equality.Independent (hull W v A) (v (j,false)) (v (j,true)) := by
    intro a b h
    apply LinearIndependent.pair_iff.mp hi
    rw [← map_smul,← map_smul,← map_add]
    exact (Submodule.Quotient.mk_eq_zero _).mpr h
  have out : j ∉ A := fun hj ↦ fresh.left
    (Submodule.mem_sup_right (Submodule.subset_span ⟨(⟨j,hj⟩,false),rfl⟩))
  have mem' : good (insert j A) := by
    refine ⟨fun k hk ↦ (Finset.mem_insert.mp hk).elim (fun e ↦ e.symm ▸ hm) (mixA k),?_⟩
    rw [hull_insert,fresh.dim,dim,Finset.card_insert_of_notMem out]
    omega
  have le := best _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem'⟩)
  rw [Finset.card_insert_of_notMem out] at le
  omega

end Family

section Scalars

private lemma proportional [Field K] [Fintype I] (M : Matrix I I K)
    (x y a b : I → K) (r s t : K)
    (hx : bar M a = r • bar M x) (hy : bar M b = s • bar M y)
    (cong : Congruent M (wedge x y) (t • wedge a b))
    (pairing :
      ∃ B : ((I → K) ⧸ LinearMap.range M.mulVecLin) →ₗ[K]
        ((I → K) ⧸ LinearMap.range M.mulVecLin) →ₗ[K]
        (LinearMap.ker M.mulVecLin → LinearMap.ker M.mulVecLin → K),
        ∀ a b (u v : LinearMap.ker M.mulVecLin),
          B (bar M a) (bar M b) u v = u.val ⬝ᵥ wedge a b *ᵥ v.val)
    (nz : ¬ Congruent M (wedge x y) 0) :
    t * r * s = 1 := by
  obtain ⟨B,hB⟩ := pairing
  by_contra ne
  apply nz
  intro u v hu hv
  let U : LinearMap.ker M.mulVecLin := ⟨u,hu⟩
  let V : LinearMap.ker M.mulVecLin := ⟨v,hv⟩
  have eq : U.val ⬝ᵥ (wedge x y - t • wedge a b) *ᵥ V.val = 0 := cong u v hu hv
  rw [sub_mulVec,dotProduct_sub,Matrix.smul_mulVec,dotProduct_smul,← hB,← hB,hx,hy] at eq
  simp only [map_smul,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul] at eq
  rw [sub_zero]
  have rule : (t*r*s-1) * B (bar M x) (bar M y) U V = 0 := by linear_combination -eq
  exact (hB x y U V).symm.trans ((mul_eq_zero.mp rule).resolve_left (sub_ne_zero.mpr ne))

variable [Fintype E] [Fintype R] [AddCommGroup G]
    (H : PortGraph V E R G) (ψ : AddChar G ℂ) (ω : ℂˣ)

private def η (x : Node E R) :=
  let i : Fin 2 := if x.2 then 1 else 0
  H.Θ ψ ω x.1 i i

private lemma diagonal (o : Object E R) (diag : (H.Θ ψ ω o).IsDiag)
    (rep : H.IsTheta ψ ω o (H.Θ ψ ω o)) (det : (H.Θ ψ ω o).det = 1) :
    (∀ b, bar (H.Y ψ ω) ((H.Q ψ ω).col (o,b)) =
      η H ψ ω (o,b) • bar (H.Y ψ ω) (H.P.col (o,b))) ∧
    (∀ b, η H ψ ω (o,b) * η H ψ ω (o,!b) = 1) := by
  let T := H.Θ ψ ω o
  have d₀ : T 0 1 = 0 := diag (by decide : (0 : Fin 2) ≠ 1)
  have d₁ : T 1 0 = 0 := diag (by decide : (1 : Fin 2) ≠ 0)
  have eq (i : Fin 2) :
      bar (H.Y ψ ω) ((atObject (H.Q ψ ω) o).col i) =
        ∑ j, T j i • bar (H.Y ψ ω) ((atObject H.P o).col j) := by
    rw [← Cut.matrixOfObject_aux_mul,← sub_eq_zero,← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (rep i)
  constructor
  · rintro (_|_)
    · have h := eq 0
      rw [Fin.sum_univ_two,d₁,zero_smul,add_zero] at h
      exact h
    have h := eq 1
    rw [Fin.sum_univ_two,d₀,zero_smul,zero_add] at h
    exact h
  change T.det = 1 at det
  rw [Matrix.det_fin_two,d₀,zero_mul,sub_zero] at det
  rintro (_|_)
  · exact det
  exact (mul_comm _ _).trans det

variable [Fintype V] [Fintype G]

private lemma atPort (f : R) :
    (H.Q ψ ω).col (mate (leaf f)) =
      algebraMap ℂ H.𝔽 (if f ∈ H.A then ↑ω else ↑ω⁻¹) • H.P.col (mate (leaf f)) := by
  let x := mate (leaf (E := E) f)
  let a := H.T 1 x (leaf f)
  have link : H.IsLink x (leaf f) := Or.inl ⟨rfl,rfl⟩
  have no (y) : ¬ H.Transition y (leaf f) := fun h ↦ h.1.2.1 ⟨f,rfl⟩
  have entry (χ : AddChar G ℂ) : H.T χ x (leaf f) = a := by
    simp only [a,T,Matrix.of_apply,dite_eq_left link,linkLabel,ite_eq_right (no x),
      AddChar.map_zero_eq_one]
  have rule (χ : AddChar G ℂ) (g : R) :
      (H.T χ)⁻¹ (leaf g) x * a = if g = f then 1 else 0 := by
    have eq := congrArg (fun M : Matrix (Node E R) _ H.𝔽 ↦ M (leaf g) (leaf f))
      (Matrix.nonsing_inv_mul (H.T χ) (Cut.characterSumsOfPfaffians_aux_inverse H χ).1)
    simp only [Matrix.mul_apply,Matrix.one_apply] at eq
    rw [Finset.sum_eq_single x,entry] at eq
    · simpa [leaf] using eq
    · intro y _ ne
      have h : ¬ H.IsLink y (leaf f) := by
        intro k
        have r := (k.resolve_right (no y)).2
        apply ne
        rw [show x = mate (leaf f) from rfl,r]
        simp [mate]
      have k : ¬ H.IsLink (leaf f) y := by
        rintro (⟨b,_⟩|h')
        · contradiction
        exact h'.1.1 ⟨f,rfl⟩
      rw [T,Matrix.of_apply,dite_eq_right h,dite_eq_right k,mul_zero]
    simp
  have nz : a ≠ 0 := by
    intro eq
    have h := rule 1 f
    rw [eq,mul_zero,ite_eq_left rfl] at h
    exact zero_ne_one h
  funext g
  change (H.S ω * (H.T ψ)⁻¹.submatrix leaf id) g x =
    algebraMap ℂ H.𝔽 (if f ∈ H.A then ↑ω else ↑ω⁻¹) * (H.T 1)⁻¹ (leaf g) x
  rw [S,Matrix.diagonal_mul,Matrix.submatrix_apply,id_eq]
  apply mul_right_cancel₀ nz
  rw [mul_assoc,mul_assoc,rule,rule]
  by_cases h : g = f
  · subst g; rfl
  rw [ite_eq_right h,mul_zero,mul_zero]

private lemma portScale (f : R) (free : H.Independent ψ ω (.inr f))
    (scalar : bar (H.Y ψ ω) ((H.Q ψ ω).col (mate (leaf f))) =
      η H ψ ω (mate (leaf f)) • bar (H.Y ψ ω) (H.P.col (mate (leaf f)))) :
    η H ψ ω (mate (leaf f)) = algebraMap ℂ H.𝔽 (if f ∈ H.A then ↑ω else ↑ω⁻¹) := by
  have nz : bar (H.Y ψ ω) (H.P.col (mate (leaf f))) ≠ 0 :=
    free.ne_zero (0 : Fin 2)
  rw [atPort,map_smul] at scalar
  exact (smul_left_injective H.𝔽 nz scalar).symm

private def factor (x : Node E R) : H.𝔽 :=
  if IsEnd x then algebraMap ℂ H.𝔽 (ψ (H.nodeLabel x)) * η H ψ ω x else 1

private def weight (w : List (Node E R)) : H.𝔽 :=
  algebraMap ℂ H.𝔽 (ψ (w.map (fun x ↦ H.γ x.1)).sum *
    ↑(ω ^ (w.map (charge H)).sum))

omit [Fintype V] [Fintype G] [Fintype E] [Fintype R] in
private lemma join (a b : List (Node E R)) :
    weight H ψ ω (a ++ b) = weight H ψ ω a * weight H ψ ω b := by
  simp only [weight,List.map_append,List.sum_append,AddChar.map_add_eq_mul,
    _root_.zpow_add,Units.val_mul,map_mul]
  ring

omit [Fintype V] [Fintype G] in
private lemma telescope (w : List (Node E R)) (hw : H.PortWalk w)
    (single : ∀ x ∈ w, weight H ψ ω [x] = factor H ψ ω (mate x) * factor H ψ ω x)
    (step : ∀ x y, [x,y] <:+: w → H.Turn x (mate y) →
      factor H ψ ω x * factor H ψ ω (mate y) = 1) : weight H ψ ω w = 1 := by
  have aux (x : Node E R) (l : List (Node E R)) (sub : x::l <:+: w)
      (chain : (x::l).IsChain (fun u v ↦ H.Turn u (mate v)))
      (last : ∃ f, (x::l).getLast? = some (leaf f)) :
      weight H ψ ω (x::l) = factor H ψ ω (mate x) := by
    induction l generalizing x with
    | nil =>
      obtain ⟨f,hf⟩ := last
      have eq : x = leaf f := Option.some.inj hf
      have one : factor H ψ ω x = 1 := ite_eq_right (fun h ↦ h ⟨f,eq.symm⟩)
      rw [single _ (sub.subset List.mem_cons_self),one,mul_one]
    | cons y l ih =>
      obtain ⟨h,t⟩ := List.isChain_cons_cons.mp chain
      have pair := step _ _ (List.IsInfix.trans (show [x,y] <:+: x::y::l from ⟨[],l,rfl⟩) sub) h
      have tail : y::l <:+: w :=
        (show y::l <:+: x::y::l from ⟨[x],[],by simp⟩).trans sub
      rw [show x::y::l = [x] ++ y::l from rfl,join,single _ (sub.subset List.mem_cons_self),
        ih y tail t (by simpa using last),mul_assoc,pair,mul_one]
  rcases w with _|⟨x,l⟩
  · simp [weight]
  obtain ⟨⟨f,first⟩,last,ch⟩ := hw
  have eq : x = mate (leaf f) := Option.some.inj first
  have no : ¬ IsEnd (mate x) := by rw [eq]; simp [IsEnd,mate,leaf,Set.mem_range]
  rw [aux x l ⟨[],[],by simp⟩ ch last,factor,ite_eq_right no]

private lemma singleWeight (x : Node E R) (free : H.Independent ψ ω x.1)
    (sc : ∀ b, bar (H.Y ψ ω) ((H.Q ψ ω).col (x.1,b)) =
      η H ψ ω (x.1,b) • bar (H.Y ψ ω) (H.P.col (x.1,b)))
    (recip : ∀ b, η H ψ ω (x.1,b) * η H ψ ω (x.1,!b) = 1) :
    weight H ψ ω [x] = factor H ψ ω (mate x) * factor H ψ ω x := by
  rcases x with ⟨e|f,b⟩
  · have endx (t) : IsEnd (E := E) (R := R) (.inl e,t) := by
      simp [IsEnd,Set.mem_range,leaf]
    have add : H.nodeLabel (.inl e,!b) + H.nodeLabel (.inl e,b) = H.γ (.inl e) := by
      cases b <;> simp [nodeLabel]
    rw [show mate (Sum.inl e,b) = ((Sum.inl e,!b) : Node E R) from rfl]
    simp only [weight,charge,List.map_singleton,List.sum_singleton,zpow_zero,Units.val_one,
      mul_one,factor,endx,ite_true]
    rw [mul_mul_mul_comm,← map_mul,← AddChar.map_add_eq_mul,add,mul_comm (η _ _ _ _),
      recip,mul_one]
  have et : η H ψ ω (.inr f,false) = algebraMap ℂ H.𝔽 (if f ∈ H.A then ↑ω else ↑ω⁻¹) :=
    portScale H ψ ω f free (sc false)
  cases b <;> by_cases h : f ∈ H.A <;>
    simp [weight,charge,factor,mate,IsEnd,Set.mem_range,leaf,nodeLabel,et,h]

omit [Fintype V] [Fintype G] [Fintype E] [Fintype R] in
private lemma collection (O : Set (Object E R)) (C : List (List (Node E R)))
    (h : H.Balanced O C) (each : ∀ w ∈ C, weight H ψ ω w = 1) : ψ (total H C) = 1 := by
  have prod (l : List (List (Node E R))) (ok : ∀ w ∈ l, weight H ψ ω w = 1) :
      weight H ψ ω l.flatten = 1 := by
    induction l with
    | nil => simp [weight]
    | cons w l ih =>
      rw [List.flatten_cons,join,ok w List.mem_cons_self,one_mul]
      exact ih (fun u hu ↦ ok u (List.mem_cons_of_mem _ hu))
  have eq := prod C each
  have bal : (C.flatten.map (charge H)).sum = 0 := h.2
  rw [weight,bal,zpow_zero,Units.val_one,mul_one] at eq
  exact (algebraMap ℂ H.𝔽).injective (eq.trans (map_one _).symm)

private lemma walkWeight (q : ℕ) (hp : H.PackingAtMost q)
    (hg : 2 ≤ Fintype.card G) (ρ : G) (hρ : H.Missing ρ) (hψ : ψ ≠ 1)
    (rank : (H.Y ψ ω).rank ≤ 4 * c G) (w : List (Node E R)) (hw : H.PortWalk w)
    (objects : ∀ o, Traverses w o → H.Independent ψ ω o ∧ (H.Θ ψ ω o).IsDiag)
    (turns : ∀ x y, H.Transition x y → Turns w x y →
      LinearIndependent H.𝔽 ![bar (H.Y ψ ω) (H.P.col x),bar (H.Y ψ ω) (H.P.col y)]) :
    weight H ψ ω w = 1 := by
  have object (o) (ho : Traverses w o) :=
    diagonal H ψ ω o (objects o ho).2
      ((matrixOfObject H q hp hg ρ hρ ψ hψ ω rank).1 o (objects o ho).1).1
      ((matrixOfObject H q hp hg ρ hρ ψ hψ ω rank).1 o (objects o ho).1).2.2.1
  have across (x y) (tr : H.Transition x y) (atw : Turns w x y)
      (tx : Traverses w x.1) (ty : Traverses w y.1) :
      factor H ψ ω x * factor H ψ ω y = 1 := by
    let a : H.Link := ⟨(x,y),Or.inr tr⟩
    have law := (variationIdentity H q hp hg ρ hρ ψ hψ ω rank).2 a
    have wedges := wedgesModuloImage H q hp hg ρ hρ ψ hψ ω rank H.𝔽
    simp only [overField,Algebra.algebraMap_self] at wedges
    have eq := proportional (H.Y ψ ω) (H.P.col x) (H.P.col y)
      ((H.Q ψ ω).col x) ((H.Q ψ ω).col y) (η H ψ ω x) (η H ψ ω y)
      (algebraMap ℂ H.𝔽 (ψ (H.linkLabel a))) ((object _ tx).1 x.2)
      ((object _ ty).1 y.2) law wedges.1
      (fun h ↦ (wedges.2.1 _ _).mp h (turns x y tr atw))
    have lab : H.linkLabel a = H.nodeLabel x + H.nodeLabel y := ite_eq_left tr
    rw [factor,factor,ite_eq_left tr.1.1,ite_eq_left tr.1.2.1,mul_mul_mul_comm,
      ← map_mul,← AddChar.map_add_eq_mul,← lab,← mul_assoc]
    exact eq
  refine telescope H ψ ω w hw ?_ ?_
  · intro x hx
    have tx : Traverses w x.1 := ⟨x,hx,rfl⟩
    exact singleWeight H ψ ω x (objects _ tx).1 (object _ tx).1 (object _ tx).2
  intro x z sub h
  have tx : Traverses w x.1 := ⟨x,sub.subset (by simp),rfl⟩
  have tz : Traverses w (mate z).1 := ⟨z,sub.subset (by simp),rfl⟩
  have mem : [x,mate (mate z)] <:+: w := by
    rw [show mate (mate z) = z by simp [mate]]
    exact sub
  rcases Int.units_eq_one_or (H.sign x) with p|p
  · exact across x _ ⟨h,p⟩ (Or.inl mem) tx tz
  have eq : H.sign (mate z) = -H.sign x := by rw [h.2.2.2,neg_neg]
  rw [mul_comm]
  exact across _ x ⟨⟨h.2.1,h.1,h.2.2.1.symm,eq⟩,by rw [eq,p,neg_neg]⟩ (Or.inr mem) tz tx

end Scalars

private def ξ (k b q : ℕ) := 4*k + 2*(q*(21*b+1))

private def limit (k b q : ℕ) := cLink (ξ k b q) q + cLink (ξ k b q) q + 7*q

private def budget (g q : ℕ) :=
  let k := 4*g^2
  let b := cLink (4*k+2) q
  (10*k+10+q) + (4*k*b + limit k b q)

section Deletion

variable (H : PortGraph V E R G)

private def hit (O : Set (Object E R)) := (fun o ↦ H.vertex (o,false)) '' O

private lemma hits (O : Set (Object E R)) : O ⊆ H.atVertices (hit H O) := by
  intro o ho
  refine ⟨false,?_,o,ho,rfl⟩
  simp [IsEnd,Set.mem_range,leaf]

private lemma vertices {X Y : Set V} (h : X ⊆ Y) : H.atVertices X ⊆ H.atVertices Y := by
  rintro _ ⟨b,hb,hv⟩
  exact ⟨b,hb,h hv⟩

variable [Fintype E] [Fintype R] [Fintype V] [AddCommGroup G] [Fintype G]

private lemma stableCut (q : ℕ) (hp : H.PackingAtMost q)
    (hg : 2 ≤ Fintype.card G) (ρ : G) (hρ : H.Missing ρ)
    (ψ : AddChar G ℂ) (hψ : ψ ≠ 1) (ω : ℂˣ)
    (rank : (H.Y ψ ω).rank ≤ 4 * c G)
    (stable : ∀ O : Set (Object E R), O.ncard ≤ b₀ G q → (H.YAfter ψ ω O).rank = (H.Y ψ ω).rank) :
    ∃ X : Set V, X.ncard ≤ limit (c G) (b₀ G q) q ∧
      ∀ C, H.Balanced (H.atVertices X) C → ψ (total H C) = 1 := by
  let W := LinearMap.range (H.Y ψ ω).mulVecLin
  obtain ⟨A,U,mix,ind,sub,dim,stop⟩ := maximal W H.P.col (H.Mixed ψ ω)
  have joint : H.Joint ψ ω ↑A := ⟨fun o ho ↦ (mix o ho).1,ind⟩
  have few := fewMixedObjects H q hp hg ρ hρ ψ hψ ω rank stable ↑A mix joint
  rw [Set.ncard_coe_finset] at few
  have hu : finrank H.𝔽 U ≤ ξ (c G) (b₀ G q) q := by
    rw [dim]
    exact Nat.add_le_add rank (Nat.mul_le_mul_left 2 few)
  obtain ⟨⟨Oa,ha,base⟩,⟨Ob,X,hb,hx,trans⟩⟩ := cuttingDependentLinks H q hp _ U hu
  let O := Oa ∪ Ob
  let Z := hit H O ∪ X
  have size : Z.ncard ≤ limit (c G) (b₀ G q) q :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add
      ((Set.ncard_image_le (Set.toFinite O)).trans ((Set.ncard_union_le _ _).trans
        (Nat.add_le_add ha hb))) hx)
  refine ⟨Z,size,fun C hc ↦ collection H ψ ω _ C hc ?_⟩
  intro w hw
  obtain ⟨pw,avoid⟩ := hc.1 w hw
  have blocked : O ⊆ H.atVertices Z := (hits H O).trans (vertices H Set.subset_union_left)
  have a : H.Survives Oa w :=
    ⟨pw,fun x h m ↦ avoid x h (blocked (Or.inl m))⟩
  have b : H.Survives (Ob ∪ H.atVertices X) w :=
    ⟨pw,fun x h m ↦ avoid x h (m.elim (fun n ↦ blocked (Or.inr n))
      (fun h' ↦ vertices H Set.subset_union_right h'))⟩
  apply walkWeight H ψ ω q hp hg ρ hρ hψ rank w pw
  · intro o h
    have hi : LinearIndependent H.𝔽 ![U.mkQ (H.P.col (o,false)),U.mkQ (H.P.col (o,true))] :=
      not_not.mp (base w a o h)
    have free : H.Independent ψ ω o := by
      have pair : (fun i ↦ W.mkQ ((atObject H.P o).col i)) =
          ![W.mkQ (H.P.col (o,false)),W.mkQ (H.P.col (o,true))] := by
        funext i; fin_cases i <;> rfl
      unfold Independent
      rw [pair]
      exact ind_mono W U sub _ _ hi
    exact ⟨free,not_not.mp fun nd ↦ stop o hi ⟨free,nd⟩⟩
  exact fun x y ht ht' ↦ ind_mono W U sub _ _ (not_not.mp (trans w b x y ht ht'))

private lemma lowCut (q : ℕ) (hp : H.PackingAtMost q)
    (hg : 2 ≤ Fintype.card G) (ρ : G) (hρ : H.Missing ρ)
    (ψ : AddChar G ℂ) (hψ : ψ ≠ 1) (ω : ℂˣ)
    (rank : (H.Y ψ ω).rank ≤ 4 * c G) :
    ∃ X : Set V, X.ncard ≤ 4 * c G * b₀ G q + limit (c G) (b₀ G q) q ∧
      ∀ C, H.Balanced (H.atVertices X) C → ψ (total H C) = 1 := by
  obtain ⟨O,size,stable⟩ := rankStableGraph H q hp hg ρ hρ ψ hψ ω rank
  have low : ((del H O).Y ψ ω).rank ≤ 4 * c G := by
    rw [rank_del]
    exact (Cut.differenceOfBoundedRank_aux_transfer H ψ ω O _ (fun _ _ ↦ Or.inl rfl)).trans rank
  have keep (P : Set (Obj O)) (p : P.ncard ≤ b₀ G q) :
      ((del H O).YAfter ψ ω P).rank = ((del H O).Y ψ ω).rank := by
    have dis : Disjoint (obj O '' P) O :=
      Set.disjoint_left.mpr (by rintro _ ⟨x,_,rfl⟩; exact out O x)
    rw [rank_del₂,rank_del]
    exact stable _ dis ((Set.ncard_image_le (Set.toFinite P)).trans p)
  obtain ⟨X,hx,law⟩ := stableCut (del H O) q (pack H O hp) hg ρ (missing H O hρ) ψ hψ ω low keep
  refine ⟨hit H O ∪ X,(Set.ncard_union_le _ _).trans
    (Nat.add_le_add ((Set.ncard_image_le (Set.toFinite O)).trans size) hx),?_⟩
  intro C hc
  have ok : H.Balanced (O ∪ H.atVertices X) C := by
    refine ⟨fun w hw ↦ ⟨(hc.1 w hw).1,fun x h m ↦ (hc.1 w hw).2 x h ?_⟩,hc.2⟩
    exact m.elim (fun ho ↦ vertices H Set.subset_union_left (hits H O ho))
      (fun h' ↦ vertices H Set.subset_union_right h')
  obtain ⟨B,hb,eq⟩ := pullCollection H O X C ok
  rw [← eq]
  exact law B hb

private lemma confine (q : ℕ) (hp : H.PackingAtMost q)
    (hg : 2 ≤ Fintype.card G) (ρ : G) (hρ : H.Missing ρ) :
    ∃ (X : Set V) (ψ : AddChar G ℂ), X.ncard ≤ budget (Fintype.card G) q ∧
      ψ ≠ 1 ∧ ∀ C, H.Balanced (H.atVertices X) C → ψ (total H C) = 1 := by
  obtain ⟨X,O,ψ,ω,size,_,hψ,keep,rank⟩ := differenceOfBoundedRank H q hp hg ρ hρ
  obtain ⟨Y,hy,law⟩ := lowCut (del H O) q (pack H O hp) hg ρ (missing H O hρ) ψ hψ ω
    ((rank_del H O ψ ω).trans_le rank)
  refine ⟨X ∪ Y,ψ,(Set.ncard_union_le _ _).trans (Nat.add_le_add size hy),hψ,?_⟩
  intro C hc
  obtain ⟨B,hb,eq⟩ := pullCollection H O Y C (keep Y C hc)
  rw [← eq]
  exact law B hb

end Deletion

section Correspondence

variable [AddCommGroup G] (H : SignedGraph V E) (γ : E → G) (P : PortLists V R G)
  (loop : Loopless H)

private def graph (loop : Loopless H) : PortGraph V E R G where
  toSignedGraph := H
  loopless := loop
  portAt := P.vertex
  portSign := P.sign
  A := {f | P.listA f}
  γ := Sum.elim γ P.label
  firstLabel := γ

include loop in
private lemma missed [Fintype G] [DecidableEq V] (ρ : G) (hρ : ρ ∉ selections H γ P) :
    (graph H γ P loop).Missing ρ := by
  intro D sel eq le val
  let J := graph H γ P loop
  have a : (ports D ∩ J.A).ncard = (D.toRight.filter fun i ↦ P.listA i).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext f
    simp [ports,J,graph]
  have b : (ports D ∩ J.B).ncard = (D.toRight.filter fun i ↦ ¬ P.listA i).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext f
    simp [ports,B,J,graph]
  apply hρ
  refine ⟨D.toLeft,D.toRight,?_,a.symm.trans (eq.trans b),a.symm.trans_le le,?_⟩
  · intro v
    have hv := sel v
    rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight] at hv
    refine Eq.trans ?_ hv
    congr 1
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp [IsEnd,Set.mem_range,leaf,PortGraph.vertex,PortGraph.sign,
        graph,SignedGraph.incidence,show (v = H.left e) = (H.left e = v) from propext eq_comm,
        show (v = H.right e) = (H.right e = v) from propext eq_comm,add_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp [IsEnd,Set.mem_range,leaf,PortGraph.vertex,PortGraph.sign,graph]
  rw [← val,Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]
  rfl

private def readArc (e : E × Bool) : Node E R := (.inl e.1,e.2)

private def encode (W : SignedCycles.PortWalk H γ P) :=
  mate (leaf W.first) :: (W.walk.arcs.map readArc ++ [leaf W.last])

include loop in
omit [AddCommGroup G] in
private lemma checkRoute (X : Set V) (W : SignedCycles.PortWalk H γ P)
    (avoids : ∀ s ∈ W.walk.verts, s.1 ∉ X) :
    (graph H γ P loop).Survives ((graph H γ P loop).atVertices X) (encode H γ P W) := by
  let J := graph H γ P loop
  let D := SignedCycles.cover H γ
  have chain (x : Node E R) (hx : IsEnd x) (l : List (E × Bool))
      (path : Follows D (J.vertex x,-J.sign x) l (P.vertex W.last,P.sign W.last))
      (out : x.1 ∉ J.atVertices X)
      (safe : ∀ e ∈ l, (D.head e).1 ∉ X) :
      (x :: (l.map readArc ++ [leaf W.last])).IsChain (fun a b ↦ J.Turn a (mate b)) ∧
        ∀ y ∈ x :: (l.map readArc ++ [leaf W.last]), y.1 ∉ J.atVertices X := by
    induction l generalizing x with
    | nil =>
      obtain ⟨a,b⟩ := Prod.mk.inj path
      have outside : J.vertex x ∉ X := fun h ↦ out ⟨x.2,hx,h⟩
      refine ⟨List.isChain_cons_cons.mpr ⟨⟨hx,?_,a,?_⟩,by simp⟩,?_⟩
      · simp [IsEnd,mate,leaf,Set.mem_range]
      · change J.sign x = -P.sign W.last
        exact neg_eq_iff_eq_neg.mp b
      intro y hy
      simp only [List.map_nil,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl
      · exact out
      rintro ⟨b,_,h⟩
      exact outside (a.symm ▸ (show P.vertex W.last ∈ X from h))
    | cons e l ih =>
      obtain ⟨start,rest⟩ := path
      let y : Node E R := readArc e
      have ends (t : Bool) : IsEnd (E := E) (R := R) (.inl e.1,t) := by
        simp [IsEnd,Set.mem_range,leaf]
      have tail : D.tail e = (J.vertex (mate y),J.sign (mate y)) := by
        rcases e with ⟨e,_|_⟩ <;> rfl
      have head : D.head e = (J.vertex y,-J.sign y) := by
        rcases e with ⟨e,_|_⟩ <;> rfl
      obtain ⟨a,b⟩ := Prod.mk.inj (tail.symm.trans start)
      have outside : y.1 ∉ J.atVertices X := by
        rintro ⟨t,_,m⟩
        by_cases eq : t = e.2
        · subst t
          have h := safe e List.mem_cons_self
          rw [head] at h
          exact h m
        have ne : t = !e.2 := by cases t <;> cases he : e.2 <;> simp_all only [not_true_eq_false,Bool.not_false,Bool.not_true]
        subst t
        exact out ⟨x.2,hx,a ▸ (show J.vertex (mate y) ∈ X from m)⟩
      rw [head] at rest
      obtain ⟨ch,free⟩ := ih y (ends _) rest outside (fun e' he ↦ safe _ (List.mem_cons_of_mem _ he))
      refine ⟨List.isChain_cons_cons.mpr ⟨⟨hx,ends _,a.symm,?_⟩,ch⟩,?_⟩
      · rw [b,neg_neg]
      intro u hu
      exact (List.mem_cons.mp hu).elim (fun h ↦ h.symm ▸ out) (free u)
  have path := W.walk.follows
  rw [W.start,W.finish] at path
  have init : P.vertex W.first ∉ X := by
    have h := avoids W.walk.start List.mem_cons_self
    rw [W.start] at h
    exact h
  have start : IsEnd (mate (leaf (E := E) W.first)) := by simp [IsEnd,mate,leaf,Set.mem_range]
  obtain ⟨ch,free⟩ := chain (mate (leaf W.first)) start W.walk.arcs path
    (by rintro ⟨b,_,h⟩; exact init h)
    (fun e he ↦ avoids _ (List.mem_cons_of_mem _ (List.mem_map_of_mem he)))
  exact ⟨⟨⟨W.first,rfl⟩,⟨W.last,by rw [encode,← List.cons_append,List.getLast?_concat]⟩,ch⟩,free⟩

include loop

private lemma encodeTotal (L : List (SignedCycles.PortWalk H γ P)) :
    total (graph H γ P loop) (L.map (encode H γ P)) =
      (L.map fun W ↦ P.label W.first + W.walk.gain + P.label W.last).sum := by
  induction L with
  | nil => simp [total]
  | cons W L ih =>
    unfold total at *
    rw [List.map_cons,List.flatten_cons,List.map_append,List.sum_append,ih,
      List.map_cons,List.sum_cons]
    congr 1
    simp [encode,readArc,graph,mate,leaf,List.map_map,Function.comp_def,Walk.gain,
      SignedCycles.cover,add_assoc]

omit [AddCommGroup G] in
private lemma encodeCounts (L : List (SignedCycles.PortWalk H γ P)) :
    let F := L.flatMap fun W ↦ [W.first,W.last]
    ((L.map (encode H γ P)).flatten.map (charge (graph H γ P loop))).sum =
      (F.countP P.listA : ℤ) - (F.countP fun i ↦ !P.listA i : ℤ) := by
  induction L with
  | nil => simp
  | cons W L ih =>
    dsimp only at *
    rw [List.map_cons,List.flatten_cons,List.map_append,List.sum_append,ih]
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.countP_cons,Nat.cast_add]
    cases h : P.listA W.first <;> cases k : P.listA W.last <;>
      simp [charge,graph,encode,readArc,mate,leaf,List.map_map,Function.comp_def,h,k] <;> omega

private lemma result (X : Set V) [Fintype X] (ψ : AddChar G ℂ)
    (nontrivial : ψ ≠ 1)
    (law : ∀ C, (graph H γ P loop).Balanced ((graph H γ P loop).atVertices X) C →
      ψ (total (graph H γ P loop) C) = 1) :
    ∃ K : AddSubgroup G, K ≠ ⊤ ∧ BalancedCollections H γ P X.toFinset K := by
  let K : AddSubgroup G := {
    carrier := {g | ψ g = 1}
    zero_mem' := ψ.map_zero_eq_one
    add_mem' := fun {a b} ha hb ↦ by
      change ψ (a+b) = 1
      rw [AddChar.map_add_eq_mul,show ψ a = 1 from ha,show ψ b = 1 from hb,mul_one]
    neg_mem' := fun {a} h ↦ by
      change ψ (-a) = 1
      rw [AddChar.map_neg_eq_inv,show ψ a = 1 from h,inv_one] }
  refine ⟨K,?_,?_⟩
  · intro eq
    apply nontrivial
    ext x
    exact (show x ∈ K by rw [eq]; exact AddSubgroup.mem_top _)
  intro L avoid ports balanced
  change ψ (L.map fun W ↦ P.label W.first + W.walk.gain + P.label W.last).sum = 1
  rw [← encodeTotal H γ P loop L]
  apply law
  constructor
  · intro w hw
    obtain ⟨W,hW,rfl⟩ := List.mem_map.mp hw
    exact checkRoute H γ P loop X W (fun x hx m ↦ avoid W hW x hx (Set.mem_toFinset.mpr m))
  refine (encodeCounts H γ P loop L).trans ?_
  unfold ports at balanced
  rw [balanced,sub_self]

end Correspondence
end cutTheoremForSignedGraphs_aux_cut

/-- Theorem 13.3 (Cut theorem for signed graphs). A label missing among the
small balanced binary selections forces all balanced collections of surviving
port walks into one proper subgroup after bounded vertex deletion. -/
theorem cutTheoremForSignedGraphs (q g : ℕ) (hg : 2 ≤ g) :
    ∃ c : ℕ, ∀ {V E I G : Type} [Fintype V] [Fintype E] [Fintype I] [DecidableEq V]
      [AddCommGroup G] [Fintype G] (H : SignedGraph V E) (γ : E → G) (P : PortLists V I G),
      Fintype.card G = g → Loopless H → H.PackingAtMost q → selections H γ P ≠ Set.univ →
      ∃ (X : Finset V) (K : AddSubgroup G), X.card ≤ c ∧ K ≠ ⊤ ∧
        BalancedCollections H γ P X K := by
  refine ⟨cutTheoremForSignedGraphs_aux_cut.budget g q,?_⟩
  intro V E I G _ _ _ _ _ _ H γ P card loop pack miss
  subst g
  obtain ⟨ρ,hρ⟩ : ∃ ρ, ρ ∉ selections H γ P := by
    by_contra! no
    exact miss (Set.eq_univ_of_forall no)
  obtain ⟨X,ψ,size,ne,law⟩ := cutTheoremForSignedGraphs_aux_cut.confine
    (cutTheoremForSignedGraphs_aux_cut.graph H γ P loop) q pack hg ρ
    (cutTheoremForSignedGraphs_aux_cut.missed H γ P loop ρ hρ)
  obtain ⟨K,proper,ok⟩ := cutTheoremForSignedGraphs_aux_cut.result H γ P loop X ψ ne law
  exact ⟨X.toFinset,K,by rwa [← Set.ncard_eq_toFinset_card'],proper,ok⟩

end GroupOptimization.DeltaModularIP
end

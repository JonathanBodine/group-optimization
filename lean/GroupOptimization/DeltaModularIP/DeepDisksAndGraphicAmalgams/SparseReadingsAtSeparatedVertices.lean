import GroupOptimization.DeltaModularIP.DeepDisksAndGraphicAmalgams.DisjointNonsingularBlocks
import GroupOptimization.DeltaModularIP.DeepDisksAndGraphicAmalgams.SparseReadingsAtSeparatedVerticesHelpers
import GroupOptimization.DeltaModularIP.ExtractionAndSwitchingSites
import GroupOptimization.DeltaModularIP.Shared.Clique.SeamRelation

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter GroupSFM.Machine
open scoped Classical

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

variable {G : Graph U E}

open PlaneWall (Sphere)

section

open Shared.Binary

-- Select pivot coordinates, both for the triangle tests and for potentials.
private theorem sparseReadingsAtSeparatedVertices_aux_pivots [Fintype E] (V : Submodule K (E → K)) :
    ∃ S : Set E, S.ncard = finrank K V ∧ proj V S = ⊤ ∧
      ∀ x ∈ V, (∀ e ∈ S, x e = 0) → x = 0 := by
  obtain ⟨S,h,best⟩ := Set.exists_max_image {T : Set E | proj V T = ⊤} Set.ncard
    (Set.toFinite _) ⟨∅,by
      apply top_unique
      intro x _
      exact ⟨0,V.zero_mem,funext fun i ↦ (Set.notMem_empty _ i.2).elim⟩⟩
  change proj V S = ⊤ at h
  have full (x) (hx : x ∈ V) (zero : ∀ e ∈ S, x e = 0) : x = 0 := by
    ext e
    by_contra nz
    change x e ≠ 0 at nz
    have out : e ∉ S := fun he ↦ nz (zero e he)
    have bigger : proj V (insert e S) = ⊤ := by
      apply top_unique
      intro y _
      have mem : (fun i : S ↦ y ⟨i,.inr i.2⟩) ∈ proj V S := h.ge trivial
      obtain ⟨z,hz,eq⟩ := mem
      let c := (y ⟨e,.inl rfl⟩ - z e) / x e
      refine ⟨z + c • x,V.add_mem hz (V.smul_mem c hx),?_⟩
      funext i
      obtain ⟨i,hi⟩ := i
      change z i + c * x i = _
      rcases hi with rfl|hi
      · rw [show c * x i = _ from div_mul_cancel₀ _ nz,add_sub_cancel]
      rw [zero i hi,mul_zero,add_zero]
      exact congrFun eq ⟨i,hi⟩
    have d := best _ bigger
    rw [Set.ncard_insert_of_notMem out] at d
    omega
  refine ⟨S,?_,h,full⟩
  have bot : V ⊓ LinearMap.ker (read K (Subtype.val : S → E)) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact full _ hx.1 fun e he ↦ congrFun (LinearMap.mem_ker.mp hx.2) ⟨e,he⟩
  have dim := finrank_map_add_finrank_inf_ker V (read K (Subtype.val : S → E))
  unfold proj at h
  rw [bot,h,finrank_bot,finrank_top,finrank_pi,add_zero,disjointNonsingularBlocks_aux_card] at dim
  exact dim

private theorem sparseReadingsAtSeparatedVertices_aux_coords {p : ℕ} (V : Submodule K (Fin n → K)) (size : p ≤ finrank K V) :
    ∃ a : Fin p ↪o Fin n, ∀ y : Fin p → K, ∃ x ∈ V, ∀ i, x (a i) = y i := by
  obtain ⟨B,sz,top,_⟩ := sparseReadingsAtSeparatedVertices_aux_pivots V
  obtain ⟨T,sub,card⟩ := Set.exists_subset_card_eq (size.trans_eq sz.symm)
  have h : T.toFinset.card = p := by
    rw [Set.toFinset_card,disjointNonsingularBlocks_aux_card,card]
  let a := T.toFinset.orderEmbOfFin h
  refine ⟨a,?_⟩
  intro y
  let u := extend a y 0
  have mem : (fun i : B ↦ u i.val) ∈ proj V B := top.ge trivial
  obtain ⟨x,hx,same⟩ := mem
  refine ⟨x,hx,fun i ↦ ?_⟩
  have ai : a i ∈ B := sub (Set.mem_toFinset.mp (T.toFinset.orderEmbOfFin_mem h i))
  exact (congrFun same ⟨a i,ai⟩).trans (a.injective.extend_apply y 0 i)

private theorem sparseReadingsAtSeparatedVertices_aux_star (rev : CliqueEdge (n+1) → Bool) (a : Fin (n+1) → K)
    (v : Fin (n+1)) :
    sparseReadingsAtSeparatedVertices_aux_root K rev (((clique _).orient rev).gradient K a) v = a v - a 0 := by
  by_cases h : 0 < v
  · cases hr : rev ⟨(0,v),h⟩ <;>
      simp [sparseReadingsAtSeparatedVertices_aux_root,h,hr,Graph.gradient,Graph.orient,clique,read]
  · have e : v = 0 := le_antisymm (le_of_not_gt h) (Fin.zero_le v)
    simp [sparseReadingsAtSeparatedVertices_aux_root,e]

private theorem sparseReadingsAtSeparatedVertices_aux_gradient (rev : CliqueEdge (n+1) → Bool) (a : Fin (n+1) → K)
    (e : CliqueEdge (n+1)) :
    ((clique _).orient rev).gradient K a e =
      if rev e then a e.val.1 - a e.val.2 else a e.val.2 - a e.val.1 := by
  cases hr : rev e <;> simp [Graph.gradient,Graph.orient,clique,read,hr]

end

section

open Shared.Binary

private theorem sparseReadingsAtSeparatedVertices_aux_root_zero (rev : CliqueEdge (n+1) → Bool)
    (A : Submodule K (Fin (n+1) → K)) (w : CliqueEdge (n+1) → K)
    (pin : ∀ e, (∀ a ∈ A, ((clique _).orient rev).gradient K a e = 0) → w e = 0)
    (v : Fin (n+1)) (hv : ∀ a ∈ A, a v - a 0 = 0) : sparseReadingsAtSeparatedVertices_aux_root K rev w v = 0 := by
  by_cases h : 0 < v
  · have zero := pin ⟨(0,v),h⟩ (by
      intro a ha
      rw [sparseReadingsAtSeparatedVertices_aux_gradient]
      simp [sub_eq_zero.mp (hv a ha)])
    cases hr : rev ⟨(0,v),h⟩ <;> simp [sparseReadingsAtSeparatedVertices_aux_root,h,hr,zero]
  simp [sparseReadingsAtSeparatedVertices_aux_root,h]

-- A basis of the triangular discrepancies has at most b entries.
-- For each selected edge constrain both endpoint potentials to agree
-- with the root. Only two dimensions per triangle are needed.
private theorem sparseReadingsAtSeparatedVertices_aux_triangles (rev : CliqueEdge (n+1) → Bool)
    (Q : Submodule K (CliqueEdge (n+1) → K)) (b : ℕ)
    (close : dist (LinearMap.range (((clique _).orient rev).gradient K)) Q ≤ b) :
    let d := ((clique _).orient rev).gradient K
    ∃ A : Submodule K (Fin (n+1) → K), n+1 ≤ finrank K A + 3*b ∧
      (∀ a ∈ A, d a ∈ Q) ∧ ∀ w ∈ Q,
        (∀ e, (∀ a ∈ A, d a e = 0) → w e = 0) → w ∈ LinearMap.range d := by
  intro d
  let D := LinearMap.id - d.comp (sparseReadingsAtSeparatedVertices_aux_root K rev)
  have sub : LinearMap.range d ≤ LinearMap.ker D := by
    rintro _ ⟨a,rfl⟩
    apply LinearMap.mem_ker.mpr
    change d a - d (sparseReadingsAtSeparatedVertices_aux_root K rev (d a)) = 0
    apply sub_eq_zero.mpr
    funext e
    unfold d
    rw [sparseReadingsAtSeparatedVertices_aux_gradient,sparseReadingsAtSeparatedVertices_aux_gradient,sparseReadingsAtSeparatedVertices_aux_star,sparseReadingsAtSeparatedVertices_aux_star]
    split <;> ring
  obtain ⟨left,right⟩ := (distance_le_iff (LinearMap.range d) Q).mp close
  obtain ⟨S,card,_,detect⟩ := sparseReadingsAtSeparatedVertices_aux_pivots (Q.map D)
  have small : S.ncard ≤ b := by
    have h := finrank_map_add_finrank_inf_ker Q D
    have := Submodule.finrank_mono (show LinearMap.range d ⊓ Q ≤ Q ⊓ LinearMap.ker D
      from le_inf inf_le_right (inf_le_left.trans sub))
    omega
  let U := Q.comap d
  have size : n+1 ≤ finrank K U + b := by
    have le : LinearMap.ker d ≤ U := by
      intro x hx
      exact Submodule.mem_comap.mpr ((LinearMap.mem_ker.mp hx).symm ▸ Q.zero_mem)
    have h := finrank_map_add_finrank_inf_ker (Q.comap d) d
    have image : (Q.comap d).map d = LinearMap.range d ⊓ Q := by
      ext w
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨⟨x,rfl⟩,hx⟩
      rintro ⟨⟨x,rfl⟩,hx⟩
      exact ⟨x,hx,rfl⟩
    rw [image,inf_eq_right.mpr le] at h
    have all := d.finrank_range_add_finrank_ker
    rw [finrank_pi,Fintype.card_fin] at all
    unfold U
    omega
  let ends : S ⊕ S → Fin (n+1) := Sum.elim (fun e ↦ e.val.val.1) (fun e ↦ e.val.val.2)
  let c := read K ends - read K (fun _ : S ⊕ S ↦ (0 : Fin (n+1)))
  let A := U ⊓ LinearMap.ker c
  refine ⟨A,?_,fun _ ha ↦ ha.1,?_⟩
  · have h := finrank_map_add_finrank_inf_ker U c
    have bd := (U.map c).finrank_le
    rw [finrank_pi,Fintype.card_sum,disjointNonsingularBlocks_aux_card] at bd
    unfold A
    omega
  intro w hw pin
  have zero (a) (ha : a ∈ A) (i : S ⊕ S) : a (ends i) - a 0 = 0 :=
    congrFun (LinearMap.mem_ker.mp ha.2) i
  have dw : D w = 0 := by
    apply detect _ ⟨w,hw,rfl⟩
    intro e he
    have pe : w e = 0 := by
      apply pin
      intro a ha
      have x : a e.val.1 = a 0 := sub_eq_zero.mp (zero _ ha (.inl ⟨e,he⟩))
      have y : a e.val.2 = a 0 := sub_eq_zero.mp (zero _ ha (.inr ⟨e,he⟩))
      simp [d,sparseReadingsAtSeparatedVertices_aux_gradient,x,y]
    have x := sparseReadingsAtSeparatedVertices_aux_root_zero rev A w pin e.val.1 fun a ha ↦ zero a ha (.inl ⟨e,he⟩)
    have y := sparseReadingsAtSeparatedVertices_aux_root_zero rev A w pin e.val.2 fun a ha ↦ zero a ha (.inr ⟨e,he⟩)
    change w e - d (sparseReadingsAtSeparatedVertices_aux_root K rev w) e = 0
    simp [d,sparseReadingsAtSeparatedVertices_aux_gradient,x,y,pe]
  exact ⟨sparseReadingsAtSeparatedVertices_aux_root K rev w,(sub_eq_zero.mp (show w - d (sparseReadingsAtSeparatedVertices_aux_root K rev w) = 0 from dw)).symm⟩

end

private theorem sparseReadingsAtSeparatedVertices_aux_subclique {p b : ℕ} (size : p+3*b ≤ n+1)
    (rev : CliqueEdge (n+1) → Bool) (Q : Submodule K (CliqueEdge (n+1) → K))
    (close : dist (LinearMap.range (((clique _).orient rev).gradient K)) Q ≤ b) :
    ∃ r : CliqueEdge p → Bool, Shared.HasMinor Q
      (LinearMap.range (((clique _).orient r).gradient K)) := by
  obtain ⟨A,dim,good,grad⟩ := sparseReadingsAtSeparatedVertices_aux_triangles rev Q b close
  obtain ⟨a,lift⟩ := sparseReadingsAtSeparatedVertices_aux_coords (p := p) A (by omega)
  let f := Shared.Clique.onEdges a
  let d := ((clique _).orient rev).gradient K
  let r := rev ∘ f
  let d' := ((clique _).orient r).gradient K
  let P := {e | ∀ x ∈ A, d x e = 0}
  have readout (x : Fin (n+1) → K) (y : Fin p → K) (eq : ∀ i, x (a i) = y i) :
      d x ∘ f = d' y := by
    funext e
    change d x (f e) = d' y e
    rw [show d x (f e) = _ from sparseReadingsAtSeparatedVertices_aux_gradient rev x (f e)]
    change (if r e then x (a e.val.1) - x (a e.val.2)
      else x (a e.val.2) - x (a e.val.1)) = _
    rw [eq,eq]
    cases hr : r e <;> simp [d',Graph.gradient,Graph.orient,clique,read,hr]
  refine ⟨r,(Shared.Grid.readMinor _ _).mpr
    ⟨P,f,Shared.Clique.onEdges_injective a,?_,?_⟩⟩
  · intro e he
    let y : Fin p → K := Pi.single e.val.1 1
    obtain ⟨x,hx,eq⟩ := lift y
    have zero : d' y e = 0 := (congrFun (readout x y eq) e).symm.trans (he x hx)
    have ne := ne_of_lt e.2
    cases hr : r e <;>
      simp [d',Graph.gradient,Graph.orient,clique,read,hr,y,Pi.single_apply,ne.symm] at zero
  ext w
  rw [Shared.Grid.mem_pinRead]
  constructor
  · rintro ⟨z,hz,hp,rfl⟩
    obtain ⟨x,rfl⟩ := grad z hz hp
    exact ⟨x ∘ a,(readout x _ (fun _ ↦ rfl)).symm⟩
  rintro ⟨y,rfl⟩
  obtain ⟨x,hx,eq⟩ := lift y
  exact ⟨d x,good x hx,fun e he ↦ he x hx,readout x y eq⟩

private theorem sparseReadingsAtSeparatedVertices_aux_exclude [Fintype E] {p b t : ℕ}
    (V W : Submodule K (E → K)) (near : dist V W ≤ b) (none : excludes W p)
    (pos : 0 < t) (size : p+3*b ≤ t) : excludes V t := by
  cases t with
  | zero => omega
  | succ n =>
    intro rev minor
    obtain ⟨Q,hq,d⟩ := Shared.Grid.transferMinor V W _ ((coordinateMinor_iff_hasMinor _ _).mp minor)
    obtain ⟨r,h⟩ := sparseReadingsAtSeparatedVertices_aux_subclique size rev Q (d.trans near)
    exact none r ((coordinateMinor_iff_hasMinor _ _).mpr (hq.trans h))

section

open Set Shared.Grid

-- The labels are retained in pairs of lists. Only the first list, which reads
-- the free potentials, has signs fixed by the orientation of the edges.
private def sparseReadingsAtSeparatedVertices_aux_table [Fintype J] (V : Submodule K (E → K)) (A : Matrix I J K) :=
  ∃ (P : Set E) (f : J ⊕ I ↪ E) (s : J → K), (∀ i, f i ∉ P) ∧
    (∀ j, s j = 1 ∨ s j = -1) ∧
    ∀ w, w ∈ pinRead V P f ↔ ∃ u : J → K,
      (∀ j, w (.inl j) = s j * u j) ∧ ∀ i, w (.inr i) = A i ⬝ᵥ u

private theorem sparseReadingsAtSeparatedVertices_aux_tableSub [Fintype J] [Fintype F] {V : Submodule K (E → K)}
    {A : Matrix I J K} (h : sparseReadingsAtSeparatedVertices_aux_table V A) (a : R ↪ I) (b : F ↪ J) :
    sparseReadingsAtSeparatedVertices_aux_table V (A.submatrix a b) := by
  obtain ⟨P,f,s,off,sign,eq⟩ := h
  let g := Sum.map b a
  let Q := P ∪ (fun j ↦ f (.inl j)) '' (range b)ᶜ
  have zeros (u : J → K) (van : ∀ j ∉ range b, u j = 0) (i : I) :
      A i ⬝ᵥ u = (fun t ↦ A i (b t)) ⬝ᵥ (u ∘ b) := by
    symm
    exact Fintype.sum_of_injective b b.injective _ _
      (fun j hj ↦ by simp [van j hj]) (fun _ ↦ rfl)
  refine ⟨Q,⟨f ∘ g,f.injective.comp (b.injective.sumMap a.injective)⟩,s ∘ b,?_,
    fun j ↦ sign _,?_⟩
  · rintro i (h|⟨j,out,he⟩)
    · exact off _ h
    have same : Sum.inl j = g i := f.injective he
    cases i with
    | inl k => exact out ⟨k,(Sum.inl.inj same).symm⟩
    | inr k => cases same
  intro w
  rw [mem_pinRead]
  constructor
  · rintro ⟨x,hx,hp,rfl⟩
    obtain ⟨u,read,rows⟩ := (eq _).mp (mem_pinRead.mpr
      ⟨x,hx,fun e he ↦ hp e (.inl he),rfl⟩)
    have van (j) (hj : j ∉ range b) : u j = 0 := by
      have z : s j * u j = 0 := (read j).symm.trans (hp _ (.inr ⟨j,hj,rfl⟩))
      rcases sign j with h|h <;> simpa [h] using z
    exact ⟨u ∘ b,fun k ↦ read (b k),fun i ↦ (rows (a i)).trans (zeros u van _)⟩
  rintro ⟨v,read,rows⟩
  let u := Function.extend b v (fun _ ↦ 0)
  have val : u ∘ b = v := funext fun k ↦ b.injective.extend_apply v (fun _ ↦ 0) k
  have van (j) (hj : j ∉ range b) : u j = 0 := by
    exact Function.extend_apply' (f := b) v (fun _ ↦ 0) j hj
  let y := Sum.elim (fun j ↦ s j * u j) (fun i ↦ A i ⬝ᵥ u)
  obtain ⟨x,hx,hp,xy⟩ := mem_pinRead.mp ((eq y).mpr ⟨u,fun _ ↦ rfl,fun _ ↦ rfl⟩)
  refine ⟨x,hx,?_,?_⟩
  · rintro e (he|⟨j,hj,rfl⟩)
    · exact hp e he
    exact (congrFun xy (.inl j)).trans (by simp [y,van j hj])
  change x ∘ (f ∘ g) = w
  rw [← Function.comp_assoc,xy]
  funext k
  cases k with
  | inl j =>
    change s (b j) * (u ∘ b) j = _
    rw [val,read]; rfl
  | inr i =>
    change A (a i) ⬝ᵥ u = _
    rw [zeros u van,val,rows]; rfl

private theorem sparseReadingsAtSeparatedVertices_aux_ratio [Fintype J] {V : Submodule K (E → K)} {A : Matrix I J K}
    (h : sparseReadingsAtSeparatedVertices_aux_table V A) (i : I) (j : J) : A i j ∈ ratios V := by
  let a : Unit ↪ I := ⟨fun _ ↦ i,fun _ _ _ ↦ Subsingleton.elim _ _⟩
  let b : Unit ↪ J := ⟨fun _ ↦ j,fun _ _ _ ↦ Subsingleton.elim _ _⟩
  obtain ⟨P,f,s,off,sign,eq⟩ := sparseReadingsAtSeparatedVertices_aux_tableSub h a b
  let g : Fin 2 → Unit ⊕ Unit := ![.inl (),.inr ()]
  let x : Fin 2 → K := ![s (),A i j]
  have nz : x 0 ≠ 0 := by
    change s () ≠ 0
    rcases sign () with h|h <;> simp [h]
  have non : x ≠ 0 := fun h ↦ nz (congrFun h 0)
  refine ⟨2,K ∙ x,(coordinateMinor_iff_hasMinor _ _).mpr ((readMinor ..).mpr
    ⟨P,f ∘ g,f.injective.comp (show Injective g by decide),fun _ ↦ off _,?_⟩),
    finrank_span_singleton non,x,Submodule.mem_span_singleton_self _,1,0,nz,?_⟩
  · ext w
    rw [mem_pinRead,Submodule.mem_span_singleton]
    constructor
    · rintro ⟨z,hz,pin,rfl⟩
      obtain ⟨u,l,r⟩ := (eq _).mp (mem_pinRead.mpr ⟨z,hz,pin,rfl⟩)
      refine ⟨u (),?_⟩
      funext k
      fin_cases k
      · exact (mul_comm _ _).trans (l ()).symm
      change u () * A i j = (z ∘ f) (.inr ())
      rw [r]
      rw [dotProduct,Fintype.sum_unique]
      exact mul_comm _ _
    rintro ⟨c,rfl⟩
    let y := Sum.elim (fun j ↦ s j * c) (fun _ : Unit ↦ A i j * c)
    obtain ⟨z,hz,pin,zy⟩ := mem_pinRead.mp ((eq y).mpr
      ⟨fun _ ↦ c,fun _ ↦ rfl,fun _ ↦ by rw [dotProduct,Fintype.sum_unique]; rfl⟩)
    refine ⟨z,hz,pin,?_⟩
    rw [← Function.comp_assoc,zy]
    funext k
    fin_cases k <;> exact mul_comm _ _
  change A i j = A i j / s () ∨ A i j = -(A i j / s ())
  rcases sign () with h|h <;> simp [h,div_neg_eq_neg_div]

end

section

open Set Matrix Shared.Grid

private theorem sparseReadingsAtSeparatedVertices_aux_replace {V : Type} [AddCommGroup V] [Module K V] [Fintype I]
    (a b : I → V) (i : I) (same : ∀ j, j ≠ i → a j = b j)
    (ind : LinearIndependent K (fun j ↦ if j = i then a j - b j else a j)) :
    LinearIndependent K a ∨ LinearIndependent K b := by
  let d := fun j ↦ if j = i then a j - b j else a j
  have relation (v : I → V) (off : ∀ j, j ≠ i → v j = a j)
      (dep : ¬ LinearIndependent K v) :
      ∃ c : I → K, c i = 1 ∧ ∑ j, c j • v j = 0 := by
    obtain ⟨c,zero,j,nz⟩ := Fintype.not_linearIndependent_iff.mp dep
    have ci : c i ≠ 0 := by
      intro ci
      have van : ∑ k, c k • d k = 0 := by
        refine Eq.trans (Finset.sum_congr rfl ?_) zero
        intro k _
        by_cases h : k = i
        · simp [h,ci]
        simp [d,h,off k h]
      exact nz (Fintype.linearIndependent_iff.mp ind c van j)
    refine ⟨fun j ↦ (c i)⁻¹ * c j,inv_mul_cancel₀ ci,?_⟩
    simp_rw [mul_smul,← Finset.smul_sum,zero,smul_zero]
  by_contra! fail
  obtain ⟨c,ci,ca⟩ := relation a (fun _ _ ↦ rfl) fail.1
  obtain ⟨e,ei,eb⟩ := relation b (fun j h ↦ (same j h).symm) fail.2
  let r := fun j ↦ if j = i then (1 : K) else c j - e j
  have van : ∑ j, r j • d j = 0 := by
    calc
      _ = ∑ j, (c j • a j - e j • b j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h : j = i
        · simp [r,d,h,ci,ei]
        simp [r,d,h,sub_smul,same j h]
      _ = 0 := by rw [Finset.sum_sub_distrib,ca,eb,sub_zero]
  have := Fintype.linearIndependent_iff.mp ind r van i
  simp [r] at this

private theorem sparseReadingsAtSeparatedVertices_aux_choices {V : Type} [AddCommGroup V] [Module K V] [Fintype I]
    (u v : I → V) (ind : LinearIndependent K (fun i ↦ u i - v i)) :
    ∃ b : I → Bool, LinearIndependent K (fun i ↦ if b i then u i else v i) := by
  let mixed (S : Finset I) (b : I → Bool) :=
    fun i ↦ if i ∈ S then (if b i then u i else v i) else u i - v i
  have choose (S : Finset I) : ∃ b, LinearIndependent K (mixed S b) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ false,by simpa [mixed] using ind⟩
    | @insert i S fresh ih =>
      obtain ⟨b,hb⟩ := ih
      let a := update b i true
      let c := update b i false
      have same (j) (ne : j ≠ i) : mixed (insert i S) a j = mixed (insert i S) c j := by
        simp [mixed,a,c,ne]
      have eq : (fun j ↦ if j = i then mixed (insert i S) a j - mixed (insert i S) c j
          else mixed (insert i S) a j) = mixed S b := by
        funext j
        by_cases ne : j = i
        · simp [ne,mixed,a,c,fresh]
        simp [ne,mixed,a]
      rw [← eq] at hb
      rcases sparseReadingsAtSeparatedVertices_aux_replace _ _ i same hb with ha|hc
      · exact ⟨a,ha⟩
      exact ⟨c,hc⟩
  obtain ⟨b,hb⟩ := choose Finset.univ
  exact ⟨b,by simpa [mixed] using hb⟩

private theorem sparseReadingsAtSeparatedVertices_aux_diagonal [Fintype I] [DecidableEq I] (A : I → I → K) {c : K} (hc : c ≠ 0) :
    ∃ b : I → Bool, LinearIndependent K
      (fun i j ↦ A i j + if b i ∧ i = j then c else 0) := by
  let u (i j) := A i j + if i = j then c else 0
  have ind : LinearIndependent K (fun i ↦ u i - A i) := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw i
    have m := congrFun hw i
    simp [Finset.sum_apply,u,mul_ite,hc] at m
    exact m
  obtain ⟨b,hb⟩ := sparseReadingsAtSeparatedVertices_aux_choices u A ind
  refine ⟨b,?_⟩
  convert hb using 1
  funext i j
  cases b i <;> simp [u]

private theorem sparseReadingsAtSeparatedVertices_aux_bipartite {t : ℕ} {V : Submodule K (E → K)}
    {A : Matrix (Fin t × Fin t) (Fin t ⊕ Fin t) K}
    (table : sparseReadingsAtSeparatedVertices_aux_table V A) (X Y : Fin t → Fin t → K)
    (left : LinearIndependent K X) (right : LinearIndependent K Y)
    (l : ∀ i j k, A (i,j) (.inl k) = X i k)
    (r : ∀ i j k, A (i,j) (.inr k) = Y j k) : ¬ excludes V t := by
  obtain ⟨P,f,s,off,_,eq⟩ := table
  let g (i j) := f (.inr (i,j))
  let Q := P ∪ range (fun i ↦ g i i)
  let get (e : CliqueEdge t) := g e.val.1 e.val.2
  have hg (i j k m) (h : g i j = g k m) : i = k ∧ j = m :=
    Prod.mk.inj (Sum.inr.inj (f.injective h))
  have val (i j) (u : Fin t ⊕ Fin t → K) :
      A (i,j) ⬝ᵥ u = X i ⬝ᵥ (u ∘ Sum.inl) + Y j ⬝ᵥ (u ∘ Sum.inr) := by
    simp only [dotProduct,Fintype.sum_sum_type,l,r,Function.comp_apply]
  intro ex
  apply ex (fun _ ↦ true)
  refine (coordinateMinor_iff_hasMinor _ _).mpr ((readMinor ..).mpr ⟨Q,get,?_,?_,?_⟩)
  · exact fun e d h ↦ Subtype.ext (Prod.ext (hg _ _ _ _ h).1 (hg _ _ _ _ h).2)
  · rintro e (hp|⟨i,hi⟩)
    · exact off _ hp
    obtain ⟨a,b⟩ := hg i i e.val.1 e.val.2 hi
    exact e.property.ne (a.symm.trans b)
  ext w
  rw [mem_pinRead]
  constructor
  · rintro ⟨z,hz,pin,rfl⟩
    obtain ⟨u,_,rows⟩ := (eq _).mp (mem_pinRead.mpr ⟨z,hz,fun _ h ↦ pin _ (.inl h),rfl⟩)
    have neg (i) : Y i ⬝ᵥ (u ∘ Sum.inr) = -(X i ⬝ᵥ (u ∘ Sum.inl)) := by
      apply eq_neg_of_add_eq_zero_right
      rw [← val,← rows]
      exact pin _ (.inr ⟨i,rfl⟩)
    refine ⟨fun i ↦ X i ⬝ᵥ (u ∘ Sum.inl),funext fun e ↦ ?_⟩
    change X e.val.1 ⬝ᵥ _ - X e.val.2 ⬝ᵥ _ = _
    exact ((rows _).trans ((val _ _ _).trans (by rw [neg,sub_eq_add_neg]))).symm
  rintro ⟨y,rfl⟩
  obtain ⟨u,hu⟩ := (show LinearIndependent K (Matrix.of X).row from left).mulVec_surjective y
  obtain ⟨v,hv⟩ := (show LinearIndependent K (Matrix.of Y).row from right).mulVec_surjective (-y)
  let p := Sum.elim u v
  let a := Sum.elim (fun j ↦ s j * p j) (fun i ↦ A i ⬝ᵥ p)
  obtain ⟨z,hz,pin,read⟩ := mem_pinRead.mp ((eq a).mpr ⟨p,fun _ ↦ rfl,fun _ ↦ rfl⟩)
  have getVal (i j) : z (g i j) = y i - y j := by
    refine (congrFun read (.inr (i,j))).trans ((val i j p).trans ?_)
    exact congrArg₂ (· + ·) (congrFun hu i) (congrFun hv j)
      |>.trans (sub_eq_add_neg _ _).symm
  refine ⟨z,hz,?_,funext fun e ↦ getVal _ _⟩
  rintro e (he|⟨i,rfl⟩)
  · exact pin _ he
  exact (getVal _ _).trans (sub_self _)

end

section

open Finset

private theorem sparseReadingsAtSeparatedVertices_aux_sample {C : Type} [Fintype C] [Nonempty C] (m : ℕ)
    (f : Fin (Fintype.card C * m) → C) :
    ∃ a : Fin m ↪ Fin (Fintype.card C * m), ∃ c, ∀ i, f (a i) = c := by
  have size : (univ : Finset C).card * m ≤
      (univ : Finset (Fin (Fintype.card C * m))).card := by simp
  obtain ⟨c,_,large⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := f) (fun _ _ ↦ mem_univ _) univ_nonempty size
  obtain ⟨S,sub,num⟩ := exists_subset_card_eq large
  exact ⟨(S.orderEmbOfFin num).toEmbedding,c,
    fun i ↦ (mem_filter.mp (sub (S.orderEmbOfFin_mem num i))).2⟩

private def sparseReadingsAtSeparatedVertices_aux_side (ω t : ℕ) := Fintype.card (Fin t → Fin t → Fin ω) * t

private theorem sparseReadingsAtSeparatedVertices_aux_large {ω t : ℕ} (hω : 0 < ω) (ht : 0 < t) :
    0 < sparseReadingsAtSeparatedVertices_aux_side ω t := by
  let _ : NeZero ω := ⟨hω.ne'⟩
  exact Nat.mul_pos Fintype.card_pos ht

private def sparseReadingsAtSeparatedVertices_aux_switch {p q : ℕ} (A : Matrix (Fin p × Fin q) (Fin p ⊕ Fin q) K)
    (c d : K) (u : Fin p → Bool) (v : Fin q → Bool) :
    Matrix (Fin p × Fin q) (Fin p ⊕ Fin q) K :=
  Matrix.of fun e k ↦ A e k + if u e.1 ∧ Sum.inl e.1 = k then c else
    if v e.2 ∧ Sum.inr e.2 = k then d else 0

-- First stabilize the left coefficients as the right index varies, then
-- the remaining right coefficients as the left index varies.
private theorem sparseReadingsAtSeparatedVertices_aux_rectangle {ω t : ℕ} (hω : 0 < ω) {V : Submodule K (E → K)}
    (fin : (ratios V).Finite) (card : (ratios V).ncard ≤ ω)
    (p q : ℕ) (hp : p = sparseReadingsAtSeparatedVertices_aux_side ω t)
    (hq : q = Fintype.card (Fin p → Fin p → Fin ω) * t)
    (A : Matrix (Fin p × Fin q) (Fin p ⊕ Fin q) K) {c d : K} (hc : c ≠ 0) (hd : d ≠ 0)
    (moves : ∀ u v, sparseReadingsAtSeparatedVertices_aux_table V (sparseReadingsAtSeparatedVertices_aux_switch A c d u v)) : ¬ excludes V t := by
  let _ : NeZero ω := ⟨hω.ne'⟩
  let _ := fin.fintype
  obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (ratios V) ≤ Fintype.card (Fin ω) by
      rw [disjointNonsingularBlocks_aux_card,Fintype.card_fin]; exact card)
  have base : sparseReadingsAtSeparatedVertices_aux_table V A := by
    have h := moves (fun _ ↦ false) (fun _ ↦ false)
    simp [sparseReadingsAtSeparatedVertices_aux_switch] at h
    exact h
  let f (i j) := code ⟨A i j,sparseReadingsAtSeparatedVertices_aux_ratio base _ _⟩
  have same (i j l m) (h : f i j = f l m) : A i j = A l m := congrArg Subtype.val (code.injective h)
  subst q
  obtain ⟨b,F,left⟩ := sparseReadingsAtSeparatedVertices_aux_sample t (fun j i l ↦ f (i,j) (.inl l))
  subst p
  obtain ⟨a,H,right⟩ := sparseReadingsAtSeparatedVertices_aux_sample t (C := Fin t → Fin t → Fin ω)
    (fun i j l ↦ f (i,b j) (.inr (b l)))
  by_cases empty : IsEmpty (Fin t)
  · intro ex
    have small := sparseReadingsAtSeparatedVertices_aux_tableSub base (a.prodMap b) (a.sumMap b)
    exact sparseReadingsAtSeparatedVertices_aux_bipartite small (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (linearIndependent_empty_type) (linearIndependent_empty_type)
      (fun i ↦ isEmptyElim i) (fun i ↦ isEmptyElim i) ex
  let _ := not_isEmpty_iff.mp empty
  let j₀ : Fin t := Classical.arbitrary _
  let X (i k) := A (a i,b j₀) (.inl (a k))
  let Y (j k) := A (a j₀,b j) (.inr (b k))
  obtain ⟨u,hu⟩ := sparseReadingsAtSeparatedVertices_aux_diagonal X hc
  obtain ⟨v,hv⟩ := sparseReadingsAtSeparatedVertices_aux_diagonal Y hd
  have tab := moves (Function.extend a u (fun _ ↦ false)) (Function.extend b v (fun _ ↦ false))
  apply sparseReadingsAtSeparatedVertices_aux_bipartite (sparseReadingsAtSeparatedVertices_aux_tableSub tab (a.prodMap b) (a.sumMap b)) _ _ hu hv
  · intro i j k
    have eq : A (a i,b j) (.inl (a k)) = X i k := same _ _ _ _
      (congrFun (congrFun ((left j).trans (left j₀).symm) (a i)) (a k))
    change sparseReadingsAtSeparatedVertices_aux_switch _ _ _ _ _ (a i,b j) (.inl (a k)) = _
    simp [sparseReadingsAtSeparatedVertices_aux_switch,a.injective.eq_iff]
    exact congrArg₂ (· + ·) eq (congrArg (fun t : Bool ↦ if t ∧ i = k then c else 0)
      (a.injective.extend_apply u (fun _ ↦ false) i))
  intro i j k
  have eq : A (a i,b j) (.inr (b k)) = Y j k := same _ _ _ _
    (congrFun (congrFun ((right i).trans (right j₀).symm) j) k)
  change sparseReadingsAtSeparatedVertices_aux_switch _ _ _ _ _ (a i,b j) (.inr (b k)) = _
  simp [sparseReadingsAtSeparatedVertices_aux_switch,b.injective.eq_iff]
  exact congrArg₂ (· + ·) eq (congrArg (fun t : Bool ↦ if t ∧ j = k then d else 0)
    (b.injective.extend_apply v (fun _ ↦ false) j))

end

section

private def sparseReadingsAtSeparatedVertices_aux_mobile (V : Submodule K (E → K)) (A : Matrix I U K) (h : ℕ) :=
  ∀ {R J : Type} [Fintype R] [Fintype J], Fintype.card R ≤ h → ∀ (x : R ↪ U) (g : R → J),
    Surjective g → ∃ Z : Matrix I J K, ∀ b : R → Bool,
      sparseReadingsAtSeparatedVertices_aux_table V (Matrix.of fun i j ↦ Z i j +
        ∑ r, if b r ∧ g r = j then A i (x r) else 0)

private theorem sparseReadingsAtSeparatedVertices_aux_entries {V : Submodule K (E → K)} {A : Matrix I U K}
    {ω : ℕ} (fin : (ratios V).Finite) (card : (ratios V).ncard ≤ ω)
    (mob : sparseReadingsAtSeparatedVertices_aux_mobile V A h) (pos : 1 ≤ h) :
    (Set.range (fun p : I × U ↦ A p.1 p.2)).ncard ≤ ω*ω := by
  let D := ratios V ×ˢ ratios V
  have sub : Set.range (fun p : I × U ↦ A p.1 p.2) ⊆ (fun p : K × K ↦ p.1 - p.2) '' D := by
    rintro _ ⟨⟨i,x⟩,rfl⟩
    let e : Unit ↪ U := ⟨fun _ ↦ x,fun _ _ _ ↦ Subsingleton.elim _ _⟩
    obtain ⟨Z,m⟩ := mob (R := Unit) (by simpa using pos) e id surjective_id
    have yes := sparseReadingsAtSeparatedVertices_aux_ratio (m (fun _ ↦ true)) i ()
    have no := sparseReadingsAtSeparatedVertices_aux_ratio (m (fun _ ↦ false)) i ()
    simp only [Matrix.of_apply,Fintype.sum_unique,id_eq, Bool.false_eq_true,and_self,
      false_and,ite_true,ite_false,add_zero] at yes no
    exact ⟨(Z i () + A i x,Z i ()),⟨yes,no⟩,add_sub_cancel_left _ _⟩
  have fd : D.Finite := fin.prod fin
  refine (Set.ncard_le_ncard sub (fd.image _)).trans ((Set.ncard_image_le fd).trans ?_)
  rw [Set.ncard_prod]
  exact Nat.mul_le_mul card card

-- Each pair has exactly one site on its branch. Subtract the table with
-- every second site selected to express the changes as column differences.
private theorem sparseReadingsAtSeparatedVertices_aux_exchange {V : Submodule K (E → K)} {A : Matrix I U K}
    (mob : sparseReadingsAtSeparatedVertices_aux_mobile V A h) [Fintype R] [Fintype J]
    (size : Fintype.card (R × Bool) ≤ h) (x : R × Bool ↪ U) (g : R → J)
    (onto : Surjective g) :
    ∃ Z : Matrix I J K, ∀ b : R → Bool, sparseReadingsAtSeparatedVertices_aux_table V (Matrix.of fun i j ↦ Z i j +
      ∑ r, if b r ∧ g r = j then A i (x (r,false)) - A i (x (r,true)) else 0) := by
  obtain ⟨M,t⟩ := mob size x (g ∘ Prod.fst) (onto.comp (fun r ↦ ⟨(r,false),rfl⟩))
  let Z := Matrix.of fun i j ↦ M i j + ∑ r, if g r = j then A i (x (r,true)) else 0
  refine ⟨Z,fun b ↦ ?_⟩
  have ht := t (fun p ↦ if b p.1 then !p.2 else p.2)
  convert ht using 1
  ext i j
  simp only [Matrix.of_apply,Z,add_assoc,Fintype.sum_prod_type,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  by_cases eq : g r = j <;> cases b r <;> simp [eq]

private theorem sparseReadingsAtSeparatedVertices_aux_force {V : Submodule K (E → K)} {A : Matrix I U K}
    {ω t p q : ℕ} (hω : 0 < ω) (fin : (ratios V).Finite) (card : (ratios V).ncard ≤ ω)
    (hp : p = sparseReadingsAtSeparatedVertices_aux_side ω t) (hq : q = Fintype.card (Fin p → Fin p → Fin ω) * t)
    (lp : 0 < p) (lq : 0 < q)
    (mob : sparseReadingsAtSeparatedVertices_aux_mobile V A h) (size : 4*(p*q) ≤ h)
    (a : Fin p × Fin q ↪ I) (x y : (Fin p × Fin q) × Bool ↪ U)
    (apart : ∀ i j, x i ≠ y j)
    {c d : K} (hc : c ≠ 0) (hd : d ≠ 0)
    (l : ∀ i j, A (a i) (x (j,false)) - A (a i) (x (j,true)) = if i = j then c else 0)
    (r : ∀ i j, A (a i) (y (j,false)) - A (a i) (y (j,true)) = if i = j then d else 0) :
    ¬ excludes V t := by
  let L := Fin p × Fin q
  let f (s : (L ⊕ L) × Bool) := Sum.elim (fun i ↦ x (i,s.2)) (fun i ↦ y (i,s.2)) s.1
  let g : L ⊕ L → Fin p ⊕ Fin q := Sum.map Prod.fst Prod.snd
  have inj : Injective f := by
    rintro ⟨(i|i),b⟩ ⟨(j|j),k⟩ he
    · exact congrArg (Prod.map (Sum.inl : L → L ⊕ L) id) (x.injective he)
    · exact (apart _ _ he).elim
    · exact (apart _ _ (Eq.symm he)).elim
    exact congrArg (Prod.map (Sum.inr : L → L ⊕ L) id) (y.injective he)
  have onto : Surjective g := by
    rintro (i|j)
    · exact ⟨.inl (i,⟨0,lq⟩),rfl⟩
    exact ⟨.inr (⟨0,lp⟩,j),rfl⟩
  have num : Fintype.card ((L ⊕ L) × Bool) ≤ h := by
    simp only [L,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_bool]
    omega
  obtain ⟨Z,tab⟩ := sparseReadingsAtSeparatedVertices_aux_exchange mob num ⟨f,inj⟩ g onto
  apply sparseReadingsAtSeparatedVertices_aux_rectangle hω fin card p q hp hq (Z.submatrix a id) hc hd
  intro u v
  have good := sparseReadingsAtSeparatedVertices_aux_tableSub (tab (Sum.elim (u ∘ Prod.fst) (v ∘ Prod.snd))) a
    (Function.Embedding.refl _)
  convert good using 1
  ext i j
  simp only [sparseReadingsAtSeparatedVertices_aux_switch,Matrix.of_apply,Matrix.submatrix_apply,Function.Embedding.refl_apply,
    id_eq,Fintype.sum_sum_type,f,g,Sum.elim_inl,Sum.elim_inr,Sum.map_inl,Sum.map_inr,
    Function.comp_apply,Function.Embedding.coeFn_mk,l,r]
  congr 1
  rw [Finset.sum_eq_single i,Finset.sum_eq_single i]
  · cases j <;> simp
  · intro k _ ne
    simp [Ne.symm ne]
  · simp
  · intro k _ ne
    simp [Ne.symm ne]
  · simp

end

section

open Set

private theorem sparseReadingsAtSeparatedVertices_aux_extract {m ω : ℕ} (hm : 1 ≤ m) (hw : 2 ≤ ω) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ {K I U F R : Type} [Field K] [Fintype I] [Fintype U] [Fintype F]
      [Fintype R] (A : Matrix I U K) (f : F → U) (a : R ↪ I),
      (Set.range (fun p : I × U ↦ A p.1 p.2)).ncard ≤ ω →
      Injective (fun i j ↦ A (a i) (f j)) → k ≤ Fintype.card R →
      ∃ (b : Fin m ↪ R) (x : Fin m × Bool ↪ F) (c : K), c ≠ 0 ∧
        ∀ i j, A (a (b i)) (f (x (j,false))) - A (a (b i)) (f (x (j,true))) =
          if i = j then c else 0 := by
  obtain ⟨k,hk⟩ := RegularPatches.regularPatchExtraction ω m hw hm
  refine ⟨k+1,by omega,?_⟩
  intro K I U F R _ _ _ _ _ A f a small inj big
  apply hk K R F (A.submatrix a f)
  · exact (Set.ncard_le_ncard (fun _ h ↦ by
      obtain ⟨⟨i,j⟩,rfl⟩ := h
      exact ⟨(a i,f j),rfl⟩) (Set.finite_range (fun p : I × U ↦ A p.1 p.2))).trans small
  rw [Set.ncard_range_of_injective (show Injective (A.submatrix a f).row from inj),
    Nat.card_eq_fintype_card]
  omega

private def sparseReadingsAtSeparatedVertices_aux_bound (t ω h k : ℕ) :=
  ∀ {K E I U : Type} [Field K] [Fintype I] [Fintype U] (V : Submodule K (E → K))
    (A : Matrix I U K), (ratios V).Finite → (ratios V).ncard ≤ ω → excludes V t →
    sparseReadingsAtSeparatedVertices_aux_mobile V A h → ∀ {R X Y : Type} [Fintype R] [Fintype X] [Fintype Y]
      (a : R ↪ I) (x : X ↪ U) (y : Y ↪ U), (∀ i j, x i ≠ y j) →
      Injective (fun i j ↦ A (a i) (x j)) → Injective (fun i j ↦ A (a i) (y j)) →
      Fintype.card R ≤ k

private theorem sparseReadingsAtSeparatedVertices_aux_inside (t ω : ℕ) (ht : 1 ≤ t) (hw : 2 ≤ ω) :
    ∃ h k, ω ≤ h ∧ 1 ≤ k ∧ sparseReadingsAtSeparatedVertices_aux_bound t ω h k := by
  let p := sparseReadingsAtSeparatedVertices_aux_side ω t
  let q := Fintype.card (Fin p → Fin p → Fin ω) * t
  have hp : 0 < p := sparseReadingsAtSeparatedVertices_aux_large (by omega) ht
  have hq : 0 < q := by
    let _ : NeZero ω := ⟨by omega⟩
    exact Nat.mul_pos Fintype.card_pos ht
  have size : 2 ≤ ω*ω := by nlinarith
  obtain ⟨r,hr,small⟩ := sparseReadingsAtSeparatedVertices_aux_extract (Nat.mul_pos hp hq) size
  obtain ⟨k,hk,large⟩ := sparseReadingsAtSeparatedVertices_aux_extract hr size
  let h := ω + 4*(p*q)
  refine ⟨h,k,by omega,hk,?_⟩
  intro K E I U _ _ _ V A fin card ex mob R X Y _ _ _ a x y dis ix iy
  by_contra! big
  have few := sparseReadingsAtSeparatedVertices_aux_entries fin card mob (by omega)
  obtain ⟨b,l,c,hc,left⟩ := large A x a few ix big.le
  obtain ⟨d,s,e,he,right⟩ := small A y (b.trans a) few (iy.comp b.injective)
    (by rw [Fintype.card_fin])
  let m := Fintype.equivFinOfCardEq (α := Fin p × Fin q)
    (show Fintype.card (Fin p × Fin q) = p*q by rw [Fintype.card_prod,
      Fintype.card_fin,Fintype.card_fin])
  let f := m.toEmbedding.trans d
  let row := f.trans (b.trans a)
  let L := (f.prodMap (Embedding.refl Bool)).trans (l.trans x)
  let M := (m.toEmbedding.prodMap (Embedding.refl Bool)).trans (s.trans y)
  apply sparseReadingsAtSeparatedVertices_aux_force (by omega : 0 < ω) fin card (t := t) (p := p) (q := q)
    rfl rfl hp hq mob (by omega) row L M (fun _ _ ↦ dis _ _) hc he _ _ ex
  · intro i j
    exact (left (f i) (f j)).trans (by simp only [f.injective.eq_iff])
  intro i j
  exact (right (m i) (m j)).trans (by simp only [m.injective.eq_iff])

end

section

open Set

private theorem sparseReadingsAtSeparatedVertices_aux_rank [Fintype I] [Fintype U] {t ω k : ℕ}
    (bound : sparseReadingsAtSeparatedVertices_aux_bound t ω h k) (V : Submodule K (E → K)) (A : Matrix I U K)
    (fin : (ratios V).Finite) (card : (ratios V).ncard ≤ ω) (ex : excludes V t)
    (mob : sparseReadingsAtSeparatedVertices_aux_mobile V A h) :
    ∃ M : Matrix I U K, M.rank ≤ 3*k ∧ ∀ i, (support ((A+M) i)).ncard ≤ 1 := by
  have size : witnessSize A 2 ≤ k := by
    apply csSup_le'
    rintro _ ⟨R,C,rfl,dis,ns⟩
    let a : ↥R ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
    let b (i) : ↥(C i) ↪ U := ⟨Subtype.val,Subtype.val_injective⟩
    have inj (i) : Injective (fun j l ↦ A (a j) (b i l)) := by
      let D := A.submatrix a (b i)
      have li : LinearIndependent K D.row := by
        apply linearIndependent_iff_card_eq_finrank_span.mpr
        rw [Set.finrank,← Matrix.rank_eq_finrank_span_row,disjointNonsingularBlocks_aux_card]
        exact (ns i).2.symm
      exact li.injective
    rw [← disjointNonsingularBlocks_aux_card R]
    exact bound V A fin card ex mob a (b 0) (b 1) (by
      intro i j eq
      have e : i.val = j.val := eq
      exact disjoint_left.mp (dis (by decide : (0 : Fin 2) ≠ 1)) i.property
        (e.symm ▸ j.property)) (inj _) (inj _)
  have non : {ρ | ∃ B : Matrix I U K, (∀ i, (support (B i)).ncard < 2) ∧ (A-B).rank = ρ}.Nonempty :=
    ⟨_,0,fun i ↦ by change (support (0 : U → K)).ncard < 2; simp,rfl⟩
  obtain ⟨B,few,cost⟩ := Nat.sInf_mem non
  change (A-B).rank = sparseRank A 2 at cost
  refine ⟨-(A-B),?_,?_⟩
  · rw [← neg_one_smul K (A-B),Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr one_ne_zero)),cost]
    exact (disjointNonsingularBlocks A 2 (by decide)).2.trans (Nat.mul_le_mul_left 3 size)
  rw [← sub_eq_add_neg,sub_sub_cancel]
  exact fun i ↦ Nat.le_of_lt_succ (few i)

end

section

open Set

private theorem sparseReadingsAtSeparatedVertices_aux_growth [CharZero K] [Fintype R] (w : R → K)
    (nz : ∀ i, w i ≠ 0) {D : Set K} (fd : D.Finite)
    (all : ∀ b : R → Bool, (∑ r, if b r then w r else 0) ∈ D) :
    Fintype.card R < D.ncard := by
  let B (s : Finset R) := (fun t : Finset R ↦ ∑ i ∈ t, w i) '' {t | t ⊆ s}
  have fin (s) : (B s).Finite := (Set.toFinite _).image _
  have base (s) : 0 ∈ B s := ⟨∅,Finset.empty_subset _,Finset.sum_empty⟩
  have more (s : Finset R) : s.card < (B s).ncard := by
    induction s using Finset.induction_on with
    | empty => exact ncard_pos (fin _) |>.mpr ⟨_,base _⟩
    | @insert i s hi ih =>
      have sub : B s ⊆ B (insert i s) :=
        image_mono (fun t h ↦ Finset.Subset.trans h (Finset.subset_insert i _))
      have strict : B s ⊂ B (insert i s) := by
        refine ⟨sub,fun back ↦ ?_⟩
        have closed (x) (hx : x ∈ B s) : w i + x ∈ B s := by
          obtain ⟨t,ht,rfl⟩ := hx
          exact back ⟨insert i t,Finset.insert_subset_insert i ht,
            Finset.sum_insert (fun h ↦ hi (ht h))⟩
        have many (n : ℕ) : (n : K) * w i ∈ B s := by
          induction n with
          | zero => simpa using base s
          | succ n ih => simpa [add_mul,add_comm] using closed _ ih
        exact (Set.infinite_range_of_injective (f := fun n : ℕ ↦ (n : K) * w i)
          (fun _ _ eq ↦ Nat.cast_injective (mul_right_cancel₀ (nz i) eq)))
          ((fin s).subset (range_subset_iff.mpr many))
      rw [Finset.card_insert_of_notMem hi]
      exact lt_of_le_of_lt ih (ncard_lt_ncard strict (fin _))
  refine (more Finset.univ).trans_le (ncard_le_ncard ?_ fd)
  rintro _ ⟨t,_,rfl⟩
  simpa [← Finset.sum_filter] using all (fun i ↦ decide (i ∈ t))

private theorem sparseReadingsAtSeparatedVertices_aux_light [CharZero K] [Fintype U] {V : Submodule K (E → K)}
    {A : Matrix I U K} {ω : ℕ} (pos : 1 ≤ ω) (fin : (ratios V).Finite)
    (card : (ratios V).ncard ≤ ω) (mob : sparseReadingsAtSeparatedVertices_aux_mobile V A h) (big : ω ≤ h) (i : I) :
    (support (A i)).ncard < ω := by
  by_contra! rich
  obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin ω) ≤ Fintype.card (support (A i)) by
      rw [disjointNonsingularBlocks_aux_card,Fintype.card_fin]; exact rich)
  let e : Fin ω ↪ U := x.trans ⟨Subtype.val,Subtype.val_injective⟩
  have onto : Surjective (fun _ : Fin ω ↦ ()) := fun _ ↦ ⟨⟨0,pos⟩,Subsingleton.elim ..⟩
  obtain ⟨Z,ok⟩ := mob (by rw [Fintype.card_fin]; exact big) e _ onto
  let D := (fun c ↦ c - Z i ()) '' ratios V
  have count : D.ncard ≤ ω := (ncard_image_le fin).trans card
  have strict : Fintype.card (Fin ω) < D.ncard := by
    apply sparseReadingsAtSeparatedVertices_aux_growth (fun r ↦ A i (e r)) (fun r ↦ (x r).property) (fin.image _)
    intro b
    refine ⟨_,sparseReadingsAtSeparatedVertices_aux_ratio (ok b) i (),?_⟩
    simp
  rw [Fintype.card_fin] at strict
  omega

private theorem sparseReadingsAtSeparatedVertices_aux_cover [Fintype I] [Fintype U] (A : Matrix I U K)
    {k : ℕ} (small : ∀ i, (support (A i)).ncard ≤ k) :
    ∃ D : Set U, D.ncard ≤ k*A.rank ∧ ∀ i, support (A i) ⊆ D := by
  obtain ⟨J,j,inj,span,li⟩ := exists_linearIndependent' K A.row
  let _ := Finite.of_injective j inj
  let _ := Fintype.ofFinite J
  let D := fun a ↦ support (A (j a))
  refine ⟨⋃ a, D a,?_,?_⟩
  · rw [Matrix.rank_eq_finrank_span_row,← span,finrank_span_eq_card li,mul_comm]
    refine (ncard_iUnion_le_of_fintype D).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun a _ ↦ small (j a))
  intro i u hu
  by_contra out
  have sub : Submodule.span K (Set.range (A.row ∘ j)) ≤
      LinearMap.ker (LinearMap.proj u : (U → K) →ₗ[K] K) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact LinearMap.mem_ker.mpr (show A (j a) u = 0 from
      by_contra fun h ↦ out (Set.mem_iUnion.mpr ⟨a,h⟩))
  rw [span] at sub
  exact hu (LinearMap.mem_ker.mp (sub (Submodule.subset_span (mem_range_self i))))

end

section

open Set

private theorem sparseReadingsAtSeparatedVertices_aux_sparse [Fintype I] {t ω k : ℕ}
    (bound : sparseReadingsAtSeparatedVertices_aux_bound t ω h k) (hw : 1 ≤ ω) (big : ω ≤ h)
    {V : Submodule K (E → K)} (A : Matrix I (GridPoint n) K)
    (fin : (ratios V).Finite) (card : (ratios V).ncard ≤ ω) (ex : excludes V t)
    (S : Set (GridPoint n)) (mob : sparseReadingsAtSeparatedVertices_aux_mobile V (A.submatrix id (Subtype.val : S → _)) h)
    {l : ℕ} (room : ω*(3*k) ≤ l) : sparseOn A S l := by
  let B := A.submatrix id (Subtype.val : S → _)
  obtain ⟨M,rank,few⟩ := sparseReadingsAtSeparatedVertices_aux_rank bound V B fin card ex mob
  have room' := Nat.le_trans (Nat.le_mul_of_pos_left (3*k) hw) room
  refine ⟨⟨M,rank.trans room',few⟩,?_⟩
  intro char
  have small (i) : (support (M i)).ncard ≤ ω := by
    have sub : support (M i) ⊆ support (B i) ∪ support ((B+M) i) := by
      intro j nz
      by_cases z : B i j = 0
      · exact .inr (show B i j + M i j ≠ 0 by rw [z,zero_add]; exact nz)
      exact .inl z
    have lt : (support (B i)).ncard < ω := sparseReadingsAtSeparatedVertices_aux_light hw fin card mob big i
    exact (ncard_le_ncard sub).trans ((ncard_union_le _ _).trans
      ((Nat.add_le_add_left (few i) _).trans lt))
  obtain ⟨D,size,cover⟩ := sparseReadingsAtSeparatedVertices_aux_cover M small
  refine ⟨Subtype.val '' D,Set.image_subset_range .. |>.trans (by simp),
    (ncard_image_le D.toFinite).trans (size.trans ((Nat.mul_le_mul_left ω rank).trans room)),fun i ↦ ?_⟩
  have sub : support (A i) ∩ (S \ (Subtype.val '' D)) ⊆
      Subtype.val '' support ((B+M) i) := by
    rintro j ⟨nz,hj,out⟩
    let u : S := ⟨j,hj⟩
    have zero : M i u = 0 := by_contra fun ne ↦ out ⟨u,cover i ne,rfl⟩
    exact ⟨u,show B i u + M i u ≠ 0 by rw [zero,add_zero]; exact nz,rfl⟩
  exact (ncard_le_ncard sub).trans ((ncard_image_le (Set.toFinite _)).trans (few i))

private def sparseReadingsAtSeparatedVertices_aux_values (u : J → K) (j : Option J) : K := j.elim 0 u

private def sparseReadingsAtSeparatedVertices_aux_group [Fintype U] (A : Matrix I U K) (f : U → Option J) :
    Matrix I J K := Matrix.of fun i j ↦ ∑ v, if f v = some j then A i v else 0

private theorem sparseReadingsAtSeparatedVertices_aux_eval [Fintype U] [Fintype J] (A : Matrix I U K) (f : U → Option J)
    (u : J → K) (i : I) :
    sparseReadingsAtSeparatedVertices_aux_group A f i ⬝ᵥ u = A i ⬝ᵥ (sparseReadingsAtSeparatedVertices_aux_values u ∘ f) := by
  simp only [dotProduct,sparseReadingsAtSeparatedVertices_aux_group,Matrix.of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  cases h : f v with
  | none => simp [h,sparseReadingsAtSeparatedVertices_aux_values]
  | some j => simp [h,sparseReadingsAtSeparatedVertices_aux_values,ite_mul]

private def sparseReadingsAtSeparatedVertices_aux_fan (G : Graph U E) (f : U → Option J) :=
  Surjective f ∧
    (∀ w : U → Prop, (∀ e, f (G.tail e) = f (G.head e) → w (G.tail e) = w (G.head e)) →
      ∀ u v, f u = f v → w u = w v) ∧
    ∀ j, ∃ e, (f (G.tail e) = none ∧ f (G.head e) = some j) ∨
      (f (G.tail e) = some j ∧ f (G.head e) = none)

private theorem sparseReadingsAtSeparatedVertices_aux_flat (f : U → Option J) (good : sparseReadingsAtSeparatedVertices_aux_fan G f)
    (a : U → K) (eq : ∀ e, f (G.tail e) = f (G.head e) → a (G.head e) - a (G.tail e) = 0) :
    ∃ (c : K) (u : J → K), ∀ v, a v = sparseReadingsAtSeparatedVertices_aux_values u (f v) + c := by
  choose p hp using good.1
  have step (v w) (h : f v = f w) : a v = a w := by
    have same := good.2.1 (fun x ↦ a v = a x) (fun e he ↦
      congrArg (a v = ·) (sub_eq_zero.mp (eq e he)).symm) _ _ h
    exact same.mp rfl
  refine ⟨a (p none),fun j ↦ a (p (some j)) - a (p none),?_⟩
  intro v
  have h := step v (p (f v)) (hp _).symm
  cases k : f v <;> rw [k] at h <;> simpa [sparseReadingsAtSeparatedVertices_aux_values] using h

private theorem sparseReadingsAtSeparatedVertices_aux_starTable [Fintype J] (A : Matrix I (GridPoint n) K)
    (rev : GridEdge n → Bool) (zero : ∀ i, ∑ j, A i j = 0)
    (f : GridPoint n → Option J) (star : sparseReadingsAtSeparatedVertices_aux_fan ((grid n).orient rev) f) :
    sparseReadingsAtSeparatedVertices_aux_table (gridReadings A rev) (sparseReadingsAtSeparatedVertices_aux_group A f) := by
  let H := (grid n).orient rev
  let P : Set (GridEdge n ⊕ I) := Sum.inl '' {e | f (H.tail e) = f (H.head e)}
  choose e he using star.2.2
  have inj : Injective e := by
    intro i j h
    have t := he i
    rw [h] at t
    rcases t with ⟨a,b⟩|⟨a,b⟩ <;> rcases he j with ⟨c,d⟩|⟨c,d⟩ <;> grind
  let l := Sum.map e (id : I → I)
  let s (j) : K := if f (H.head (e j)) = some j then 1 else -1
  have get (j) (u : J → K) (c : K) :
      (sparseReadingsAtSeparatedVertices_aux_values u (f (H.head (e j))) + c) - (sparseReadingsAtSeparatedVertices_aux_values u (f (H.tail (e j))) + c) =
        s j * u j := by
    rcases he j with ⟨x,y⟩|⟨x,y⟩ <;> simp [s,H,x,y,sparseReadingsAtSeparatedVertices_aux_values]
  refine ⟨P,⟨l,inj.sumMap injective_id⟩,s,?_,fun j ↦ by unfold s; split <;> simp,?_⟩
  · rintro (j|i) ⟨k,h,hk⟩
    · have cut : f (H.tail k) = f (H.head k) := h
      rw [show k = e j from Sum.inl.inj hk] at cut
      replace h := cut
      rcases he j with ⟨x,y⟩|⟨x,y⟩ <;> simp [H,x,y] at h
    cases hk
  intro w
  rw [Shared.Grid.mem_pinRead]
  constructor
  · rintro ⟨_,⟨a,rfl⟩,pin,rfl⟩
    obtain ⟨c,u,h⟩ := sparseReadingsAtSeparatedVertices_aux_flat f star a (fun i hi ↦ pin _ ⟨i,hi,rfl⟩)
    refine ⟨u,fun j ↦ ?_,fun i ↦ ?_⟩
    · change a (H.head (e j)) - a (H.tail (e j)) = _
      rw [h,h,get]
    change A i ⬝ᵥ a = _
    rw [sparseReadingsAtSeparatedVertices_aux_eval]
    simp only [dotProduct,h,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,zero,
      zero_mul,add_zero,Function.comp_apply]
  rintro ⟨u,contact,rows⟩
  let a := sparseReadingsAtSeparatedVertices_aux_values u ∘ f
  refine ⟨_,⟨a,rfl⟩,?_,?_⟩
  · rintro _ ⟨i,h,rfl⟩
    change f (H.tail i) = f (H.head i) at h
    change a (H.head i) - a (H.tail i) = 0
    simp [a,h]
  funext p
  cases p with
  | inl j =>
    change a (H.head (e j)) - a (H.tail (e j)) = _
    rw [contact]
    simpa only [a,Function.comp_apply,add_zero] using get j u 0
  | inr i => exact (sparseReadingsAtSeparatedVertices_aux_eval A f u i).symm.trans (rows i).symm

end

section

open Set
local notation "PGrid" => RegularPatches.grid

private theorem sparseReadingsAtSeparatedVertices_aux_adj (rev : GridEdge n → Bool) (u v : GridPoint n)
    (h : (PGrid (n+1)).Adj u v) : ∃ e, ((grid n).orient rev).joins e u v := by
  have step (x y : GridPoint n) (s : (x,y) ∈ RegularPatches.gridSteps (n+1) (n+1)) :
      ∃ e, (grid n).tail e = x ∧ (grid n).head e = y := by
    rcases s with ⟨h,k⟩|⟨h,k⟩
    · change x.1.val+1 = y.1.val at h
      exact ⟨.inl (⟨x.1.val,by omega⟩,x.2),rfl,Prod.ext (Fin.ext h) k⟩
    change x.2.val+1 = y.2.val at k
    exact ⟨.inr (x.1,⟨x.2.val,by omega⟩),rfl,Prod.ext h (Fin.ext k)⟩
  rcases h.2 with ⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩
  · obtain ⟨a,l,r⟩ := step e.val.1 e.val.2 e.property
    refine ⟨a,?_⟩
    change ((grid n).orient rev).joins a e.val.1 e.val.2
    cases k : rev a <;> simp [Graph.joins,Graph.orient,k,l,r]
  obtain ⟨a,l,r⟩ := step e.val.1 e.val.2 e.property
  refine ⟨a,?_⟩
  change ((grid n).orient rev).joins a e.val.2 e.val.1
  cases k : rev a <;> simp [Graph.joins,Graph.orient,k,l,r]

private theorem sparseReadingsAtSeparatedVertices_aux_connected (rev : GridEdge n → Bool) (f : GridPoint n → Option J)
    (conn : ∀ j, ((PGrid (n+1)).induce (f ⁻¹' {j})).Connected)
    (touch : ∀ j, RegularPatches.Joined (PGrid (n+1)) (f ⁻¹' {some j}) (f ⁻¹' {none})) :
    sparseReadingsAtSeparatedVertices_aux_fan ((grid n).orient rev) f := by
  refine ⟨fun j ↦ ?_,?_,?_⟩
  · obtain ⟨x⟩ := (conn j).nonempty
    exact ⟨_,x.property⟩
  · intro w step u v eq
    let D := f ⁻¹' {f v}
    have same (x y : D) (edge : ((PGrid (n+1)).induce D).Adj x y) :
        w x = w y := by
      obtain ⟨e,he⟩ := sparseReadingsAtSeparatedVertices_aux_adj rev x y edge
      have h : f x = f y := (show f x = f v from x.property).trans
        (show f y = f v from y.property).symm
      rcases he with ⟨l,r⟩|⟨l,r⟩
      · exact (congrArg w l).symm.trans ((step e (by rw [l,r,h])).trans (congrArg w r))
      exact ((congrArg w l).symm.trans ((step e (by rw [l,r,h])).trans (congrArg w r))).symm
    have all (x y : D) : w x = w y := by
      obtain ⟨p⟩ := conn (f v) x y
      induction p with
      | nil => rfl
      | cons h _ ih => exact (same _ _ h).trans ih
    exact all ⟨u,eq⟩ ⟨v,rfl⟩
  intro j
  obtain ⟨x,hx,y,hy,adj⟩ := touch j
  obtain ⟨e,he⟩ := sparseReadingsAtSeparatedVertices_aux_adj rev x y adj
  refine ⟨e,?_⟩
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inr ⟨hx,hy⟩
  exact .inl ⟨hy,hx⟩

private def sparseReadingsAtSeparatedVertices_aux_routing (s h : ℕ) :=
  ∀ {n : ℕ} (sites : Set (GridPoint n)), sites.ncard ≤ h →
    (∀ u ∈ sites, deep s u) → separated s sites →
    ∀ ℓ : ℕ, ∀ g : sites → Fin ℓ, Surjective g →
      ∃ (B₀ : Set (GridPoint n)) (B : Fin ℓ → Set (GridPoint n)),
        B₀ ∪ (⋃ j, B j) = sitesᶜ ∧ Disjoint B₀ (⋃ j, B j) ∧
        Pairwise (fun j k ↦ Disjoint (B j) (B k)) ∧
        ∀ S ⊆ sites,
          let ground := B₀ ∪ S
          let branch := fun j ↦ B j ∪ ((Subtype.val '' (g ⁻¹' {j})) \ S)
          ((PGrid (n+1)).induce ground).Connected ∧
          ∀ j, ((PGrid (n+1)).induce (branch j)).Connected ∧
            RegularPatches.Joined (PGrid (n+1)) (branch j) ground

private theorem sparseReadingsAtSeparatedVertices_aux_route (large : 1 ≤ h) : ∃ s, 1 ≤ s ∧ sparseReadingsAtSeparatedVertices_aux_routing s h := by
  obtain ⟨s,hs,ok⟩ := RegularPatches.switchingSites h large
  refine ⟨s,hs,?_⟩
  intro n sites few dep sep
  apply ok (n+1) (by omega) sites few
  · intro x hx
    have := dep x hx
    unfold deep at this
    simp only [RegularPatches.depth]
    omega
  intro x hx y hy ne
  have := sep hx hy ne
  simpa [RegularPatches.gridDist,RegularPatches.boxDist,RegularPatches.coords,Nat.dist] using this

end

section

open Set

private theorem sparseReadingsAtSeparatedVertices_aux_moves {s : ℕ} (route : sparseReadingsAtSeparatedVertices_aux_routing s h) (rev : GridEdge n → Bool)
    [Fintype R] [Fintype J] (x : R ↪ GridPoint n) (g : R → J) (onto : Surjective g)
    (few : Fintype.card R ≤ h) (dep : ∀ r, deep s (x r)) (sep : separated s (range x)) :
    ∃ f : (R → Bool) → GridPoint n → Option J,
      (∀ b, sparseReadingsAtSeparatedVertices_aux_fan ((grid n).orient rev) (f b)) ∧
      (∀ b v, v ∉ range x → f b v = f (fun _ ↦ false) v) ∧
      ∀ b r, f b (x r) = if b r then some (g r) else none := by
  let e := Fintype.equivFin J
  let S := range x
  let a : R ≃ S := Equiv.ofInjective x x.injective
  let θ := e ∘ g ∘ a.symm
  obtain ⟨B₀,B,all,dis,pair,ok⟩ := route S (by
      rw [← disjointNonsingularBlocks_aux_card S,← Fintype.card_congr a]
      exact few) (by rintro _ ⟨r,rfl⟩; exact dep r) sep _ θ
    (e.surjective.comp (onto.comp a.symm.surjective))
  let T (b : R → Bool) := {v | ∃ h : v ∈ S, b (a.symm ⟨v,h⟩) = false}
  let outside (v : GridPoint n) :=
    if p : ∃ k, v ∈ B k then some (e.symm p.choose) else none
  let f (b : R → Bool) (v : GridPoint n) :=
    if p : v ∈ S then
      if b (a.symm ⟨v,p⟩) then some (g (a.symm ⟨v,p⟩)) else none
    else outside v
  have covered (v) : v ∈ B₀ ∨ (∃ k, v ∈ B k) ↔ v ∉ S := by
    rw [← Set.mem_iUnion,← Set.mem_union,all]
    rfl
  have ground (b) : f b ⁻¹' {none} = B₀ ∪ T b := by
    ext v
    by_cases p : v ∈ S
    · have miss : v ∉ B₀ := fun h ↦ (covered v).mp (.inl h) p
      simp [f,p,miss,T]
    by_cases k : ∃ j, v ∈ B j
    · have miss : v ∉ B₀ := fun h ↦ disjoint_left.mp dis h (mem_iUnion.mpr k)
      simp [f,p,miss,T,outside,k]
    have m := ((covered v).mpr p).resolve_right k
    simp [f,p,T,outside,k,m]
  have branch (b j) : f b ⁻¹' {some j} =
      B (e j) ∪ ((Subtype.val '' (θ ⁻¹' {e j})) \ T b) := by
    ext v
    have im : v ∈ Subtype.val '' (θ ⁻¹' {e j}) ↔ ∃ p : v ∈ S, g (a.symm ⟨v,p⟩) = j := by
      constructor
      · rintro ⟨⟨_,p⟩,h,rfl⟩
        exact ⟨p,e.injective h⟩
      rintro ⟨p,h⟩
      exact ⟨⟨_,p⟩,congrArg e h,rfl⟩
    by_cases p : v ∈ S
    · have miss : v ∉ B (e j) := fun h ↦ (covered v).mp (.inr ⟨_,h⟩) p
      rw [mem_union,Set.mem_sdiff,im]
      cases hb : b (a.symm ⟨v,p⟩) <;> simp [f,p,miss,T,hb]
    rw [mem_union,Set.mem_sdiff,im]
    have iff : outside v = some j ↔ v ∈ B (e j) := by
      unfold outside
      split
      · rename_i t
        rw [Option.some.injEq,e.symm_apply_eq]
        exact ⟨fun eq ↦ eq ▸ t.choose_spec,fun h ↦ by_contra fun diff ↦
          disjoint_left.mp (pair diff) t.choose_spec h⟩
      rename_i t
      exact iff_of_false (by simp) (fun h ↦ t ⟨_,h⟩)
    simp [f,p,iff]
  refine ⟨f,fun b ↦ ?_,fun b v hv ↦ by simp [f,show v ∉ S from hv],?_⟩
  · have good := ok (T b) (fun _ hv ↦ hv.choose)
    apply sparseReadingsAtSeparatedVertices_aux_connected
    · rintro (_|j)
      · rw [ground]; exact good.1
      rw [branch]; exact (good.2 (e j)).1
    intro j
    rw [branch,ground]
    exact (good.2 (e j)).2
  intro b r
  have p : x r ∈ S := mem_range_self _
  have back : a.symm ⟨x r,p⟩ = r := a.symm_apply_apply r
  simp [f,p,back]

end

section

open Set

private theorem sparseReadingsAtSeparatedVertices_aux_change [Fintype U] [Fintype R] (A : Matrix I U K)
    (x : R ↪ U) (g : R → J) (b : R → Bool) (f t : U → Option J)
    (same : ∀ u ∉ range x, f u = t u)
    (before : ∀ r, t (x r) = none)
    (after : ∀ r, f (x r) = if b r then some (g r) else none) (i j) :
    sparseReadingsAtSeparatedVertices_aux_group A f i j = sparseReadingsAtSeparatedVertices_aux_group A t i j +
      ∑ r, if b r ∧ g r = j then A i (x r) else 0 := by
  apply sub_eq_iff_eq_add'.mp
  simp only [sparseReadingsAtSeparatedVertices_aux_group,Matrix.of_apply,← Finset.sum_sub_distrib]
  symm
  apply Fintype.sum_of_injective x x.injective
  · intro u hu
    rw [same u hu,sub_self]
  intro r
  rw [before,after]
  cases b r <;> simp

private theorem sparseReadingsAtSeparatedVertices_aux_grid {s : ℕ} (route : sparseReadingsAtSeparatedVertices_aux_routing s h) (rev : GridEdge n → Bool)
    (A : Matrix I (GridPoint n) K) (zero : ∀ i, ∑ j, A i j = 0)
    (S : Set (GridPoint n)) (dep : ∀ x ∈ S, deep s x) (sep : separated s S) :
    sparseReadingsAtSeparatedVertices_aux_mobile (gridReadings A rev) (A.submatrix id (Subtype.val : S → _)) h := by
  intro R J _ _ few x g onto
  let y : R ↪ GridPoint n := x.trans ⟨Subtype.val,Subtype.val_injective⟩
  have sub : range y ⊆ S := by rintro _ ⟨r,rfl⟩; exact (x r).property
  obtain ⟨f,fan,same,move⟩ := sparseReadingsAtSeparatedVertices_aux_moves route rev y g onto few
    (fun r ↦ dep _ (x r).property) (sep.mono sub)
  refine ⟨sparseReadingsAtSeparatedVertices_aux_group A (f (fun _ ↦ false)),fun b ↦ ?_⟩
  have table := sparseReadingsAtSeparatedVertices_aux_starTable A rev zero (f b) (fan b)
  convert table using 1
  ext i j
  exact (sparseReadingsAtSeparatedVertices_aux_change A y g b _ _ (same b) (move (fun _ ↦ false)) (move b) i j).symm

end

section

open Set

-- Extend a common independent row set as far as possible. Each remaining
-- row then agrees with a combination of those rows on at least one shore.
private theorem sparseReadingsAtSeparatedVertices_aux_split [Fintype I] (A : Matrix I (GridPoint n) K)
    (T S : Set (GridPoint n)) (sub : S ⊆ T) {k : ℕ}
    (small : ∀ R : Set I,
      LinearIndepOn K (fun i (j : S) ↦ A i j) R →
      LinearIndepOn K (fun i (j : ↥(T \ S)) ↦ A i j) R → R.ncard ≤ k) :
    splitOn A T S k := by
  let B := A.submatrix id (Subtype.val : T → _)
  let L (i) (j : S) := A i j
  let H (i) (j : ↥(T \ S)) := A i j
  obtain ⟨R,⟨l,r⟩,maximal⟩ := Set.exists_max_image
    {R : Set I | LinearIndepOn K L R ∧ LinearIndepOn K H R} Set.ncard (Set.toFinite _)
    ⟨∅,linearIndepOn_empty K L,linearIndepOn_empty K H⟩
  have alt (i) : L i ∈ Submodule.span K (L '' R) ∨ H i ∈ Submodule.span K (H '' R) := by
    by_contra! bad
    have miss : i ∉ R := fun h ↦ bad.1 (Submodule.subset_span (mem_image_of_mem _ h))
    have bound := maximal _ ⟨l.insert bad.1,r.insert bad.2⟩
    rw [ncard_insert_of_notMem miss] at bound
    omega
  let W := Submodule.span K (B.row '' R)
  have matchOn (D : Set (GridPoint n)) (incl : D ⊆ T) (i)
      (inSpan : (fun j : D ↦ A i j) ∈ Submodule.span K ((fun i (j : D) ↦ A i j) '' R)) :
      ∃ w ∈ W, ∀ u : T, u.val ∈ D → w u = B i u := by
    let f := read K (Set.inclusion incl)
    have m : f (B i) ∈ W.map f := by
      rw [show W = Submodule.span K (B.row '' R) from rfl,Submodule.map_span,image_image]
      exact inSpan
    obtain ⟨w,hw,eq⟩ := m
    exact ⟨w,hw,fun u hu ↦ congrFun eq ⟨u,hu⟩⟩
  have choose (i) : ∃ w ∈ W,
      (∀ u : T, u.val ∈ S → w u = B i u) ∨ (∀ u : T, u.val ∈ T \ S → w u = B i u) := by
    rcases alt i with h|h
    · obtain ⟨w,m,e⟩ := matchOn S sub i h
      exact ⟨w,m,.inl e⟩
    obtain ⟨w,m,e⟩ := matchOn _ sdiff_subset i h
    exact ⟨w,m,.inr e⟩
  choose w hw ok using choose
  let M := Matrix.of fun i ↦ -w i
  refine ⟨M,?_,?_⟩
  · rw [Matrix.rank_eq_finrank_span_row]
    have le : Submodule.span K (range M.row) ≤ W :=
      Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact W.neg_mem (hw i))
    exact (Submodule.finrank_mono le).trans ((finrank_span_le_ncard _ (R.toFinite.image _)).trans
      ((ncard_image_le R.toFinite).trans (small R l r)))
  intro i u v hu hv
  change B i u + -w i u = 0 ∨ B i v + -w i v = 0
  rcases ok i with h|h
  · exact .inl (by rw [h _ hu,add_neg_cancel])
  exact .inr (by rw [h _ ⟨v.property,hv⟩,add_neg_cancel])

end

section

open Set

private theorem sparseReadingsAtSeparatedVertices_aux_pair [Fintype U] (x y z : U → K)
    (hx : (support x).ncard ≤ 1) (hy : (support y).ncard ≤ 1) (hz : (support z).ncard ≤ 1)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (D : Set U)
    (eq : ∀ u ∉ D, z u = a*x u + b*y u) :
    ((support x ∪ support y) \ D).ncard ≤ 1 := by
  have sx := ncard_le_one_iff_subsingleton.mp hx
  have sy := ncard_le_one_iff_subsingleton.mp hy
  have sz := ncard_le_one_iff_subsingleton.mp hz
  have both (u v) (h : x u ≠ 0) (k : y v ≠ 0) (du : u ∉ D) (dv : v ∉ D) : u = v := by
    by_contra ne
    have yu : y u = 0 := by_contra fun nz ↦ ne (sy nz k)
    have xv : x v = 0 := by_contra fun nz ↦ ne (sx h nz)
    apply ne
    apply sz
    · change z u ≠ 0
      rw [eq _ du,yu,mul_zero,add_zero]
      exact mul_ne_zero ha h
    change z v ≠ 0
    rw [eq _ dv,xv,mul_zero,zero_add]
    exact mul_ne_zero hb k
  apply ncard_le_one_iff_subsingleton.mpr
  rintro u ⟨h|h,du⟩ v ⟨k|k,dv⟩
  · exact sx h k
  · exact both _ _ h k du dv
  · exact (both _ _ k h dv du).symm
  exact sy h k

private theorem sparseReadingsAtSeparatedVertices_aux_stripCount [Fintype J] [Fintype U]
    (A N : Matrix ((J × Bool) ⊕ J) U K)
    (ind : LinearIndependent K (fun t ↦ A (.inl t)))
    (rel : ∀ j, ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧
      A (.inr j) = a • A (.inl (j,false)) + b • A (.inl (j,true)))
    (light : ∀ i, (support ((A+N) i)).ncard ≤ 1) : Fintype.card J ≤ 4*N.rank := by
  choose a b ha hb eq using rel
  let B := A+N
  let M := Matrix.of fun j ↦ B (.inr j) - (a j • B (.inl (j,false)) + b j • B (.inl (j,true)))
  let W := Submodule.span K (range N.row)
  have sub : Submodule.span K (range M.row) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have mem (i) : N i ∈ W := Submodule.subset_span (mem_range_self i)
    have val : M.row j = N (.inr j) - (a j • N (.inl (j,false)) + b j • N (.inl (j,true))) := by
      funext u
      simp only [M,B,Matrix.row_apply,Matrix.of_apply,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
        Matrix.add_apply,eq,smul_eq_mul]
      ring
    rw [val]
    exact W.sub_mem (mem _) (W.add_mem (W.smul_mem _ (mem _)) (W.smul_mem _ (mem _)))
  have rank : M.rank ≤ N.rank := by
    rw [Matrix.rank_eq_finrank_span_row,Matrix.rank_eq_finrank_span_row]
    exact Submodule.finrank_mono sub
  have small (j) : (support (M j)).ncard ≤ 3 := by
    let x := B (.inl (j,false))
    let y := B (.inl (j,true))
    let z := B (.inr j)
    have sub : support (M j) ⊆ support z ∪ (support x ∪ support y) := by
      intro u hu
      by_contra h
      simp only [mem_union,mem_support,not_or,not_not] at h
      exact hu (show z u - (a j * x u + b j * y u) = 0 by rw [h.1,h.2.1,h.2.2]; ring)
    exact (ncard_le_ncard sub).trans ((ncard_union_le _ _).trans
      (Nat.add_le_add (light _) ((ncard_union_le _ _).trans (Nat.add_le_add (light _) (light _)))))
  obtain ⟨D,hd,cover⟩ := sparseReadingsAtSeparatedVertices_aux_cover M small
  let H (j) := (support (B (.inl (j,false))) ∪ support (B (.inl (j,true)))) \ D
  have one (j) : (H j).ncard ≤ 1 := by
    apply sparseReadingsAtSeparatedVertices_aux_pair _ _ (B (.inr j)) (light _) (light _) (light _) (ha j) (hb j)
    intro u out
    exact sub_eq_zero.mp (show M j u = 0 from by_contra fun h ↦ out (cover _ h))
  let C := D ∪ ⋃ j, H j
  have count : C.ncard ≤ 3*N.rank + Fintype.card J := by
    refine (ncard_union_le _ _).trans (Nat.add_le_add (hd.trans (Nat.mul_le_mul_left 3 rank))
      ((ncard_iUnion_le_of_fintype H).trans ?_))
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ one j)
  let L := LinearMap.ker (read K (Subtype.val : ↥(Cᶜ) → U))
  have dim : finrank K L ≤ C.ncard := by
    let f := (read K (Subtype.val : C → U)).comp L.subtype
    have inj : Injective f := by
      intro x y h
      ext j
      by_cases hj : j ∈ C
      · exact congrFun h ⟨j,hj⟩
      exact (congrFun (LinearMap.mem_ker.mp x.property) ⟨j,hj⟩).trans
        (congrFun (LinearMap.mem_ker.mp y.property) ⟨j,hj⟩).symm
    simpa only [finrank_pi,disjointNonsingularBlocks_aux_card] using LinearMap.finrank_le_finrank_of_injective inj
  have le : Submodule.span K (range (fun t ↦ A (.inl t))) ≤ L ⊔ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j,t⟩,rfl⟩
    let i : (J × Bool) ⊕ J := .inl (j,t)
    refine Submodule.mem_sup.mpr ⟨B i,?_, -N i,W.neg_mem (Submodule.subset_span (mem_range_self i)),?_⟩
    · apply LinearMap.mem_ker.mpr
      funext u
      by_contra nz
      apply u.property
      refine .inr (mem_iUnion.mpr ⟨j,?_,fun h ↦ u.property (.inl h)⟩)
      cases t
      · exact .inl nz
      exact .inr nz
    change A i + N i + -N i = A i
    abel
  have size := (Submodule.finrank_mono le).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rw [finrank_span_eq_card ind,Fintype.card_prod,Fintype.card_bool] at size
  change _ ≤ _ + finrank K (Submodule.span K (range N.row)) at size
  rw [← Matrix.rank_eq_finrank_span_row] at size
  omega

end

section

open Set Shared Shared.Grid

-- Pin a specified set of readings as well as the internal edges of each cell.
-- Keep the induced orientation separately on each edge of the quotient.
private theorem sparseReadingsAtSeparatedVertices_aux_contract (A : Matrix I (GridPoint n) K) (rev : GridEdge n → Bool)
    (ρ : R → I) (H : Graph U F) (f : GridPoint n → U)
    (cells : Switch.Model (grid n).tail (grid n).head H.tail H.head f) :
    ∃ sign : F → K, (∀ i, sign i = 1 ∨ sign i = -1) ∧
      ∀ V : Submodule K (F → K),
      (∀ w, w ∈ V ↔ ∃ a : U → K, (∀ r, A (ρ r) ⬝ᵥ (a ∘ f) = 0) ∧
        ∀ i, w i = sign i * (a (H.head i) - a (H.tail i))) →
      HasMinor (gridReadings A rev) V := by
  let G := (grid n).orient rev
  have edges (i) : ∃ e, (f (G.tail e) = H.tail i ∧ f (G.head e) = H.head i) ∨
      (f (G.tail e) = H.head i ∧ f (G.head e) = H.tail i) := by
    obtain ⟨e,he⟩ := cells.edges i
    change (f ((grid n).tail e) = H.tail i ∧ f ((grid n).head e) = H.head i) ∨
      (f ((grid n).tail e) = H.head i ∧ f ((grid n).head e) = H.tail i) at he
    refine ⟨e,?_⟩
    cases hr : rev e <;> simp only [G,Graph.orient,hr,Bool.false_eq_true,ite_true,ite_false] <;>
      tauto
  choose g ends using edges
  have inj : Injective g := by
    intro i j eq
    apply cells.simple.2
    have h := ends i
    rw [eq] at h
    rcases h with ⟨s,t⟩|⟨s,t⟩ <;> rcases ends j with ⟨u,v⟩|⟨u,v⟩
    · exact .inl ⟨s.symm.trans u,t.symm.trans v⟩
    · exact .inr ⟨s.symm.trans u,t.symm.trans v⟩
    · exact .inr ⟨t.symm.trans v,s.symm.trans u⟩
    exact .inl ⟨t.symm.trans v,s.symm.trans u⟩
  let sign (i) : K := if f (G.tail (g i)) = H.tail i then 1 else -1
  let P : Set (GridEdge n ⊕ I) :=
    (Sum.inl '' {e | f (G.tail e) = f (G.head e)}) ∪ range (Sum.inr ∘ ρ)
  have eval (a : U → K) (i) : a (f (G.head (g i))) - a (f (G.tail (g i))) =
      sign i * (a (H.head i) - a (H.tail i)) := by
    rcases ends i with ⟨h,k⟩|⟨h,k⟩
    · simp [sign,h,k]
    simp [sign,h,k,(cells.simple.1 i).symm]
  refine ⟨sign,fun _ ↦ by unfold sign; split <;> simp,?_⟩
  intro V eq
  refine (readMinor ..).mpr ⟨P,Sum.inl ∘ g,Sum.inl_injective.comp inj,?_,?_⟩
  · rintro i (⟨e,h,k⟩|⟨r,k⟩)
    · have he : f (G.tail e) = f (G.head e) := h
      rw [show e = g i from Sum.inl.inj k] at he
      apply cells.simple.1 i
      rcases ends i with ⟨l,r⟩|⟨l,r⟩
      · exact l.symm.trans (he.trans r)
      exact r.symm.trans (he.symm.trans l)
    cases k
  ext w
  rw [mem_pinRead,eq]
  constructor
  · rintro ⟨_,⟨a,rfl⟩,pin,rfl⟩
    have step (e) (h : f (G.tail e) = f (G.head e)) : a (G.tail e) = a (G.head e) :=
      (sub_eq_zero.mp (show a (G.head e) - a (G.tail e) = 0 from pin _ (.inl ⟨e,h,rfl⟩))).symm
    choose p back using cells.onto
    have same : a = (a ∘ p) ∘ f := by
      funext v
      let w (x) : ZMod 2 := if a x = a v then 1 else 0
      have tied := cells.cells (f v) w
      have h : w v = w (p (f v)) := by
        refine tied ?_ v rfl _ (back _)
        intro e he hk
        have eq' : f ((grid n).tail e) = f ((grid n).head e) :=
          (show f ((grid n).tail e) = f v from he).trans
            (show f ((grid n).head e) = f v from hk).symm
        have eq : a ((grid n).tail e) = a ((grid n).head e) := by
          cases r : rev e
          · simpa [G,Graph.orient,r] using step e (by simp [G,Graph.orient,r,eq'])
          simpa [G,Graph.orient,r] using (step e (by simp [G,Graph.orient,r,eq'])).symm
        simp [w,eq]
      have ev : a (p (f v)) = a v := by simpa [w] using h
      exact ev.symm
    refine ⟨a ∘ p,fun r ↦ ?_,fun i ↦ ?_⟩
    · rw [← same]
      exact pin _ (.inr ⟨r,rfl⟩)
    change a (G.head (g i)) - a (G.tail (g i)) = _
    rw [← eval]
    exact congrArg₂ (· - ·) (congrFun same _) (congrFun same _)
  rintro ⟨a,zero,read⟩
  refine ⟨_,⟨a ∘ f,rfl⟩,?_,funext fun i ↦ (eval a i).trans (read i).symm⟩
  rintro _ (⟨e,h,rfl⟩|⟨r,rfl⟩)
  · exact sub_eq_zero.mpr (congrArg a (show f (G.tail e) = f (G.head e) from h).symm)
  exact zero r

end

section

open Set Matrix Shared Shared.Switch

private def sparseReadingsAtSeparatedVertices_aux_collapse [Fintype U] (A : Matrix I U K) (q : U → F) : Matrix I F K :=
  Matrix.of fun i j ↦ ∑ v, if q v = j then A i v else 0

private theorem sparseReadingsAtSeparatedVertices_aux_compose [Fintype U] [Fintype F] (A : Matrix I U K)
    (q : U → F) (a : F → K) :
    sparseReadingsAtSeparatedVertices_aux_collapse A q *ᵥ a = A *ᵥ (a ∘ q) := by
  funext i
  simp only [mulVec,dotProduct,sparseReadingsAtSeparatedVertices_aux_collapse,of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

private theorem sparseReadingsAtSeparatedVertices_aux_preserve [Fintype U] [Fintype F] (A : Matrix I U K) (q : U → F)
    (S : Set U) (fix : Fixed q S)
    (ind : LinearIndependent K (fun i (x : S) ↦ A i x)) :
    LinearIndependent K (fun i (x : ↥(q '' S)) ↦ sparseReadingsAtSeparatedVertices_aux_collapse A q i x) := by
  let j : S → ↥(q '' S) := fun s ↦ ⟨_,mem_image_of_mem q s.property⟩
  apply LinearIndependent.of_comp (read K j)
  convert ind using 1
  funext i v
  change (∑ u, if q u = q v then A i u else 0) = A i v
  rw [Fintype.sum_eq_single v.val]
  · simp
  exact fun u ne ↦ ite_eq_right (fun h ↦ ne (fix _ v.property _ h))

private theorem sparseReadingsAtSeparatedVertices_aux_select [Fintype U] [Fintype R] (A : Matrix R U K)
    (x : R ↪ U) (ind : LinearIndependent K (fun j i ↦ A i (x j)))
    (f : (R → Bool) → U → Option R)
    (same : ∀ b v, v ∉ range x → f b v = f (fun _ ↦ false) v)
    (atX : ∀ b i, f b (x i) = if b i then some i else none) :
    ∃ b, IsUnit (sparseReadingsAtSeparatedVertices_aux_group A (f b)) := by
  let Z := sparseReadingsAtSeparatedVertices_aux_group A (f (fun _ ↦ false))
  let L (j i) := Z i j + A i (x j)
  have li : LinearIndependent K (fun j ↦ L j - Z.col j) := by
    convert ind using 1
    funext j i
    change Z i j + A i (x j) - Z i j = _
    exact add_sub_cancel_left _ _
  obtain ⟨b,hb⟩ := sparseReadingsAtSeparatedVertices_aux_choices L Z.col li
  refine ⟨b,linearIndependent_col_iff_isUnit.mp ?_⟩
  convert hb using 1
  funext j i
  change sparseReadingsAtSeparatedVertices_aux_group A (f b) i j = _
  rw [sparseReadingsAtSeparatedVertices_aux_change A x id _ _ _ (same b) (atX (fun _ ↦ false)) (atX b)]
  rw [Fintype.sum_eq_single j]
  · cases k : b j <;> simp [L,Z]
  exact fun y ne ↦ ite_eq_right (fun h ↦ ne h.2)

private theorem sparseReadingsAtSeparatedVertices_aux_solve [Fintype R] [Fintype U] (A : Matrix R U K)
    (H : Matrix R R K) (unit : IsUnit H) (S : Set U)
    (ind : LinearIndependent K (fun i (x : S) ↦ A i x)) :
    ∃ C : Matrix R U K, LinearIndependent K (fun i (x : S) ↦ C i x) ∧
      ∀ (v : U → K) (p : R → K), A *ᵥ v + H *ᵥ p = 0 ↔ p = C *ᵥ v := by
  let C := H⁻¹ * (-A)
  have eq : H*C = -A := mul_nonsing_inv_cancel_left _ _ (isUnit_iff_isUnit_det .. |>.mp unit)
  have neg (v : U → K) : H *ᵥ (C *ᵥ v) = -(A *ᵥ v) := by rw [mulVec_mulVec,eq,neg_mulVec]
  refine ⟨C,?_,fun v p ↦ ?_⟩
  · let T := C.submatrix id (Subtype.val : S → U)
    let B := A.submatrix id (Subtype.val : S → U)
    have key : H * T = -B := by
      ext i j
      exact congrFun (congrFun eq i) j.val
    have onto : Surjective T.mulVec := by
      intro w
      obtain ⟨p,hp⟩ := (show LinearIndependent K B.row from ind).mulVec_surjective (-(H *ᵥ w))
      refine ⟨p,mulVec_injective_iff_isUnit.mpr unit ?_⟩
      rw [mulVec_mulVec,key,neg_mulVec,hp,neg_neg]
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    exact (mulVec_surjective_iff_rank_eq_card.mp onto).symm.trans T.rank_eq_finrank_span_row
  rw [add_eq_zero_iff_eq_neg',← neg]
  exact (mulVec_injective_iff_isUnit.mpr unit).eq_iff

private def sparseReadingsAtSeparatedVertices_aux_strips (m : ℕ) (J : Type) (o : GridPoint m) :
    Graph (GridPoint m ⊕ PairIndex J) (GridEdge m ⊕ StripLabels J) :=
  ⟨foot J (grid m).tail o,tip J (grid m).head⟩

private def sparseReadingsAtSeparatedVertices_aux_scheme {m : ℕ} (o : GridPoint m) (q : GridPoint n → GridPoint m)
    (x : PairIndex J ↪ GridPoint n)
    (f : (PairIndex J → Bool) → GridPoint n → GridPoint m ⊕ PairIndex J) :=
  (∀ b, Switch.Model (grid n).tail (grid n).head (sparseReadingsAtSeparatedVertices_aux_strips m J o).tail
    (sparseReadingsAtSeparatedVertices_aux_strips m J o).head (f b)) ∧
  (∀ b, Switch.fold J o ∘ f b = q) ∧
  (∀ b v, v ∉ range x → f b v = f (fun _ ↦ false) v) ∧
  ∀ b i, f b (x i) = if b i then Sum.inr i else Sum.inl o

private def sparseReadingsAtSeparatedVertices_aux_test (C : Matrix (PairIndex J) U K) (s : StripLabels J → K) :
    Matrix (StripLabels J) U K :=
  Matrix.of (Sum.elim (fun i ↦ s (.inl i) • C i)
    (fun j ↦ s (.inr j) • (C (j,true) - C (j,false))))

private theorem sparseReadingsAtSeparatedVertices_aux_rel (C : Matrix (PairIndex J) U K) (s : StripLabels J → K)
    (nz : ∀ i, s i ≠ 0) (j : J) :
    ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧
      sparseReadingsAtSeparatedVertices_aux_test C s (.inr j) = a • sparseReadingsAtSeparatedVertices_aux_test C s (.inl (j,false)) +
        b • sparseReadingsAtSeparatedVertices_aux_test C s (.inl (j,true)) := by
  refine ⟨-s (.inr j) / s (.inl (j,false)),s (.inr j) / s (.inl (j,true)),
    div_ne_zero (neg_ne_zero.mpr (nz _)) (nz _),div_ne_zero (nz _) (nz _),?_⟩
  change s (.inr j) • (C (j,true) - C (j,false)) =
    (-s (.inr j) / s (.inl (j,false))) • s (.inl (j,false)) • C (j,false) +
    (s (.inr j) / s (.inl (j,true))) • s (.inl (j,true)) • C (j,true)
  simp only [smul_sub,← mul_smul,
    div_mul_cancel₀ _ (nz _),neg_smul]
  abel

end

section

open Set Matrix Shared Shared.Switch

private def sparseReadingsAtSeparatedVertices_aux_tag : U ⊕ R → Option R := Sum.elim (fun _ ↦ none) some

private theorem sparseReadingsAtSeparatedVertices_aux_pins [Fintype U] [Fintype F] [Fintype R] (A : Matrix R U K)
    (q : U → F) (f : U → F ⊕ R) (o : F)
    (back : ∀ u, (f u).elim id (fun _ ↦ o) = q u)
    (C : Matrix R F K)
    (sol : ∀ v p, sparseReadingsAtSeparatedVertices_aux_collapse A q *ᵥ v + sparseReadingsAtSeparatedVertices_aux_group A (sparseReadingsAtSeparatedVertices_aux_tag ∘ f) *ᵥ p = 0 ↔
      p = C *ᵥ v) (a : F ⊕ R → K) :
    (∀ r, A r ⬝ᵥ (a ∘ f) = 0) ↔
      ∀ r, a (.inr r) - a (.inl o) = C r ⬝ᵥ (a ∘ Sum.inl) := by
  let v := a ∘ Sum.inl
  let p (r) := a (.inr r) - a (.inl o)
  have val : a ∘ f = v ∘ q + sparseReadingsAtSeparatedVertices_aux_values p ∘ (sparseReadingsAtSeparatedVertices_aux_tag ∘ f) := by
    funext u
    simp only [Function.comp_apply,Pi.add_apply,← back]
    cases f u <;> simp [v,p,sparseReadingsAtSeparatedVertices_aux_tag,sparseReadingsAtSeparatedVertices_aux_values]
  have h := sol v p
  have y : sparseReadingsAtSeparatedVertices_aux_group A (sparseReadingsAtSeparatedVertices_aux_tag ∘ f) *ᵥ p = A *ᵥ (sparseReadingsAtSeparatedVertices_aux_values p ∘ (sparseReadingsAtSeparatedVertices_aux_tag ∘ f)) :=
    funext (sparseReadingsAtSeparatedVertices_aux_eval A _ _)
  rw [sparseReadingsAtSeparatedVertices_aux_compose,y,← mulVec_add,← val] at h
  exact (funext_iff (f := A *ᵥ (a ∘ f)) (g := 0)).symm.trans
    (h.trans funext_iff)

private theorem sparseReadingsAtSeparatedVertices_aux_outputs {m : ℕ} (o : GridPoint m) (C : Matrix (PairIndex J) (GridPoint m) K)
    (s : GridEdge m ⊕ StripLabels J → K) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    let rev := fun e ↦ decide (s (.inl e) ≠ 1)
    let H := sparseReadingsAtSeparatedVertices_aux_strips m J o
    let B := sparseReadingsAtSeparatedVertices_aux_test C (s ∘ Sum.inr)
    ∀ w, w ∈ gridReadings B rev ↔ ∃ a : GridPoint m ⊕ PairIndex J → K,
      (∀ r, a (.inr r) - a (.inl o) = C r ⬝ᵥ (a ∘ Sum.inl)) ∧
      ∀ i, w i = s i * (a (H.head i) - a (H.tail i)) := by
  intro rev H B w
  let d := ((grid m).orient rev).gradient K
  have get (v : GridPoint m → K) (e) :
      d v e = s (.inl e) * (v ((grid m).head e) - v ((grid m).tail e)) := by
    by_cases eq : s (.inl e) = 1
    · simp [d,Graph.gradient,Graph.orient,read,rev,eq]
    have ne := (hs _).resolve_left eq
    have diff : (-1 : K) ≠ 1 := ne ▸ eq
    simp [d,Graph.gradient,Graph.orient,read,rev,ne,diff]
  have label (a : GridPoint m ⊕ PairIndex J → K)
      (h : ∀ r, a (.inr r) - a (.inl o) = C r ⬝ᵥ (a ∘ Sum.inl)) (i : StripLabels J) :
      B i ⬝ᵥ (a ∘ Sum.inl) = s (.inr i) * (a (H.head (.inr i)) - a (H.tail (.inr i))) := by
    cases i with
    | inl r =>
      change (s (.inr (.inl r)) • C r) ⬝ᵥ _ = _ * (a (.inr r) - a (.inl o))
      rw [smul_dotProduct,h]; rfl
    | inr j =>
      change (s (.inr (.inr j)) • (C (j,true) - C (j,false))) ⬝ᵥ _ =
        _ * (a (.inr (j,true)) - a (.inr (j,false)))
      rw [smul_dotProduct,sub_dotProduct,← h,← h,sub_sub_sub_cancel_right]; rfl
  constructor
  · rintro ⟨v,rfl⟩
    let a := Sum.elim v (fun r ↦ C r ⬝ᵥ v + v o)
    have eq (r) : a (.inr r) - a (.inl o) = C r ⬝ᵥ (a ∘ Sum.inl) := add_sub_cancel_right _ _
    refine ⟨a,eq,?_⟩
    rintro (e|i)
    · exact get v e
    exact label a eq i
  rintro ⟨a,h,eq⟩
  refine ⟨a ∘ Sum.inl,?_⟩
  funext i
  cases i with
  | inl e => exact (get _ _).trans (eq (.inl e)).symm
  | inr i => exact (label a h i).trans (eq (.inr i)).symm

private theorem sparseReadingsAtSeparatedVertices_aux_restrict [Fintype J] {m : ℕ} (rev : GridEdge n → Bool)
    (A : Matrix I (GridPoint n) K) (zero : ∀ i, ∑ v, A i v = 0)
    (S : Set (GridPoint n)) (o : GridPoint m) (q : GridPoint n → GridPoint m)
    (fixed : Fixed q S) (x : PairIndex J ↪ GridPoint n)
    (f : (PairIndex J → Bool) → GridPoint n → GridPoint m ⊕ PairIndex J)
    (scheme : sparseReadingsAtSeparatedVertices_aux_scheme o q x f) (a : PairIndex J → I)
    (li : LinearIndependent K (fun i (v : S) ↦ A (a i) v))
    (cols : LinearIndependent K (fun j i ↦ A (a i) (x j))) :
    ∃ (B : Matrix (StripLabels J) (GridPoint m) K) (r : GridEdge m → Bool),
      HasMinor (gridReadings A rev) (gridReadings B r) ∧ (∀ i, ∑ v, B i v = 0) ∧
      LinearIndependent K (fun i (v : ↥(q '' S)) ↦ B (.inl i) v) ∧
      ∀ j, ∃ c d : K, c ≠ 0 ∧ d ≠ 0 ∧
        B (.inr j) = c • B (.inl (j,false)) + d • B (.inl (j,true)) := by
  let M := A.submatrix a id
  let tags (b) := sparseReadingsAtSeparatedVertices_aux_tag ∘ f b
  obtain ⟨b,unit⟩ := sparseReadingsAtSeparatedVertices_aux_select M x cols tags
    (fun b v hv ↦ congrArg sparseReadingsAtSeparatedVertices_aux_tag (scheme.2.2.1 b v hv))
    (fun b i ↦ by simp only [tags,Function.comp_apply,scheme.2.2.2]; cases b i <;> rfl)
  obtain ⟨C,ind,sol⟩ := sparseReadingsAtSeparatedVertices_aux_solve _ _ unit _ (sparseReadingsAtSeparatedVertices_aux_preserve M q S fixed li)
  obtain ⟨s,hs,minor⟩ := sparseReadingsAtSeparatedVertices_aux_contract A rev a _ _ (scheme.1 b)
  let g := s ∘ Sum.inr
  have nz (i : StripLabels J) : g i ≠ 0 := by
    change s _ ≠ 0
    rcases hs (.inr i) with h|h <;> simp [h]
  let B := sparseReadingsAtSeparatedVertices_aux_test C g
  refine ⟨B,fun e ↦ decide (s (.inl e) ≠ 1),?_,?_,?_,sparseReadingsAtSeparatedVertices_aux_rel C g nz⟩
  · apply minor
    intro w
    rw [sparseReadingsAtSeparatedVertices_aux_outputs o C s hs]
    apply exists_congr
    intro z
    exact and_congr_left' (sparseReadingsAtSeparatedVertices_aux_pins M q (f b) o (congrFun (scheme.2.1 b)) C sol z).symm
  · have ev : C *ᵥ (fun _ ↦ 1) = 0 := by
      symm
      apply (sol _ _).mp
      rw [mulVec_zero,add_zero,sparseReadingsAtSeparatedVertices_aux_compose]
      funext i
      simpa [M,mulVec,dotProduct] using zero (a i)
    have row (i) : ∑ v, C i v = 0 := by simpa [mulVec,dotProduct] using congrFun ev i
    rintro (i|j)
    · change ∑ v, g (.inl i) * C i v = 0
      rw [← Finset.mul_sum,row,mul_zero]
    change ∑ v, g (.inr j) * (C (j,true) v - C (j,false) v) = 0
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,row,row,sub_zero,mul_zero]
  exact ind.units_smul (fun i ↦ Units.mk0 (g (.inl i)) (nz _))

end

section

open Set Matrix Shared Shared.Switch

private theorem sparseReadingsAtSeparatedVertices_aux_borderBound [Fintype J] {m t ω k s : ℕ}
    (bound : sparseReadingsAtSeparatedVertices_aux_bound t ω h k) (route : sparseReadingsAtSeparatedVertices_aux_routing s h)
    (rev : GridEdge n → Bool) (A : Matrix I (GridPoint n) K) (zero : ∀ i, ∑ v, A i v = 0)
    (fin : (ratios (gridReadings A rev)).Finite) (card : (ratios (gridReadings A rev)).ncard ≤ ω)
    (ex : excludes (gridReadings A rev) t)
    (S : Set (GridPoint n)) (o : GridPoint m) (q : GridPoint n → GridPoint m)
    (fixed : Fixed q S) (dep : ∀ v ∈ q '' S, deep s v) (sep : separated s (q '' S))
    (x : PairIndex J ↪ GridPoint n)
    (f : (PairIndex J → Bool) → GridPoint n → GridPoint m ⊕ PairIndex J)
    (scheme : sparseReadingsAtSeparatedVertices_aux_scheme o q x f) (a : PairIndex J → I)
    (li : LinearIndependent K (fun i (v : S) ↦ A (a i) v))
    (cols : LinearIndependent K (fun j i ↦ A (a i) (x j))) : Fintype.card J ≤ 12*k := by
  obtain ⟨B,r,minor,sum,ind,rel⟩ := sparseReadingsAtSeparatedVertices_aux_restrict rev A zero S o q fixed x f scheme a li cols
  have lift {F : Type} {V : Submodule K (F → K)} (hv : CoordinateMinor (gridReadings B r) V) :
      CoordinateMinor (gridReadings A rev) V :=
    (coordinateMinor_iff_hasMinor _ _).mpr (minor.trans ((coordinateMinor_iff_hasMinor _ _).mp hv))
  have sub : ratios (gridReadings B r) ⊆ ratios (gridReadings A rev) := by
    rintro c ⟨m,W,hw,hW⟩
    exact ⟨m,W,lift hw,hW⟩
  let D := B.submatrix id (Subtype.val : ↥(q '' S) → _)
  obtain ⟨N,rk,light⟩ := sparseReadingsAtSeparatedVertices_aux_rank bound (gridReadings B r) D (fin.subset sub)
    ((ncard_le_ncard sub fin).trans card) (fun a ha ↦ ex a (lift ha)) (sparseReadingsAtSeparatedVertices_aux_grid route r B sum _ dep sep)
  apply le_trans (sparseReadingsAtSeparatedVertices_aux_stripCount D N ind ?_ light) (by omega)
  intro j
  obtain ⟨c,d,hc,hd,eq⟩ := rel j
  exact ⟨c,d,hc,hd,funext fun v ↦ congrFun eq v.val⟩

private theorem sparseReadingsAtSeparatedVertices_aux_basis [Fintype R] [Fintype U] (A : Matrix R U K)
    (ind : LinearIndependent K A.row) :
    ∃ y : R ↪ U, LinearIndependent K (fun j i ↦ A i (y j)) := by
  obtain ⟨J,j,inj,span,li⟩ := exists_linearIndependent' K A.col
  let _ := Finite.of_injective j inj
  let _ := Fintype.ofFinite J
  have size : Fintype.card R = Fintype.card J := by
    rw [← finrank_span_eq_card li,span,← Matrix.rank_eq_finrank_span_cols,ind.rank_matrix]
  let e := Fintype.equivOfCardEq size
  exact ⟨e.toEmbedding.trans ⟨j,inj⟩,li.comp e e.injective⟩

private theorem sparseReadingsAtSeparatedVertices_aux_columns [Fintype I] (A : Matrix I (GridPoint n) K)
    (T S : Set (GridPoint n)) (R : Set I)
    (left : LinearIndepOn K (fun i (v : S) ↦ A i v) R)
    (right : LinearIndepOn K (fun i (v : ↥(T \ S)) ↦ A i v) R) :
    ∃ Y ⊆ T \ S, Y.ncard = R.ncard ∧
      ∀ {J : Type} [Fintype J] (x : J ↪ GridPoint n), range x ⊆ Y →
        ∃ a : J ↪ I, LinearIndependent K (fun i (v : S) ↦ A (a i) v) ∧
          LinearIndependent K (fun j i ↦ A (a i) (x j)) := by
  obtain ⟨y,col⟩ := sparseReadingsAtSeparatedVertices_aux_basis (A.submatrix (Subtype.val : R → _) (Subtype.val : ↥(T \ S) → _)) right
  let z : R ↪ GridPoint n := y.trans ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨range z,?_,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (y i).property
  · rw [ncard_range_of_injective z.injective,Nat.card_eq_fintype_card,disjointNonsingularBlocks_aux_card]
  intro J _ x sub
  choose g hg using fun j ↦ sub (mem_range_self j)
  have inj : Injective g := fun i j eq ↦ x.injective ((hg i).symm.trans
    ((congrArg z eq).trans (hg j)))
  let D := A.submatrix (Subtype.val : R → _) x
  have li : LinearIndependent K D.col := by
    have eq : D.col = fun j i ↦ A (i : R).val (z (g j)) := by
      funext j i
      rw [hg]
      rfl
    rw [eq]
    exact col.comp g inj
  obtain ⟨a,ind⟩ := sparseReadingsAtSeparatedVertices_aux_basis Dᵀ li
  let u := a.trans (⟨Subtype.val,Subtype.val_injective⟩ : R ↪ I)
  refine ⟨u,(show LinearIndependent K (fun i (v : S) ↦ A (i : R).val v) from left).comp
    a a.injective,?_⟩
  let M := A.submatrix u x
  exact linearIndependent_col_iff_isUnit.mpr (linearIndependent_row_iff_isUnit.mp
    (show LinearIndependent K M.row from ind))

end

section

open Set Matrix Shared Shared.Switch

private def sparseReadingsAtSeparatedVertices_aux_enough (A : Matrix I (GridPoint n) K) (S Y : Set (GridPoint n)) :=
  ∀ {J : Type} [Fintype J] (x : J ↪ GridPoint n), range x ⊆ Y →
    ∃ a : J ↪ I, LinearIndependent K (fun i (v : S) ↦ A (a i) v) ∧
      LinearIndependent K (fun j i ↦ A (a i) (x j))

private theorem sparseReadingsAtSeparatedVertices_aux_interior [Fintype I] {t ω k s : ℕ}
    (bound : sparseReadingsAtSeparatedVertices_aux_bound t ω h k) (route : sparseReadingsAtSeparatedVertices_aux_routing s h)
    (rev : GridEdge n → Bool) (A : Matrix I (GridPoint n) K) (zero : ∀ i, ∑ v, A i v = 0)
    (fin : (ratios (gridReadings A rev)).Finite) (card : (ratios (gridReadings A rev)).ncard ≤ ω)
    (ex : excludes (gridReadings A rev) t)
    (S Y : Set (GridPoint n)) (choose : sparseReadingsAtSeparatedVertices_aux_enough A S Y) (dis : Disjoint S Y)
    (sep : separated s (S ∪ Y)) (dep : ∀ v ∈ S, deep s v) :
    {v ∈ Y | deep s v}.ncard ≤ k := by
  let Z := {v ∈ Y | deep s v}
  let z : Z ↪ GridPoint n := ⟨Subtype.val,Subtype.val_injective⟩
  obtain ⟨a,li,cols⟩ := choose z (by rintro _ ⟨j,rfl⟩; exact j.property.1)
  let D := A.submatrix a z
  have ind : LinearIndependent K D.row :=
    linearIndependent_row_iff_isUnit.mpr (linearIndependent_col_iff_isUnit.mp
      (show LinearIndependent K D.col from cols))
  have mob : sparseReadingsAtSeparatedVertices_aux_mobile (gridReadings A rev)
      (A.submatrix id (Subtype.val : ↥(S ∪ Z) → _)) h := sparseReadingsAtSeparatedVertices_aux_grid route rev A zero (S ∪ Z)
    (fun v hv ↦ hv.elim (dep v) (fun hz ↦ hz.2))
    (sep.mono (union_subset_union_right _ (fun v hv ↦ hv.1)))
  let l : S ↪ ↥(S ∪ Z) := ⟨Set.inclusion subset_union_left,Set.inclusion_injective _⟩
  let r : Z ↪ ↥(S ∪ Z) := ⟨Set.inclusion subset_union_right,Set.inclusion_injective _⟩
  rw [← disjointNonsingularBlocks_aux_card]
  refine bound _ _ fin card ex mob a l r ?_ li.injective ind.injective
  intro i j eq
  have h : i.val = j.val := congrArg Subtype.val eq
  exact Set.disjoint_left.mp dis (h ▸ i.property) j.property.1

-- Put the chosen side at the top, with increasing column numbers along it.
private def sparseReadingsAtSeparatedVertices_aux_turn (n : ℕ) (i : Bool × Bool) : Equiv.Perm (GridPoint n) :=
  (if i.1 then Equiv.prodComm _ _ else Equiv.refl _).trans
    (Equiv.prodCongr (Equiv.refl _) (if i.2 then Fin.revPerm else Equiv.refl _))

private def sparseReadingsAtSeparatedVertices_aux_gap (u v : GridPoint n) : ℕ :=
  max (Nat.dist u.1.val v.1.val) (Nat.dist u.2.val v.2.val)

private def sparseReadingsAtSeparatedVertices_aux_step (u v : GridPoint n) : Prop :=
  Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val = 1

private theorem sparseReadingsAtSeparatedVertices_aux_symmetry (i : Bool × Bool) (u v : GridPoint n) (s : ℕ) :
    let e := sparseReadingsAtSeparatedVertices_aux_turn n i
    sparseReadingsAtSeparatedVertices_aux_gap (e u) (e v) = sparseReadingsAtSeparatedVertices_aux_gap u v ∧ (deep s (e u) ↔ deep s u) ∧
    (sparseReadingsAtSeparatedVertices_aux_step (e u) (e v) ↔ sparseReadingsAtSeparatedVertices_aux_step u v) := by
  rcases i with ⟨_|_,_|_⟩ <;>
    simp [sparseReadingsAtSeparatedVertices_aux_turn,sparseReadingsAtSeparatedVertices_aux_gap,deep,sparseReadingsAtSeparatedVertices_aux_step,Fin.rev,Nat.dist] <;> omega

private theorem sparseReadingsAtSeparatedVertices_aux_edge (u v : GridPoint n) (adj : sparseReadingsAtSeparatedVertices_aux_step u v) :
    ∃ e, (grid n).joins e u v := by
  have forward (x y : GridPoint n)
      (a : (x.1.val+1 = y.1.val ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ x.2.val+1 = y.2.val)) :
      ∃ e, (grid n).tail e = x ∧ (grid n).head e = y := by
    rcases a with ⟨h,k⟩|⟨h,k⟩
    · exact ⟨.inl (⟨x.1.val,by omega⟩,x.2),rfl,Prod.ext (Fin.ext h) k⟩
    exact ⟨.inr (x.1,⟨x.2.val,by omega⟩),rfl,Prod.ext h (Fin.ext k)⟩
  unfold sparseReadingsAtSeparatedVertices_aux_step Nat.dist at adj
  by_cases h : u.1.val + u.2.val < v.1.val + v.2.val
  · obtain ⟨e,he⟩ := forward u v (by simp only [Fin.ext_iff]; omega)
    exact ⟨e,.inl he⟩
  obtain ⟨e,he⟩ := forward v u (by simp only [Fin.ext_iff]; omega)
  exact ⟨e,.inr he⟩

private theorem sparseReadingsAtSeparatedVertices_aux_distinct (m : ℕ) (o : GridPoint m) :
    BoxGrid.Distinct (sparseReadingsAtSeparatedVertices_aux_strips m J o).tail (sparseReadingsAtSeparatedVertices_aux_strips m J o).head := by
  have simple : BoxGrid.Distinct (grid m).tail (grid m).head := by
    constructor
    · rintro (e|e) <;> simp [grid,Prod.ext_iff,Fin.ext_iff]
    rintro (e|e) (f|f) <;> simp [grid,Prod.ext_iff,Fin.ext_iff] <;> omega
  constructor
  · rintro (e|i|j)
    · exact fun h ↦ simple.1 e (Sum.inl.inj h)
    all_goals simp [sparseReadingsAtSeparatedVertices_aux_strips,foot,tip]
  rintro (e|i|j) (f|k|l) <;> simp [sparseReadingsAtSeparatedVertices_aux_strips,foot,tip]
  exact simple.2 e f

end

section

open Set Shared Shared.Switch

private theorem sparseReadingsAtSeparatedVertices_aux_line {D : Type} (w : GridPoint n → D)
    (P : GridPoint n → Prop) (step : ∀ u v, sparseReadingsAtSeparatedVertices_aux_step u v → P u → P v → w u = w v)
    (f : Fin (n+1) → GridPoint n)
    (next : ∀ i j, i.val + 1 = j.val → sparseReadingsAtSeparatedVertices_aux_step (f i) (f j))
    (a b : Fin (n+1)) (part : ∀ i, min a.val b.val ≤ i.val → i.val ≤ max a.val b.val → P (f i)) :
    w (f a) = w (f b) := by
  have go (x y : Fin (n+1)) (le : x.val ≤ y.val)
      (inside : ∀ i, x.val ≤ i.val → i.val ≤ y.val → P (f i)) : w (f x) = w (f y) := by
    have reach (k : ℕ) (ge : x.val ≤ k) : ∀ h : k ≤ y.val, w (f x) = w (f ⟨k,by omega⟩) := by
      induction k, ge using Nat.le_induction with
      | base => intro h; rfl
      | succ k ge ih =>
        intro h
        refine (ih (by omega)).trans (step _ _ (next _ _ rfl) (inside _ ge (by simp; omega)) ?_)
        exact inside _ (by simp; omega) (by simp; omega)
    exact reach y.val le le_rfl
  rcases le_total a.val b.val with le|le
  · exact go a b le (fun i hi hj ↦ part i (by omega) (by omega))
  exact (go b a le (fun i hi hj ↦ part i (by omega) (by omega))).symm

private theorem sparseReadingsAtSeparatedVertices_aux_ground {D : Type} (w : GridPoint n → D)
    (P : GridPoint n → Prop) (step : ∀ u v, sparseReadingsAtSeparatedVertices_aux_step u v → P u → P v → w u = w v)
    (s d : Fin (n+1)) (lt : d.val < s.val)
    (rim : ∀ x y : Fin (n+1), (x.val ≤ s.val ∨ y.val ≤ s.val) →
      (x.val = 0 ∨ y ≠ d) → P (x,y))
    (corner : GridPoint n) (cx : corner.1.val = s.val+1) (cy : corner.2.val = s.val+1)
    (pc : P corner)
    (u : GridPoint n) (pu : P u) (out : u.1.val ≤ s.val ∨ u.2.val ≤ s.val ∨ u = corner) :
    w u = w corner := by
  have row (x y z : Fin (n+1)) (inrow : ∀ i, min x.val y.val ≤ i.val →
      i.val ≤ max x.val y.val → P (i,z)) : w (x,z) = w (y,z) :=
    sparseReadingsAtSeparatedVertices_aux_line w P step (fun i ↦ (i,z))
      (by intro i j e; simp [sparseReadingsAtSeparatedVertices_aux_step,Nat.dist]; omega) _ _ inrow
  have col (x y z : Fin (n+1)) (incol : ∀ i, min y.val z.val ≤ i.val →
      i.val ≤ max y.val z.val → P (x,i)) : w (x,y) = w (x,z) :=
    sparseReadingsAtSeparatedVertices_aux_line w P step (fun i ↦ (x,i))
      (by intro i j e; simp [sparseReadingsAtSeparatedVertices_aux_step,Nat.dist]; omega) _ _ incol
  have base (x : Fin (n+1)) : w (x,s) = w corner := by
    have line (i) := rim i s (.inr le_rfl) (.inr (by omega))
    refine (row x corner.1 s (fun i _ _ ↦ line i)).trans (step _ _ ?_ (line _) pc)
    simp [sparseReadingsAtSeparatedVertices_aux_step,Nat.dist,cy]
  rcases u with ⟨x,y⟩
  by_cases eq : (x,y) = corner
  · rw [eq]
  have side : x.val ≤ s.val ∨ y.val ≤ s.val := out.imp_right (fun h ↦ h.resolve_right eq)
  by_cases low : y.val < d.val
  · refine (row x 0 y (fun i _ _ ↦ rim _ _ (.inr (by omega)) (.inr (by omega)))).trans ?_
    exact (col 0 y s (fun i _ _ ↦ rim _ _ (.inl (by simp)) (.inl rfl))).trans (base _)
  refine (col x y s ?_).trans (base _)
  intro i lo hi
  by_cases e : i = y
  · exact e.symm ▸ pu
  exact rim x i (by omega) (.inr (by omega))

end

section

open Set Shared Shared.Switch

-- Only the outer end of a strip changes ownership. The two cells on
-- either side of each seam stay in their respective strips.
private structure sparseReadingsAtSeparatedVertices_aux_intervals (n : ℕ) (J : Type) where
  a : J → Fin (n+1)
  b : J → Fin (n+1)
  pos : ∀ j, 0 < (a j).val
  gap : ∀ j, (a j).val + 4 ≤ (b j).val
  dis : ∀ j k, j ≠ k → (b j).val < (a k).val ∨ (b k).val < (a j).val

variable (L : sparseReadingsAtSeparatedVertices_aux_intervals n J) (d : Fin (n+1))

private def sparseReadingsAtSeparatedVertices_aux_end (i : PairIndex J) : Fin (n+1) :=
  if i.2 then L.b i.1 else L.a i.1

private def sparseReadingsAtSeparatedVertices_aux_interval (i : PairIndex J) (x : Fin (n+1)) : Prop :=
  (L.a i.1).val ≤ x.val ∧ x.val ≤ (L.b i.1).val ∧
    (if i.2 then (L.a i.1).val + 3 ≤ x.val else x.val ≤ (L.a i.1).val + 2)

private theorem sparseReadingsAtSeparatedVertices_aux_unique {i j : PairIndex J} {x : Fin (n+1)}
    (hi : sparseReadingsAtSeparatedVertices_aux_interval L i x) (hj : sparseReadingsAtSeparatedVertices_aux_interval L j x) : i = j := by
  rcases i with ⟨i,_|_⟩ <;> rcases j with ⟨j,_|_⟩ <;>
    simp [sparseReadingsAtSeparatedVertices_aux_interval] at hi hj ⊢ <;> by_cases h : i = j
  all_goals first | (subst j; first | trivial | omega) | (have := L.dis i j h; omega)

private theorem sparseReadingsAtSeparatedVertices_aux_endpoint (i : PairIndex J) : sparseReadingsAtSeparatedVertices_aux_interval L i (sparseReadingsAtSeparatedVertices_aux_end L i) := by
  rcases i with ⟨j,_|_⟩ <;> have := L.gap j <;> simp [sparseReadingsAtSeparatedVertices_aux_interval,sparseReadingsAtSeparatedVertices_aux_end] <;> omega

private def sparseReadingsAtSeparatedVertices_aux_positions : PairIndex J ↪ GridPoint n :=
  ⟨fun i ↦ (sparseReadingsAtSeparatedVertices_aux_end L i,d),by
    intro i j eq
    have e : sparseReadingsAtSeparatedVertices_aux_end L i = sparseReadingsAtSeparatedVertices_aux_end L j := congrArg Prod.fst eq
    exact sparseReadingsAtSeparatedVertices_aux_unique L (e ▸ sparseReadingsAtSeparatedVertices_aux_endpoint L i) (sparseReadingsAtSeparatedVertices_aux_endpoint L j)⟩

private def sparseReadingsAtSeparatedVertices_aux_member (b : PairIndex J → Bool) (i : PairIndex J) (v : GridPoint n) :=
  v.2 = d ∧ sparseReadingsAtSeparatedVertices_aux_interval L i v.1 ∧ (v.1 = sparseReadingsAtSeparatedVertices_aux_end L i → b i = true)

private def sparseReadingsAtSeparatedVertices_aux_paint {m : ℕ} (q : GridPoint n → GridPoint m)
    (b : PairIndex J → Bool) (v : GridPoint n) : GridPoint m ⊕ PairIndex J :=
  if h : ∃ i, sparseReadingsAtSeparatedVertices_aux_member L d b i v then .inr h.choose else .inl (q v)

private theorem sparseReadingsAtSeparatedVertices_aux_painted {m : ℕ} (q : GridPoint n → GridPoint m)
    (b : PairIndex J → Bool) (v : GridPoint n) (i : PairIndex J) :
    sparseReadingsAtSeparatedVertices_aux_paint L d q b v = .inr i ↔ sparseReadingsAtSeparatedVertices_aux_member L d b i v := by
  unfold sparseReadingsAtSeparatedVertices_aux_paint
  split
  · rename_i h
    constructor
    · rintro eq
      exact (Sum.inr.inj eq) ▸ h.choose_spec
    exact fun hi ↦ congrArg Sum.inr (sparseReadingsAtSeparatedVertices_aux_unique L h.choose_spec.2.1 hi.2.1)
  rename_i h
  exact iff_of_false (by simp) (fun hi ↦ h ⟨i,hi⟩)

private theorem sparseReadingsAtSeparatedVertices_aux_blank {m : ℕ} (q : GridPoint n → GridPoint m)
    (b : PairIndex J → Bool) (v : GridPoint n) (h : v.1.val = 0 ∨ v.2 ≠ d) :
    sparseReadingsAtSeparatedVertices_aux_paint L d q b v = .inl (q v) := by
  apply dite_eq_right
  rintro ⟨i,hd,⟨lo,_⟩,_⟩
  have := L.pos i.1
  rcases h with h|h
  · omega
  exact h hd

private theorem sparseReadingsAtSeparatedVertices_aux_seam (j : J) :
    ∃ x y : Fin (n+1), x.val + 1 = y.val ∧ ∀ b,
      sparseReadingsAtSeparatedVertices_aux_member L d b (j,false) (x,d) ∧ sparseReadingsAtSeparatedVertices_aux_member L d b (j,true) (y,d) := by
  have := L.gap j
  refine ⟨⟨(L.a j).val+2,by omega⟩,⟨(L.a j).val+3,by omega⟩,rfl,?_⟩
  intro b
  simp [sparseReadingsAtSeparatedVertices_aux_member,sparseReadingsAtSeparatedVertices_aux_interval,sparseReadingsAtSeparatedVertices_aux_end,Fin.ext_iff]
  omega

private theorem sparseReadingsAtSeparatedVertices_aux_stripTied {D : Type} (w : GridPoint n → D)
    (b : PairIndex J → Bool) (i : PairIndex J)
    (step : ∀ u v, sparseReadingsAtSeparatedVertices_aux_step u v → sparseReadingsAtSeparatedVertices_aux_member L d b i u → sparseReadingsAtSeparatedVertices_aux_member L d b i v → w u = w v)
    (u v : GridPoint n) (hu : sparseReadingsAtSeparatedVertices_aux_member L d b i u) (hv : sparseReadingsAtSeparatedVertices_aux_member L d b i v) :
    w u = w v := by
  rcases u with ⟨x,y⟩
  rcases v with ⟨z,r⟩
  obtain ⟨rfl,hx⟩ : y = d ∧ _ := hu
  have eq : r = y := hv.1
  subst r
  apply sparseReadingsAtSeparatedVertices_aux_line w _ step (fun i ↦ (i,y)) (by intro i j h; simp [sparseReadingsAtSeparatedVertices_aux_step,Nat.dist]; omega) x z
  intro k lo hi
  rcases i with ⟨j,_|_⟩ <;>
    simp [sparseReadingsAtSeparatedVertices_aux_member,sparseReadingsAtSeparatedVertices_aux_interval,sparseReadingsAtSeparatedVertices_aux_end,Fin.ext_iff] at hx hv ⊢
  all_goals cases he : b (j,_) <;> simp [he] at hx hv ⊢ <;> omega

end

section

open Set Shared Shared.Switch

variable {m : ℕ}

private def sparseReadingsAtSeparatedVertices_aux_crop (s : Fin (n+1)) (q : GridPoint n → GridPoint m)
    (p : GridPoint m → GridPoint n) :=
  (∀ v, (p v).1.val = v.1.val+s.val+1 ∧ (p v).2.val = v.2.val+s.val+1) ∧
  (∀ v, q (p v) = v) ∧
  (∀ u, u.1.val ≤ s.val ∨ u.2.val ≤ s.val → q u = (0,0)) ∧
  (∀ u, s.val < u.1.val → s.val < u.2.val → p (q u) = u)

private theorem sparseReadingsAtSeparatedVertices_aux_square (s : Fin (n+1)) (size : m+s.val+1 = n) :
    ∃ (q : GridPoint n → GridPoint m) (p : GridPoint m → GridPoint n), sparseReadingsAtSeparatedVertices_aux_crop s q p := by
  let p : GridPoint m → GridPoint n :=
    fun x ↦ (⟨x.1.val+s.val+1,by omega⟩,⟨x.2.val+s.val+1,by omega⟩)
  let q : GridPoint n → GridPoint m := fun x ↦
    if x.1.val ≤ s.val ∨ x.2.val ≤ s.val then (0,0) else
      (⟨x.1.val-(s.val+1),by omega⟩,⟨x.2.val-(s.val+1),by omega⟩)
  refine ⟨q,p,fun _ ↦ ⟨rfl,rfl⟩,?_,fun u hu ↦ ite_eq_left hu,?_⟩
  · intro v
    have ok : ¬ ((p v).1.val ≤ s.val ∨ (p v).2.val ≤ s.val) := by
      simp only [p]
      omega
    unfold q
    rw [ite_eq_right ok]
    simp [p]
  intro u hx hy
  unfold q
  rw [ite_eq_right (by omega)]
  simp only [p,Prod.ext_iff,Fin.ext_iff]
  omega

private theorem sparseReadingsAtSeparatedVertices_aux_margin (s : Fin (n+1)) (size : m+s.val+1 = n)
    (q : GridPoint n → GridPoint m) (p : GridPoint m → GridPoint n)
    (C : sparseReadingsAtSeparatedVertices_aux_crop s q p) (side : Bool × Bool) (S : Set (GridPoint n))
    (dep : ∀ v ∈ S, deep (4*s.val+20) v) (sep : separated (4*s.val+20) S) :
    let f := q ∘ sparseReadingsAtSeparatedVertices_aux_turn n side
    Fixed f S ∧ (∀ u ∈ f '' S, deep s.val u) ∧ separated s.val (f '' S) := by
  let e := sparseReadingsAtSeparatedVertices_aux_turn n side
  intro f
  have inside (v) (hv : v ∈ S) : deep (4*s.val+20) (e v) :=
    (sparseReadingsAtSeparatedVertices_aux_symmetry side v v _).2.1.mpr (dep v hv)
  have coords (v) (hv : v ∈ S) :
      (e v).1.val = (f v).1.val+s.val+1 ∧ (e v).2.val = (f v).2.val+s.val+1 := by
    have h := inside v hv
    unfold deep at h
    have eq : p (f v) = e v := C.2.2.2 (e v) (by omega) (by omega)
    exact eq ▸ C.1 (f v)
  have deep' : ∀ u ∈ f '' S, deep s.val u := by
    rintro _ ⟨v,hv,rfl⟩
    have := coords v hv
    have h := inside v hv
    unfold deep at *
    omega
  refine ⟨?_,deep',?_⟩
  · intro v hv u eq
    have hs := coords v hv
    have h := inside v hv
    have out : ¬ ((e u).1.val ≤ s.val ∨ (e u).2.val ≤ s.val) := by
      intro low
      have he : f v = (0,0) := eq.symm.trans (C.2.2.1 _ low)
      rw [he] at hs
      simp at hs
      unfold deep at h
      omega
    apply e.injective
    have id : p (f u) = e u := C.2.2.2 (e u) (by omega) (by omega)
    rw [eq] at id
    exact id.symm.trans (C.2.2.2 (e v) (by omega) (by omega))
  rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩ ne
  have dist : 4*s.val+20 ≤ sparseReadingsAtSeparatedVertices_aux_gap (e v) (e w) := by
    rw [show sparseReadingsAtSeparatedVertices_aux_gap (e v) (e w) = _ from (sparseReadingsAtSeparatedVertices_aux_symmetry side v w 0).1]
    exact sep hv hw (fun h ↦ ne (congrArg f h))
  have a := coords v hv
  have b := coords w hw
  unfold sparseReadingsAtSeparatedVertices_aux_gap Nat.dist at dist
  unfold Nat.dist
  omega

private theorem sparseReadingsAtSeparatedVertices_aux_lift (side : Bool × Bool) {a b : GridPoint n} (adj : sparseReadingsAtSeparatedVertices_aux_step a b) :
    ∃ i, (grid n).joins i ((sparseReadingsAtSeparatedVertices_aux_turn n side).symm a) ((sparseReadingsAtSeparatedVertices_aux_turn n side).symm b) := by
  apply sparseReadingsAtSeparatedVertices_aux_edge
  apply (sparseReadingsAtSeparatedVertices_aux_symmetry side _ _ 0).2.2.mp
  simpa using adj

-- A connected fibre and an edge for each required pair suffice; extra
-- edges of the original grid are discarded.
private theorem sparseReadingsAtSeparatedVertices_aux_model (side : Bool × Bool) (o : GridPoint m)
    (g : GridPoint n → GridPoint m ⊕ PairIndex J) (onto : Surjective g)
    (connected : ∀ i (w : GridPoint n → ZMod 2),
      (∀ u v, sparseReadingsAtSeparatedVertices_aux_step u v → g u = i → g v = i → w u = w v) →
      ∀ u v, g u = i → g v = i → w u = w v)
    (edges : ∀ e, ∃ u v, sparseReadingsAtSeparatedVertices_aux_step u v ∧ g u = (sparseReadingsAtSeparatedVertices_aux_strips m J o).tail e ∧
      g v = (sparseReadingsAtSeparatedVertices_aux_strips m J o).head e) :
    Switch.Model (grid n).tail (grid n).head (sparseReadingsAtSeparatedVertices_aux_strips m J o).tail
      (sparseReadingsAtSeparatedVertices_aux_strips m J o).head (g ∘ sparseReadingsAtSeparatedVertices_aux_turn n side) := by
  let f := sparseReadingsAtSeparatedVertices_aux_turn n side
  refine ⟨onto.comp f.surjective,?_,sparseReadingsAtSeparatedVertices_aux_distinct _ _,?_⟩
  · intro i w eq u hu v hv
    have step : ∀ x y, sparseReadingsAtSeparatedVertices_aux_step x y → g x = i → g y = i → (w ∘ f.symm) x = (w ∘ f.symm) y := by
      intro x y h hx hy
      have a : g (f (f.symm x)) = i := by simpa
      have b : g (f (f.symm y)) = i := by simpa
      obtain ⟨j,hj⟩ := sparseReadingsAtSeparatedVertices_aux_lift side h
      change (grid n).joins j (f.symm x) (f.symm y) at hj
      rcases hj with ⟨l,r⟩|⟨l,r⟩
      · exact (congrArg w l).symm.trans ((eq j (l.symm ▸ a) (r.symm ▸ b)).trans (congrArg w r))
      exact (congrArg w r).symm.trans ((eq j (l.symm ▸ b) (r.symm ▸ a)).symm.trans (congrArg w l))
    simpa using connected i _ step (f u) (f v) hu hv
  intro i
  obtain ⟨u,v,adj,hu,hv⟩ := edges i
  obtain ⟨j,hj⟩ := sparseReadingsAtSeparatedVertices_aux_lift side adj
  refine ⟨j,?_⟩
  rcases hj with ⟨l,r⟩|⟨l,r⟩ <;> simp [l,r,hu,hv]

end

section

open Set Shared Shared.Switch

variable {m : ℕ}

private theorem sparseReadingsAtSeparatedVertices_aux_paintedModel (L : sparseReadingsAtSeparatedVertices_aux_intervals n J) (s d : Fin (n+1)) (lt : d.val < s.val)
    (q : GridPoint n → GridPoint m) (p : GridPoint m → GridPoint n)
    (C : sparseReadingsAtSeparatedVertices_aux_crop s q p) (side : Bool × Bool) (b : PairIndex J → Bool) :
    let o : GridPoint m := (0,0)
    Switch.Model (grid n).tail (grid n).head (sparseReadingsAtSeparatedVertices_aux_strips m J o).tail
      (sparseReadingsAtSeparatedVertices_aux_strips m J o).head (sparseReadingsAtSeparatedVertices_aux_paint L d q b ∘ sparseReadingsAtSeparatedVertices_aux_turn n side) := by
  intro o
  let g := sparseReadingsAtSeparatedVertices_aux_paint L d q b
  have inner (v) : g (p v) = .inl v := by
    have h := C.1 v
    exact (sparseReadingsAtSeparatedVertices_aux_blank L d q b _ (.inr (by omega))).trans (congrArg Sum.inl (C.2.1 v))
  have strip (i) : ∃ x, g (x,d) = .inr i := by
    rcases i with ⟨j,t⟩
    obtain ⟨x,y,_,mem⟩ := sparseReadingsAtSeparatedVertices_aux_seam L d j
    cases t
    · exact ⟨x,(sparseReadingsAtSeparatedVertices_aux_painted L d q b _ _).mpr (mem b).1⟩
    exact ⟨y,(sparseReadingsAtSeparatedVertices_aux_painted L d q b _ _).mpr (mem b).2⟩
  have rim (x y : Fin (n+1)) (out : x.val ≤ s.val ∨ y.val ≤ s.val)
      (off : x.val = 0 ∨ y ≠ d) : g (x,y) = .inl o :=
    (sparseReadingsAtSeparatedVertices_aux_blank L d q b _ off).trans (congrArg Sum.inl (C.2.2.1 _ out))
  have back (u z) (hu : g u = .inl z) : q u = z := by
    unfold g sparseReadingsAtSeparatedVertices_aux_paint at hu
    split at hu
    · contradiction
    exact Sum.inl.inj hu
  refine sparseReadingsAtSeparatedVertices_aux_model side o g ?_ ?_ ?_
  · rintro (v|i)
    · exact ⟨p v,inner v⟩
    obtain ⟨x,hx⟩ := strip i
    exact ⟨(x,d),hx⟩
  · rintro (z|i) w step u v hu hv
    · have get (x) (hx : g x = .inl z) :
          x.1.val ≤ s.val ∨ x.2.val ≤ s.val ∨ x = p z := by
        by_cases h : x.1.val ≤ s.val ∨ x.2.val ≤ s.val
        · tauto
        exact .inr (.inr ((C.2.2.2 x (by omega) (by omega)).symm.trans
          (congrArg p (back _ _ hx))))
      by_cases hz : z = o
      · subst z
        have same (x) (hx : g x = .inl o) :=
          sparseReadingsAtSeparatedVertices_aux_ground w (fun u ↦ g u = .inl o) step s d lt rim (p o)
            (by simpa [o] using (C.1 o).1) (by simpa [o] using (C.1 o).2)
            (inner o) x hx (get x hx)
        exact (same u hu).trans (same v hv).symm
      have fixed (x) (hx : g x = .inl z) : x = p z := by
        have far : ¬(x.1.val ≤ s.val ∨ x.2.val ≤ s.val) :=
          fun h ↦ hz ((back _ _ hx).symm.trans (C.2.2.1 _ h))
        exact C.2.2.2 x (by omega) (by omega) |>.symm.trans (congrArg p (back _ _ hx))
      rw [fixed _ hu,fixed _ hv]
    have mem := sparseReadingsAtSeparatedVertices_aux_painted L d q b
    apply sparseReadingsAtSeparatedVertices_aux_stripTied L d w b i _ _ _ ((mem u i).mp hu) ((mem v i).mp hv)
    exact fun x y h hx hy ↦ step _ _ h ((mem x i).mpr hx) ((mem y i).mpr hy)
  rintro (e|i|j)
  · let u := (grid m).tail e
    let v := (grid m).head e
    have adj : sparseReadingsAtSeparatedVertices_aux_step u v := by
      cases e <;> simp [u,v,grid,sparseReadingsAtSeparatedVertices_aux_step,Nat.dist]
    refine ⟨p u,p v,?_,inner u,inner v⟩
    unfold sparseReadingsAtSeparatedVertices_aux_step Nat.dist at *
    have a := C.1 u
    have c := C.1 v
    omega
  · obtain ⟨x,hx⟩ := strip i
    let y : Fin (n+1) := ⟨d.val+1,by omega⟩
    refine ⟨(x,y),(x,d),?_,rim x y (.inr (by simp only [y]; omega)) (.inr ?_),hx⟩
    · simp [sparseReadingsAtSeparatedVertices_aux_step,Nat.dist,y]
    simp [y,Fin.ext_iff]
  obtain ⟨x,y,xy,hxy⟩ := sparseReadingsAtSeparatedVertices_aux_seam L d j
  refine ⟨(x,d),(y,d),?_,(sparseReadingsAtSeparatedVertices_aux_painted L d q b _ _).mpr (hxy b).1,
    (sparseReadingsAtSeparatedVertices_aux_painted L d q b _ _).mpr (hxy b).2⟩
  simp [sparseReadingsAtSeparatedVertices_aux_step,Nat.dist,← xy]

end

section

open Set Shared Shared.Switch

private theorem sparseReadingsAtSeparatedVertices_aux_paintedScheme {m : ℕ} (L : sparseReadingsAtSeparatedVertices_aux_intervals n J) (s d : Fin (n+1))
    (lt : d.val < s.val) (q : GridPoint n → GridPoint m) (p : GridPoint m → GridPoint n)
    (C : sparseReadingsAtSeparatedVertices_aux_crop s q p) (side : Bool × Bool) :
    let e := sparseReadingsAtSeparatedVertices_aux_turn n side
    sparseReadingsAtSeparatedVertices_aux_scheme (0,0) (q ∘ e) ((sparseReadingsAtSeparatedVertices_aux_positions L d).trans e.symm.toEmbedding)
      (fun b ↦ sparseReadingsAtSeparatedVertices_aux_paint L d q b ∘ e) := by
  intro e
  refine ⟨sparseReadingsAtSeparatedVertices_aux_paintedModel L s d lt q p C side,?_,?_,?_⟩
  · intro b
    funext v
    simp only [Function.comp_apply,sparseReadingsAtSeparatedVertices_aux_paint]
    split
    · rename_i h
      have eq : (e v).2 = d := h.choose_spec.1
      exact (C.2.2.1 (e v) (.inr (by omega))).symm
    rfl
  · intro b v out
    have same : ∀ i, sparseReadingsAtSeparatedVertices_aux_member L d b i (e v) ↔ sparseReadingsAtSeparatedVertices_aux_member L d (fun _ ↦ false) i (e v) := by
      intro i
      by_cases h : (e v).2 = d
      · have off : (e v).1 ≠ sparseReadingsAtSeparatedVertices_aux_end L i := by
          intro hi
          apply out
          refine ⟨i,e.injective ?_⟩
          change e (e.symm (sparseReadingsAtSeparatedVertices_aux_positions L d i)) = e v
          rw [e.apply_symm_apply]
          exact Prod.ext hi.symm h.symm
        simp [sparseReadingsAtSeparatedVertices_aux_member,off]
      simp [sparseReadingsAtSeparatedVertices_aux_member,h]
    cases h : sparseReadingsAtSeparatedVertices_aux_paint L d q b (e v) with
    | inl z =>
      have none : ¬ ∃ i, sparseReadingsAtSeparatedVertices_aux_member L d b i (e v) := by
        rintro ⟨i,hi⟩
        have := (sparseReadingsAtSeparatedVertices_aux_painted L d q b _ _).mpr hi
        rw [h] at this
        contradiction
      have none' : ¬ ∃ i, sparseReadingsAtSeparatedVertices_aux_member L d (fun _ ↦ false) i (e v) :=
        fun ⟨i,hi⟩ ↦ none ⟨i,(same i).mpr hi⟩
      simp only [Function.comp_apply,sparseReadingsAtSeparatedVertices_aux_paint,dite_eq_right none,dite_eq_right none']
    | inr i =>
      exact h.trans ((sparseReadingsAtSeparatedVertices_aux_painted L d q _ _ i).mpr ((same i).mp
        ((sparseReadingsAtSeparatedVertices_aux_painted L d q b _ _).mp h))).symm
  intro b i
  change sparseReadingsAtSeparatedVertices_aux_paint L d q b (e (e.symm (sparseReadingsAtSeparatedVertices_aux_positions L d i))) = _
  rw [e.apply_symm_apply]
  split
  · rename_i onBit
    exact (sparseReadingsAtSeparatedVertices_aux_painted L d q b _ i).mpr ⟨rfl,sparseReadingsAtSeparatedVertices_aux_endpoint L i,fun _ ↦ onBit⟩
  rename_i off
  have none : ¬ ∃ j, sparseReadingsAtSeparatedVertices_aux_member L d b j (sparseReadingsAtSeparatedVertices_aux_positions L d i) := by
    rintro ⟨j,_,mem,bit⟩
    have eq : j = i := sparseReadingsAtSeparatedVertices_aux_unique L mem (sparseReadingsAtSeparatedVertices_aux_endpoint L i)
    subst j
    exact off (bit rfl)
  unfold sparseReadingsAtSeparatedVertices_aux_paint
  rw [dite_eq_right none]
  exact congrArg Sum.inl (C.2.2.1 _ (.inr lt.le))

end

section

open Set Shared Shared.Switch

private def sparseReadingsAtSeparatedVertices_aux_row (Y : Set (GridPoint n)) (side : Bool × Bool) (d : Fin (n+1)) :=
  {x : Fin (n+1) | (sparseReadingsAtSeparatedVertices_aux_turn n side).symm (x,d) ∈ Y}

private theorem sparseReadingsAtSeparatedVertices_aux_pairs {s k : ℕ} (Y : Set (GridPoint n))
    (sep : separated (4*s+20) Y) (side : Bool × Bool) (d : Fin (n+1))
    (many : 2*k+1 ≤ (sparseReadingsAtSeparatedVertices_aux_row Y side d).ncard) :
    ∃ L : sparseReadingsAtSeparatedVertices_aux_intervals n (Fin k),
      range ((sparseReadingsAtSeparatedVertices_aux_positions L d).trans (sparseReadingsAtSeparatedVertices_aux_turn n side).symm.toEmbedding) ⊆ Y := by
  let e := sparseReadingsAtSeparatedVertices_aux_turn n side
  let T := (sparseReadingsAtSeparatedVertices_aux_row Y side d).toFinset
  have size : 2*k+1 ≤ T.card := by
    unfold T
    rw [Set.toFinset_card,disjointNonsingularBlocks_aux_card]
    exact many
  let f := T.orderEmbOfFin rfl
  have mem (j : Fin T.card) : e.symm (f j,d) ∈ Y :=
    show f j ∈ sparseReadingsAtSeparatedVertices_aux_row Y side d from Set.mem_toFinset.mp (T.orderEmbOfFin_mem rfl j)
  have gap (i j : Fin T.card) (lt : i < j) : (f i).val + 4 ≤ (f j).val := by
    have h : (f i).val < (f j).val := f.strictMono lt
    have ne : e.symm (f i,d) ≠ e.symm (f j,d) :=
      fun eq ↦ (ne_of_lt (f.strictMono lt)) (congrArg Prod.fst (e.symm.injective eq))
    have r := sep (mem i) (mem j) ne
    change 4*s+20 ≤ sparseReadingsAtSeparatedVertices_aux_gap _ _ at r
    have eq : sparseReadingsAtSeparatedVertices_aux_gap (e (e.symm (f i,d))) (e (e.symm (f j,d))) = _ :=
      (sparseReadingsAtSeparatedVertices_aux_symmetry side (e.symm (f i,d)) (e.symm (f j,d)) s).1
    rw [← eq,e.apply_symm_apply,e.apply_symm_apply] at r
    simp only [sparseReadingsAtSeparatedVertices_aux_gap,Nat.dist] at r
    omega
  let a : Fin k → Fin T.card := fun i ↦ ⟨2*i.val+1,by omega⟩
  let b : Fin k → Fin T.card := fun i ↦ ⟨2*i.val+2,by omega⟩
  have pos (i) : 0 < (f (a i)).val := by
    have g := gap ⟨0,by omega⟩ (a i) (by simp [a,Fin.lt_def])
    omega
  have wide (i) := gap (a i) (b i) (by simp [a,b,Fin.lt_def])
  have dis (i j : Fin k) (ne : i ≠ j) :
      (f (b i)).val < (f (a j)).val ∨ (f (b j)).val < (f (a i)).val := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact .inl (f.strictMono (by simp only [Fin.lt_def,a,b]; omega))
    exact .inr (f.strictMono (by simp only [Fin.lt_def,a,b]; omega))
  refine ⟨⟨fun i ↦ f (a i),fun i ↦ f (b i),pos,wide,dis⟩,?_⟩
  rintro _ ⟨⟨i,_|_⟩,rfl⟩
  · exact mem (a i)
  exact mem (b i)

private theorem sparseReadingsAtSeparatedVertices_aux_sideBound {t ω k : ℕ} (s : Fin (n+1)) (large : s.val < n)
    (bound : sparseReadingsAtSeparatedVertices_aux_bound t ω h k) (route : sparseReadingsAtSeparatedVertices_aux_routing s.val h)
    (rev : GridEdge n → Bool) (A : Matrix I (GridPoint n) K) (zero : ∀ i, ∑ v, A i v = 0)
    (fin : (ratios (gridReadings A rev)).Finite) (card : (ratios (gridReadings A rev)).ncard ≤ ω)
    (ex : excludes (gridReadings A rev) t)
    (S Y : Set (GridPoint n)) (choose : sparseReadingsAtSeparatedVertices_aux_enough A S Y)
    (sep : separated (4*s.val+20) (S ∪ Y)) (dep : ∀ v ∈ S, deep (4*s.val+20) v)
    (side : Bool × Bool) (d : Fin (n+1)) (lt : d.val < s.val) :
    (sparseReadingsAtSeparatedVertices_aux_row Y side d).ncard ≤ 24*k+12 := by
  by_contra! many
  obtain ⟨L,sub⟩ := sparseReadingsAtSeparatedVertices_aux_pairs (k := 12*k+1) Y (sep.mono subset_union_right) side d (by omega)
  let m := n-(s.val+1)
  have size : m+s.val+1 = n := by unfold m; omega
  obtain ⟨q,p,C⟩ := sparseReadingsAtSeparatedVertices_aux_square s size
  obtain ⟨fixed,deep',apart⟩ := sparseReadingsAtSeparatedVertices_aux_margin s size q p C side S dep (sep.mono subset_union_left)
  let x := (sparseReadingsAtSeparatedVertices_aux_positions L d).trans (sparseReadingsAtSeparatedVertices_aux_turn n side).symm.toEmbedding
  obtain ⟨a,ind,cols⟩ := choose x sub
  have lim := sparseReadingsAtSeparatedVertices_aux_borderBound bound route rev A zero fin card ex S (0,0)
    (q ∘ sparseReadingsAtSeparatedVertices_aux_turn n side) fixed deep' apart x _ (sparseReadingsAtSeparatedVertices_aux_paintedScheme L s d lt q p C side) a ind cols
  rw [Fintype.card_fin] at lim
  omega

private theorem sparseReadingsAtSeparatedVertices_aux_count {s k : ℕ} (large : s < n) (Y : Set (GridPoint n))
    (inside : {v ∈ Y | deep s v}.ncard ≤ k)
    (sides : ∀ side (d : Fin (n+1)), d.val < s → (sparseReadingsAtSeparatedVertices_aux_row Y side d).ncard ≤ 24*k+12) :
    Y.ncard ≤ k + 4*s*(24*k+12) := by
  let D : Fin s → Fin (n+1) := fun i ↦ ⟨i.val,by omega⟩
  let C : (Bool × Bool) × Fin s → Set (GridPoint n) := fun i ↦
    (fun x ↦ (sparseReadingsAtSeparatedVertices_aux_turn n i.1).symm (x,D i.2)) '' (sparseReadingsAtSeparatedVertices_aux_row Y i.1 (D i.2))
  have few (i) : (C i).ncard ≤ 24*k+12 :=
    (Set.ncard_image_le).trans (sides i.1 (D i.2) i.2.isLt)
  have cover : Y ⊆ {v ∈ Y | deep s v} ∪ ⋃ i, C i := by
    intro v hv
    by_cases d : deep s v
    · exact .inl ⟨hv,d⟩
    right
    have hit (side) (lt : ((sparseReadingsAtSeparatedVertices_aux_turn n side) v).2.val < s) : v ∈ ⋃ i, C i := by
      let e := sparseReadingsAtSeparatedVertices_aux_turn n side
      let j : Fin s := ⟨(e v).2.val,lt⟩
      apply mem_iUnion.mpr
      refine ⟨(side,j),(e v).1,?_,e.symm_apply_apply v⟩
      change e.symm (e v) ∈ Y
      rwa [e.symm_apply_apply]
    by_cases a : v.2.val < s
    · exact hit (false,false) a
    by_cases b : v.1.val < s
    · exact hit (true,false) b
    by_cases c : v.2.val + s > n
    · apply hit (false,true)
      simp [sparseReadingsAtSeparatedVertices_aux_turn,Fin.rev]
      omega
    apply hit (true,true)
    simp [sparseReadingsAtSeparatedVertices_aux_turn,Fin.rev]
    unfold deep at d
    omega
  refine (ncard_le_ncard cover).trans ((ncard_union_le _ _).trans (Nat.add_le_add inside ?_))
  have le := (ncard_iUnion_le_of_fintype C).trans
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ few i))
  simpa [Fintype.card_prod] using le

end

/-- Lemma 8.4 (Sparse readings at separated vertices). The same separation and rank
bounds work over all fields. In characteristic zero one may delete columns in the
deep case. The last assertion excludes the larger clique without the ratio hypothesis. -/
theorem sparseReadingsAtSeparatedVertices (p b ω : ℕ) (hp : 5 ≤ p) (hω : 2 ≤ ω) :
    (∃ sep k : ℕ, 1 ≤ sep ∧ 1 ≤ k ∧ ∀ {K I : Type} [Field K] [Fintype I] {n : ℕ},
      2 ≤ n+1 → ∀ (rev : GridEdge n → Bool) (A : Matrix I (GridPoint n) K),
      (∀ i, ∑ j, A i j = 0) →
      let X := gridReadings A rev
      (ratios X).Finite → (ratios X).ncard ≤ ω →
      (∃ W, dist X W ≤ b ∧ excludes W p) →
      ∀ marked : Set (GridPoint n), separated sep marked →
        ((∀ v ∈ marked, deep sep v) → sparseOn A marked k) ∧
        (∀ S ⊆ marked, (∀ v ∈ S, deep sep v) → splitOn A marked S k)) ∧
    (∀ {K E : Type} [Field K] [Fintype E] (V W : Submodule K (E → K)),
      dist V W ≤ b → excludes W p → excludes V (p+4*b)) := by
  refine ⟨?_,fun V W near none ↦ sparseReadingsAtSeparatedVertices_aux_exclude V W near none (by omega) (by omega)⟩
  obtain ⟨h,r₀,big,pos,bound⟩ := sparseReadingsAtSeparatedVertices_aux_inside (p+4*b) ω (by omega) hω
  obtain ⟨s,hs,route⟩ := sparseReadingsAtSeparatedVertices_aux_route (by omega : 1 ≤ h)
  let sep := 4*s+20
  let k := ω*(3*r₀) + r₀ + 4*s*(24*r₀+12)
  refine ⟨sep,k,by omega,by omega,?_⟩
  intro K I _ _ n hn rev A zero X fin card near marked apart
  obtain ⟨W,close,exc⟩ := near
  have ex := sparseReadingsAtSeparatedVertices_aux_exclude X W close exc (by omega : 0 < p+4*b) (by omega)
  have reduce (v : GridPoint n) (d : deep sep v) : deep s v := by
    unfold deep at *
    omega
  have spaced : separated s marked :=
    fun _ hx _ hy ne ↦ le_trans (by omega : s ≤ sep) (apart hx hy ne)
  constructor
  · intro dep
    exact sparseReadingsAtSeparatedVertices_aux_sparse bound (by omega) big A fin card ex marked
      (sparseReadingsAtSeparatedVertices_aux_grid route rev A zero marked (fun v hv ↦ reduce v (dep _ hv)) spaced) (by omega)
  intro S sub dep
  apply sparseReadingsAtSeparatedVertices_aux_split A marked S sub
  intro R left right
  rcases R.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · simp
  have someSite : S.Nonempty := by
    by_contra empty
    apply (show LinearIndependent K (fun i (v : S) ↦ A (i : R).val v) from left).ne_zero ⟨i,hi⟩
    exact funext fun v ↦ (empty ⟨v.val,v.property⟩).elim
  obtain ⟨v,hv⟩ := someSite
  have large : s < n := by
    have hd := dep v hv
    unfold deep at hd
    omega
  obtain ⟨Y,hY,size,choose⟩ := sparseReadingsAtSeparatedVertices_aux_columns A marked S R left right
  have total : S ∪ Y ⊆ marked := Set.union_subset sub (hY.trans Set.sdiff_subset)
  have dis : Disjoint S Y := Set.disjoint_left.mpr (fun _ u w ↦ (hY w).2 u)
  have deepBound := sparseReadingsAtSeparatedVertices_aux_interior bound route rev A zero fin card ex S Y choose dis
    (spaced.mono total) (fun w hw ↦ reduce w (dep w hw))
  rw [← size]
  have edgeBound := sparseReadingsAtSeparatedVertices_aux_sideBound (⟨s,by omega⟩ : Fin (n+1)) large bound route rev A zero fin card ex
    S Y choose (apart.mono total) dep
  exact (sparseReadingsAtSeparatedVertices_aux_count large Y deepBound edgeBound).trans (by unfold k; omega)

end GroupOptimization.DeltaModularIP.Disk
end

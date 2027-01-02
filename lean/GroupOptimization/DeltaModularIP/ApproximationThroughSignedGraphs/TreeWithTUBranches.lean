import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.SpacesWithMuOneHelpers
import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.TreeWithTUBranches.Kernel
import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.SignedSumTrees
import GroupOptimization.DeltaModularIP.Shared.Terrain.FarmRound

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open Approx

section Comparison

open Shared

variable {b l n r : ℕ} (T : Assembly.Rooted b l)

open GroupSFM GroupConstrainedIP GroupConstrainedIP.Certificates TrimodularIP.Program

section Centers

open Finset Subdivision

variable {m v k : ℕ} {G : Polyhedra.Digraph v m} {A : Matrix (Fin r) (Fin m) ℤ}
    {S : SignedSumTree n b l} {c : Fin b} (F : treeWithTUBranches_aux_fan S c k)

private theorem treeWithTUBranches_aux_graphic (tu : TU A)
    (valid : ∀ x, A *ᵥ x = 0 ↔ G.outflow x = 0) :
    dual (binaryCycles A) = (Approx.Graph.mk v G.tail G.head).cut := by
  have ker : binaryCycles A = binaryCycles G.incidence := by
    ext x
    have eq (y : Fin m → ℤ) : A *ᵥ y = 0 ↔ G.incidence *ᵥ y = 0 :=
      (valid y).trans (signedSumTrees_aux_outflow G y).symm
    constructor
    · intro hx
      obtain ⟨y,h,hy,_⟩ := signedSumTrees_aux_lift tu hx
      rw [← funext hy]
      exact signedSumTrees_aux_reduce ((eq y).mp h)
    intro hx
    obtain ⟨y,h,hy,_⟩ := signedSumTrees_aux_lift (Polyhedra.incidence_tu G) hx
    rw [← funext hy]
    exact signedSumTrees_aux_reduce ((eq y).mpr h)
  rw [ker,← treeWithTUBranches_aux_row,Graph.cut]
  apply congrArg (fun M : Matrix (Fin v) (Fin m) (ZMod 2) ↦ Submodule.span (ZMod 2) (Set.range M.row))
  ext i a
  simp only [Polyhedra.Digraph.incidence, Matrix.map_apply, Matrix.of_apply,
    map_sub,map_add,apply_ite,map_one,map_zero]
  split <;> split <;> decide

private theorem treeWithTUBranches_aux_cographic (tu : TU A)
    (valid : ∀ x, A *ᵥ x = 0 ↔ ∃ φ : Fin v → ℤ, ∀ a, x a = φ (G.head a) - φ (G.tail a)) :
    binaryCycles A = tension (ZMod 2) G.tail G.head := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,h,hy,_⟩ := signedSumTrees_aux_lift tu hx
    obtain ⟨φ,hφ⟩ := (valid y).mp h
    refine ⟨fun a ↦ (φ a : ZMod 2),funext fun a ↦ ?_⟩
    change (φ (G.head a) : ZMod 2) - φ (G.tail a) = x a
    rw [← Int.cast_sub,← hφ,hy]
  rintro ⟨φ,rfl⟩
  let z := fun a ↦ Triangular.digits φ (G.head a) - Triangular.digits φ (G.tail a)
  have h := signedSumTrees_aux_reduce ((valid z).mpr ⟨Triangular.digits φ,fun _ ↦ rfl⟩)
  have eq : (fun a ↦ (z a : ZMod 2)) = diff (ZMod 2) G.tail G.head φ := by
    funext a
    simp [z,diff]
  exact eq ▸ h

private theorem treeWithTUBranches_aux_virtual (i : Fin k)
    (h : (treeWithTUBranches_aux_ports F).p i = 3) :
    S.VirtualTriangle c (Set.range (treeWithTUBranches_aux_col F ∘
      (treeWithTUBranches_aux_ports F).port i)) :=
  ⟨F.j i,!(F.s i),h,F.near i,rfl⟩

private theorem treeWithTUBranches_aux_localRows :
    dual (treeWithTUBranches_aux_center F) =
      Replication.copies (dual (S.cycles c)) (treeWithTUBranches_aux_col F) :=
  PartialDevice.dual_copies_equiv _ (Equiv.ofBijective _ (treeWithTUBranches_aux_bijective F))

private theorem treeWithTUBranches_aux_weight {E : Type}
    (M : Matrix (Fin 5) E (ZMod 2))
    (cols : Set.range M.col = {x | (Function.support x).ncard = 3}) :
    LinearIndependent (ZMod 2) M.row := by
  apply Fintype.linearIndependent_iff.mpr
  intro x hx i
  let W : Fin 5 → Fin 5 → ZMod 2 :=
    ![![0,0,1,1,1],![1,0,0,1,1],![1,1,0,0,1],![1,1,1,0,0],![0,1,1,1,0]]
  have hv (a) : W a ∈ Set.range M.col := by
    rw [cols]
    change (Function.support (W a)).ncard = 3
    have eq : (Function.support (W a)).toFinset = univ.filter (fun i ↦ W a i ≠ 0) := by
      ext; simp [Function.mem_support]
    rw [Set.ncard_eq_toFinset_card',eq]
    clear eq
    revert a
    unfold W
    decide
  have test (a) : x ⬝ᵥ W a = 0 := by
    obtain ⟨e,he⟩ := hv a
    rw [← he]
    simpa [dotProduct,Finset.sum_apply] using congrFun hx e
  have form : ![x 0,x 1,x 2,x 3,x 4] = x := by funext i; fin_cases i <;> rfl
  have step : ∀ a b c d e : ZMod 2, let v := ![a,b,c,d,e]
      (∀ j, v ⬝ᵥ W j = 0) → ∀ j, v j = 0 := by
    unfold W
    simp only [dotProduct,Fin.sum_univ_succ]
    decide
  have h := step (x 0) (x 1) (x 2) (x 3) (x 4)
  rw [form] at h
  exact h test i

private theorem treeWithTUBranches_aux_ten
    {f : Fin (S.cols c) → Fin 5 → ZMod 2}
    (cols : Set.range f = {x | (Function.support x).ncard = 3})
    (ker : ∀ x, x ∈ S.cycles c ↔ ∑ a, x a • f a = 0) :
    (treeWithTUBranches_aux_ports F).ParallelR10 (dual (treeWithTUBranches_aux_center F)) := by
  let M : Matrix (Fin 5) (Fin (S.cols c)) (ZMod 2) := Matrix.of fun i a ↦ f a i
  let N := M.submatrix id (treeWithTUBranches_aux_col F)
  have hc : Set.range N.col = {x | (Function.support x).ncard = 3} :=
    ((treeWithTUBranches_aux_bijective F).2.range_comp f).trans cols
  have he : S.cycles c = Binary.dual (BinaryCode.space M) := by
    ext x
    rw [ker,BinaryCode.mem_dual_space]
    have eq : ∑ a, x a • f a = M *ᵥ x := by
      ext i
      simp [Matrix.mulVec,dotProduct,Finset.sum_apply,M,mul_comm]
    rw [eq]
  have span : Submodule.span (ZMod 2) (Set.range N.row) = dual (treeWithTUBranches_aux_center F) := by
    rw [treeWithTUBranches_aux_localRows,he,dual_eq,Binary.dual_dual,Replication.copies,
      BinaryCode.space, Submodule.map_span,← Set.range_comp]
    rfl
  refine ⟨?_,N,hc,span⟩
  rw [← span,finrank_span_eq_card (treeWithTUBranches_aux_weight N hc),Fintype.card_fin]

private def treeWithTUBranches_aux_graphOf (G : Polyhedra.Digraph v (S.cols c)) :
    Graph (treeWithTUBranches_aux_ports F).Center :=
  ⟨v,G.tail ∘ treeWithTUBranches_aux_col F,G.head ∘ treeWithTUBranches_aux_col F⟩

private theorem treeWithTUBranches_aux_graphOutput {T : Matrix (Fin r) (Fin n) ℤ}
    (hs : S.Valid T) (G : Polyhedra.Digraph v (S.cols c))
    (model : S.model c = BagModel.graphic v G) :
    let D := treeWithTUBranches_aux_ports F
    let H := treeWithTUBranches_aux_graphOf F G
    dual (treeWithTUBranches_aux_center F) = H.cut ∧ D.PortEdges H := by
  obtain ⟨tu,ker,h⟩ := hs.2.2.2.2.2.2 c
  rw [model] at h
  obtain ⟨loops,flow,tri⟩ := h
  intro D H
  constructor
  · rw [treeWithTUBranches_aux_localRows,← ker,treeWithTUBranches_aux_graphic (G := G) tu flow,
      Graph.cut,Graph.cut]
    exact (Replication.span_read _ (treeWithTUBranches_aux_col F)).symm
  intro i
  refine ⟨fun a ↦ loops _,fun hi ↦ ?_⟩
  obtain ⟨_,g,hg⟩ := tri _ (treeWithTUBranches_aux_virtual F i hi)
  have edge (a) : ∃ t, H.left (D.port i t) = g a ∧ H.right (D.port i t) = g (a+1) := by
    obtain ⟨_,⟨t,rfl⟩,eq⟩ := hg a
    exact ⟨t,eq⟩
  choose t ha hb using edge
  have bij : Function.Bijective t := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨fun a b eq ↦ g.injective ?_, by rw [Fintype.card_fin,Fintype.card_fin,hi]⟩
    rw [← ha,← ha,eq]
  refine ⟨g 0,g 1,g 2,g.injective.ne (by decide),g.injective.ne (by decide),
    g.injective.ne (by decide),?_⟩
  ext p
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨a,rfl⟩ := bij.2 a
    simp only [ha,hb]
    fin_cases a
    · exact .inl rfl
    · exact .inr (.inl rfl)
    exact .inr (.inr rfl)
  rintro (h|h|h)
  · exact ⟨t 0,by simp only [ha,hb]; exact h.symm⟩
  · exact ⟨t 1,by simp only [ha,hb]; exact h.symm⟩
  exact ⟨t 2,by simp only [ha,hb]; exact h.symm⟩

section Delta

variable {p : ℕ} {V : Type} [DecidableEq V]

private def treeWithTUBranches_aux_outer (a z : Fin 3 → V) :=
  if a 0 = a 1 ∧ a 0 = a 2 then z else a

private def treeWithTUBranches_aux_pair (a z : Fin p → V) (i : Fin p) : V × V :=
  if h : p = 3 then
    let u := treeWithTUBranches_aux_outer (a ∘ Fin.cast h.symm) (z ∘ Fin.cast h.symm)
    if i.val = 0 then (u 0,u 2) else if i.val = 1 then (u 1,u 2) else (u 0,u 1)
  else (a i,z i)

private theorem treeWithTUBranches_aux_pairRead (a z : Fin p → V)
    (star : p = 3 → ∃ v, (∀ i, a i = v) ∨ (∀ i, z i = v))
    (φ : V → ZMod 2) (i : Fin p) :
    φ (treeWithTUBranches_aux_pair a z i).2 - φ (treeWithTUBranches_aux_pair a z i).1 =
      Ports.recode (fun h ↦ φ (z h) - φ (a h)) i := by
  by_cases h : p = 3
  · subst p
    have cancel : ∀ x y t : ZMod 2, y - x = (x - t) + (y - t) := by decide
    have cancel' : ∀ x y t : ZMod 2, y - x = (t - x) + (t - y) := by decide
    obtain ⟨v,hv⟩ := star rfl
    by_cases same : a 0 = a 1 ∧ a 0 = a 2
    · have all (j) : a j = a 0 := by
        fin_cases j
        · rfl
        · exact same.1.symm
        exact same.2.symm
      have e : treeWithTUBranches_aux_outer a z = z := ite_eq_left same
      fin_cases i <;> simp only [treeWithTUBranches_aux_pair, ↓reduceDIte,show Fin.cast (rfl : 3 = 3) = id from rfl,
        Function.comp_id,e,Ports.recode,all] <;> exact cancel _ _ _
    have hv' := hv.resolve_left (fun hu ↦ same (by simp [hu]))
    have e : treeWithTUBranches_aux_outer a z = a := ite_eq_right same
    fin_cases i <;> simp only [treeWithTUBranches_aux_pair, ↓reduceDIte,show Fin.cast (rfl : 3 = 3) = id from rfl,
      Function.comp_id,e,Ports.recode,hv'] <;> exact cancel' _ _ _
  simp [treeWithTUBranches_aux_pair,Ports.recode,h]

private theorem treeWithTUBranches_aux_three (a z : Fin p → V) (h : p = 3)
    (ne : ∀ i, (treeWithTUBranches_aux_pair a z i).1 ≠ (treeWithTUBranches_aux_pair a z i).2) :
    ∃ u v w : V, u ≠ v ∧ v ≠ w ∧ w ≠ u ∧
      Set.range (fun i ↦ s((treeWithTUBranches_aux_pair a z i).1,
        (treeWithTUBranches_aux_pair a z i).2)) = {s(u,v),s(v,w),s(w,u)} := by
  subst p
  let t := treeWithTUBranches_aux_outer a z
  refine ⟨t 0,t 1,t 2,ne 2,ne 1,(ne 0).symm,?_⟩
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact .inr (.inr Sym2.eq_swap)
    · exact .inr (.inl rfl)
    exact .inl rfl
  rintro (h|h|h)
  · exact ⟨2,h.symm⟩
  · exact ⟨1,h.symm⟩
  exact ⟨0,Sym2.eq_swap.trans (Eq.symm h)⟩

end Delta

private def treeWithTUBranches_aux_delta (G : Polyhedra.Digraph v (S.cols c)) :
    Graph (treeWithTUBranches_aux_ports F).Center :=
  let D := treeWithTUBranches_aux_ports F
  let H := treeWithTUBranches_aux_graphOf F G
  let pair (i) := treeWithTUBranches_aux_pair (H.left ∘ D.port i) (H.right ∘ D.port i)
  ⟨v, Sum.elim (H.left ∘ Sum.inl) (fun p ↦ (pair p.1 p.2).1),
    Sum.elim (H.right ∘ Sum.inl) (fun p ↦ (pair p.1 p.2).2)⟩

private theorem treeWithTUBranches_aux_deltaRead {T : Matrix (Fin r) (Fin n) ℤ}
    (hs : S.Valid T) (G : Polyhedra.Digraph v (S.cols c))
    (model : S.model c = BagModel.cographic v G) :
    let D := treeWithTUBranches_aux_ports F
    let H := treeWithTUBranches_aux_delta F G
    ∀ z, z ∈ H.cut ↔ ∃ y ∈ treeWithTUBranches_aux_center F,
      (∀ e, z (.inl e) = y (.inl e)) ∧ ∀ i a, z (D.port i a) = Ports.recode (y ∘ D.port i) a := by
  obtain ⟨tu,ker,h⟩ := hs.2.2.2.2.2.2 c
  rw [model] at h
  obtain ⟨_,_,flow,star⟩ := h
  intro D H
  let B := treeWithTUBranches_aux_graphOf F G
  have relation (φ : Fin v → ZMod 2) (i) (a : Fin (D.p i)) :
      diff (ZMod 2) H.left H.right φ (D.port i a) =
        Ports.recode ((diff (ZMod 2) G.tail G.head φ ∘ treeWithTUBranches_aux_col F) ∘ D.port i) a := by
    refine treeWithTUBranches_aux_pairRead (B.left ∘ D.port i) (B.right ∘ D.port i) ?_ φ a
    intro hi
    obtain ⟨_,u,_,dir⟩ := star _ (treeWithTUBranches_aux_virtual F i hi)
    exact ⟨u,dir.imp (fun h j ↦ h _ ⟨j,rfl⟩) (fun h j ↦ h _ ⟨j,rfl⟩)⟩
  intro z
  rw [approximationBySignedIncidence_aux_cut,treeWithTUBranches_aux_center,← ker,
    treeWithTUBranches_aux_cographic (G := G) tu flow]
  constructor
  · rintro ⟨φ,rfl⟩
    exact ⟨_,⟨_,⟨φ,rfl⟩,rfl⟩,fun _ ↦ rfl,relation φ⟩
  rintro ⟨_,⟨_,⟨φ,rfl⟩,rfl⟩,he,ha⟩
  refine ⟨φ,?_⟩
  funext e
  rcases e with e|⟨i,a⟩
  · exact (he e).symm
  exact (relation φ i a).trans (ha i a).symm

private theorem treeWithTUBranches_aux_nz {p : ℕ} (i : Fin p) :
    ∃ x ∈ allowed p, x i ≠ 0 := by
  rw [← treeWithTUBranches_aux_image]
  by_cases hp : p = 3
  · subst p
    fin_cases i
    · exact ⟨_,⟨![1,0,0],rfl⟩,by decide⟩
    · exact ⟨_,⟨![0,1,0],rfl⟩,by decide⟩
    exact ⟨_,⟨![1,0,0],rfl⟩,by decide⟩
  exact ⟨_,⟨1,rfl⟩,by change Ports.recode (1 : Fin p → ZMod 2) i ≠ 0; simp [Ports.recode,hp]⟩

private theorem treeWithTUBranches_aux_deltaEdges (G : Polyhedra.Digraph v (S.cols c))
    (full : ∀ i, (treeWithTUBranches_aux_delta F G).cut.map
      (read _ ((treeWithTUBranches_aux_ports F).port i)) =
        allowed ((treeWithTUBranches_aux_ports F).p i)) :
    (treeWithTUBranches_aux_ports F).PortEdges (treeWithTUBranches_aux_delta F G) := by
  let D := treeWithTUBranches_aux_ports F
  let H := treeWithTUBranches_aux_delta F G
  let B := treeWithTUBranches_aux_graphOf F G
  intro i
  have ne (a) : H.left (D.port i a) ≠ H.right (D.port i a) := by
    intro e
    obtain ⟨x,hx,nz⟩ := treeWithTUBranches_aux_nz a
    rw [← full i,approximationBySignedIncidence_aux_cut] at hx
    obtain ⟨_,⟨φ,rfl⟩,rfl⟩ := hx
    apply nz
    change φ (H.right (D.port i a)) - φ (H.left (D.port i a)) = 0
    rw [e,sub_self]
  exact ⟨ne,fun h ↦ treeWithTUBranches_aux_three (B.left ∘ D.port i) (B.right ∘ D.port i) h ne⟩

private def treeWithTUBranches_aux_useDual {d : ℕ} : BagModel d → Bool
  | .cographic .. => true
  | _ => false

private def treeWithTUBranches_aux_target (i : Fin k) :=
  if treeWithTUBranches_aux_useDual (S.model c) then
    (treeWithTUBranches_aux_branch F i).map
      (treeWithTUBranches_aux_switch ((treeWithTUBranches_aux_ports F).X i)
        ((treeWithTUBranches_aux_ports F).p i))
  else dual (treeWithTUBranches_aux_branch F i)

section NumberVertices

/-- Number incident vertices as in the indexed graph supplied by Theorem 6.4.
The spare position extends the numbering to unused vertices. -/
private def treeWithTUBranches_aux_label {v : ℕ} (z : List (Fin v)) (x : Fin v) :
    Fin (max (min v 1) z.length + 1) :=
  ⟨z.idxOf x, Nat.lt_succ_of_le (List.idxOf_le_length.trans (le_max_right _ _))⟩

private def treeWithTUBranches_aux_pins (G : Polyhedra.Digraph v m) :=
  (List.ofFn G.tail ++ List.ofFn G.head).eraseDups

private def treeWithTUBranches_aux_rename {E : Type} (H : Graph E) (z : List (Fin H.vertices)) :
    Graph E := ⟨max (min H.vertices 1) z.length + 1, treeWithTUBranches_aux_label z ∘ H.left, treeWithTUBranches_aux_label z ∘ H.right⟩

private theorem treeWithTUBranches_aux_renaming {D : Ports n k} (H : Graph D.Center)
    (z : List (Fin H.vertices)) (hit : ∀ e, H.left e ∈ z ∧ H.right e ∈ z)
    (edges : D.PortEdges H) :
    H.cut = (treeWithTUBranches_aux_rename H z).cut ∧ D.PortEdges (treeWithTUBranches_aux_rename H z) := by
  let f := treeWithTUBranches_aux_label z
  have inj {x y} (hx : x ∈ z) (_hy : y ∈ z) (eq : f x = f y) : x = y :=
    (List.idxOf_inj hx).mp (congrArg Fin.val eq)
  constructor
  · rw [approximationBySignedIncidence_aux_cut,approximationBySignedIncidence_aux_cut]
    ext y
    constructor
    · rintro ⟨φ,rfl⟩
      let ψ (j : Fin (max (min H.vertices 1) z.length + 1)) :=
        if h : j.val < z.length then φ z[j.val] else 0
      have eq (x) (hx : x ∈ z) : ψ (f x) = φ x := by
        simp only [ψ,f,treeWithTUBranches_aux_label,dite_eq_left (List.idxOf_lt_length_of_mem hx),
          List.getElem_idxOf]
      refine ⟨ψ,funext fun e ↦ ?_⟩
      change ψ (f (H.right e)) - ψ (f (H.left e)) = _
      rw [eq _ (hit e).1,eq _ (hit e).2]
      rfl
    rintro ⟨ψ,rfl⟩
    exact ⟨ψ ∘ f,rfl⟩
  intro i
  refine ⟨fun a eq ↦ (edges i).1 a (inj (hit _).1 (hit _).2 eq),fun hi ↦ ?_⟩
  obtain ⟨u,v,w,uv,vw,wu,h⟩ := (edges i).2 hi
  let pairs := fun a ↦ s(H.left (D.port i a),H.right (D.port i a))
  have used (a b) (hab : s(a,b) ∈ Set.range pairs) : a ∈ z := by
    obtain ⟨j,hj⟩ := hab
    rcases Sym2.eq_iff.mp hj with h|h
    · exact h.1 ▸ (hit (D.port i j)).1
    exact h.2 ▸ (hit (D.port i j)).2
  have hu := used u v (h.symm ▸ (show s(u,v) ∈ ({s(u,v),s(v,w),s(w,u)} : Set _) from by simp))
  have hv := used v w (by unfold pairs; rw [h]; simp)
  have hw := used w u (by unfold pairs; rw [h]; simp)
  refine ⟨f u,f v,f w,mt (inj hu hv) uv,mt (inj hv hw) vw,mt (inj hw hu) wu,?_⟩
  change Set.range (Sym2.map f ∘ pairs) = _
  rw [Set.range_comp]
  unfold pairs
  rw [h]
  simp
  rfl

private theorem treeWithTUBranches_aux_pinsUsed (G : Polyhedra.Digraph v (S.cols c))
    (e : (treeWithTUBranches_aux_ports F).Center) :
    (treeWithTUBranches_aux_graphOf F G).left e ∈ treeWithTUBranches_aux_pins G ∧
      (treeWithTUBranches_aux_graphOf F G).right e ∈ treeWithTUBranches_aux_pins G := by
  change G.tail (treeWithTUBranches_aux_col F e) ∈ treeWithTUBranches_aux_pins G ∧ G.head (treeWithTUBranches_aux_col F e) ∈ treeWithTUBranches_aux_pins G
  simp only [treeWithTUBranches_aux_pins,List.mem_eraseDups,List.mem_append,List.mem_ofFn]
  exact ⟨.inl ⟨treeWithTUBranches_aux_col F e,rfl⟩,.inr ⟨treeWithTUBranches_aux_col F e,rfl⟩⟩

private theorem treeWithTUBranches_aux_pairMem {p : ℕ} {V : Type} [DecidableEq V] (a z : Fin p → V)
    (P : Set V) (h : ∀ k, a k ∈ P ∧ z k ∈ P) (j : Fin p) :
    (treeWithTUBranches_aux_pair a z j).1 ∈ P ∧ (treeWithTUBranches_aux_pair a z j).2 ∈ P := by
  by_cases hp : p = 3
  · let u := treeWithTUBranches_aux_outer (a ∘ Fin.cast hp.symm) (z ∘ Fin.cast hp.symm)
    have hu (i) : u i ∈ P := by
      unfold u treeWithTUBranches_aux_outer
      split
      · exact (h _).2
      exact (h _).1
    rw [treeWithTUBranches_aux_pair,dite_eq_left hp]
    dsimp only
    split_ifs <;> exact ⟨hu _,hu _⟩
  simpa [treeWithTUBranches_aux_pair,hp] using h j

private theorem treeWithTUBranches_aux_deltaPins (G : Polyhedra.Digraph v (S.cols c))
    (e : (treeWithTUBranches_aux_ports F).Center) :
    (treeWithTUBranches_aux_delta F G).left e ∈ treeWithTUBranches_aux_pins G ∧
      (treeWithTUBranches_aux_delta F G).right e ∈ treeWithTUBranches_aux_pins G := by
  cases e with
  | inl x => exact treeWithTUBranches_aux_pinsUsed F G (.inl x)
  | inr a =>
    obtain ⟨i,j⟩ := a
    have h := fun k ↦ treeWithTUBranches_aux_pinsUsed F G ((treeWithTUBranches_aux_ports F).port i k)
    exact treeWithTUBranches_aux_pairMem
      ((treeWithTUBranches_aux_graphOf F G).left ∘ (treeWithTUBranches_aux_ports F).port i)
      ((treeWithTUBranches_aux_graphOf F G).right ∘ (treeWithTUBranches_aux_ports F).port i) {x | x ∈ treeWithTUBranches_aux_pins G} h j

end NumberVertices

private def treeWithTUBranches_aux_centerCode (d : BagModel (S.cols c)) : Value :=
  let D := treeWithTUBranches_aux_ports F
  let graph := fun (H : Graph D.Center) (polarity : Bool) ↦ Value.pair (.bit true)
    (.pair (.bit polarity) (.pair (.idx H.vertices)
      (D.centerData fun e ↦ .pair (.idx (H.left e).val) (.idx (H.right e).val))))
  match d with
  | .graphic _ G => graph (treeWithTUBranches_aux_rename (treeWithTUBranches_aux_graphOf F G) (treeWithTUBranches_aux_pins G)) false
  | .cographic _ G => graph (treeWithTUBranches_aux_rename (treeWithTUBranches_aux_delta F G) (treeWithTUBranches_aux_pins G)) true
  | .rTen _ => .pair (.bit false) (.vec (S.rows c) fun i ↦
      D.centerData fun e ↦ .rat (S.A c i (treeWithTUBranches_aux_col F e)))

private theorem treeWithTUBranches_aux_centerSpec {T : Matrix (Fin r) (Fin n) ℤ} (hs : S.Valid T) :
    let D := treeWithTUBranches_aux_ports F
    let W := treeWithTUBranches_aux_target F
    (∀ i, Regular (W i)) ∧ ∃ V₀, D.Readings V₀ W ∧
      D.CenterOutput (row₂ T) V₀ W (treeWithTUBranches_aux_centerCode F (S.model c)) := by
  intro D W
  let K := treeWithTUBranches_aux_center F
  let B := treeWithTUBranches_aux_branch F
  let U := fun i ↦ dual (B i)
  have base : D.Readings (dual K) U := treeWithTUBranches_aux_readings F hs
  have jr : D.Join (row₂ T) (dual K) U := treeWithTUBranches_aux_rows F hs
  have reg : ∀ i, Regular (U i) := fun i ↦ treeWithTUBranches_aux_branchRegular S _ _ hs
  obtain ⟨tu,ker,valid⟩ := hs.2.2.2.2.2.2 c
  cases model : S.model c with
  | rTen f =>
    have eq : W = U := by funext i; simp [W,treeWithTUBranches_aux_target,model,
      treeWithTUBranches_aux_useDual,U,B]
    rw [eq]
    rw [model] at valid
    obtain ⟨none,cols,deps⟩ := valid
    refine ⟨reg,dual K,base,.inl ⟨jr,treeWithTUBranches_aux_ten F cols deps,
      fun i h ↦ none _ (treeWithTUBranches_aux_virtual F i h),S.rows c,
      (S.A c).submatrix id (treeWithTUBranches_aux_col F),?_,rfl⟩⟩
    unfold K
    rw [treeWithTUBranches_aux_localRows,← ker,← treeWithTUBranches_aux_row]
    exact Replication.span_read _ _
  | graphic v G =>
    have eq : W = U := by funext i; simp [W,treeWithTUBranches_aux_target,model,
      treeWithTUBranches_aux_useDual,U,B]
    rw [eq]
    obtain ⟨cut,edges⟩ := treeWithTUBranches_aux_graphOutput F hs G model
    obtain ⟨eqcut,ports⟩ := treeWithTUBranches_aux_renaming _ _ (treeWithTUBranches_aux_pinsUsed F G) edges
    exact ⟨reg,dual K,base,.inr ⟨_,false,cut.trans eqcut,ports,jr,by simp,rfl⟩⟩
  | cographic v G =>
    let H := treeWithTUBranches_aux_delta F G
    have full (i : Fin k) (d : Fin (D.p i) → ZMod 2) :
        ∃ z ∈ K, z ∘ D.port i = d := by
      obtain ⟨z,hz,eq⟩ := (hs.1.1 (F.j i) (!(F.s i))).1 d
      let u := endpoint S.tree (F.j i) (!(F.s i))
      let y : ∀ w, Fin (S.cols w) → ZMod 2 := Function.update 0 u z
      have zy : y u = z := Function.update_self ..
      have yc : y c ∈ S.cycles c := by
        have good (w) (h : u = w) : y w ∈ S.cycles w := by subst w; rw [zy]; exact hz
        exact good c (F.near i)
      refine ⟨_,⟨y c,yc,rfl⟩,funext fun a ↦ (treeWithTUBranches_aux_readPort F y i a).trans ?_⟩
      change y u _ = _
      rw [zy]
      exact congrFun eq a
    have complete (i : Fin k) (d : Fin (D.p i) → ZMod 2) :
        ∃ z ∈ B i, z ∘ Sum.inr = d := by
      obtain ⟨x,hx⟩ := ((sidesOfSumTree S.toSumTree _ hs.2.1 hs.1.1
        (F.j i)).2.1 (F.s i)).1 d
      exact ⟨_,(treeWithTUBranches_aux_mem S _ _ x d).mpr hx,rfl⟩
    have dk : dual (dual K) = K := Binary.dual_dual _
    have db (i) : dual (U i) = B i := Binary.dual_dual _
    have jk : D.Join (dual (row₂ T)) (dual (dual K)) (fun i ↦ dual (U i)) := by
      simp only [treeWithTUBranches_aux_row,dk,db]
      rw [show dual (dual (binaryCycles T)) = _ from Binary.dual_dual _]
      exact treeWithTUBranches_aux_kernels F hs
    have result := treeWithTUBranches_aux_recoded (V₀ := H.cut) base jr jk reg
      (by rw [dk]; exact full) (by simp only [db]; exact complete)
      (by rw [dk]; exact treeWithTUBranches_aux_deltaRead F hs G model)
    have eq : W = treeWithTUBranches_aux_switched D U := by
      funext i
      simp only [W,treeWithTUBranches_aux_target,model,treeWithTUBranches_aux_useDual,ite_true,
        treeWithTUBranches_aux_switched,db]
      rfl
    rw [eq]
    obtain ⟨regs,reads,join,recoded⟩ := result
    obtain ⟨eqcut,ports⟩ := treeWithTUBranches_aux_renaming _ _ (treeWithTUBranches_aux_deltaPins F G)
      (treeWithTUBranches_aux_deltaEdges F G (fun i ↦ (reads i).2.2.2))
    exact ⟨regs,H.cut,reads,.inr ⟨_,true,eqcut,ports,join,fun _ ↦ recoded,rfl⟩⟩

private theorem treeWithTUBranches_aux_output {T : Matrix (Fin r) (Fin n) ℤ} (hs : S.Valid T)
    {m : Fin k → ℕ} (B : ∀ i, Matrix (Fin (m i)) ((treeWithTUBranches_aux_ports F).Side i) ℤ)
    (tu : ∀ i, TU (B i)) (row : ∀ i, row₂ (B i) = treeWithTUBranches_aux_target F i) :
    (treeWithTUBranches_aux_tree S).NodeOutput (row₂ T) c
      (.pair (treeWithTUBranches_aux_centerCode F (S.model c))
        (.vec k fun i ↦ (treeWithTUBranches_aux_ports F).branchData i (F.u i).val.val (B i))) := by
  obtain ⟨_,V₀,reads,center⟩ := treeWithTUBranches_aux_centerSpec F hs
  exact ⟨k,_,F.u,m,B,V₀,_,treeWithTUBranches_aux_partition F,rfl,treeWithTUBranches_aux_parts F,
    tu,by simpa only [row] using reads,by simpa only [row] using center,rfl⟩

end Centers

private theorem treeWithTUBranches_aux_width (A : Matrix (Fin r) (Fin n) ℤ)
    (S : SignedSumTree n b l) (hs : S.Valid A) :
    let U := treeWithTUBranches_aux_tree S
    ∀ u w, U.graph.Adj u w → conn (row₂ A) (U.side u w) ≤ 2 := by
  have bound (j : Fin l) : conn (row₂ A) (S.shore j true) ≤ 2 := by
    rw [treeWithTUBranches_aux_row]
    obtain ⟨_,eq,small⟩ := joiningRowSpacesOfSumTree S.toSumTree _ hs.2.1 hs.1.1 j
    exact eq.trans_le small
  intro U u w h
  rcases h with ⟨j, ⟨rfl, rfl⟩ | ⟨rfl,rfl⟩⟩
  · have side : U.side (S.tree.parent j) (S.tree.child j) = (S.shore j true)ᶜ :=
      treeWithTUBranches_aux_shore S j false
    rw [side, conn_eq, Binary.cutOrder_compl, ← conn_eq]
    exact bound j
  have side : U.side (S.tree.child j) (S.tree.parent j) = S.shore j true :=
    treeWithTUBranches_aux_shore S j true
  rw [side]
  exact bound j

private theorem treeWithTUBranches_aux_code {Ω : Type} {F : Env Ω} {b n l : Ω → ℕ}
    {S : ∀ i, SignedSumTree (n i) (b i) (l i)}
    (data : SP F (fun i ↦ (S i).indexedEncode)) :
    SP F (fun i ↦ (treeWithTUBranches_aux_tree (S i)).output) := by
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · refine data.snd.fst.len.vec fun _ l₁ u ↦ ?_
    refine (data.snd.fst.len.pull l₁).vec fun _ l₂ v ↦ ?_
    have ends := (data.fst.snd.pull l₁).pull l₂
    let R := fun (i : Steps (fun j : Steps b ↦ b j.1)) (j : Fin (l i.1.1)) ↦
      let t := (S i.1.1).tree
      (t.parent j = i.1.2 ∧ t.child j = i.2) ∨ (t.child j = i.1.2 ∧ t.parent j = i.2)
    refine (ends.len.any (R := R) ?_).iff fun _ ↦ Iff.rfl
    intro _ l₃ j
    have edge := (ends.pull l₃).get (i := fun i ↦ i.2) j
    have x := (u.pull l₂).pull l₃
    have y := v.pull l₃
    exact ((edge.fst.eqFin x).conj (edge.snd.eqFin y)).disj
      ((edge.snd.eqFin x).conj (edge.fst.eqFin y))
  refine data.snd.snd.fst.len.vec fun _ l₁ i ↦ ?_
  exact ((data.snd.snd.fst.pull l₁).get (i := fun a ↦ a.2) i).fst

private structure treeWithTUBranches_aux_task where
  r : ℕ
  n : ℕ
  A : Matrix (Fin r) (Fin n) ℤ
  pos : 1 ≤ n
  tu : TU A

private theorem treeWithTUBranches_aux_construct {q : Program} {d e : ℕ}
    (build : ∀ {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ), 1 ≤ n → TU T →
      StrongRun q d e (n + k) (.pair (.idx n) (.integerMatrix T))
        (fun out ↦ ∃ (b l : ℕ) (S : SignedSumTree n b l), S.Valid T ∧ out = S.indexedEncode)) :
    ∃ (tree : Program) (d' e' : ℕ), ∀ {r n : ℕ}
      (T : Matrix (Fin r) (Fin n) ℤ), 0 < n → TU T →
      StrongRun tree d' e' (r + n) (.pair (.idx n) (.integerMatrix T)) fun out ↦
        ∃ (v k : ℕ) (S : SignedSumTree n v k),
          S.Valid T ∧ StrongRun q d e (n+r) (.pair (.idx n) (.integerMatrix T)) (· = S.indexedEncode) ∧
          out = (treeWithTUBranches_aux_tree S).output ∧ v ≤ 10 * n ∧
          ∀ u w, (treeWithTUBranches_aux_tree S).graph.Adj u w →
            conn (row₂ T) ((treeWithTUBranches_aux_tree S).side u w) ≤ 2 := by
  let Ω := treeWithTUBranches_aux_task
  let N := fun i : Ω ↦ i.r + i.n
  let src := fun i : Ω ↦ start (.pair (.idx i.n) (.integerMatrix i.A))
  have words : Time N (fun i ↦ (src i).words) := by
    have r : Time N (fun i ↦ i.r) := Small.base.mono fun _ ↦ Nat.le_add_right ..
    have n : Time N (fun i ↦ i.n) := Small.base.mono fun _ ↦ Nat.le_add_left ..
    have mat := ((r.mul ((n.add n).add (.const 1))).add r).add (.const 1)
    simp only [src, start, Value.integerMatrix, Value.words, Value.integerVector, Value.rats_words,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact ((Small.const _).add (((n.add (.const 1)).add mat).add (.const 1))).add (.const 1)
  let E := make N src words
  have arg : Act E src := Act.arg _ rfl
  have size : Time E.N (fun i ↦ i.n + i.r) :=
    Small.base.mono fun i ↦ (Nat.add_comm i.n i.r).le
  let reply := fun i : Ω ↦ fun y : Value ↦ ∃ (b l : ℕ) (S : SignedSumTree i.n b l),
    S.Valid i.A ∧ y = S.indexedEncode ∧ StrongRun q d e (i.n + i.r)
      (.pair (.idx i.n) (.integerMatrix i.A)) (· = S.indexedEncode)
  have run := ProgramBounds.call (P := reply)
    (x := fun i : Ω ↦ Value.pair (.idx i.n) (.integerMatrix i.A))
    (q := q) (d := d) (e := e) arg size (by
      intro i
      obtain ⟨t,y,ex,hc,ht,hb,b,l,S,valid,eq⟩ := build i.A i.pos i.tu
      exact ⟨t,y,ex,hc,ht,hb,b,l,S,valid,eq,t,y,ex,hc,ht,hb,eq⟩)
  let accept := fun i : Ω ↦ fun out : Value ↦ ∃ (v k : ℕ) (S : SignedSumTree i.n v k),
    S.Valid i.A ∧ StrongRun q d e (i.n+i.r) (.pair (.idx i.n) (.integerMatrix i.A))
      (· = S.indexedEncode) ∧ out = (treeWithTUBranches_aux_tree S).output ∧ v ≤ 10 * i.n ∧
      ∀ u w, (treeWithTUBranches_aux_tree S).graph.Adj u w →
        conn (row₂ i.A) ((treeWithTUBranches_aux_tree S).side u w) ≤ 2
  have proc : ProgramBounds.ComputesProgram E accept := by
    refine ProgramBounds.recover arg.fst run fun z ok D _ _ seed data ↦ ?_
    choose b l S valid repr call using ok
    have inp : Act D (fun i ↦ (S i).indexedEncode) := actCongr data repr
    have out : Act D (fun i ↦ (treeWithTUBranches_aux_tree (S i)).output) :=
      mapAct seed inp fun _ a ↦ treeWithTUBranches_aux_code a
    obtain ⟨p,c,exec,time,bits⟩ := out
    exact ⟨.code p,c,_,fun i ↦ .code (exec i),fun i ↦ (Seed.Integral.noCalls (exec i)).1,
      time,bits,fun i ↦ ⟨b i,l i,S i,valid i,call i,rfl,(valid i).2.2.1,
        treeWithTUBranches_aux_width _ _ (valid i)⟩⟩
  obtain ⟨tree,c,y,exec,no,ht,⟨e',hb⟩,ok⟩ := proc
  obtain ⟨d',hd⟩ := ht.bound
  refine ⟨tree,d',e',?_⟩
  intro r n T pos tu
  let i : Ω := ⟨r,n,T,pos,tu⟩
  exact ⟨c i,y i,exec i,no i,hd i,hb i (src i).width le_rfl,ok i⟩

section NodeCode

open TrimodularIP.Margin

variable {Ω : Type} {x y z : Ω → Value}

private def treeWithTUBranches_aux_eval (x y : Ω → Value) : Prop :=
  ∃ (q : Program) (t : Ω → Cost),
    (∀ i, q.Exec (x i) (t i) (y i)) ∧ (∀ i, (t i).calls = 0) ∧
    Time (fun i ↦ size (x i)) (fun i ↦ (t i).time) ∧
    Time (fun i ↦ size (x i)) (fun i ↦ (t i).bits)

local notation "EvalT" => treeWithTUBranches_aux_eval

private theorem treeWithTUBranches_aux_eval.scale {N : Ω → ℕ} (h : EvalT x y)
    (hx : Time N (fun i ↦ size (x i))) :
    ∃ (q : Program) (t : Ω → Cost),
      (∀ i, q.Exec (x i) (t i) (y i)) ∧ (∀ i, (t i).calls = 0) ∧
      Time N (fun i ↦ (t i).time) ∧ Time N (fun i ↦ (t i).bits) := by
  obtain ⟨q,t,run,hc,ht,hb⟩ := h
  obtain ⟨d,hd⟩ := ht.bound
  obtain ⟨e,he⟩ := hb.bound
  exact ⟨q,t,run,hc,((hx.add (.const 2)).pow d).mono hd,((hx.add (.const 2)).pow e).mono he⟩

private theorem treeWithTUBranches_aux_eval.bin (h : TrimodularIP.Margin.Binary x y) : EvalT x y := by
  obtain ⟨q,t,exec,ht,hb⟩ := h.rescale (P := fun _ _ ↦ True) Small.base
  exact ⟨.code q,t,fun i ↦ .code (exec i),fun i ↦ (Seed.Integral.noCalls (exec i)).1,ht,hb⟩

private theorem treeWithTUBranches_aux_eval.sized (h : EvalT x y) :
    Time (fun i ↦ size (x i)) (fun i ↦ size (y i)) := by
  obtain ⟨_,_,run,_,ht,hb⟩ := h
  exact (ht.add hb).mono fun i ↦ Nat.add_le_add (ProgramBounds.execSize (run i)).2.2.1
    (ProgramBounds.execSize (run i)).2.2.2

private theorem treeWithTUBranches_aux_eval.pair (h : EvalT x y) (g : EvalT x z) :
    EvalT x (fun i ↦ .pair (y i) (z i)) := by
  have hy := h.sized
  have hz := g.sized
  obtain ⟨p,a,hp,ca,ta,ba⟩ := h
  obtain ⟨q,b,hq,cb,tb,bb⟩ := g
  have hyw := hy.mono (x := fun i ↦ (y i).words) fun _ ↦ Nat.le_add_right ..
  have hzw := hz.mono (x := fun i ↦ (z i).words) fun _ ↦ Nat.le_add_right ..
  have hyb := hy.mono (x := fun i ↦ (y i).width) fun _ ↦ Nat.le_add_left ..
  have hzb := hz.mono (x := fun i ↦ (z i).width) fun _ ↦ Nat.le_add_left ..
  have op := ((((Small.const 1).add hyw).add hzw).add ((hyw.add hzw).add (.const 1))).pow 2
  exact ⟨.pair p q,fun i ↦ Cost.pair (a i) (b i) (y i) (z i),
    fun i ↦ .pair (hp i) (hq i),fun i ↦ by simp [Cost.pair,Cost.join,ca i,cb i],
    (((ta.add tb).add (.const 1)).add op),(ba.max bb).max (hyb.max hzb)⟩

private theorem treeWithTUBranches_aux_eval.seq (h : EvalT x y) (g : EvalT y z) : EvalT x z := by
  obtain ⟨q,b,hq,cb,tb,bb⟩ := g.scale h.sized
  obtain ⟨p,a,hp,ca,ta,ba⟩ := h
  exact ⟨.comp p q,fun i ↦ (a i).join (b i),fun i ↦ .comp (hp i) (hq i),
    fun i ↦ by simp [Cost.join,ca i,cb i],(ta.add tb).add (.const 1),ba.max bb⟩

private theorem treeWithTUBranches_aux_eval.pull {Ξ : Type} (h : EvalT x y) (f : Ξ → Ω) :
    EvalT (fun i ↦ x (f i)) (fun i ↦ y (f i)) := by
  obtain ⟨q,t,e,c,a,b⟩ := h
  exact ⟨q,t ∘ f,fun i ↦ e (f i),fun i ↦ c (f i),a.pull f,b.pull f⟩

private theorem treeWithTUBranches_aux_eval.after (h : EvalT x y)
    (seed : TrimodularIP.Margin.Binary x (fun _ ↦ Seed.seed true))
    (body : ∀ D : Env Ω, SP D y → SP D z) : EvalT x z :=
  ((treeWithTUBranches_aux_eval.bin seed).pair h).seq
    (.bin (TrimodularIP.Margin.Binary.map (TrimodularIP.Margin.Binary.arg _ _).fst
      (TrimodularIP.Margin.Binary.arg _ _).snd body))

private theorem treeWithTUBranches_aux_eval.call {q : Program} {d e : ℕ} {s : Ω → ℕ}
    (arg : TrimodularIP.Margin.Binary x (fun i ↦ start (y i)))
    (hs : Time (fun i ↦ size (x i)) s)
    (run : ∀ i, BitRun q d e (s i) (y i) (· = z i)) : EvalT x z := by
  have hw := arg.sized.mono (x := fun i ↦ (start (y i)).width) fun _ ↦ Nat.le_add_left ..
  obtain ⟨p,a,hp,ca,ta,ba⟩ := treeWithTUBranches_aux_eval.bin arg
  choose t o exec hc ht hb eq using run
  refine ⟨.comp p q,fun i ↦ (a i).join (t i),fun i ↦ .comp (hp i) ?_,
    fun i ↦ by simp [Cost.join,ca i,hc i],
    (ta.add ((((hs.add hw).add (.const 2)).pow d).mono ht)).add (.const 1),
    ba.max ((((hs.add hw).add (.const 2)).pow e).mono hb)⟩
  rw [← eq i]
  exact exec i

variable {a : Ω → ℕ}

private theorem treeWithTUBranches_aux_eval.tab {v : ∀ i, Fin (a i) → Value}
    (count : TrimodularIP.Margin.Binary x (fun i ↦ .idx (a i)))
    (body : EvalT (fun i : Steps a ↦ .pair (x i.1) (.idx i.2.val)) (fun i ↦ v i.1 i.2)) :
    EvalT x (fun i ↦ .vec (a i) (v i)) := by
  let N := fun i ↦ size (x i)
  have hn : Time N a := indexBound count
  have hi : Time (fun i : Steps a ↦ N i.1) (fun i ↦ size (.idx i.2.val)) :=
    (hn.pull Sigma.fst).mono fun i ↦ i.2.isLt
  have hs : Time (fun i : Steps a ↦ N i.1)
      (fun i ↦ size (.pair (x i.1) (.idx i.2.val))) :=
    ((Small.base.add hi).add (.const 1)).mono fun i ↦ size_pair ..
  obtain ⟨p,c,hp,cp,ht,hw⟩ := treeWithTUBranches_aux_eval.bin count
  obtain ⟨q,b,hq,cq,ht',hw'⟩ := body.scale hs
  have t := (Small.sum (f := fun u i ↦ (b ⟨u,i⟩).time) ht' hn).add ((hn.add (.const 1)).pow 2)
  have w := Small.sup (N := N) (P := fun _ _ ↦ True) (f := fun u i ↦ (b ⟨u,i⟩).bits) hw'
  exact ⟨.tab p q,fun u ↦ (c u).join (.many fun i ↦ b ⟨u,i⟩),
    fun u ↦ .tab (hp u) (fun i ↦ hq ⟨u,i⟩),
    fun u ↦ by simp [Cost.join,Cost.many,cp u,cq],(ht.add t).add (.const 1),hw.max w⟩

private theorem treeWithTUBranches_aux_eval.loop {v : Ω → ℕ → Value}
    (count : TrimodularIP.Margin.Binary x (fun i ↦ .idx (a i))) (init : EvalT x (fun i ↦ v i 0))
    (store : Time (fun i : Steps a ↦ size (x i.1)) (fun i ↦ size (v i.1 i.2.val)))
    (body : EvalT (fun i : Steps a ↦ .pair (x i.1) (.pair (.idx i.2.val) (v i.1 i.2.val)))
      (fun i ↦ v i.1 (i.2.val+1))) : EvalT x (fun i ↦ v i (a i)) := by
  let N := fun i ↦ size (x i)
  have hn : Time N a := indexBound count
  have hi : Time (fun i : Steps a ↦ N i.1) (fun i ↦ size (.idx i.2.val)) :=
    (hn.pull Sigma.fst).mono fun i ↦ i.2.isLt
  have hs : Time (fun i : Steps a ↦ N i.1)
      (fun i ↦ size (.pair (x i.1) (.pair (.idx i.2.val) (v i.1 i.2.val)))) := by
    refine ((Small.base.add ((hi.add store).add (.const 1))).add (.const 1)).mono fun i ↦ ?_
    exact (size_pair ..).trans (Nat.add_le_add_right (Nat.add_le_add_left (size_pair ..) _) _)
  obtain ⟨p,c,hp,cp,ht,hw⟩ := treeWithTUBranches_aux_eval.bin count
  obtain ⟨q,b,hq,cq,h₀,w₀⟩ := init
  obtain ⟨r,t,hr,cr,ht',hw'⟩ := body.scale hs
  have tm := (Small.sum (f := fun u i ↦ (t ⟨u,i⟩).time) ht' hn).add ((hn.add (.const 1)).pow 2)
  have w := Small.sup (N := N) (P := fun _ _ ↦ True) (f := fun u i ↦ (t ⟨u,i⟩).bits) hw'
  exact ⟨.loop p q r,fun u ↦ (c u).join ((b u).join (.many fun i ↦ t ⟨u,i⟩)),
    fun u ↦ .loop (y := v u) (hp u) (hq u) fun i ↦ hr ⟨u,i⟩,
    fun u ↦ by simp [Cost.join,Cost.many,cp,cq,cr],
    (ht.add ((h₀.add tm).add (.const 1))).add (.const 1),hw.max (w₀.max w)⟩

open Terrain.Sorted.Farm
open private addressCode locate from GroupOptimization.DeltaModularIP.Shared.Terrain.FarmRound

private def treeWithTUBranches_aux_diag (S : SignedSumTree n b l) :=
  (Matrix.blockDiagonal' (fun u ↦ (S.A u).map (Int.castRingHom (ZMod 2)))).submatrix
    (blocks S.rows).e (blocks S.cols).e

private theorem treeWithTUBranches_aux_diagSpace {A : Matrix (Fin r) (Fin n) ℤ}
    (S : SignedSumTree n b l) (hs : S.Valid A) :
    BinaryCode.space (treeWithTUBranches_aux_diag S) =
      Replication.copies (treeWithTUBranches_aux_independent S) (blocks S.cols).e := by
  let e := (blocks S.cols).e
  let g := (blocks S.rows).e
  let M := treeWithTUBranches_aux_diag S
  have eq (x : treeWithTUBranches_aux_words S) (u) (i : Fin (S.rows u)) :
      (M *ᵥ (x ∘ e)) (g.symm ⟨u,i⟩) =
        ((S.A u).map (Int.castRingHom (ZMod 2)) *ᵥ treeWithTUBranches_aux_at S u x) i := by
    let B := fun a ↦ (S.A a).map (Int.castRingHom (ZMod 2))
    change ∑ j, blockDiagonal' B (g (g.symm ⟨u,i⟩)) (e j) * x (e j) = _
    rw [Equiv.apply_symm_apply,e.sum_comp (fun j ↦ blockDiagonal' B ⟨u,i⟩ j * x j),
      Fintype.sum_sigma,Finset.sum_eq_single_of_mem u (Finset.mem_univ u)]
    · simp only [blockDiagonal'_apply_eq]
      rfl
    intro v _ ne
    simp [blockDiagonal'_apply_ne _ _ _ ne.symm]
  have ker (x : treeWithTUBranches_aux_words S) :
      x ∘ e ∈ Binary.dual (BinaryCode.space M) ↔ x ∈ Binary.dual (treeWithTUBranches_aux_independent S) := by
    rw [BinaryCode.mem_dual_space]
    constructor
    · intro h
      apply Binary.mem_dual.mpr
      intro y hy
      rw [dotProduct,Fintype.sum_sigma]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      rw [treeWithTUBranches_aux_independent,Submodule.mem_iInf] at hy
      have xmem : treeWithTUBranches_aux_at S u x ∈ S.cycles u := by
        rw [← (hs.2.2.2.2.2.2 u).2.1]
        apply LinearMap.mem_ker.mpr
        funext i
        exact (eq x u i).symm.trans (congrFun h _)
      exact (dotProduct_comm (treeWithTUBranches_aux_at S u y) _).trans
        (Binary.mem_dual.mp (hy u) _ xmem)
    intro h
    funext j
    obtain ⟨⟨u,i⟩,rfl⟩ := g.symm.surjective j
    rw [eq]
    have hh := treeWithTUBranches_aux_local S h u
    rw [← (hs.2.2.2.2.2.2 u).2.1] at hh
    exact congrFun (LinearMap.mem_ker.mp hh) i
  suffices H : Binary.dual (BinaryCode.space M) = Binary.dual
      (Replication.copies (treeWithTUBranches_aux_independent S) e) by
    simpa only [Binary.dual_dual] using congrArg Binary.dual H
  rw [PartialDevice.dual_copies_equiv]
  ext x
  constructor
  · intro hx
    have h : (x ∘ e.symm) ∘ e = x := funext fun i ↦ congrArg x (e.symm_apply_apply i)
    exact ⟨_,(ker _).mp (h.symm ▸ hx),h⟩
  rintro ⟨y,hy,rfl⟩
  exact (ker y).mpr hy

variable {E : Env Ω} {b l n r : Ω → ℕ}
    {S : ∀ i, SignedSumTree (n i) (b i) (l i)}

private theorem treeWithTUBranches_aux_widths (h : SP E (fun i ↦ (S i).indexedEncode)) :
    SP E (fun i ↦ Pricing.widths (S i).cols) ∧ SP E (fun i ↦ Pricing.widths (S i).rows) := by
  constructor
  · exact h.snd.fst.len.vec fun _ p j ↦ ((h.snd.fst.pull p).get (i := fun a ↦ a.2) j).fst
  exact h.snd.fst.len.vec fun _ p j ↦ ((h.snd.fst.pull p).get (i := fun a ↦ a.2) j).snd.fst.len

private theorem treeWithTUBranches_aux_diagEntry
    (tu : ∀ i u, TU ((S i).A u)) (h : SP E (fun i ↦ (S i).indexedEncode))
    {u v : ∀ i, Fin (b i)} {a : ∀ i, Fin ((S i).rows (u i))} {t : ∀ i, Fin ((S i).cols (v i))}
    (hu : SP E (fun i ↦ .idx (u i).val)) (hv : SP E (fun i ↦ .idx (v i).val))
    (ha : SP E (fun i ↦ .idx (a i).val)) (ht : SP E (fun i ↦ .idx (t i).val)) :
    SP E (fun i ↦ BinaryCode.scalar ((Matrix.blockDiagonal' fun w ↦
      ((S i).A w).map (Int.castRingHom (ZMod 2))) ⟨u i,a i⟩ ⟨v i,t i⟩)) := by
  let C (i) := u i = v i
  refine (hu.eqFin hv).branch ?_ ?_
  · let L := E.on_lift C
    let j (i : Subtype C) := Fin.cast (congrArg (S i.val).cols (Eq.symm i.property)) (t i.val)
    have mat := (h.snd.fst.get (i := u) hu).snd.fst
    have row := mat.get (i := a) ha
    have entry := (row.pull L).get (i := j) (ht.pull L)
    refine (entry.eqQ (Run.zeroQ _)).neg.iff fun i ↦ ?_
    have eq (k : Ω) (hk : C k) : ((Matrix.blockDiagonal' fun w ↦
        ((S k).A w).map (Int.castRingHom (ZMod 2))) ⟨u k,a k⟩ ⟨v k,t k⟩) =
        ((S k).A (u k) (a k) (j ⟨k,hk⟩) : ZMod 2) := by
      rw [Matrix.blockDiagonal'_apply',dite_eq_left hk]
      simp only [j,Matrix.map_apply,Int.coe_castRingHom,Fin.cast_eq_cast]
    rw [eq i.val i.property]
    obtain ⟨s,hs⟩ := (tu i.val (u i.val)).apply (a i.val) (j i)
    change (¬ ((S i.val).A (u i.val) (a i.val) (j i) : ℚ) = 0) ↔
      ((S i.val).A (u i.val) (a i.val) (j i) : ZMod 2) ≠ 0
    rw [← hs]
    cases s <;> decide
  exact (Run.no _).congr fun i ↦ by
    simp [BinaryCode.scalar,Matrix.blockDiagonal'_apply',i.property]

private theorem treeWithTUBranches_aux_diagCode
    (tu : ∀ i u, TU ((S i).A u)) (h : SP E (fun i ↦ (S i).indexedEncode)) :
    SP E (fun i ↦ BinaryCode.matrix (treeWithTUBranches_aux_diag (S i))) := by
  obtain ⟨cols,rows⟩ := treeWithTUBranches_aux_widths h
  refine (totalCode rows).vec fun _ p a ↦ ?_
  refine ((totalCode cols).pull p).vec fun _ q b ↦ ?_
  obtain ⟨u,i⟩ := locate (t := fun k ↦ k.1.2) (rows.pull (q.trans p)) (a.pull q)
  obtain ⟨v,j⟩ := locate (t := fun k ↦ k.2) (cols.pull (q.trans p)) b
  exact treeWithTUBranches_aux_diagEntry (fun k ↦ tu k.1.1) (h.pull (q.trans p)) u v i j

open Stable DisplayTree

variable {j : ∀ i, Fin (l i)}

private theorem treeWithTUBranches_aux_arcs
    (tree : SP E (fun i ↦ (S i).indexedEncode)) (edge : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ (Numbering.fin (b i)).edges (arcs (S i).tree (j i))) := by
  have dim := tree.snd.fst.len
  have links := tree.fst.snd
  unfold Numbering.edges Numbering.table Numbering.fin
  refine dim.vec fun _ l x ↦ ?_
  refine (dim.pull l).vec fun _ m y ↦ ?_
  refine ((links.len.pull (m.trans l)).any
    (R := fun (i : Steps (fun u : Steps b ↦ b u.1)) a ↦ a ≠ j i.1.1 ∧
      (((S i.1.1).tree.parent a = i.1.2 ∧ (S i.1.1).tree.child a = i.2) ∨
       ((S i.1.1).tree.child a = i.1.2 ∧ (S i.1.1).tree.parent a = i.2))) ?_).congr
    fun _ ↦ congrArg Value.bit (decide_eq_decide.mpr (by simp [arcs]))
  intro _ t a
  have u := x.pull (t.trans m)
  have v := y.pull t
  have pair := (links.pull (t.trans (m.trans l))).get (i := fun i ↦ i.2) a
  have diff := (a.eq (edge.pull (t.trans (m.trans l)))).neg
  have left := (pair.fst.eq u).conj (pair.snd.eq v)
  have right := (pair.snd.eq u).conj (pair.fst.eq v)
  exact (diff.conj (left.disj right)).iff fun _ ↦ by simp [Fin.ext_iff]

private theorem treeWithTUBranches_aux_contains {u : ∀ i, Fin (b i)}
    (tree : SP E (fun i ↦ (S i).indexedEncode)) (edge : SP E (fun i ↦ .idx (j i).val))
    (vertex : SP E (fun i ↦ .idx (u i).val)) :
    SP E (fun i ↦ .bit (decide (u i ∈ (S i).tree.branch (j i)))) := by
  have adj := treeWithTUBranches_aux_arcs (S := S) (j := j) tree edge
  have start := (tree.fst.snd.get (i := j) edge).snd
  exact (Numbering.canReachCode (E := E) (L := fun i ↦ Numbering.fin (b i))
    (D := fun i ↦ arcs (S i).tree (j i)) (s := fun i ↦ (S i).tree.child (j i))
    (t := u) adj start vertex).iff fun i ↦ (reachBranch _ _ _).symm

private theorem treeWithTUBranches_aux_address {s : Ω → Bool} {a : ∀ i, Fin ((S i).size (j i))}
    (tree : SP E (fun i ↦ (S i).indexedEncode)) (edge : SP E (fun i ↦ .idx (j i).val))
    (side : SP E (fun i ↦ .bit (s i))) (port : SP E (fun i ↦ .idx (a i).val)) :
    SP E (fun i ↦ .idx ((blocks (S i).cols).e.symm
      (treeWithTUBranches_aux_copy (S i) (j i) (s i) (a i))).val) := by
  have ends := tree.fst.snd.get (i := j) edge
  have pos := (tree.snd.snd.snd.get (i := j) edge).get (i := a) port
  refine addressCode (j := fun i ↦ endpoint (S i).tree (j i) (s i))
    (k := fun i ↦ (S i).copy (j i) (s i) (a i)) (treeWithTUBranches_aux_widths tree).1 ?_ ?_
  · exact (side.holds.ite ends.snd ends.fst).congr fun i ↦ by cases s i <;> simp [endpoint]
  exact (side.holds.ite pos.snd.fst pos.fst).congr fun i ↦ by cases s i <;> simp

private def treeWithTUBranches_aux_table {n b l m : ℕ} (S : SignedSumTree n b l)
    (B : Matrix (Fin m) (treeWithTUBranches_aux_site S) ℤ) :=
  Value.integerMatrix (B.submatrix id (blocks S.cols).e)

private theorem treeWithTUBranches_aux_augCode
    {m : Ω → ℕ} {B : ∀ i, Matrix (Fin (m i)) (treeWithTUBranches_aux_site (S i)) ℤ}
    (tree : SP E (fun i ↦ (S i).indexedEncode)) (edge : SP E (fun i ↦ .idx (j i).val))
    (mat : SP E (fun i ↦ treeWithTUBranches_aux_table (S i) (B i))) (s : Bool) :
    SP E (fun i ↦ ApproxApp.columnArray (treeWithTUBranches_aux_aug (S i) (j i) s
      (blocks (S i).cols).e (m i) (B i))) := by
  have side : SP E (fun _ ↦ .bit s) := by cases s; exact Run.no _; exact Run.yes _
  have ports := (tree.snd.snd.snd.get (i := j) edge).len
  refine mat.len.vec fun F p row ↦ ?_
  have data := (mat.pull p).get (i := fun i ↦ i.2) row
  have tail : SP F (fun i : Steps m ↦ .vec ((S i.1).size (j i.1)) fun a ↦
      .rat (B i.1 i.2 (treeWithTUBranches_aux_copy (S i.1) (j i.1) s a))) := by
    refine (ports.pull p).vec fun _ q a ↦ ?_
    have addr := treeWithTUBranches_aux_address (a := fun i ↦ i.2)
      (tree.pull (q.trans p)) (edge.pull (q.trans p)) (side.pull (q.trans p)) a
    refine ((data.pull q).get (i := fun i ↦ (blocks (S i.1.1).cols).e.symm
      (treeWithTUBranches_aux_copy (S i.1.1) (j i.1.1) s i.2)) addr).congr fun i ↦ ?_
    simp
  refine (data.appendArray tail).congr fun i ↦ congrArg (Value.vec _) ?_
  funext a
  induction a using Fin.addCases with
  | left a => simp [Fin.append_left,treeWithTUBranches_aux_aug]
  | right a => simp [Fin.append_right,treeWithTUBranches_aux_aug]

private theorem treeWithTUBranches_aux_pickCode
    {m : Ω → ℕ} {C : ∀ i, Matrix (Fin (m i))
      (Fin (blocks (S i).cols).n ⊕ Fin (blocks (S i).cols).n) ℤ}
    (tree : SP E (fun i ↦ (S i).indexedEncode)) (edge : SP E (fun i ↦ .idx (j i).val))
    (mat : SP E (fun i ↦ ApproxApp.columnArray (C i))) :
    SP E (fun i ↦ treeWithTUBranches_aux_table (S i)
      ((C i).submatrix id (treeWithTUBranches_aux_choose (S i) (j i) (blocks (S i).cols).e))) := by
  have cols := (treeWithTUBranches_aux_widths tree).1
  have dim := totalCode cols
  refine mat.len.vec fun _ p r ↦ ?_
  have row := (mat.pull p).get (i := fun i ↦ i.2) r
  refine (dim.pull p).vec fun _ q a ↦ ?_
  obtain ⟨u,_⟩ := locate (t := fun i ↦ i.2) (cols.pull (q.trans p)) a
  have test := treeWithTUBranches_aux_contains
    (tree.pull (q.trans p)) (edge.pull (q.trans p)) u
  have left := (row.pull q).get (i := fun i ↦ i.2.castAdd (blocks (S i.1.1).cols).n) a
  have right := (row.pull q).get (i := fun i ↦ i.2.natAdd (blocks (S i.1.1).cols).n)
    ((dim.pull (q.trans p)).add a)
  refine (test.ite right left).congr fun i ↦ ?_
  simp only [Matrix.submatrix_apply,id_eq,treeWithTUBranches_aux_choose,Equiv.symm_apply_apply,
    finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd]
  split <;> rfl

local notation "BinT" => TrimodularIP.Margin.Binary

section AssemblyLoop

variable {n b l r : ℕ}

/-- The branch at edge j keeps that separator free. After t iterations
all earlier edges except j have been joined. -/
private def treeWithTUBranches_aux_seen (j : Fin l) (t : ℕ) :=
  Finset.univ.filter fun a : Fin l ↦ a.val < t ∧ a ≠ j

private structure treeWithTUBranches_aux_state (S : SignedSumTree n b l) (J : Finset (Fin l)) where
  m : ℕ
  B : Matrix (Fin m) (treeWithTUBranches_aux_site S) ℤ
  small : m ≤ (blocks S.cols).n + (blocks S.cols).n
  tu : TU B
  rows : row₂ B = treeWithTUBranches_aux_partial S J

private def treeWithTUBranches_aux_state.data {S : SignedSumTree n b l} {J : Finset (Fin l)}
    (Q : treeWithTUBranches_aux_state S J) := treeWithTUBranches_aux_table S Q.B

private structure treeWithTUBranches_aux_sideTask where
  n : ℕ
  b : ℕ
  l : ℕ
  r : ℕ
  S : SignedSumTree n b l
  A : Matrix (Fin r) (Fin n) ℤ
  hs : S.Valid A
  j : Fin l

local notation "SideT" => treeWithTUBranches_aux_sideTask

private def treeWithTUBranches_aux_sideTask.src (i : SideT) :=
  start (.pair i.S.indexedEncode (.idx i.j.val))

private def treeWithTUBranches_aux_init (i : SideT) : treeWithTUBranches_aux_state i.S (treeWithTUBranches_aux_seen i.j 0) := by
  let e := (blocks i.S.cols).e
  let M := treeWithTUBranches_aux_diag i.S
  have reg : Shared.Binary.Regular (BinaryCode.space M) := by
    rw [show M = _ from rfl,treeWithTUBranches_aux_diagSpace i.S i.hs]
    exact Replication.regular _ (treeWithTUBranches_aux_initial i.S i.hs)
  have ok := (SignTable.witness_ok M).mp reg
  refine ⟨_,(SignTable.witness M).submatrix id e.symm,?_,ok.1.submatrix _ _,?_⟩
  · apply le_trans _ (Nat.le_add_right _ _)
    simpa using ok.2.1.fintype_card_le_finrank
  refine (Replication.span_read _ _).trans ?_
  change Replication.copies (Shared.Binary.rowSpace (SignTable.witness M)) e.symm = _
  rw [ok.2.2,treeWithTUBranches_aux_diagSpace i.S i.hs,Replication.copies_leftInverse _ e.apply_symm_apply]
  ext x
  simp [treeWithTUBranches_aux_seen,treeWithTUBranches_aux_partialMem,treeWithTUBranches_aux_independent]

private theorem treeWithTUBranches_aux_initCode :
    BinT treeWithTUBranches_aux_sideTask.src (fun i ↦ (treeWithTUBranches_aux_init i).data) := by
  have arg : BinT treeWithTUBranches_aux_sideTask.src treeWithTUBranches_aux_sideTask.src := Certificates.Act.arg _ rfl
  have h : BinT treeWithTUBranches_aux_sideTask.src (fun i ↦ SignTable.source (treeWithTUBranches_aux_diag i.S)) := by
    refine arg.fst.pair (TrimodularIP.Margin.Binary.map arg.fst arg.snd.fst fun _ tree ↦ ?_)
    exact (totalCode (treeWithTUBranches_aux_widths tree).1).both
      (treeWithTUBranches_aux_diagCode (fun i u ↦ (i.hs.2.2.2.2.2.2 u).1) tree)
  refine (SignTable.answerCode h).snd.congr fun i ↦ ?_
  simp [treeWithTUBranches_aux_init,treeWithTUBranches_aux_state.data,treeWithTUBranches_aux_table,Matrix.submatrix_submatrix,Function.comp_def]
  rfl

private structure treeWithTUBranches_aux_stepTask extends SideT where
  a : Fin l
  Q : treeWithTUBranches_aux_state S (treeWithTUBranches_aux_seen j a.val)

local notation "StepT" => treeWithTUBranches_aux_stepTask

private def treeWithTUBranches_aux_stepTask.src (i : StepT) :=
  start (.pair i.S.indexedEncode (.pair (.idx i.j.val) (.pair (.idx i.a.val) i.Q.data)))

private def treeWithTUBranches_aux_stepTask.input (i : StepT) :=
  ApproxApp.joinInput (treeWithTUBranches_aux_aug i.S i.a false (blocks i.S.cols).e _ i.Q.B)
    (treeWithTUBranches_aux_aug i.S i.a true (blocks i.S.cols).e _ i.Q.B)

private theorem treeWithTUBranches_aux_stepInput :
    BinT treeWithTUBranches_aux_stepTask.src (fun i ↦ start i.input) := by
  have arg : BinT treeWithTUBranches_aux_stepTask.src treeWithTUBranches_aux_stepTask.src := Certificates.Act.arg _ rfl
  refine arg.fst.pair (TrimodularIP.Margin.Binary.map arg.fst arg.snd fun _ h ↦ ?_)
  have dim := totalCode (treeWithTUBranches_aux_widths h.fst).1
  have edge := h.snd.snd.fst
  have ports := (h.fst.snd.snd.snd.get (i := fun i ↦ i.a) edge).len
  exact dim.both (dim.both (ports.both ((treeWithTUBranches_aux_augCode h.fst edge h.snd.snd.snd false).both
    (treeWithTUBranches_aux_augCode h.fst edge h.snd.snd.snd true))))

private def treeWithTUBranches_aux_advance (i : StepT) {m : ℕ}
    (C : Matrix (Fin m) (Fin (blocks i.S.cols).n ⊕ Fin (blocks i.S.cols).n) ℤ)
    (sz : m ≤ (blocks i.S.cols).n + (blocks i.S.cols).n) (tu : TU C)
    (rows : row₂ (C.submatrix id (treeWithTUBranches_aux_choose i.S i.a (blocks i.S.cols).e)) =
      treeWithTUBranches_aux_partial i.S (insert i.a (treeWithTUBranches_aux_seen i.j i.a.val))) :
    treeWithTUBranches_aux_state i.S (treeWithTUBranches_aux_seen i.j (i.a.val+1)) :=
  if h : i.a = i.j then
    ⟨_,i.Q.B,i.Q.small,i.Q.tu,by
      rw [i.Q.rows]
      congr 1
      ext k
      simp [treeWithTUBranches_aux_seen,← h,Fin.ext_iff]
      omega⟩
  else
    ⟨_,_,sz,tu.submatrix _ _,by
      rw [rows]
      congr 1
      ext k
      simp [treeWithTUBranches_aux_seen,Fin.ext_iff]
      have ne := mt Fin.ext h
      omega⟩

private theorem treeWithTUBranches_aux_step :
    ∃ next : ∀ i : StepT, treeWithTUBranches_aux_state i.S (treeWithTUBranches_aux_seen i.j (i.a.val+1)),
      EvalT treeWithTUBranches_aux_stepTask.src (fun i ↦ (next i).data) := by
  obtain ⟨q,d,e,run⟩ := treeWithTUBranches_aux_pass
  choose t z exec calls tm bits m C eq sz tu rows using fun i : StepT ↦
    run i.S i.A (blocks i.S.cols).e (treeWithTUBranches_aux_seen i.j i.a.val) i.a i.Q.B i.hs
      (by simp [treeWithTUBranches_aux_seen]) i.Q.tu i.Q.rows
  have arg : BinT treeWithTUBranches_aux_stepTask.src treeWithTUBranches_aux_stepTask.src := Certificates.Act.arg _ rfl
  have input := treeWithTUBranches_aux_stepInput
  have hM := indexBound (TrimodularIP.Margin.Binary.map arg.fst arg.snd.snd.snd.snd fun _ h ↦ h.len)
  have hN := indexBound input.snd.fst
  have hp := indexBound input.snd.snd.snd.fst
  have reply := treeWithTUBranches_aux_eval.call (q := q) (d := d) (e := e)
    (z := fun i ↦ ApproxApp.columnArray (C i)) input ((((hM.add hM).add hN).add hN).add hp)
    fun i ↦ ⟨t i,z i,exec i,calls i,tm i,bits i,eq i⟩
  refine ⟨fun i ↦ treeWithTUBranches_aux_advance i (C i) (sz i) (tu i) (rows i),?_⟩
  refine ((treeWithTUBranches_aux_eval.bin arg.snd).pair reply).after arg.fst fun _ h ↦ ?_
  have pick := treeWithTUBranches_aux_pickCode h.fst.fst h.fst.snd.snd.fst h.snd
  refine ((h.fst.snd.snd.fst.eqFin h.fst.snd.fst).ite h.fst.snd.snd.snd pick).congr fun i ↦ ?_
  dsimp only [treeWithTUBranches_aux_advance]
  split_ifs <;> rfl

private def treeWithTUBranches_aux_walk (next : ∀ i : StepT, treeWithTUBranches_aux_state i.S (treeWithTUBranches_aux_seen i.j (i.a.val+1)))
    (i : SideT) : ∀ t, treeWithTUBranches_aux_state i.S (treeWithTUBranches_aux_seen i.j t)
  | 0 => treeWithTUBranches_aux_init i
  | t+1 =>
    if h : t < i.l then next ⟨i,⟨t,h⟩,treeWithTUBranches_aux_walk next i t⟩
    else
      let Q := treeWithTUBranches_aux_walk next i t
      ⟨_,Q.B,Q.small,Q.tu,by
        rw [Q.rows]
        congr 1
        ext a
        simp [treeWithTUBranches_aux_seen]
        omega⟩

/-- Each join has at most twice as many rows as there are occurrences.
The retained matrix is TU, so its entries also have bounded size. -/
private theorem treeWithTUBranches_aux_loop :
    ∃ Q : ∀ i : SideT, treeWithTUBranches_aux_state i.S (Finset.univ.erase i.j),
      EvalT treeWithTUBranches_aux_sideTask.src (fun i ↦ (Q i).data) := by
  obtain ⟨next,step⟩ := treeWithTUBranches_aux_step
  let W := treeWithTUBranches_aux_walk next
  have arg : BinT treeWithTUBranches_aux_sideTask.src treeWithTUBranches_aux_sideTask.src := Certificates.Act.arg _ rfl
  have count := TrimodularIP.Margin.Binary.map arg.fst arg.snd.fst fun _ h ↦ h.fst.snd.len
  have N := indexBound (TrimodularIP.Margin.Binary.map arg.fst arg.snd.fst fun _ h ↦
    totalCode (treeWithTUBranches_aux_widths h).1)
  have final (i : SideT) : row₂ (W i i.l).B = treeWithTUBranches_aux_partial i.S (Finset.univ.erase i.j) := by
    rw [(W i i.l).rows]
    congr 1
    ext x
    simp [treeWithTUBranches_aux_seen]
  refine ⟨fun i ↦ ⟨_,(W i i.l).B,(W i i.l).small,(W i i.l).tu,final i⟩,?_⟩
  refine treeWithTUBranches_aux_eval.loop (v := fun i t ↦ (W i t).data) count (.bin treeWithTUBranches_aux_initCode) ?_ ?_
  · let π := fun i : Steps treeWithTUBranches_aux_sideTask.l ↦ i.1
    refine SignTable.ternaryTime (B := fun i : Steps treeWithTUBranches_aux_sideTask.l ↦
        (W i.1 i.2.val).B.submatrix id (blocks i.1.S.cols).e)
      (((N.add N).pull π).mono fun i ↦ (W i.1 i.2.val).small) (N.pull π) ?_
    intro i j k
    obtain ⟨s,eq⟩ := ((W i.1 i.2.val).tu.submatrix id (blocks i.1.S.cols).e).apply j k
    rw [← eq]
    cases s <;> decide
  · let task : Steps treeWithTUBranches_aux_sideTask.l → StepT := fun i ↦ ⟨i.1,i.2,W i.1 i.2.val⟩
    let src (i : Steps treeWithTUBranches_aux_sideTask.l) := Value.pair i.1.src
      (.pair (.idx i.2.val) (W i.1 i.2.val).data)
    have h : BinT src src := Certificates.Act.arg _ rfl
    have pre : BinT src (fun i ↦ (task i).src) :=
      h.fst.fst.pair (h.fst.snd.fst.pair (h.fst.snd.snd.pair h.snd))
    have eq : (fun i : Steps treeWithTUBranches_aux_sideTask.l ↦ (W i.1 (i.2.val+1)).data) =
        (fun i ↦ (next (task i)).data) := by
      funext i
      simp only [W,treeWithTUBranches_aux_walk,dite_eq_left i.2.isLt]
      rfl
    rw [eq]
    exact (treeWithTUBranches_aux_eval.bin pre).seq (step.pull task)

end AssemblyLoop

section BranchOutput

variable {d p m : ℕ}

private def treeWithTUBranches_aux_order (X : Set (Fin d)) : Fin X.toFinset.card ≃ X :=
  (X.toFinset.orderIsoOfFin rfl).toEquiv.trans (Equiv.subtypeEquivRight fun _ ↦ Set.mem_toFinset)

private def treeWithTUBranches_aux_pack (X : Set (Fin d)) (p : ℕ) :
    Fin (X.toFinset.card+p) ≃ (↥X ⊕ Fin p) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (treeWithTUBranches_aux_order X) (Equiv.refl _))

private def treeWithTUBranches_aux_rewrite (a p : ℕ) (x : Fin (a+p) → ZMod 2) :=
  Fin.append (fun i : Fin a ↦ x (i.castAdd p))
    (Ports.recode fun j : Fin p ↦ x (Fin.natAdd a j))

private def treeWithTUBranches_aux_result (a p : ℕ) (use : Bool)
    (B : Matrix (Fin m) (Fin (a+p)) ℤ) :=
  let A := B.map (Int.castRingHom (ZMod 2))
  if use then Matrix.of fun i ↦ treeWithTUBranches_aux_rewrite a p (BinaryCode.checks A i)
  else BinaryCode.table A

private theorem treeWithTUBranches_aux_resultSpace (X : Set (Fin d)) (p : ℕ) (use : Bool)
    (B : Matrix (Fin m) (Fin (X.toFinset.card+p)) ℤ) (K : BinarySpace (↥X ⊕ Fin p))
    (rows : row₂ B = Replication.copies (dual K) (treeWithTUBranches_aux_pack X p)) :
    BinaryCode.space (treeWithTUBranches_aux_result X.toFinset.card p use B) =
      Replication.copies (if use then K.map (treeWithTUBranches_aux_switch X p) else dual K) (treeWithTUBranches_aux_pack X p) := by
  let e := treeWithTUBranches_aux_pack X p
  let A := B.map (Int.castRingHom (ZMod 2))
  cases use
  · exact (BinaryCode.sweep A).2.trans rows
  let R := BinaryCode.checks A
  have hR : BinaryCode.space R = Replication.copies K e := by
    refine (BinaryCode.dual A).trans ?_
    change Shared.Binary.dual (row₂ B) = _
    rw [rows,PartialDevice.dual_copies_equiv,dual_eq,Shared.Binary.dual_dual]
  have hK : K = Replication.copies (BinaryCode.space R) e.symm := by
    rw [hR,Replication.copies_leftInverse _ e.apply_symm_apply]
  change BinaryCode.space (Matrix.of fun i ↦ treeWithTUBranches_aux_rewrite X.toFinset.card p (R i)) =
    Replication.copies (K.map (treeWithTUBranches_aux_switch X p)) e
  rw [hK]
  unfold BinaryCode.space Replication.copies
  simp only [Submodule.map_span,← Set.range_comp]
  congr 2
  funext i j
  change treeWithTUBranches_aux_rewrite X.toFinset.card p (R i) j =
    treeWithTUBranches_aux_switch X p (R i ∘ e.symm) (e j)
  induction j using Fin.addCases with
  | left j =>
    rw [treeWithTUBranches_aux_rewrite,Fin.append_left]
    have h : e (j.castAdd p) = Sum.inl (treeWithTUBranches_aux_order X j) := by simp [e,treeWithTUBranches_aux_pack]
    rw [h]
    change _ = R i (e.symm (.inl (treeWithTUBranches_aux_order X j)))
    rw [← h,e.symm_apply_apply]
  | right j =>
    rw [treeWithTUBranches_aux_rewrite,Fin.append_right]
    have h (a : Fin p) : e (Fin.natAdd X.toFinset.card a) = Sum.inr a := by simp [e,treeWithTUBranches_aux_pack]
    rw [h]
    change _ = Ports.recode (fun a ↦ R i (e.symm (.inr a))) j
    simp only [← h,Equiv.symm_apply_apply]

private def treeWithTUBranches_aux_signed (X : Set (Fin d)) (p : ℕ) (use : Bool)
    (B : Matrix (Fin m) (Fin (X.toFinset.card+p)) ℤ) :=
  (SignTable.witness (treeWithTUBranches_aux_result X.toFinset.card p use B)).submatrix id (treeWithTUBranches_aux_pack X p).symm

private theorem treeWithTUBranches_aux_signedRows (X : Set (Fin d)) (p : ℕ) (use : Bool)
    (B : Matrix (Fin m) (Fin (X.toFinset.card+p)) ℤ) (K : BinarySpace (↥X ⊕ Fin p))
    (rows : row₂ B = Replication.copies (dual K) (treeWithTUBranches_aux_pack X p))
    (reg : Regular (if use then K.map (treeWithTUBranches_aux_switch X p) else dual K)) :
    TU (treeWithTUBranches_aux_signed X p use B) ∧ row₂ (treeWithTUBranches_aux_signed X p use B) =
      (if use then K.map (treeWithTUBranches_aux_switch X p) else dual K) := by
  have sp := treeWithTUBranches_aux_resultSpace X p use B K rows
  obtain ⟨tu,_,ok⟩ := (SignTable.witness_ok _).mp
    (sp.symm ▸ Replication.regular (treeWithTUBranches_aux_pack X p) ((regular_iff _).mp reg) :
      Shared.Binary.Regular (BinaryCode.space (treeWithTUBranches_aux_result X.toFinset.card p use B)))
  refine ⟨tu.submatrix _ _,(Replication.span_read _ _).trans ?_⟩
  exact (congrArg (fun V ↦ Replication.copies V (treeWithTUBranches_aux_pack X p).symm) (ok.trans sp)).trans
    (Replication.copies_leftInverse _ (treeWithTUBranches_aux_pack X p).apply_symm_apply)

end BranchOutput

variable {p : Ω → ℕ}

private theorem treeWithTUBranches_aux_bitSum {f g : Ω → ZMod 2}
    (u : SP E (fun i ↦ BinaryCode.scalar (f i))) (v : SP E (fun i ↦ BinaryCode.scalar (g i))) :
    SP E (fun i ↦ BinaryCode.scalar (f i + g i)) :=
  ((u.conj v.neg).disj (u.neg.conj v)).iff fun _ ↦
    (by decide : ∀ x y : ZMod 2, (x ≠ 0 ∧ ¬ y ≠ 0 ∨ ¬ x ≠ 0 ∧ y ≠ 0) ↔ x + y ≠ 0) _ _

private theorem treeWithTUBranches_aux_zetaCode {f : ∀ i, Fin (p i) → ZMod 2}
    (v : SP E (fun i ↦ BinaryCode.vector (f i))) :
    SP E (fun i ↦ BinaryCode.vector (Ports.recode (f i))) := by
  refine (v.len.eq (Run.const _ 3)).branchOn ?_ ?_
  · intro D h
    let pos (a : ℕ) (ha : a < 3) (i : {i // p i = 3}) : Fin (p i.val) :=
      ⟨a, i.property.symm ▸ ha⟩
    have get (a : ℕ) (ha : a < 3) := (v.pull h).get (i := pos a ha) (Run.const _ a)
    have x := get 0 (by decide)
    have y := get 1 (by decide)
    have z := get 2 (by decide)
    refine (v.len.pull h).vec fun _ g a ↦ ?_
    refine ((a.eq (Run.zero _)).ite ((treeWithTUBranches_aux_bitSum x z).pull g)
      ((a.eq (Run.one _)).ite ((treeWithTUBranches_aux_bitSum y z).pull g) ((treeWithTUBranches_aux_bitSum x y).pull g))).congr
        fun i ↦ ?_
    simp only [Ports.recode,dite_eq_left i.1.property,pos]
    split_ifs <;> rfl
  intro D h
  exact (v.pull h).congr fun i ↦ by simp [BinaryCode.vector,Ports.recode,i.property]

private theorem treeWithTUBranches_aux_resultCode {use : Ω → Bool}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (a i+p i)) ℤ}
    (ha : SP E (fun i ↦ .idx (a i))) (hp : SP E (fun i ↦ .idx (p i)))
    (flag : SP E (fun i ↦ .bit (use i))) (data : SP E (fun i ↦ .integerMatrix (B i)))
    (tu : ∀ i, TU (B i)) :
    SP E (fun i ↦ BinaryCode.matrix (treeWithTUBranches_aux_result (a i) (p i) (use i) (B i))) := by
  have A := spacesWithMuOne_aux_bits data fun i ↦ (tu i).apply
  have checks := BinaryCode.dualCode (ha.add hp) A
  let R := fun i ↦ BinaryCode.checks ((B i).map (Int.castRingHom (ZMod 2)))
  have sw : SP E (fun i ↦ BinaryCode.matrix
      (Matrix.of fun j ↦ treeWithTUBranches_aux_rewrite (a i) (p i) (R i j))) := by
    refine checks.len.vec fun D l j ↦ ?_
    have row := (checks.pull l).get (i := fun i ↦ i.2) j
    have left : SP D (fun i ↦ BinaryCode.vector
        (fun k : Fin (a i.1) ↦ R i.1 i.2 (k.castAdd (p i.1)))) := by
      refine (ha.pull l).vec fun _ t k ↦ ?_
      exact (row.pull t).get (i := fun i ↦ i.2.castAdd (p i.1.1)) k
    have right : SP D (fun i ↦ BinaryCode.vector
        (fun k : Fin (p i.1) ↦ R i.1 i.2 (Fin.natAdd (a i.1) k))) := by
      refine (hp.pull l).vec fun _ t k ↦ ?_
      exact (row.pull t).get (i := fun i ↦ Fin.natAdd (a i.1.1) i.2) ((ha.pull (t.trans l)).add k)
    refine (left.appendArray (treeWithTUBranches_aux_zetaCode right)).congr fun i ↦ congrArg (Value.vec _) ?_
    funext k
    induction k using Fin.addCases with
    | left k => simp [treeWithTUBranches_aux_rewrite]
    | right k => simp [treeWithTUBranches_aux_rewrite]
  refine (flag.holds.ite sw (BinaryCode.tableCode (ha.add hp) A)).congr fun i ↦ ?_
  cases use i <;> simp [treeWithTUBranches_aux_result,R]

variable {s : Ω → Bool}

private theorem treeWithTUBranches_aux_shoreCode (tree : SP E (fun i ↦ (S i).indexedEncode))
    (edge : SP E (fun i ↦ .idx (j i).val)) (flag : SP E (fun i ↦ .bit (s i))) :
    SP E (fun i ↦ .mask ((S i).shore (j i) (s i)).toFinset) := by
  refine tree.snd.snd.fst.len.mask fun _ l e ↦ ?_
  have vertex := ((tree.snd.snd.fst.pull l).get (i := fun i ↦ i.2) e).fst
  have inside := treeWithTUBranches_aux_contains (tree.pull l) (edge.pull l) vertex
  have pos := (flag.pull l).holds
  refine ((pos.conj inside).disj (pos.neg.conj inside.neg)).iff fun i ↦ ?_
  have mem : i.2 ∈ ((S i.1).shore (j i.1) (s i.1)).toFinset ↔
      i.2 ∈ (S i.1).shore (j i.1) (s i.1) := Set.mem_toFinset
  rw [mem]
  cases s i.1 <;> simp [SumTree.shore,SumTree.subtree]

private def treeWithTUBranches_aux_slice {n b l r : ℕ} (S : SignedSumTree n b l) (j : Fin l)
    (s : Bool) (B : Matrix (Fin r) (treeWithTUBranches_aux_site S) ℤ) :=
  B.submatrix id (treeWithTUBranches_aux_keep S j s ∘ treeWithTUBranches_aux_pack (S.shore j s) (S.size j))

private theorem treeWithTUBranches_aux_sliceCode {B : ∀ i, Matrix (Fin (r i)) (treeWithTUBranches_aux_site (S i)) ℤ}
    (tree : SP E (fun i ↦ (S i).indexedEncode)) (edge : SP E (fun i ↦ .idx (j i).val))
    (flag : SP E (fun i ↦ .bit (s i))) (mat : SP E (fun i ↦ treeWithTUBranches_aux_table (S i) (B i))) :
    SP E (fun i ↦ .integerMatrix (treeWithTUBranches_aux_slice (S i) (j i) (s i) (B i))) := by
  let X := fun i ↦ (S i).shore (j i) (s i)
  have mask := treeWithTUBranches_aux_shoreCode tree edge flag
  have ids := mask.orderedIndices (r := fun i ↦ (X i).toFinset.card) fun _ ↦ rfl
  have cols := (treeWithTUBranches_aux_widths tree).1
  have ports := (tree.snd.snd.snd.get (i := j) edge).len
  refine mat.len.vec fun D l u ↦ ?_
  have row := (mat.pull l).get (i := fun i ↦ i.2) u
  have left : SP D (fun i ↦ .vec (X i.1).toFinset.card fun k ↦
      .rat (B i.1 i.2 ((S i.1).real (treeWithTUBranches_aux_order (X i.1) k).val))) := by
    refine (mask.card.pull l).vec fun _ t k ↦ ?_
    have id := (ids.pull (t.trans l)).get (i := fun i ↦ i.2) k
    let key := fun i : Steps (fun i : Steps r ↦ (X i.1).toFinset.card) ↦
      (treeWithTUBranches_aux_order (X i.1.1) i.2).val
    have pos := (tree.snd.snd.fst.pull (t.trans l)).get (i := key) id
    have addr := addressCode (k := fun i ↦ ((S i.1.1).real (key i)).2)
      (cols.pull (t.trans l)) pos.fst pos.snd
    refine ((row.pull t).get (i := fun i ↦ (blocks (S i.1.1).cols).e.symm
      ((S i.1.1).real (key i))) addr).congr fun i ↦ ?_
    simp [key]
  have right : SP D (fun i ↦ .vec ((S i.1).size (j i.1)) fun k ↦
      .rat (B i.1 i.2 (treeWithTUBranches_aux_copy (S i.1) (j i.1) (s i.1) k))) := by
    refine (ports.pull l).vec fun _ t k ↦ ?_
    have addr := treeWithTUBranches_aux_address (a := fun i ↦ i.2)
      (tree.pull (t.trans l)) (edge.pull (t.trans l)) (flag.pull (t.trans l)) k
    refine ((row.pull t).get (i := fun i ↦ (blocks (S i.1.1).cols).e.symm
      (treeWithTUBranches_aux_copy (S i.1.1) (j i.1.1) (s i.1.1) i.2)) addr).congr fun i ↦ ?_
    simp
  refine (left.appendArray right).congr fun i ↦ congrArg (Value.vec _) ?_
  funext k
  induction k using Fin.addCases with
  | left k => simp [treeWithTUBranches_aux_slice,treeWithTUBranches_aux_pack,treeWithTUBranches_aux_keep,X]
  | right k => simp [treeWithTUBranches_aux_slice,treeWithTUBranches_aux_pack,treeWithTUBranches_aux_keep,X]

private structure treeWithTUBranches_aux_node where
  n : ℕ
  b : ℕ
  l : ℕ
  r : ℕ
  S : SignedSumTree n b l
  A : Matrix (Fin r) (Fin n) ℤ
  hs : S.Valid A
  c : Fin b

local notation "NodeT" => treeWithTUBranches_aux_node
local notation "SideT" => treeWithTUBranches_aux_sideTask

private def treeWithTUBranches_aux_node.src (o : NodeT) :=
  start (.pair o.S.indexedEncode (.idx o.c.val))

private def treeWithTUBranches_aux_node.X (o : NodeT) :=
  (treeWithTUBranches_aux_tree o.S).graph.neighborSet o.c

private def treeWithTUBranches_aux_node.k (o : NodeT) := o.X.toFinset.card

private def treeWithTUBranches_aux_node.fan (o : NodeT) : treeWithTUBranches_aux_fan o.S o.c o.k := by
  let u := treeWithTUBranches_aux_order o.X
  let t := o.S.tree
  let P (i : Fin o.k) (j : Fin o.l) :=
    (t.parent j = o.c ∧ t.child j = (u i).val) ∨ (t.child j = o.c ∧ t.parent j = (u i).val)
  have ex (i) : ∃ j, P i j := (u i).property
  let j := fun i ↦ pick (ex i)
  let s := fun i ↦ decide (t.parent (j i) = o.c)
  have ok (i) : endpoint t (j i) (!(s i)) = o.c ∧ endpoint t (j i) (s i) = (u i).val := by
    have h : P i (j i) := pick_spec (ex i)
    rcases h with h|h
    · simp [endpoint,s,h.1,h.2]
    have ne : t.parent (j i) ≠ o.c := fun hp ↦ t.outside (j i)
      ((h.1.trans hp.symm) ▸ t.inside (j i))
    simp only [endpoint,s,decide_eq_false ne,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,h.1,h.2,and_self]
  exact ⟨u,j,s,fun i ↦ (ok i).1,fun i ↦ (ok i).2⟩

private def treeWithTUBranches_aux_node.D (o : NodeT) := treeWithTUBranches_aux_ports o.fan

private def treeWithTUBranches_aux_node.idx (o : NodeT) (i : Fin o.k) :=
  Value.pair (.idx (o.fan.u i).val.val) (.pair (.idx (o.fan.j i).val) (.bit (o.fan.s i)))

variable {o : Ω → NodeT}

private theorem treeWithTUBranches_aux_indices (tree : SP E (fun i ↦ (o i).S.indexedEncode))
    (center : SP E (fun i ↦ .idx (o i).c.val)) :
    SP E (fun i ↦ .vec (o i).k (o i).idx) := by
  have mask : SP E (fun i ↦ .mask (o i).X.toFinset) := by
    have row := (treeWithTUBranches_aux_code tree).fst.get (i := fun i ↦ (o i).c) center
    refine row.len.mask fun _ l j ↦ ?_
    exact ((row.pull l).get (i := fun i ↦ i.2) j).iff fun i ↦ (show i.2 ∈ (o i.1).X.toFinset ↔ i.2 ∈ (o i.1).X from Set.mem_toFinset).symm
  have ids := mask.orderedIndices (r := fun i ↦ (o i).k) fun _ ↦ rfl
  refine mask.card.vec fun D l a ↦ ?_
  have u : SP D (fun i ↦ .idx ((o i.1).fan.u i.2).val.val) :=
    (ids.pull l).get (i := fun i ↦ i.2) a
  have c := center.pull l
  have ends := tree.fst.snd.pull l
  let P (i : Steps (fun i ↦ (o i).k)) (j : Fin (o i.1).l) :=
    let t := (o i.1).S.tree
    let x := (o i.1).c
    let y := ((o i.1).fan.u i.2).val
    (t.parent j = x ∧ t.child j = y) ∨ (t.child j = x ∧ t.parent j = y)
  have ex (i) : ∃ j, P i j := ((o i.1).fan.u i.2).property
  have edge : SP D (fun i ↦ .idx ((o i.1).fan.j i.2).val) := by
    refine ends.len.selectIndex (R := P) ex fun _ m j ↦ ?_
    have e := (ends.pull m).get (i := fun i ↦ i.2) j
    exact ((e.fst.eqFin (c.pull m)).conj (e.snd.eqFin (u.pull m))).disj
      ((e.snd.eqFin (c.pull m)).conj (e.fst.eqFin (u.pull m)))
  have t := ends.get (i := fun i ↦ (o i.1).fan.j i.2) edge
  exact u.both (edge.both (t.fst.eqFin c))

private def treeWithTUBranches_aux_node.tag {d : ℕ} : BagModel d → ℕ
  | .graphic .. => 0
  | .cographic .. => 1
  | .rTen .. => 2

private theorem treeWithTUBranches_aux_tagCode {m : Ω → ℕ} {M : ∀ i, BagModel (m i)}
    (model : SP E (fun i ↦ SignedSumTree.indexedModelCode (M i))) :
    SP E (fun i ↦ .idx (treeWithTUBranches_aux_node.tag (M i))) := by
  let v (i) := match M i with
    | .graphic _ G => indexedGraph G.tail G.head
    | .cographic _ G => indexedGraph G.tail G.head
    | .rTen f => Value.vec (m i) fun a ↦ .vec 5 fun j ↦ .bit (decide (f a j ≠ 0))
  have pair : SP E (fun i ↦ .pair (.idx (treeWithTUBranches_aux_node.tag (M i))) (v i)) := by
    refine model.congr fun i ↦ ?_
    unfold v
    cases M i <;> rfl
  exact pair.fst

private theorem treeWithTUBranches_aux_polarity (tree : SP E (fun i ↦ (o i).S.indexedEncode))
    (center : SP E (fun i ↦ .idx (o i).c.val)) :
    SP E (fun i ↦ .bit (treeWithTUBranches_aux_useDual ((o i).S.model (o i).c))) := by
  have bag := tree.snd.fst.get (i := fun i ↦ (o i).c) center
  refine ((treeWithTUBranches_aux_tagCode bag.snd.snd).eq (Run.one _)).congr fun i ↦ ?_
  cases (o i).S.model (o i).c <;> rfl

private theorem treeWithTUBranches_aux_rankCode {X : ∀ i, Set (Fin (n i))} {u : ∀ i, ↥(X i)}
    (mask : SP E (fun i ↦ .mask (X i).toFinset))
    (key : SP E (fun i ↦ .idx (u i).val.val)) :
    SP E (fun i ↦ .idx ((treeWithTUBranches_aux_order (X i)).symm (u i)).val) := by
  have ids := mask.orderedIndices (r := fun i ↦ (X i).toFinset.card) fun _ ↦ rfl
  let P (i) (k : Fin (X i).toFinset.card) := (treeWithTUBranches_aux_order (X i) k).val = (u i).val
  have ex (i) : ∃ k, P i k := ⟨_,congrArg Subtype.val ((treeWithTUBranches_aux_order (X i)).apply_symm_apply (u i))⟩
  have addr := mask.card.selectIndex (R := P) ex fun _ l a ↦
    ((ids.pull l).get (i := fun i ↦ i.2) a).eqFin (key.pull l)
  refine addr.congr fun i ↦ congrArg (fun k : Fin (X i).toFinset.card ↦ Value.idx k.val) ?_
  exact (Equiv.eq_symm_apply _).mpr (Subtype.ext (pick_spec (ex i)))

private theorem treeWithTUBranches_aux_printBranch {k : Ω → ℕ} {D : ∀ i, Ports (n i) (k i)}
    {u : ∀ i, Fin (k i)} {z : Ω → ℕ}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (((D i).X (u i)).toFinset.card + (D i).p (u i))) ℤ}
    (mask : SP E (fun i ↦ .mask ((D i).X (u i)).toFinset))
    (nbr : SP E (fun i ↦ .idx (z i)))
    (ports : SP E (fun i ↦ .idx ((D i).p (u i))))
    (mat : SP E (fun i ↦ .integerMatrix (B i))) :
    SP E (fun i ↦ (D i).branchData (u i) (z i) ((B i).submatrix id
      (treeWithTUBranches_aux_pack ((D i).X (u i)) ((D i).p (u i))).symm)) := by
  refine nbr.both (ports.both (mat.len.vec fun _ l a ↦ ?_))
  have row := (mat.pull l).get (i := fun i ↦ i.2) a
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · refine (mask.len.pull l).vec fun F t e ↦ ?_
    let X := fun i : Steps (fun j : Steps r ↦ n j.1) ↦ (D i.1.1).X (u i.1.1)
    let C := fun i : Steps (fun j : Steps r ↦ n j.1) ↦ i.2 ∈ X i
    have mem : SP F (fun i ↦ .bit (decide (C i))) :=
      ((mask.pull (t.trans l)).mem (i := fun i ↦ i.2) e).iff fun _ ↦ Set.mem_toFinset
    refine mem.branchOn ?_ ?_
    · intro G q
      let key (i : Subtype C) : ↥(X i.val) := ⟨i.val.2,i.property⟩
      have rank := treeWithTUBranches_aux_rankCode (X := fun i : Subtype C ↦ X i.val) (u := key)
        (mask.pull (q.trans (t.trans l))) (e.pull q)
      refine ((row.pull (q.trans t)).get (i := fun i ↦
        ((treeWithTUBranches_aux_order (X i.val)).symm (key i)).castAdd ((D i.val.1.1).p (u i.val.1.1))) rank).congr
          fun i ↦ ?_
      rw [dite_eq_left i.property]
      rfl
    intro G q
    exact (Run.no _).congr fun i ↦ by rw [dite_eq_right i.property]
  refine (ports.pull l).vec fun _ t a ↦ ?_
  exact (row.pull t).get (i := fun i ↦ Fin.natAdd ((D i.1.1).X (u i.1.1)).toFinset.card i.2)
    ((mask.card.pull (t.trans l)).add a)

/-- For each neighbor take the projection onto its shore and separator.
In the cographic case compute parity checks and recode the port readings.
Sign the resulting binary presentation and put the physical columns back
at their original positions. -/
private theorem treeWithTUBranches_aux_branches :
    ∃ (m : ∀ i : NodeT, Fin i.k → ℕ) (B : ∀ i j, Matrix (Fin (m i j)) (i.D.Side j) ℤ),
      (∀ i j, TU (B i j)) ∧ (∀ i j, row₂ (B i j) = treeWithTUBranches_aux_target i.fan j) ∧
      EvalT treeWithTUBranches_aux_node.src (fun i ↦ .vec i.k fun j ↦
        i.D.branchData j (i.fan.u j).val.val (B i j)) := by
  obtain ⟨Q,loop⟩ := treeWithTUBranches_aux_loop
  let I := Steps treeWithTUBranches_aux_node.k
  let task (i : I) : SideT := ⟨_,_,_,_,i.1.S,i.1.A,i.1.hs,i.1.fan.j i.2⟩
  let X (i : I) := i.1.D.X i.2
  let p (i : I) := i.1.D.p i.2
  let side (i : I) := i.1.fan.s i.2
  let use (i : I) := treeWithTUBranches_aux_useDual (i.1.S.model i.1.c)
  let R (i : I) := treeWithTUBranches_aux_slice i.1.S (task i).j (side i) (Q (task i)).B
  let M (i : I) := treeWithTUBranches_aux_result (X i).toFinset.card (p i) (use i) (R i)
  let B (i : I) := treeWithTUBranches_aux_signed (X i) (p i) (use i) (R i)
  have ok (i : I) : TU (B i) ∧ row₂ (B i) = treeWithTUBranches_aux_target i.1.fan i.2 := by
    refine treeWithTUBranches_aux_signedRows (X i) (p i) (use i) (R i) (treeWithTUBranches_aux_branch i.1.fan i.2)
      ?_ ((treeWithTUBranches_aux_centerSpec i.1.fan i.1.hs).1 i.2)
    refine (Replication.span_read _ _).trans ?_
    change Replication.copies (row₂ (Q (task i)).B)
      (treeWithTUBranches_aux_keep i.1.S (task i).j (side i) ∘ treeWithTUBranches_aux_pack (X i) (p i)) = _
    rw [(Q (task i)).rows]
    refine (Replication.copies_comp (treeWithTUBranches_aux_partial i.1.S (Finset.univ.erase (task i).j))
      (treeWithTUBranches_aux_keep i.1.S (task i).j (side i)) (treeWithTUBranches_aux_pack (X i) (p i))).symm.trans ?_
    exact congrArg (fun U ↦ Replication.copies U (treeWithTUBranches_aux_pack (X i) (p i)))
      (treeWithTUBranches_aux_projection i.1.S (task i).j (side i))
  refine ⟨fun i j ↦ (BinaryCode.keys (M ⟨i,j⟩)).card,fun i j ↦ B ⟨i,j⟩,
    fun i j ↦ (ok ⟨i,j⟩).1,fun i j ↦ (ok ⟨i,j⟩).2,?_⟩
  have arg : BinT treeWithTUBranches_aux_node.src treeWithTUBranches_aux_node.src := Certificates.Act.arg _ rfl
  have ids := TrimodularIP.Margin.Binary.map arg.fst arg.snd fun _ h ↦
    treeWithTUBranches_aux_indices (o := id) h.fst h.snd
  have count := TrimodularIP.Margin.Binary.map arg.fst ids fun _ h ↦ h.len
  refine treeWithTUBranches_aux_eval.tab count ?_
  let src (i : I) := Value.pair i.1.src (.idx i.2.val)
  have data : BinT src src := Certificates.Act.arg _ rfl
  have idx : BinT src (fun i ↦ i.1.idx i.2) := by
    refine TrimodularIP.Margin.Binary.map data.fst.fst data fun _ h ↦ ?_
    exact (treeWithTUBranches_aux_indices (o := Sigma.fst) h.fst.snd.fst h.fst.snd.snd).get
      (i := Sigma.snd) h.snd
  have pre : BinT src (fun i ↦ (task i).src) :=
    data.fst.fst.pair (data.fst.snd.fst.pair idx.snd.fst)
  have stage := (treeWithTUBranches_aux_eval.bin pre).seq (loop.pull task)
  let combined (i : I) := start (.pair (.pair i.1.src (i.1.idx i.2)) (Q (task i)).data)
  have bundle : EvalT src combined :=
    (treeWithTUBranches_aux_eval.bin data.fst.fst).pair ((treeWithTUBranches_aux_eval.bin (data.fst.pair idx)).pair stage)
  refine bundle.seq (.bin ?_)
  have h : BinT combined combined := Certificates.Act.arg _ rfl
  have input : BinT combined (fun i ↦ SignTable.source (M i)) := by
    refine h.fst.pair (TrimodularIP.Margin.Binary.map h.fst h.snd fun _ y ↦ ?_)
    have tree := y.fst.fst.snd.fst
    have edge := y.fst.snd.snd.fst
    have flag := y.fst.snd.snd.snd
    have mask := treeWithTUBranches_aux_shoreCode tree edge flag
    have ports := (tree.snd.snd.snd.get (i := fun i ↦ (task i).j) edge).len
    have slice := treeWithTUBranches_aux_sliceCode tree edge flag y.snd
    have polarity := treeWithTUBranches_aux_polarity (o := Sigma.fst) tree y.fst.fst.snd.snd
    exact (mask.card.add ports).both (treeWithTUBranches_aux_resultCode mask.card ports polarity slice
      fun i ↦ (Q (task i)).tu.submatrix _ _)
  have signed := (SignTable.answerCode input).snd
  refine TrimodularIP.Margin.Binary.map h.fst (h.snd.fst.pair signed) fun _ y ↦ ?_
  have tree := y.fst.fst.snd.fst
  have edge := y.fst.snd.snd.fst
  have mask := treeWithTUBranches_aux_shoreCode tree edge y.fst.snd.snd.snd
  have ports := (tree.snd.snd.snd.get (i := fun i ↦ (task i).j) edge).len
  exact treeWithTUBranches_aux_printBranch (D := fun i : I ↦ i.1.D) (u := Sigma.snd) mask
    y.fst.snd.fst ports y.snd

variable {v : Ω → ℕ}

private def treeWithTUBranches_aux_endPair {v : ℕ} (names : List (Fin v)) (x y : Fin v) :=
  Value.pair (.idx (names.idxOf x)) (.idx (names.idxOf y))

private theorem treeWithTUBranches_aux_triangleCode {a z : ∀ i, Fin (p i) → Fin (v i)}
    {names : ∀ i, List (Fin (v i))} (hit : ∀ i k, a i k ∈ names i)
    (data : SP E (fun i ↦ .vec (p i) fun j ↦ treeWithTUBranches_aux_endPair (names i) (a i j) (z i j))) :
    SP E (fun i ↦ .vec (p i) fun j ↦
      treeWithTUBranches_aux_endPair (names i) (treeWithTUBranches_aux_pair (a i) (z i) j).1 (treeWithTUBranches_aux_pair (a i) (z i) j).2) := by
  refine (data.len.eq (Run.const _ 3)).branchOn ?_ ?_
  · intro D h
    let pos (k : Fin 3) (i : {i // p i = 3}) := Fin.cast i.property.symm k
    let U (i : {i // p i = 3}) := treeWithTUBranches_aux_outer (a i.val ∘ Fin.cast i.property.symm)
      (z i.val ∘ Fin.cast i.property.symm)
    have get (k : Fin 3) := (data.pull h).get (i := pos k) (Run.const _ k.val)
    have test (k : Fin 3) := ((get 0).fst.eq (get k).fst).iff
      (B := fun i ↦ a i.val (pos 0 i) = a i.val (pos k i)) fun i ↦
        List.idxOf_inj (hit i.val (pos 0 i))
    have outer (k : Fin 3) : SP D (fun i ↦ .idx ((names i.val).idxOf (U i k))) := by
      refine (((test 1).conj (test 2)).ite (get k).snd (get k).fst).congr fun i ↦ ?_
      simp only [U,treeWithTUBranches_aux_outer,pos,Function.comp_apply]
      split_ifs <;> rfl
    refine (data.len.pull h).vec fun _ t j ↦ ?_
    have pair (a b) := ((outer a).both (outer b)).pull t
    refine ((j.eq (Run.zero _)).ite (pair 0 2)
      ((j.eq (Run.one _)).ite (pair 1 2) (pair 0 1))).congr fun i ↦ ?_
    simp only [treeWithTUBranches_aux_pair,dite_eq_left i.1.property]
    split_ifs <;> rfl
  intro D h
  exact (data.pull h).congr fun i ↦ by simp [treeWithTUBranches_aux_pair,i.property]

private theorem treeWithTUBranches_aux_physical {y : ∀ i, Fin ((o i).S.cols (o i).c) → Value}
    (tree : SP E (fun i ↦ (o i).S.indexedEncode)) (center : SP E (fun i ↦ .idx (o i).c.val))
    (data : SP E (fun i ↦ .vec ((o i).S.cols (o i).c) (y i))) :
    SP E (fun i ↦ .vec (o i).n fun e ↦ if h : e ∈ (o i).D.E₀ then
      y i (treeWithTUBranches_aux_col (o i).fan (.inl ⟨e,h⟩)) else .bit false) := by
  refine tree.snd.snd.fst.len.vec fun _ l e ↦ ?_
  have pos := (tree.snd.snd.fst.pull l).get (i := fun i ↦ i.2) e
  refine (pos.fst.eqFin (center.pull l)).branchOn ?_ ?_
  · intro D t
    refine ((data.pull (t.trans l)).get (i := fun i ↦ treeWithTUBranches_aux_col (o i.val.1).fan
      (.inl ⟨i.val.2,i.property⟩)) (pos.snd.pull t)).congr fun i ↦ ?_
    rw [dite_eq_left (show i.val.2 ∈ (o i.val.1).D.E₀ from i.property)]
  intro D t
  exact (Run.no _).congr fun i ↦ by
    rw [dite_eq_right (show i.val.2 ∉ (o i.val.1).D.E₀ from i.property)]

private theorem treeWithTUBranches_aux_virtualCode {y : ∀ i, Fin ((o i).S.cols (o i).c) → Value}
    (tree : SP E (fun i ↦ (o i).S.indexedEncode)) (center : SP E (fun i ↦ .idx (o i).c.val))
    (data : SP E (fun i ↦ .vec ((o i).S.cols (o i).c) (y i))) :
    SP E (fun i ↦ .vec (o i).k fun j ↦ .vec ((o i).D.p j) fun a ↦
      y i (treeWithTUBranches_aux_col (o i).fan ((o i).D.port j a))) := by
  have ids := treeWithTUBranches_aux_indices (o := o) tree center
  refine ids.len.vec fun _ l j ↦ ?_
  have info := (ids.pull l).get (i := fun i ↦ i.2) j
  have ports := (tree.snd.snd.snd.pull l).get (i := fun i ↦ (o i.1).fan.j i.2) info.snd.fst
  refine ports.len.vec fun _ t a ↦ ?_
  have pos := (ports.pull t).get (i := fun i ↦ i.2) a
  refine (data.pull (t.trans l)).get (Q := fun _ _ ↦ True) (i := fun i ↦ treeWithTUBranches_aux_col (o i.1.1).fan
    ((o i.1.1).D.port i.1.2 i.2)) ?_
  refine ((info.snd.snd.pull t).holds.ite pos.fst pos.snd.fst).congr fun i ↦ ?_
  simp only [Ports.port,treeWithTUBranches_aux_col,Fin.val_cast]
  cases (o i.1.1).fan.s i.1.2 <;> rfl

private theorem treeWithTUBranches_aux_graphs {G : ∀ i, Polyhedra.Digraph (v i) ((o i).S.cols (o i).c)}
    (tree : SP E (fun i ↦ (o i).S.indexedEncode)) (center : SP E (fun i ↦ .idx (o i).c.val))
    (graph : SP E (fun i ↦ indexedGraph (G i).tail (G i).head)) :
    SP E (fun i ↦ treeWithTUBranches_aux_centerCode (o i).fan (.graphic (v i) (G i))) ∧
      SP E (fun i ↦ treeWithTUBranches_aux_centerCode (o i).fan (.cographic (v i) (G i))) := by
  have edges : SP E (fun i ↦ .vec ((o i).S.cols (o i).c) fun j ↦
      treeWithTUBranches_aux_endPair (treeWithTUBranches_aux_pins (G i)) ((G i).tail j) ((G i).head j)) := by
    refine graph.snd.fst.len.vec fun _ l j ↦ ?_
    exact ((graph.snd.fst.pull l).get (i := fun i ↦ i.2) j).both
      ((graph.snd.snd.pull l).get (i := fun i ↦ i.2) j)
  have left := treeWithTUBranches_aux_physical (o := o) tree center edges
  have port := treeWithTUBranches_aux_virtualCode (o := o) tree center edges
  have num := graph.fst.add (Run.one _)
  constructor
  · exact (Run.yes _).both ((Run.no _).both (num.both (left.both port)))
  refine (Run.yes _).both ((Run.yes _).both (num.both (left.both (Q := fun _ _ ↦ True) ?_)))
  refine port.len.vec fun _ l j ↦ ?_
  have data := (port.pull l).get (i := fun i ↦ i.2) j
  refine treeWithTUBranches_aux_triangleCode ?_ data
  intro i k
  exact (treeWithTUBranches_aux_pinsUsed (o i.1).fan (G i.1) ((o i.1).D.port i.2 k)).1

private theorem treeWithTUBranches_aux_centerProc {M : ∀ i, BagModel ((o i).S.cols (o i).c)}
    (tree : SP E (fun i ↦ (o i).S.indexedEncode)) (center : SP E (fun i ↦ .idx (o i).c.val))
    (model : SP E (fun i ↦ SignedSumTree.indexedModelCode (M i))) :
    SP E (fun i ↦ treeWithTUBranches_aux_centerCode (o i).fan (M i)) := by
  have tag := treeWithTUBranches_aux_tagCode model
  let C := fun i ↦ treeWithTUBranches_aux_node.tag (M i) = 0
  refine (tag.eq (Run.zero _)).branchOn ?_ ?_
  · intro D l
    have isG (i : Subtype C) : ∃ v G, M i.val = BagModel.graphic v G := by
      have h : treeWithTUBranches_aux_node.tag (M i.val) = 0 := i.property
      cases eq : M i.val <;> simp [eq,treeWithTUBranches_aux_node.tag] at h ⊢
    choose v G eq using isG
    have data : SP D (fun i ↦ .pair (.idx 0) (indexedGraph (G i).tail (G i).head)) :=
      (model.pull l).congr fun i ↦ by rw [eq]; rfl
    refine (treeWithTUBranches_aux_graphs (o := fun i : Subtype C ↦ o i.val)
      (tree.pull l) (center.pull l) data.snd).1.congr fun i ↦ ?_
    rw [eq]
  intro D l
  let B := fun i : {i // ¬ C i} ↦ treeWithTUBranches_aux_node.tag (M i.val) = 1
  refine ((tag.pull l).eq (Run.one _)).branchOn ?_ ?_
  · intro F t
    have isG (i : Subtype B) : ∃ v G, M i.val.val = BagModel.cographic v G := by
      have h : treeWithTUBranches_aux_node.tag (M i.val.val) = 1 := i.property
      cases eq : M i.val.val <;> simp [eq,treeWithTUBranches_aux_node.tag] at h ⊢
    choose v G eq using isG
    have data : SP F (fun i ↦ .pair (.idx 1) (indexedGraph (G i).tail (G i).head)) :=
      (model.pull (t.trans l)).congr fun i ↦ by rw [eq]; rfl
    refine (treeWithTUBranches_aux_graphs (o := fun i : Subtype B ↦ o i.val.val)
      (tree.pull (t.trans l)) (center.pull (t.trans l)) data.snd).2.congr fun i ↦ ?_
    rw [eq]
  intro F t
  let π := fun i : {i // ¬ B i} ↦ o i.val.val
  have mat := ((tree.snd.fst.pull (t.trans l)).get (i := fun i ↦ (π i).c)
    (center.pull (t.trans l))).snd.fst
  have ten : SP F (fun i ↦ .pair (.bit false) (.vec ((π i).S.rows (π i).c)
      fun r ↦ (π i).D.centerData fun e ↦ .rat ((π i).S.A (π i).c r (treeWithTUBranches_aux_col (π i).fan e)))) := by
    refine (Run.no _).both (mat.len.vec fun _ u r ↦ ?_)
    have row := (mat.pull u).get (i := fun i ↦ i.2) r
    have tr := tree.pull (u.trans (t.trans l))
    have c := center.pull (u.trans (t.trans l))
    exact (treeWithTUBranches_aux_physical (o := fun i : Steps (fun k ↦ (π k).S.rows (π k).c) ↦ π i.1) tr c row).both
      (treeWithTUBranches_aux_virtualCode (o := fun i : Steps (fun k ↦ (π k).S.rows (π k).c) ↦ π i.1) tr c row)
  refine ten.congr fun i ↦ ?_
  have h : treeWithTUBranches_aux_node.tag (M i.val.val) ≠ 0 := i.val.property
  have g : treeWithTUBranches_aux_node.tag (M i.val.val) ≠ 1 := i.property
  cases eq : M i.val.val <;> first | rfl | simp [eq,treeWithTUBranches_aux_node.tag] at h g

private theorem treeWithTUBranches_aux_nodeProgram :
    ∃ y : NodeT → Value, EvalT treeWithTUBranches_aux_node.src y ∧ ∀ i,
      (treeWithTUBranches_aux_tree i.S).NodeOutput (row₂ i.A) i.c (y i) := by
  have arg : BinT treeWithTUBranches_aux_node.src treeWithTUBranches_aux_node.src := Certificates.Act.arg _ rfl
  have center : BinT treeWithTUBranches_aux_node.src
      (fun i ↦ treeWithTUBranches_aux_centerCode i.fan (i.S.model i.c)) := by
    refine TrimodularIP.Margin.Binary.map arg.fst arg.snd fun _ h ↦ ?_
    exact treeWithTUBranches_aux_centerProc (o := id) h.fst h.snd
      (h.fst.snd.fst.get (i := treeWithTUBranches_aux_node.c) h.snd).snd.snd
  obtain ⟨m,B,tu,rows,branches⟩ := treeWithTUBranches_aux_branches
  exact ⟨_,(treeWithTUBranches_aux_eval.bin center).pair branches,fun i ↦
    treeWithTUBranches_aux_output i.fan i.hs (B i) (tu i) (rows i)⟩

private def treeWithTUBranches_aux_node.input (o : NodeT) := Value.pair (.idx o.n) (.integerMatrix o.A)

private def treeWithTUBranches_aux_node.request (o : NodeT) :=
  Value.pair o.input (.pair (treeWithTUBranches_aux_tree o.S).output (.idx o.c.val))

private def treeWithTUBranches_aux_node.bound (o : NodeT) := o.r + o.n + o.b + (start o.request).width

private theorem treeWithTUBranches_aux_requestSize :
    Time treeWithTUBranches_aux_node.bound (fun i ↦ size (start i.request)) := by
  let N := treeWithTUBranches_aux_node.bound
  have r : Time N treeWithTUBranches_aux_node.r := Small.base.mono fun i ↦ by unfold N treeWithTUBranches_aux_node.bound; omega
  have n : Time N treeWithTUBranches_aux_node.n := Small.base.mono fun i ↦ by unfold N treeWithTUBranches_aux_node.bound; omega
  have b : Time N treeWithTUBranches_aux_node.b := Small.base.mono fun i ↦ by unfold N treeWithTUBranches_aux_node.bound; omega
  have input : Time N (fun i ↦ i.input.words) := by
    have mat := ((r.mul ((n.add n).add (.const 1))).add r).add (.const 1)
    simp only [treeWithTUBranches_aux_node.input,Value.integerMatrix,Value.words,Value.integerVector,Value.rats_words,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    exact ((n.add (.const 1)).add mat).add (.const 1)
  have tree : Time N (fun i ↦ (treeWithTUBranches_aux_tree i.S).output.words) := by
    have adj := ((b.mul ((b.add b).add (.const 1))).add b).add (.const 1)
    have names : Time N (fun i ↦ ∑ e, (((treeWithTUBranches_aux_tree i.S).owner e).val + 1)) := by
      refine Small.sum (f := fun i e ↦ ((treeWithTUBranches_aux_tree i.S).owner e).val + 1) ?_ n
      exact (b.pull Sigma.fst).mono fun i ↦ ((treeWithTUBranches_aux_tree i.1.S).owner i.2).isLt
    simp only [ComparisonTree.output,Value.words,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul,mul_one]
    exact (adj.add ((names.add n).add (.const 1))).add (.const 1)
  have c : Time N (fun i ↦ i.c.val + 1) := b.mono fun i ↦ i.c.isLt
  have words : Time N (fun i ↦ (start i.request).words) :=
    ((Small.const _).add ((input.add ((tree.add c).add (.const 1))).add (.const 1))).add (.const 1)
  exact words.add (Small.base.mono fun _ ↦ Nat.le_add_left ..)

/-- Repeating the deterministic tree construction at a requested node
recovers the same bags and the same indexing of vertices. -/
private theorem treeWithTUBranches_aux_run (q : Program) (d e : ℕ) :
    ∃ (node : Program) (f g : ℕ), ∀ i : NodeT,
      StrongRun q d e (i.n+i.r) i.input (· = i.S.indexedEncode) →
      BitRun node f g (i.r+i.n+i.b) i.request ((treeWithTUBranches_aux_tree i.S).NodeOutput (row₂ i.A) i.c) := by
  let I := {i : NodeT // StrongRun q d e (i.n+i.r) i.input (· = i.S.indexedEncode)}
  let src := fun i : I ↦ start i.val.request
  have arg : BinT src src := Certificates.Act.arg _ rfl
  have input : BinT src (fun i ↦ start i.val.input) := arg.fst.pair arg.snd.fst
  have n := indexBound input.snd.fst
  have r := indexBound (TrimodularIP.Margin.Binary.map input.fst input.snd.snd fun _ h ↦ h.len)
  have replay : EvalT src (fun i ↦ i.val.S.indexedEncode) := by
    refine treeWithTUBranches_aux_eval.call (q := q) (d := d) (e := e) input (n.add r) fun i ↦ ?_
    obtain ⟨a,y,exec,hc,ht,hb,eq⟩ := i.property
    exact ⟨a,y,exec,hc,ht.trans (Nat.pow_le_pow_left (by omega) _),hb,eq⟩
  have prep : EvalT src (fun i ↦ i.val.src) :=
    (treeWithTUBranches_aux_eval.bin arg.fst).pair (replay.pair (.bin arg.snd.snd.snd))
  obtain ⟨y,program,ok⟩ := treeWithTUBranches_aux_nodeProgram
  have run := prep.seq (program.pull (fun i : I ↦ i.val))
  obtain ⟨node,t,exec,hc,ht,hb⟩ := run.scale (treeWithTUBranches_aux_requestSize.pull Subtype.val)
  obtain ⟨f,time⟩ := ht.bound
  obtain ⟨g,bits⟩ := hb.bound
  exact ⟨node,f,g,fun i h ↦ ⟨t ⟨i,h⟩,y i,exec ⟨i,h⟩,hc ⟨i,h⟩,
    time ⟨i,h⟩,bits ⟨i,h⟩,ok i⟩⟩

end NodeCode

/-- Lemma 10.5 (Tree with TU branches). Construct a tree of linear size and
edge order at most two, then for any requested node construct its TU branches
and either an R₁₀ center or a graphic center, possibly after duality. Both
algorithms run in polynomial bit time. -/
theorem treeWithTUBranches :
    ∃ (C : ℕ) (tree node : Program) (d e : ℕ), ∀ {r n : ℕ}
      (T : Matrix (Fin r) (Fin n) ℤ), 0 < n → TU T →
      let input := Value.pair (.idx n) (.integerMatrix T)
      BitRun tree d e (r + n) input fun out ↦
        ∃ (v : ℕ) (S : ComparisonTree n v), out = S.output ∧ v ≤ C * n ∧
          (∀ u w, S.graph.Adj u w → conn (row₂ T) (S.side u w) ≤ 2) ∧
          ∀ c : Fin v, BitRun node d e (r + n + v) (.pair input (.pair out (.idx c.val)))
            (S.NodeOutput (row₂ T) c) := by
  obtain ⟨q,d,e,build⟩ := signedSumTrees
  obtain ⟨tree,a,b,makeTree⟩ := treeWithTUBranches_aux_construct build
  suffices nodes : ∃ (node : Program) (f g : ℕ), ∀ {r n v k : ℕ}
      (T : Matrix (Fin r) (Fin n) ℤ) (S : SignedSumTree n v k), 0 < n → TU T → S.Valid T →
      let input := Value.pair (.idx n) (.integerMatrix T)
      let U := treeWithTUBranches_aux_tree S
      StrongRun q d e (n+r) input (· = S.indexedEncode) → ∀ c : Fin v,
        BitRun node f g (r+n+v) (.pair input (.pair U.output (.idx c.val)))
          (U.NodeOutput (row₂ T) c) by
    obtain ⟨node,f,g,run⟩ := nodes
    refine ⟨10,tree,node,max a f,max b g,?_⟩
    intro r n T pos tu input
    obtain ⟨t,out,exec,free,ht,hb,v,k,S,hS,code,rfl,sz,width⟩ := makeTree T pos tu
    refine ⟨t,_,exec,free,ht.trans ?_,hb.trans ?_,v,treeWithTUBranches_aux_tree S,
      rfl,sz,width,?_⟩
    · exact (Nat.pow_le_pow_left (by omega) a).trans
        (Nat.pow_le_pow_right (by omega) (le_max_left a f))
    · exact Nat.pow_le_pow_right (by omega) (le_max_left b g)
    intro c
    obtain ⟨t',z,hz,free',time,bits,ok⟩ := run T S pos tu hS code c
    exact ⟨t',z,hz,free',time.trans (Nat.pow_le_pow_right (by omega) (le_max_right a f)),
      bits.trans (Nat.pow_le_pow_right (by omega) (le_max_right b g)),ok⟩
  obtain ⟨node,f,g,run⟩ := treeWithTUBranches_aux_run q d e
  refine ⟨node,f,g,?_⟩
  intro r n v k T S _ _ hs input U code c
  exact run ⟨n,v,k,r,S,T,hs,c⟩ code

end Comparison
end GroupOptimization.DeltaModularIP
end

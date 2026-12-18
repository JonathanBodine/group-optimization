import GroupOptimization.GroupConstrainedIP.Lemmas.Location.Terminal
import GroupOptimization.GroupConstrainedIP.Lemmas.LiftCycle

/-!
# Charging blocked paths to distinct deleted vertices
-/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Location

open GainGraphs DirectedPaths Residual Finset
open scoped Classical

variable {V E : Type} {D : GainMultidigraph V E Unit} {r w l : ℕ}
variable {X Z : Finset V}

theorem initial (L : ArcLinkage D r) (i : Fin r) : (L.path i).start ∈ L.starts :=
  mem_image_of_mem _ (mem_univ i)

theorem terminal (L : ArcLinkage D r) (i : Fin r) : (L.path i).finish ∈ L.ends :=
  mem_image_of_mem _ (mem_univ i)

theorem injectStart (L : ArcLinkage D r) : Function.Injective (fun i ↦ (L.path i).start) := by
  intro i j he
  dsimp only at he
  by_contra h
  apply L.disjoint h (start_mem_verts _)
  rw [he]
  exact start_mem_verts _

theorem injectFinish (L : ArcLinkage D r) : Function.Injective (fun i ↦ (L.path i).finish) := by
  intro i j he
  dsimp only at he
  by_contra h
  apply L.disjoint h (finish_mem_verts _)
  rw [he]
  exact finish_mem_verts _

theorem touched (L : ArcLinkage D r) {U : Finset (Fin r)}
    (h : ∀ i ∈ U, ∃ v ∈ X, v ∈ (L.path i).toWalk.verts) : U.card ≤ X.card := by
  choose f hf hv using h
  let g := fun i : U ↦ f i.1 i.2
  have inj : Function.Injective g := by
    intro i j eq
    apply Subtype.ext
    by_contra ne
    apply L.disjoint ne (hv i.1 i.2)
    change g i ∈ _
    rw [eq]
    exact hv j.1 j.2
  have sub : univ.image g ⊆ X := by
    intro v h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact hf i.1 i.2
  simpa only [card_image_of_injective _ inj,card_univ,Fintype.card_coe] using card_le_card sub

theorem blocked (h : Closed D.digraph X Z) (p : ArcPath D) (hs : p.start ∈ Z) (ht : p.finish ∉ Z) :
    ∃ v ∈ X, v ∈ p.toWalk.verts := by
  by_contra! free
  apply ht
  exact h.2 _ hs _ ⟨(projectPath p).toDirWalk,rfl,
    by change p.toWalk.verts.getLast _ = _; simp [walk_verts_eq],fun v hv hvx ↦ free v hvx hv⟩

theorem chargeCluster [DecidableEq V] (C : Cluster D w) (h : Closed D.digraph X Z)
    (large : X.card < (C.I ∩ Z).card) :
    (C.O \ Z).card ≤ (X.filter fun v ↦ v ∈ C.part.nodes).card := by
  let Y := X.filter fun v ↦ v ∈ C.part.nodes
  by_contra! many
  have hy : Y.card ≤ X.card := card_filter_le ..
  obtain ⟨A,ha,ca⟩ := exists_subset_card_eq (show Y.card+1 ≤ (C.I ∩ Z).card by omega)
  obtain ⟨B,hb,cb⟩ := exists_subset_card_eq (show Y.card+1 ≤ (C.O \ Z).card from many)
  obtain ⟨L,hs,ht,hu⟩ := C.link A B (ha.trans inter_subset_left) (hb.trans sdiff_subset)
    (ca.trans cb.symm)
  have hit : ∀ i ∈ univ, ∃ v ∈ Y, v ∈ (L.path i).toWalk.verts := by
    intro i _
    have hi := (mem_inter.mp (ha (hs ▸ initial L i))).2
    have hj := (mem_sdiff.mp (hb (ht ▸ terminal L i))).2
    obtain ⟨v,hv,hv'⟩ := blocked h _ hi hj
    exact ⟨v,mem_filter.mpr ⟨hv,hu.1 ⟨i,hv'⟩⟩,hv'⟩
  have hh := touched L hit
  rw [card_univ,Fintype.card_fin] at hh
  omega

theorem vertexCases (p : ArcPath D) {v} (hv : v ∈ p.toWalk.verts) :
    v = p.start ∨ v = p.finish ∨ v ∈ p.toWalk.verts.tail.dropLast := by
  have frame : ∃ t, p.toWalk.verts = [p.start] ∨ p.toWalk.verts = p.start :: (t ++ [p.finish]) := by
    have hs : p.toWalk.verts = p.start :: p.arcs.map D.head := rfl
    cases e : p.arcs.map D.head with
    | nil => exact ⟨[],.inl (hs.trans (by rw [e]))⟩
    | cons a l =>
      have hv : p.toWalk.verts = p.start :: a :: l := hs.trans (by rw [e])
      have he : (a::l).getLast (by simp) = p.finish := by
        have hh : p.toWalk.verts.getLast (by rw [hv]; simp) = p.finish := by simp [walk_verts_eq]
        simpa only [hv,List.getLast_cons_cons] using hh
      exact ⟨(a::l).dropLast,.inr (by rw [hv,← he,List.dropLast_append_getLast])⟩
  obtain ⟨t,hs|hs⟩ := frame
  · exact .inl (List.mem_singleton.mp (hs ▸ hv))
  · simp only [hs,List.mem_cons,List.mem_append,List.tail_cons,
      List.dropLast_concat] at hv ⊢
    tauto

theorem different (hl : 2 ≤ l) (i : Fin l) : i ≠ finRotate l i := by
  have : NeZero l := i.neZero
  intro h
  have he := congrArg Fin.val h
  rw [finRotate_apply,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < l by omega)] at he
  by_cases lt : i.val + 1 < l
  · rw [Nat.mod_eq_of_lt lt] at he; omega
  · rw [show i.val+1 = l by omega,Nat.mod_self] at he; omega

end GroupOptimization.GroupConstrainedIP.Location

import GroupOptimization.Digraph.Menger
import GeneralDeltaIP.Paper3.WallBoundary
import GeneralDeltaChallenges.Paper3WallRural

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Flap

open Binary Relations WallGraph Torso Function
open scoped Classical

/-! ## Simultaneous disjoint paths from the boundary to the corners -/

open DirectedPaths Finset

variable {E V : Type} {a b : E → V} {H : Set E} {A Z S K : Set V}

theorem roadWalk (x : V) (l : List V) (hx : x ∈ Z)
    (steps : (x::l).IsChain (Adj Prod.fst Prod.snd (roads a b H A Z))) :
    {v | v ∈ x::l} ⊆ Z ∧ Tied Prod.fst Prod.snd (roads a b H A Z) {v | v ∈ x::l} := by
  induction l generalizing x with
  | nil =>
    have eq : {v | v ∈ [x]} = ({x} : Set V) := by ext; simp
    rw [eq]
    exact ⟨Set.singleton_subset_iff.mpr hx,by rintro _ _ _ rfl _ rfl; rfl⟩
  | cons y l ih =>
    obtain ⟨edge,rest⟩ := List.isChain_cons_cons.mp steps
    obtain ⟨sub,conn⟩ := ih y (onRoad edge).2.1 rest
    have eq : {v | v ∈ x::y::l} = insert x {v | v ∈ y::l} := by ext; simp
    rw [eq]
    exact ⟨Set.insert_subset hx sub,conn.adjoin
      (show y ∈ {v | v ∈ y::l} from List.mem_cons_self) edge.flip⟩

theorem linkage [Fintype V] (incl : Z ⊆ A) (small : Small a b H A Z)
    (four : Four Prod.fst Prod.snd (roads a b H A Z) Z K) (sub : S ⊆ Z) (num : S.ncard ≤ 3) :
    Flap.Linked a b H S K := by
  let G : Digraph V := ⟨Adj Prod.fst Prod.snd (roads a b H A Z)⟩
  rcases linkage_or_barrier G S.toFinset K.toFinset S.ncard with
    ⟨L,start,stop⟩ | ⟨P,C,start,stop,_,step,cut⟩
  · have size : S.toFinset.card = S.ncard := by
      rw [← Set.ncard_coe_finset,Set.coe_toFinset]
    have all := eq_of_subset_of_card_le start (size.le.trans L.card_starts.ge)
    have pick (i : S) : ∃ j, (L.paths j).start = i.val := by
      have h : i.val ∈ L.starts := by rw [all]; exact Set.mem_toFinset.mpr i.property
      obtain ⟨j,_,eq⟩ := mem_image.mp h
      exact ⟨j,eq⟩
    choose f first using pick
    have inj : Injective f := by
      intro i j eq
      exact Subtype.ext (by rw [← first,← first,eq])
    let R (i : S) := {v | v ∈ (L.paths (f i)).verts}
    have data (i : S) :
        R i ⊆ Z ∧ Tied Prod.fst Prod.snd (roads a b H A Z) (R i) := by
      have h : (L.paths (f i)).start ∈ Z := by rw [first]; exact sub i.property
      unfold R
      generalize L.paths (f i) = P at h ⊢
      rcases P with ⟨⟨_ | ⟨x,l⟩,ne,steps⟩,_⟩
      · exact (ne rfl).elim
      exact roadWalk x l h steps
    refine ⟨fun i ↦ expand a b H A Z (R i),?_,?_⟩
    · intro i j ne
      exact Torso.apart a b H A Z _ _ small (data i).1 (data j).1
        (Set.disjoint_left.mpr fun _ hi hj ↦ L.disjoint (inj.ne ne) hi hj)
    intro i
    have hit : i.val ∈ R i := by rw [← first i]; exact List.head_mem _
    exact ⟨(Torso.lift a b H A Z _ incl (data i).1 (data i).2).2.2,.inl hit,
      (L.paths (f i)).finish,.inl (List.getLast_mem _),
      Set.mem_toFinset.mp (stop (mem_image_of_mem _ (mem_univ _)))⟩
  exfalso
  let U := Z ∩ (P : Set V)
  by_cases live : U.Nonempty
  · have inU : U ⊆ Z \ K := fun _ h ↦
      ⟨h.1,fun hk ↦ disjoint_left.mp stop h.2 (Set.mem_toFinset.mpr hk)⟩
    have inc : fringe Prod.fst Prod.snd (roads a b H A Z) (Z \ U) U ⊆ (↑(C \ P) : Set V) := by
      rintro v ⟨⟨vz,hv⟩,u,hu,edge⟩
      exact mem_sdiff.mpr ⟨step u hu.2 v edge,fun vp ↦ hv ⟨vz,vp⟩⟩
    have big := (four U inU live).trans (Set.ncard_le_ncard inc)
    rw [Set.ncard_coe_finset] at big
    omega
  have inc : S ⊆ (↑(C \ P) : Set V) := fun x hx ↦ mem_sdiff.mpr
    ⟨start (Set.mem_toFinset.mpr hx),fun h ↦ live ⟨x,sub hx,h⟩⟩
  have bound := Set.ncard_le_ncard inc
  rw [Set.ncard_coe_finset] at bound
  omega

end GroupOptimization.GeneralDeltaIP.Paper.S3.Flap

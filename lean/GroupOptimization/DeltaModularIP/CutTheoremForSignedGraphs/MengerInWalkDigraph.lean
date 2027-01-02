import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.Definitions
import GroupOptimization.DeltaModularIP.DirectedGridTheorem

noncomputable section

namespace GroupOptimization.DeltaModularIP.Cut

open Matrix Module
open scoped Classical

variable {V E R G I J K : Type}

/-! ## Statements -/

open PortGraph
open DirectedPaths

/-- Lemma I.3 (Menger's theorem in the walk digraph). Either t paths are
disjoint on object nodes or fewer than t object nodes meet all such paths. -/
theorem mengerInWalkDigraph [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) (X X' : Set (Node E R)) (t : ℕ) :
    H.DisjointPaths X X' t ∨
      ∃ Z : Set (Node E R), Z.ncard < t ∧ ∀ π, H.Path X X' π → (Z ∩ nodes π).Nonempty := by
  classical
  refine or_iff_not_imp_left.mpr fun no ↦ ?_
  by_contra fail
  let W := Node E R ⊕ ((V × ℤˣ) × Fin t)
  let obj : Node E R → W := Sum.inl
  let project : W → WalkVertex V E R := Sum.map id Prod.fst
  let D : Digraph W := ⟨fun x y ↦ H.Arc (project x) (project y)⟩
  let S := X.toFinset.image obj
  let T := X'.toFinset.image obj
  have live (B : Finset W) (small : B.card < t) :
      ∃ s ∈ S, ∃ u ∈ T, WalkAvoiding D s u B := by
    let Z := Finset.univ.filter fun x ↦ obj x ∈ B
    have size : Z.card ≤ B.card :=
      Finset.card_le_card_of_injOn obj (fun x hx ↦ (Finset.mem_filter.mp hx).2)
        (fun _ _ _ _ he ↦ Sum.inl.inj he)
    obtain ⟨π, ⟨⟨ne, chain⟩, _, ⟨x,hx,start⟩, y,hy,last⟩, avoid⟩ :
        ∃ π, H.Path X X' π ∧ ¬ ((Z : Set _) ∩ nodes π).Nonempty := by
      by_contra! bad
      exact fail ⟨Z, by simpa using size.trans_lt small, bad⟩
    have copy (s : V × ℤˣ) : ∃ i : Fin t, (Sum.inr (s,i) : W) ∉ B := by
      by_contra! all
      have lower := Finset.card_le_card_of_injOn (s := Finset.univ) (t := B)
        (fun i : Fin t ↦ Sum.inr (s,i)) (fun i _ ↦ all i)
        (fun _ _ _ _ he ↦ (Prod.mk.inj (Sum.inr.inj he)).2)
      simp only [Finset.card_univ,Fintype.card_fin] at lower
      exact small.not_ge lower
    choose c hc using copy
    let lift : WalkVertex V E R → W := Sum.map id (fun s ↦ (s,c s))
    have inv (v) : project (lift v) = v := by cases v <;> rfl
    let w : DirWalk D := ⟨π.map lift, by simpa, by
      rw [List.isChain_map]
      exact chain.imp fun a b h ↦ show H.Arc (project (lift a)) (project (lift b)) by
        rwa [inv, inv]⟩
    refine ⟨obj x, Finset.mem_image.mpr ⟨x, Set.mem_toFinset.mpr hx, rfl⟩, obj y,
      Finset.mem_image.mpr ⟨y, Set.mem_toFinset.mpr hy, rfl⟩, w, ?_, ?_, ?_⟩
    · rw [List.head?_eq_some_head ne] at start
      simp only [DirWalk.start,w,List.head_map,Option.some.inj start]
      rfl
    · rw [List.getLast?_eq_getLast_of_ne_nil ne] at last
      simp only [DirWalk.finish,w,List.getLast_map,Option.some.inj last]
      rfl
    · intro v hv
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
      cases a with
      | inr s => exact hc s
      | inl z => exact fun hz ↦ avoid ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, ha⟩
  -- Lemma H.1 on the digraph with t copies of each signed state.
  obtain ⟨P,ps,pt⟩ := mengersTheorem D S T t live
  have takePath (i : Fin t) : ∃ π, H.Path X X' π ∧
      ∀ x ∈ nodes π, obj x ∈ (P.paths i).verts := by
    let p := P.paths i
    obtain ⟨x,hx,ex⟩ := Finset.mem_image.mp (ps (Finset.mem_image.mpr
      ⟨i, Finset.mem_univ _, rfl⟩) : p.start ∈ S)
    obtain ⟨y,hy,ey⟩ := Finset.mem_image.mp (pt (Finset.mem_image.mpr
      ⟨i, Finset.mem_univ _, rfl⟩) : p.finish ∈ T)
    let Γ : Digraph (WalkVertex V E R) := ⟨H.Arc⟩
    let B := Finset.univ.filter (fun v ↦ v ∉ p.verts.map project)
    let w : DirWalk Γ := ⟨p.verts.map project, by simpa using p.nonempty,
      (List.isChain_map _).mpr p.chain⟩
    have walk : WalkAvoiding Γ (.inl x) (.inl y) B := by
      refine ⟨w, ?_, ?_, fun v hv h ↦ (Finset.mem_filter.mp h).2 hv⟩
      · change obj x = p.verts.head p.nonempty at ex
        simp only [DirWalk.start,w,List.head_map,← ex]
        rfl
      · change obj y = p.verts.getLast p.nonempty at ey
        simp only [DirWalk.finish,w,List.getLast_map,← ey]
        rfl
    obtain ⟨q,hq,tq,aq⟩ := walkAvoiding_simple walk
    refine ⟨q.verts, ⟨⟨q.nonempty,q.chain⟩,q.nodup,
      ⟨x, Set.mem_toFinset.mp hx, (List.head?_eq_some_head q.nonempty).trans (congrArg some hq)⟩,
      y, Set.mem_toFinset.mp hy, (List.getLast?_eq_getLast_of_ne_nil q.nonempty).trans
        (congrArg some tq)⟩, ?_⟩
    intro a ha
    have mem : Sum.inl a ∈ p.verts.map project :=
      Classical.byContradiction fun h ↦ aq _ ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp mem
    cases b with
    | inl z => exact (show z = a from Sum.inl.inj eq) ▸ hb
    | inr s => contradiction
  choose π path sub using takePath
  exact no ⟨π, path, fun i j hij ↦ Set.disjoint_left.mpr fun a ha hb ↦
    P.disjoint hij (sub i a ha) (sub j a hb)⟩

end GroupOptimization.DeltaModularIP.Cut
end

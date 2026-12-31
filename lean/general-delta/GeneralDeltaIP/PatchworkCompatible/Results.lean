import GeneralDeltaChallenges.PatchworkCompatible
import GeneralDeltaIP.PatchworkRow.Results

/-! # Separation of the labels assigned to a row of squares -/

namespace GroupOptimization.GeneralDeltaIP.Patchwork

open TableRegion Subdivision Tracks Wall Perimeter PortCut

private theorem contained (r x y n k : ℕ) : square r x y n ⊆ hood r x y n k := by
  intro P hp
  simp only [square,hood,Set.mem_ofPred_eq] at hp ⊢
  omega

theorem smaller : Smaller := by
  rintro F H r k a b s D T q B o x y n
    ⟨faith,even,parts,away,_,_,win,dis,patch⟩ pos fits sub
  have inside := (contained _ _ _ _ _).trans sub
  refine ⟨faith,even,parts,away,pos,fits,inside.trans win,dis.mono_left inside,?_⟩
  rintro h ⟨P,hp,hit⟩
  exact patch h ⟨P,inside hp,hit⟩

theorem compatible : Compatible := by
  rintro F H I r k a b s D T q B o x y n ⟨_,_,_,away,_,_,win,_,patch⟩ row
  let N := fun i ↦ owner D ⁻¹' hood r (x i) y n k
  let M := fun i ↦ touched D T q (square r (x i) y n)
  let L := fun i ↦ pathsAt D (square r (x i) y n)
  have apart : Pairwise (fun i j ↦ Disjoint (N i) (N j)) := by
    intro i j ne
    refine Set.disjoint_left.mpr fun v hi hj ↦ ne (row.2 i j (owner D v) hi (owner D v) hj ?_)
    unfold far within close
    omega
  have witness (i : I) (h : H) (hit : h ∈ M i) :
      ∃ v ∈ N i, v ≠ Sum.inl o ∧ meets T q h v ∧ owner D v ∈ square r (x i) y n := by
    obtain ⟨_,hp,v,rfl,contact⟩ := hit
    have hv := contained _ _ _ _ k hp
    refine ⟨v,hv,?_,contact,hp⟩
    rintro rfl
    exact away.2.2 (win ((row.1 i).2 hv))
  have related (i : I) (h : H) (v w : Mark D) (hv : v ∈ N i)
      (nv : v ≠ .inl o) (nw : w ≠ .inl o) (cv : meets T q h v) (cw : meets T q h w) :
      far k (owner D v) (owner D w) :=
    patch h ⟨_,(row.1 i).2 hv,v,rfl,cv⟩ _ _ ⟨v,nv,rfl,cv⟩ ⟨w,nw,rfl,cw⟩
  have home : Home T q (.inl o) N M := by
    constructor
    · intro i h hit w nw cw
      obtain ⟨v,hv,nv,cv,hp⟩ := witness i h hit
      have near := related i h v w hv nv nw cv cw
      change owner D w ∈ hood r (x i) y n k
      simp only [square,hood,Set.mem_ofPred_eq,far,within,close] at hp near ⊢
      omega
    intro i j h v w hv hw nv nw cv cw
    have near := related i h v w hv nv nw cv cw
    apply row.2 i j (owner D v) hv (owner D w) hw
    unfold far within close at near ⊢
    omega
  have groups : Pairwise (fun i j ↦ Disjoint (M i) (M j)) := by
    intro i j ne
    refine Set.disjoint_left.mpr fun h hi hj ↦ ?_
    obtain ⟨v,hv,nv,cv,_⟩ := witness i h hi
    exact Set.disjoint_left.mp (apart ne) hv (home.1 j h hj v nv cv)
  have edges : Edges (source (lo r) D) (target (hi r) D) N L := by
    refine ⟨fun i e he ↦ (pathEnds r k (x i) y n D e).2.2 he,?_⟩
    intro i j e ha hz
    obtain ⟨eq,near,_⟩ := pathEnds r k (x i) y n D e
    apply row.2 i j (owner D (source (lo r) D e)) ha (owner D (target (hi r) D e)) hz
    rw [eq]
    unfold far within close at near ⊢
    omega
  refine ⟨apart,groups,home,edges,?_⟩
  intro i j ne
  apply Set.disjoint_left.mpr
  rintro (f | e) hi hj
  · simp only [labels,Set.mem_union,Set.mem_image,Set.mem_preimage,Sum.inl.injEq,
      reduceCtorEq,and_false,exists_false,or_false,exists_eq_right] at hi hj
    exact Set.disjoint_left.mp (groups ne) hi hj
  simp only [labels,Set.mem_union,Set.mem_image,Sum.inr.injEq,
    reduceCtorEq,and_false,exists_false,false_or,exists_eq_right] at hi hj
  exact Set.disjoint_left.mp (apart ne) (edges.1 i e hi).1 (edges.1 j e hj).1

end GroupOptimization.GeneralDeltaIP.Patchwork

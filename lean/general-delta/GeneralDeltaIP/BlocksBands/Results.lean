import GeneralDeltaChallenges.BlocksBands
import GeneralDeltaIP.RectangleSides.Results

/-! # Connected perimeters and their nested interiors -/

namespace GroupOptimization.GeneralDeltaIP.Blocks

open WallGraph Rooms Rectangle

private theorem frame_union {E V : Type} {a b : E → V} {H : Set E} {Q : Fin 4 → Set V}
    (frame : Sectors.Frame a b H Q) : (⋃ i, Q i).Nonempty ∧ Tied a b H (⋃ i, Q i) := by
  obtain ⟨z,hz,_⟩ := frame.link 0
  refine ⟨⟨z,Set.mem_iUnion.mpr ⟨0,hz⟩⟩,?_⟩
  intro w eq
  have same (i) : ∀ x ∈ Q i, w z = w x := by
    induction i using Fin.induction with
    | zero =>
      exact frame.tied 0 w (fun x hx y hy ↦ eq x (Set.mem_iUnion.mpr ⟨0,hx⟩)
        y (Set.mem_iUnion.mpr ⟨0,hy⟩)) z hz
    | succ i ih =>
      have link := frame.link i.castSucc
      rw [show finRotate 4 i.castSucc = i.succ by simp] at link
      obtain ⟨p,hp,q,hq,edge⟩ := link
      intro x hx
      calc
        w z = w p := ih p hp
        _ = w q := eq p (Set.mem_iUnion.mpr ⟨_,hp⟩) q (Set.mem_iUnion.mpr ⟨_,hq⟩) edge
        _ = w x := frame.tied i.succ w (fun u hu v hv ↦
          eq u (Set.mem_iUnion.mpr ⟨_,hu⟩) v (Set.mem_iUnion.mpr ⟨_,hv⟩)) q hq x hx
  intro x hx y hy
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
  exact (same i x hi).symm.trans (same j y hj)

theorem bands : Bands := by
  intro E V G o L P r w ground k l room i pos il
  have fit : Fits r (k+i) (k+i) (r-i) (r-i) := by
    unfold Fits
    omega
  obtain ⟨frame,eq⟩ := sides_ok ground.layout fit
  have tied := frame_union frame
  rw [eq] at tied
  have within (j) : guard P r k j ⊆ area P r := by
    rintro z ⟨⟨x,y,_,xu,_,yv,hit⟩,_⟩
    exact ⟨x,y,by omega,by omega,by omega,by omega,hit⟩
  refine ⟨fit,within i,tied.1,tied.2,?_,?_,?_⟩
  · rintro z ((hz|⟨x,y,x0,xr,y0,yk,hit⟩)|⟨j,_,ji,hj⟩)
    · exact Or.inl hz
    · refine Or.inr ⟨⟨x,y,x0,xr,y0,by omega,hit⟩,?_⟩
      rintro ⟨s,t,_,sr,kt,tr,hit'⟩
      have := ground.layout.apart x y s t xr (by omega) (by omega) (by omega) z hit hit'
      omega
    refine Or.inr ⟨within j hj,?_⟩
    rintro ⟨x,y,kx,xr,ky,yr,hit⟩
    exact hj.2 ⟨x,y,by omega,by omega,by omega,by omega,hit⟩
  · rintro z ⟨x,y,kx,xr,ky,yr,hit⟩
    exact ⟨x,y,by omega,by omega,by omega,by omega,hit⟩
  rintro j ij jl z ⟨⟨x,y,kx,xr,ky,yr,hit⟩,_⟩
  exact ⟨x,y,by omega,by omega,by omega,by omega,hit⟩

end GroupOptimization.GeneralDeltaIP.Blocks

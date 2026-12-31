import GeneralDeltaIP.CliqueGrow.Piece
import GeneralDeltaIP.CliqueTogether.Results

/-! # Growing an elementary word in a connected binary space -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Function

/-- A lift needing both bits on the support supplies a second nonzero reading
on the same piece. Apply simultaneous nonvanishing before lifting back. -/
theorem growWord : GrowWord := by
  intro E _ A S comp X w hw g gw hit
  let Y := X.map (eraseWord w)
  obtain ⟨f,hf⟩ := Grow.descend hw gw
  obtain ⟨u,hu,nu⟩ := hit
  have active : ∃ x ∈ Y, f x ≠ 0 :=
    ⟨eraseWord w u,⟨u,hu,rfl⟩,by rwa [hf u hu]⟩
  obtain ⟨R,part,x,hx,nx⟩ := Grow.piece active
  obtain ⟨y,hy,out⟩ := Grow.missing comp hw part.2.1 hx (fun eq ↦ nx (by rw [eq,map_zero]))
  obtain ⟨z,hz,rfl⟩ := (Pair.mem_onSet.mp hy).1
  obtain ⟨⟨i,hi,zi⟩,⟨j,hj,zj⟩⟩ := Grow.mixed hw.1 hz out
  let ev : E → Bits E →ₗ[ZMod 2] ZMod 2 := fun i ↦ LinearMap.proj i
  let d := ev i - ev j
  have dw : d w = 0 := sub_eq_zero.mpr ((Grow.one hi).trans (Grow.one hj).symm)
  obtain ⟨q,hq⟩ := Grow.descend hw dw
  have qz : q (eraseWord w z) ≠ 0 := by
    rw [hq z hz]
    change z i - z j ≠ 0
    simp [zi,zj]
  obtain ⟨v,hv,fv,qv⟩ := together Y R part f q ⟨x,hx,nx⟩ ⟨_,hy,qz⟩
  have elem : Pair.Elementary Y v := Pair.elementary_of_onSet (S := R) hv
  obtain ⟨t,ht,rfl⟩ := elem.1
  rw [hf t ht] at fv
  rw [hq t ht] at qv
  change t i - t j ≠ 0 at qv
  refine ⟨t,⟨ht,elem,?_⟩,fv⟩
  have bits : (t i = 1 ∧ t j = 0) ∨ (t j = 1 ∧ t i = 0) :=
    (by decide : ∀ a b : ZMod 2, a - b ≠ 0 → (a = 1 ∧ b = 0) ∨ (b = 1 ∧ a = 0)) _ _ qv
  rcases bits with ⟨a,b⟩ | ⟨a,b⟩
  · exact ⟨⟨i,hi,a⟩,⟨j,hj,b⟩⟩
  · exact ⟨⟨j,hj,a⟩,⟨i,hi,b⟩⟩

end GroupOptimization.GeneralDeltaIP.Clique

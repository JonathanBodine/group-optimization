import GeneralDeltaChallenges.Rooms

/-! # Connectivity and grid models in rectangles of a layout -/

namespace GroupOptimization.GeneralDeltaIP.Rooms

theorem rectangular : Rect := by
  intro E V n a b H P layout x y u v xu un yv vn
  obtain ⟨o,ho⟩ := layout.live x y (xu.trans un) (yv.trans vn)
  refine ⟨⟨o,x,y,le_rfl,xu,le_rfl,yv,ho⟩,?_⟩
  intro w flat
  have sub (i j) (xi : x ≤ i) (iu : i ≤ u) (yj : y ≤ j) (jv : j ≤ v) :
      P i j ⊆ rect P x y u v := fun _ h ↦ ⟨i,j,xi,iu,yj,jv,h⟩
  have same (i j) (xi : x ≤ i) (iu : i ≤ u) (yj : y ≤ j) (jv : j ≤ v) :
      ∀ s ∈ P i j, ∀ t ∈ P i j, w s = w t := by
    apply layout.tied i j (iu.trans un) (jv.trans vn) w
    exact fun s hs t ht ↦ flat s (sub i j xi iu yj jv hs) t (sub i j xi iu yj jv ht)
  have bottom (i) (xi : x ≤ i) (iu : i ≤ u) : ∀ s ∈ P i y, w o = w s := by
    induction i, xi using Nat.le_induction with
    | base => exact same x y le_rfl xu le_rfl yv o ho
    | succ i xi ih =>
      obtain ⟨s,hs,t,ht,edge⟩ := layout.across i y (by omega) (yv.trans vn)
      have eq := flat s (sub i y xi (by omega) le_rfl yv hs)
        t (sub (i+1) y (by omega) iu le_rfl yv ht) edge
      exact fun z hz ↦ (ih (by omega) s hs).trans
        (eq.trans (same (i+1) y (by omega) iu le_rfl yv t ht z hz))
  have all (i j) (xi : x ≤ i) (iu : i ≤ u) (yj : y ≤ j) (jv : j ≤ v) :
      ∀ s ∈ P i j, w o = w s := by
    induction j, yj using Nat.le_induction with
    | base => exact bottom i xi iu
    | succ j yj ih =>
      obtain ⟨s,hs,t,ht,edge⟩ := layout.along i j (iu.trans un) (by omega)
      have eq := flat s (sub i j xi iu yj (by omega) hs)
        t (sub i (j+1) xi iu (by omega) jv ht) edge
      exact fun z hz ↦ (ih (by omega) s hs).trans
        (eq.trans (same i (j+1) xi iu (by omega) jv t ht z hz))
  rintro s ⟨i,j,xi,iu,yj,jv,hs⟩ t ⟨r,k,xr,ru,yk,kv,ht⟩
  exact (all i j xi iu yj jv s hs).symm.trans (all r k xr ru yk kv t ht)

theorem square : Square := by
  intro E V n a b H P layout x y k xk yk
  let T (i : Grid.Vertex k) := P (x + i.1.val) (y + i.2.val)
  have left (i : Grid.Vertex k) : x + i.1.val ≤ n := by omega
  have right (i : Grid.Vertex k) : y + i.2.val ≤ n := by omega
  refine ⟨T,⟨fun i ↦ layout.live _ _ (left i) (right i),?_,
    fun i ↦ layout.tied _ _ (left i) (right i),?_⟩,?_⟩
  · intro i j v hi hj
    obtain ⟨h,g⟩ := layout.apart _ _ _ _ (left i) (right i) (left j) (right j) v hi hj
    exact Prod.ext (Fin.ext (Nat.add_left_cancel h)) (Fin.ext (Nat.add_left_cancel g))
  · rintro (⟨i,j⟩ | ⟨i,j⟩)
    · exact layout.across (x + i.val) (y + j.val) (by omega) (by omega)
    exact layout.along (x + i.val) (y + j.val) (by omega) (by omega)
  intro i v hv
  exact ⟨x + i.1.val,y + i.2.val,by omega,by omega,by omega,by omega,hv⟩

end GroupOptimization.GeneralDeltaIP.Rooms

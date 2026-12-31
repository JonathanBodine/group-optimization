import GeneralDeltaChallenges.WallGraphCloth
import GeneralDeltaIP.TrackWall.Results

/-! # Connectivity of interior wall rectangles at least two columns wide -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Tracks Wall

theorem atSite (h x y : ℕ) (left : 2 ≤ x) (right : x < 2*h) (low : 2 ≤ y) (high : y < h) :
    ∃ v : Site h, col v = x ∧ row v = y := by
  apply (wallPoints h).2.1
  unfold Point
  omega

theorem rectConnected : Rect := by
  intro h l u y z left width right low height high w step
  let S := rect h l u y z
  have horizontal (v t : Site h) (hv : v ∈ S) (ht : t ∈ S) (eq : row v = row t) :
      w v = w t := by
    apply wallLine h v t S w eq _ step
    intro p hp below above
    simp only [S,rect,Perimeter.box,Set.mem_ofPred_eq] at hv ht ⊢
    omega
  have site (i j : ℕ) (li : l ≤ i) (iu : i ≤ u) (yj : y ≤ j) (jz : j ≤ z) :
      ∃ v ∈ S, col v = i ∧ row v = j := by
    obtain ⟨v,c,r⟩ := atSite h i j (left.trans li) (iu.trans_lt right)
      (low.trans yj) (jz.trans_lt high)
    exact ⟨v,⟨by omega,by omega,by omega,by omega⟩,c,r⟩
  obtain ⟨o,ho,_,base⟩ := site l y le_rfl width.le le_rfl height
  have reach (j : ℕ) (yj : y ≤ j) (jz : j ≤ z) :
      ∀ v ∈ S, row v = j → w o = w v := by
    induction j, yj using Nat.le_induction with
    | base =>
      intro v hv r
      exact horizontal o v ho hv (base.trans r.symm)
    | succ j yj ih =>
      intro v hv r
      have parity : ∃ i, l ≤ i ∧ i ≤ u ∧ (i+j)%2 = 1 := by
        by_cases odd : (l+j)%2 = 1
        · exact ⟨l,le_rfl,width.le,odd⟩
        exact ⟨l+1,by omega,width,by omega⟩
      obtain ⟨i,li,iu,odd⟩ := parity
      obtain ⟨p,hp,cp,rp⟩ := site i j li iu yj (by omega)
      obtain ⟨q,hq,cq,rq⟩ := site i (j+1) li iu (by omega) jz
      obtain ⟨e,a,b⟩ := (wallSteps h p q).mpr (.inr ⟨cp.trans cq.symm,by omega,by omega⟩)
      have vertical := step e (a.symm ▸ hp) (b.symm ▸ hq)
      rw [a,b] at vertical
      exact (ih (by omega) p hp rp).trans (vertical.trans (horizontal q v hq hv (rq.trans r.symm)))
  intro v hv t ht
  exact (reach _ hv.2.2.1 hv.2.2.2 v hv rfl).symm.trans (reach _ ht.2.2.1 ht.2.2.2 t ht rfl)

end GroupOptimization.GeneralDeltaIP.WallGraph

import GeneralDeltaChallenges.PacketFamily
import GeneralDeltaIP.PacketTransfer.Results
import GeneralDeltaIP.PacketTrim.Results

/-! # Propagating the order of a family through its intermediate tracks -/

namespace GroupOptimization.GeneralDeltaIP.Packet

open Track Border

private theorem carry {R C S T K : Type} {n k t m : ℕ} {A : Chart R C S T}
    {L : Plan A K n} {p : Fin (m+2) → K} {X : Fin t → Fin k → Fin (m+1) → C}
    {b : Bool} (comp : compatible L) (fam : ∀ u, Family L p (X u) b) (i : Fin m)
    (prev : ∃ f, directs f ∧ sorted
      (measure L (p i.castSucc.castSucc) f (column X i.castSucc)) i.castSucc.val) :
    ∃ g, directs g ∧ delivered
      (measure L (p i.succ.castSucc) g (column X i.castSucc))
      (measure L (p i.succ.castSucc) g (column X i.succ)) i.val := by
  obtain ⟨f,dir,order⟩ := prev
  exact transfer L _ _ f _ _ _ comp dir order
    (fun u j ↦ (fam u).visit i.castSucc j) (fun u ↦ (fam u).spans i)

theorem position : Position := by
  intro R C S T K n k t m A L p X b comp fam sep inc i
  induction i using Fin.induction with
  | zero =>
    let f (v : Fin (n+1)) := (v.val : ℤ)
    have mono : StrictMono f := fun _ _ lt ↦ Int.ofNat_lt.mpr lt
    refine ⟨f,.inl mono,?_,?_⟩
    · exact fun u i j _ _ lt ↦ mono (inc u lt)
    intro u v uv i j _ _
    exact mono ((le_max_left _ _).trans_lt ((sep u v uv i j).trans_le (min_le_left _ _)))
  | succ i ih =>
    obtain ⟨g,dir,arrival⟩ := carry comp fam i ih
    exact ⟨g,dir,depart _ _ _ arrival⟩

theorem inner : Inner := by
  intro R C S T K n k t m A L p X b comp fam sep inc i j l hj hl lt
  obtain ⟨g,dir,arrival⟩ := carry comp fam i (position L p X b comp fam sep inc i.castSucc)
  exact readBrackets L (p i.succ.castSucc) g (column X i.castSucc) (column X i.succ) i.val
    dir arrival (fun u r ↦ ⟨((fam u).visit i.castSucc r).2,((fam u).visit i.succ r).1⟩)
    j l b hj hl lt

end GroupOptimization.GeneralDeltaIP.Packet

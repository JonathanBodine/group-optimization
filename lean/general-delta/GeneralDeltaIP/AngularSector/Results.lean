import GeneralDeltaChallenges.AngularSector
import GeneralDeltaIP.AngularSend.Results
import GeneralDeltaIP.WallGraphTravel.Results

/-! # The sector opened by two neighboring tracks -/

namespace GroupOptimization.GeneralDeltaIP.Angular

open Relations WallGraph Traversal Journey PairRepair
open scoped Classical

variable {E V F : Type} {m n : ℕ} {a b : E → V} {p : Fin (m+1) → V}
    {y : Fin (n+1) → V} {c d : E → F} {q : Fin (m+1) → F} {r : Fin (n+1) → F}

private theorem connected {Y : Set V} (Q : Family a b p Y) (i : Fin (m+1)) :
    Tied a b Set.univ (tracks Q i) := by
  have full : Set.Icc 0 (Fin.last (Q.line i).n) = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ ⟨Fin.zero_le _,Fin.le_last _⟩
  have path := traceWalk a b Set.univ _ _ (Q.line i).walk 0 _ (Fin.zero_le (Fin.last _))
  rw [full,Set.image_univ] at path
  exact path

private theorem on_track [Fintype E] (Q : Family a b p (Set.range y)) (i : Fin (m+1)) :
    ∃ j z, Sends a b z (p i) (y j) ∧ Inside a b z (tracks Q i) := by
  obtain ⟨j,eq⟩ := Q.finish i
  exact ⟨j,send a b _ (connected Q i) _ ⟨0,Q.start i⟩ _ ⟨_,eq.symm⟩⟩

private theorem unlit [Fintype E] [Fintype V] [Fintype F]
    (atlas : Atlas a b p y c d q r) (Q : Family a b p (Set.range y))
    (i : Fin (m+1)) (f : Bits F) (rim : f ∘ q = Pi.single i 1)
    (change : ∀ e, f (c e) ≠ f (d e) →
      e ∈ internal a b (tracks Q i) ∨ e ∈ internal a b (tracks Q (after m i)))
    (j : Fin (m+1)) (apart : off i j) :
    ∀ x ∈ tracks Q j, uniform a b c d x f 0 := by
  have localFan (x : V) (hx : x ∈ tracks Q j) :
      ∃ z, uniform a b c d x f z ∧ ∀ k, p k = x → f (q k) = z := by
    apply atlas.fan
    intro e hit
    have avoid (k) (ne : k ≠ j) (he : e ∈ internal a b (tracks Q k)) : False := by
      apply Set.disjoint_right.mp (Q.dis ne) hx
      rcases hit with rfl | rfl
      · exact he.1
      · exact he.2
    exact by_contra fun ne ↦ (change e ne).elim (avoid _ apart.1) (avoid _ apart.2)
  have start : p j ∈ tracks Q j := ⟨0,Q.start j⟩
  have dark : uniform a b c d (p j) f 0 := by
    obtain ⟨z,hz,eq⟩ := localFan _ start
    have zero : z = 0 :=
      (eq j rfl).symm.trans ((congrFun rim j).trans (Pi.single_eq_of_ne apart.1.symm _))
    exact zero ▸ hz
  apply (connected Q j).closed {x | uniform a b c d x f 0} start dark
  rintro x _ (hx : uniform a b c d x f 0) w hw ⟨e,_,edge⟩
  obtain ⟨z,hz,_⟩ := localFan w hw
  have hit : incident a b x e ∧ incident a b w e := by
    rcases edge with ⟨l,r⟩ | ⟨l,r⟩
    · exact ⟨.inl l,.inr r⟩
    · exact ⟨.inr r,.inl l⟩
  have zero := (hz e hit.2).1.symm.trans (hx e hit.1).1
  exact zero ▸ hz

theorem sectorsOf (openFace : OpenFace) : Sectors := by
  intro E V F _ _ _ m n a b p y c d q r atlas Q i
  obtain ⟨j,z,sendZ,insideZ⟩ := on_track Q i
  obtain ⟨k,w,sendW,insideW⟩ := on_track Q (after m i)
  obtain ⟨f,rim,eq⟩ := openFace atlas i j k z w sendZ sendW
  have change (e) (ne : f (c e) ≠ f (d e)) :
      e ∈ internal a b (tracks Q i) ∨ e ∈ internal a b (tracks Q (after m i)) := by
    by_cases h : z e = 0
    · right
      apply insideW
      intro zero
      have val : f (c e) + f (d e) = z e + w e := congrFun eq e
      rw [h,zero,add_zero] at val
      exact ne ((by decide : ∀ x y : ZMod 2, x + y = 0 → x = y) _ _ val)
    · exact .inl (insideZ e h)
  exact ⟨f,rim,change,unlit atlas Q i f rim change⟩

end GroupOptimization.GeneralDeltaIP.Angular

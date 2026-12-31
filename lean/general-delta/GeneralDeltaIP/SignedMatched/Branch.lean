import GeneralDeltaChallenges.SignedCollapse
import GeneralDeltaIP.SignedColor.Results
import GeneralDeltaIP.SignedEars.Basic

/-! # Splitting an odd path into two branches joined by an odd edge -/

namespace GroupOptimization.GeneralDeltaIP.Signed

variable {V : Type} {G : Net V} {x y : V} {S T : Set V} {b : ZMod 2}

theorem Path.connected (h : Path G x y b S) : Connected G S := by
  have fromX (v : V) (hv : v ∈ S) : Joined G S x v := by
    obtain ⟨_,_,_,_,p,_,rfl,_,_⟩ := h.split hv
    exact ⟨_,_,Set.subset_union_left,p⟩
  exact fun u hu v hv ↦ (fromX u hu).symm.trans (fromX v hv)

namespace Matching

theorem clean_shift (G : Net V) (p : V → ZMod 2) :
    ((G.fixed p).shift p).Sub (G.shift p).clean := by
  intro x y c h
  have eq : p x + c + p y = p x + p y := h.2
  exact ⟨h.1,add_left_cancel ((add_right_cancel eq).trans (add_zero _).symm)⟩

private theorem first_step {w : Cost V} {d : ℕ}
    (h : Trip G w x y b S d) (odd : b = 1) :
    ∃ u R a c, G.adj x u a ∧ x ∉ R ∧ Path G u y c R ∧ S = insert x R ∧ a+c = 1 := by
  cases h with
  | nil => exact (zero_ne_one odd).elim
  | step adj away tail => exact ⟨_,_,_,_,adj,away,tail.path,rfl,odd⟩

/-- Only the endpoints have to retain their original colors. Even if the
path contains other terminals, no other branch uses any of them. -/
theorem branches (odd : Odd G T S) :
    ∃ (p : V → ZMod 2) (B : Bool → Set V),
      (∀ i, B i ⊆ S) ∧ Disjoint (B false) (B true) ∧
      (∀ i, ∃ v ∈ B i, v ∈ T ∧ p v = 0) ∧
      ∀ q, Set.EqOn q p S → (∀ i, Connected (G.shift q).clean (B i)) ∧
        Joins (G.shift q) (B false) (B true) 1 := by
  classical
  obtain ⟨x,hx,y,hy,h⟩ := odd
  obtain ⟨u,R,a,c,edge,away,tail,rfl,sum⟩ := first_step h rfl
  let r (v : V) : ZMod 2 := if v = u then c else 0
  have rx : r x = 0 := ite_eq_right (G.ne edge)
  have ru : r u = c := ite_eq_left rfl
  have ry : r y = 0 := by
    by_cases eq : y = u
    · rw [eq,ru]
      exact (tail.same eq.symm).1
    exact ite_eq_right eq
  obtain ⟨p,keep,pu,py,path⟩ := colorPath G r {x} _ _ _ _ tail
    (by rintro v ⟨hv,rfl⟩; exact (away hv).elim) (by rw [ru,ry,add_zero])
  have px : p x = 0 := (keep (Set.mem_singleton x)).trans rx
  refine ⟨p,(fun i ↦ if i then R else {x}),?_,Set.disjoint_singleton_left.mpr away,?_,?_⟩
  · rintro (_|_)
    · exact Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
    exact Set.subset_insert _ _
  · rintro (_|_)
    · exact ⟨x,rfl,hx,px⟩
    exact ⟨y,tail.right,hy,py.trans ry⟩
  intro q eq
  have same : Set.EqOn q p R := fun _ hv ↦ eq (.inr hv)
  constructor
  · rintro (_|_)
    · exact (Path.nil x).connected
    have revised : Path (G.fixed q) u y c R :=
      path.transfer fun v hv z hz _ e ↦ ⟨e.1,by rw [same hv,same hz,e.2]⟩
    exact ((revised.shift q).sub (clean_shift G q)).connected
  · refine ⟨x,rfl,u,tail.left,?_⟩
    change G.adj x u (q x + 1 + q u)
    rw [eq (Set.mem_insert _ _),px,zero_add,same tail.left,pu,ru,← sum,
      add_assoc,CharTwo.add_self_eq_zero,add_zero]
    exact edge

end Matching

end GroupOptimization.GeneralDeltaIP.Signed

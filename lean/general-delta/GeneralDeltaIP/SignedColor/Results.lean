import GeneralDeltaChallenges.SignedColor
import GeneralDeltaIP.SignedPaths.Results

/-! # Switching signed paths and coloring their internal vertices -/

namespace GroupOptimization.GeneralDeltaIP.Signed

variable {V : Type} {G H : Net V} {x y : V} {b : ZMod 2} {S : Set V}
  {p : V → ZMod 2} {w : Cost V} {d : ℕ}

theorem Trip.transfer (h : Trip G w x y b S d)
    (edges : ∀ u ∈ S, ∀ v ∈ S, ∀ c, G.adj u v c → H.adj u v c) :
    Trip H w x y b S d := by
  induction h with
  | nil => exact .nil _
  | step adj away tail ih =>
    exact .step (edges _ (Set.mem_insert _ _) _ (Set.mem_insert_of_mem _ tail.left) _ adj)
      away (ih fun u hu v hv ↦ edges u (Set.mem_insert_of_mem _ hu) v (Set.mem_insert_of_mem _ hv))

theorem Path.transfer (h : Path G x y b S)
    (edges : ∀ u ∈ S, ∀ v ∈ S, ∀ c, G.adj u v c → H.adj u v c) :
    Path H x y b S := Trip.transfer h edges

theorem Path.sub (h : Path G x y b S) (sub : G.Sub H) : Path H x y b S :=
  h.transfer (fun _ _ _ _ _ e ↦ sub e)

theorem Trip.fixed (h : Trip (G.fixed p) w x y b S d) : b = p x + p y := by
  induction h with
  | nil => exact (CharTwo.add_self_eq_zero _).symm
  | step adj _ _ ih =>
    rw [adj.2,ih,add_assoc,← add_assoc (p _) (p _) (p _),CharTwo.add_self_eq_zero,zero_add]

theorem Path.fixed (h : Path (G.fixed p) x y b S) : b = p x + p y :=
  Trip.fixed h

theorem Trip.shift (h : Trip G w x y b S d) (p : V → ZMod 2) :
    Trip (G.shift p) w x y (p x + b + p y) S d := by
  induction h with
  | nil => rw [add_zero,CharTwo.add_self_eq_zero]; exact .nil _
  | @step x u y a b S d adj away _ ih =>
    have edge : (G.shift p).adj x u (p x + a + p u) := by
      change G.adj x u (p x + (p x + a + p u) + p u)
      rwa [← add_assoc,← add_assoc,CharTwo.add_self_eq_zero,zero_add,
        add_assoc,CharTwo.add_self_eq_zero,add_zero]
    have sum : p x + a + p u + (p u + b + p y) = p x + (a + b) + p y := by
      rw [← add_assoc,← add_assoc,add_assoc (p x + a),CharTwo.add_self_eq_zero,
        add_zero,add_assoc (p x)]
    rw [← sum]
    exact .step edge away ih

theorem Path.shift (h : Path G x y b S) (p : V → ZMod 2) :
    Path (G.shift p) x y (p x + b + p y) S := Trip.shift h p

/-- Work back from the final vertex, assigning the new first vertex at each step.
Simplicity ensures that the assignment preserves every edge of the tail. -/
private theorem color_tail (h : Trip G w x y b S d) (p : V → ZMod 2) :
    ∃ q : V → ZMod 2, (∀ v ∉ S, q v = p v) ∧ q y = p y ∧ Path (G.fixed q) x y b S := by
  classical
  induction h with
  | nil => exact ⟨p,fun _ _ ↦ rfl,rfl,.nil _⟩
  | @step x u y a b S d adj away tail ih =>
    obtain ⟨q,out,last,path⟩ := ih
    let r := Function.update q x (a + q u)
    have same (v : V) (hv : v ∈ S) : r v = q v :=
      Function.update_of_ne (fun e : v = x ↦ away (e ▸ hv)) _ _
    refine ⟨r,?_,(same y tail.right).trans last,Path.step (y := u) (b := a) ?_ away ?_⟩
    · intro v hv
      exact (Function.update_of_ne (fun e : v = x ↦ hv (.inl e)) _ _).trans
        (out v (fun h ↦ hv (.inr h)))
    · refine ⟨adj,?_⟩
      rw [same u tail.left,show r x = a + q u from Function.update_self ..,
        add_assoc,CharTwo.add_self_eq_zero,add_zero]
    · apply path.transfer
      intro v hv z hz c edge
      exact ⟨edge.1,by rw [same v hv,same z hz,edge.2]⟩

theorem colorPath : ColorPath := by
  intro V G p B x y b S h meet label
  obtain ⟨q,out,last,path⟩ := color_tail h p
  have first : q x = p x := by
    have eq := path.fixed.symm.trans label
    rw [last] at eq
    exact add_right_cancel eq
  refine ⟨q,?_,first,last,path⟩
  intro v hv
  by_cases inside : v ∈ S
  · rcases meet ⟨inside,hv⟩ with e|e
    · exact e.symm ▸ first
    · exact (show v = y from e).symm ▸ last
  exact out v inside

end GroupOptimization.GeneralDeltaIP.Signed

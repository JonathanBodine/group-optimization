import GeneralDeltaChallenges.AstraRegularGPaths


/-! # Elementary operations on simple group-labelled paths with costs -/

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen.Trip

variable {Γ V : Type} [AddCommGroup Γ] {G : Net Γ V} {w : Cost Γ V} {x y z : V}
  {b c : Γ} {S T : Set V} {d e : ℕ}

theorem left (h : Trip G w x y b S d) : x ∈ S := by
  cases h <;> simp

theorem right (h : Trip G w x y b S d) : y ∈ S := by
  induction h with
  | nil => simp
  | step _ _ _ ih => exact Set.mem_insert_of_mem _ ih

theorem same (h : Trip G w x y b S d) (eq : x = y) : b = 0 ∧ S = {x} ∧ d = 0 := by
  cases h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | step _ away tail => exact False.elim (away (eq.symm ▸ tail.right))

/-- Concatenation preserves simplicity when only the meeting vertex can be shared. -/
theorem merge (h : Trip G w x y b S d) (k : Trip G w y z c T e)
    (sub : S ∩ T ⊆ {y}) : Trip G w x z (b+c) (S ∪ T) (d+e) := by
  induction h with
  | nil =>
    rw [zero_add, zero_add, Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr k.left)]
    exact k
  | @step x u y a b S d adj away tail ih =>
    have out : x ∉ T := by
      intro hx
      have eq : x = y := sub ⟨Set.mem_insert _ _, hx⟩
      exact away (eq.symm ▸ tail.right)
    rw [add_assoc, add_assoc, Set.insert_union]
    exact step adj (fun hx ↦ hx.elim away out)
      (ih k (fun _ hv ↦ sub ⟨Set.mem_insert_of_mem _ hv.1, hv.2⟩))

theorem edge (w : Cost Γ V) (h : G.adj x y b) : Trip G w x y b {x,y} (w x y b) := by
  simpa using step h (show x ∉ ({y} : Set V) from G.ne h) (nil (G := G) (w := w) y)

theorem reverse (h : Trip G w x y b S d) (sym : ∀ u v a, w u v a = w v u (-a)) :
    Trip G w y x (-b) S d := by
  induction h with
  | nil => simpa using nil (G := G) (w := w) _
  | @step x u y a b S d adj away tail ih =>
    have m := ih.merge (edge w (G.symm adj)) (by
      intro v hv
      rcases hv.2 with h | h
      · exact h
      · have hx : v = x := h
        exact False.elim (away (hx ▸ hv.1)))
    have sets : S ∪ {u,x} = insert x S := by
      have := tail.left
      grind
    rw [sets, ← neg_add_rev, ← sym x u a, Nat.add_comm d] at m
    exact m

/-- Cutting at the first vertex contributes the trivial initial path. -/
private theorem splitFirst (h : Trip G w x y b S d) :
    ∃ a c L R l r, Trip G w x x a L l ∧ Trip G w x y c R r ∧
      L ∪ R = S ∧ L ∩ R = {x} ∧ a+c = b ∧ l+r = d := by
  have sub := Set.singleton_subset_iff.mpr h.left
  exact ⟨0, b, {x}, S, 0, d, nil _, h, Set.union_eq_self_of_subset_left sub,
    Set.inter_eq_self_of_subset_left sub, zero_add _, zero_add _⟩

theorem split (h : Trip G w x y b S d) (hz : z ∈ S) :
    ∃ a c L R l r, Trip G w x z a L l ∧ Trip G w z y c R r ∧
      L ∪ R = S ∧ L ∩ R = {z} ∧ a+c = b ∧ l+r = d := by
  induction h with
  | nil x =>
    have eq : z = x := hz
    subst z
    exact splitFirst (nil _)
  | @step x u y a b S d adj away tail ih =>
    rcases hz with eq | hz
    · subst z
      exact splitFirst (step adj away tail)
    obtain ⟨p,q,L,R,l,r,hL,hR,union,meet,rfl,rfl⟩ := ih hz
    rw [← union] at away
    refine ⟨a+p,q,insert x L,R,w x u a+l,r,step adj (fun hx ↦ away (.inl hx)) hL,
      hR, ?_, ?_, add_assoc _ _ _, add_assoc _ _ _⟩
    · rw [Set.insert_union, union]
    · rw [← meet]
      ext v
      simp only [Set.mem_inter_iff, Set.mem_insert_iff]
      grind

theorem path (h : Trip G w x y b S d) : Path G x y b S := by
  induction h with
  | nil => exact nil _
  | step adj away _ ih => exact step adj away ih

theorem recost (h : Trip G w x y b S d) (v : Cost Γ V) : ∃ e, Trip G v x y b S e := by
  induction h with
  | nil => exact ⟨_, nil _⟩
  | step adj away _ ih =>
    obtain ⟨_, tail⟩ := ih
    exact ⟨_, step adj away tail⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen.Trip

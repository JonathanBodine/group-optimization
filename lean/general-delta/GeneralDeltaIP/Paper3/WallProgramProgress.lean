import GeneralDeltaIP.Paper3.WallProgramCrop

/-! # Progress in one of three uniformly generated children -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WallGraph GeneralDeltaIP.Wall Replication Relations Function OddPivot

open Binary Saturation Cap

variable {G : Host} {k : ℕ} {u : Node G (k+1)} {L : Submodule ℚ (Fin G.N → ℚ)}

private theorem reaches {a b k : ℕ} (h : a < b) (l : b ≤ k+1+2) : a ≤ k+2 := by omega

private theorem atLevel (C : Crop u) (L : Submodule ℚ (Fin G.N → ℚ))
    (S : Set (Fin u.n)) (eq : S = Set.range C.keep) :
    C.child.level L = cost (project (copies L u.f) S) (project u.space S) := by
  rw [C.level]
  subst S
  exact congrArg (fun t : Fintype ↥(Set.range C.keep) ↦
    @cost _ t (project (copies L u.f) (Set.range C.keep)) (project u.space (Set.range C.keep)))
    (Subsingleton.elim _ _)

theorem progress {w : Bits (Fin u.n)}
    (inL : w ∈ modTwo (copies L u.f))
    (outside : w ∈ u.space → modTwo (copies L u.f) ≤ u.space)
    (c : Crop u) (balanced : ∃ y ∈ u.space, Set.EqOn y w (Set.range c.keep))
    (bound : u.level L ≤ k+1+2) :
    (u.squareCrop false).child.level L ≤ k+2 ∨
      (u.squareCrop true).child.level L ≤ k+2 ∨ c.child.level L ≤ k+2 := by
  rw [atLevel _ _ _ rfl,atLevel _ _ _ rfl,atLevel _ _ _ rfl]
  unfold Node.level at bound
  by_cases sub : w ∈ u.space
  · by_cases bad : modTwo (copies L u.f) ≠ u.space ∨ 1 < rho (copies L u.f)
    · rcases u.free.decrease (outside sub) bad with h|h
      · exact .inl (reaches h bound)
      exact .inr (.inl (reaches h bound))
    push Not at bad
    left
    refine (Search.monotonicity (L := copies L u.f) (W := u.space) (Set.range (u.squareCrop false).keep)).trans ?_
    rw [cost,bad.1,codimSum_of_le (le_refl _),Nat.sub_self]
    omega
  right
  right
  have less := decreases (L := copies L u.f) (.inr (smaller inL sub balanced))
  exact reaches less bound

theorem solved.enlarge {x : Value} {S T : Set (Fin G.N)}
    (h : solved G L x S) (sub : S ⊆ T) : solved G L x T := by
  obtain ⟨M,l,e,s,eq,v⟩ := h
  exact ⟨⟨M.d,M.nodes,M.steps,M.vertices,M.edges,fun i ↦ sub (M.sub i),M.reads⟩,l,e,s,eq,v⟩

variable {Ω : Type} {E : Env Ω} {F : Ω → Host} {N : ∀ i, Node (F i) (k+1)}
    {H : ∀ i, Submodule ℚ (Fin (F i).N → ℚ)}

theorem merge (A B C : ∀ i, Crop (N i))
    (step : ∀ i, (N i).level (H i) ≤ k+1+2 →
      (A i).child.level (H i) ≤ k+2 ∨ (B i).child.level (H i) ≤ k+2 ∨ (C i).child.level (H i) ≤ k+2)
    (a : ∃ out, SP E out ∧ ∀ i, reply (A i).child (H i) (out i))
    (b : ∃ out, SP E out ∧ ∀ i, reply (B i).child (H i) (out i))
    (c : ∃ out, SP E out ∧ ∀ i, reply (C i).child (H i) (out i)) :
    ∃ out, SP E out ∧ ∀ i, reply (N i) (H i) (out i) := by
  obtain ⟨_,x,hx⟩ := a
  obtain ⟨_,y,hy⟩ := b
  obtain ⟨_,z,hz⟩ := c
  choose p X xp xs xv using hx
  choose q Y yp ys yv using hy
  choose r Z zp zs zv using hz
  have m := x.congr xp
  have n := y.congr yp
  have o := z.congr zp
  have out := m.fst.holds.ite m (n.fst.holds.ite n o)
  refine ⟨_,out,fun i ↦ ?_⟩
  by_cases t : p i = true
  · exact ⟨p i,X i,by simp [t],fun h ↦ (xs i h).enlarge (A i).contained,fun _ ↦ t⟩
  by_cases s : q i = true
  · exact ⟨q i,Y i,by simp [t,s],fun h ↦ (ys i h).enlarge (B i).contained,fun _ ↦ s⟩
  refine ⟨r i,Z i,by simp [t,s],fun h ↦ (zs i h).enlarge (C i).contained,fun h ↦ zv i ?_⟩
  exact ((step i h).resolve_left (mt (xv i) t)).resolve_left (mt (yv i) s)

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

import GeneralDeltaChallenges.Arcs
import GeneralDeltaIP.SquareTestFaces.Results

/-! # Unit steps in the square and along the inward normals -/

namespace GroupOptimization.GeneralDeltaIP.Arcs

open Grid Interior SquareTest Records

variable {n : ℕ}

theorem ground (a : Rim n) : normal a 0 = rimCell a := by
  obtain ⟨⟨s,t⟩,rfl⟩ := finProdFinEquiv.surjective a
  change normal (slot s t) 0 = rimCell (slot s t)
  rw [(rimLabels.2 s t).2.1]
  fin_cases s <;> simp [normal, side, pos, slot, cell]

namespace LevelProof

theorem unit {u v : Vertex n}
    (h : (u.2 = v.2 ∧ (u.1.val+1 = v.1.val ∨ v.1.val+1 = u.1.val)) ∨
      (u.1 = v.1 ∧ (u.2.val+1 = v.2.val ∨ v.2.val+1 = u.2.val))) :
    adjacent u v := by
  rcases u with ⟨a,b⟩
  rcases v with ⟨c,d⟩
  change (b = d ∧ (a.val+1 = c.val ∨ c.val+1 = a.val)) ∨
    (a = c ∧ (b.val+1 = d.val ∨ d.val+1 = b.val)) at h
  rcases h with ⟨rfl,e|e⟩ | ⟨rfl,e|e⟩
  · exact ⟨.inl (⟨a.val,by omega⟩, b), .inl ⟨rfl,Prod.ext (Fin.ext e) rfl⟩⟩
  · exact ⟨.inl (⟨c.val,by omega⟩, b), .inr ⟨rfl,Prod.ext (Fin.ext e) rfl⟩⟩
  · exact ⟨.inr (a, ⟨b.val,by omega⟩), .inl ⟨rfl,Prod.ext rfl (Fin.ext e)⟩⟩
  · exact ⟨.inr (a, ⟨d.val,by omega⟩), .inr ⟨rfl,Prod.ext rfl (Fin.ext e)⟩⟩

theorem flat_step {S : Set (Vertex n)} {x : Relations.Bits (Vertex n)}
    (h : flat S x) {a b : Vertex n} (ha : a ∈ S) (hb : b ∈ S) (step : adjacent a b) :
    x a = x b := by
  rcases step with ⟨e, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact h e ha hb
  · exact (h e hb ha).symm

theorem inward (a : Rim n) (d : ℕ) (h : d < n) :
    adjacent (normal a d) (normal a (d+1)) := by
  apply unit
  generalize hs : side a = s
  fin_cases s <;> simp [normal, hs, Fin.val_rev] <;> omega

theorem along (s : Fin 4) (a b : Fin (n+1)) (d : ℕ) (h : a.val+1 = b.val) :
    adjacent (normal (slot s a) d) (normal (slot s b) d) := by
  apply unit
  fin_cases s <;> simp [normal, side, pos, slot, Fin.val_rev] <;> omega

theorem corner (s t : Fin 4) (a b : Fin (n+1)) (d : ℕ) (h : s.val + 1 = t.val)
    (ha : a.val + d = n) (hb : b.val = d) :
    normal (slot s a) d = normal (slot t b) d := by
  fin_cases s <;> fin_cases t <;> simp at h
  all_goals simp [normal, side, pos, slot, Fin.ext_iff, Fin.val_rev]; omega

end LevelProof
end GroupOptimization.GeneralDeltaIP.Arcs

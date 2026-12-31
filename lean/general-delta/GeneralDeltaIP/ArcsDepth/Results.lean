import GeneralDeltaChallenges.Arcs

/-! # Depth and separation of perimeter arcs -/

namespace GroupOptimization.GeneralDeltaIP.Arcs

open Grid SquareTest Records

variable {n d t : ℕ} {a b : Rim n}

theorem depth : Depth := by
  intro n d t a b ha hb eq
  obtain ⟨⟨s,x⟩,rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨u,y⟩,rfl⟩ := finProdFinEquiv.surjective b
  fin_cases s <;> fin_cases u <;>
    simp [normal,side,pos,safe,Fin.ext_iff,Fin.val_rev] at ha hb eq ⊢ <;> omega

private theorem decrease (h : safe d a) (le : t ≤ d) : safe t a := by
  unfold safe at *
  omega

private theorem locate {x : Vertex n} (ab : a ≤ b) (ha : safe d a) (hb : safe d b)
    (mem : x ∈ inside a b d) :
    ∃ i ∈ Set.Icc a b, ∃ e ≤ d, safe e i ∧ normal i e = x := by
  rcases mem with ⟨i,hi,ok,rfl⟩ | ⟨e,_,le,rfl|rfl⟩
  · exact ⟨i,hi,d,le_rfl,ok,rfl⟩
  · exact ⟨a,⟨le_rfl,ab⟩,e,le,decrease ha le,rfl⟩
  · exact ⟨b,⟨ab,le_rfl⟩,e,le,decrease hb le,rfl⟩

theorem nested : Nested := by
  intro n d t a b u v au uv vb ha hb hu hv td
  apply Set.disjoint_left.mpr
  intro x outer inner
  obtain ⟨i,⟨ui,iv⟩,e,le,hi,rfl⟩ := locate uv.le (decrease hu (Nat.le_succ t))
    (decrease hv (Nat.le_succ t)) inner
  rcases outer with ⟨j,_,hj,eq⟩ | ⟨r,_,rd,eq|eq⟩
  · exact (le.trans_lt td).ne' (depth hj hi eq).1
  · have same := (depth (decrease ha (by omega)) hi eq.symm).2 (decrease ha (by omega))
    exact (au.trans_le ui).ne same
  · have same := (depth (decrease hb (by omega)) hi eq.symm).2 (decrease hb (by omega))
    exact (iv.trans_lt vb).ne same.symm

private theorem atRim (i : Rim n) : rimCell i = normal i 0 := by
  obtain ⟨⟨s,x⟩,rfl⟩ := finProdFinEquiv.surjective i
  fin_cases s <;> simp [rimCell,cell,normal,pos,side,Function.uncurry]

theorem off : Off := by
  intro n d a b positive ha hb
  apply Set.disjoint_left.mpr
  rintro _ mem ⟨i,rfl⟩
  rw [atRim] at mem
  have hi : safe 0 i := ⟨Nat.zero_le _,Nat.le_of_lt_succ (pos i).isLt⟩
  rcases mem with ⟨j,_,hj,eq⟩ | ⟨r,hr,le,eq|eq⟩
  · exact positive.ne' (depth hj hi eq).1
  · exact hr.ne' (depth (decrease ha le) hi eq.symm).1
  · exact hr.ne' (depth (decrease hb le) hi eq.symm).1

end GroupOptimization.GeneralDeltaIP.Arcs

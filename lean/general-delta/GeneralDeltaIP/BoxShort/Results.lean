import GeneralDeltaChallenges.BoxGrid
import GeneralDeltaIP.InteriorStars.Basic

/-! # Reading short edges on sparse sets of grid labels -/

namespace GroupOptimization.GeneralDeltaIP.BoxGrid

open Grid Interior Relations

variable {I : Type} {n : ℕ} {f : I → Edge n} {v w : Vertex n}

private theorem reverseCheap (h : Cheap f v w) : Cheap f w v := by
  rcases h with eq | ⟨i,read⟩
  · exact .inl fun x hx ↦ (eq x hx).symm
  exact .inr ⟨i,fun x hx ↦ (add_comm _ _).trans (read x hx)⟩

private theorem edgeCheap (e : Edge n)
    (read : ∀ x, Quiet f x → x v + x w = x (left e) + x (right e)) :
    Cheap f v w := by
  by_cases hit : e ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hit
    exact .inr ⟨i,fun x hx ↦ (read x hx).trans (value x _).symm⟩
  exact .inl fun x hx ↦ (by decide : ∀ a b : ZMod 2, a+b = 0 → a = b) _ _
    ((read x hx).trans ((value x _).symm.trans (hx e hit)))

private theorem sideCheap (e : Edge n) : Cheap f (left e) (right e) :=
  edgeCheap e fun _ _ ↦ rfl

/-- A missing side identifies two corners. Both diagonals therefore
have the same readings as sides of the square. -/
private theorem diagonals (sparse : Sparse f) (i j : Fin n) :
    Cheap f (i.castSucc,j.castSucc) (i.succ,j.succ) ∧
    Cheap f (i.castSucc,j.succ) (i.succ,j.castSucc) := by
  obtain ⟨e,he,miss⟩ := Set.not_subset.mp (sparse i j)
  have eq (x) (hx : Quiet f x) : x (left e) = x (right e) :=
    (by decide : ∀ a b : ZMod 2, a+b = 0 → a = b) _ _ ((value x e).symm.trans (hx _ miss))
  simp only [sides,Set.mem_insert_iff,Set.mem_singleton_iff] at he
  rcases he with rfl|rfl|rfl|rfl
  · simp only [left,right,Sum.elim_inl] at eq
    constructor
    · exact edgeCheap (.inr (i.succ,j)) fun x hx ↦ by rw [eq x hx]; rfl
    exact edgeCheap (.inr (i.castSucc,j)) fun x hx ↦ by rw [← eq x hx,add_comm]; rfl
  · simp only [left,right,Sum.elim_inl] at eq
    constructor
    · exact edgeCheap (.inr (i.castSucc,j)) fun x hx ↦ by rw [← eq x hx]; rfl
    exact edgeCheap (.inr (i.succ,j)) fun x hx ↦ by rw [eq x hx,add_comm]; rfl
  · simp only [left,right,Sum.elim_inr] at eq
    constructor
    · exact edgeCheap (.inl (i,j.succ)) fun x hx ↦ by rw [eq x hx]; rfl
    exact edgeCheap (.inl (i,j.castSucc)) fun x hx ↦ by rw [← eq x hx]; rfl
  simp only [left,right,Sum.elim_inr] at eq
  constructor
  · exact edgeCheap (.inl (i,j.castSucc)) fun x hx ↦ by rw [← eq x hx]; rfl
  exact edgeCheap (.inl (i,j.succ)) fun x hx ↦ by rw [eq x hx]; rfl

private theorem axis {i j : Fin (n+1)} (a : i.val ≤ j.val+1) (b : j.val ≤ i.val+1) :
    i = j ∨ (∃ k : Fin n, i = k.castSucc ∧ j = k.succ) ∨
      (∃ k : Fin n, j = k.castSucc ∧ i = k.succ) := by
  rcases lt_trichotomy i.val j.val with lt | eq | lt
  · exact .inr (.inl ⟨⟨i.val,by omega⟩,rfl,Fin.ext (show j.val = i.val+1 by omega)⟩)
  · exact .inl (Fin.ext eq)
  exact .inr (.inr ⟨⟨j.val,by omega⟩,rfl,Fin.ext (show i.val = j.val+1 by omega)⟩)

theorem short : Short := by
  rintro I n f sparse ⟨a,b⟩ ⟨c,d⟩ ⟨ac,ca,bd,db⟩
  rcases axis ac ca with rfl | ⟨i,rfl,rfl⟩ | ⟨i,rfl,rfl⟩ <;>
    rcases axis bd db with rfl | ⟨j,rfl,rfl⟩ | ⟨j,rfl,rfl⟩
  · exact .inl fun _ _ ↦ rfl
  · exact sideCheap (.inr (a,j))
  · exact reverseCheap (sideCheap (.inr (a,j)))
  · exact sideCheap (.inl (i,b))
  · exact (diagonals sparse i j).1
  · exact (diagonals sparse i j).2
  · exact reverseCheap (sideCheap (.inl (i,b)))
  · exact reverseCheap (diagonals sparse i j).2
  exact reverseCheap (diagonals sparse i j).1

end GroupOptimization.GeneralDeltaIP.BoxGrid

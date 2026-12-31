import GeneralDeltaChallenges.GridRobust

/-! # Disjoint square subgrids along the diagonal -/

namespace GroupOptimization.GeneralDeltaIP.Grid.Packing

open Function

variable {n r : ℕ}

private theorem limit (i : Fin r) (x : Fin (n+1)) :
    i.val * (n+1) + x.val < r * (n+1) := by
  have le := Nat.mul_le_mul_right (n+1) (show i.val+1 ≤ r from i.isLt)
  rw [Nat.succ_mul] at le
  omega

def point (i : Fin r) (x : Fin (n+1)) : Fin (r*(n+1)-1+1) :=
  ⟨i.val * (n+1) + x.val,by have := limit i x; omega⟩

def segment (i : Fin r) (x : Fin n) : Fin (r*(n+1)-1) :=
  ⟨i.val * (n+1) + x.val,by
    have := limit i x.succ
    rw [Fin.val_succ] at this
    omega⟩

private theorem ordered {i j : Fin r} (lt : i < j) (x y : Fin (n+1)) :
    point i x < point j y := by
  have le := Nat.mul_le_mul_right (n+1) (show i.val+1 ≤ j.val from lt)
  rw [Nat.succ_mul] at le
  change i.val * (n+1) + x.val < j.val * (n+1) + y.val
  omega

theorem point_eq {i j : Fin r} {x y : Fin (n+1)} (eq : point i x = point j y) :
    i = j ∧ x = y := by
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact ((ordered lt x y).ne eq).elim
  · exact ⟨rfl,Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))⟩
  exact ((ordered gt y x).ne eq.symm).elim

theorem segment_eq {i j : Fin r} {x y : Fin n} (eq : segment i x = segment j y) :
    x = y :=
  Fin.castSucc_injective n (point_eq
    (show point i x.castSucc = point j y.castSucc from congrArg Fin.castSucc eq)).2

def vertex (x : Fin r × Vertex n) : Vertex (r*(n+1)-1) :=
  (point x.1 x.2.1,point x.1 x.2.2)

def edge (x : Fin r × Edge n) : Edge (r*(n+1)-1) :=
  Sum.elim (fun a ↦ Sum.inl (segment x.1 a.1,point x.1 a.2))
    (fun a ↦ Sum.inr (point x.1 a.1,segment x.1 a.2)) x.2

theorem vertex_inj : Injective (vertex (r := r) (n := n)) := by
  rintro ⟨i,x,y⟩ ⟨j,a,b⟩ eq
  obtain ⟨fst,snd⟩ := Prod.mk.inj eq
  exact Prod.ext (point_eq fst).1 (Prod.ext (point_eq fst).2 (point_eq snd).2)

theorem edge_inj : Injective (edge (r := r) (n := n)) := by
  rintro ⟨i,⟨x,y⟩|⟨x,y⟩⟩ ⟨j,⟨a,b⟩|⟨a,b⟩⟩ eq
  · obtain ⟨fst,snd⟩ := Prod.mk.inj (Sum.inl.inj eq)
    exact Prod.ext (point_eq snd).1
      (congrArg Sum.inl (Prod.ext (segment_eq fst) (point_eq snd).2))
  · cases eq
  · cases eq
  obtain ⟨fst,snd⟩ := Prod.mk.inj (Sum.inr.inj eq)
  exact Prod.ext (point_eq fst).1
    (congrArg Sum.inr (Prod.ext (point_eq fst).2 (segment_eq snd)))

theorem read_edge (p : Vertex (r*(n+1)-1) → ZMod 2) (i : Fin r) (e : Edge n) :
    difference _ p (edge (i,e)) =
      difference n (fun v ↦ p (vertex (i,v))) e := by
  cases e <;> rfl

end GroupOptimization.GeneralDeltaIP.Grid.Packing

import GeneralDeltaIP.FlowScalar.Key

/-! # Arcs in row-major order and their two endpoint addresses -/

namespace GroupOptimization.GeneralDeltaIP.FlowScalar.Layout

open GroupSFM GroupSFM.Machine FlowPrivate

variable {Ω : Type} {E : Env Ω} {L : Ω → Layout}
  {r : ∀ i, Fin (L i).p} {a : ∀ i, Fin (L i).m}

private theorem cellCode (b : Bool) (h : Read E L)
    (x : SP E (fun i ↦ .idx (r i).val)) (y : SP E (fun i ↦ .idx (a i).val)) :
    SP E (fun i ↦ .idx ((L i).addr (.inr (b,(r i).val,(a i).val))).val) := by
  have two := Run.const E 2
  have col := two.packIndex y
    (v := fun _ ↦ finTwoEquiv.symm b) (Run.const E (finTwoEquiv.symm b).val)
  have idx := (h.m.mul two).packIndex x col
  refine ((Run.const E 3).add idx).congr fun i ↦ ?_
  rw [addr_at]
  rfl

private def prev {n : ℕ} (j : Fin n) : Fin n := ⟨j.val-1,by omega⟩

private theorem westCode (h : Read E L)
    (x : SP E (fun i ↦ .idx (r i).val)) (y : SP E (fun i ↦ .idx (a i).val)) :
    SP E (fun i ↦ .idx ((L i).addr (west (L i).p (r i) (a i))).val) := by
  have slot := h.blockCode ((h.p.sub (Run.one E)).sub x)
  have cell := cellCode true (a := fun i ↦ prev (a i)) h x (y.sub (Run.one E))
  refine ((y.eq (Run.const E 0)).iteIdx slot cell).congr fun i ↦ ?_
  unfold west
  split <;> rfl

private theorem southCode (h : Read E L)
    (x : SP E (fun i ↦ .idx (r i).val)) (y : SP E (fun i ↦ .idx (a i).val)) :
    SP E (fun i ↦ .idx ((L i).addr (south (r i) (a i) (L i).p)).val) := by
  have slot := h.blockCode (h.p.add y)
  have cell := cellCode false (r := fun i ↦ prev (r i)) h (x.sub (Run.one E)) y
  refine ((x.eq (Run.const E 0)).iteIdx slot cell).congr fun i ↦ ?_
  unfold south
  split <;> rfl

theorem arcTable (f : ∀ i, Arc (L i).p (L i).m → Value)
    (h : Read E L)
    (body : ∀ {Ξ : Type} {D : Env Ξ} {π : Ξ → Ω}, Lift D E π →
      ∀ {r : ∀ i, Fin (L (π i)).p} {a : ∀ i, Fin (L (π i)).m},
      SP D (fun i ↦ .idx (r i).val) → SP D (fun i ↦ .idx (a i).val) →
      ∀ j : Fin 3, SP D (fun i ↦ f (π i) (r i,a i,j))) :
    SP E (fun i ↦ .vec (L i).mArcs fun k ↦ f i ((arcId (L i).p (L i).m).symm k)) := by
  have three := Run.const E 3
  have arr : SP E (fun i ↦ .vec (L i).p fun u ↦ .vec ((L i).m * 3) fun v ↦
      f i (u,finProdFinEquiv.symm v)) := by
    refine h.p.vec fun D l x ↦ ?_
    have table : SP D (fun i ↦ .vec (L i.1).m fun v ↦ .vec 3 fun j ↦
        f i.1 (i.2,v,j)) := by
      refine (h.m.pull l).vec fun _ u y ↦ ?_
      exact Run.fixedVector (body (u.trans l) (x.pull u) y)
    exact table.gridBlock (three.pull l)
  exact arr.gridBlock (h.m.mul three)

theorem endsCode (h : Read E L) :
    SP E (fun i ↦ .vec (L i).mArcs fun j ↦ .idx ((L i).gadget.tail j).val) ∧
    SP E (fun i ↦ .vec (L i).mArcs fun j ↦ .idx ((L i).gadget.head j).val) := by
  constructor
  · refine arcTable (fun i e ↦ .idx ((L i).addr (tail e)).val) h ?_
    intro Ξ D π l r a x y j
    fin_cases j
    · exact westCode (h.pull l) x y
    · exact cellCode true (h.pull l) x y
    exact cellCode false (h.pull l) x y
  refine arcTable (fun i e ↦ .idx ((L i).addr (head e)).val) h ?_
  intro Ξ D π l r a x y j
  fin_cases j
  · exact cellCode false (h.pull l) x y
  · exact southCode (h.pull l) x y
  exact cellCode true (h.pull l) x y

end GroupOptimization.GeneralDeltaIP.FlowScalar.Layout

import GeneralDeltaIP.AstraPacking.TripleLinks

/-! # Simultaneous choice of signs for the cyclic differences -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Joins
open Matrix Finset StarRefinement LaminarTrees Paper.S2.Assembly
open scoped Classical

variable {E I J : Type} [Fintype E] [Fintype I] [Fintype J]
  {n : ℕ} {o : Output} {s : Finset (Index o)}

open private Valid.ends Valid.id_inj from GeneralDeltaIP.Paper2.TUTrees

variable {T : Links o s → Triple (Slot o s)}

theorem Ordered.axis (ord : Ordered T) (h : Valid o n) (j : Links o s) :
    ∃ β : Slot o s → ℤ, (∀ e, (T j).has e → β e = 1 ∨ β e = -1) ∧
      ∀ i : ↥s, ∃ a : ℤ, (a = 1 ∨ a = -1) ∧
        ∀ k, (T j).has (column o s i k) →
          signed ((bag o i.val).neg k) (β (column o s i k)) = a := by
  have m := (info j).1
  obtain ⟨u,v,l,r,_⟩ := Valid.ends h m
  let b := Paper.S2.Assembly.axis o u j.val
  have first (k) (a : (bag o u).label k ∈ j.val.keys) :
      reading o u b k = 1 := by
    unfold b reading
    rw [h.axis_on u j.val k a]
    unfold signed
    split <;> simp
  refine ⟨fun e ↦ b e.val,fun e t ↦ h.axis_unit _ m (.inl l) ((ord.at_slot j e).mp t),?_⟩
  intro i
  by_cases hit : ∃ k, (T j).has (column o s i k)
  · obtain ⟨k,t⟩ := hit
    rcases ord.inc h j i k t with g|g
    · obtain rfl := Valid.id_inj h (l.trans g.symm)
      exact ⟨1,Or.inl rfl,fun w p ↦ first w ((ord.at_slot j _).mp p)⟩
    obtain rfl := Valid.id_inj h (r.trans g.symm)
    obtain ⟨a,unit,y⟩ := h.opposition _ m u i.val l g
    refine ⟨-a,by omega,?_⟩
    intro w p
    have f : (bag o i.val).label w ∈ j.val.keys := (ord.at_slot _ _).mp p
    obtain ⟨k,hk⟩ := h.slot u m (.inl l) f
    have e : (bag o u).label k ∈ j.val.keys := hk.symm ▸ f
    have z := y b k w e hk
    rw [first k e] at z
    change reading o i.val b w = -a
    rcases unit with rfl|rfl <;> omega
  exact ⟨1,Or.inl rfl,fun k t ↦ (hit ⟨k,t⟩).elim⟩

theorem Ordered.signs (ord : Ordered T) (h : Valid o n) : ∃ α, Aligned T α := by
  choose b u z using ord.axis h
  let α := fun e ↦ if m : ∃ j, (T j).has e then b m.choose e else 1
  have eq (j : Links o s) (e : Slot o s) (t : (T j).has e) : α e = b j e := by
    have m : ∃ j, (T j).has e := ⟨j,t⟩
    simp only [α,dite_eq_left m,ord.separate h _ _ _ m.choose_spec t]
  refine ⟨α,fun e ↦ ?_,fun e t ↦ by simp [α,t],fun j i ↦ ?_⟩
  · unfold α
    split
    next m => exact u _ _ m.choose_spec
    exact Or.inl rfl
  obtain ⟨a,v,g⟩ := z j i
  exact ⟨a,v,fun k t ↦ by rw [eq _ _ t];exact g k t⟩

end GroupOptimization.GeneralDeltaIP.AstraPacking.Joins
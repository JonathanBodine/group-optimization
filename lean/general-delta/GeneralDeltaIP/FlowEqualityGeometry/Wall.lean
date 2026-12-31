import GeneralDeltaIP.FlowEqualityGeometry.Deck
import GeneralDeltaIP.FlowEqualityGeometry.Root

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

open LinkageWall FenceClosure

namespace Wall

variable {q : ℕ} {D : Digraph (State V)} (W : WallSubdivision D q)

def bag (i : Loc q) : Set (State V) := {x |
  (∃ a : WallVert q, a.1 = i.swap ∧ x = W.branch a) ∨
  ∃ a b : WallVert q, b.1 = i.swap ∧ ∃ e : (CylindricalWall q).Adj a b,
    x ∈ (W.arcPath e).verts.tail.dropLast}

theorem unique {i j : Loc q} (hi : x ∈ bag W i) (hj : x ∈ bag W j) : i = j := by
  apply Prod.swap_injective
  rcases hi with ⟨a,h,rfl⟩|⟨a,b,h,e,u⟩ <;>
    rcases hj with ⟨c,k,t⟩|⟨c,d,k,g,v⟩
  · exact h.symm.trans ((congrArg Sigma.fst (W.branch.injective t)).trans k)
  · exact (W.avoidsBranch g a v).elim
  · exact (W.avoidsBranch e c (t ▸ u)).elim
  by_contra ne
  exact W.disjointInteriors e g (fun eq ↦ ne (h.symm.trans
    ((congrArg (fun p : WallVert q × WallVert q ↦ p.2.1) eq).trans k))) u v

theorem route {a b : WallVert q} (e : (CylindricalWall q).Adj a b) {i : Loc q}
    (eq : b.1 = i.swap) : Route D (bag W i) (W.branch a) (W.branch b) := by
  let p := W.arcPath e
  have mem : ∀ v ∈ p.verts.tail, v ∈ bag W i := by
    intro v hv
    have h : p.verts.tail ≠ [] := by
      have := W.positiveLength e
      exact List.ne_nil_of_length_pos (by dsimp [p]; rw [List.length_tail]; omega)
    rw [← List.dropLast_append_getLast h, List.mem_append] at hv
    rcases hv with inside|last
    · exact Or.inr ⟨a,b,eq,e,inside⟩
    refine Or.inl ⟨b,eq,?_⟩
    rw [List.mem_singleton.mp last,List.getLast_tail]
    exact (W.endpoints e).2
  have ch : p.verts.IsChain (fun x y ↦ D.Adj x y ∧ y ∈ bag W i) := by
    apply List.isChain_iff_getElem.mpr
    intro j hj
    refine ⟨p.chain.getElem _ hj,mem _ (List.mem_iff_getElem.mpr ⟨j,?_,?_⟩)⟩
    · rw [List.length_tail]; omega
    simp
  rw [← (W.endpoints e).1,← (W.endpoints e).2]
  exact ch.induction (Route D (bag W i) p.start) _ (fun _ _ e h ↦ h.tail e)
    (fun _ ↦ .refl) _ (List.getLast_mem _)

theorem split (i : Loc q) : Route D (bag W i)
    (W.branch (inNail i.swap)) (W.branch (outNail i.swap)) := by
  by_cases eq : lastHalf i.2 = 0
  · have same : inNail i.swap = outNail i.swap :=
      congrArg (fun z ↦ (⟨i.swap,z⟩ : WallVert q)) (Fin.ext eq.symm)
    rw [same]
  have one : lastHalf i.2 = 1 := by unfold lastHalf at *; split <;> simp_all
  exact route W (a := inNail i.swap) (b := outNail i.swap) (i := i) (Or.inl ⟨rfl,one.symm⟩) rfl

theorem step {i j : Loc q} (e : (Grid q true).Adj i j) : (CylindricalGrid q).Adj i.swap j.swap := by
  rcases e with ⟨h,k⟩|⟨h,_,k⟩|⟨h,j0,_,k⟩
  · exact .inl ⟨h,by dsimp; rw [k,Nat.mod_eq_of_lt j.1.isLt]⟩
  · exact .inr ⟨h,k⟩
  exact .inl ⟨k,by dsimp; rw [h,Nat.mod_self,j0]⟩

theorem sheet {A : Set (State V)} (keep : ∀ ⦃x y⦄, D.Adj x y → x ∈ A ∧ y ∈ A)
    {i} (mem : x ∈ bag W i) : x ∈ A := by
  have inside {a b : WallVert q} (e : (CylindricalWall q).Adj a b) :
      ∀ v ∈ (W.arcPath e).verts, v ∈ A := by
    have large := W.positiveLength e
    exact (W.arcPath e).chain.induction _ _
      (fun _ _ h _ ↦ (keep h).2) (fun _ ↦ by
        rw [← List.getElem_zero]
        exact (keep ((W.arcPath e).chain.getElem 0 large)).1)
  rcases mem with ⟨a,_,rfl⟩|⟨a,b,_,e,v⟩
  · have edge : ∃ b, (CylindricalWall q).Adj a b := by
      by_cases eq : a.2.val = lastHalf a.1.1
      · let k : Fin (2*q) := ⟨(a.1.2.val+1)%(2*q),Nat.mod_lt _ (Nat.zero_lt_of_lt a.1.2.isLt)⟩
        exact ⟨inNail (a.1.1,k),Or.inr ⟨Or.inl ⟨rfl,rfl⟩,congrArg
          (fun u ↦ (⟨a.1,u⟩ : WallVert q)) (Fin.ext eq),rfl⟩⟩
      have le : a.2.val < lastHalf a.1.1+1 := a.2.isLt
      exact ⟨⟨a.1,⟨a.2.val+1,by omega⟩⟩,.inl ⟨rfl,rfl⟩⟩
    obtain ⟨b,e⟩ := edge
    rw [← (W.endpoints e).1]
    exact inside e _ (List.head_mem _)
  exact inside e _ (List.mem_of_mem_tail (List.mem_of_mem_dropLast v))

end Wall

theorem wrappedPicture {s} (p : Cylinder f R l s) : Picture f R l s true := by
  obtain ⟨D,sub,⟨A,free,edges⟩,W,anchor⟩ := p
  let N : InModel D (Grid s true) := {
    bag := Wall.bag W
    root := fun i ↦ W.branch (outNail i.swap)
    mem := fun i ↦ Or.inl ⟨_,rfl,rfl⟩
    unique := Wall.unique W
    route := fun {i j} e ↦ (Wall.route W (a := outNail i.swap) (b := inNail j.swap)
      (Or.inr ⟨Wall.step e,rfl,rfl⟩) (i := j) rfl).trans (Wall.split W j) }
  refine ⟨D,sub,N,fun X sz T hub ↦ (anchor _ sz _ hub).trans
    (Nat.mul_le_mul_right _ (by decide)),?_⟩
  intro i j x hx y hy eq
  exact (mate_cases eq).resolve_right (fun e ↦ free _ (Wall.sheet W edges hy)
    (e ▸ Wall.sheet W edges hx))

end GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry

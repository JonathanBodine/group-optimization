import GeneralDeltaIP.RouteCross.Basic
import GeneralDeltaIP.SignedColor.Results

/-! # Carrying terminal branches back across a tight separation -/

namespace GroupOptimization.GeneralDeltaIP.Routing

open Signed Function
open scoped Classical

open Crossing Terminal.Following in
theorem crossCut : CrossCut := by
  intro V I _ G C Z A B free tight
  obtain ⟨p,choice⟩ := matching free tight.1
  have union : (A \ B) ∪ (A ∩ B) = A := by grind
  have apart : Disjoint (A \ B) (A ∩ B) :=
    Set.disjoint_left.mpr fun _ h k ↦ h.2 k.2
  have next (x) (hx : x ∈ A \ B) : p x ∈ ((A \ B) ∪ (A ∩ B)) \ Z := by
    rw [union]
    exact (choice.2 x hx).1
  have sub : Z ⊆ (A \ B) ∪ (A ∩ B) := by rw [union]; exact tight.1.2.1
  obtain ⟨e,path⟩ := bijection apart choice next sub tight.2
  let L (z : Z) := part (A \ B) (A ∩ B) p (e z).val
  have inside (z : Z) : L z ⊆ A := by
    intro x hx
    exact union ▸ start (show Terminal.Following.Reaches (A \ B) (A ∩ B) p x (e z).val from hx)
  refine ⟨e,L,?_,fun z ↦ ⟨?_,path z,inside z,?_⟩⟩
  · intro i j ne
    exact Set.disjoint_left.mpr fun _ h k ↦ ne (e.injective (Subtype.ext
      (Terminal.Following.Reaches.unique apart h k)))
  · intro x hx y hy
    exact (joined choice hx).trans (joined choice hy).symm
  · apply Set.Subset.antisymm
    · intro x hx
      exact Terminal.Following.Reaches.unique apart (.stop ⟨inside z hx.1,hx.2⟩) hx.1
    · exact Set.singleton_subset_iff.mpr
        ⟨Terminal.Following.Reaches.stop (e z).property,(e z).property.2⟩

namespace Crossing

variable {V : Type} {G : Net V} {B S : Set V} {x y : V} {a : ZMod 2}
    {w : Cost V} {d : ℕ}

theorem in_mask (path : Trip (mask G B) w x y a S d) (hy : y ∈ B) : x ∈ B := by
  cases path with
  | nil => exact hy
  | step edge => exact edge.2.1

theorem unmask (conn : Connected (mask G B) S) : Connected G S := by
  intro u hu v hv
  obtain ⟨b,T,sub,path⟩ := conn u hu v hv
  exact ⟨b,T,sub,path.sub (fun _ _ _ edge ↦ edge.1)⟩

/-- Two distinct indices guarantee that the first branch has an incident
edge. Its connectivity then puts the entire branch in the mask. -/
theorem incident {J : Type} {D : J → Set V} (full : Full (mask G B) D)
    {i j : J} (ne : i ≠ j) : D i ⊆ B := by
  obtain ⟨_,u,hu,_,_,edge⟩ := full.2.2.2 i j ne
  intro x hx
  obtain ⟨_,_,_,path⟩ := full.2.2.1 i x hx u hu
  exact in_mask path edge.2.1

end Crossing

theorem reroot : Reroot := by
  intro V I _ G C Z A B free tight t routed
  obtain ⟨e,L,apart,info⟩ := crossCut G C Z A B free tight
  obtain ⟨D,model,root⟩ := routed
  let f : (Z ⊕ Fin t) ≃ (↥(A ∩ B) ⊕ Fin t) := Equiv.sumCongr e (Equiv.refl _)
  let add : (Z ⊕ Fin t) → Set V := Sum.elim L (fun _ ↦ ∅)
  have extra : Pairwise (fun i j ↦ Disjoint (add i) (add j)) := by
    rintro (i|i) (j|j) ne
    · exact apart (fun eq ↦ ne (congrArg Sum.inl eq))
    all_goals simp [add]
  have avoid (i j : Z ⊕ Fin t) (ne : i ≠ j) : Disjoint (add i) (D (f j)) := by
    cases i with
    | inr => simp [add]
    | inl z =>
      have diff := f.injective.ne ne
      have sub := Crossing.incident model diff.symm
      apply Set.disjoint_left.mpr
      intro x hx hy
      have mem : x ∈ L z ∩ B := ⟨hx,sub hy⟩
      rw [(info z).2.2.2] at mem
      have eq : x = (e z).val := mem
      exact Set.disjoint_left.mp (model.2.1 diff) (eq.symm ▸ root (e z)) hy
  let R (i) := D (f i) ∪ add i
  refine ⟨R,⟨fun i ↦ (model.1 _).mono Set.subset_union_left,?_,?_,?_⟩,
    fun z ↦ .inr (info z).2.1⟩
  · intro i j ne
    exact Disjoint.sup_left
      (Disjoint.sup_right (model.2.1 (f.injective.ne ne)) (avoid j i ne.symm).symm)
      (Disjoint.sup_right (avoid i j ne) (extra ne))
  · intro i
    have conn := Crossing.unmask (model.2.2.1 (f i))
    cases i with
    | inr => simpa only [R,add,Sum.elim_inr,Set.union_empty] using conn
    | inl z =>
      have hit : (e z).val ∈ L z ∩ B :=
        (info z).2.2.2.symm ▸ Set.mem_singleton _
      exact conn.union (info z).1 ⟨_,root (e z),hit.1⟩
  intro i j ne
  obtain ⟨b,x,hx,y,hy,edge⟩ := model.2.2.2 _ _ (f.injective.ne ne)
  exact ⟨b,x,.inl hx,y,.inl hy,edge.1⟩

end GroupOptimization.GeneralDeltaIP.Routing

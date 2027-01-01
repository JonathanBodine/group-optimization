import GeneralDeltaIP.Paper5.Paint
import GeneralDeltaIP.SwitchPieces.Restriction

/-! # Subgraph on the pairs whose directed readings preserve the coloring -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Matrix Finset GainGraphs GroupOptimization.GeneralDeltaIP.Flow Flow.Equality Flow.Wick
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {w : ℕ}
    {f : I → Dart V} {γ : I → G} {τ : Terminals V w}
variable {X Y : Finset V} {d a : Bool} {g : G}

variable {P : I → Prop}

theorem liftPass (W : Walk (gainLift f γ)) (a : W.Avoids (both Y))
    (sub : ∀ e ∈ W.arcs, P e.1) :
    ∃ Z : Walk (gainLift (fun i : Subtype P ↦ f i) (fun i ↦ γ i)),
      Z.start = W.start ∧ Z.finish = W.finish ∧ Z.Avoids (both Y) ∧ Z.gain = W.gain := by
  let D := gainLift (fun i : Subtype P ↦ f i) (fun i ↦ γ i)
  let forget (e : Subtype P × Bool) := (e.1.val,e.2)
  have aux (x : State V) (L : List (I × Bool)) (path : Follows (gainLift f γ) x L W.finish)
      (h : ∀ e ∈ L, P e.1) :
      ∃ R, Follows D x R W.finish ∧ R.map forget = L := by
    induction L generalizing x with
    | nil => exact ⟨[],path,rfl⟩
    | cons e L ih =>
      obtain ⟨rfl,p⟩ := path
      obtain ⟨R,r,eq⟩ := ih _ p (fun i hi ↦ h i (List.mem_cons_of_mem _ hi))
      refine ⟨(⟨e.1,h e (by simp)⟩,e.2)::R,⟨rfl,r⟩,?_⟩
      rw [List.map_cons,eq]
  obtain ⟨R,p,eq⟩ := aux _ _ W.follows sub
  let Z : Walk D := ⟨_,_,_,p⟩
  refine ⟨Z,rfl,rfl,?_,?_⟩
  · have hv : W.verts = Z.verts := by
      simp only [Walk.verts,Z,← eq,List.map_map]
      rfl
    intro x hx
    rw [← hv] at hx
    exact a _ hx
  simp only [Walk.gain,Z,← eq,List.map_map]
  rfl

theorem passFrom (b : State V → Bool) (rev : ∀ x, b (mate x) = !b x)
    (painted : ∀ x, PortReach f γ τ X d x → b x = d)
    (h : Passage f γ τ (X ∪ Y) d a g) :
    Passage (fun i : {i // b (f i).tail = b (f i).head} ↦ f i) (fun i ↦ γ i) τ Y d a g := by
  obtain ⟨i,j,W,st,en,ok,rfl⟩ := h
  have left : W.Avoids (both X) := fun x hx u ↦ ok x hx
    (in_both.mpr (mem_union_left _ (in_both.mp u)))
  have right : W.Avoids (both Y) := fun x hx u ↦ ok x hx
    (in_both.mpr (mem_union_right _ (in_both.mp u)))
  have marked : ∀ x ∈ W.verts, b x = d := by
    intro x hx
    obtain ⟨L,R,u,v,_,_,l,_⟩ := W.split_avoiding left hx
    exact painted x ⟨i,L,u.trans st,v,l⟩
  have all (e : I × Bool) (mem : e ∈ W.arcs) :
      b (f e.1).tail = b (f e.1).head := by
    have eq := (marked _ (tail_mem_verts W mem)).trans (marked _ (head_mem_verts W mem)).symm
    rcases e with ⟨i,_|_⟩
    · simpa [gainLift,rev] using eq.symm
    exact eq
  obtain ⟨Z,u,v,z,e⟩ := liftPass (P := fun i ↦ b (f i).tail = b (f i).head) W right all
  exact ⟨i,j,Z,u.trans st,v.trans en,z,e⟩

theorem keepMissing {k : ℕ} (no : ¬ OpenWord f γ τ k g) :
    ¬ OpenWord (fun i : Subtype P ↦ f i) (fun i ↦ γ i) τ k g := by
  rintro ⟨E,Z,a,b,c,e⟩
  apply no
  refine ⟨E.map (Function.Embedding.subtype P),Z,a,b,?_,?_⟩
  · rw [sum_map]
    exact c
  rw [sum_map]
  exact e

end GroupOptimization.GeneralDeltaIP.Paper.S5

import GroupOptimization.DeltaModularIP.Shared.Tiers.Edge
import GroupOptimization.DeltaModularIP.Shared.Torso.Agree

/-! # From nested cycles to the cut used by the distance proof -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Tiers

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular PairRepair Faces Carve Scenery

variable {E V F I J : Type} {m n k l h : ℕ} {a b : E → V} {H L : Set E}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F} {y : Fin (n+1) → V}
  {e : Fin (n+1) → E} {t : Bits F} {A B Z : Set V} {f : V → ℕ}

def Square (a b : E → V) (H : Set E) (A : Set V) (k : ℕ) :=
  ∃ T : Grid.Vertex k → Set V, Model a b H
    (Interior.left : Grid.Edge k → Grid.Vertex k) Interior.right T ∧ ∀ i, T i ⊆ A

end GroupOptimization.DeltaModularIP.Shared.Tiers

end

/-! # Supplying every annulus and separator of the disk test -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Tiers

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular PairRepair Faces Carve Scenery

variable {E V F I J : Type} {m n k l h : ℕ} {a b : E → V} {H L : Set E}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F} {y : Fin (n+1) → V}
  {e : Fin (n+1) → E} {t : Bits F} {A B Z : Set V} {f : V → ℕ}

theorem caps :
    ∀ {E V F : Type} [Fintype E] [Fintype F] {m l : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {R A : ℕ → Set V} {f : V → ℕ} {S : Set E},
      Witness a b H p c d q → Stack a b H p c d q R A l →
      Height (Set.range p) R A (l+1) f → split a b H S (A (l+1)) (R (l+1)) →
      ∀ n j, 0 < n → n ≤ j → j ≤ l →
      ∃ (k : ℕ) (y : Fin (k+1) → V), Set.range y = Rings.ring f j ∧
        Surface.Band a b (Rings.outerEdges a b (H \ S) f j) p y
          (Rings.seams a b (H \ S) f n j) := caps_of before intermediate

theorem layers :
    ∀ {E V F : Type} [Fintype E] [Fintype F] {m l : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {R A : ℕ → Set V} {f : V → ℕ}
      {n : ℕ} {y : Fin (n+1) → V} {e : Fin (n+1) → E} {t : Bits F},
      Witness a b H p c d q → Injective p → Stack a b H p c d q R A l →
      Height (Set.range p) R A (l+1) f →
      Set.range y = R (l+1) → Page a b H p c d q y e t (A (l+1)) →
      ∀ j, 0 < j → j ≤ l →
      let L := H \ inside c d H t e
      Rings.Deep a b L f p y j l ∧ ∀ i, 0 < i → i < j →
        (Rings.ring f i).Nonempty ∧ Tied a b L (Rings.ring f i) := by
  intro E V F _ _ m l a b H p c d q R A f n y e t wit inj stack height eq pg j hj hi
  obtain ⟨sp,rest⟩ := divide pg
  rw [eq] at sp
  have all := intermediate stack height sp
  refine ⟨⟨?_,inj,fun i ↦ height.start _ (Set.mem_range_self _),?_,?_,?_,?_⟩,?_⟩
  · exact fun i h ↦ grade stack height i h.1
  · intro i
    have hi' : y i ∈ Rings.ring f (l+1) := by
      rw [height.equal _ (by omega) le_rfl,← eq]
      exact Set.mem_range_self _
    change f (y i) = _ at hi'
    omega
  · exact band wit pg (le_of_eq rest) (by simp)
  · exact fun i hj' hi' ↦ (all i (by omega) hi').2.1
  · exact fun i hj' hi' ↦ caps wit stack height sp j i hj hj' hi'
  exact fun i pos lt ↦ ⟨(all i pos (by omega)).1,(all i pos (by omega)).2.1⟩

end GroupOptimization.DeltaModularIP.Shared.Tiers

end

/-! # Transferring grid models on the two sides of a separator -/

namespace GroupOptimization.DeltaModularIP.Shared.Tiers

open WallGraph

theorem transfer :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Angular PairRepair Faces Carve Scenery in
    ∀ {E I V : Type} {k : ℕ} {a b : E → V} {H : Set E} {l r : I → V}
      {L : Set I} {A B : Set V}, Square a b H A k → A ⊆ B →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → Adj a b H x y → Adj l r L x y) →
      Square l r L B k := by
  rintro E I V k a b H l r L A B ⟨T,model,inside⟩ sub keep
  refine ⟨T,⟨model.live,model.apart,?_,?_⟩,fun i ↦ (inside i).trans sub⟩
  · intro i w flat
    apply model.tied i w
    intro x hx y hy adj
    by_cases eq : x = y
    · exact congrArg w eq
    exact flat x hx y hy (keep x (inside i hx) y (inside i hy) eq adj)
  intro e
  obtain ⟨x,hx,y,hy,adj⟩ := model.crosses e
  have ne : x ≠ y := fun eq ↦ Interior.ends_ne e (model.apart _ _ x hx (eq.symm ▸ hy))
  exact ⟨x,hx,y,hy,keep x (inside _ hx) y (inside _ hy) ne adj⟩

theorem width :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Angular PairRepair Faces Carve Scenery in
    ∀ {E V : Type} {k : ℕ} {G : Scene E V} {H S : Set E} {A B : Set V},
      H ⊆ G.graph → split G.a G.b H S A B →
      Square G.a G.b H A k → Square G.a G.b H (A ∪ B)ᶜ k → Torso.WideCut G S k := by
  intro E V k G H S A B sub split left right
  have inner : Square G.a G.b (G.graph ∩ S) A k := by
    apply transfer left Set.Subset.rfl
    rintro x hx y _ _ ⟨e,he,join⟩
    refine ⟨e,⟨sub he,split.2.1 ⟨he,?_⟩⟩,join⟩
    rcases join with ⟨h,_⟩ | ⟨_,h⟩
    · exact Or.inl (h.symm ▸ hx)
    exact Or.inr (h.symm ▸ hx)
  have outer : Square G.a G.b (G.graph ∩ Sᶜ) (A ∪ B)ᶜ k := by
    apply transfer right Set.Subset.rfl
    rintro x hx y _ _ ⟨e,he,join⟩
    refine ⟨e,⟨sub he,fun hs ↦ hx ?_⟩,join⟩
    obtain ⟨_,ha,hb⟩ := split.2.2 hs
    rcases join with ⟨h,_⟩ | ⟨_,h⟩
    · exact h ▸ ha
    exact h ▸ hb
  obtain ⟨L,modelL,_⟩ := inner
  obtain ⟨R,modelR,_⟩ := outer
  exact ⟨⟨L,modelL⟩,R,modelR⟩

end GroupOptimization.DeltaModularIP.Shared.Tiers

/-! # A cut with two grid witnesses and a nested disk presentation -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Tiers

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular PairRepair Faces Carve Scenery

variable {E V F I J : Type} {m n k l h : ℕ} {a b : E → V} {H L : Set E}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F} {y : Fin (n+1) → V}
  {e : Fin (n+1) → E} {t : Bits F} {A B Z : Set V} {f : V → ℕ}

theorem install :
    ∀ {E V F : Type} [Fintype E] [Fintype F] [Fintype V] {m l N k : ℕ}
      {G K : Scene E V} {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F}
      {R A : ℕ → Set V},
      total K = total G → K.a = G.a → K.b = G.b → K.graph ⊆ G.graph →
      K.rim ⊆ Set.range p → Injective p → Witness K.a K.b K.graph p c d q →
      Stack K.a K.b K.graph p c d q R A l → 2*N < l →
      Square K.a K.b K.graph (A (l+1)) k →
      Square K.a K.b K.graph (A (l+1) ∪ R (l+1))ᶜ k →
      ∃ S, Torso.WideCut G S k ∧ Rings.Placed (total G) S N := by
  intro E V F _ _ _ m l N k G K p c d q R A same aeq beq sub rim' inj wit stack size inn out
  obtain ⟨n,y,e,t,eq,pg⟩ := stack.pages (l+1) (by omega) le_rfl
  let S := inside c d K.graph t e
  have sp : split K.a K.b K.graph S (A (l+1)) (R (l+1)) := by
    rw [← eq]
    exact (divide pg).1
  obtain ⟨f,hf⟩ := assign stack.chain
  obtain ⟨deep,low⟩ := layers wit inj stack hf eq pg (N+1) (by omega) (by omega)
  refine ⟨S,?_,V,inferInstance,m,n,N+1,l,K,y,p,(closed y (A (l+1)))ᶜ,f,
    same.symm,border pg rim',order wit pg.row pg.col pg.sep 1,⟨rim',low,deep⟩,by omega,by omega⟩
  rw [aeq,beq] at sp inn out
  exact width sub sp inn out

end GroupOptimization.DeltaModularIP.Shared.Tiers

end

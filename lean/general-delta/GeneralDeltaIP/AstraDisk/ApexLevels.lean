import GeneralDeltaIP.AstraDisk.Uncontract

/-! # The ordinary induced network and the boundary list at level three n -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Scenery WallGraph
open scoped Classical

namespace Levels

variable {E V K : Type} {m n k : ℕ} {G : Scene E V} {S : Set E} {O : Set V}
    {f : V → ℕ} {o : V} {π : V → K} {g : Option (Grid.Vertex n) → K}
    {P : Fin (n+1) → Set K} {x : V} {i : Fin (n+1)}

variable {t : Fin (n+1) → V}

def clear (π : V → K) (g : Option (Grid.Vertex n) → K) (o : V)
    (t : Fin (n+1) → V) := {x | x ≠ o ∧ (π x ∈ range g → x ∈ range t)}

lemma Contracted.plain (h : Contracted G S O f o π g P) (d : Outside G S O f o n)
    (t : Fin (n+1) → V) : O ⊆ clear π g o t := by
  intro x m
  exact ⟨fun e ↦ d.apex (e ▸ m),fun y ↦ (disjoint_left.mp h.off ⟨x,m,rfl⟩ y).elim⟩

lemma Outside.route (d : Outside G S O f o n)
    (t : Fin (n+1) → V) : Terrace.Route G.a G.b
      (Terrace.induced G.a G.b G.graph (clear π g o t)) (clear π g o t) f := by
  refine ⟨fun _ m ↦ m.2,?_⟩
  intro e he
  by_cases m : e ∈ S
  · rw [Terrace.Step,(d.high e m).1,(d.high e m).2]
    omega
  exact d.step e ⟨he.1,m⟩ he.2.1.1 he.2.2.1

lemma Contracted.rows (h : Contracted G S O f o π g P) (d : Outside G S O f o n)
    (t : Fin (n+1) → V) : Terrace.Rows G.a G.b
      (Terrace.induced G.a G.b G.graph (clear π g o t)) (clear π g o t) f (3*(n+1)) := by
  intro i pos lt
  have sub := h.plain d t
  have eq : Terrace.slice (clear π g o t) f i = Terrace.slice O f i := by
    refine Subset.antisymm ?_ (fun _ m ↦ ⟨sub m.1,m.2⟩)
    intro x m
    refine ⟨?_,m.2⟩
    by_contra miss
    exact lt.ne (m.2.symm.trans (d.levels x miss))
  rw [eq]
  obtain ⟨ne,tied⟩ := d.rows i pos lt
  refine ⟨ne,Terrace.lift _ _ _ _ _ (fun _ m ↦ sub m.1) ?_⟩
  intro z flat
  apply tied z
  rintro x hx y hy ⟨e,he,k⟩
  exact flat x hx y hy ⟨e,he.1,k⟩

def border (O : Set V) (f : V → ℕ) (o : V) (n : ℕ) :=
  insert o (Terrace.slice O f (3*(n+1)))

lemma listBorder [Fintype V] (O : Set V) (f : V → ℕ) (o : V) (n : ℕ) :
    ∃ (k : ℕ) (p : Fin (k+1) → V), Injective p ∧ range p = border O f o n := by
  let T := border O f o n
  have live : Nonempty T := ⟨⟨o,.inl rfl⟩⟩
  let k := Fintype.card T - 1
  have eq : Fintype.card T = k+1 := (Nat.sub_add_cancel Fintype.card_pos).symm
  let e := (Fintype.equivFinOfCardEq eq).symm
  refine ⟨k,Subtype.val ∘ e,Subtype.val_injective.comp e.injective,
    Subset.antisymm (range_comp_subset_range _ _ |>.trans ?_) ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact x.property
  intro x m
  exact ⟨e.symm ⟨x,m⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩

lemma Outside.divide (d : Outside G S O f o n) {p : Fin (k+1) → V}
    (inj : Injective p) (eq : range p = border O f o n) :
    Divide G S p (O \ range p) := by
  have sub : insert o O ⊆ (O \ range p) ∪ range p := by
    rw [sdiff_union_self,eq]
    exact insert_subset (.inr (.inl rfl)) subset_union_left
  have no (z) (m : f z = 3*(n+1)) : z ∉ O \ range p :=
    fun l ↦ l.2 (eq.ge (.inr ⟨l.1,m⟩))
  refine ⟨d.edges,inj,fun i m ↦ m.2 (mem_range_self i),?_,?_,?_⟩
  · exact d.readings.trans ((insert_subset_insert (show Terrace.slice O f 0 ⊆ O
      from fun _ m ↦ m.1)).trans sub)
  · exact fun e m ↦ ⟨no _ (d.high e m).1,no _ (d.high e m).2⟩
  exact fun e m ↦ ⟨sub (d.low e m).1,sub (d.low e m).2⟩

end Levels

end GroupOptimization.GeneralDeltaIP.Astra.Disk

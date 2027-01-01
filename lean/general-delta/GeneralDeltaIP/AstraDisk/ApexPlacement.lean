import GeneralDeltaIP.AstraDisk.ApexPaths

/-! # The contracted apex grid gives the required rooted placement -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Scenery WallGraph
open scoped Classical

namespace Levels

variable {E V K : Type} {m n k : ℕ} {G : Scene E V} {S : Set E} {O : Set V}
    {f : V → ℕ} {o : V} {π : V → K} {g : Option (Grid.Vertex n) → K}
    {P : Fin (n+1) → Set K} {x : V} {i : Fin (n+1)}

lemma Contracted.margin (h : Contracted G S O f o π g P) (d : Outside G S O f o n)
    (t : Fin (n+1) → V) {p : Fin (k+1) → V} (eq : range p = border O f o n) :
    Terrace.Margin G S p ∅ (Terrace.induced G.a G.b G.graph (clear π g o t))
      (clear π g o t) f o (n+1) := by
  refine ⟨d.readings.trans (insert_subset_insert (fun _ m ↦ ⟨h.plain d t m.1,m.2⟩)),?_,?_⟩
  · intro i
    rcases eq.le (mem_range_self i) with h|h
    · rw [h,d.levels _ d.apex]
    exact h.2.ge
  intro e m
  rcases d.low e m.1 with ⟨x,y⟩
  rcases x with x|x
  · exact .inr (.inl x)
  rcases y with y|y
  · exact .inr (.inr y)
  exact .inl ⟨m.1.1,h.plain d t x,h.plain d t y⟩

lemma Contracted.placed (h : Contracted G S O f o π g P) (d : Outside G S O f o n)
    [Fintype V] : Terrace.Placed (total G) S n := by
  obtain ⟨t,r⟩ := h.arms d
  obtain ⟨k,p,inj,eq⟩ := listBorder O f o n
  let A := clear π g o t
  let H := Terrace.induced G.a G.b G.graph A
  refine ⟨V,inferInstance,k,G,p,_,H,A,f,o,t,branch π g,rfl,d.divide inj eq,
    fun _ m ↦ m.1,fun m ↦ m.1 rfl,d.route t,h.rows d t,h.margin d t eq,?_,
    h.model d,h.apex,fun i ↦ (r i).1,?_,?_,h.traffic d (fun i ↦ (r i).1) (fun i ↦ (r i).2)⟩
  · exact fun e m ↦ ⟨(d.high e m).1.ge,(d.high e m).2.ge⟩
  · intro j x m
    exact (d.levels x (fun l ↦ disjoint_left.mp h.off (mem_image_of_mem _ l)
      ⟨j,(show π x = g j from m).symm⟩)).ge
  rintro x ⟨hx,m⟩
  obtain ⟨j,b⟩ := mem_iUnion.mp m
  have z : x ∈ A := by
    rcases hx with ⟨e,he,rfl⟩|⟨e,he,rfl⟩
    · exact he.2.1
    exact he.2.2
  exact z.2 ⟨j,(show π x = g j from b).symm⟩

lemma Apex.finite [Fintype E] {W : Relations.Space E} (h : Apex m W S) :
    Paper.S3.Layered m W S := by
  obtain ⟨n,V,K,ft,G,O,f,o,π,g,P,rfl,rfl,d,h⟩ := h
  exact ⟨n,rfl,h.placed d⟩

end Levels

end GroupOptimization.GeneralDeltaIP.Astra.Disk

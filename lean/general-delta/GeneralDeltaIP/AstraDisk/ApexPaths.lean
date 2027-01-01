import GeneralDeltaIP.AstraDisk.ApexLevels

/-! # Distinct ordinary paths lifting to the upper levels -/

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

def support (π : V → K) (P : Fin (n+1) → Set K) (t : Fin (n+1) → V) (i : Fin (n+1)) :=
  insert (t i) (π ⁻¹' P i)

lemma Contracted.disjoint (h : Contracted G S O f o π g P)
    (ht : ∀ i, π (t i) = g (Terrace.top i)) :
    Pairwise fun i j ↦ Disjoint (support π P t i) (support π P t j) := by
  intro i j ne
  apply disjoint_left.mpr
  rintro x (rfl|m) (l|l)
  · have k := h.grid ((ht i).symm.trans ((congrArg π l).trans (ht j)))
    exact ne (congrArg Prod.fst (Option.some.inj k))
  · exact disjoint_left.mp (h.ordinary j) l ⟨_,(ht i).symm⟩
  · exact disjoint_left.mp (h.ordinary i) m ⟨_,(ht j).symm.trans (congrArg π l.symm)⟩
  exact disjoint_left.mp (h.paths ne) m l

lemma Contracted.traffic (h : Contracted G S O f o π g P) (d : Outside G S O f o n)
    (ht : ∀ i, π (t i) = g (Terrace.top i))
    (conn : ∀ i, Tied G.a G.b G.graph (support π P t i)) :
    Terrace.Traffic G.a G.b
      (Terrace.induced G.a G.b (Terrace.induced G.a G.b G.graph (clear π g o t))
        {x | 2*(n+1) ≤ f x}) (clear π g o t) f (range t) (n+1) := by
  have cut (i) : support π P t i ⊆ clear π g o t := by
    rintro x (rfl|m)
    · refine ⟨?_,fun _ ↦ mem_range_self _⟩
      intro e
      have eq := h.grid ((ht i).symm.trans ((congrArg π e).trans h.apex))
      contradiction
    have off : π x ∉ range g := fun l ↦ disjoint_left.mp (h.ordinary i) m l
    exact ⟨by rintro rfl; exact off ⟨_,h.apex.symm⟩,fun l ↦ (off l).elim⟩
  have high (i) : support π P t i ⊆ {x | 2*(n+1) ≤ f x} := by
    rintro x (rfl|m)
    · have no : t i ∉ O := fun l ↦ disjoint_left.mp h.off (mem_image_of_mem _ l) ⟨_,(ht i).symm⟩
      change 2*(n+1) ≤ f (t i)
      rw [d.levels _ no]
      omega
    exact h.upper _ _ m
  have inj : Injective (support π P t) := by
    intro i j e
    by_contra ne
    exact disjoint_left.mp (h.disjoint ht ne) (mem_insert ..) (e.le (mem_insert ..))
  refine ⟨range (support π P t),⟨?_,?_⟩,by rw [ncard_range_of_injective inj,Nat.card_fin]⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
    exact h.disjoint ht (fun eq ↦ ne (congrArg _ eq))
  rintro _ ⟨i,rfl⟩
  obtain ⟨x,m,l,k⟩ := h.start i
  refine ⟨(Terrace.restricted ..).mpr ?_,⟨x,⟨h.plain d t m,l⟩,.inr k⟩,
    t i,mem_range_self i,.inl rfl⟩
  exact Terrace.lift _ _ _ _ _ (high i) (Terrace.lift _ _ _ _ _ (cut i) (conn i))

end Levels

end GroupOptimization.GeneralDeltaIP.Astra.Disk

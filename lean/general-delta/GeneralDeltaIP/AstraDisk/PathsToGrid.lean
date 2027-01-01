import GeneralDeltaIP.AstraDisk.LastStep

/-! # Saturating all top vertices and assigning distinct ordinary paths -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Scenery WallGraph
open scoped Classical

namespace Levels

variable {E V K : Type} {m n k : ℕ} {G : Scene E V} {S : Set E} {O : Set V}
    {f : V → ℕ} {o : V} {π : V → K} {g : Option (Grid.Vertex n) → K}
    {P : Fin (n+1) → Set K} {x : V} {i : Fin (n+1)}


variable {R : Option (Grid.Vertex n) → Set V} {H : Set E}
    {p : Fin (m+1) → V} {t : Fin (n+1) → V} {B : Set V}

lemma routes [Fintype V] (h : Terrace.Layered G S p H {o}ᶜ f o t R)
    (a : Outside G S (plain R) f o n) :
    ∃ Y : Fin (n+1) → Set V, Pairwise (fun i j ↦ Disjoint (Y i) (Y j)) ∧
      ∀ i, RouteTo G R t f i (Y i) := by
  obtain ⟨P,⟨apart,m⟩,l⟩ := h.paths
  have inj : Injective t := by
    intro i j e
    have eq := h.grid.apart _ _ _ (h.tops i) (e.symm ▸ h.tops j)
    exact congrArg Prod.fst (Option.some.inj eq)
  obtain ⟨u,k⟩ := Linkage.saturate (range t) P apart (fun _ p ↦ (m _ p).2.2)
    (by rw [ncard_range_of_injective inj,Nat.card_fin]; exact l)
  let g (i) := u ⟨t i,mem_range_self _⟩
  have pick (i) : ∃ Y ⊆ (g i).val, RouteTo G R t f i Y := by
    obtain ⟨w,⟨x,⟨_,eq⟩,p⟩,_⟩ := m _ (g i).property
    exact trimRoute h a ((Terrace.restricted ..).mp w) p eq (k _)
  choose Y sub ok using pick
  refine ⟨Y,?_,ok⟩
  intro i j ne
  have diff : (g i).val ≠ (g j).val :=
    fun eq ↦ ne (inj (congrArg Subtype.val (u.injective (Subtype.ext eq))))
  exact (apart (g i).property (g j).property diff).mono (sub i) (sub j)

end Levels

end GroupOptimization.GeneralDeltaIP.Astra.Disk

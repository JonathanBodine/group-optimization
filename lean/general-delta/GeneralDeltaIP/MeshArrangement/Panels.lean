import GeneralDeltaIP.MeshArrangement.Turn
import GeneralDeltaIP.SpareColumn.Results
import GeneralDeltaIP.PanelInterior.Results

/-! # A family of pairwise disjoint rectangles with exterior return walks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open Relation DirectedPaths

variable {U I V : Type} {f : I → Dart V} {D : Digraph (State V)}
    {A B C : Set V} {x y z : State V} {R X : Finset V}
    {h w m n b c s k : ℕ} {M : Mesh f h w}
variable {P Q : Panel h w m n} {a t q : ℕ} {i j : Fin h} {u v : Fin w}

theorem arrangePanels {o l : ℕ} (M : Mesh f h w) (pos : 2 ≤ h)
    (wide : o + 79*(t*l) < w) (persist : Persistent f R (t*l))
    (fixed : FixedMesh M R (t*l) 78)
    (B : Fin t → Panel h w m n) (pad : ∀ i, (B i).Padded l)
    (aligned : ∀ i j, (B i).top = (B j).top)
    (apart : Pairwise fun i j ↦ Disjoint ((B i).strip M) ((B j).strip M))
    (before : ∀ i, (B i).left + n ≤ o) (deep : 4*(8*k)+2 ≤ m) (even : m % 2 = 0) :
    Arrangement f k l t := by
  refine ⟨n,fun i ↦ (B i).room M,fun i ↦ (B i).ports M,
    fun i j ne ↦ (apart ne).mono ((B i).within M) ((B j).within M),
    fun i ↦ panelInterior f M (B i) k deep even,?_⟩
  intro Y budget
  let Z := univ.biUnion Y
  have small : Z.card ≤ t*l := by
    calc
      Z.card ≤ ∑ i, (Y i).card := card_biUnion_le
      _ ≤ ∑ _i : Fin t, l := Finset.sum_le_sum (fun i _ ↦ budget i)
      _ = t*l := by simp
  obtain ⟨v,late,clean,p,hp,hq,safe⟩ := M.spare pos wide persist fixed small
  have lateCol (i) := (B i).off_strip M ((before i).trans late)
  have part (i) : Y i ⊆ Z := fun _ hx ↦ mem_biUnion.mpr ⟨i,mem_univ _,hx⟩
  have free (i) : Disjoint (M.line v) (Y i : Set V) :=
    clean.mono_right (Finset.coe_subset.mpr (part i))
  let bad (i) := univ.filter fun j ↦ ¬ Disjoint ((B j).strip M) (Y i : Set V)
  refine ⟨fun i ↦ insert i (bad i),M.foot pos v,p,fun i ↦ ?_,hp,hq,
    fun d i x hx h ↦ safe d x hx (part i h),
    fun d i ↦ (B i).entry M pos (pad i) (budget i) (free i) d,?_,?_⟩
  · have size : (bad i).card ≤ l :=
      (dirty_bound (fun j ↦ (B j).strip M) apart (Y i)).trans (budget i)
    exact (card_insert_le ..).trans (Nat.add_le_add_right size _)
  · intro d i
    apply M.getThrough pos (v := v) _ d
    exact fun _ hz ↦ ⟨fun hx ↦ Set.disjoint_left.mp (lateCol i) hz ((B i).within M hx),
      Set.disjoint_left.mp (free i) hz⟩
  intro i j ok x hx
  obtain ⟨ne,avoid⟩ := not_or.mp (mt mem_insert.mpr ok)
  have spare : Disjoint ((B j).strip M) (Y i : Set V) :=
    Classical.byContradiction fun hh ↦ avoid (mem_filter.mpr ⟨mem_univ _,hh⟩)
  refine ⟨?_,(B i).turn (B j) M pos (pad i) (budget i) (free i) (aligned j i)
    (apart ne) spare hx⟩
  rintro d rfl
  exact Set.disjoint_left.mp (lateCol j) (M.foot_mem pos v d) ((B j).within M hx)

end GroupOptimization.GeneralDeltaIP.Flow

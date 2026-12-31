import GeneralDeltaIP.RepairUniform.Results
import GeneralDeltaIP.RepairTriple.Results

/-! # Controlling a table by its largest three-list witness -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

theorem write_witness [Fintype E] [Fintype M]
    (read : Three (T.map (marks E M)) Set.univ)
    (rank : finrank (ZMod 2) (T.map (marks E M)) = finrank (ZMod 2) T) :
    Three T (output E M) := by
  have dim := finrank_map_add_finrank_inf_ker T (marks E M)
  have ker : T ⊓ LinearMap.ker (marks E M) = ⊥ := by
    rw [← Submodule.finrank_eq_zero]
    exact Nat.add_left_cancel (dim.trans (rank.symm.trans (Nat.add_zero _).symm))
  obtain ⟨B,apart,info⟩ := read
  refine ⟨fun i ↦ Sum.inr '' B i,?_,?_⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,eq⟩
    exact Set.disjoint_left.mp (apart ne) ha ((Sum.inr.inj eq) ▸ hb)
  intro i
  refine ⟨Set.image_subset_range _ _,?_⟩
  intro x hx hz
  have zero : marks E M x = 0 := (info i).2 _ (Submodule.mem_map_of_mem hx)
    (fun a ha ↦ hz _ ⟨a,ha,rfl⟩)
  have mem : x ∈ T ⊓ LinearMap.ker (marks E M) := ⟨hx,LinearMap.mem_ker.mpr zero⟩
  rwa [ker,Submodule.mem_bot] at mem

theorem tableConverse : TableConverse := by
  intro E M _ _ T n limit B _ base
  choose! f mem unit using (onUnits T B).mp base.2
  have idn : IdentityRows T B f := ⟨base,fun i hi ↦ ⟨mem i hi,unit i hi⟩⟩
  have low (D : Set (E ⊕ M)) (sub : D ⊆ B)
      (tr : Triple (marks E M ∘ f) D Set.univ) : D.ncard ≤ n := by
    obtain ⟨eq,sq⟩ := rowsSection T B f idn D sub
    have three : Three (rows f D) (output E M) := by
      apply write_witness
      · rw [map_rows]
        exact tr.1
      rw [map_rows,tr.2,sq.2]
    rw [← sq.2]
    exact limit _ ⟨_,eq⟩ three
  obtain ⟨F,r,edit⟩ := fourCost _ B n low
  refine ⟨F,r,?_⟩
  intro i hi x rel
  have eq := base.1.agree rel.1 (mem i hi) (fun j hj ↦
    (rel.2 j hj).trans (unit i hi j hj).symm)
  rw [eq]
  exact edit i hi

theorem repairedTables : RepairedTables := by
  intro E M _ _ T k fixed
  rw [show 12*k = 4*(3*k) by omega]
  exact tableConverse T _ (boundPinned T k (converse T k fixed))

end GroupOptimization.GeneralDeltaIP.PairRepair

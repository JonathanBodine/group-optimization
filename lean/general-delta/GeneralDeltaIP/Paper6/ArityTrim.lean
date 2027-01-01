import GeneralDeltaIP.Paper6.ArityTag

/-! # Removing an anchor from a first-pass cell -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

open Finset Matrix Module Binary Function Block
open S2.PivotSearch
open scoped Classical

variable {E : Type} {U : Rows E} {K D : Set E} {p q : E → E}

def Redundant (U : Rows E) (K : Set E) :=
  ∀ x ∈ U, One K (support x) → ∀ i ∈ K, x i = 0

theorem Upper.whole (h : Upper U K q p) (j : E) : Whole q (fiber p j) :=
  fun _ _ eq mem ↦ (h.coarse eq).symm.trans mem

theorem Upper.first (h : Upper U K q p) {j : E} (hit : ¬ Disjoint K (fiber p j)) :
    ∃ i, fiber p j = fiber q (q i) ∧ i ∈ K := by
  have same := (h.keep j).resolve_right (fun pos ↦ hit pos.1)
  obtain ⟨i,hi,hj⟩ := Set.not_disjoint_iff.mp hit
  exact ⟨i,same.cell (h.whole j) hj,hi⟩

variable [Fintype E]

theorem rank_read {A B : Set E}
    (h : ∀ x ∈ U, (∀ i ∈ A, x i = 0) → ∀ i ∈ B, x i = 0) :
    finrank F (project U B) ≤ finrank F (project U A) := by
  have sub : U ⊓ LinearMap.ker (restrictCoords F A) ≤ U ⊓ LinearMap.ker (restrictCoords F B) := by
    rintro x ⟨hx,zero⟩
    refine ⟨hx,LinearMap.mem_ker.mpr (funext fun i ↦ h x hx ?_ _ i.property)⟩
    exact fun j hj ↦ congrFun (LinearMap.mem_ker.mp zero) ⟨j,hj⟩
  have a := finrank_map_add_finrank_inf_ker U (restrictCoords F A)
  have b := finrank_map_add_finrank_inf_ker U (restrictCoords F B)
  have := Submodule.finrank_mono sub
  unfold project
  omega

theorem Redundant.trim (h : Redundant U K) (one : One K D) :
    cutOrder U (D \ K) ≤ cutOrder U D := by
  have outside : finrank F (project U (D \ K)ᶜ) ≤ finrank F (project U Dᶜ) := by
    apply rank_read
    intro x hx z i hi
    by_cases hd : i ∈ D
    · have sub : support x ⊆ D := fun j hj ↦ by_contra fun ne ↦ hj (z j ne)
      have small : One K (support x) :=
        fun _ hp _ hq ↦ one ⟨hp.1,sub hp.2⟩ ⟨hq.1,sub hq.2⟩
      exact h x hx small i (by_contra fun ne ↦ hi ⟨hd,ne⟩)
    exact z i hd
  rw [cutOrder,cutOrder]
  exact Nat.sub_le_sub_right (Nat.add_le_add
    (rank_read (A := D) (B := D \ K) fun _ _ zero _ mem ↦ zero _ mem.1) outside) _

theorem Upper.physical (h : Upper U K q p) (a : Anchors U K)
    (red : Redundant U K) (reg : Regular U) (j : E) :
    let S := fiber p j \ K
    cutOrder U S ≤ 2 ∧ PortChart.tagged (sectionSpace U S) (project U S) := by
  by_cases dis : Disjoint K (fiber p j)
  · have eq : fiber p j \ K = fiber p j := Set.Subset.antisymm Set.diff_subset (fun _ hi ↦ ⟨hi,Set.disjoint_left.mp dis.symm hi⟩)
    dsimp only
    rw [eq]
    exact ⟨h.thin j,h.lower.tagged a reg (h.whole j) dis (h.thin j)⟩
  obtain ⟨i,eq,_⟩ := h.first dis
  dsimp only
  rw [eq]
  have small := (red.trim (h.lower.anchor (q i))).trans (h.lower.thin (q i))
  exact ⟨small.trans (by decide),tagged_small reg small⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

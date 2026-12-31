import GeneralDeltaChallenges.CellEdges
import GeneralDeltaIP.Pair.Cells
import GeneralDeltaIP.Binary.Duality

/-! # Incidence columns for a cell with one private test

Pick one column detected by the test. Differences from it lie in the
domain. Their public readings are zero or pairs, and at most two of
the pairs are nonempty. A common endpoint makes each difference into
a singleton when added to that endpoint.
-/

namespace GroupOptimization.GeneralDeltaIP.Pair

open Binary Function Module
open scoped Classical

variable {ι V : Type} [Fintype ι] [Fintype V]

private theorem one_test (A : Submodule (ZMod 2) (ι → ZMod 2))
    (dim : Fintype.card ι ≤ finrank (ZMod 2) A + 1) :
    ∃ r : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2, A = LinearMap.ker r := by
  by_cases trivial : dual A = ⊥
  · refine ⟨0,?_⟩
    rw [← dual_dual A,trivial]
    ext x
    simp [mem_dual]
  obtain ⟨z,hz,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot trivial
  have basis : Submodule.span (ZMod 2) {z} = dual A := by
    have le := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz)
    apply Submodule.eq_of_le_of_finrank_le le
    rw [finrank_span_singleton ne,finrank_dual]
    omega
  refine ⟨dotProductBilin (ZMod 2) (ZMod 2) z,?_⟩
  rw [← dual_dual A]
  ext x
  rw [mem_dual,LinearMap.mem_ker]
  change _ ↔ z ⬝ᵥ x = 0
  refine ⟨fun h ↦ h _ hz, fun hx y hy ↦ ?_⟩
  rw [← basis] at hy
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [smul_dotProduct,hx,smul_zero]

private theorem pair_size {x : V → ZMod 2} {W : Set V} (small : Nat.card W ≤ 3)
    (even : ∑ v, x v = 0) (inside : support x ⊆ W) (ne : x ≠ 0) :
    (support x).ncard = 2 := by
  have bound := Set.ncard_le_ncard inside
  rw [← Nat.card_coe_set_eq] at bound ⊢
  have le := support_le_two even (bound.trans small)
  have pos : 0 < Nat.card (support x) := by
    obtain ⟨v,hv⟩ := Function.ne_iff.mp ne
    rw [Nat.card_coe_set_eq]
    exact (Set.ncard_pos (support x).toFinite).mpr ⟨v,hv⟩
  rw [sum_eq_support_card] at even
  by_contra bad
  rw [show Nat.card (support x) = 1 by omega] at even
  simp at even

private theorem common_vertex {W : Set V} (small : Nat.card W ≤ 3)
    (size : Fintype.card ι ≤ 3) (i : ι) (P : ι → Prop) (S : ι → Set V)
    (active : ∃ a, P a) (facts : ∀ a, P a → a ≠ i ∧ S a ⊆ W ∧ (S a).ncard = 2) :
    ∃ v, ∀ a, P a → v ∈ S a := by
  obtain ⟨a,pa⟩ := active
  obtain ⟨ai,sa,ca⟩ := facts a pa
  by_cases other : ∃ b, P b ∧ b ≠ a
  · obtain ⟨b,pb,ba⟩ := other
    obtain ⟨bi,sb,cb⟩ := facts b pb
    have bound := Set.ncard_le_ncard (Set.union_subset sa sb)
    rw [Nat.card_coe_set_eq] at small
    have sum := Set.ncard_union_add_ncard_inter (S a) (S b)
    have pos : 0 < (S a ∩ S b).ncard := by omega
    obtain ⟨v,va,vb⟩ := (Set.ncard_pos (S a ∩ S b).toFinite).mp pos
    refine ⟨v,fun c pc ↦ ?_⟩
    by_cases ca' : c = a
    · exact ca'.symm ▸ va
    by_cases cb' : c = b
    · exact cb'.symm ▸ vb
    have ci := (facts c pc).1
    have impossible := (Finset.card_le_univ ({c,b,a,i} : Finset ι)).trans size
    simp [ca',cb',ci,ba,bi,ai] at impossible
  obtain ⟨v,hv⟩ := (Set.ncard_pos (S a).toFinite).mp (by omega)
  exact ⟨v,fun b pb ↦ (show b = a from Classical.byContradiction fun ne ↦
    other ⟨b,pb,ne⟩).symm ▸ hv⟩

private theorem cancel_endpoint {x : V → ZMod 2} {v : V}
    (weight : (support x).ncard = 2) (hit : v ∈ support x) :
    Nat.card (support (x + Pi.single v 1)) ≤ 1 := by
  have one : x v = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hit
  have sub : support (x + Pi.single v 1) ⊆ support x \ {v} := by
    intro u hu
    by_cases eq : u = v
    · subst u
      exact (hu (by simp [one]; decide)).elim
    exact ⟨by simpa [mem_support,eq] using hu,eq⟩
  rw [Nat.card_coe_set_eq]
  exact (Set.ncard_le_ncard sub).trans (by rw [Set.ncard_sdiff_singleton_of_mem hit,weight])

private theorem shift {W : Set V} (small : Nat.card W ≤ 3) (size : Fintype.card ι ≤ 3)
    (i : ι) (active : ι → Prop) (x : ι → V → ZMod 2) (base : x i = 0)
    (read : ∀ j, active j → (∑ v, x j v) = 0 ∧ support (x j) ⊆ W) :
    ∃ p : V → ZMod 2, ∀ j, active j → Nat.card (support (x j + p)) ≤ 1 := by
  let P := fun j ↦ active j ∧ x j ≠ 0
  by_cases any : ∃ j, P j
  · have facts (j) (hj : P j) : j ≠ i ∧ support (x j) ⊆ W ∧ (support (x j)).ncard = 2 := by
      obtain ⟨even,inside⟩ := read j hj.1
      exact ⟨fun eq ↦ hj.2 (eq.symm ▸ base),inside,pair_size small even inside hj.2⟩
    obtain ⟨v,hv⟩ := common_vertex small size i P (fun j ↦ support (x j)) any facts
    refine ⟨Pi.single v 1, fun j hj ↦ ?_⟩
    by_cases zero : x j = 0
    · have sub : support (Pi.single v (1 : ZMod 2)) ⊆ ({v} : Set V) := by
        intro u hu
        exact Classical.byContradiction fun ne ↦ hu (Pi.single_eq_of_ne ne _)
      rw [zero,zero_add,Nat.card_coe_set_eq]
      exact (Set.ncard_le_ncard sub).trans (by simp)
    exact cancel_endpoint (facts j ⟨hj,zero⟩).2.2 (hv j ⟨hj,zero⟩)
  refine ⟨0,fun j hj ↦ ?_⟩
  have zero : x j = 0 := Classical.byContradiction fun ne ↦ any ⟨j,hj,ne⟩
  simp [zero]

theorem localEdges : LocalEdges := by
  intro ι V _ _ A f W size dim small even inside
  obtain ⟨r,ha⟩ := one_test A dim
  let e : ι → ι → ZMod 2 := fun i ↦ Pi.single i 1
  have free (i) (hi : r (e i) = 0) : Nat.card (support (f (e i))) ≤ 2 := by
    have mem : e i ∈ A := ha.symm ▸ LinearMap.mem_ker.mpr hi
    refine support_le_two (even _ mem) (le_trans ?_ small)
    rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard (inside _ mem)
  by_cases all : ∀ i, r (e i) = 0
  · refine ⟨r,f,ha,fun _ _ ↦ rfl,fun i ↦ ?_⟩
    rw [ite_eq_left (all i),add_zero]
    exact free i (all i)
  obtain ⟨i,hi⟩ := not_forall.mp all
  have one := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1)
  let x := fun j ↦ f (e j - e i)
  obtain ⟨p,hp⟩ := shift small size i (fun j ↦ r (e j) ≠ 0) x
    (by simp [x]) (by
      intro j hj
      have mem : e j - e i ∈ A := by
        rw [ha,LinearMap.mem_ker,map_sub,one _ hj,one _ hi,sub_self]
      exact ⟨even _ mem,inside _ mem⟩)
  let g := f + r.smulRight (p - f (e i))
  have eval (y) : g y = f y + r y • (p - f (e i)) := rfl
  refine ⟨r,g,ha,?_,fun j ↦ ?_⟩
  · intro y hy
    rw [ha,LinearMap.mem_ker] at hy
    rw [eval,hy,zero_smul,add_zero]
  by_cases zero : r (e j) = 0
  · rw [ite_eq_left zero,eval,zero,zero_smul,add_zero,add_zero]
    exact free j zero
  have eq : g (e j) = x j + p := by
    rw [eval,one _ zero,one_smul]
    unfold x
    rw [map_sub]
    abel
  rw [ite_eq_right zero,eq]
  exact Nat.add_le_add_right (hp j zero) 1

end GroupOptimization.GeneralDeltaIP.Pair

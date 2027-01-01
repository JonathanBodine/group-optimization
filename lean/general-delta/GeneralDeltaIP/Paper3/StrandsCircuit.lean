import GeneralDeltaIP.Paper3.StrandsTall

/-!
# From dual cocircuits to a sparse circuit avoiding a mark
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Strand

open Function Rank
open scoped Classical


variable {E : Type}

structure Circuit (U : Rank E) (C : Set E) : Prop where
  dep : rk U C < C.ncard
  minimal : ∀ S, S ⊂ C → rk U S = S.ncard

def nullity (U : Rank E) (X : Set E) := X.ncard - U.rk X
def overlap (U : Rank E) (S T : Set E) := U.rk S + U.rk T - U.rk (S ∪ T)

variable [Fintype E] {U : Rank E} {C X G : Set E} {e : E}

omit [Fintype E] in
theorem Circuit.nonempty (h : Circuit U C) : C.Nonempty := by
  rcases C.eq_empty_or_nonempty with rfl | ne
  · have := h.dep
    rw [Set.ncard_empty] at this
    omega
  exact ne

theorem Circuit.card_eq (h : Circuit U C) : C.ncard = rk U C + 1 := by
  obtain ⟨i,hi⟩ := h.nonempty
  have strict : C \ {i} ⊂ C := ⟨Set.sdiff_subset,fun le ↦ (le hi).2 rfl⟩
  have bound := Rank.mono U strict.1
  rw [h.minimal _ strict,Set.ncard_sdiff_singleton_of_mem hi] at bound
  have := h.dep
  omega

theorem Circuit.nullity_eq (h : Circuit U C) : nullity U C = 1 := by
  unfold nullity
  rw [h.card_eq]
  omega

theorem Circuit.nullity_insert (h : Circuit U C) (e : E) :
    1 ≤ nullity U (insert e C) ∧ nullity U (insert e C) ≤ 2 := by
  by_cases hit : e ∈ C
  · rw [Set.insert_eq_of_mem hit,h.nullity_eq]
    omega
  have lo := Rank.mono U (Set.subset_insert e C)
  have hi := Rank.add U {e} C
  have one := Rank.card U {e}
  rw [Set.singleton_union] at hi
  rw [Set.ncard_singleton] at one
  unfold nullity
  rw [Set.ncard_insert_of_notMem hit,h.card_eq]
  omega

theorem nullity_dual_rank (U : Rank E) (sub : X ⊆ G) :
    nullity U X + rk (dual U G) (G \ X) = rk (dual U G) G := by
  have a := dual_inside U (Set.sdiff_subset : G \ X ⊆ G)
  rw [show G \ (G \ X) = X by ext i; have := @sub i; simp; tauto] at a
  have := dual_total U G
  have := Set.ncard_sdiff_add_ncard_of_subset sub
  have := U.card X
  unfold nullity
  omega

theorem dual_overlap (U : Rank E) (sub : X ⊆ G) :
    overlap U X (G \ X) + nullity U X = rk (dual U G) X := by
  have a := dual_inside U sub
  have b := U.add X (G \ X)
  unfold overlap nullity
  rw [Set.union_sdiff_cancel sub] at b ⊢
  have := U.card X
  omega

theorem circuit_dual (co : Cocut (dual U G) Set.univ C) :
    C ⊆ G ∧ Circuit U C := by
  let P := dual U G
  have agree (X) : P.rk (G \ X) = P.rk (Set.univ \ X) := by
    simpa only [P,show G ∩ (Set.univ \ X) = G \ X by ext; simp] using
      dual_ground U G (Set.univ \ X)
  have sub : C ⊆ G := by
    intro i hi
    by_contra off
    have loop : P.rk {i} = 0 := by
      rw [← dual_ground U G {i},show G ∩ {i} = ∅ by ext j; simp; grind,empty_rank]
    have live : i ∈ hull P ∅ := by
      change P.rk (insert i ∅) = P.rk ∅
      rw [show insert i (∅ : Set E) = {i} by ext; simp,loop,empty_rank]
    exact (co.flat.contains_hull (Set.empty_subset _) live).2 hi
  have total : P.rk G = P.rk Set.univ := by
    simpa [P] using dual_ground U G Set.univ
  have dim := co.rank
  have eq := nullity_dual_rank U sub
  rw [agree,total] at eq
  refine ⟨sub,?_,?_⟩
  · unfold nullity at eq
    unfold P at eq
    omega
  intro X strict
  obtain ⟨i,hi,out⟩ := Set.not_subset.mp strict.2
  have inc : Set.univ \ C ⊆ Set.univ \ X := fun j hj ↦ ⟨hj.1,fun h ↦ hj.2 (strict.1 h)⟩
  have lt : P.rk (Set.univ \ C) < P.rk (Set.univ \ X) := by
    refine lt_of_le_of_ne (P.mono inc) ?_
    intro same
    have ins := Set.insert_subset (show i ∈ Set.univ \ X from ⟨Set.mem_univ i,out⟩) inc
    have mem : i ∈ hull P (Set.univ \ C) := le_antisymm
      ((P.mono ins).trans_eq same.symm) (P.mono (Set.subset_insert _ _))
    exact (co.flat.contains_hull Set.Subset.rfl mem).2 hi
  have eq' := nullity_dual_rank U (strict.1.trans sub)
  rw [agree,total] at eq'
  have := U.card X
  unfold nullity at eq'
  unfold P at eq' lt
  omega

def SelectCircuit (n q k : ℕ) :=
  ∃ r : ℕ, ∀ {E : Type} [Fintype E] (U : Rank E) (G : Set E) (e : E),
    ClassOn n q U G → e ∈ G → r ≤ nullity U G →
    ∃ C ⊆ G, Circuit U C ∧ e ∉ C ∧ nullity U (insert e C) ≤ 2 ∧
      k * overlap U (insert e C) (G \ insert e C) ≤ nullity U G

theorem selectCircuit {n q k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) : SelectCircuit n q k := by
  obtain ⟨r,small⟩ := smallCocircuit (q := q) n k hn hk
  refine ⟨r+1,?_⟩
  intro E _ U G e excluded mem big
  let P := dual U G
  let V := center P {e}
  have total : V.rk Set.univ + P.rk {e} = nullity U G := by
    have h := dual_total U G
    have h' : P.rk G = P.rk Set.univ := by
      simpa [P] using dual_ground U G Set.univ
    rw [center_inside P (Set.subset_univ {e}),← h']
    unfold nullity P
    omega
  have one := P.one e
  have flat : Flat V Set.univ :=
    Set.Subset.antisymm (Set.subset_univ _) (sub_hull V Set.univ)
  obtain ⟨C,cut,le⟩ := small V Set.univ (excluded.2.pin _) flat (by omega)
  obtain ⟨lift,off⟩ := cut.unpin (Set.subset_univ _)
  obtain ⟨sub,h⟩ := circuit_dual lift
  refine ⟨C,sub,h,fun hit ↦ (off hit).2 rfl,(h.nullity_insert e).2,?_⟩
  have pin : V.rk C + P.rk {e} = P.rk (insert e C) := by rw [pin_rank,Set.union_singleton]
  have price := dual_overlap U (Set.insert_subset mem sub)
  change _ + _ = P.rk _ at price
  have := (h.nullity_insert e).1
  exact (Nat.mul_le_mul_left k (show overlap U (insert e C) (G \ insert e C) ≤ V.rk C by
    omega)).trans (le.trans (by omega))

end Strand

end GroupOptimization.GeneralDeltaIP.Paper.S3

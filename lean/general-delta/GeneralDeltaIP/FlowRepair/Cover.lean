import GeneralDeltaIP.FlowRepair.Expand
import GeneralDeltaIP.FlowRepair.Fill

/-! # A single cheap family of moves surviving deletion and avoiding reserved tables -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix
open scoped Classical
open FlowPrivate Terminals ResiduePatterns

variable {G : Type} [AddCommGroup G] {r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {t : ℚ}

open GainGraphs PackingTransversals WallAccess

private theorem pooled_cost {I : Type} [Fintype I] (w : E → ℚ) (nonneg : ∀ u, 0 ≤ w u)
    (A : I → Finset (E × Bool)) (U : Finset E)
    (sub : ∀ u ∈ U, ∃ i b, (u,b) ∈ A i)
    (bound : ∀ i, (Fintype.card I : ℚ) * ∑ j ∈ A i, w j.1 ≤ t)
    (pos : 0 < Fintype.card I) : ∑ u ∈ U, w u ≤ t := by
  let f (u : E) (a : E × Bool) := if u = a.1 then w a.1 else 0
  have nn (u) (a) : 0 ≤ f u a := by unfold f; split <;> simp [nonneg]
  have le : ∑ u ∈ U, w u ≤ ∑ i, ∑ j ∈ A i, w j.1 := by
    calc
      _ ≤ ∑ u ∈ U, ∑ i, ∑ j ∈ A i, f u j := by
        apply sum_le_sum
        intro u hu
        obtain ⟨i,b,hb⟩ := sub u hu
        have le := single_le_sum (s := univ) (f := fun k ↦ ∑ a ∈ A k, f u a)
          (fun _ _ ↦ sum_nonneg fun _ _ ↦ nn ..) (mem_univ i)
        exact le_trans (by simpa [f] using single_le_sum (f := f u) (fun _ _ ↦ nn ..) hb) le
      _ ≤ _ := by
        rw [sum_comm]
        apply sum_le_sum
        intro i _
        rw [sum_comm]
        apply sum_le_sum
        intro j _
        simp [f]
        split <;> simp [nonneg]
  apply le_of_mul_le_mul_left _ (show (0 : ℚ) < Fintype.card I by exact_mod_cast pos)
  apply le_trans (mul_le_mul_of_nonneg_left le (by positivity))
  rw [mul_sum]
  simpa using sum_le_sum (s := univ) (fun i _ ↦ bound i)

variable [Fintype G]

def Reserve.blocked (P : J.Reserve t) : Finset (State (Fin J.n)) :=
  both (P.S.biUnion fun i ↦ univ.biUnion fun k ↦
    ((J.A i k).map Prod.fst).toFinset)

theorem Reserve.blocked_size (P : J.Reserve t) :
    P.blocked.card ≤ 6 * Fintype.card G ^ 2 := by
  have le (i : Fin J.s) :
      (univ.biUnion fun k ↦ ((J.A i k).map Prod.fst).toFinset).card ≤ 3 := by
    refine le_trans card_biUnion_le ?_
    apply le_trans (b := ∑ _k : Fin 3, 1)
    · apply sum_le_sum
      intro k _
      cases J.A i k <;> simp
    simp
  unfold blocked both
  rw [card_product,card_univ,Fintype.card_bool]
  have lt := card_biUnion_le.trans (sum_le_sum (s := P.S) (fun i _ ↦ le i))
  simp at lt
  have := P.bound
  omega

theorem Reserve.blocked_hit (P : J.Reserve t) {a : E × Bool} (ha : R.table a.1 ∈ P.S) :
    R.graph.tail a ∈ P.blocked := by
  refine mem_product.mpr ⟨mem_biUnion.mpr ⟨_,ha,?_⟩,mem_univ _⟩
  obtain ⟨u,_|_⟩ := a
  · exact mem_biUnion.mpr ⟨R.minus u,mem_univ _,by simp [Roots.graph,gainLift,mate,R.atMinus]⟩
  exact mem_biUnion.mpr ⟨R.plus u,mem_univ _,by simp [Roots.graph,gainLift,R.atPlus]⟩

variable [Fintype E] [Fintype (AddSubgroup G)]

def Robust (R : J.Roots E) (t : ℚ) (c : ℕ) (H : AddSubgroup G) : Prop :=
  ∃ S : Finset (E × Bool), (Fintype.card (AddSubgroup G) : ℚ) * ∑ j ∈ S, (R.w j.1 : ℚ) ≤ t ∧
    ∀ X : Finset (State (Fin J.n)), X.card ≤ c →
      ∃ C : SimpleCycle R.graph, C.gain ∉ H ∧ Disjoint C.verts X ∧ ∀ j ∈ C.arcs, j ∈ S

theorem Reserve.pool (P : J.Reserve t) {d : ℕ} (h : J.Ready r) (pos : 0 < t)
    (rob : ∀ H : AddSubgroup G, P.H ≤ H → H ≠ ⊤ →
      Robust R t (2*d + 6 * Fintype.card G ^ 2) H) :
    ∃ U : Finset E, (∑ u ∈ U, (R.w u : ℚ)) ≤ t ∧ (∀ u ∈ U, R.table u ∉ P.S) ∧
      ∀ H : AddSubgroup G, P.H ≤ H → H ≠ ⊤ → ∀ X : Finset J.Wide, X.card ≤ d →
        ∃ C : SimpleCycle R.graph, C.gain ∉ H ∧ Disjoint C.verts (both (X.image J.site)) ∧
          ∀ j ∈ C.arcs, j.1 ∈ U := by
  have pick (H : AddSubgroup G) :
      ∃ S : Finset (E × Bool), (Fintype.card (AddSubgroup G) : ℚ) * ∑ j ∈ S, (R.w j.1 : ℚ) ≤ t ∧
        (P.H ≤ H ∧ H ≠ ⊤ → ∀ X : Finset (State (Fin J.n)),
          X.card ≤ 2*d + 6 * Fintype.card G ^ 2 →
          ∃ C : SimpleCycle R.graph, C.gain ∉ H ∧ Disjoint C.verts X ∧ ∀ j ∈ C.arcs, j ∈ S) := by
    by_cases e : P.H ≤ H ∧ H ≠ ⊤
    · obtain ⟨S,cheap,ok⟩ := rob H e.1 e.2
      exact ⟨S,cheap,fun _ ↦ ok⟩
    exact ⟨∅,by simp [pos.le],fun hh ↦ (e hh).elim⟩
  choose S cheap ok using pick
  let U := univ.filter fun u ↦ R.table u ∉ P.S ∧ ∃ H b, (u,b) ∈ S H
  refine ⟨U,pooled_cost _ (fun u ↦ by exact_mod_cast weight_nonneg h (R.table u) (R.item u))
    S U (fun _ hu ↦ (mem_filter.mp hu).2.2) cheap Fintype.card_pos,
    fun _ hu ↦ (mem_filter.mp hu).2.1,?_⟩
  intro H sub proper X size
  have small : (both (X.image J.site) ∪ P.blocked).card ≤ 2*d + 6 * Fintype.card G ^ 2 := by
    refine (card_union_le ..).trans (Nat.add_le_add ?_ P.blocked_size)
    rw [both,card_product,card_univ,Fintype.card_bool,mul_comm]
    exact Nat.mul_le_mul_left _ (card_image_le.trans size)
  obtain ⟨C,g,free,use⟩ := ok H ⟨sub,proper⟩ _ small
  refine ⟨C,g,disjoint_union_right.mp free |>.1,?_⟩
  intro j hj
  refine mem_filter.mpr ⟨mem_univ _,?_,H,j.2,use j hj⟩
  intro hit
  exact disjoint_left.mp free ((cycle_visit C).mp (tail_mem_verts _ hj))
    (mem_union_right _ (P.blocked_hit hit))

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

import GroupOptimization.GroupConstrainedIP.Lemmas.LayerLabels

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical
open Ports Potentials Finset

variable {G : Type} [AddCommGroup G] [Fintype G] {n e k : ℕ}

/-- Lemma 6.2 (Bounded change of potentials). From any ordinary optimum, an optimal
potential of the prescribed label, when attainable, is within m − 1 in every coordinate. -/
theorem boundedChangeOfPotentials :
    ∀ (P : TableGraph G n e k) (a : Fin n), GraphProblem P (.inr a) →
      let F := Ordinary P (.inr a)
      ∀ φ₀ X, F φ₀ X → (∀ ψ Y, F ψ Y → P.cost X ≤ P.cost Y) →
        (∃ ψ Y, F ψ Y ∧ totalLabel P Y = P.target) →
        ∃ φ Z, F φ Z ∧ totalLabel P Z = P.target ∧
          (∀ ψ Y, F ψ Y → totalLabel P Y = P.target → P.cost Z ≤ P.cost Y) ∧
          ∀ i, (φ i - φ₀ i).natAbs ≤ Fintype.card G - 1 := by
  intro P a hp F x X hx hm hfeas
  let S : Set ℚ := {c | ∃ y Y, F y Y ∧ totalLabel P Y = P.target ∧ P.cost Y = c}
  let J := ∀ j, Fin (P.table j).size
  let score (p : Vec ℤ e × J) :=
    evaluate P.price.val p.1 + ∑ j, ((P.table j).row (p.2 j)).c
  have hf : S.Finite := by
    refine (((Set.finite_Icc P.lo P.hi).prod (Set.finite_univ (α := J))).image score).subset ?_
    rintro c ⟨y,Y,hy,_,rfl⟩
    choose r hr using hy.2.2.2
    refine ⟨(Y.x,r),⟨⟨hy.2.1,hy.2.2.1⟩,Set.mem_univ _⟩,?_⟩
    simp only [score,TableGraph.cost,hr]
  have hn : S.Nonempty := by
    obtain ⟨y,Y,hy,ht⟩ := hfeas
    exact ⟨P.cost Y,y,Y,hy,ht,rfl⟩
  obtain ⟨c,⟨y,Y,hy,ht,rfl⟩,hle⟩ := Set.exists_min_image S id hf hn
  obtain ⟨z,Z,hz,hg,hc,hd⟩ := Potentials.compress hp hx hm hy ht
  exact ⟨z,Z,hz,hg,fun v V hv hh ↦ hc.trans (hle _ ⟨v,V,hv,hh,rfl⟩),hd⟩

/-- Section 6.2. Arc cost plus independent trace minima. -/
def potentialCost (P : TableGraph G n e k) (φ : Vec ℤ n) :=
  evaluate P.price.val (fun i ↦ φ (P.D.head i) - φ (P.D.tail i)) +
    ∑ j, traceCost (P.table j) (Q P φ j)

/-- Section 6.2. Label h is offered at potential φ with penalty b above the trace minimum. -/
def PenaltyOffer (P : TableGraph G n e k) (j : Fin k) (φ : Vec ℤ n) (h : G) (b : ℚ) :=
  let q := Q P φ j
  (P.table j).offers q h (traceCost (P.table j) q + b)

/-- Lemma 6.3 (Uncrossing with penalties). Domain closure, submodularity and label-preserving
uncrossing with penalty increase at most the submodularity slack. -/
theorem uncrossingWithPenalties :
    ∀ (P : TableGraph G n e k) (a : Fin n), GraphProblem P (.inr a) →
      let D := fun φ ↦ ∃ X, Ordinary P (.inr a) φ X
      let c := potentialCost P
      ∀ φ ψ, D φ → D ψ →
        let lo := φ ⊓ ψ
        let hi := φ ⊔ ψ
        D lo ∧ D hi ∧ c lo + c hi ≤ c φ + c ψ ∧
        ∀ j h h' b b', PenaltyOffer P j φ h b → PenaltyOffer P j ψ h' b' →
          ∃ u v s t, PenaltyOffer P j lo u s ∧ PenaltyOffer P j hi v t ∧
            u + v = h + h' ∧ s + t ≤ b + b' + c φ + c ψ - c lo - c hi := by
  intro P a hp D c x y hx hy lo hi
  obtain ⟨X,hX⟩ := hx
  obtain ⟨Y,hY⟩ := hy
  let A := differences P.D.tail P.D.head
  let R := fun j ↦ Potentials.trace (P.terminals j)
  let cost (j) (z : Vec ℤ n) := traceCost (P.table j) (R j z)
  let gap (j) := cost j x + cost j y - cost j lo - cost j hi
  have hqx (j) : R j x ∈ (P.table j).domain := by
    have h := (hX.2.2.2 j).mem
    rw [hX.1.2.2] at h
    exact h
  have hqy (j) : R j y ∈ (P.table j).domain := by
    have h := (hY.2.2.2 j).mem
    rw [hY.1.2.2] at h
    exact h
  have hm (j) : R j x + R j y - R j lo = R j hi := by
    rw [sub_eq_iff_eq_add,add_comm (R j hi),← map_add,← map_add]
    exact congrArg (R j) (meet_join x y).symm
  have pair (j : Fin k) {g h : G} {p q : ℚ}
      (hx : (P.table j).offers (R j x) g p) (hy : (P.table j).offers (R j y) h q) :
      ∃ u v s t, (P.table j).offers (R j lo) u s ∧ (P.table j).offers (R j hi) v t ∧
        u+v = g+h ∧ s+t ≤ p+q := by
    have h : Between (R j x) (R j y) (R j lo) := meet_difference x y _ _
    obtain ⟨u,v,s,t,he,hu,hv,hst⟩ := ((splittingAndInterpolation _).2 (hp.1.2 j)).2.1
      _ _ _ _ _ _ hx hy (R j lo) (trace_lattice (P.terminals j) lo)
      (fun i ↦ (h i).1) (fun i ↦ (h i).2)
    rw [hm j] at hv
    exact ⟨u,v,s,t,hu,hv,he,hst⟩
  have tables (j) : R j lo ∈ (P.table j).domain ∧ R j hi ∈ (P.table j).domain ∧
      0 ≤ gap j := by
    obtain ⟨u,hu⟩ := Table.cost_mem (hqx j)
    obtain ⟨v,hv⟩ := Table.cost_mem (hqy j)
    obtain ⟨_,_,s,t,hs,ht,_,hle⟩ := pair j hu hv
    refine ⟨hs.mem,ht.mem,?_⟩
    unfold gap cost
    linarith [hs.cost_le,ht.cost_le]
  have hgap (j) := (tables j).2.2
  have hdom (z : Vec ℤ n) (ha : z a = 0) (harc : Between (A x) (A y) (A z))
      (hd : ∀ j, R j z ∈ (P.table j).domain) : D z := by
    choose g hg using fun j ↦ Table.cost_mem (hd j)
    have hb (i) : P.lo i ≤ A z i ∧ A z i ≤ P.hi i := by
      have h₁ : X.x = A x := hX.1.2.1
      have h₂ : Y.x = A y := hY.1.2.1
      have h := harc i
      rw [← h₁,← h₂] at h
      exact ⟨(le_min (hX.2.1 i) (hY.2.1 i)).trans h.1,
        h.2.trans (max_le (hX.2.2.1 i) (hY.2.2.1 i))⟩
    exact ⟨⟨A z,fun j ↦ R j z,g,fun j ↦ cost j z⟩,⟨ha,rfl,rfl⟩,
      fun i ↦ (hb i).1,fun i ↦ (hb i).2,hg⟩
  have he : c x + c y - c lo - c hi = ∑ j, gap j := by
    let w := (Potentials.weight P.price.val).comp A
    have hm : w lo + w hi = w x + w y := by
      rw [← map_add,← map_add]
      exact congrArg w (meet_join x y)
    change (w x + ∑ j, cost j x) + (w y + ∑ j, cost j y) -
      (w lo + ∑ j, cost j lo) - (w hi + ∑ j, cost j hi) = _
    simp only [gap,sum_sub_distrib,sum_add_distrib]
    linarith
  refine ⟨hdom lo ?_ (meet_difference x y _ _) (fun j ↦ (tables j).1),
    hdom hi ?_ (join_difference x y _ _) (fun j ↦ (tables j).2.1),?_,?_⟩
  · change min (x a) (y a) = 0
    rw [hX.1.1,hY.1.1,min_self]
  · change max (x a) (y a) = 0
    rw [hX.1.1,hY.1.1,max_self]
  · linarith [show 0 ≤ ∑ j, gap j from sum_nonneg fun j _ ↦ hgap j]
  · intro j g h b d hg hh
    obtain ⟨u,v,s,t,hs,ht,huv,hst⟩ := pair j hg hh
    refine ⟨u,v,s-cost j lo,t-cost j hi,?_,?_,huv,?_⟩
    · change (P.table j).offers _ _ (cost j lo + (s - cost j lo))
      rwa [add_sub_cancel]
    · change (P.table j).offers _ _ (cost j hi + (t - cost j hi))
      rwa [add_sub_cancel]
    · have hle : gap j ≤ ∑ j, gap j :=
        single_le_sum (fun i _ ↦ hgap i) (mem_univ j)
      change s+t ≤ (cost j x + b) + (cost j y + d) at hst
      unfold gap at hle he
      linarith

end GroupOptimization.GroupConstrainedIP

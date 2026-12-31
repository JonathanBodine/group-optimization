import GeneralDeltaIP.MarkAssemble.Room

/-! # The two auxiliary marks complete each stage -/

namespace GroupOptimization.GeneralDeltaIP.Mark.Assembling

open Finset Function
open scoped Classical

variable {ι C V : Type} [Fintype ι] [Fintype C]
    {G : Ends ι V} {cog : Bool} {e : C → Fin 3 → ι} {a : C → Fin 3 → V}
    {s d m n : ℕ} {q : Fin s → C} {π : Fin s → Equiv.Perm (Fin 3)}
    {l : Fin m → V} {W : Set V} {K : Fin s → Fin 3 → Set V} {f : Fin s → Fin 3 → ℕ}
    {r : Fin n → Fin 3 → Fin s} {Z : Fin n → Fin 3 → Set ℕ}
    {i k : Fin n} {t : Fin s} {u : V}

def targets (q : Fin s → C) (r : Fin n → Fin 3 → Fin s) (i : Fin n) := q (r i 1)

omit [Fintype ι] [Fintype C] in
theorem sub : off e q ⊆ off e (targets q r) := fun _ h i j ↦ h (r i 1) j

theorem helper (net : Network G cog e a) (fan : Fan G e a s d m q π l W K f)
    (zones : Zones f d m n r Z) {j : Fin 3} (aux : j ≠ 1) (h : Fin 3) :
    e (q (r i j)) h ∈ off e (targets q r) := by
  intro k b
  apply net.separate _ (mem_univ _) _ (mem_univ _)
  apply fan.inj.ne
  intro eq
  exact aux (congrArg Prod.snd (zones.inj (a₁ := (i,j)) (a₂ := (k,1)) eq))

omit [Fintype ι] [Fintype C] in
theorem clique {v : Fin 3 → V} {b : Fin 3 → ι} {E : Set ι}
    (cyc : IsCycle G b v) (ok : ∀ j, b j ∈ E) (j k : Fin 3) (ne : j ≠ k) :
    Near G E (v j) (v k) := by
  have ab : Near G E (v 0) (v 1) := ⟨_,ok 0,cyc.2.1⟩
  have ac : Near G E (v 0) (v 2) := ⟨_,ok 1,cyc.2.2.1⟩
  have bc : Near G E (v 1) (v 2) := ⟨_,ok 2,cyc.2.2.2⟩
  fin_cases j <;> fin_cases k <;>
    first | exact (ne rfl).elim | exact ab | exact ac | exact bc |
          exact ab.symm | exact ac.symm | exact bc.symm

omit [Fintype ι] [Fintype C] in
theorem row_inj (zones : Zones f d m n r Z) (i : Fin n) : Injective (r i) := by
  intro j k eq
  exact congrArg Prod.snd (zones.inj (a₁ := (i,j)) (a₂ := (i,k)) eq)

theorem stage (net : Network G cog e a) (fan : Fan G e a s d m q π l W K f)
    (zones : Zones f d m n r Z) (i : Fin n) :
    Stage G (off e (targets q r)) d m l W (room G e a q l K r Z i)
      (K ∘ r i) (f ∘ r i) (Z i) := by
  have inj := row_inj zones i
  have cancel (j h k b : Fin 3) (eq : (r i j,h) = (r i k,b)) : (j,h) = (k,b) :=
    Prod.ext (inj (Prod.mk.inj eq).1) (Prod.mk.inj eq).2
  have pos : Positions 3 d m (f ∘ r i) := by
    exact ⟨fan.pos.degree,fun _ ↦ fan.pos.sorted _,fun _ ↦ fan.pos.onLine _,
      fun _ ↦ fan.pos.hub _,fun _ _ _ _ lt eq ↦ cancel _ _ _ _ (fan.pos.unique _ _ _ _ lt eq)⟩
  refine ⟨pos,fan.line.mono sub,fan.small,zones.interval i,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun j k ne ↦ zones.sep i j i k (by simp [ne])
  · exact fun j _ hit ↦ .inr (.inl ⟨j,hit⟩)
  · exact fun j h _ hit ↦ .inl ⟨j,h,hit⟩
  · exact fun j h ↦ (fan.joined (r i j) h).mono sub
  · exact fun j h ↦ fan.free (r i j) h
  · exact fun j h k b ne ↦ fan.sep _ _ _ _ (mt (cancel j h k b) ne)
  · exact fun j h ↦ fan.clear (r i j) h
  · exact fun j h ↦ fan.common (r i j) h
  · intro j h lt
    obtain ⟨v,hv,edge⟩ := fan.endEdge (r i j) h lt
    exact ⟨v,hv,edge.mono sub⟩
  intro j aux
  have ok := helper (i := i) net fan zones aux
  have form := net.form (q (r i j))
  unfold Form at form
  split at form
  · obtain ⟨v,star⟩ := form
    refine .inr ⟨{v},Set.singleton_subset_iff.mpr (.inr (.inr ⟨j,aux,star⟩)),
      Joined.single G _ v,Set.disjoint_singleton_left.mpr (no_line fan star),
      fun k h ↦ Set.disjoint_singleton_left.mpr (no_arm net fan star (r i k) h),?_⟩
    intro h
    exact ⟨_,fan.corner _ h,v,rfl,_,ok _,(star.2.2.1 _).symm⟩
  exact .inl fun h k ne ↦ ⟨_,fan.corner _ h,_,fan.corner _ k,
    clique form ok _ _ ((π _).injective.ne ne)⟩

end GroupOptimization.GeneralDeltaIP.Mark.Assembling

import GeneralDeltaIP.Paper5.Walks

/-! # Balanced sequences generate no further gains -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Matrix Finset GainGraphs GroupOptimization.GeneralDeltaIP.Flow Flow.Equality Flow.Wick
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {w : ℕ}
    {f : I → Dart V} {γ : I → G} {τ : Terminals V w}
variable {X Y : Finset V} {d a : Bool} {g : G}

theorem contribution {H : AddSubgroup G} (t : G) (L : List (Entry G))
    (each : ∀ z ∈ L, z.2.2 - (if z.1 && z.2.1 then t else 0)
        + (if !z.1 && !z.2.1 then t else 0) ∈ H) :
    (L.map (fun z ↦ z.2.2)).sum - (L.filter fun z ↦ z.1 && z.2.1).length • t
      + (L.filter fun z ↦ !z.1 && !z.2.1).length • t ∈ H := by
  induction L with
  | nil => simp
  | cons z L ih =>
    have h := H.add_mem (each z (by simp)) (ih (fun y hy ↦ each y (by simp [hy])))
    convert h using 1
    rcases z with ⟨_|_,_|_,x⟩ <;> simp [add_smul] <;> abel

theorem balancedSum {L : List (Entry G)} (bal : Balanced L) (present : Present f γ τ X L) :
    (L.map (fun z ↦ z.2.2)).sum ∈ detected f γ τ X := by
  let H := detected f γ τ X
  have diff {t u} (a : Passage f γ τ X true true t) (b : Passage f γ τ X false false u) :
      t+u ∈ H := AddSubgroup.subset_closure (Or.inr ⟨t,u,a,b,rfl⟩)
  have cross {v} (h : Passage f γ τ X true false v) : v ∈ H :=
    AddSubgroup.subset_closure (Or.inl h)
  unfold Balanced at bal
  suffices ∃ t : G, ∀ z ∈ L, z.2.2 - (if z.1 && z.2.1 then t else 0)
        + (if !z.1 && !z.2.1 then t else 0) ∈ H by
    obtain ⟨t,h⟩ := this
    simpa only [bal,sub_add_cancel] using contribution t L h
  by_cases pos : (L.filter fun z ↦ z.1 && z.2.1).length = 0
  · have neg := List.length_eq_zero_iff.mp (bal.symm.trans pos)
    have pos' := List.length_eq_zero_iff.mp pos
    refine ⟨0,?_⟩
    rintro ⟨a,b,v⟩ hz
    have p := present _ hz
    cases a <;> cases b <;> simp only [ite_self,sub_zero,add_zero]
    · have m : (false,false,v) ∈ L.filter (fun z ↦ !z.1 && !z.2.1) :=
        List.mem_filter.mpr ⟨hz,rfl⟩
      rw [neg] at m
      contradiction
    · exact cross (reversePassage p)
    · exact cross p
    have m : (true,true,v) ∈ L.filter (fun z ↦ z.1 && z.2.1) :=
      List.mem_filter.mpr ⟨hz,rfl⟩
    rw [pos'] at m
    contradiction
  obtain ⟨⟨a,b,t⟩,ht⟩ := List.exists_mem_of_ne_nil _ (mt List.length_eq_zero_iff.mpr pos)
  obtain ⟨⟨c,d,u⟩,hu⟩ := List.exists_mem_of_ne_nil _ (mt List.length_eq_zero_iff.mpr
    (show (L.filter fun z ↦ !z.1 && !z.2.1).length ≠ 0 by rwa [← bal]))
  simp at ht hu
  obtain ⟨ht,rfl,rfl⟩ := ht
  obtain ⟨hu,rfl,rfl⟩ := hu
  have A : Passage f γ τ X true true t := present _ ht
  have B : Passage f γ τ X false false u := present _ hu
  refine ⟨t,?_⟩
  rintro ⟨a,b,v⟩ h
  have p := present _ h
  cases a <;> cases b <;> simp
  · simpa [add_comm] using diff A p
  · exact cross (reversePassage p)
  · exact cross p
  simpa using H.sub_mem (diff p B) (diff A B)

end GroupOptimization.GeneralDeltaIP.Paper.S5

import GeneralDeltaChallenges.ForestRepresentative
import GeneralDeltaIP.ForestRegions.Results
import GeneralDeltaIP.ForestParentCode.Results

/-! # Computing representatives by minimizing height within each region -/

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open Finset ForestLift GroupSFM GroupSFM.Machine
open scoped Classical

theorem representative_ok : Representative := by
  intro m T K root
  apply regions_of_least root
  intro i active
  have self : i ∈ RegionProof.pool T K i := by
    refine ⟨active,fun z _ zi ne iz ↦ ?_⟩
    exact (T.depth zi ne).not_ge (T.depth iz ne.symm).le
  obtain ⟨u,hu⟩ := Set.exists_min_image _ T.ht (RegionProof.pool T K i).toFinite ⟨i,self⟩
  have nonempty : (options T K i).Nonempty := ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  rw [representative,prefer,dite_eq_left nonempty]
  exact (mem_filter.mp ((options T K i).min'_mem nonempty)).2

variable {Ω : Type} {E : Env Ω} {m : Ω → ℕ}
    {T : ∀ i, ForestLift.Tree (Fin (m i))} {K : ∀ i, Finset (Fin (m i))}
    {x y : ∀ i, Fin (m i)}

private theorem eligibleCode
    (paths : SP E (fun i ↦ Value.vec (m i) fun v ↦ .mask ((T i).P v).toFinset))
    (terminals : SP E (fun i ↦ .mask (K i)))
    (start : SP E (fun i ↦ .idx (x i).val)) (key : SP E (fun i ↦ .idx (y i).val)) :
    SP E (fun i ↦ .bit (decide (eligible (T i) (K i) (x i) (y i)))) := by
  have path := paths.get (i := x) start
  have ok := terminals.len.all (R := fun i z ↦ z ∈ K i → z ∈ (T i).P (x i) →
    z ≠ x i → y i ∉ (T i).P z) ?_
  · exact ((path.mem key).conj ok).iff fun i ↦ by rw [Set.mem_toFinset]; rfl
  intro _ l z
  have ancestor := (paths.pull l).get (i := fun i ↦ i.2) z
  have check := (z.eqFin (start.pull l)).neg.imp (ancestor.mem (key.pull l)).neg
  refine (((terminals.pull l).mem z).imp (((path.pull l).mem z).imp check)).iff fun _ ↦ ?_
  rw [Set.mem_toFinset,Set.mem_toFinset]

private theorem optionsCode
    (paths : SP E (fun i ↦ Value.vec (m i) fun v ↦ .mask ((T i).P v).toFinset))
    (depth : SP E (fun i ↦ Value.vec (m i) fun v ↦ .idx ((T i).ht v)))
    (terminals : SP E (fun i ↦ .mask (K i)))
    (start : SP E (fun i ↦ .idx (x i).val)) :
    SP E (fun i ↦ .mask (options (T i) (K i) (x i))) := by
  refine terminals.len.mask fun _ l j ↦ ?_
  have ok := eligibleCode (paths.pull l) (terminals.pull l) (start.pull l) j
  have height := (depth.pull l).get (i := fun i ↦ i.2) j
  have first := (terminals.len.pull l).all (R := fun i t ↦ eligible (T i.1) (K i.1) (x i.1) t →
    (T i.1).ht i.2 ≤ (T i.1).ht t) ?_
  · exact (ok.conj first).iff fun i ↦ by simp only [options,mem_filter,mem_univ,true_and]
  intro _ k t
  have other := eligibleCode (paths.pull (k.trans l)) (terminals.pull (k.trans l))
    (start.pull (k.trans l)) t
  have h := (depth.pull (k.trans l)).get (i := fun i ↦ i.2) t
  exact (other.imp ((height.pull k).le h)).iff fun _ ↦ Iff.rfl

theorem representativeCode : RepresentativeCode := by
  intro Ω E m T K known terminals
  refine terminals.len.vec fun _ l i ↦ ?_
  exact preferCode i (optionsCode (known.paths.pull l) (known.ht.pull l) (terminals.pull l) i)

end GroupOptimization.GeneralDeltaIP.ForestCode

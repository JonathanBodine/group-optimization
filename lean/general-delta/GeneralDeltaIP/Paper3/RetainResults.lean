import GeneralDeltaIP.Paper3.RetainExchange

/-!
# Regular restrictions from a flag bound, Theorem 3.16(2)
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Retain

open Binary Relations Block Function Replication GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E I J L M : Type} {W P S T : Set E} {U : Space E} {V : Space I}
    {g : L → E}

open Prune

private theorem retained_read {E M I : Type} {U : Space E} {V : Space M}
    {l : I → E} (inj : Injective l) (reg : Regular (copies U l))
    (minor : HasMinor (copies U l) V) :
    ∃ S : Set E, Regular (project U S) ∧ HasMinor (project U S) V := by
  let e := Equiv.ofInjective l inj
  have eq : copies (project U (Set.range l)) e = copies U l := by
    rw [copies,project,← Submodule.map_comp]
    rfl
  rw [← eq] at reg minor
  refine ⟨Set.range l,?_,(Minor.refl.has.relabel e).trans minor⟩
  have back := Replication.regular e.symm reg
  rwa [copies_leftInverse _ e.apply_symm_apply] at back


theorem step [Fintype E] [Fintype I] [Fintype J] {Y : Space J}
    (large : HasMinor U (triples V)) (thin : ThinFamily V Y 128) :
    ∃ S : Set E, HasMinor (project U S) Y ∧
      (Regular (project U S) ∨ nonregularity (project U S) < nonregularity U) := by
  obtain ⟨W,S,_,ws,_,minor,first,_,_⟩ := branches U V large
  by_cases reg : Regular (project U W)
  · obtain ⟨T,tw,_,found⟩ := thin U W minor ∅ (by simp)
    let f : T → W := fun i ↦ ⟨i.val,tw i.property⟩
    have eq : project U T = copies (project U W) f := by
      rw [copies,project,project,← Submodule.map_comp]
      rfl
    rw [eq] at found
    exact ⟨W,(Minor.refl.has.read_inj (show Injective f from fun _ _ h ↦
      Subtype.ext (congrArg (Subtype.val : W → E) h))).trans found,Or.inl reg⟩
  obtain ⟨L,fl,g,P,card,o⟩ := obstruction reg
  obtain ⟨A,size,keep⟩ := words o card
  obtain ⟨T,ts,agree,hit⟩ := thin (center U W) S first A size
  have eq := keep T agree
  rw [← eq.equal o.1] at hit
  exact ⟨P ∪ T,returnPins U _ P T (ws.mono o.1 ts) hit,Or.inr (eq.drop o)⟩

variable {F : ℕ → Type} [∀ n, Fintype (F n)] {R : ∀ n, Space (F n)}

def Keeps (F : ℕ → Type) [∀ n, Fintype (F n)] (R : ∀ n, Space (F n)) :=
  ∀ k m : ℕ, ∃ n : ℕ, ∀ {E : Type} [Fintype E] (U : Space E),
    nonregularity U ≤ k → HasMinor U (R n) →
    ∃ S : Set E, Regular (project U S) ∧ HasMinor (project U S) (R m)

theorem retains (replicate : ∀ m, ∃ n, HasMinor (R n) (triples (R m)))
    (thin : ∀ m, ∃ n, Thin (R n) (R m)) : Keeps F R := by
  intro k m
  induction k with
  | zero =>
    refine ⟨m,?_⟩
    intro E _ U bound minor
    have reg := (vanishing U).mp (Nat.eq_zero_of_le_zero bound)
    exact retained_read injective_id (by simpa using reg) (by simpa using minor)
  | succ k ih =>
    obtain ⟨j,prev⟩ := ih
    obtain ⟨l,shrink⟩ := iterate thin 128 j
    obtain ⟨n,many⟩ := replicate l
    refine ⟨n,?_⟩
    intro E _ U bound minor
    obtain ⟨S,hit,progress⟩ := step (minor.trans many) shrink
    have low : nonregularity (project U S) ≤ k := by
      rcases progress with reg|less
      · rw [(vanishing _).mpr reg]
        exact Nat.zero_le _
      omega
    obtain ⟨T,reg,found⟩ := prev (project U S) low hit
    let l : T → E := fun x ↦ x.val.val
    have inj : Injective l := Subtype.val_injective.comp Subtype.val_injective
    have eq : project (project U S) T = copies U l := by
      rw [project,project,← Submodule.map_comp]
      rfl
    rw [eq] at reg found
    exact retained_read inj reg found

theorem grid : Keeps Grid.Edge Grid.gradient := retains threeGrids thinGrids

theorem apex : Keeps Cone cone := retains threeCones thinCones

end Retain

end GroupOptimization.GeneralDeltaIP.Paper.S3

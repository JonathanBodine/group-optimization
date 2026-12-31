import GeneralDeltaChallenges.WallRegionSplit
import GeneralDeltaIP.WallRegionWords.Results
import GeneralDeltaIP.WallRegionLocated.Results
import GeneralDeltaIP.WallRegionNet.Results
import GeneralDeltaIP.TableRecovery.Results
import GeneralDeltaIP.WingCost.Basic

/-! # Separating panel outputs with disjoint sets of sites -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Binary Relations Subdivision Tracks Wall PotentialTable Patchwork TableRegion
open scoped Classical

variable {a m t : ℕ} {P : Panel a m t} {S T : Set P.Labels}

private theorem factor_here {h : P.F} (hh : h ∈ P.q '' P.physical S)
    {v : Tracks.Mark P.D} (ne : v ≠ .inl P.o) (hit : meets P.T P.q h v) :
    P.own v ∈ P.sites S := by
  obtain ⟨i,hi,rfl⟩ := hh
  exact .inl (.inl ⟨i,hi,v,ne,rfl,hit⟩)

private theorem disjoint_parts (dis : Disjoint (P.sites S) (P.sites T)) :
    Disjoint (P.q '' P.physical S) (P.q '' P.physical T) := by
  apply Set.disjoint_left.mpr
  rintro h ⟨i,hi,rfl⟩ ht
  obtain ⟨u,hu,v,own,hit⟩ := physical_used hi
  have ne : v ≠ .inl P.o := by
    rintro rfl
    exact P.outside ((show P.o = u from own).symm ▸ hu)
  exact Set.disjoint_left.mp dis (factor_here (h := P.q i) ⟨i,hi,rfl⟩ ne hit)
    (factor_here ht ne hit)

theorem ends_here {k : Steps P.lengths} (hk : P.steps k ∈ S) :
    P.own (P.mapNode (source (lo (12*t)) P.lengths k)) ∈ P.sites S ∧
    P.own (P.mapNode (target (hi (12*t)) P.lengths k)) ∈ P.sites S := by
  have loc : P.loc (P.steps k) ⊆ P.sites S := by
    rw [sites a m t P S]
    exact fun _ h ↦ Set.mem_iUnion₂.mpr ⟨_,hk,h⟩
  rw [stepSites a m t P k] at loc
  have low : P.p (lo _ k.1) ∈ P.sites S := loc (Set.mem_insert ..)
  have high : P.p (hi _ k.1) ∈ P.sites S := loc (Set.mem_insert_of_mem _ rfl)
  unfold Panel.own Panel.mapNode
  erw [P.shift.owner_node,P.shift.owner_node]
  constructor
  · unfold source
    cases k.2 using Fin.cases <;> simp only [Fin.cases_zero,Fin.cases_succ] <;> exact low
  unfold target
  cases k.2 using Fin.lastCases <;> simp only [Fin.lastCases_castSucc,Fin.lastCases_last]
  · exact high
  exact low

theorem output_eq {x y : Bits (P.F ⊕ Tracks.Mark P.D)}
    (physEq : ∀ i ∈ P.physical S, y (.inl i) = x (.inl i))
    (markEq : ∀ v, P.own v ∈ P.sites S → y (.inr v) = x (.inr v)) :
    ∀ e ∈ S, P.output y e = P.output x e := by
  intro e he
  rcases e.property with ⟨i,_,eq⟩|⟨_,⟨k,rfl⟩,eq⟩
  · let f := emit P.F (source (lo P.r) P.D) (target (hi P.r) P.D)
    change f y e.val = f x e.val
    rw [← eq]
    exact physEq i ⟨e,he,eq.symm⟩
  change Steps P.lengths at k
  have same : P.steps k = e := Subtype.ext eq
  rw [← same] at he ⊢
  obtain ⟨low,high⟩ := ends_here he
  refine (congrFun (stepValues a m t P y) k).trans
    (Eq.trans ?_ (congrFun (stepValues a m t P x) k).symm)
  exact congrArg₂ (fun a b : ZMod 2 ↦ a-b) (markEq _ high) (markEq _ low)

theorem primal : Primal := by
  intro a m t P S T dis x hx
  rw [← (grounded a m t P).1] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  have zero : y (.inr (.inl P.o)) = 0 := (Wing.mem_center_iff.mp hy).2 _ rfl
  let u := (P.own ⁻¹' P.sites S).indicator (marks P.F (Tracks.Mark P.D) y)
  have sameM (v) (hv : P.own v ∈ P.sites S) : u v = y (.inr v) :=
    Set.indicator_of_mem (show v ∈ P.own ⁻¹' P.sites S from hv) _
  have offM (v) (hv : P.own v ∈ P.sites T) : u v = 0 :=
    Set.indicator_of_notMem (show v ∉ P.own ⁻¹' P.sites S from Set.disjoint_right.mp dis hv) _
  have groundU : u (.inl P.o) = 0 := by
    simp [u,Set.indicator,show marks P.F (Tracks.Mark P.D) y (.inl P.o) = 0 from zero]
  have full : u ∈ (dual P.T).map (marks P.F (Tracks.Mark P.D)) := by
    rw [(faithful_iff_full P.T).mp P.faithful]
    exact Submodule.mem_top
  obtain ⟨z,hz,read⟩ := full
  let M := P.q '' P.physical S
  let N := P.q '' P.physical T
  let w : Bits P.F := fun i ↦ if P.q i ∈ M then y (.inl i) else
    if P.q i ∈ N then 0 else z (.inl i)
  have same (i) (hi : P.q i ∈ M) : w i = y (.inl i) := by simp [w,hi]
  have off (i) (hi : P.q i ∈ N) : w i = 0 := by
    have out : P.q i ∉ M := Set.disjoint_right.mp (disjoint_parts dis) hi
    simp only [w,ite_eq_right out,ite_eq_left hi]
  have valid : Sum.elim w u ∈ dual P.T := by
    apply paste P.T P.q P.faithful P.parts
    intro h
    by_cases sel : h ∈ M
    · refine ⟨y,hy.1,fun i eq ↦ (same i (eq.symm ▸ sel)).symm,?_⟩
      intro v hit
      by_cases ne : v = .inl P.o
      · subst v; exact zero.trans groundU.symm
      exact (sameM v (factor_here sel ne hit)).symm
    by_cases tag : h ∈ N
    · refine ⟨0,(dual P.T).zero_mem,fun i eq ↦ (off i (eq.symm ▸ tag)).symm,?_⟩
      intro v hit
      by_cases ne : v = .inl P.o
      · subst v; exact groundU.symm
      exact (offM v (factor_here tag ne hit)).symm
    exact ⟨z,hz,fun i eq ↦ by simp only [w,eq,ite_eq_right sel,ite_eq_right tag],
      fun v _ ↦ congrFun read v⟩
  refine ⟨P.output (Sum.elim w u),?_,?_,?_⟩
  · rw [← (grounded a m t P).2]
    exact ⟨_,valid,rfl⟩
  · exact output_eq (fun i hi ↦ same i ⟨i,hi,rfl⟩) sameM
  simpa only [map_zero,Pi.zero_apply] using
    (output_eq (P := P) (S := T) (x := 0) (y := Sum.elim w u)
      (fun i hi ↦ off i ⟨i,hi,rfl⟩) offM)

end GroupOptimization.GeneralDeltaIP.WallRegion

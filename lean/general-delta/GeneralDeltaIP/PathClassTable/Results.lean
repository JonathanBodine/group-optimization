import GeneralDeltaChallenges.PathClassPlan
import GeneralDeltaIP.PathAttach.Results
import GeneralDeltaIP.PathCubePair.Results
import GeneralDeltaIP.PathCubeSize.Results

/-! # Tabulating the names of projected endpoints -/

namespace GroupOptimization.GeneralDeltaIP.PathClass

open Finset Matrix Function PathCube
open scoped Classical

private theorem pad_injective {s t : ℕ} (h : s ≤ t) : Injective (pad t (l := s)) := by
  intro x y eq
  funext i
  simpa [pad,i.isLt] using congrFun eq (i.castLE h)

theorem views : Views := by
  intro t r B small x y
  rw [view,view,(pad_injective small).eq_iff,keep_congr]
  constructor
  · intro same i hi
    obtain ⟨j,rfl⟩ : i ∈ Set.range (B.orderEmbOfFin rfl) := by
      rw [range_orderEmbOfFin]
      exact hi
    exact congrFun same j
  exact fun same ↦ funext fun i ↦ same _ (B.orderEmbOfFin_mem rfl i)

private theorem tag_eq {r n t : ℕ} {Y : Matrix (Fin r) (Fin n) (ZMod 2)}
    {X : Finset (Bits r)} {a c : Fin n → Bits r} {name : Bits r → Fin (parts t)}
    {B : Finset (Fin r)} (shape : Shape univ X) (named : Named t Y B X a c name)
    {j l : Fin n} (eq : keep B (Y.col j) = keep B (Y.col l)) :
    tag B a c name j = tag B a c name l := by
  obtain ⟨aj,cj,yj,ordj⟩ := named.1 j
  obtain ⟨al,cl,yl,ordl⟩ := named.1 l
  rw [← yj,← yl,keep_sub,keep_sub] at eq
  by_cases same : keep B (a j) = keep B (c j)
  · have other : keep B (a l) = keep B (c l) := by
      apply Eq.symm
      rw [← sub_eq_zero,← eq,same,sub_self]
    simp [tag,same,other]
  have sh := PathCube.project shape B (subset_univ _)
  rcases uniquePair sh _ (mem_image_of_mem _ aj) _ (mem_image_of_mem _ cj)
      _ (mem_image_of_mem _ al) _ (mem_image_of_mem _ cl) eq same with ⟨e,f⟩|⟨e,f⟩
  · rw [tag,tag,e,f]
  rw [← f,← e] at ordl
  exact (same (named.2 (mem_image_of_mem _ aj) (mem_image_of_mem _ cj)
    (le_antisymm ordj ordl))).elim

theorem tableExists : TableExists := by
  intro r n s t F Y R st shift B small X a c name shape named
  let K := key t F R B
  refine ⟨fun x ↦ if h : x ∈ Set.range K then tag B a c name h.choose else none, ?_⟩
  intro j
  have hj : K j ∈ Set.range K := ⟨j,rfl⟩
  change (if h : K j ∈ Set.range K then tag B a c name h.choose else none) = _
  rw [dite_eq_left hj]
  have eq : K hj.choose = K j := hj.choose_spec
  have col : R.col hj.choose = R.col j := pad_injective st (congrArg Prod.fst eq)
  have same : keep B (F.col hj.choose) = keep B (F.col j) :=
    (views B small _ _).mp (congrArg Prod.snd eq)
  apply tag_eq shape named
  have h := congrArg (keep B) (shift _ _ col)
  rwa [keep_sub,keep_sub,same,sub_right_inj] at h

theorem good_ok : Good := by
  intro r n s t F R st B E T j l eq
  have pair := (number t).injective eq
  have col : R.col j = R.col l := pad_injective st (congrArg Prod.fst pair)
  have same : T (key t F R B j) = T (key t F R B l) := congrArg Prod.snd pair
  refine ⟨by simp [plan,same],?_⟩
  have fam : family R j = family R l := by simp [family,col]
  funext i
  change F i j - F i l = data t F R B E T i j - data t F R B E T i l
  by_cases inner : T (key t F R B l) = none
  · simp [data,same,inner,fixCol,fam]
  simp [data,same,inner]

end GroupOptimization.GeneralDeltaIP.PathClass

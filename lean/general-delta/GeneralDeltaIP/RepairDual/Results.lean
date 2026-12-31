import GeneralDeltaChallenges.RepairDual
import GeneralDeltaIP.RepairQuotient.Results
import GeneralDeltaIP.MarkDualPanel.Results

/-! # Duality for matching two relations along their common marks -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Relations Binary Block Replication
open scoped Classical

theorem matchSum : MatchSum := by
  intro E M _ _ T R
  ext z
  rw [matchSpec]
  constructor
  · rintro ⟨x,hx,y,hy,eq,rfl⟩
    refine ⟨x+y,⟨Submodule.mem_sup.mpr ⟨x,hx,y,hy,rfl⟩,LinearMap.mem_ker.mpr ?_⟩,
      map_add _ _ _⟩
    rw [map_add,eq]
    funext i
    exact CharTwo.add_self_eq_zero _
  rintro ⟨w,⟨hw,zero⟩,rfl⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hw
  refine ⟨x,hx,y,hy,?_,map_add _ _ _⟩
  have vanish := LinearMap.mem_ker.mp zero
  rw [map_add] at vanish
  funext i
  exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ (congrFun vanish i)

theorem vanishDual : VanishDual := by
  intro E M _ _ T
  have pin : T ⊓ LinearMap.ker (marks E M) = center T (output E M) := by
    ext x
    rw [mem_cut,Submodule.mem_inf,LinearMap.mem_ker]
    refine and_congr_right fun _ ↦ ⟨?_,fun zero ↦ funext fun i ↦ zero _ ⟨i,rfl⟩⟩
    rintro eq _ ⟨i,rfl⟩
    exact congrFun eq i
  let f : E → E ⊕ M := Sum.inl
  have off : ∀ i, f i ∉ output E M := by simp [output,f]
  have rest : (output E M ∪ Set.range f)ᶜ = ∅ := by
    ext i
    cases i <;> simp [output,f]
  rw [vanishing,pin]
  change dual (copies (center T (output E M)) f) = copies (dual T) f
  rw [Mark.PanelDuality.dual_copies Sum.inl_injective off,rest,cut_empty]

variable {E M : Type} [Fintype E] [Fintype M] {T : Relations.Rel E M} {S : Set E}
    {x y : Bits (E ⊕ M)}

/-- A dual test may be modified freely at physical coordinates off the shore. -/
private theorem change_off (sub : Pair.Supported (domain T) S) (mem : x ∈ dual T)
    (same : marks E M x = marks E M y) (onS : ∀ i ∈ S, x (.inl i) = y (.inl i)) :
    y ∈ dual T := by
  apply mem_dual.mpr
  intro z hz
  refine Eq.trans ?_ (mem_dual.mp mem _ hz)
  apply Finset.sum_congr rfl
  rintro (i|i) _
  · by_cases hi : i ∈ S
    · rw [onS i hi]
    have zero : z (.inl i) = 0 := by_contra fun ne ↦ hi (sub _ ⟨z,hz,rfl⟩ ne)
    rw [zero,zero_mul,zero_mul]
  exact congrArg (z (.inr i) * ·) (congrFun same i).symm

private theorem split_test (sub : Pair.Supported (domain T) S) (mem : x ∈ dual T) :
    Sum.elim (S.indicator (phys E M x)) (marks E M x) ∈ coeff T S := by
  apply mem_cut.mpr
  refine ⟨change_off sub mem rfl
    (fun i hi ↦ (Set.indicator_of_mem hi (phys E M x)).symm),?_⟩
  rintro _ ⟨i,hi,rfl⟩
  exact Set.indicator_of_notMem hi _

theorem dualMatch : DualMatch := by
  intro E M _ _ T R S left right
  rw [matchSum,vanishDual,dual_sup]
  ext z
  rw [matchSpec]
  constructor
  · rintro ⟨x,⟨ht,hr⟩,rfl⟩
    refine ⟨_,split_test left ht,_,split_test right hr,rfl,?_⟩
    change phys E M x = S.indicator (phys E M x) + Sᶜ.indicator (phys E M x)
    funext i
    by_cases hi : i ∈ S <;> simp [hi]
  rintro ⟨x,hx,y,hy,same,rfl⟩
  obtain ⟨ht,offT⟩ := mem_cut.mp hx
  obtain ⟨hr,offR⟩ := mem_cut.mp hy
  let w := Sum.elim (phys E M x + phys E M y) (marks E M x)
  refine ⟨w,⟨change_off left ht rfl ?_,change_off right hr same.symm ?_⟩,rfl⟩
  · intro i hi
    change x (.inl i) = x (.inl i) + y (.inl i)
    rw [offR _ ⟨i,by simpa using hi,rfl⟩,add_zero]
  intro i hi
  change y (.inl i) = x (.inl i) + y (.inl i)
  rw [offT _ ⟨i,hi,rfl⟩,zero_add]

end GroupOptimization.GeneralDeltaIP.PairRepair

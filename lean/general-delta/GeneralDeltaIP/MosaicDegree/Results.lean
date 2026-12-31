import GeneralDeltaChallenges.MosaicCone

/-! # Counting the nonzero vertex stars of a graphical space -/

namespace GroupOptimization.GeneralDeltaIP.Mosaic

open Binary Relations Function Module Finset
open scoped Classical

namespace Degree

variable {E V : Type} [Fintype E] [Fintype V] (a b : E → V)

noncomputable def star (i : V) := Clique.cuts a b (Pi.single i 1)

def live := {i | star a b i ≠ 0}

omit [Fintype E] in
theorem rank (pos : 0 < finrank (ZMod 2) (LinearMap.range (Clique.cuts a b))) :
    finrank (ZMod 2) (LinearMap.range (Clique.cuts a b)) + 1 ≤ Fintype.card (live a b) := by
  have hit (e : E) (ne : a e ≠ b e) : a e ∈ live a b ∧ b e ∈ live a b := by
    constructor <;> intro h <;> have bad := congrFun h e <;>
      simp [star,Clique.cuts,ne,Ne.symm ne] at bad
  let endpoint (v : V) : Bits (live a b) →ₗ[ZMod 2] ZMod 2 :=
    if hv : v ∈ live a b then LinearMap.proj (⟨v,hv⟩ : live a b) else 0
  let D : Bits (live a b) →ₗ[ZMod 2] Bits E :=
    LinearMap.pi fun e ↦ endpoint (a e) + endpoint (b e)
  have sub : LinearMap.range (Clique.cuts a b) ≤ LinearMap.range D := by
    rintro _ ⟨y,rfl⟩
    refine ⟨fun i ↦ y i.val,funext fun e ↦ ?_⟩
    by_cases eq : a e = b e
    · simp [D,Clique.cuts,eq,CharTwo.add_self_eq_zero]
    · simp [D,Clique.cuts,endpoint,(hit e eq).1,(hit e eq).2]
  have zero : D 1 = 0 := by
    funext e
    by_cases eq : a e = b e
    · simp [D,eq,CharTwo.add_self_eq_zero]
    · simp [D,endpoint,(hit e eq).1,(hit e eq).2,CharTwo.add_self_eq_zero]
  have dim := D.finrank_range_add_finrank_ker
  rw [finrank_pi] at dim
  have le := Submodule.finrank_mono sub
  have : Nonempty (live a b) := Fintype.card_pos_iff.mp (by omega)
  have : Nontrivial (LinearMap.ker D) :=
    ⟨⟨⟨1,LinearMap.mem_ker.mpr zero⟩,0,fun h ↦
      (one_ne_zero : (1 : Bits (live a b)) ≠ 0) (congrArg Subtype.val h)⟩⟩
  have : 0 < finrank (ZMod 2) (LinearMap.ker D) := Module.finrank_pos
  omega

theorem total : ∑ i : V, (support (star a b i)).ncard ≤ 2 * Fintype.card E := by
  have count (i : V) : (support (star a b i)).ncard =
      ∑ e : E, if e ∈ support (star a b i) then 1 else 0 := by
    rw [Set.ncard_eq_toFinset_card,sum_boole,Nat.cast_id]
    congr 1
    ext
    simp
  simp_rw [count]
  rw [sum_comm]
  calc
    _ ≤ ∑ _e : E, 2 := by
      refine sum_le_sum fun e _ ↦ ?_
      rw [sum_boole,Nat.cast_id]
      have sub : {i : V | e ∈ support (star a b i)}.toFinset ⊆ ({a e,b e} : Finset V) := by
        intro i hi
        have hz : star a b i e ≠ 0 := Set.mem_toFinset.mp hi
        by_contra bad
        simp only [mem_insert,mem_singleton,not_or] at bad
        exact hz (by simp [star,Clique.cuts,Ne.symm bad.1,Ne.symm bad.2])
      refine le_trans ?_ ((card_le_card sub).trans ?_)
      · exact card_le_card (fun i hi ↦ Set.mem_toFinset.mpr (mem_filter.mp hi).2)
      · exact (card_insert_le _ _).trans (by simp)
    _ = _ := by simp [Nat.mul_comm]

end Degree

theorem degreeBound : DegreeBound := by
  rintro E _ U k ⟨V,_,a,b,rfl⟩ pos lower
  calc
    _ ≤ k * (Degree.live a b).toFinset.card := by
      rw [Set.toFinset_card]
      exact Nat.mul_le_mul_left _ (Degree.rank a b pos)
    _ = ∑ _i ∈ (Degree.live a b).toFinset, k := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ i ∈ (Degree.live a b).toFinset, (support (Degree.star a b i)).ncard :=
      sum_le_sum fun i hi ↦ lower _ ⟨Pi.single i 1,rfl⟩ (Set.mem_toFinset.mp hi)
    _ ≤ ∑ i : V, (support (Degree.star a b i)).ncard :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)
    _ ≤ _ := Degree.total a b

end GroupOptimization.GeneralDeltaIP.Mosaic

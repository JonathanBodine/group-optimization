import GeneralDeltaIP.AstraWalks.Supply
import GeneralDeltaIP.AstraWalks.Sharp
import GeneralDeltaIP.AstraWalks.Frontier

/-! # P.6. The first block at the stated degree and deletion thresholds. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset PolyHit Paper.S5
open scoped Classical

theorem oneBlock : OneBlock := by
  intro d D r ρ q hd pr n V _ _ L F M g a f adm deg low cap big lower
  let C := n + (d+1).choose 2 + (d+1)
  have h := adm.1
  obtain ⟨u,v,reward,upper,same,back⟩ := pricedReward h cap C
  have nonneg : 0 ≤ v := by simpa only [reward.zero] using upper _ reward.empty
  have all (i : Fin (r+1)) : Degree D (g i) := by
    cases i using Fin.cases
    · exact deg.weaken hd
    exact low _
  obtain ⟨B,P,up,pass,score,small,hit⟩ := sharpFrontier pr g all reward nonneg upper
  have small' : P.card < n := small
  rcases profileDegree up deg with ⟨a',da,law⟩ | ⟨S,J,us,sub,js,card,inc,nz⟩
  · let R := rows L u
    let A := B.powerset.filter (Up R)
    have mem (X : Finset V) : X ∈ A ↔ X ⊆ B ∧ Up R X := by
      simp only [A,mem_filter,mem_powerset]
    have backL (X) (hx : X ∈ A) : X ∈ L := reward.up_mem ((mem X).mp hx).2
    have ad : Admissible A F a' f := by
      refine ⟨⟨(mem _).mpr ⟨empty_subset _,by simp [Up]⟩,?_,?_,h.zero,?_⟩,
        ?_,adm.2.2.1,?_⟩
      · intro X Y hx hy
        obtain ⟨sx,ux⟩ := (mem X).mp hx
        obtain ⟨sy,uy⟩ := (mem Y).mp hy
        exact (mem _).mpr ⟨union_subset sx sy,ux.union uy⟩
      · intro X Y hx hy
        obtain ⟨sx,ux⟩ := (mem X).mp hx
        exact (mem _).mpr ⟨inter_subset_left.trans sx,ux.inter ((mem Y).mp hy).2⟩
      · intro X Y hx hy
        exact h.sup (backL _ hx) (backL _ hy)
      · rw [law ∅ (by simp [Up]) (empty_subset _)]
        exact adm.2.1
      intro X hx pos passX
      rw [law X ((mem X).mp hx).2 ((mem X).mp hx).1]
      exact adm.2.2.2 _ (backL X hx) pos passX
    obtain ⟨Q,size,meet⟩ := lower A a' ad da
    obtain ⟨X,hx,dis,pos⟩ := big (P ∪ Q) ((card_union_le ..).trans_lt (by omega))
    obtain ⟨Y,hy,sy⟩ := exists_row hx ((same X hx).mp pos)
    obtain ⟨dp,dq⟩ := disjoint_union_right.mp (dis.mono_left sy)
    have ha := (mem Y).mpr ⟨hit Y hy dp,up_of_mem hy⟩
    exact (not_disjoint_iff_nonempty_inter.mpr (meet Y ha
      ((same Y (backL Y ha)).mpr (mem_rows.mp hy).2.1)) dq).elim
  obtain ⟨t,good,offers⟩ := sharpTile reward nonneg upper deg up us sub js card inc nz
  have mem := reward.up_mem up
  refine ⟨B,fun _ ↦ t,(pass 0).trans adm.2.1,
    fun i ↦ (pass i.succ).trans_ne (adm.2.2.1 i),
    mem,fun i j ne ↦ (ne (Subsingleton.elim i j)).elim,fun _ ↦ good,?_⟩
  intro Y valid
  have eq : univ.biUnion Y = Y 0 := by
    ext x
    simp
  rw [eq]
  rcases valid 0 with z | ⟨J,j⟩
  · rw [z,sdiff_empty]
    refine ⟨mem,back _ mem ?_⟩
    exact (mul_le_mul_of_nonneg_right
      (neg_le_neg (Nat.cast_le.mpr (show n ≤ C by unfold C; omega))) nonneg).trans score
  rw [j]
  refine ⟨(offers J).1,back _ (offers J).1 ?_⟩
  have bd := (offers J).2
  simp only [C,Nat.cast_add] at *
  linarith only [score,bd]

end GroupOptimization.GeneralDeltaIP.AstraWalks

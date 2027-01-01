import GeneralDeltaChallenges.AstraCharges
import GeneralDeltaIP.Paper6.CompactMenu

/-! # From hidden rational charges to a uniform integral scale -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Balance

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset FlowPrivate Terminals Flow.Tables

open Paper.S6.Compact
variable {G : Type} [AddCommGroup G] {T : Menu G}

def scale (T : Menu G) (a : ℤ) : Menu G := { T with c := fun i ↦ a * T.c i }

theorem clear_all {I : Type} [Fintype I] (x : I → ℚ) :
    ∃ D : ℤ, 0 < D ∧ ∀ i, ∃ z : ℤ, (z : ℚ) = D * x i := by
  let w := fun i ↦ ((x i).den : ℤ)
  refine ⟨∏ i, w i,prod_pos fun i _ ↦ ?_,fun i ↦ ?_⟩
  · unfold w
    exact_mod_cast (x i).den_pos
  obtain ⟨d,e⟩ := dvd_prod_of_mem w (mem_univ i)
  refine ⟨(x i).num * d,?_⟩
  rw [e,Int.cast_mul,Int.cast_mul]
  unfold w
  rw [Int.cast_natCast,← Rat.mul_den_eq_num]
  ring

/-- This denominator is used only to prove that integral schedules
exist after the uniform dilation. The program never needs its value. -/
theorem clear (h : Exchange T) : ∃ D : ℤ, 0 < D ∧ (scale T D).Exchange := by
  choose d v a w q g c p u using h
  let I := Σ z : Fin T.size × Fin T.size, Fin (d z.1 z.2)
  obtain ⟨D,dp,f⟩ := clear_all (fun i : I ↦ w i.1.1 i.1.2 i.2)
  have e : (0:ℚ) < D := by exact_mod_cast dp
  refine ⟨D,dp,?_⟩
  intro i j
  change Fin T.size at i j
  choose r hr using fun l ↦ f ⟨(i,j),l⟩
  have total (S : Finset (Fin (d i j))) :
      ((∑ l ∈ S, r l : ℤ):ℚ) = (D:ℚ) * ∑ l ∈ S, w i j l := by
    rw [Int.cast_sum,Finset.mul_sum]
    exact sum_congr rfl fun l _ ↦ hr l
  refine ⟨d i j,v i j,a i j,r,q i j,g i j,?_,p i j,fun S ↦ ?_⟩
  · change ∑ l, r l = D * T.c j - D * T.c i
    apply Int.cast_injective (α := ℚ)
    rw [total,c,mul_sub,Int.cast_sub,Int.cast_mul,Int.cast_mul]
  obtain ⟨z,hq,ha,le⟩ := u i j S
  refine ⟨_,⟨z,hq,ha,rfl⟩,?_⟩
  change D * T.c z ≤ D * T.c i + ∑ l ∈ S, r l
  apply (Int.cast_le (R := ℚ)).mp
  rw [Int.cast_add,Int.cast_mul,Int.cast_mul,total,← mul_add]
  exact mul_le_mul_of_nonneg_left le e.le

theorem uniform [Fintype G] {m g : ℕ} (h : Exchange T) (size : 3*T.size + 1 ≤ m)
    (ord : Fintype.card G ≤ g) : (scale T (dilation (27*g) m)).Exchange := by
  obtain ⟨D,dp,ex⟩ := clear h
  have pres : Preserves (D • T.c) T.c (bound (27*g) m) := by
    intro x _
    rw [dotProduct_smul,smul_eq_mul]
    exact ⟨fun l ↦ mul_nonneg dp.le l,fun l ↦ nonneg_of_mul_nonneg_right l dp⟩
  intro i j
  change Fin T.size at i j
  have a := Paper.S6.Compact.exchange ex ord size i _ _ pres id (fun _ ↦ rfl)
  obtain ⟨d,v,t,w,q,b,c,p,u⟩ := a i j
  simp only [reprice,scale,sub_sub_sub_cancel_right] at q p
  refine ⟨d,v,t,w,q,b,c,p,fun S ↦ ?_⟩
  obtain ⟨z,⟨l,key,lab,cost⟩,le⟩ := u S
  refine ⟨z,⟨l,?_,lab,cost⟩,le⟩
  change T.q l - T.q i = T.q i - T.q i + ∑ l ∈ S, v l at key
  change T.q l = T.q i + ∑ l ∈ S, v l
  rw [sub_self,zero_add,sub_eq_iff_eq_add'] at key
  exact key

end GroupOptimization.GeneralDeltaIP.Astra.Balance

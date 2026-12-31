import GeneralDeltaChallenges.InteriorStars
import GeneralDeltaIP.Grid.Witness

/-! # An edge colouring induced by a potential is uniform on every remote square -/

namespace GroupOptimization.GeneralDeltaIP.Interior

open Binary Relations Grid
open scoped Classical

theorem uniform : Uniform := by
  intro n V a z range v u same i j mixed
  by_contra away
  have off (e : Edge n) (he : e ∈ sides i j) : ¬ hits v e := by
    intro hit
    apply away
    simp only [sides,Set.mem_insert_iff,Set.mem_singleton_iff] at he
    rcases he with rfl|rfl|rfl|rfl <;> rcases hit with rfl|rfl <;>
      simp [near,left,right]
  obtain ⟨w,_,hw⟩ := witness mixed
  have mem : difference n (Pi.single w 1) ∈ LinearMap.range (Clique.cuts a z) := by
    rw [range]
    exact ⟨_,rfl⟩
  obtain ⟨y,hy⟩ := mem
  have mul : Clique.cuts a z (u * y) ∈ gradient n := by
    rw [← range]
    exact ⟨_,rfl⟩
  obtain ⟨p,hp⟩ := mul
  have read (e : Edge n) (he : e ∈ sides i j) :
      weight (color a u) e * difference n (Pi.single w 1) e = difference n p e := by
    have wt : weight (color a u) e = u (a e) := by
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (u (a e)) with h | h <;>
        simp [weight,color,h]
    rw [wt,← hy,hp]
    simp [Clique.cuts,same e (off e he),mul_add]
  simp only [boundary,LinearMap.add_apply,LinearMap.sub_apply,read_coordinate] at hw
  rw [read _ (by simp [sides]),read _ (by simp [sides]),
      read _ (by simp [sides]),read _ (by simp [sides])] at hw
  simp [difference] at hw
  abel_nf at hw
  exact zero_ne_one hw

end GroupOptimization.GeneralDeltaIP.Interior

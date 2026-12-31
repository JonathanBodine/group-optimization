import GeneralDeltaChallenges.ReadoutDiagonal
import GeneralDeltaIP.ReadoutCount.Results

/-! # A triangular family contributes one obstruction per diagonal block -/

namespace GroupOptimization.GeneralDeltaIP.Readout

theorem diagonal : Diagonal := by
  intro X E _ _ n k f g tri bad limit
  let p := fun (i : Fin n) (e : E) ↦ (i,e)
  apply count f p limit
  rintro i ⟨U,showU,bound⟩
  apply bad i
  refine ⟨U,?_,bound⟩
  intro z
  rw [showU]
  constructor
  · rintro ⟨⟨x,off⟩,rfl⟩
    have zero : ∀ j, i < j → x j = 0 := by
      intro j ij
      by_contra hj
      let S := {t : Fin n | i < t ∧ x t ≠ 0}
      obtain ⟨t,⟨it,ne⟩,last⟩ := Set.exists_max_image S id S.toFinite ⟨j,ij,hj⟩
      apply ne
      apply (tri t).2.1
      have tailZero : ∀ u, t < u → x u = 0 := by
        intro u tu
        exact by_contra fun hu ↦ tu.not_ge (last u ⟨it.trans tu,hu⟩)
      rw [← (tri t).2.2 x tailZero]
      exact funext (off t it)
    exact ⟨x i,((tri i).2.2 x zero).symm⟩
  · rintro ⟨y,rfl⟩
    let x := fun j ↦ if j = i then y else 0
    have zero : ∀ j, i < j → x j = 0 := fun _ h ↦ ite_eq_right h.ne'
    have off : ∀ j, i < j → ∀ a, f x (p j a) = 0 := by
      intro j ij
      have eq := (tri j).2.2 x (fun u ju ↦ zero u (ij.trans ju))
      rw [zero j ij,(tri j).1] at eq
      exact congrFun eq
    refine ⟨⟨x,off⟩,?_⟩
    have eq := (tri i).2.2 x zero
    rw [show x i = y from ite_eq_left rfl] at eq
    exact eq

end GroupOptimization.GeneralDeltaIP.Readout

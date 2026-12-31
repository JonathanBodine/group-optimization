import GeneralDeltaChallenges.JumpUniform
import GeneralDeltaIP.JumpRows.Results
import GeneralDeltaIP.PacketSample.Results

namespace GroupOptimization.GeneralDeltaIP.Jump

open Border Track Packet Function

theorem crossing : Crossing := by
  intro R C S T K n k m A L p x z b B size visit prog recurs
  let u : Fin k := ⟨0, by omega⟩
  let v : Fin k := ⟨1, by omega⟩
  let w : Fin k := ⟨2, by omega⟩
  have uv : u < v := Nat.zero_lt_one
  have vw : v < w := by exact Nat.lt_succ_self 1
  have adjacent (i : Fin (m+2)) (j : Fin (m+1)) (h : i = j.castSucc ∨ i = j.succ) :
      arc B i j := by
    have test (a : Fin k) (ne : a ≠ v) :
        A.entry (z a i) (x v j) = L.base (p i) (x v j) ↔ loc L z i a < loc L z i v :=
      (L.read _ _ _ (visit.atRole a i)).trans (visit.test i j h a v ne)
    have read (a : Fin k) : A.entry (z a i) (x v j) =
        if a < v then B.upper i j else if v < a then B.lower i j else B.middle.entry i j :=
      congrArg (fun Z ↦ Z.entry (a, i) (v, j)) recurs
    intro eq
    have left := test u uv.ne
    have right := test w vw.ne'
    rw [read, ite_eq_left uv, eq] at left
    rw [read, ite_eq_right vw.not_gt, ite_eq_left vw] at right
    rcases prog i with inc | dec
    · exact (inc vw).not_gt (right.mp (left.mpr (inc uv)))
    · exact (dec uv).not_gt (left.mp (right.mpr (dec vw)))
  exact fun j ↦ ⟨adjacent _ j (.inl rfl), adjacent _ j (.inr rfl)⟩

theorem uniformVisits_of_rows (rows : SampleRows) : UniformVisits := by
  intro h m t size
  let Color := Fin (m+2) → Bool
  obtain ⟨r, select⟩ := sample (I := Fin (m+2)) (J := Fin (m+1)) h
    (Fintype.card Color) t size
  refine ⟨r, ?_⟩
  intro R C S T K _ _ n k A L p x b valid smallS smallT tight hs fam inj big
  obtain ⟨z, vz⟩ := rows L p x b tight fam
  have cleanX : clean x :=
    ⟨inj, fun j u v eq ↦ by_contra fun ne ↦ fam.separate u v ne j j eq⟩
  let col (u v : Fin k) : Color := fun i ↦ decide (loc L z i u < loc L z i v)
  obtain ⟨e, B, recurs, _, iz, ix, uniform⟩ := select smallS smallT (le_refl (Fintype.card Color))
    big A z x col valid (distinctRows L p x z b hs vz) cleanX
  have visit : Visits L p (x ∘ e) (z ∘ e) b :=
    { atRole := fun u ↦ vz.atRole (e u)
      ordered := fun i ↦ (vz.ordered i).comp e.injective
      apart := fun u v ↦ vz.apart (e u) (e v)
      test := fun i j adj u v ne ↦ vz.test i j adj (e u) (e v) (e.injective.ne ne) }
  have prog : progress L (z ∘ e) := by
    intro i
    let f := loc L (z ∘ e) i
    by_cases inc : ∃ u v, u < v ∧ f u < f v
    · obtain ⟨u, v, uv, lt⟩ := inc
      left
      intro a d ad
      have same : decide (f a < f d) = decide (f u < f v) := congrFun (uniform a d u v ad uv) i
      exact of_decide_eq_true (same.trans (decide_eq_true lt))
    · right
      intro u v uv
      exact lt_of_le_of_ne (le_of_not_gt fun lt ↦ inc ⟨u, v, uv, lt⟩)
        ((visit.ordered i).ne uv.ne')
  exact ⟨x ∘ e, z ∘ e, B, iz, ix, recurs, visit, prog,
    crossing L p _ _ b B size visit prog recurs⟩

end GroupOptimization.GeneralDeltaIP.Jump

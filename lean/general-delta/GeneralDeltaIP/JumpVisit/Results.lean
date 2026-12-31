import GeneralDeltaChallenges.JumpVisits
import GeneralDeltaIP.PacketSegment.Results

/-! # Rows immediately preceding the contacts of a family -/

namespace GroupOptimization.GeneralDeltaIP.Jump

open Track Packet Function

private theorem before_test {n : ℕ} {a b x y : Fin (n+1)}
    (ha : a.val + 1 = x.val) (hb : b.val + 1 = y.val) (ne : x ≠ y) :
    a < y ↔ a < b := by omega

theorem sampleRows : SampleRows := by
  intro R C S T K n k m A L p x b tightL fam
  let link : Fin (m+2) → Fin (m+1) := Fin.lastCases (Fin.last m) id
  have step (i : Fin (m+1)) : link i.castSucc = i := by simp [link]
  have last : link (Fin.last (m+1)) = Fin.last m := by simp [link]
  have select (u : Fin k) (i : Fin (m+2)) :
      ∃ r, L.place r = p i ∧ (L.pos r).val + 1 = (L.gap (p i) (x u (link i))).val := by
    apply tightL
    cases i using Fin.lastCases with
    | last => rw [last]; exact (fam.visit (Fin.last m) u).2
    | cast j => rw [step]; exact (fam.visit j u).1
  choose z place prior using select
  have depart (u : Fin k) (i : Fin (m+1)) :
      (L.pos (z u i.castSucc)).val + 1 = (L.gap (p i.castSucc) (x u i)).val := by
    simpa only [step] using prior u i.castSucc
  have arrive (u : Fin k) :
      (L.pos (z u (Fin.last (m+1)))).val + 1 = (finish L p x u).val := by
    simpa only [last,finish] using prior u (Fin.last (m+1))
  have distinct (i : Fin (m+2)) : Injective (fun u ↦ L.gap (p i) (x u (link i))) := by
    cases i using Fin.lastCases with
    | last => simp only [last]; exact fam.last
    | cast j => simp only [step]; exact (ends L p x b fam j).1
  refine ⟨z,place,?_,?_,?_⟩
  · intro i u v eq
    apply distinct i
    apply Fin.ext
    rw [← prior,← prior]
    exact congrArg (fun j : Fin (n+1) ↦ j.val + 1) eq
  · intro u v
    have first : (loc L z 0 u).val + 1 = (start L p x u).val := depart u 0
    have final : (loc L z (Fin.last (m+1)) v).val + 1 = (finish L p x v).val := arrive v
    have cross := fam.cross u v
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at cross ⊢ <;> omega
  rintro i j (rfl | rfl) u v ne
  · exact before_test (depart u j) (depart v j) (fun eq ↦ ne ((ends L p x b fam j).1 eq))
  cases j using Fin.lastCases with
  | last => exact before_test (arrive u) (arrive v) (fun eq ↦ ne (fam.last eq))
  | cast j =>
    have a := depart u j.succ
    have d := depart v j.succ
    have h := fam.spans j u v ne
    change L.pos (z u j.succ.castSucc) < L.gap (p j.succ.castSucc) (x v j.castSucc) ↔
      L.pos (z u j.succ.castSucc) < L.pos (z v j.succ.castSucc)
    simp only [max_lt_iff,lt_min_iff] at h
    omega

end GroupOptimization.GeneralDeltaIP.Jump

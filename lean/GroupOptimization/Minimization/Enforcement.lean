import GroupOptimization.Minimization.AuxiliaryCut

/-!
# Correctness of the pinned cut reduction
-/

namespace GroupOptimization.GroupSFM.Cut.Weighted

variable {n : ℕ} (W : Weighted n) {d : Presentation (Fin n)} {P Q X : Finset (Fin n)}

def penalty (A B X : Finset (Fin n)) (v : Fin n) :=
  if v ∈ X then (if v ∈ B then W.limit else 0)
  else (if v ∈ A then W.limit else 0)

theorem capacity_eq (d : Presentation (Fin n)) (P Q X : Finset (Fin n)) :
    (W.network d P Q).capacity X = W.cost X + W.shift +
      leaving (implications d W.limit) X +
      (∑ v, W.penalty (d.required ∪ P) (d.excluded ∪ Q) X v) +
      (if d.empty then W.limit else 0) := by
  have he : (∑ v, if v ∈ X then (W.network d P Q).sink v
      else (W.network d P Q).source v) = ∑ v, (W.fee X v +
        W.penalty (d.required ∪ P) (d.excluded ∪ Q) X v) := by
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : v ∈ X <;> simp [fee, penalty, network, hv]
  rw [Network.capacity, he, translate, Finset.sum_add_distrib]
  simp only [network, leaving_append]
  abel

theorem capacity_feasible (hx : X ∈ pin d.family P Q) :
    (W.network d P Q).capacity X = W.cost X + W.shift := by
  obtain ⟨h, hp, hq, hc⟩ := d.mem_pinned.mp hx
  have hz (v) : W.penalty (d.required ∪ P) (d.excluded ∪ Q) X v = 0 := by
    unfold penalty
    split
    · rename_i hv; exact ite_eq_right (Finset.disjoint_left.mp hq hv)
    · rename_i hv; exact ite_eq_right (fun h ↦ hv (hp h))
  simp [capacity_eq, implications_zero W.limit hc, hz, h]

/-- Lemma 5.2. A cut has capacity below c∞ exactly when its original vertices
satisfy the inclusions, exclusions and implications. -/
theorem feasible_iff :
    (W.network d P Q).capacity X < W.limit ↔ X ∈ pin d.family P Q := by
  refine ⟨?_, fun hx ↦ by rw [W.capacity_feasible hx]; exact (W.bounds _).2⟩
  intro h
  rw [capacity_eq] at h
  let a := W.penalty (d.required ∪ P) (d.excluded ∪ Q) X
  have ha (v) : 0 ≤ a v := by
    unfold a penalty
    split_ifs <;> first | exact W.limit_pos.le | exact le_rfl
  have h1 := (W.bounds X).1
  have h2 := leaving_nonneg (implications_nonneg d W.limit_pos.le) X
  have h3 : 0 ≤ ∑ v, a v := Finset.sum_nonneg fun v _ ↦ ha v
  have h4 : 0 ≤ if d.empty then W.limit else 0 := by split; exact W.limit_pos.le; rfl
  have hv (v) : a v < W.limit := by
    have hl := Finset.single_le_sum (f := a) (fun i _ ↦ ha i) (Finset.mem_univ v)
    linarith [h]
  apply d.mem_pinned.mpr
  refine ⟨?_, ?_, ?_, closed_of_lt W.limit_pos.le (by linarith [h])⟩
  · cases e : d.empty with
    | false => rfl
    | true => simp only [e, ite_true] at h; linarith
  · intro v hmem
    by_contra hn
    exact lt_irrefl _ (show W.limit < W.limit by simpa [a, penalty, hn, hmem] using hv v)
  · refine Finset.disjoint_left.mpr fun v hx hmem ↦ ?_
    exact lt_irrefl _ (show W.limit < W.limit by simpa [a, penalty, hx, hmem] using hv v)

end GroupOptimization.GroupSFM.Cut.Weighted

import GeneralDeltaChallenges.SortedScore
import GeneralDeltaIP.SortedLift.Results

/-! # Prices and witnesses for arbitrary numbers of layers -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Site

open Matrix Finset

variable {n k N M : ℕ} {D : Site n k} {h r : Fin 3 → ℤ} {x y : Fin n → ℤ}

private theorem finite (D : Site n k) (h : Fin 3 → ℤ) :
    {x | D.accepts h x}.Finite :=
  (Set.Finite.pi (fun i ↦ Set.finite_Icc (D.I.lower i) (D.I.upper i))).subset
    fun _ hx i _ ↦ hx.1 i

theorem accepts.le_score (hx : D.accepts h x) : D.w ⬝ᵥ x ≤ D.score h :=
  le_csSup ((finite D h).image _).bddAbove ⟨x,hx,rfl⟩

theorem attained (hh : D.feasible h) : ∃ x, D.accepts h x ∧ D.w ⬝ᵥ x = D.score h := by
  obtain ⟨x,hx⟩ := hh
  let A := (finite D h).toFinset
  have mem (y) : y ∈ A ↔ D.accepts h y := Set.Finite.mem_toFinset _
  obtain ⟨y,hy,top⟩ := A.exists_max_image (fun y ↦ D.w ⬝ᵥ y) ⟨x,(mem x).mpr hx⟩
  refine ⟨y,(mem y).mp hy, ((mem y).mp hy).le_score.antisymm ?_⟩
  refine csSup_le ?_ ?_
  · exact ⟨_,x,hx,rfl⟩
  rintro _ ⟨z,hz,rfl⟩
  exact top z ((mem z).mpr hz)

theorem accepts.total_one (hx : D.accepts h x) : D.total h 1 x :=
  ⟨fun i ↦ by simpa using hx.1 i,hx.2⟩

theorem total.add (hx : D.total h N x) (hy : D.total r M y) :
    D.total (h+r) (N+M) (x+y) := by
  constructor
  · intro i
    rw [Nat.cast_add,add_mul,add_mul,Pi.add_apply]
    exact ⟨add_le_add (hx.1 i).1 (hy.1 i).1,add_le_add (hx.1 i).2 (hy.1 i).2⟩
  obtain ⟨v,hv⟩ := hx.2
  obtain ⟨w,hw⟩ := hy.2
  refine ⟨v+w,?_⟩
  rw [mulVec_add,hv,hw]
  ext i
  simp only [Gain.realGain,shift,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  push_cast
  ring

theorem sum_words {p : Fin N → Fin 3 → ℤ} {z : Fin N → Fin n → ℤ}
    (hz : ∀ j, D.accepts (p j) (z j)) : D.total (∑ j, p j) N (∑ j, z j) := by
  induction N with
  | zero =>
    simp only [sum_empty,univ_eq_empty]
    refine ⟨fun i ↦ by simp,0,?_⟩
    ext i
    simp [shift,Gain.realGain]
  | succ N ih =>
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,add_comm (p 0),add_comm (z 0)]
    exact (ih (p := fun j ↦ p j.succ) (z := fun j ↦ z j.succ)
      (fun j ↦ hz j.succ)).add (hz 0).total_one

/-- Sorted splitting gives a simultaneous upper bound on the profit of a total. -/
theorem total.price (hx : D.total h N x) (ok : D.Valid) (pos : 0 < N) :
    (∀ j, D.feasible (layer N h j)) ∧ D.w ⬝ᵥ x ≤ ∑ j, D.score (layer N h j) := by
  obtain ⟨_,_,_,g⟩ := ok
  obtain ⟨z,rfl,_,hz⟩ := sortedLift pos g hx.1 hx.2
  refine ⟨fun j ↦ ⟨_,hz j⟩,?_⟩
  rw [dotProduct_sum]
  exact sum_le_sum fun j _ ↦ accepts.le_score (D := D) (hz j)

/-- Conversely, independent optimal choices in every layer attain the bound. -/
theorem total_attained (pos : 0 < N) (hh : ∀ j, D.feasible (layer N h j)) :
    ∃ x, D.total h N x ∧ D.w ⬝ᵥ x = ∑ j, D.score (layer N h j) := by
  choose z hz value using fun j ↦ attained (hh j)
  have all := sum_words hz
  rw [layer_sum h pos] at all
  exact ⟨_,all,by rw [dotProduct_sum]; exact sum_congr rfl (fun i _ ↦ value i)⟩

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Site

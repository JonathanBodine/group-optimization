import GeneralDeltaChallenges.PacketSegment

/-! # The first repetition in a projected itinerary -/

namespace GroupOptimization.GeneralDeltaIP.Packet

open Function Finset
open scoped Classical

private theorem first_repeat {K : Type} {n : ℕ} (f : Fin n → K) (bad : ¬Injective f) :
    ∃ a b : Fin n, a < b ∧ f a = f b ∧ Set.InjOn f (Set.Iio b) := by
  let D := univ.filter (fun b ↦ ∃ a, a < b ∧ f a = f b)
  have hit (i j : Fin n) (lt : i < j) (eq : f i = f j) : j ∈ D :=
    mem_filter.mpr ⟨mem_univ j,i,lt,eq⟩
  have live : D.Nonempty := by
    by_contra empty
    apply bad
    intro i j eq
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact (empty ⟨j,hit i j lt eq⟩).elim
    · rfl
    exact (empty ⟨i,hit j i gt eq.symm⟩).elim
  obtain ⟨a,lt,eq⟩ := (mem_filter.mp (D.min'_mem live)).2
  refine ⟨a,D.min' live,lt,eq,?_⟩
  intro i hi j hj same
  rcases lt_trichotomy i j with ij | rfl | ji
  · exact (not_le.mpr (Set.mem_Iio.mp hj) (D.min'_le _ (hit i j ij same))).elim
  · rfl
  exact (not_le.mpr (Set.mem_Iio.mp hi) (D.min'_le _ (hit j i ji same.symm))).elim

theorem shorter : Shorter := by
  intro K J m g p good bad
  let f (i : Fin (m+1)) := g (p i.castSucc)
  obtain ⟨a,b,lt,eq,inj⟩ := first_repeat f (fun h ↦ bad ⟨congrArg g good.1,h⟩)
  let r := b.val - a.val - 1
  have len : a.val + (r+1) = b.val := by unfold r; omega
  let i (l : Fin (r+2)) : Fin (m+2) := ⟨a.val + l.val,by omega⟩
  let j (l : Fin (r+1)) : Fin (m+1) := ⟨a.val + l.val,by omega⟩
  have first : i 0 = a.castSucc := rfl
  have last : i (Fin.last (r+1)) = b.castSucc := Fin.ext len
  have early (l : Fin (r+1)) : j l ∈ Set.Iio b := by
    change a.val + l.val < b.val
    omega
  refine ⟨r,by omega,i,j,⟨fun _ ↦ rfl,fun _ ↦ rfl⟩,?_,?_,?_⟩
  · rw [first,last]
    exact fun h ↦ lt.ne (good.2 h)
  · simp only [comp_apply, first, last]
    exact eq
  intro l s same
  have e := congrArg Fin.val (inj (early l) (early s) same)
  exact Fin.ext (Nat.add_left_cancel e)

end GroupOptimization.GeneralDeltaIP.Packet

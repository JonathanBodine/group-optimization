import GeneralDeltaIP.Paper3.BlocksSwap
import GeneralDeltaIP.TableSelect.Results

/-!
# Growing witnesses to a stopping point without knowing the bound
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Function TableCluster
open Module (finrank)
open scoped Classical

namespace Test


variable {K I E W : Type} [Field K] [Fintype E]
    {P S T H : Set E} {s : W → Set E} {L : Set W}

/-- Adding one mark from each of two distinct unused clusters. -/
theorem insert_allowed (lay : Layout P s) (old : Allowed s L S T)
    {i j : W} {x y : E} (li : i ∈ L) (ne : i ≠ j)
    (fi : i ∉ touched s S T) (fj : j ∉ touched s S T)
    (hx : x ∈ s i) (hy : y ∈ s j) :
    Allowed s L (insert x S) (insert y T) := by
  have neq : x ≠ y := fun h ↦ Set.disjoint_left.mp (lay.apart _ _ ne) (h ▸ hx) hy
  refine ⟨Set.insert_subset (Set.mem_iUnion₂.mpr ⟨i,li,hx⟩) old.1,
    Set.insert_subset (Set.mem_iUnion.mpr ⟨j,hy⟩) old.2.1,Set.disjoint_left.mpr ?_,?_⟩
  · rintro z (h|h) (k|k)
    · exact neq (h.symm.trans k)
    · exact fi ⟨z,Or.inr k,h.symm ▸ hx⟩
    · exact fj ⟨z,Or.inl h,k.symm ▸ hy⟩
    exact Set.disjoint_left.mp old.2.2.1 h k
  intro v
  by_cases hit : v ∈ touched s S T
  · refine le_trans (Set.ncard_le_ncard ?_) (old.2.2.2 v)
    rintro z ⟨(h|h)|(h|h),hv⟩
    · exact (Set.disjoint_left.mp (lay.apart i v (fun eq ↦ fi (eq.symm ▸ hit)))
        hx (h ▸ hv)).elim
    · exact ⟨Or.inl h,hv⟩
    · exact (Set.disjoint_left.mp (lay.apart j v (fun eq ↦ fj (eq.symm ▸ hit)))
        hy (h ▸ hv)).elim
    exact ⟨Or.inr h,hv⟩
  have pair {z} (hz : z ∈ (insert x S ∪ insert y T) ∩ s v) : z = x ∨ z = y := by
    rcases hz with ⟨(h|h)|(h|h),hv⟩
    · exact Or.inl h
    · exact (hit ⟨z,Or.inl h,hv⟩).elim
    · exact Or.inr h
    exact (hit ⟨z,Or.inr h,hv⟩).elim
  by_cases iv : i = v
  · subst v
    apply Set.ncard_le_one_iff_subsingleton.mpr
    have eq {z} (hz : z ∈ (insert x S ∪ insert y T) ∩ s i) : z = x :=
      (pair hz).resolve_right (fun h ↦ Set.disjoint_left.mp (lay.apart _ _ ne) (h ▸ hz.2) hy)
    exact fun _ ha _ hb ↦ (eq ha).trans (eq hb).symm
  apply Set.ncard_le_one_iff_subsingleton.mpr
  have eq {z} (hz : z ∈ (insert x S ∪ insert y T) ∩ s v) : z = y :=
    (pair hz).resolve_left (fun h ↦ Set.disjoint_left.mp (lay.apart _ _ iv) hx (h ▸ hz.2))
  exact fun _ ha _ hb ↦ (eq ha).trans (eq hb).symm

def Stopped (P H S T : Set E) (s : W → Set E) (L : Set W) (a b : E → E → K) :=
  ∀ i ∈ L, i ∉ touched s S T → ∀ j, i ≠ j → j ∉ touched s S T →
    ∀ y ∈ s j, ¬ Reaches P H (s i) a b y

variable [Fintype I] {M : Matrix I E K} {p : I → E}

/-- The initial witness uses only identity columns. Each iteration
adds one mark on either side along a shortest path and changes only
the common pivots on that path. -/
inductive History (M : Matrix I E K) (p : I → E) (P : Set E) (s : W → Set E) (L : Set W) :
    Set E → Set E → ℕ → Set E → Prop
  | initial : History M p P s L ∅ ∅ 0 (Set.range p)
  | next {S T H : Set E} {m n : ℕ} {i j : W} {y : E} {a b : E → E → K} {q c : ℕ → E} :
      History M p P s L S T m H →
      Coeff M (H ∪ S) a → Coeff M (H ∪ T) b →
      i ∈ L → i ∉ touched s S T → i ≠ j → j ∉ touched s S T → y ∈ s j →
      Shortest P H (s i) a b y n q c →
      History M p P s L (insert (c 0) S) (insert y T) (m+1) (swapSet H n q c)

theorem run_to_stop (lay : Layout P s) (r : ℕ) {m : ℕ}
    (w : Witness M P S T m H) (valid : Allowed s L S T)
    (past : History M p P s L S T m H) (left : H.ncard ≤ r) :
    ∃ S T m H a b, Allowed s L S T ∧ Witness M P S T m H ∧
      History M p P s L S T m H ∧ Coeff M (H ∪ S) a ∧ Coeff M (H ∪ T) b ∧
      Stopped P H S T s L a b := by
  induction r using Nat.strong_induction_on generalizing S T m H with
  | ind r ih =>
    have size := w.size
    obtain ⟨a,ha⟩ := coefficients _ w.first ((Set.ncard_union_le _ _).trans
      (by rw [w.a,size]))
    obtain ⟨b,hb⟩ := coefficients _ w.second ((Set.ncard_union_le _ _).trans
      (by rw [w.b,size]))
    by_cases stop : Stopped P H S T s L a b
    · exact ⟨S,T,m,H,a,b,valid,w,past,ha,hb,stop⟩
    unfold Stopped at stop
    push Not at stop
    obtain ⟨i,li,fi,j,ne,fj,y,hy,reach⟩ := stop
    obtain ⟨n,q,c,path⟩ := shortest reach
    have next := path.augment w ha hb (fun h ↦ fi ⟨_,Or.inl h,path.start⟩)
      (fun h ↦ fj ⟨_,Or.inr h,hy⟩)
    have allowed := insert_allowed lay valid li ne fi fj path.start hy
    exact ih _ (lt_of_lt_of_le path.gains_one left) next allowed
      (.next past ha hb li fi ne fj hy path) le_rfl

theorem stop_test (id : Identity M p) (inside : Set.range p ⊆ P)
    (lay : Layout P s) (L : Set W) :
    ∃ S T m H a b, Allowed s L S T ∧ Witness M P S T m H ∧
      History M p P s L S T m H ∧ Coeff M (H ∪ S) a ∧ Coeff M (H ∪ T) b ∧
      Stopped P H S T s L a b :=
  run_to_stop lay _ (exists_empty id inside) (by simp [Allowed]) .initial le_rfl

end Test

end GroupOptimization.GeneralDeltaIP.Paper.S3

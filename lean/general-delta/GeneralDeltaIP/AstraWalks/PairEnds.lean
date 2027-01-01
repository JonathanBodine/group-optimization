import GeneralDeltaChallenges.AstraWalksChains

/-! # Pairing the gaps which join like endpoints -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}


namespace Wiring

variable {J : Type} {r : J → Bool} {s : Equiv.Perm J}

structure Match (r : J → Bool) (s : Equiv.Perm J) where
  p : J → J
  inv : Function.Involutive p
  color : ∀ i, r (p i) = r (s i)
  fixed : ∀ i, r i = r (s i) → p i = i

theorem match_exists [Fintype J] (r : J → Bool) (s : Equiv.Perm J) : Nonempty (Match r s) := by
  let A i := r i = false ∧ r (s i) = true
  let B i := r i = true ∧ r (s i) = false
  have eq : Fintype.card {i // A i} = Fintype.card {i // B i} := by
    let b i := if r i then 1 else (0 : ℕ)
    have each (i) : (if A i then 1 else 0) + b i = (if B i then 1 else 0) + b (s i) := by
      unfold A B b
      cases r i <;> cases r (s i) <;> simp
    have total := sum_congr (s₁ := univ) rfl (fun i _ ↦ each i)
    rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp s b] at total
    rw [Fintype.card_subtype,Fintype.card_subtype]
    simpa only [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using Nat.add_right_cancel total
  let e := Fintype.equivOfCardEq eq
  let p i := if a : A i then (e ⟨i,a⟩).val else if b : B i then (e.symm ⟨i,b⟩).val else i
  have no {i} (b : B i) : ¬ A i := by simp [A,b.1]
  have left (i : {i // A i}) : p i.val = (e i).val := by simp [p,i.2]
  have right (i : {i // B i}) : p i.val = (e.symm i).val := by simp [p,no i.2,i.2]
  refine ⟨⟨p,?_,?_,?_⟩⟩
  · intro i
    by_cases a : A i
    · rw [left ⟨i,a⟩,right,e.symm_apply_apply]
    by_cases b : B i
    · rw [right ⟨i,b⟩,left,e.apply_symm_apply]
    simp [p,a,b]
  · intro i
    by_cases a : A i
    · rw [left ⟨i,a⟩,a.2]
      exact (e ⟨i,a⟩).2.1
    by_cases b : B i
    · rw [right ⟨i,b⟩,b.2]
      exact (e.symm ⟨i,b⟩).2.1
    have same : r i = r (s i) := by unfold A at a; unfold B at b; grind
    simpa only [p,dite_eq_right a,dite_eq_right b] using same
  intro i eq
  have a : ¬ A i := by unfold A; grind
  have b : ¬ B i := by unfold B; grind
  simp [p,a,b]

namespace Match

variable (M : Match r s)

theorem next (i) : r (s (M.p i)) = r i := by rw [← M.color,M.inv i]

def tag (i : J) := if r i then M.p i else i

theorem paired (i) : M.tag (M.p i) = M.tag i := by
  unfold tag
  rw [M.inv i,M.color]
  by_cases e : r i = r (s i)
  · simp [M.fixed i e]
  cases u : r i <;> cases v : r (s i) <;> simp_all

theorem large [Fintype J] : Fintype.card J ≤ 2*(univ.image M.tag).card := by
  let D := univ.image M.tag
  have sub : univ ⊆ D ∪ D.image M.p := by
    intro i _
    have m : M.tag i ∈ D := mem_image_of_mem _ (mem_univ i)
    by_cases p : r i
    · exact mem_union_right _ (mem_image.mpr ⟨_,m,by simp [tag,p,M.inv i]⟩)
    exact mem_union_left _ (by simpa [tag,p] using m)
  rw [two_mul,← card_univ]
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))

def src (i : J) := if r i then M.tag i else M.tag (s.symm i)
def dst (i : J) := if r i then M.tag (s.symm i) else M.tag i

def wire : Equiv.Perm J where
  toFun i := if r i then s (M.p i) else M.p (s.symm i)
  invFun i := if r i then M.p (s.symm i) else s (M.p i)
  left_inv i := by
    dsimp only
    cases h : r i <;> simp [M.next,M.color,h,M.inv _]
  right_inv i := by
    dsimp only
    cases h : r i <;> simp [M.next,M.color,h,M.inv _]

theorem close (i : J) : M.dst (M.wire i) = M.src i := by
  cases h : r i <;> simp [dst,src,wire,h,M.next,M.color,M.paired]

end Match
end Wiring
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails

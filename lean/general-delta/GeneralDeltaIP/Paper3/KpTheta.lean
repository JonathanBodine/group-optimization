import GeneralDeltaIP.Paper3.KpSample
import GeneralDeltaIP.GroupSplit.Results

/-! # Extending consistent readings on binary elementary words -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E T V M C : Type} [Fintype E] [Fintype T] [Fintype V] [Fintype M] [Fintype C]
  {B : Relations.Rel E T} {q : Arc T → E} {L X U : Space E}
  {I J : Set E} {k h r : ℕ}

variable {e : E} {x y w : Bits E}

theorem through_support (hx : x ∈ X) (he : e ∈ support x) :
    ∃ z, Pair.Elementary X z ∧ e ∈ support z ∧ support z ⊆ support x := by
  let Z := center X (support x)ᶜ
  have mem : x ∈ Z := Wing.mem_center_iff.mpr ⟨hx,fun _ hi ↦ not_ne_iff.mp hi⟩
  by_contra! fail
  have sub : Z ≤ LinearMap.ker (LinearMap.proj e : Bits E →ₗ[ZMod 2] ZMod 2) := by
    apply (span_elementary Z).trans
    apply Submodule.span_le.mpr
    intro z hz
    apply LinearMap.mem_ker.mpr
    by_contra live
    apply fail z (Generation.unpin hz) live
    intro i hi
    by_contra out
    exact hi ((Wing.mem_center_iff.mp (show z ∈ Z from hz.1)).2 i out)
  exact he (LinearMap.mem_ker.mp (sub mem))

omit [Fintype E] in
theorem tighten_union (hy : Pair.Elementary X y) (ey : e ∈ support y)
    (ex : e ∈ support x) (hw : w ∈ X) (nz : w ≠ 0) (sub : support w ⊆ support (x+y)) :
    support (x+w) ∪ support y ⊂ support x ∪ support y := by
  rw [support_add] at sub ⊢
  constructor
  · rintro i ((h|h)|h)
    · exact Or.inl h.1
    · exact (sub h.1).imp (fun a ↦ a.1) (fun b ↦ b.1)
    exact Or.inr h
  intro back
  have le : support w ⊆ support y := by
    intro i hi
    rcases sub hi with h|h
    · rcases back (Or.inl h.1) with (a|a)|a
      · exact False.elim (a.2 hi)
      · exact False.elim (a.2 h.1)
      exact a
    exact h.1
  exact (sub (hy.2.2 _ hw nz le ey)).elim (fun h ↦ h.2 ey) (fun h ↦ h.2 ex)

/-- Any two elementary words through a common coordinate are joined through
that coordinate by a chain of elementary differences. -/
theorem theta_constant (f : Bits E → Bits M)
    (step : ∀ a b, Pair.Elementary X a → Pair.Elementary X b →
      e ∈ support a → e ∈ support b → Pair.Elementary X (a+b) → f a = f b)
    (n : ℕ) (hx : Pair.Elementary X x) (hy : Pair.Elementary X y)
    (ex : e ∈ support x) (ey : e ∈ support y) (bound : (support x ∪ support y).ncard ≤ n) :
    f x = f y := by
  induction n using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    by_cases same : x = y
    · rw [same]
    have mem := X.add_mem hx.1 hy.1
    have ne : x+y ≠ 0 := by
      intro eq
      exact same (by simpa only [add_assoc,twice,add_zero,zero_add] using congrArg (· + y) eq)
    by_cases min : ∀ w ∈ X, w ≠ 0 → support w ⊆ support (x+y) → support (x+y) ⊆ support w
    · exact step x y hx hy ex ey ⟨mem,ne,min⟩
    push Not at min
    obtain ⟨w,hw,nz,sub,strict⟩ := min
    have miss : e ∉ support w := by
      intro hit
      rw [support_add] at sub
      exact (sub hit).elim (fun h ↦ h.2 ey) (fun h ↦ h.2 ex)
    obtain ⟨z,hz,ez,sz⟩ := through_support (X.add_mem hx.1 hw)
      (show e ∈ support (x+w) by rw [support_add]; exact Or.inl ⟨ex,miss⟩)
    have yz : support z ∪ support y ⊂ support x ∪ support y :=
      Set.ssubset_of_subset_of_ssubset (Set.union_subset_union_left _ sz)
        (tighten_union hy ey ex hw nz sub)
    let w' := (x+y)+w
    have sub' : support w' ⊆ support (y+x) := by
      rw [add_comm y x]
      unfold w'
      rw [support_add (x+y) w]
      exact fun _ h ↦ h.elim (fun a ↦ a.1) (fun a ↦ sub a.1)
    have nz' : w' ≠ 0 := by
      intro eq
      have h : x+y = w := by
        simpa only [w',add_assoc,twice,add_zero,zero_add] using congrArg (· + w) eq
      exact strict (h ▸ Set.Subset.rfl)
    have sz' : support z ⊆ support (y+w') := by
      rwa [show y+w' = x+w by unfold w'; rw [← add_assoc,add_left_comm,twice,add_zero]]
    have xz : support z ∪ support x ⊂ support x ∪ support y := by
      rw [Set.union_comm (support x) (support y)]
      exact Set.ssubset_of_subset_of_ssubset (Set.union_subset_union_left _ sz')
        (tighten_union hx ex ey (X.add_mem mem hw) nz' sub')
    exact (ih _ (lt_of_lt_of_le (Set.ncard_lt_ncard xz) bound) hz hx ez ex le_rfl).symm.trans
      (ih _ (lt_of_lt_of_le (Set.ncard_lt_ncard yz) bound) hz hy ez ey le_rfl)


/-- It suffices to test the three-term identities. No conditions on values off
the elementary words of X are required. -/
theorem realize_theta (f : Bits E → Bits M)
    (h : ∀ x y, Pair.Elementary X x → Pair.Elementary X y →
      Pair.Elementary X (x+y) → f (x+y) = f x + f y) :
    ∃ g : Bits E →ₗ[ZMod 2] Bits M, ∀ x, Pair.Elementary X x → g x = f x := by
  induction X using WellFounded.induction (measure (fun Y : Space E ↦ finrank (ZMod 2) Y)).wf with
  | h X ih =>
    by_cases he : ∃ x, Pair.Elementary X x
    · obtain ⟨x,hx⟩ := he
      obtain ⟨e,he⟩ := Function.ne_iff.mp hx.2.1
      let Y := center X {e}
      have lt : Y < X := lt_of_le_not_ge inf_le_left
        (fun le ↦ he ((Wing.mem_center_iff.mp (le hx.1)).2 e rfl))
      obtain ⟨g,hg⟩ := ih Y (Submodule.finrank_lt_finrank_of_lt lt)
        (fun a b ha hb hab ↦ h a b (Generation.unpin ha) (Generation.unpin hb) (Generation.unpin hab))
      let F (w) := f w + g w
      have step (a b) (ha : Pair.Elementary X a) (hb : Pair.Elementary X b)
          (ea : e ∈ support a) (eb : e ∈ support b) (ab : Pair.Elementary X (a+b)) :
          F a = F b := by
        have mem : a+b ∈ Y := by
          refine Wing.mem_center_iff.mpr ⟨ab.1,?_⟩
          rintro i (rfl : i = e)
          exact (by decide : ∀ u v : ZMod 2, u ≠ 0 → v ≠ 0 → u+v = 0) _ _ ea eb
        have eq := hg _ (Restore.smaller ab inf_le_left mem)
        rw [map_add,h a b ha hb ab] at eq
        have zero : F a + F b = 0 := by
          unfold F
          rw [add_add_add_comm,eq,twice]
        simpa only [add_assoc,twice,add_zero,zero_add] using congrArg (· + F b) zero
      refine ⟨g + (LinearMap.proj e).smulRight (F x),?_⟩
      intro y hy
      change g y + y e • F x = _
      by_cases out : y e = 0
      · have mem : y ∈ Y := Wing.mem_center_iff.mpr ⟨hy.1,by simpa using out⟩
        rw [out,zero_smul,add_zero,hg y (Restore.smaller hy inf_le_left mem)]
      have eq := theta_constant F step _ hx hy he out le_rfl
      rw [(by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ out,one_smul,eq]
      unfold F
      rw [add_left_comm,twice,add_zero]
    exact ⟨0,fun x hx ↦ False.elim (he ⟨x,hx⟩)⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp

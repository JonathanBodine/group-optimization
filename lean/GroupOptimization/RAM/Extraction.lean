import Challenges.Model

/-! # Extracting witnesses from tabulations and loops -/

noncomputable section
namespace GroupOptimization.GroupSFM.Machine.RunSpec

variable {x : Value}

def extracts (R : RunSpec) (H : Value → Cost → Value → Prop) :=
  ∀ x post, R x post → ∃ t y, H x t y ∧ post t y

theorem tab_extract {R H} (h : extracts R H) {n : ℕ}
    {post : (Fin n → Cost) → (Fin n → Value) → Prop} (hr : tabRuns R x n post) :
    ∃ t f, (∀ i, H (.pair x (.idx i.val)) (t i) (f i)) ∧ post t f := by
  induction n with
  | zero => exact ⟨_,_,fun i ↦ i.elim0,hr⟩
  | succ n ih =>
    rw [tabRuns] at hr
    obtain ⟨t,f,ht,hh⟩ := ih hr
    obtain ⟨b,z,hz,he⟩ := h _ _ hh
    refine ⟨_,_,?_,he⟩
    intro i
    cases i using Fin.lastCases with
    | last => simpa using hz
    | cast i => simpa using ht i

theorem loop_extract {R H} (h : extracts R H) {n : ℕ} {init : Value}
    {post : (Fin n → Cost) → Value → Prop} (hr : loopRuns R x init n post) :
    ∃ (t : Fin n → Cost) (f : ℕ → Value), f 0 = init ∧
      (∀ i, H (.pair x (.pair (.idx i.val) (f i.val))) (t i) (f (i.val+1))) ∧ post t (f n) := by
  induction n with
  | zero => exact ⟨_,fun _ ↦ init,rfl,fun i ↦ i.elim0,hr⟩
  | succ n ih =>
    rw [loopRuns] at hr
    obtain ⟨t,f,hf,ht,hh⟩ := ih hr
    obtain ⟨b,z,hz,he⟩ := h _ _ hh
    let g := fun i ↦ if i ≤ n then f i else z
    refine ⟨_,g,by simp [g,hf],?_,by simpa [g] using he⟩
    intro i
    cases i using Fin.lastCases with
    | last => simpa [g] using hz
    | cast i => simpa [g,i.isLt.le,i.isLt,Nat.succ_le_of_lt i.isLt] using ht i

end GroupOptimization.GroupSFM.Machine.RunSpec

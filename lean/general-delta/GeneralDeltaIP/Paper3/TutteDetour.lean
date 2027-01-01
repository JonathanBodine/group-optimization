import GeneralDeltaIP.Paper3.TutteAgree

/-!
# Bypassing an internal column of a connecting path by one pivot
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Tutte

open Binary Relations Function Matrix
open Module (finrank)
open scoped Classical


variable {I J K : Type} {A T : Matrix I J ℤ} {B : Matrix I J (ZMod 2)}
    {a b x y : I} {e f c d : J}


theorem crossing {S : Set J} (h : Linked B S a b)
    {R : Set I} (ha : a ∈ R) (hb : b ∉ R) :
    ∃ c ∈ S, ∃ i ∈ R, B i c ≠ 0 ∧ ∃ x ∉ R, B x c ≠ 0 := by
  by_contra! stuck
  let p (i) : ZMod 2 := if i ∈ R then 0 else 1
  have fix : Fixed B S p := by
    intro c hc i u x v
    have iff : i ∈ R ↔ x ∈ R :=
      ⟨fun hi ↦ by by_contra off; exact v (stuck c hc i hi u x off),
        fun hx ↦ by by_contra off; exact u (stuck c hc x hx v i off)⟩
    simp [p,iff]
  simpa [p,ha,hb] using h p fix

theorem pivot_static (u : B x d ≠ 0) (off : B a d = 0) (c : J) :
    pivot B x d a c = B a c := by
  rw [binary_entry u]
  split <;> simp [off]

theorem detour {S : Set J} (h : Linked B S a b) (ha : B a d = 0) (hb : B b d = 0)
    (broken : ¬ Linked B (S \ {d}) a b) :
    ∃ x, B x d ≠ 0 ∧ Linked (pivot B x d) (S \ {d}) a b := by
  obtain ⟨p,col,pa,pb⟩ := separate broken
  by_contra! bad
  have exists_sep (x : I) : ∃ q, B x d ≠ 0 → Separates (pivot B x d) (S \ {d}) a b q := by
    by_cases nz : B x d ≠ 0
    · obtain ⟨q,sep⟩ := separate (bad x nz)
      exact ⟨q,fun _ ↦ sep⟩
    exact ⟨0,fun h' ↦ (nz h').elim⟩
  choose q sep using exists_sep
  let R := {i | p i = 0 ∧ B i d = 0 ∧ ∀ x, B x d ≠ 0 → q x i = 0}
  have ar : a ∈ R := ⟨pa,ha,fun x hx ↦ (sep x hx).2.1⟩
  have br : b ∉ R := fun m ↦ zero_ne_one (m.1.symm.trans pb)
  obtain ⟨c,hc,i,hi,ic,x,hx,xc⟩ := crossing h ar br
  have cd : c ≠ d := by rintro rfl; exact ic hi.2.1
  have px := (col c ⟨hc,cd⟩ x xc i ic).trans hi.1
  have xd : B x d ≠ 0 := by
    intro zero
    apply hx
    refine ⟨px,zero,fun y yd ↦ ?_⟩
    have xx : pivot B y d x c ≠ 0 := by rw [pivot_static yd zero]; exact xc
    have ii : pivot B y d i c ≠ 0 := by rw [pivot_static yd hi.2.1]; exact ic
    exact ((sep y yd).1 c ⟨hc,cd⟩ x xx i ii).trans (hi.2.2 y yd)
  obtain ⟨fixed,qa,qb⟩ := sep x xd
  have dark (y : I) (yd : B y d ≠ 0) (py : p y ≠ 0) : q x y = 0 := by
    have zero : B y c = 0 := by
      by_contra nz
      exact py ((col c ⟨hc,cd⟩ y nz x xc).trans px)
    have yx : y ≠ x := by rintro rfl; contradiction
    have yy : pivot B x d y c ≠ 0 := by
      rw [binary_entry xd,ite_eq_right (not_or.mpr ⟨yx,cd⟩),zero,zero_add]
      exact mul_ne_zero yd xc
    have ii : pivot B x d i c ≠ 0 := by rw [pivot_static xd hi.2.1]; exact ic
    exact (fixed c ⟨hc,cd⟩ y yy i ii).trans (hi.2.2 x xd)
  let w (j) := p j * q x j
  have black (y) (yd : B y d ≠ 0) : w y = 0 := by
    by_cases low : p y = 0
    · simp [w,low]
    simp [w,dark y yd low]
  have agree : Fixed B S w := by
    intro j hj l lj r rj
    by_cases same : j = d
    · subst j
      rw [black l lj,black r rj]
    have eq := col j ⟨hj,same⟩ l lj r rj
    by_cases miss : B x j = 0
    · have keep (z) : pivot B x d z j = B z j := by
        rw [binary_entry xd]; split <;> simp [miss]
      have yl : pivot B x d l j ≠ 0 := by rw [keep]; exact lj
      have yr : pivot B x d r j ≠ 0 := by rw [keep]; exact rj
      exact congrArg₂ (· * ·) eq (fixed j ⟨hj,same⟩ l yl r yr)
    have low := (col j ⟨hj,same⟩ r rj x miss).trans px
    simp [w,eq,low]
  simpa [w,pa,pb,qb] using h w agree

theorem Fault.ends [Fintype I] [Fintype J] (h : Fault A e f a b)
    (safe : Safe (red A)) (hd : d ∈ ordinary e f) :
    red A a d ≠ 0 ∨ red A b d ≠ 0 := by
  by_contra! miss
  obtain ⟨x,nz,link⟩ := detour h.linked miss.1 miss.2 (h.remove_column safe hd)
  have neq := (h.both.bit h.ne x d).not.mp nz
  have unit : |A x d| = 1 := le_antisymm (h.both.small h.ne x d) (abs_pos.mpr neq)
  have off {i} (zero : red A i d = 0) (j : J) (away : j ≠ d) :
      pivot A x d i j = A i j := by
    have ix : i ≠ x := by rintro rfl; contradiction
    simp [pivot,ix,away,(h.both.bit h.ne _ _).mp zero]
  have good : Safe (red (pivot A x d)) := by
    rw [red_pivot]
    exact safe.pivots (Pivots.step .base nz)
  have issue : Fault (pivot A x d) e f a b := by
    refine ⟨h.ne,h.both.pivot unit hd.1 hd.2,?_,?_⟩
    · rw [box,off miss.1 e (Ne.symm hd.1),off miss.2 f (Ne.symm hd.2),
        off miss.1 f (Ne.symm hd.2),off miss.2 e (Ne.symm hd.1)]
      exact h.bad
    rw [red_pivot]
    exact fun p col ↦ link p (fun j hj ↦ col j hj.1)
  apply issue.remove_column good hd
  rwa [red_pivot]

end Tutte

end GroupOptimization.GeneralDeltaIP.Paper.S3

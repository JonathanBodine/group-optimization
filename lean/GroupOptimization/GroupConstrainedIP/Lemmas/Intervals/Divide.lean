import GroupOptimization.GroupConstrainedIP.Lemmas.Intervals.Tables

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Intervals
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine LP Circuits Certificates FiniteBox
open scoped Classical
variable {p n m D : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {w : Fractions n} {s : LPSolver}

universe v
variable {Ω : Type v} {E : Env Ω} {r k h : Ω → ℕ}
  {M : ∀ i, Mat ℤ (r i) (k i)} {N : ∀ i, Mat ℤ (k i) (h i)}
  {X : ∀ i, Mat ℤ (k i) (k i)} {B : ∀ i, Vec ℤ (r i)}
  {V : ∀ i, Fin (r i) → Fractions (k i)} {W : ∀ i, Fractions (k i)}
  {C : ∀ i, Fractions (r i)} {L U : ∀ i, Vec (Option ℤ) (k i)}


theorem cut {z : Ω → Value} (hs : ∀ i, E.oracle i = silent)
    (hw : SP E (fun i ↦ .pair (z i) (.fractions (W i)))) (hr : SP E (fun i ↦ .idx (h i))) :
    ISP E (fun i ↦ .pair (z i) (.pair (.integerVector (left (W i) (h i)))
      (.integerVector (right (W i) (h i))))) := by
  have den : SP E (fun i ↦ .heights fun j ↦ ((W i).den j : ℤ)) :=
    hw.snd.snd.congr fun i ↦ by simp [Value.heights]
  have nums : SP E (fun i ↦ .heights (W i).num) := hw.snd.fst
  have q := nums.divArrayPass den hs (fun i j ↦ by exact_mod_cast (W i).pos j)
  refine (((hw.fst.both hr.castQ).integer hs).pair q).post hs fun D _ _ eq _ ↦ ?_
  have a := (Run.arg D).congr fun i ↦ congrFun eq i
  have f := a.snd.fst
  have R := a.fst.snd
  apply a.fst.fst.both
  have l : SP D (fun i ↦ .integerVector (left (W i) (h i))) := by
    refine f.len.vector fun _ m hj ↦ ?_
    exact (((f.pull m).entry hj).subQ (R.pull m)).congr fun _ ↦ by simp [left,floor]
  apply l.both
  refine f.len.vector fun _ m hj ↦ ?_
  exact (((f.pull m).entry hj).addQ (R.pull m)).congr fun _ ↦ by simp [right,floor]

theorem active (ok : LPCorrect s) (prog : LPProgram.{v} s)
    {β : Ω → Bool} {I : ∀ i, Presentation (β i)}
    (hs : ∀ i, E.oracle i = silent)
    (a : SP E (fun i ↦ (I i).input)) (hd : SP E (fun i ↦ .idx (h i))) :
    ISP E (fun i ↦ answer (I i) (h i) (plan s (I i))) := by
  have R := (a.snd.snd.snd.snd.fst.fst.len.mul a.snd.fst.fst.len).mul hd
  have msg := both (I := I) ok prog a
  have eq (i) : answer (I i) (h i) (plan s (I i)) =
      let v := witness (I i).c (plan s (I i))
      Value.pair (status (plan s (I i))) (.pair (.integerVector (left v (radius (I i) (h i))))
        (.integerVector (right v (radius (I i) (h i))))) := by cases (plan s (I i)) <;> rfl
  simp only [eq]
  exact cut (W := fun i ↦ witness (I i).c (plan s (I i)))
    (z := fun i ↦ status (plan s (I i))) hs msg R

def empty {β : Bool} (I : Presentation β) :=
  Value.pair (LinearReply.optimal I.c).encode (.pair (.integerVector I.c.num) (.integerVector I.c.num))

theorem empty_ok {β : Bool} (I : Presentation β) (h : I.n = 0)
    (ha : ∃ x, I.affine x) (D : ℕ) : Preprocessed I D (empty I) := by
  have uniq {K : Type} (x y : Vec K I.n) : x = y :=
    funext fun i ↦ by have := i.isLt;omega
  have ok : I.relaxation (toReal I.c.val) := by
    obtain ⟨x,hx⟩ := ha
    exact ⟨uniq x (toReal I.c.val) ▸ hx,fun i ↦ by have := i.isLt;omega,fun i ↦ by have := i.isLt;omega⟩
  have best (y) (_ : I.relaxation y) :
      toReal I.c.val ⬝ᵥ toReal I.c.val ≤ toReal I.c.val ⬝ᵥ y := by rw [uniq y (toReal I.c.val)]
  have mem (x) (hx : I.feasible x) : I.restricted I.c.num I.c.num x :=
    ⟨hx,(uniq _ _).le,(uniq _ _).le⟩
  refine ⟨.optimal I.c,I.c.num,I.c.num,rfl,⟨ok,best⟩,fun i ↦ by have := i.isLt;omega,?_,?_⟩
  · exact ⟨fun ⟨x,hx⟩ ↦ ⟨x,hx.1⟩,fun ⟨x,hx⟩ ↦ ⟨x,mem x hx⟩⟩
  rintro ⟨x,hx⟩
  exact ⟨x,mem x hx,fun y _ ↦ by rw [uniq x y]⟩

end GroupOptimization.GroupConstrainedIP.Intervals

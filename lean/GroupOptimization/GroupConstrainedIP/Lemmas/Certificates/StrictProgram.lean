import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.StrictReply

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Certificates
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine LP Circuits
open scoped Classical
variable {p n m : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {w : Fractions n} {s : LPSolver}

universe u
variable {Ω : Type u} {E : Env Ω} {k r h : Ω → ℕ} {z : Ω → Value}

theorem stepProgram {D : ∀ i, Fractions (k i)}
    (hc : SP E (fun i ↦ .idx (h i))) (hd : SP E (fun i ↦ .fractions (D i))) :
    SP E (fun i ↦ .integerVector (step (h i) (D i))) := by
  have v := clearProgram hd
  refine v.len.vector fun F l hj ↦ ?_
  exact ((hc.castQ.pull l).mulQ ((v.pull l).entry hj)).congr fun _ ↦ by simp [step]

theorem rayShape {z : Value} {u v : Value}
    (h : LPReply A (intVec ℚ b) w.val z)
    (e : z = package true false (.pair u v)) : v = .fractions (decode n v) := by
  rcases h with ⟨_,rfl,_⟩|⟨_,d,rfl,_⟩|⟨_,_,rfl,_⟩
  · cases e
  · rw [← (Value.pair.inj (Value.pair.inj e).2).2,decode_exact]
  cases e

theorem submitProgram {M : ∀ i, Mat ℤ (r i) (k i)}
    {b : ∀ i, Vec ℤ (r i)} {w : ∀ i, Fractions (k i)}
    (hc : SP E (fun i ↦ .idx (h i))) (hz : SP E z)
    (ok : ∀ i, LPReply (M i) (intVec ℚ (b i)) (w i).val (z i)) :
    SP E (fun i ↦ submit (h i) (k i) (z i)) := by
  choose a t x y e using fun i ↦ shape (ok i)
  rw [funext e] at hz
  apply hz.fst.fst.holds.branchOn
  · intro D l
    apply (hz.fst.snd.holds.pull l).branchOn
    · intro F r
      have p := hz.snd.fst.pull (r.trans l)
      exact (((Run.one F).both p).both p).congr fun i ↦ by
        simp only [e,submit,i.1.2,i.2,ite_true]
    intro F r
    have p := hz.snd.fst.pull (r.trans l)
    have q := hz.snd.snd.pull (r.trans l)
    have g : SP F (fun i ↦ .fractions (decode (k i.1.1) (y i.1.1))) :=
      q.congr fun i ↦ rayShape (w := w i.1.1) (u := x i.1.1) (ok i.1.1)
        (by rw [e,i.1.2,Bool.eq_false_iff.mpr i.2];rfl)
    have d := stepProgram (hc.pull (r.trans l)) g
    have two := (Run.one F).add (Run.one F)
    exact ((two.both (p.both (q.both d))).both p).congr fun i ↦ by
      simp only [e,submit,i.1.2,ite_true,i.2,Bool.false_eq_true,ite_false]
  intro D _
  exact (((Run.zero D).both (Run.no D)).both (Run.no D)).congr fun i ↦ by
    simp only [e,submit,i.2,Bool.false_eq_true,ite_false]

theorem replyProgram {M : ∀ i, Mat ℤ (r i) (k i)}
    {b : ∀ i, Vec ℤ (r i)} {w : ∀ i, Fractions (k i)}
    (ok : LPCorrect s) (prog : LPProgram.{u} s)
    (hm : SP E (fun i ↦ .idx (h i))) (ha : SP E (fun i ↦ .integerMatrix (M i)))
    (hb : SP E (fun i ↦ .integerVector (b i))) (hw : SP E (fun i ↦ .fractions (w i))) :
    SP E (fun i ↦ reply s (M i) (b i) (w i) (h i)) := by
  have v : SP E (fun i ↦ .fractions (whole (b i))) := by
    refine hb.both (hb.len.vector fun F _ _ ↦ ?_)
    exact (Run.oneQ F).congr fun _ ↦ by simp [whole]
  have t : SP E (fun i ↦ .fractions (opposite (w i))) :=
    (negProgram (b := fun i ↦ (w i).num) hw.fst).both hw.snd
  exact submitProgram (w := fun i ↦ opposite (w i)) (b := b) (M := M) hm (resultProgram prog ha v t)
    fun i ↦ by simpa only [whole_val] using correct ok (M i) (whole (b i)) (opposite (w i))

end GroupOptimization.GroupConstrainedIP.Certificates

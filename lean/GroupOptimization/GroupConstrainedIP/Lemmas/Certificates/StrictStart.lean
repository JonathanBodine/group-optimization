import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.StrictProgram

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Certificates
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine LP Circuits
open scoped Classical
variable {p n m : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {w : Fractions n} {s : LPSolver}

theorem labelWords (L : Labelling.{0} n) : L.input.words ≤
    L.m * (L.m * L.m + L.m + 1) + L.m + 1 + (n * L.m + n + 1 + L.m + 1) + 1 := by
  have cell (g : L.G) : (Value.groupIndex L.e g).words ≤ L.m := (L.e.symm g).isLt
  have array {n : ℕ} (f : Fin n → L.G) :
      (Value.labels L.e f).words ≤ n * L.m + n + 1 := by
    rw [Value.labels,Value.words]
    gcongr
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ cell (f i))
  rw [Labelling.input,Value.words,Value.words]
  refine Nat.add_le_add_right (Nat.add_le_add ?_
    (Nat.add_le_add_right (Nat.add_le_add (array _) (cell _)) _)) _
  rw [Value.fixedTable,Value.words]
  gcongr
  simpa only [Value.labels, Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ array (fun j ↦ L.e i + L.e j))

namespace Rows
open StrictIP Data

theorem words : Time size (fun I ↦ I.input.words) := by
  have hp : Time size p := Small.base.mono fun u ↦ by unfold size;omega
  have hn : Time size n := Small.base.mono fun u ↦ by unfold size;omega
  have hm : Time size (fun I ↦ I.L.m) := Small.base.mono fun u ↦ by unfold size;omega
  have v := (hp.add hp).add (.const 1)
  have w := (hn.add hn).add (.const 1)
  have mat := ((hp.mul w).add hp).add (.const 1)
  have pair := fun {x y : Data → ℕ} (a : Time size x) (b : Time size y) ↦
    (a.add b).add (.const 1)
  have cells := ((hm.mul hm).add hm).add (.const 1)
  have grid := ((hm.mul cells).add hm).add (.const 1)
  have labels := ((hn.mul hm).add hn).add (.const 1)
  have lab := pair grid (pair labels hm)
  refine (pair lab (pair mat (pair v (pair w w)))).mono fun I ↦ ?_
  have ma : (Value.integerMatrix I.A).words = I.p * (I.n + I.n + 1) + I.p + 1 :=
    Value.mat_words (overQ I.A)
  simp only [input,Value.fractions,Value.integerVector,Value.words,ma,Value.rats_words]
  exact Nat.add_le_add_right (Nat.add_le_add_right (labelWords I.L) _) _

def env := make size input words
def nil (I : Data) := if ∀ j, 0 ≤ I.b j then
  Value.pair (.pair (.idx 1) (.fractions I.c)) (.fractions I.c) else
  .pair (.pair (.idx 0) (.bit false)) (.bit false)

theorem nilSolved (I : Data) (h : I.n = 0) : solved I.A I.b I.c I.L (nil I) := by
  have uniq {K : Type} (x y : Vec K I.n) : x = y :=
    funext fun i ↦ by have := i.isLt;omega
  have eq (x : Vec ℝ I.n) : region I.A I.b x ↔ ∀ j, 0 ≤ I.b j := by
    rw [uniq x 0]
    simp [region,intVec,Pi.le_def]
  unfold nil
  split
  next hb =>
    have ht := (eq (toReal I.c.val)).mpr hb
    have best (x : Vec ℝ I.n) (_ : region I.A I.b x) :
        toReal I.c.val ⬝ᵥ toReal I.c.val ≤ toReal I.c.val ⬝ᵥ x := by rw [uniq x (toReal I.c.val)]
    refine ⟨.optimal I.c,⟨ht,best⟩,.inr ⟨I.c,rfl,fun _ ↦ ⟨?_,fun d _ ↦ uniq d 0⟩,ht,best⟩⟩
    rw [uniq I.c.val 0]
    simpa [intVec,Pi.le_def] using hb
  next hb => exact ⟨.infeasible,fun x hx ↦ hb ((eq x).mp hx),.inl ⟨rfl,rfl⟩⟩

theorem nilProgram : Seed.SP env nil := by
  have h : Seed.SP env input := Seed.Run.arg _
  have b := h.snd.snd.fst
  have ok : Seed.SP env (fun I ↦ .bit (decide (∀ j, 0 ≤ I.b j))) := by
    refine b.len.all (R := fun I j ↦ 0 ≤ I.b j) fun D l hj ↦ ?_
    have t := (b.pull l).get (i := fun u ↦ u.2) hj
    exact ((t.subQ t).leQ t).iff fun i ↦ by simp
  have c := h.snd.snd.snd
  exact ok.ite (((Seed.Run.one env).both c).both c)
    (((Seed.Run.zero env).both (Seed.Run.no env)).both (Seed.Run.no env))

theorem nilAct : Act env nil := by
  have arg : Act env input := Act.arg _ rfl
  obtain ⟨_,tab⟩ := arg.fst.fst
  obtain ⟨_,same⟩ := arg
  have pad := same.pair (tab.pair same)
  have init := pad.comp (Seed.Integral.start (fun I ↦ (I.L.e.symm 0).pos) pad.out)
  obtain ⟨_,run⟩ := Seed.Integral.discrete (fun _ ↦ rfl) nilProgram
  exact ⟨_,((init.comp init.out.first).pair same).comp run⟩

end Rows

end GroupOptimization.GroupConstrainedIP.Certificates

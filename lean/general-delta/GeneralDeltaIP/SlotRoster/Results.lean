import GeneralDeltaChallenges.SlotRoster
import GroupOptimization.Graphic.GridProgram

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open GroupSFM GroupSFM.Machine

theorem power : Power := by
  intro a Ω E n size
  induction a with
  | zero => exact Run.one E
  | succ a ih => exact ih.mul size

private def digits (n : ℕ) : (a : ℕ) → Fin (n ^ a) → Fin a → Fin n
  | 0, _ => Fin.elim0
  | a+1, j => Fin.cons (Graphic.Grid.col j) (digits n a (Graphic.Grid.row j))

private theorem digits_inj (n a : ℕ) : Function.Injective (digits n a) := by
  induction a with
  | zero => exact fun _ _ _ ↦ Subsingleton.elim (α := Fin 1) _ _
  | succ a ih =>
    intro i j eq
    have first : Graphic.Grid.col i = Graphic.Grid.col j := by
      simpa only [digits,Fin.cons_zero] using congrFun eq 0
    have rest : Graphic.Grid.row i = Graphic.Grid.row j := by
      apply ih
      funext t
      simpa only [digits,Fin.cons_succ] using congrFun eq t.succ
    exact (finProdFinEquiv (m := n^a) (n := n)).symm.injective (Prod.ext rest first)

private theorem digitCode (a : ℕ) {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {j : ∀ i, Fin (n i ^ a)} (size : SP E (fun i ↦ .idx (n i)))
    (idx : SP E (fun i ↦ .idx (j i).val)) (t : Fin a) :
    SP E (fun i ↦ .idx (digits (n i) a (j i) t).val) := by
  induction a with
  | zero => exact Fin.elim0 t
  | succ a ih =>
    have count := power a size
    cases t using Fin.cases with
    | zero =>
      simp only [digits,Fin.cons_zero]
      exact size.unpackVertex count idx
    | succ t =>
      simp only [digits,Fin.cons_succ]
      exact ih (j := fun i ↦ Graphic.Grid.row (j i)) (count.gridRow size idx) t

theorem roster : Roster := by
  classical
  intro I _
  let f := fun (n : ℕ) (j : Fin (n ^ Fintype.card I)) (t : I) ↦
    digits n (Fintype.card I) j (Fintype.equivFin I t)
  have bij (n) : Function.Bijective (f n) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by simp⟩
    intro i j eq
    apply digits_inj
    funext t
    obtain ⟨u,rfl⟩ := (Fintype.equivFin I).surjective t
    exact congrFun eq u
  refine ⟨fun n ↦ Equiv.ofBijective (f n) (bij n),?_⟩
  intro Ω E n j size idx t
  exact digitCode _ size idx (Fintype.equivFin I t)

end GroupOptimization.GeneralDeltaIP.PathSlots

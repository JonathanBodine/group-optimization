import GeneralDeltaIP.AstraHost.Assign

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Blocks having at most three terminals -/

namespace Family

variable {v m : ℕ} (B : Block v m)

theorem valid_unchanged (small : m ≤ 3) : (unchanged B).Valid B where
  extendsCols := le_rfl
  small _ := rfl
  tu := B.tu
  localRows i j e := (e rfl).elim
  lists _ := by simpa [unchanged] using small
  signs := bottom_zero B.signs
  terminals j := .inl ⟨j,join_col B.D 0 j⟩
  exports x h j _ := by
    change Fin B.n → ℤ at x
    have e : (unchanged B).coupling *ᵥ x =
        Fin.append (B.P *ᵥ x) (0 : Fin 0 → ℤ) := by
      exact (rjoin_vec B.P (0 : Mat ℤ 0 B.n) x).trans (by rw [zero_mulVec])
    rw [e]
    rcases B.exports x h with a|⟨i,k,a⟩
    · exact .inl (append_zero.mpr ⟨a,rfl⟩)
    refine .inr ⟨i,Finset.mem_univ _,k,Finset.mem_univ _,?_⟩
    rw [a]
    change Fin.append _ (0 : Fin 0 → ℤ) = (rjoin B.D (0 : Mat ℤ 0 m)).col i - (rjoin B.D (0 : Mat ℤ 0 m)).col k
    ext u
    induction u using Fin.addCases with
    | left u =>
      rw [Fin.append_left,join_col,join_col]
      simp only [Pi.sub_apply,Fin.append_left]
    | right u => exact u.elim0

theorem transfer_unchanged : (unchanged B).Transfers B := by
  intro x
  have e : zeroExtend B.n x = x := by ext i; simp [zeroExtend]
  have z : overQ (0 : Mat ℤ 0 B.n) *ᵥ x = 0 := funext fun i ↦ i.elim0
  exact ⟨⟨fun h ↦ e ▸ h.1,fun h ↦ by rw [← e] at z h; exact ⟨h,z⟩⟩,
    fun _ ↦ congrArg (overQ B.P).mulVec e⟩

end Family

namespace Code

variable {Ω : Type} {E : Env Ω} {v m : Ω → ℕ} {B : ∀ u, Block (v u) (m u)}

theorem unchanged (h : SP E (fun u ↦ (B u).code)) :
    SP E (fun u ↦ (Family.unchanged (B u)).code) := by
  have n := h.fst
  have M : SP E (fun u ↦ .mat (overQ (B u).M)) := h.snd.snd.fst
  have z := Run.const E 0
  have P : SP E (fun u ↦ .mat (overQ (B u).P)) := h.snd.snd.snd.fst
  have D : SP E (fun u ↦ .mat (overQ (B u).D)) := h.snd.snd.snd.snd
  have o := n.vec (x := fun _ _ ↦ .idx 0) fun _ l _ ↦ z.pull l
  have r := M.len.vec (x := fun _ _ ↦ .idx 0) fun _ l _ ↦ z.pull l
  have a : SP E (fun u ↦ .mask (Finset.univ : Finset (Fin (m u)))) :=
    h.snd.fst.mask fun F _ _ ↦ (bit F true).congr fun _ ↦ by simp
  have s : SP E (fun u ↦ .vec 1 fun _ ↦ .mask (Finset.univ : Finset (Fin (m u)))) :=
    (Run.const E 1).vec fun _ l _ ↦ a.pull l
  exact n.both (h.snd.fst.both (M.both (P.both ((zeroMatrix z n).both
    (o.both (r.both ((rows D (zeroMatrix z h.snd.fst)).both s)))))))

end Code

end GroupOptimization.GeneralDeltaIP.Astra.Host

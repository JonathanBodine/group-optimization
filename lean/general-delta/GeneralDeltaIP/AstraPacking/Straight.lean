import GeneralDeltaIP.AstraPacking.Bend

/-! # In the absence of a bend the whole coordinate section has linear labels -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word
open Matrix Finset Gain
open scoped Classical

variable {N h n e b l : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ}
open Packing
variable {A : Arm G} {m q J : ℕ} {t s : Transfer} {z : G}
variable [Fintype G] {D : Axes} {x y : Transfer} {a b : G} {K B : ℕ}

theorem twice : kills G (2 * reach (Fintype.card G)) := by
  rw [two_mul]
  exact kills_reach.plus kills_reach

theorem at_end (supply : D.stock A (stock (Fintype.card G))) :
    ∃ c : Transfer →+ G, ∀ x, valid D.I x → Box (sq (Fintype.card G)) x →
      offer A (D.diag (2 * reach (Fintype.card G)) + x) (c x) := by
  have p := Fintype.card_pos (α := G)
  have low := (sq_le p).trans (off_le p)
  obtain ⟨y,hy,ty⟩ := Axes.supply supply
  have hi : offer A _ (A.label y) := ⟨y,hy,ty,rfl⟩
  have room : Fintype.card G * (2 * reach (Fintype.card G) + sq (Fintype.card G)) ≤
      stock (Fintype.card G) := by
    let q := Fintype.card G
    unfold stock
    rw [Nat.mul_add]
    change q * (2 * reach q) + q * sq q ≤ 2 * (sq q + 2 * reach q) + q * (2 * reach q)
    have l : q * sq q ≤ reach q :=
      Nat.mul_le_mul_left q (Nat.le_add_left _ _)
    omega
  obtain ⟨c,hc⟩ := common (D := D) (zero A) hi (sub_zero _)
    (by omega) twice room
  exact ⟨c,fun x hx bx ↦ by simpa using (hc x hx bx).1⟩

theorem compare (normal : ¬ Bent D A)
    (hx : valid D.I x) (bx : Box (sq (Fintype.card G)) x)
    (lo : offer A (D.diag (reach (Fintype.card G)) + x) a)
    (hi : offer A (D.diag (2 * reach (Fintype.card G)) + x) b) : a = b := by
  let R := reach (Fintype.card G)
  let K := off (Fintype.card G)
  have p := Fintype.card_pos (α := G)
  have le : K ≤ R := off_le p
  have gap : D.diag (2*R) + x - (D.diag R + x) = D.diag R := by
    simp only [Axes.diag,two_mul,Nat.cast_add,add_smul]; abel
  obtain ⟨c,hc⟩ := common lo hi gap (sq_le p) kills_off le_rfl
  have hn : valid D.I (-x) := by
    refine ⟨?_, fun i hi ↦ by simp [hx.2 i hi]⟩
    simp only [Pi.neg_apply, ← neg_add, hx.1, neg_zero]
  obtain ⟨l,r⟩ := hc (-x) hn (fun i ↦ by simpa using bx i)
  have plus : D.diag R + x + (D.diag K + -x) = D.diag (R+K) := by
    simp only [Axes.diag,Nat.cast_add,add_smul]; abel
  have minus : D.diag (2*R) + x - (D.diag K - -x) = D.diag (2*R-K) := by
    simp only [Axes.diag,Nat.cast_sub (show K ≤ 2*R by omega),sub_smul]; abel
  rw [plus] at l
  rw [minus] at r
  have e : a + c (-x) = 0 := by
    by_contra ne
    exact normal ⟨R+K,_,by change R ≤ _; omega, by change _ ≤ 2*R; omega,
      kills_reach.plus kills_off,l,ne⟩
  have f : b + c (-x) = 0 := by
    by_contra ne
    exact normal ⟨2*R-K,_,by change R ≤ _; omega, Nat.sub_le _ _, twice.minus kills_off
      (by change K ≤ 2*R; omega),r,ne⟩
  exact add_right_cancel (e.trans f.symm)

theorem straight (supply : D.stock A (stock (Fintype.card G))) (normal : ¬ Bent D A) :
    ∃ c : Transfer →+ G, ∀ t, valid D.I t → priced A t c := by
  obtain ⟨c,hc⟩ := at_end supply
  refine ⟨c,?_⟩
  rintro t ht _ ⟨u,hu,rfl,rfl⟩
  obtain ⟨y,hy,vy,by',eq⟩ := compress hu ht.2 (corrected A (-c))
  have lo := advance supply by' (show offer A (y ∘ A.σ) (A.label y) from ⟨_,hy,rfl,rfl⟩)
    (Nat.le_mul_of_pos_left _ (by decide)) kills_reach
  have hit := compare normal vy by' lo (hc _ vy by')
  change A.label y + -c (y ∘ A.σ) = A.label u + -c (u ∘ A.σ) at eq
  rw [hit,add_neg_cancel,eq_comm] at eq
  exact sub_eq_zero.mp (by rwa [sub_eq_add_neg])

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word

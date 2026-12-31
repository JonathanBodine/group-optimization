import GeneralDeltaChallenges.SwitchLists
import GeneralDeltaIP.BlockStair.Results
import GroupOptimization.Combinatorics.PairRamsey

/-! # Extracting disjoint column pairs that act as unit vectors -/

namespace GroupOptimization.GeneralDeltaIP.Switch

open Finset Function Relations
open scoped Classical

variable {s n : ℕ} {I V : Type}

private def pos (p : Fin s × Bool) : Fin (2*s+1) :=
  ⟨2*p.1.val + (if p.2 then 1 else 0),by split <;> omega⟩

private theorem pos_inj : Injective (pos (s := s)) := by
  rintro ⟨i,u⟩ ⟨j,v⟩
  cases u <;> cases v <;> simp [pos,Fin.ext_iff] <;> omega

private theorem extract (A : I → Bits V) (a : Fin n → V) (b : Fin n → I) (r : Bits V)
    (diag : ∀ i, A (b i) (a i) - r (a i) = 1)
    (off : ∀ i j, i < j → A (b i) (a j) = r (a j))
    (f : Fin (2*s+1) ↪o Fin n) (u v : ZMod 2)
    (same : ∀ i j, i < j → r (a (f i)) = u ∧ A (b (f j)) (a (f i)) = v) :
    ∃ (c : Fin s → I) (x : Fin s × Bool → V), Injective c ∧ Units A c x := by
  have ne (i) : A (b i) (a i) ≠ r (a i) := by
    intro eq
    have h := diag i
    rw [eq,sub_self] at h
    exact zero_ne_one h
  have ia : Injective a := by
    intro i j eq
    rcases lt_trichotomy i j with h|h|h
    · exact (ne i (by rw [eq]; exact off i j h)).elim
    · exact h
    exact (ne j (by rw [← eq]; exact off j i h)).elim
  have ib : Injective b := by
    intro i j eq
    rcases lt_trichotomy i j with h|h|h
    · exact (ne j (by rw [← eq]; exact off i j h)).elim
    · exact h
    exact (ne i (by rw [eq]; exact off j i h)).elim
  let l (i : Fin s) := pos (i,false)
  let h (i : Fin s) := pos (i,true)
  have lt (i) : l i < h i := by simp [l,h,pos,Fin.lt_def]
  have apart (i j) (ij : i < j) : h i < l j := by
    simp [l,h,pos,Fin.lt_def]
    omega
  have upper (i) : h i < Fin.last (2*s) := by
    simp [h,pos,Fin.lt_def]
    omega
  have eq (i) : r (a (f (l i))) = r (a (f (h i))) :=
    (same _ _ (lt i)).1.trans (same _ _ (upper i)).1.symm
  refine ⟨fun i ↦ b (f (l i)),a ∘ f ∘ pos,?_,ia.comp (f.injective.comp pos_inj),?_⟩
  · intro i j hij
    exact congrArg Prod.fst (pos_inj (f.injective (ib hij)))
  intro i j
  change A (b (f (l i))) (a (f (l j))) - A (b (f (l i))) (a (f (h j))) = _
  rcases lt_trichotomy i j with ij|rfl|ji
  · have lo := (lt i).trans (apart i j ij)
    rw [ite_eq_right ij.ne,off _ _ (f.strictMono lo),off _ _ (f.strictMono (lo.trans (lt j))),
      eq j,sub_self]
  · rw [ite_eq_left rfl,off _ _ (f.strictMono (lt i)),← eq i,diag]
  have hi := apart j i ji
  rw [ite_eq_right ji.ne.symm,(same _ _ ((lt j).trans hi)).2,(same _ _ hi).2,sub_self]

theorem oneList : OneList := by
  intro s
  obtain ⟨n,ramsey⟩ := DirectedPaths.pairRamsey 4 (2*s+1) (by decide)
  refine ⟨2^n,?_⟩
  intro I V _ A large inj
  have size : 2^n < 2 * (univ.image A).card := by
    rw [card_image_of_injective _ inj,card_univ]
    have := Nat.one_le_pow n 2 (by decide)
    omega
  obtain ⟨a,d,r,_,hd,diag,off⟩ := Block.Stair.triangular n _ size
  choose b hb using fun i ↦ (show ∃ t, A t = d i by
    obtain ⟨t,_,ht⟩ := mem_image.mp (hd i)
    exact ⟨t,ht⟩)
  let code : (ZMod 2 × ZMod 2) ≃ Fin 4 := Fintype.equivFinOfCardEq (by simp)
  obtain ⟨S,card,c,same⟩ := ramsey n le_rfl (fun i j _ ↦ code (r (a i),d j (a i)))
  let f := S.orderEmbOfFin card
  refine extract A a b r (by simpa only [hb] using diag) (by simpa only [hb] using off)
    f (code.symm c).1 (code.symm c).2 ?_
  intro i j lt
  have h : code (r (a (f i)),d (f j) (a (f i))) = c :=
    same _ (S.orderEmbOfFin_mem card i) _ (S.orderEmbOfFin_mem card j) (f.strictMono lt)
  rw [hb]
  exact Prod.mk.inj (code.eq_symm_apply.mpr h)

end GroupOptimization.GeneralDeltaIP.Switch

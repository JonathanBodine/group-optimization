import GeneralDeltaChallenges.FlowPartition
import GeneralDeltaIP.FlowSparse.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Partition

variable {G : Type} [AddCommGroup G] {n s g r : ℕ} {J : Instance G}

def slots (P : Path n) (S : Finset (Fin n)) : Finset (Fin 3) :=
  univ.filter fun k ↦ ∃ v ∈ S, pin (P k) v ≠ 0

theorem slot {P : Path n} {S : Finset (Fin n)} {k v a} (eq : P k = some (v,a)) :
    k ∈ slots P S ↔ v ∈ S := by
  rw [slots,mem_filter,eq]
  cases a <;> simp [Terminals.pin,Gain.Reading.unit,Stable.Box.act]

structure Side (J : Instance G) where
  S : Finset (Fin J.n)
  w : J.Word
  own : Finset (Fin J.s)

namespace Side

variable (D : Side J)

def other : Side J := ⟨D.Sᶜ,D.w,D.ownᶜ⟩

def path (i : Fin J.s) : Path J.n :=
  fun k ↦ if k ∈ slots (J.A i) D.S then J.A i k else none

def allow (i : Fin J.s) := univ.filter fun j ↦
  (i ∉ D.own → j = D.w i) ∧
  ∀ k ∉ slots (J.A i) D.S, (J.T i).q j k = (J.T i).q (D.w i) k

def read (i : Fin J.s) := (D.allow i).orderEmbOfFin rfl

omit [AddCommGroup G] in
theorem holds (i) (j : Fin (D.allow i).card) :
    (i ∉ D.own → D.read i j = D.w i) ∧
      ∀ k ∉ slots (J.A i) D.S, (J.T i).q (D.read i j) k = (J.T i).q (D.w i) k :=
  (mem_filter.mp ((D.allow i).orderEmbOfFin_mem rfl j)).2

omit [AddCommGroup G] in
theorem choose {i} {j} (ok : j ∈ D.allow i) : ∃ a, D.read i a = j :=
  ((D.allow i).range_orderEmbOfFin rfl).ge ok

def menu (i : Fin J.s) : Menu G where
  size := (D.allow i).card
  q j := (J.T i).q (D.read i j) - (J.T i).q (D.w i)
  h j := if i ∈ D.own then (J.T i).h (D.read i j) else 0
  c j := if i ∈ D.own then (J.T i).c (D.read i j) else 0
  valid j := by
    have a (l) : (J.T i).q l 0 + (J.T i).q l 1 + (J.T i).q l 2 = 0 := (J.T i).valid l
    simp only [W,Set.mem_ofPred_eq,Pi.sub_apply]
    linarith [a (D.read i j),a (D.w i)]
  distinct := by
    intro j l eq
    apply (D.read i).injective
    by_cases live : i ∈ D.own
    · obtain ⟨x,y⟩ := Prod.mk.inj eq
      simp only [live,ite_true] at y
      exact (J.T i).distinct (Prod.ext (sub_left_inj.mp x) y)
    exact ((D.holds i j).1 live).trans ((D.holds i l).1 live).symm

theorem exchange (i) (h : (J.T i).Exchange) : (D.menu i).Exchange := by
  intro a b
  by_cases live : i ∈ D.own
  swap
  · have eq : a = b := (D.read i).injective (((D.holds i a).1 live).trans
      ((D.holds i b).1 live).symm)
    subst b
    refine ⟨0,0,0,0,by simp,by simp,by simp,fun i ↦ Fin.elim0 i,?_⟩
    intro S
    exact ⟨_,⟨a,by simp,by simp,rfl⟩,by simp⟩
  obtain ⟨d,v,t,w,hv,ht,hw,step,offers⟩ := h (D.read i a) (D.read i b)
  have diff : (D.menu i).q b - (D.menu i).q a =
      (J.T i).q (D.read i b) - (J.T i).q (D.read i a) := by simp [menu]
  refine ⟨d,v,t,w,hv.trans diff.symm,by simpa [menu,live] using ht,
    by simpa [menu,live] using hw,by rw [diff];exact step,?_⟩
  intro S
  obtain ⟨z,⟨j,eq,tag,cost⟩,le⟩ := offers S
  have ok : j ∈ D.allow i := by
    refine mem_filter.mpr ⟨mem_univ _,fun n ↦ (n live).elim,fun k hk ↦ ?_⟩
    have eqk := (D.holds i a).2 k hk
    have vanish (u) (_ : u ∈ S) : v u k = 0 := (step u).2 k |>.1 (by
      rw [Pi.sub_apply,eqk,(D.holds i b).2 k hk,sub_self])
    rw [eq,Pi.add_apply,eqk,Finset.sum_apply,sum_eq_zero vanish,add_zero]
  obtain ⟨l,hl⟩ := D.choose ok
  refine ⟨z,⟨l,?_,?_,?_⟩,?_⟩
  · simp only [menu,hl,eq];abel
  · simpa [menu,live,hl] using tag
  · simpa [menu,live,hl] using cost
  simpa [menu,live] using le

end Side
end Partition

end GroupOptimization.GeneralDeltaIP.Flow.Tables

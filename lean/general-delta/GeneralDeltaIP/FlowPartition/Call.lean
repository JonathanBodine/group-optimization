import GeneralDeltaIP.FlowPartition.Numbers

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Partition

variable {G : Type} [AddCommGroup G] {n s g r : ℕ} {J : Instance G}


def matchGoal (D : Side J) (a : G) (b : Marks.Bid J.T) :=
  (b.yes → J.feasible b.x) ∧
  ∀ x y, J.feasible (D.join x y) → mark D.menu x = a →
    b.yes ∧ cost J.T b.x ≤ cost J.T (D.join x y)

theorem combine {D : Side J} {a : G} {x : Pick D.menu} {y : Pick D.other.menu}
    {p q : Prop} (one : answer D.path D.menu D.demand a p x)
    (two : answer D.other.path D.other.menu D.other.demand (J.a-a) q y) :
    matchGoal D a ⟨p ∧ q,D.join x y⟩ := by
  constructor
  · rintro ⟨hp,hq⟩
    obtain ⟨u,v⟩ := one.1 hp
    obtain ⟨t,w⟩ := two.1 hq
    exact ⟨(D.matched x y).mpr ⟨u,t⟩,by rw [D.marks,v,w,add_sub_cancel]⟩
  rintro u v ⟨feas,tag⟩ hu
  obtain ⟨a,b⟩ := (D.matched u v).mp feas
  obtain ⟨hp,le⟩ := one.2 _ a hu
  rw [D.marks,hu] at tag
  obtain ⟨hq,le'⟩ := two.2 _ b (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans tag))
  exact ⟨⟨hp,hq⟩,by rw [D.costs,D.costs]; exact add_le_add le le'⟩

variable {Ω : Type} {E : Env Ω} {e : Fin g ≃ G} {K : Ω → Instance G}
    {D : ∀ i, Side (K i)} {S : ∀ i, Finset (Fin (K i).n)} {w : ∀ i, (K i).Word}
variable {src : Ω → Value} {a : Ω → G}

theorem priceSide (solve : ∀ u, u < r → FixedPrice u e)
    (seed : Binary src (fun _ ↦ Seed.seed true)) (data : Binary src (fun i ↦ (K i).input e))
    (cut : Binary src (fun i ↦ (D i).info)) (target : Binary src (fun i ↦ .groupIndex e (a i)))
    (ok : ∀ i, (K i).Ready r) (bad : ∀ i, ¬balance (K i).A (D i).Sᶜ) :
    ∃ (yes : Ω → Prop) (x : ∀ i, Pick (D i).menu),
      Binary src (fun i ↦ output (D i).menu (yes i) (x i)) ∧
      ∀ i, answer (D i).path (D i).menu (D i).demand (a i) (yes i) (x i) := by
  cases isEmpty_or_nonempty Ω with
  | inl h =>
    refine ⟨fun _ ↦ False,fun i ↦ (h.false i).elim,bitData_iff.mp ?_,fun i ↦ (h.false i).elim⟩
    exact ⟨.divide,0,0,fun i ↦ (h.false i).elim⟩
  | inr h =>
    obtain ⟨i⟩ := h
    have pos := (D i).pos (ok i).valid.packed (bad i)
    obtain ⟨yes,x,code,hx⟩ := solve (r-1) (by omega)
      (A := fun i ↦ (D i).path) (T := fun i ↦ (D i).menu) (d := fun i ↦ (D i).demand)
      (target := a) (bitData_iff.mpr seed) (bitData_iff.mpr target)
      (bitData_iff.mpr (Binary.map seed (data.pair cut) fun _ t ↦ pathCode t.fst t.snd))
      (bitData_iff.mpr (Binary.map seed (data.pair cut) fun _ t ↦ menuCode t.fst t.snd))
      (bitData_iff.mpr (Binary.map seed (data.pair cut) fun _ t ↦ demandCode t.fst t.snd))
      (fun j ↦ (D j).valid (ok j).valid (bad j))
    exact ⟨yes,x,bitData_iff.mp code,hx⟩

theorem call (solve : ∀ u, u < r → FixedPrice u e)
    (seed : Binary src (fun _ ↦ Seed.seed true)) (data : Binary src (fun i ↦ (K i).input e))
    (cut : Binary src (fun i ↦ (D i).info)) (target : Binary src (fun i ↦ .groupIndex e (a i)))
    (ok : ∀ i, (K i).Ready r)
    (bad : ∀ i, ¬balance (K i).A (D i).S ∧ ¬balance (K i).A (D i).Sᶜ) :
    ∃ b : ∀ i, Marks.Bid (K i).T, Binary src (fun i ↦ (b i).data) ∧
      ∀ i, matchGoal (D i) (a i) (b i) := by
  obtain ⟨p,x,left,hx⟩ := priceSide (a := a) solve seed data cut target ok (fun i ↦ (bad i).2)
  have alt : Binary src (fun i ↦ (D i).other.info) :=
    Binary.map seed cut fun _ h ↦ otherCode h
  have key : Binary src (fun i ↦ .groupIndex e ((K i).a - a i)) :=
    Binary.map seed (data.snd.snd.snd.pair target) fun _ h ↦ groupMap₂ e (· - ·) h.fst h.snd
  obtain ⟨q,y,right,hy⟩ := priceSide (D := fun i ↦ (D i).other)
    (a := fun i ↦ (K i).a - a i) solve seed data alt key ok
    (fun i ↦ by simpa [Side.other] using (bad i).1)
  refine ⟨fun i ↦ ⟨p i ∧ q i,(D i).join (x i) (y i)⟩,?_,fun i ↦ combine (hx i) (hy i)⟩
  have bits : Binary src (fun i ↦ .bit (decide (p i ∧ q i))) :=
    Binary.map seed (left.fst.pair right.fst) fun _ h ↦ h.fst.conj h.snd
  have word := Binary.map seed ((data.pair cut).pair (left.snd.pair right.snd)) fun _ h ↦
    joinCode (D := D) (x := x) (y := y) h.fst.fst h.fst.snd h.snd.fst h.snd.snd
  exact (bits.pair word).congr fun i ↦ by unfold Marks.Bid.data output; congr 2; exact decide_eq_decide.mpr Iff.rfl

end Partition

end GroupOptimization.GeneralDeltaIP.Flow.Tables

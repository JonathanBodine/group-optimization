import GroupOptimization.Minimization.Seed.Layers

namespace GroupOptimization.GroupSFM.Machine.Seed

namespace Pot

open GroupOptimization.GroupSFM.Height Height.Instance
attribute [local instance] IndexedLabels.add

variable (I : Instance.{0})

def k := Fintype.card I.L.G - 1

def tab := (domain I.A).rows ∅ ∅

def sample := scan (tab I) I.f I.n

theorem rep : Represents (domain I.A).family (tab I) := by
  have e : pin (domain I.A).family ∅ ∅ = (domain I.A).family := by ext; simp [pin]
  rw [← e]
  exact (domain I.A).rows_represent rfl (by simp [domain])

abbrev full : Problem.{0} :=
  ⟨k I * I.n, I.L.m, I.L.G, I.L.add, I.L.e, copyLabels (k I) I.o I.L.g,
   domain (copies (k I) I.A), price (k I) I.o I.f, price_submodular _ _ I.submodular⟩

noncomputable def stackedReply : Reply (Fin (k I * I.n)) ℚ :=
  if sample I = 0 then (show Reply (Fin (k I * I.n)) ℚ from Flat.answer (full I) I.L.r)
  else many I.A I.o I.f I.L.g I.L.r (k I)

noncomputable def rayReply : Reply (Fin I.n) ℚ :=
  if sample I = 0 then some (∅,0) else single I.A I.o I.f

noncomputable def result := decode I.o (Fintype.card I.L.G) (stackedReply I) (rayReply I)

theorem correct (hA : I.A.Nodup) : Correct I.A I.o I.f I.L.g I.L.r (result I) := by
  have zero (he : sample I = 0) : ∀ X ∈ (domain I.A).family, charge I.o I.f X = 0 := by
    have h := Flat.vanishes he (rep I) (domain I.A).ring I.submodular
    intro X hx
    simp [charge,h _ hx,h _ (univ_mem I.A)]
  apply decodeWalk hA I.submodular I.normalized
  · unfold stackedReply
    split
    next h =>
      have h0 : ∀ Y ∈ (full I).d.family, (full I).f Y = 0 := by
        intro Y hy
        change price (k I) I.o I.f Y = 0
        apply Finset.sum_eq_zero
        exact fun i _ ↦ zero h _ (mem_copies.mp hy i)
      exact Flat.correct (full I) h0 I.L.r
    next => exact many_correct I.A I.o I.f I.L.g I.L.r _ I.submodular
  · unfold rayReply
    split
    next h =>
      exact ⟨⟨empty_mem I.A,fun Y hy ↦
        (zero h ∅ (empty_mem I.A)).le.trans (zero h Y hy).ge⟩,(zero h ∅ (empty_mem I.A)).symm⟩
    next => exact single_correct I.A I.o I.f I.submodular

theorem space : Time Height.Instance.env.{0}.N
    (fun I ↦ (k I * I.n + 1) ^ depth I.L.G) := by
  simp only [k,GroupSFM.depth,IndexedLabels.order]
  exact work_choices (d := dim) (m := fun I ↦ I.L.m) fun _ ↦ Nat.le_add_left ..

theorem paid : Machine.SP Height.Instance.env.{0} (fun I ↦
    .pair (.reply (many I.A I.o I.f I.L.g I.L.r (k I))) (.reply (single I.A I.o I.f))) := by
  have hs : Machine.SP Height.Instance.env.{0} input := Machine.Run.arg _
  have hl : Machine.SP Height.Instance.env.{0} (fun I ↦ I.L.input) := hs.fst
  have ha : Machine.SP Height.Instance.env.{0} (fun I ↦ .list Value.arc I.A) := hs.snd.snd
  have ho : Machine.SP Height.Instance.env.{0} (fun I ↦ .idx I.o.val) := hs.snd.fst
  have hn := hl.snd.fst.len
  have hk := hl.groupOrder.sub (Machine.Run.one _)
  refine (access.query hn.univ (fun I ↦ univ_mem I.A)).share fun D l hu _ ↦ ?_
  have h := access.pull l
  exact (h.manyLayers submodular (hk.pull l) (ha.pull l) (ho.pull l) hu (hl.pull l)
    (l.time space)).both (h.singleLayer submodular (hn.pull l) (ha.pull l) (ho.pull l) hu)


open Flat in
theorem list {Ω : Type*} {D : Env Ω} {π : Ω → Problem.{0}}
    (h : SP D (fun u ↦ (π u).input)) (hz : SP D (fun _ ↦ .rat 0))
    (size : Time D.N (fun u ↦ ((π u).n+1)^(π u).depth)) :
    SP D (fun u ↦ .list Value.reply (slots (π u))) := by
  have hd : SP D (fun u ↦ .presentation (π u).d) := h.fst
  have hn := hd.snd.fst.fst.len
  have hh : SP D (fun u ↦ .idx (π u).depth) :=
    (Run.const D 12).mul (h.snd.fst.snd.len.sub (.one D))
  have hx := hn.choicesList hh size
  refine hx.listMap (f := fun u ↦ entry (π u)) (d := fun _ ↦ Value.reply) ?_
  intro F k hp
  have ht := (hd.pull k).inhabited hp hp.len.empty
  have pos := (Run.yes F).both (((hd.pull k).rowTable hp hp.len.empty).fst.both (hz.pull k))
  have neg := (Run.no F).both (hp.len.empty.both (hz.pull k))
  refine (ht.ite pos neg).congr fun i ↦ ?_
  unfold entry ok
  split <;> rfl


theorem free {Ω : Type*} {D : Env Ω} {π : Ω → Instance.{0}} (l : Lift D Height.Instance.env π)
    (hz : SP D (fun _ ↦ .rat 0)) :
    SP D (fun u ↦ .reply (Flat.answer (full (π u)) (π u).L.r)) := by
  have hs : SP D (fun u ↦ (π u).input) := l.src
  have hl : SP D (fun u ↦ (π u).L.input) := hs.fst
  have hn := hl.snd.fst.len
  have hk := hl.groupOrder.sub (Run.one _)
  have h := hl.stacked hk hs.snd.fst
  have hd := hn.copyDomain hk hs.snd.snd
  have hw : Time D.N (fun u ↦ ((full (π u)).n+1)^(full (π u)).depth) := by
    have aux := l.time space
    simp only [GroupSFM.depth,IndexedLabels.order] at aux
    exact aux
  have vals := list (π := fun u ↦ full (π u)) (hd.both (h.fst.both h.snd.fst)) hz hw
  exact Run.winner hz h.fst h.snd.fst h.snd.snd vals

theorem program : SP Height.Instance.env.{0} (fun I ↦
    .pair (.reply (stackedReply I)) (.reply (rayReply I))) := by
  have src : SP Height.Instance.env.{0} input := Run.arg _
  have n := src.fst.snd.fst.len
  have hd := n.makeDomain src.snd.snd
  have ht := hd.rowTable n.empty n.empty
  have hs : SP Height.Instance.env.{0} (fun I ↦ .rat (sample I)) :=
    (ht.scanRows rep (fun I ↦ (domain I.A).ring) (fun _ ↦ rfl)).forget
  apply hs.isZero.branch
  · have l := liftOn Height.Instance.env.{0} fun I ↦ sample I = 0
    have hz := (hs.pull l).congr (y := fun _ ↦ .rat 0) (fun u ↦ by rw [u.2])
    have a := free l hz
    have b := (Run.yes _).both ((n.empty.pull l).both hz)
    exact (a.both b).congr fun u ↦ by
      simp only [stackedReply,rayReply,ite_eq_left u.2]
      rfl
  · have l := liftOn Height.Instance.env.{0} fun I ↦ ¬sample I = 0
    have val := hs.pull l
    have unit := (val.divQ val fun u ↦ u.2).congr
      (y := fun _ ↦ .rat 1) (fun u ↦ by rw [div_self u.2])
    exact (start paid l unit).congr fun u ↦ by
      simp only [stackedReply,rayReply,ite_eq_right u.2]

end Pot

end GroupOptimization.GroupSFM.Machine.Seed

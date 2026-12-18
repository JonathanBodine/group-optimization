import GroupOptimization.Minimization.Seed.Labels
import GroupOptimization.Minimization.Seed.Solver

namespace GroupOptimization.GroupSFM.Machine.Seed

namespace Flat

open Problem
attribute [local instance] Problem.add

/-- If the sample vanishes, the submodularity inequalities from the
bottom to a given member and from that member to the top determine its value. -/
theorem vanishes {n : ℕ} {T : Table (Fin n)} {f : Finset (Fin n) → ℚ}
    {L : Finset (Finset (Fin n))} (h : scan T f n = 0) (rep : Represents L T)
    (hr : GroupOptimization.Positive.UnionInterClosed L) (hf : SubmodularOn L f) :
    ∀ X ∈ L, f X = 0 := by
  intro X hx
  have a := scan_zero h
  have l := a.antitone rep hr hf rep.base_mem hx (rep.base_le hx)
  have u := a.antitone rep hr hf hx (rep.inside_mem hr Finset.univ) (rep.top hx)
  have hb : f T.base = 0 := abs_nonpos_iff.mp a.base
  have ht : f (T.inside Finset.univ) = 0 := abs_nonpos_iff.mp a.top
  simp only [shifted, hb, ht, mul_zero, zero_mul, sub_zero] at l u
  exact le_antisymm l u

variable (I : Problem.{0})

def ok (P : Finset (Fin I.n)) :=
  I.d.empty = false ∧ Disjoint (I.d.closure (I.d.required ∪ P)) (I.d.excluded ∪ ∅)

instance (P : Finset (Fin I.n)) : Decidable (ok I P) := by unfold ok; infer_instance

def entry (P : Finset (Fin I.n)) : Reply (Fin I.n) ℚ :=
  if ok I P then some ((I.d.rows P ∅).base, 0) else none

def slots := (choices (List.finRange I.n) I.depth).map (entry I)

def answer (r : I.G) := best (matching I.g r) ((slots I).filterMap id)

theorem correct (hf : ∀ X ∈ I.d.family, I.f X = 0) (r : I.G) :
    OptimalReply (fiber I.d.family I.g r) I.f (answer I r) := by
  apply Covers.allLabels
  constructor
  · intro S z hs
    obtain ⟨a,ha,he⟩ := List.mem_filterMap.mp hs
    obtain ⟨P,_,rfl⟩ := List.mem_map.mp ha
    simp only [id_eq,entry] at he
    split at he
    next h =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
      have hr := I.d.rows_represent (P := P) (Q := ∅) h.1 h.2
      have hm := (mem_pin.mp hr.base_mem).1
      exact ⟨hm, (hf _ hm).symm⟩
    next => contradiction
  · intro s S hs
    obtain ⟨P,Q,hp,hq,hc,_,hmin⟩ := I.isolate hs
    have hS : S ∈ pin I.d.family P ∅ := mem_pin.mpr ⟨hs.1,hp,Finset.disjoint_empty_right _⟩
    have alive : ok I P := by
      by_contra h
      have hnone : I.d.build P ∅ = none := ite_eq_right h
      have ht := I.d.build_correct P ∅
      rw [hnone] at ht
      exact Finset.notMem_empty _ ((show pin I.d.family P ∅ = ∅ from ht) ▸ hS)
    have rep := I.d.rows_represent (P := P) (Q := ∅) alive.1 alive.2
    obtain ⟨hm,hin,_⟩ := mem_pin.mp rep.base_mem
    have hsub := rep.base_le hS
    have heq := Finset.Subset.antisymm hsub
      (hmin.2 _ (mem_pin.mpr ⟨hm,hin,hq.mono_left hsub⟩) (by rw [hf _ hm, hf _ hs.1]))
    refine List.mem_filterMap.mpr ⟨entry I P, List.mem_map_of_mem
      (mem_choices (fun _ ↦ by simp) hc), ?_⟩
    simp only [entry, id_eq, ite_eq_left alive, heq, hf _ hs.1]

variable {Ω : Type*} {D : Env Ω} {π : Ω → Problem.{0}}

theorem make (l : Lift D Problem.env π) (hz : SP D (fun _ ↦ .rat 0)) :
    SP D (fun u ↦ .list Value.reply (slots (π u))) := by
  have h : SP D (fun u ↦ (π u).input) := l.src
  have hd : SP D (fun u ↦ .presentation (π u).d) := h.fst
  have hn := hd.snd.fst.fst.len
  have hh : SP D (fun u ↦ .idx (π u).depth) :=
    (Run.const D 12).mul (h.snd.fst.snd.len.sub (.one D))
  have hx := hn.choicesList hh (l.time choices_size)
  refine hx.listMap (f := fun u ↦ entry (π u)) (d := fun _ ↦ Value.reply) ?_
  intro F k hp
  have ht := (hd.pull k).inhabited hp hp.len.empty
  have pos := (Run.yes F).both (((hd.pull k).rowTable hp hp.len.empty).fst.both (hz.pull k))
  have neg := (Run.no F).both (hp.len.empty.both (hz.pull k))
  refine (ht.ite pos neg).congr fun i ↦ ?_
  unfold entry ok
  split <;> rfl

theorem program (l : Lift D Problem.env π) (hz : SP D (fun _ ↦ .rat 0)) :
    SP D (fun u ↦ (π u).output (answer (π u))) := by
  have h : SP D (fun u ↦ (π u).input) := l.src
  have ht : SP D (fun u ↦ .group (π u).e) := h.snd.fst
  have hg : SP D (fun u ↦ .labels (π u).e (π u).g) := h.snd.snd
  have hx := make l hz
  refine ht.snd.len.vec fun F k hi ↦ ?_
  have ha : SP F (fun i ↦ .element (π i.1).e ((π i.1).e i.2)) :=
    hi.congr fun i ↦ by simp [Value.element]
  exact Run.winner (hz.pull k) (ht.pull k) (hg.pull k) ha (hx.pull k)

end Flat
end GroupOptimization.GroupSFM.Machine.Seed

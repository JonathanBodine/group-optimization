import GroupOptimization.CongruencySubmodular.ResidueReduction
import GroupOptimization.Minimization.Seed.Select
import GroupOptimization.Minimization.Seed.Uniform

noncomputable section
namespace GroupOptimization.CongruencySubmodular.Congruences.Case

open GroupSFM GroupSFM.Machine
open GroupOptimization.GroupSFM.Machine.Seed.Labels
open GroupOptimization.GroupSFM.Machine.Seed.Select

variable {k : ℕ} {M : Moduli k} (e : Fin (Fintype.card (Residue M)) ≃ Residue M)
variable (I : Case M)

def problem : Problem.{0} :=
  ⟨I.n,_,Residue M,inferInstance,e,I.labels,I.pres,I.f,by rw [I.family]; exact I.sub⟩

def opt (r : Residue M) : Reply (Fin I.n) ℚ := result (I.problem e) r

def slot (i : Fin (Fintype.card (Residue M))) : Reply (Fin I.n) ℚ :=
  if e i ∈ I.allowed then I.opt e (e i) else none

def entries := (List.finRange (Fintype.card (Residue M))).map (I.slot e)

def selected := (winner (I.entries e)).map Prod.fst

theorem sums (X : Finset (Fin I.n)) : residues M I.coef X = ∑ v ∈ X, I.labels v := by
  funext j
  simp [residues, labels, label, Finset.sum_apply]

theorem answers (r : Residue M) :
    Answer (fiber I.D.family I.labels r) I.f (I.opt e r) := by
  let J := I.problem e
  have same : @fiber (Fin J.n) J.G J.add J.instDecidableEq J.d.family J.g r =
      fiber I.D.family I.labels r := by
    rw [show J.instDecidableEq = (inferInstance : DecidableEq (Residue M)) from Subsingleton.elim ..]
    change fiber I.pres.family I.labels r = _
    rw [family]
  rw [← same]
  exact Seed.Labels.correct J r

theorem valid : Selection (Congruences.allowed M I.D I.coef I.allowed) I.f (I.selected e) := by
  let xs := (I.entries e).filterMap id
  have sound {X : Finset (Fin I.n)} {c : ℚ} (hx : (X,c) ∈ xs) :
      X ∈ Congruences.allowed M I.D I.coef I.allowed ∧ c = I.f X := by
    obtain ⟨a,ha,he⟩ := List.mem_filterMap.mp hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    simp only [id_eq,slot] at he
    by_cases h : e i ∈ I.allowed
    · rw [ite_eq_left h] at he
      have ans := I.answers e (e i)
      rw [he, Answer] at ans
      obtain ⟨hm,heq⟩ := mem_fiber.mp ans.1.1
      exact ⟨Finset.mem_filter.mpr ⟨hm,by rw [sums,heq]; exact h⟩,ans.2⟩
    · rw [ite_eq_right h] at he
      contradiction
  have covers (X : Finset (Fin I.n)) (hx : X ∈ Congruences.allowed M I.D I.coef I.allowed) :
      ∃ a ∈ xs, a.2 ≤ I.f X := by
    obtain ⟨hm,ht⟩ := Finset.mem_filter.mp hx
    rw [sums] at ht
    obtain ⟨i,hi⟩ := e.surjective (∑ v ∈ X, I.labels v)
    have hX : X ∈ fiber I.D.family I.labels (e i) := mem_fiber.mpr ⟨hm,hi.symm⟩
    have ans := I.answers e (e i)
    cases ha : I.opt e (e i) with
    | none =>
      rw [ha,Answer] at ans
      rw [ans] at hX
      exact False.elim (Finset.notMem_empty _ hX)
    | some a =>
      rw [ha,Answer] at ans
      refine ⟨a,List.mem_filterMap.mpr ⟨I.slot e i,
        List.mem_map_of_mem (by simp),?_⟩,?_⟩
      · have h : e i ∈ I.allowed := hi.symm ▸ ht
        simp only [id_eq, slot,ite_eq_left h,ha]
      · rw [ans.2]
        exact ans.1.2 hX
  have h := best_correct (fun _ ↦ true) xs
  change Selection _ _ ((best (fun _ ↦ true) xs).map Prod.fst)
  cases he : best (fun _ ↦ true) xs with
  | none =>
    rw [he,Best] at h
    apply Finset.eq_empty_of_forall_notMem
    intro X hx
    obtain ⟨a,ha,_⟩ := covers X hx
    exact Bool.noConfusion (h a ha)
  | some a =>
    rw [he,Best] at h
    obtain ⟨hx,hv⟩ := sound (X := a.1) (c := a.2) h.1
    refine ⟨hx, fun X hX ↦ ?_⟩
    obtain ⟨b,hb,hc⟩ := covers X hX
    exact hv ▸ (h.2.2 b hb rfl).trans hc

def source := Value.pair I.D.input (.pair (.fixedTable e)
  (.pair (.labels e I.labels) (I.targets e)))

def size := (I.problem e).dim

def env : Env (Case M) := by
  refine ⟨fun I ↦ I.D.oracle I.f, size e, source e, fun _ _ ↦ True, ?_, ?_⟩
  · have hw := startEnv.words.pull (problem e)
    refine (hw.add (.const (2 * Fintype.card (Residue M) + 2))).mono fun u ↦ ?_
    change (u.source e).words ≤
      (Value.pair u.D.input (.pair (.fixedTable e) (.labels e u.labels))).words + _
    simp only [source,targets,Value.words,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    omega
  · refine (Small.const 0).mono fun u ↦ ?_
    simp [source,targets,Description.input,Value.ofList,Value.endpoints,Value.width,
      Value.labels,Value.fixedTable,Value.groupIndex]

theorem liftDomain : Seed.Lift (env e) domain (fun u ↦ ⟨u.problem e,rfl⟩) := by
  have src : Seed.SP (env e) (source e) := Seed.Run.arg _
  refine ⟨fun u ↦ ?_, rfl, fun _ _ _ ↦ trivial, src.fst.both (src.snd.fst.both src.snd.snd.fst)⟩
  change u.D.oracle u.f = Oracle.mk u.n (fun X ↦ X ∈ u.pres.family) u.f
  rw [family]
  rfl

theorem program : Seed.SP (env e) (fun u ↦ .selection (u.selected e)) := by
  have src : Seed.SP (env e) (source e) := Seed.Run.arg _
  have l := (liftDomain e).trans Seed.Labels.load
  have h := Seed.Labels.program.pull l
  have count := src.snd.fst.len
  have list : Seed.SP (env e) (fun u ↦ .list Value.minimumReply (u.entries e)) := by
    have hv : Seed.SP (env e) (fun u ↦ .vec (Fintype.card (Residue M))
        fun i ↦ .minimumReply (u.slot e i)) := by
      refine count.vec fun D k hi ↦ ?_
      have test := (src.snd.snd.snd.pull k).get (i := fun i ↦ i.2) hi
      have get := (h.pull k).get (i := fun i ↦ i.2) hi
      refine (test.ite get (Seed.Select.empty D fun i ↦ i.1.n)).congr fun i ↦ ?_
      by_cases h : e i.2 ∈ i.1.allowed <;> simp only [slot,h,↓reduceIte]; rfl
    refine hv.congr fun u ↦ ?_
    rw [entries,Value.list_map]
    exact Value.vec_eq List.length_finRange.symm fun i j he ↦ by
      simp
      congr 2
      exact Fin.ext he
  exact selection (chooseBest list) src.snd.snd.fst.len

end GroupOptimization.CongruencySubmodular.Congruences.Case

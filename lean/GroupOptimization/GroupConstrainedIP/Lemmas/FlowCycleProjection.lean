import GroupOptimization.GroupConstrainedIP.Lemmas.FlowCycles

noncomputable section
namespace GroupOptimization.GroupConstrainedIP
open GainGraphs ResiduePatterns Ports Graphic Finset
open scoped Classical

variable {G : Type} [AddCommGroup G] {n e k : ℕ}

/-- Section 4.1. A transfer is the trace eᵢ − eⱼ. -/
def transfer (i j : Fin 3) : Triple :=
  fun l ↦ (if i = l then 1 else 0) - (if j = l then 1 else 0)

/-- Lemma 9.2. Index the original arcs and the separate positions in each splitting list.
Zero-trace positions carry no arc and must be unused in the cycles. -/
abbrev StepIndex (U : Fin k → Changes G) (e : ℕ) :=
  Fin e ⊕ (Σ j, Fin (U j).n)

/-- Lemma 9.2. A nonzero increment is directed from the positive terminal to the negative. -/
def RepresentsSteps (P : TableGraph G n e k) (U : Fin k → Changes G)
    (D : GainMultidigraph (Fin n) (StepIndex U e) G) :=
  (∀ i, D.tail (.inl i) = P.D.tail i ∧ D.head (.inl i) = P.D.head i ∧
    D.gain (.inl i) = P.D.gain i) ∧
  ∀ j i, (U j).step i ≠ 0 → ∃ a b, (U j).step i = transfer a b ∧
    D.tail (.inr ⟨j,i⟩) = P.terminals j a ∧ D.head (.inr ⟨j,i⟩) = P.terminals j b ∧
    D.gain (.inr ⟨j,i⟩) = (U j).label i

/-- Lemma 9.2 (i). Multiplicity of original arc i among the cycle arcs. -/
def arcUnits {U : Fin k → Changes G} (arcs : List (StepIndex U e)) (i : Fin e) : ℤ :=
  arcs.count (.inl i)

/-- Lemma 9.2 (i). Multiplicity of position i in table j's splitting list.
The index records the position even for two identical increments. -/
def incrementUnits {U : Fin k → Changes G} (arcs : List (StepIndex U e))
    (j : Fin k) (i : Fin (U j).n) := arcs.count (.inr ⟨j,i⟩)

namespace FlowCycles.Inventory

variable {P : TableGraph G n e k} {A : TableAssignment G e k} (D : Inventory P A)

def changes (j : Fin k) := (D.parts j).toChanges
abbrev Event := StepIndex D.changes e

def project : D.Token → D.Event
  | .inl a => .inl a.1
  | .inr b => .inr b

def projected : GainMultidigraph (Fin n) D.Event G where
  tail := Sum.elim P.D.tail fun a ↦ P.terminals a.1 ((D.parts a.1).src a.2)
  head := Sum.elim P.D.head fun a ↦ P.terminals a.1 ((D.parts a.1).dst a.2)
  gain := Sum.elim P.D.gain fun a ↦ (D.parts a.1).label a.2

theorem represents : RepresentsSteps P D.changes D.projected :=
  ⟨fun _ ↦ ⟨rfl,rfl,rfl⟩,fun j i _ ↦
    ⟨(D.parts j).src i,(D.parts j).dst i,(D.parts j).shape i,rfl,rfl,rfl⟩⟩

theorem tail_project (a) : D.projected.tail (D.project a) = D.graph.tail a := by cases a <;> rfl
theorem head_project (a) : D.projected.head (D.project a) = D.graph.head a := by cases a <;> rfl

def projectCycle (C : SimpleCycle D.graph) : SimpleCycle D.projected where
  start := C.start
  finish := C.finish
  arcs := C.arcs.map D.project
  follows := by
    have lift {x y} {l : List D.Token} (h : Follows D.graph x l y) :
        Follows D.projected x (l.map D.project) y := by
      induction l generalizing x with
      | nil => exact h
      | cons a l ih => exact ⟨(D.tail_project _).trans h.1,by rw [D.head_project]; exact ih h.2⟩
    exact lift C.follows
  closed := C.closed
  nonempty := by simpa using C.nonempty
  nodupVerts := by
    rw [List.map_map,show D.projected.tail ∘ D.project = D.graph.tail from funext D.tail_project]
    exact C.nodupVerts

variable {D} (Z : Cycles D.graph D.active)

def projectedList : List (SimpleCycle D.projected) :=
  List.ofFn fun i ↦ D.projectCycle (Z.cycle i)

def entries := (projectedList Z).flatMap fun C ↦ C.arcs

theorem multiplicity (a : D.Event) :
    ((entries Z).count a : ℤ) =
    ∑ x ∈ D.active, if D.project x = a then (1 : ℤ) else 0 := by
  have cnt (l : List D.Token) : ((l.map D.project).count a : ℤ) =
      (l.map fun x ↦ if D.project x = a then (1 : ℤ) else 0).sum := by
    induction l with
    | nil => simp
    | cons b l ih =>
      by_cases h : D.project b = a <;> simp [h,ih,add_comm]
  rw [entries, projectedList,List.count_flatMap,List.map_ofFn,List.sum_ofFn, Nat.cast_sum,
    Z.sum_all]
  exact sum_congr rfl fun i _ ↦ cnt (Z.cycle i).arcs

theorem ordinaryCount (hx : ∀ i, 0 ≤ A.x i) (i : Fin e) : arcUnits (entries Z) i = A.x i := by
  rw [arcUnits, multiplicity,D.sum_tokens]
  simp [arc, transfer, project, stock]
  exact congrFun (D.counts_active hx) i

theorem transferCount (j : Fin k) (i : Fin (D.changes j).n) :
    incrementUnits (entries Z) j i = if (D.changes j).step i = 0 then 0 else 1 := by
  have h (x : D.Token) : D.project x = .inr ⟨j,i⟩ ↔ x = D.transfer j i := by
    cases x with
    | inl => simp [project,transfer]
    | inr v =>
      constructor
      · intro e; exact congrArg Sum.inr (Sum.inr.inj e)
      · intro e; exact congrArg Sum.inr (Sum.inr.inj e)
  apply Nat.cast_injective (R := ℤ)
  rw [incrementUnits,multiplicity]
  simp only [h,sum_ite_eq']
  have ha : D.transfer j i ∈ D.active ↔ (D.changes j).step i ≠ 0 := D.active_transfer _ _
  by_cases e : (D.changes j).step i = 0 <;> simp [ha,e]

theorem visits (C : SimpleCycle D.projected) (hc : C ∈ projectedList Z) (j : Fin k) :
    (∑ i, incrementUnits C.arcs j i) ≤ 1 := by
  obtain ⟨l,rfl⟩ := List.mem_ofFn.mp hc
  let B := D.projectCycle (Z.cycle l)
  have get (i : Fin (D.changes j).n) (h : Sum.inr ⟨j,i⟩ ∈ B.arcs) :
      D.transfer j i ∈ (Z.cycle l).arcs := by
    obtain ⟨x,hx,e⟩ := List.mem_map.mp h
    have eq : x = D.transfer j i := by
      rcases x with x|x
      · contradiction
      · exact congrArg Sum.inr (Sum.inr.inj e)
    rwa [← eq]
  have nd : B.arcs.Nodup := List.Nodup.of_map _ B.nodupVerts
  by_cases hit : ∃ i : Fin (D.changes j).n, Sum.inr ⟨j,i⟩ ∈ B.arcs
  · obtain ⟨i,hi⟩ := hit
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · change (B.arcs.count (.inr ⟨j,i⟩) : ℕ) ≤ 1
      rw [List.count_eq_one_of_mem nd hi]
    intro b _ hne
    have hb : Sum.inr ⟨j,b⟩ ∉ B.arcs := fun h ↦ hne (transfer_once Z (get b h) (get i hi))
    exact List.count_eq_zero.mpr hb
  · push Not at hit
    rw [sum_eq_zero (fun i _ ↦ by
      change (B.arcs.count (.inr ⟨j,i⟩) : ℕ) = 0
      rw [List.count_eq_zero.mpr (hit i)])]
    decide

end FlowCycles.Inventory
end GroupOptimization.GroupConstrainedIP
